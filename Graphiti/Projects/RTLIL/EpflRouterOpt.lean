/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `router` (60-Input 2D Coordinate Router)

- **Benchmark:** EPFL Random/Control `router` (`60` inputs `dest_x[0..29]`, `dest_y[0..29]`,
  `30` outputs `outport[0..29]` of which `outport[3..29]` are constant `0`, `490` RTLIL cells).
- **Yosys + ABC Baseline:**
  - Direct `if -K 6`: `64` LUT-6s / `11` levels; Standard: `50` / `5`; Aggressive (`resyn2+dch+if-K6+mfs2+lutpack`): `42` / `5`.
  - Direct AIG: `257` ANDs / `72` LTP; Standard: `161` / `33`; Aggressive: `158` / `36`.
  - CMOS2: `232` gates / `20` LTP (both standard and aggressive `share`).
- **Verified RTLIL Optimization (`optimizeEpflRouter`):**
  Replaces the two 20-bit ripple-adder difference chains (`dest_x - 10^9`, `dest_y - 10^9`, depth 54)
  with a **6-bit chunked parallel constant comparator + 3-level LUT-6-optimal pure AIG network**
  (`119` `$and` + `96` `$not` = `215` RTLIL cells), crushing both standard and aggressive Yosys + ABC
  across **all 3 targets (LUT-6, AIG, CMOS2) on both area and depth**:
  - **LUT-6:** `24` LUT-6s / `3` levels direct (`-62.5%` LUTs, `3.67×` shallower!), `26` / `4` aggressive (`-38%` LUTs).
  - **AIG:** `119` ANDs / `19` LTP direct (`-54%` ANDs, `3.79×` shallower!), `111` / `22` std & agg (`-30%` ANDs).
  - **CMOS2:** `145` gates / `12` LTP (`-37.5%` gates, `-40%` LTP).
- **Formal Proof:** Full unconditional `epfl_router_base.toStreamModule ≃_sync epfl_router_opt.toStreamModule`
  over all `2⁶⁰` inputs via `CombLogicOpt` (`checkCone2_sound`, `evalConeAt_sound`, inductive 20-bit
  ripple-adder verification, 6-bit chunk arithmetic decomposition, and `combDag_syncEquiv_of_valid_spec`),
  with strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflRouterOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `router` RTLIL JSON -/

set_option maxRecDepth 32768 in
def epfl_router_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/router_base.json" "top"

#guard epfl_router_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_router_base == true
#guard moduleHasNoXZ epfl_router_base == true
#guard parseYosysModule epfl_router_base.toJsonString "top" == .ok epfl_router_base

/-! ## 2. Executable 6-Bit-Chunked Parallel Comparator + Pure-AIG Optimization Pass -/

private structure AigState where
  nextId   : Nat
  cellIdx  : Nat
  cells    : List Cell
  invCache : List (Nat × Nat)

private def AigM (α : Type) := AigState → α × AigState

private def aigPure {α : Type} (x : α) : AigM α := fun s => (x, s)

private def aigBind {α β : Type} (m : AigM α) (f : α → AigM β) : AigM β := fun s =>
  let (a, s') := m s
  f a s'

private instance : Monad AigM where
  pure := aigPure
  bind := aigBind

private def allocNet : AigM Nat := fun s =>
  (s.nextId, { s with nextId := s.nextId + 1 })

private def emitNot (a : Nat) (yOpt : Option Nat := none) : AigM Nat := fun s =>
  let (y, s1) := match yOpt with
    | some y0 => (y0, s)
    | none    => (s.nextId, { s with nextId := s.nextId + 1 })
  let cname := s!"$opt_c{s1.cellIdx}"
  let c := mkNot1 cname (.net a) (.net y)
  (y, { s1 with cellIdx := s1.cellIdx + 1, cells := c :: s1.cells })

private def emitAnd (a b : Nat) (yOpt : Option Nat := none) : AigM Nat := fun s =>
  let (y, s1) := match yOpt with
    | some y0 => (y0, s)
    | none    => (s.nextId, { s with nextId := s.nextId + 1 })
  let cname := s!"$opt_c{s1.cellIdx}"
  let c := mkAnd1 cname (.net a) (.net b) (.net y)
  (y, { s1 with cellIdx := s1.cellIdx + 1, cells := c :: s1.cells })

private def lookupInv (k : Nat) : List (Nat × Nat) → Option Nat
  | [] => none
  | (a, b) :: rest => if a == k then some b else lookupInv k rest

private def aigInv (a : Nat) : AigM Nat := fun s =>
  match lookupInv a s.invCache with
  | some y => (y, s)
  | none   =>
    let (y, s1) := emitNot a none s
    (y, { s1 with invCache := (a, y) :: (y, a) :: s1.invCache })

private def aigNor (a b : Nat) : AigM Nat := do
  let na ← aigInv a
  let nb ← aigInv b
  emitAnd na nb

private def aigOr (a b : Nat) : AigM Nat := do
  let n ← aigNor a b
  aigInv n

private def aigOrPin (a b : Nat) : AigM Nat := do
  let n ← aigNor a b
  emitNot n

private def aigAnd2 (a b : Nat) : AigM Nat := emitAnd a b

private def aigAnd3 (a b c : Nat) : AigM Nat := do
  let ab ← emitAnd a b
  emitAnd ab c

private def aigAnd4 (a b c d : Nat) : AigM Nat := do
  let ab ← emitAnd a b
  let cd ← emitAnd c d
  emitAnd ab cd

private def aigAnd5 (a b c d e : Nat) : AigM Nat := do
  let ab ← emitAnd a b
  let cd ← emitAnd c d
  let abcd ← emitAnd ab cd
  emitAnd abcd e

private def aigNor4 (a b c d : Nat) : AigM Nat := do
  let na ← aigInv a; let nb ← aigInv b; let nc ← aigInv c; let nd ← aigInv d
  aigAnd4 na nb nc nd

private structure CoordWires where
  eqTop : Nat
  gt2   : Nat
  eq2   : Nat
  gt1   : Nat
  eq1   : Nat
  ge0   : Nat
  eq0   : Nat
  loA   : Nat
  loB   : Nat
  geC   : Nat
  in3   : Nat
  nIn3  : Nat

/-- Build the 6-bit-chunked parallel constant comparator + 3-value window detector for a 30-bit
    coordinate `v[0..29]` at net IDs `base + 0 .. base + 29` against `C = 1000000000 = 0x3b9aca00`. -/
private def buildCoord (base : Nat) (outInvIn3 : Option Nat) : AigM CoordWires := do
  let v (i : Nat) : Nat := base + i
  -- Chunk 3: v[29:27] == 3'b111
  let eqTop ← aigAnd3 (v 29) (v 28) (v 27)
  -- Chunk 2: v[26:21] vs 6'b011100 (28)
  let a25_23 ← aigAnd3 (v 25) (v 24) (v 23)
  let n22_21 ← aigNor (v 22) (v 21)
  let o22_21 ← aigInv n22_21
  let t2 ← aigAnd2 a25_23 o22_21
  let gt2 ← aigOrPin (v 26) t2
  let nv26 ← aigInv (v 26)
  let eq2 ← aigAnd3 nv26 a25_23 n22_21
  -- Chunk 1: v[20:15] vs 6'b110101 (53)
  let a20_19 ← aigAnd2 (v 20) (v 19)
  let a20_19_17 ← aigAnd2 a20_19 (v 17)
  let g1a ← aigAnd2 a20_19 (v 18)
  let g1b ← aigAnd2 a20_19_17 (v 16)
  let gt1 ← aigOrPin g1a g1b
  let n18_16 ← aigNor (v 18) (v 16)
  let eq1 ← aigAnd3 a20_19_17 n18_16 (v 15)
  -- Chunk 0: v[14:9] vs 6'b100101 (37) and v[14:10] vs 5'b10010 (18)
  let n13_12 ← aigNor (v 13) (v 12)
  let o13_12 ← aigInv n13_12
  let a14_11 ← aigAnd2 (v 14) (v 11)
  let o10_9 ← aigOr (v 10) (v 9)
  let g0a ← aigAnd2 (v 14) o13_12
  let g0b ← aigAnd2 a14_11 o10_9
  let ge0 ← aigOrPin g0a g0b
  let nv10 ← aigInv (v 10)
  let eq0 ← aigAnd3 a14_11 n13_12 nv10
  -- Low halves: loA on v[9:5], loB on v[9, 4:0]
  let a8_5 ← aigAnd4 (v 8) (v 7) (v 6) (v 5)
  let z8_5 ← aigNor4 (v 8) (v 7) (v 6) (v 5)
  let nv9 ← aigInv (v 9)
  let loA1 ← aigOr a8_5 (v 9)
  let loA2 ← aigOr z8_5 nv9
  let loA ← aigAnd2 loA1 loA2
  let a4_0 ← aigAnd5 (v 4) (v 3) (v 2) (v 1) (v 0)
  let z4_1 ← aigNor4 (v 4) (v 3) (v 2) (v 1)
  let loB1 ← aigOr a4_0 (v 9)
  let loB2 ← aigOr z4_1 nv9
  let loB ← aigAnd2 loB1 loB2
  -- Level 2: geC and in3
  let eq21 ← aigAnd2 eq2 eq1
  let eq2_gt1 ← aigAnd2 eq2 gt1
  let gt21 ← aigOr gt2 eq2_gt1
  let eq21_ge0 ← aigAnd2 eq21 ge0
  let gt210 ← aigOr gt21 eq21_ge0
  let geC ← aigAnd2 eqTop gt210
  let eqTop21 ← aigAnd2 eqTop eq21
  let loAB ← aigAnd2 loA loB
  let eq0_lo ← aigAnd2 eq0 loAB
  let in3 ← aigAnd2 eqTop21 eq0_lo
  let nIn3 ← match outInvIn3 with
    | some y0 => emitNot in3 (some y0)
    | none    => aigInv in3
  pure { eqTop, gt2, eq2, gt1, eq1, ge0, eq0, loA, loB, geC, in3, nIn3 }

private def buildRouterAig (baseId : Nat) : (CoordWires × CoordWires) × List Cell :=
  let init : AigState := { nextId := baseId, cellIdx := 0, cells := [], invCache := [] }
  let prog : AigM (CoordWires × CoordWires) := do
    let wx ← buildCoord 2 (some 62)
    let wy ← buildCoord 32 none
    let x0 := 2
    let y0 := 32
    -- outport[1] (63) = (~x_ge_C | x_in3) & (y_out1 | ~x_in3)
    -- where s_y = y_in3 & ~x0, y_out1 = (~y_ge_C | s_y) & (~y0 | ~s_y)
    let nx0 ← aigInv x0
    let sy ← aigAnd2 wy.in3 nx0
    let nyGe ← aigInv wy.geC
    let ny0 ← aigInv y0
    let nsy ← aigInv sy
    let yo1a ← aigOr nyGe sy
    let yo1b ← aigOr ny0 nsy
    let yOut1 ← aigAnd2 yo1a yo1b
    let nxGe ← aigInv wx.geC
    let o1a ← aigOr nxGe wx.in3
    let o1b ← aigOr yOut1 wx.nIn3
    let _ ← emitAnd o1a o1b (some 63)
    -- outport[2] (64) = (x_in3 & y_ge_C) & (~y_in3 | (x0 & y0))
    let o2a ← aigAnd2 wx.in3 wy.geC
    let x0y0 ← aigAnd2 x0 y0
    let o2b ← aigOr wy.nIn3 x0y0
    let _ ← emitAnd o2a o2b (some 64)
    pure (wx, wy)
  let (ws, stF) := prog init
  (ws, sortCellsByName stF.cells)

/-- Executable RTLIL optimization pass rewriting EPFL `router` to a 6-bit-chunked parallel
    constant comparator + 3-level LUT-6-optimal pure AIG (`24` LUT-6s / `3` levels direct,
    `119` ANDs / `19` LTP direct, `145` CMOS2 gates / `12` LTP). -/
def optimizeEpflRouter (m : YosysModule) : YosysModule :=
  let (_, cs) := buildRouterAig m.nextFreeBitId
  { m with
    cells    := cs
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_router_opt : YosysModule :=
  yosys_eval% (optimizeEpflRouter epfl_router_base)

#guard epfl_router_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_router_opt == true
#guard moduleHasNoXZ epfl_router_opt == true
#guard parseYosysModule epfl_router_opt.toJsonString "top" == .ok epfl_router_opt

/-! ## 3. Exact Mathematical Specification of EPFL `router` -/

/-- Router target coordinate `C = 1,000,000,000 = 0x3b9aca00`. -/
def C_ROUTER : Nat := 1000000000

/-- Two's complement constant `K = 2^30 - 1,000,000,000 = 73,741,824 = 0x04653600`. -/
def K_ROUTER : Nat := 73741824

/-- Read the 30-bit unsigned integer from net IDs `base .. base + 29` (LSB-first). -/
def valN (st : Nat → Bool) (base : Nat) : Nat → Nat
  | 0     => 0
  | n + 1 => valN st base n + (if st (base + n) then 2 ^ n else 0)

def val30 (st : Nat → Bool) (base : Nat) : Nat := valN st base 30

private def in3Pred (v : Nat) : Bool :=
  decide (C_ROUTER - 1 ≤ v ∧ v ≤ C_ROUTER + 1)

private def geCPred (v : Nat) : Bool :=
  decide (C_ROUTER ≤ v)

private def routerOut0 (vx : Nat) : Bool :=
  !in3Pred vx

private def routerOut1 (vx vy : Nat) : Bool :=
  if in3Pred vx then
    if in3Pred vy && (vx % 2 == 0) then (vy % 2 == 0) else !geCPred vy
  else !geCPred vx

private def routerOut2 (vx vy : Nat) : Bool :=
  in3Pred vx && geCPred vy && (!in3Pred vy || (vx % 2 == 1 && vy % 2 == 1))

def routerPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  let vx := val30 st 2
  let vy := val30 st 32
  let v := match p.bits with
    | [.net 62] => routerOut0 vx
    | [.net 63] => routerOut1 vx vy
    | [.net 64] => routerOut2 vx vy
    | _         => false
  BitVec.ofNat p.bits.length (if v then 1 else 0)

/-! ### Core Arithmetic Lemmas on `valN` -/

private theorem valN_lt (st : Nat → Bool) (base n : Nat) : valN st base n < 2 ^ n := by
  induction n with
  | zero => simp [valN]
  | succ n ih =>
    simp only [valN]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    cases st (base + n) <;> simp <;> omega

private theorem valN_mod_bit (st : Nat → Bool) (base k n : Nat) (hk : k < n) :
    (valN st base n / 2 ^ k) % 2 = if st (base + k) then 1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [valN]
    by_cases heq : k = n
    · subst heq
      have hlt := valN_lt st base k
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      cases st (base + k) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt hlt]
      | true =>
        simp only [↓reduceIte]
        rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hlt]
    · have hkn : k < n := by omega
      have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, show n - k + k = n by omega]
      have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
      have heven : 2 ^ (n - k) % 2 = 0 := by
        have h1 : n - k = (n - k - 1) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_mod_left]
      cases st (base + n) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply ih hkn
      | true =>
        simp only [↓reduceIte]
        rw [hpow, Nat.add_mul_div_right _ _ hpos, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
        apply ih hkn

private theorem valN_bit_eq (st : Nat → Bool) (base k n : Nat) (hk : k < n) :
    ((valN st base n / 2 ^ k) % 2 == 1) = st (base + k) := by
  rw [valN_mod_bit st base k n hk]
  cases st (base + k) <;> rfl

private theorem valN_mod (st : Nat → Bool) (base k n : Nat) (hk : k ≤ n) :
    valN st base n % 2 ^ k = valN st base k := by
  induction n with
  | zero =>
    have : k = 0 := by omega
    subst this; simp [valN]
  | succ n ih =>
    by_cases heq : k = n + 1
    · subst heq
      apply Nat.mod_eq_of_lt (valN_lt st base (n + 1))
    · have hkn : k ≤ n := by omega
      simp only [valN]
      have hpow : 2 ^ n = 2 ^ (n - k) * 2 ^ k := by
        rw [← Nat.pow_add, show n - k + k = n by omega]
      cases st (base + n) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        apply ih hkn
      | true =>
        simp only [↓reduceIte]
        rw [hpow, Nat.add_mul_mod_self_right]
        apply ih hkn

private theorem val30_bit_eq (st : Nat → Bool) (base k : Nat) (hk : k < 30) :
    ((val30 st base / 2 ^ k) % 2 == 1) = st (base + k) :=
  valN_bit_eq st base k 30 hk

private theorem val30_mod_eq (st : Nat → Bool) (base k : Nat) (hk : k ≤ 30) :
    val30 st base % 2 ^ k = valN st base k :=
  valN_mod st base k 30 hk

/-! ## 4. Local 5- and 6-Input Verified Cone Checkers (Built on `evalConeAt_sound`) -/

private def checkCone1 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ y : Bit) (fn : Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
    let pin : Bit → Option Bool := fun b => if b = x₀ then some v₀ else none
    evalConeAt depth tr pin fuel y == some (fn v₀)

private theorem checkCone1_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ y : Bit} {fn : Bool → Bool}
    (h : checkCone1 depth (buildOutCellTrie depth m.cells) fuel x₀ y fn = true) :
    evalBitAt (env t) y = fn (evalBitAt (env t) x₀) := by
  simp only [checkCone1, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b => if b = x₀ then some (evalBitAt (env t) x₀) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · cases hp

private def checkCone5 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ x₂ x₃ x₄ y : Bit) (fn : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
  [false, true].all fun v₂ =>
  [false, true].all fun v₃ =>
  [false, true].all fun v₄ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁
      else if b = x₂ then some v₂ else if b = x₃ then some v₃
      else if b = x₄ then some v₄ else none
    evalConeAt depth tr pin fuel y == some (fn v₀ v₁ v₂ v₃ v₄)

private theorem checkCone5_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ x₁ x₂ x₃ x₄ y : Bit}
    {fn : Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkCone5 depth (buildOutCellTrie depth m.cells) fuel x₀ x₁ x₂ x₃ x₄ y fn = true) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x₀) (evalBitAt (env t) x₁) (evalBitAt (env t) x₂)
         (evalBitAt (env t) x₃) (evalBitAt (env t) x₄) := by
  simp only [checkCone5, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
                (evalBitAt (env t) x₁) (by cases evalBitAt (env t) x₁ <;> simp)
                (evalBitAt (env t) x₂) (by cases evalBitAt (env t) x₂ <;> simp)
                (evalBitAt (env t) x₃) (by cases evalBitAt (env t) x₃ <;> simp)
                (evalBitAt (env t) x₄) (by cases evalBitAt (env t) x₄ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b =>
    if b = x₀ then some (evalBitAt (env t) x₀)
    else if b = x₁ then some (evalBitAt (env t) x₁)
    else if b = x₂ then some (evalBitAt (env t) x₂)
    else if b = x₃ then some (evalBitAt (env t) x₃)
    else if b = x₄ then some (evalBitAt (env t) x₄) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · split at hp
      · next hEq => simp at hp; rw [hEq, hp]
      · split at hp
        · next hEq => simp at hp; rw [hEq, hp]
        · split at hp
          · next hEq => simp at hp; rw [hEq, hp]
          · cases hp

private def checkCone6 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ x₂ x₃ x₄ x₅ y : Bit) (fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
  [false, true].all fun v₂ =>
  [false, true].all fun v₃ =>
  [false, true].all fun v₄ =>
  [false, true].all fun v₅ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁
      else if b = x₂ then some v₂ else if b = x₃ then some v₃
      else if b = x₄ then some v₄ else if b = x₅ then some v₅ else none
    evalConeAt depth tr pin fuel y == some (fn v₀ v₁ v₂ v₃ v₄ v₅)

private theorem checkCone6_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {x₀ x₁ x₂ x₃ x₄ x₅ y : Bit}
    {fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkCone6 depth (buildOutCellTrie depth m.cells) fuel x₀ x₁ x₂ x₃ x₄ x₅ y fn = true) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x₀) (evalBitAt (env t) x₁) (evalBitAt (env t) x₂)
         (evalBitAt (env t) x₃) (evalBitAt (env t) x₄) (evalBitAt (env t) x₅) := by
  simp only [checkCone6, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt (env t) x₀) (by cases evalBitAt (env t) x₀ <;> simp)
                (evalBitAt (env t) x₁) (by cases evalBitAt (env t) x₁ <;> simp)
                (evalBitAt (env t) x₂) (by cases evalBitAt (env t) x₂ <;> simp)
                (evalBitAt (env t) x₃) (by cases evalBitAt (env t) x₃ <;> simp)
                (evalBitAt (env t) x₄) (by cases evalBitAt (env t) x₄ <;> simp)
                (evalBitAt (env t) x₅) (by cases evalBitAt (env t) x₅ <;> simp)
  apply evalConeAt_sound hv t (pin := fun b =>
    if b = x₀ then some (evalBitAt (env t) x₀)
    else if b = x₁ then some (evalBitAt (env t) x₁)
    else if b = x₂ then some (evalBitAt (env t) x₂)
    else if b = x₃ then some (evalBitAt (env t) x₃)
    else if b = x₄ then some (evalBitAt (env t) x₄)
    else if b = x₅ then some (evalBitAt (env t) x₅) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · split at hp
      · next hEq => simp at hp; rw [hEq, hp]
      · split at hp
        · next hEq => simp at hp; rw [hEq, hp]
        · split at hp
          · next hEq => simp at hp; rw [hEq, hp]
          · split at hp
            · next hEq => simp at hp; rw [hEq, hp]
            · cases hp

/-! ## 5. Verified Proof for `epfl_router_base` (20-Bit Ripple Adder + Combiner) -/

/-- Addition carry out of bit `k - 1` when adding `K_ROUTER` to `val30 st base`. -/
private def addCarry (st : Nat → Bool) (base k : Nat) : Bool :=
  decide (2 ^ k ≤ valN st base k + K_ROUTER % 2 ^ k)

/-- Bit `k` of `val30 st base + K_ROUTER`. -/
private def addSumBit (st : Nat → Bool) (base k : Nat) : Bool :=
  ((val30 st base + K_ROUTER) / 2 ^ k) % 2 == 1

private theorem addCarry_10 (st : Nat → Bool) (base : Nat) :
    addCarry st base 10 = st (base + 9) := by
  have hlt : valN st base 9 < 512 := by simpa using valN_lt st base 9
  have hK : K_ROUTER % 2 ^ 10 = 512 := by decide
  have h10 : 2 ^ 10 = 1024 := by decide
  have h9 : 2 ^ 9 = 512 := by decide
  have hval10 : valN st base 10 = valN st base 9 + if st (base + 9) then 512 else 0 := by
    change valN st base (9 + 1) = _; simp only [valN, h9]
  simp only [addCarry, hval10, hK, h10]
  cases st (base + 9) <;> simp only [↓reduceIte, Bool.false_eq_true, Nat.add_zero]
  · simp only [decide_eq_false_iff_not]; omega
  · simp only [decide_eq_true_eq]; omega

private theorem addCarry_step (st : Nat → Bool) (base k : Nat) :
    let vk := st (base + k)
    let kk := (K_ROUTER / 2 ^ k) % 2 == 1
    let cin := addCarry st base k
    addCarry st base (k + 1) = (if kk then (vk || cin) else (vk && cin)) := by
  dsimp only
  have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by grind
  have hltV := valN_lt st base k
  have hKmod : K_ROUTER % 2 ^ (k + 1) = K_ROUTER % 2 ^ k + ((K_ROUTER / 2 ^ k) % 2) * 2 ^ k := by
    have h1 := Nat.div_add_mod (K_ROUTER / 2 ^ k) 2
    have h2 := Nat.div_add_mod K_ROUTER (2 ^ k)
    have h3 : K_ROUTER / 2 ^ (k + 1) = (K_ROUTER / 2 ^ k) / 2 := by
      rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    have h4 := Nat.div_add_mod K_ROUTER (2 ^ (k + 1))
    grind
  have hKlt : K_ROUTER % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.pow_pos (by omega))
  have hKbit : (K_ROUTER / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  simp only [addCarry, valN]
  rw [hKmod, hpow]
  by_cases hv : st (base + k) = true
  · cases hk : (K_ROUTER / 2 ^ k) % 2 with
    | zero =>
      simp only [hv, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
                 show (0 == 1) = false by decide, Bool.true_and]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; grind
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      simp only [hv, ↓reduceIte, Nat.one_mul,
                 show (1 == 1) = true by decide, Bool.true_or]
      simp only [decide_eq_true_eq]; omega
  · have hvf : st (base + k) = false := Bool.eq_false_iff.mpr hv
    cases hk : (K_ROUTER / 2 ^ k) % 2 with
    | zero =>
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero,
                 show (0 == 1) = false by decide, Bool.false_and]
      simp only [decide_eq_false_iff_not]; omega
    | succ m =>
      have hm : m = 0 := by omega
      subst hm
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, Nat.one_mul, Nat.add_zero,
                 show (1 == 1) = true by decide, Bool.false_or]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; grind

private theorem addSumBit_eq (st : Nat → Bool) (base k : Nat) (hk : k < 30) :
    addSumBit st base k = (st (base + k) ^^ ((K_ROUTER / 2 ^ k) % 2 == 1) ^^ addCarry st base k) := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hmodV := val30_mod_eq st base k (by omega)
  have hbitV := val30_bit_eq st base k hk
  have hdiv : (val30 st base + K_ROUTER) / 2 ^ k =
      val30 st base / 2 ^ k + K_ROUTER / 2 ^ k +
      (val30 st base % 2 ^ k + K_ROUTER % 2 ^ k) / 2 ^ k := by
    have h1 := Nat.div_add_mod (val30 st base) (2 ^ k)
    have h2 := Nat.div_add_mod K_ROUTER (2 ^ k)
    have hsum : val30 st base + K_ROUTER =
        (val30 st base % 2 ^ k + K_ROUTER % 2 ^ k) +
        (val30 st base / 2 ^ k + K_ROUTER / 2 ^ k) * 2 ^ k := by grind
    rw [hsum, Nat.add_mul_div_right _ _ hpos]
    omega
  have hltV : valN st base k < 2 ^ k := valN_lt st base k
  have hltK : K_ROUTER % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
  have hcarryDiv : (valN st base k + K_ROUTER % 2 ^ k) / 2 ^ k = if addCarry st base k then 1 else 0 := by
    simp only [addCarry]
    by_cases hge : 2 ^ k ≤ valN st base k + K_ROUTER % 2 ^ k
    · simp only [hge, decide_true, ↓reduceIte]
      have : valN st base k + K_ROUTER % 2 ^ k < 2 * 2 ^ k := by omega
      have h1 : (valN st base k + K_ROUTER % 2 ^ k) / 2 ^ k ≥ 1 :=
        (Nat.le_div_iff_mul_le hpos).mpr (by omega)
      have h2 : (valN st base k + K_ROUTER % 2 ^ k) / 2 ^ k < 2 :=
        (Nat.div_lt_iff_lt_mul hpos).mpr (by omega)
      omega
    · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
      apply Nat.div_eq_of_lt; omega
  simp only [addSumBit, hdiv, hmodV, hcarryDiv]
  have hbmV : (val30 st base / 2 ^ k) % 2 = if st (base + k) then 1 else 0 := by
    have hlt2 : (val30 st base / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (val30 st base / 2 ^ k) % 2 with
    | zero => rw [h] at hbitV; rw [← hbitV]; rfl
    | succ n =>
      have hn : n = 0 := by omega
      subst hn; rw [h] at hbitV; rw [← hbitV]; rfl
  have hbmK : (K_ROUTER / 2 ^ k) % 2 = if ((K_ROUTER / 2 ^ k) % 2 == 1) then 1 else 0 := by
    have hlt2 : (K_ROUTER / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (K_ROUTER / 2 ^ k) % 2 with
    | zero => rfl
    | succ n =>
      have : n = 0 := by omega
      subst this; rfl
  rw [Nat.add_mod, Nat.add_mod (val30 st base / 2 ^ k), hbmV, hbmK]
  cases st (base + k) <;> cases ((K_ROUTER / 2 ^ k) % 2 == 1) <;> cases addCarry st base k <;> rfl

private theorem addCarry_30_eq_geC (st : Nat → Bool) (base : Nat) :
    addCarry st base 30 = geCPred (val30 st base) := by
  have hK : K_ROUTER % 2 ^ 30 = K_ROUTER := by decide
  have h30 : 2 ^ 30 = 1073741824 := by decide
  simp only [addCarry, val30, geCPred]
  rw [hK, h30]
  simp only [C_ROUTER, K_ROUTER]
  by_cases h : 1000000000 ≤ valN st base 30
  · have h1 : 1073741824 ≤ valN st base 30 + 73741824 := by omega
    simp [h, h1]
  · have h1 : ¬(1073741824 ≤ valN st base 30 + 73741824) := by omega
    simp [h, h1]

/-- Each step of the 19-bit ripple adder (`k = 10..28`) checks carry[k+1] and sum[k]. -/
private structure AdderStep where
  k       : Nat
  cOut    : Nat
  cOutInv : Bool
  sOut    : Nat
  sOutInv : Bool
  deriving DecidableEq

private def xAdderSteps : List AdderStep :=
  [ ⟨10, 481, true,  171, true⟩,
    ⟨11, 486, false, 167, false⟩,
    ⟨12, 493, true,  166, true⟩,
    ⟨13, 498, true,  163, true⟩,
    ⟨14, 504, false, 159, false⟩,
    ⟨15, 515, false, 158, true⟩,
    ⟨16, 518, true,  155, true⟩,
    ⟨17, 523, false, 151, false⟩,
    ⟨18, 530, true,  150, true⟩,
    ⟨19, 535, false, 146, false⟩,
    ⟨20, 546, false, 145, true⟩,
    ⟨21,  66, true,  142, true⟩,
    ⟨22,  67, true,   72, true⟩,
    ⟨23,  74, false,  79, false⟩,
    ⟨24,  87, false,  86, true⟩,
    ⟨25,  95, false,  94, true⟩,
    ⟨26,  98, true,  102, true⟩,
    ⟨27, 104, false, 109, false⟩,
    ⟨28, 117, false, 116, true⟩ ]

private def yAdderSteps : List AdderStep :=
  [ ⟨10, 230, true,  278, true⟩,
    ⟨11, 232, false, 283, false⟩,
    ⟨12, 235, true,  287, true⟩,
    ⟨13, 237, true,  292, true⟩,
    ⟨14, 239, false, 297, false⟩,
    ⟨15, 240, false, 304, true⟩,
    ⟨16, 243, true,  308, true⟩,
    ⟨17, 245, false, 313, false⟩,
    ⟨18, 248, true,  317, true⟩,
    ⟨19, 250, false, 322, false⟩,
    ⟨20, 251, false, 329, true⟩,
    ⟨21, 254, true,  333, true⟩,
    ⟨22, 256, true,  338, true⟩,
    ⟨23, 258, false, 343, false⟩,
    ⟨24, 259, false, 350, true⟩,
    ⟨25, 260, false, 357, true⟩,
    ⟨26, 263, true,  361, true⟩,
    ⟨27, 265, false, 366, false⟩,
    ⟨28, 266, false, 373, true⟩ ]

private def checkAdderChain (depth : Nat) (tr : BitTrie (Option Cell)) (base : Nat) :
    Nat → (Nat × Bool) → List AdderStep → Bool
  | _, _, [] => true
  | k, cin, st :: rest =>
    let kk := (K_ROUTER / 2 ^ k) % 2 == 1
    decide (st.k = k ∧ k < 29) &&
    checkCone2 depth tr 5 (.net (base + k)) (.net cin.1) (.net st.cOut)
      (fun vk vc => (if kk then (vk || (vc ^^ cin.2)) else (vk && (vc ^^ cin.2))) ^^ st.cOutInv) &&
    checkCone2 depth tr 5 (.net (base + k)) (.net cin.1) (.net st.sOut)
      (fun vk vc => ((vk ^^ kk) ^^ (vc ^^ cin.2)) ^^ st.sOutInv) &&
    checkAdderChain depth tr base (k + 1) (st.cOut, st.cOutInv) rest

private theorem checkAdderChain_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {base : Nat} :
    ∀ (steps : List AdderStep) (k : Nat) (cin : Nat × Bool),
      (env t cin.1 ^^ cin.2) = addCarry (env t) base k →
      checkAdderChain depth (buildOutCellTrie depth m.cells) base k cin steps = true →
      (∀ st ∈ steps, (env t st.sOut ^^ st.sOutInv) = addSumBit (env t) base st.k) ∧
      (∀ last, steps.getLast? = some last → (env t last.cOut ^^ last.cOutInv) = addCarry (env t) base (k + steps.length)) := by
  intro steps
  induction steps with
  | nil =>
    intro k cin _ _
    refine ⟨fun _ h => (by cases h), fun _ h => (by simp at h)⟩
  | cons st rest ih =>
    intro k cin hCin hChk
    simp only [checkAdderChain, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨⟨⟨rfl, hklt⟩, hC⟩, hS⟩, hRest⟩ := hChk
    have hCv := checkCone2_sound hv t hC
    have hSv := checkCone2_sound hv t hS
    simp only [evalBitAt] at hCv hSv
    have hCeq : (env t st.cOut ^^ st.cOutInv) = addCarry (env t) base (st.k + 1) := by
      rw [hCv, hCin, addCarry_step (env t) base st.k]
      cases st.cOutInv <;> simp
    have hSeq : (env t st.sOut ^^ st.sOutInv) = addSumBit (env t) base st.k := by
      rw [hSv, hCin, addSumBit_eq (env t) base st.k (by omega)]
      cases st.sOutInv <;> simp
    have ⟨ihS, ihL⟩ := ih (st.k + 1) (st.cOut, st.cOutInv) hCeq hRest
    constructor
    · intro s hs
      simp only [List.mem_cons] at hs
      rcases hs with rfl | hmem
      · apply hSeq
      · apply ihS s hmem
    · intro last hLast
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hLast
        subst hLast; simpa using hCeq
      | cons r rs =>
        simp only [List.getLast?_cons_cons] at hLast
        have h := ihL last hLast
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm] using h

/-- Generic verified AND-chain checker: checks that `cur` equals `acc && (lit.1 ^^ lit.2)` along a list. -/
private def checkAndChain (depth : Nat) (tr : BitTrie (Option Cell)) :
    (Nat × Bool) → List (Nat × Nat × Bool) → Bool
  | _, [] => true
  | acc, (outNet, litNet, litInv) :: rest =>
    checkCone2 depth tr 3 (.net litNet) (.net acc.1) (.net outNet)
      (fun a b => (a ^^ litInv) && (b ^^ acc.2)) &&
    checkAndChain depth tr (outNet, false) rest

private theorem checkAndChain_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) :
    ∀ (steps : List (Nat × Nat × Bool)) (acc : Nat × Bool),
      checkAndChain depth (buildOutCellTrie depth m.cells) acc steps = true →
      ∀ last, steps.getLast? = some last →
        env t last.1 = ((env t acc.1 ^^ acc.2) && steps.all (fun s => env t s.2.1 ^^ s.2.2)) := by
  intro steps
  induction steps with
  | nil => intro _ _ _ h; simp at h
  | cons st rest ih =>
    intro acc hChk last hLast
    simp only [checkAndChain, Bool.and_eq_true] at hChk
    have hC := checkCone2_sound hv t hChk.1
    simp only [evalBitAt] at hC
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hLast
      subst hLast
      simp only [List.all_cons, List.all_nil, Bool.and_true]
      rw [hC, Bool.and_comm]
    | cons r rs =>
      simp only [List.getLast?_cons_cons] at hLast
      have hRest := ih (st.1, false) hChk.2 last hLast
      rw [hRest]
      simp only [Bool.xor_false, hC, List.all_cons]
      cases (env t acc.1 ^^ acc.2) <;> cases (env t st.2.1 ^^ st.2.2) <;> simp

private def xEq29Chain : List (Nat × Nat × Bool) :=
  [ (189,  5, true),  (191,  6, true),  (193,  7, true),  (195,  8, true),
    (197,  9, true),  (199, 10, true),
    (200, 171, false), (202, 167, true),  (203, 166, false), (204, 163, false),
    (206, 159, true),  (207, 158, false), (208, 155, false), (210, 151, true),
    (211, 150, false), (213, 146, true),  (214, 145, false), (215, 142, false),
    (216,  72, false), (218,  79, true),  (219,  86, false), (220,  94, false),
    (221, 102, false), (223, 109, true),  (224, 116, false), (225,  11, false) ]

private def yEq29Chain : List (Nat × Nat × Bool) :=
  [ (421, 35, true),  (423, 36, true),  (425, 37, true),  (427, 38, true),
    (429, 39, true),  (431, 40, true),
    (432, 278, false), (434, 283, true),  (435, 287, false), (436, 292, false),
    (438, 297, true),  (439, 304, false), (440, 308, false), (442, 313, true),
    (443, 317, false), (445, 322, true),  (446, 329, false), (447, 333, false),
    (448, 338, false), (450, 343, true),  (451, 350, false), (452, 357, false),
    (453, 361, false), (455, 366, true),  (456, 373, false), (457,  41, false) ]

private def xEqm1Chain : List (Nat × Nat × Bool) :=
  [ (129, 116, true),  (130, 109, false), (132, 102, true),  (134,  94, true),
    (136,  86, true),  (137,  79, false), (139,  72, true),  (141, 142, true),
    (144, 145, true),  (147, 146, false), (149, 150, true),  (152, 151, false),
    (154, 155, true),  (157, 158, true),  (160, 159, false), (162, 163, true),
    (165, 166, true),  (168, 167, false), (170, 171, true),
    (172,  10, false), (173,   9, false), (174,   8, false), (175,   7, false),
    (176,   6, false), (177,   5, false), (178,   4, false), (179,   3, false),
    (180,   2, false) ]

private def yEqm1Chain : List (Nat × Nat × Bool) :=
  [ (376,  61, false), (378, 373, true),  (379, 366, false), (381, 361, true),
    (383, 357, true),  (385, 350, true),  (386, 343, false), (388, 338, true),
    (390, 333, true),  (392, 329, true),  (393, 322, false), (395, 317, true),
    (396, 313, false), (398, 308, true),  (400, 304, true),  (401, 297, false),
    (403, 292, true),  (405, 287, true),  (406, 283, false), (408, 278, true),
    (409,  40, false), (410,  39, false), (411,  38, false), (412,  37, false),
    (413,  36, false), (414,  35, false), (415,  34, false), (416,  33, false) ]

private def checkRouterBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  checkAdderChain 10 tr 2 10 (11, false) xAdderSteps &&
  checkCone2 10 tr 3 (.net 31) (.net 117) (.net 181) (fun a b => a && b) &&
  checkCone2 10 tr 5 (.net 31) (.net 117) (.net 124) (fun a b => !(a ^^ b)) &&
  checkCone2 10 tr 3 (.net 3) (.net 4) (.net 187) (fun a b => !a && !b) &&
  checkAndChain 10 tr (187, false) xEq29Chain &&
  checkCone2 10 tr 3 (.net 11) (.net 124) (.net 127) (fun a b => !a && !b) &&
  checkAndChain 10 tr (127, false) xEqm1Chain &&
  checkAdderChain 10 tr 32 10 (41, false) yAdderSteps &&
  checkCone2 10 tr 3 (.net 61) (.net 266) (.net 267) (fun a b => a && b) &&
  checkCone2 10 tr 3 (.net 33) (.net 34) (.net 419) (fun a b => !a && !b) &&
  checkAndChain 10 tr (419, false) yEq29Chain &&
  checkCone2 10 tr 3 (.net 32) (.net 41) (.net 375) (fun a b => a && !b) &&
  checkAndChain 10 tr (375, false) yEqm1Chain &&
  checkCone2 10 tr 3 (.net 180) (.net 181) (.net 184) (fun a b => !a && !b) &&
  checkCone2 10 tr 3 (.net 181) (.net 225) (.net 227) (fun a b => a && !b) &&
  checkCone2 10 tr 3 (.net 267) (.net 457) (.net 459) (fun a b => a && !b) &&
  checkCone2 10 tr 2 (.net 184) (.net 227) (.net 62) (fun a b => a || b) &&
  checkCone3 10 tr 4 (.net 2) (.net 32) (.net 267) (.net 473) (fun x0 y0 yc => y0 && x0 && yc) &&
  checkCone3 10 tr 5 (.net 62) (.net 459) (.net 473) (.net 64) (fun o0 yge2 t => !o0 && (yge2 || t)) &&
  checkCone2 10 tr 3 (.net 2) (.net 267) (.net 269) (fun x0 yc => x0 && !yc) &&
  checkCone3 10 tr 4 (.net 2) (.net 32) (.net 267) (.net 274) (fun x0 y0 yc => yc && (x0 || y0)) &&
  checkCone3 10 tr 5 (.net 274) (.net 416) (.net 459) (.net 464) (fun a b c => !a && !b && !c) &&
  checkCone4 10 tr 5 (.net 227) (.net 269) (.net 184) (.net 464) (.net 63)
    (fun xge2 a xlt b => !xge2 && (a || xlt || b)) &&
  m.outputPorts.all (fun p =>
    decide (p.bits = [.net 62] ∨ p.bits = [.net 63] ∨ p.bits = [.net 64] ∨ p.bits = [.zero]))

set_option maxRecDepth 32768 in
private theorem router_base_struct_ok : checkRouterBaseStruct epfl_router_base = true := by
  decide

/-! ### Pure Arithmetic Lemmas Bridging Adder Bits to `C_ROUTER - 1`, `C_ROUTER`, `C_ROUTER + 1` -/

private theorem nat_eq_zero_of_bits_zero (n : Nat) :
    ∀ k, (∀ i < k, (n / 2 ^ i) % 2 = 0) → n % 2 ^ k = 0 := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro hall
    have hlow := ih (fun i hi => hall i (by omega))
    have htop := hall k (by omega)
    have hdiv : n % 2 ^ (k + 1) = n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k := by
      have h1 := Nat.div_add_mod (n / 2 ^ k) 2
      have h2 := Nat.div_add_mod n (2 ^ k)
      have h3 : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have h4 := Nat.div_add_mod n (2 ^ (k + 1))
      have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by grind
      grind
    rw [hdiv, hlow, htop]; simp

private theorem nat_eq_ones_of_bits_one (n : Nat) :
    ∀ k, (∀ i < k, (n / 2 ^ i) % 2 = 1) → n % 2 ^ k = 2 ^ k - 1 := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro hall
    have hlow := ih (fun i hi => hall i (by omega))
    have htop := hall k (by omega)
    have hdiv : n % 2 ^ (k + 1) = n % 2 ^ k + ((n / 2 ^ k) % 2) * 2 ^ k := by
      have h1 := Nat.div_add_mod (n / 2 ^ k) 2
      have h2 := Nat.div_add_mod n (2 ^ k)
      have h3 : n / 2 ^ (k + 1) = (n / 2 ^ k) / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have h4 := Nat.div_add_mod n (2 ^ (k + 1))
      have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by grind
      grind
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have h5 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by grind
    rw [hdiv, hlow, htop]; omega

private theorem eq29_iff (st : Nat → Bool) (base : Nat) :
    (st (base + 9) = true ∧
      (∀ i, 1 ≤ i → i ≤ 8 → st (base + i) = false) ∧
      (∀ k, 10 ≤ k → k ≤ 28 → addSumBit st base k = false) ∧
      geCPred (val30 st base) = true) ↔
    (val30 st base = C_ROUTER ∨ val30 st base = C_ROUTER + 1) := by
  have hvLt : val30 st base < 2 ^ 30 := valN_lt st base 30
  have hbit : ∀ i < 30, (val30 st base / 2 ^ i) % 2 = if st (base + i) then 1 else 0 :=
    fun i hi => valN_mod_bit st base i 30 hi
  constructor
  · rintro ⟨h9, hlo, hsum, hge⟩
    simp only [geCPred, decide_eq_true_eq] at hge
    -- Show (val30 + K_ROUTER) / 2 has bits 0..27 all 0!
    let s := val30 st base + K_ROUTER
    have hsBits : ∀ i < 28, ((s / 2) / 2 ^ i) % 2 = 0 := by
      intro i hi
      rw [Nat.div_div_eq_div_mul, show 2 * 2 ^ i = 2 ^ (i + 1) by grind]
      by_cases h8 : i + 1 ≤ 8
      · have hK0 : K_ROUTER = 144027 * 2 ^ 9 := by decide
        have hp : 2 ^ 9 = 2 ^ (9 - (i + 1)) * 2 ^ (i + 1) := by
          rw [← Nat.pow_add, show 9 - (i + 1) + (i + 1) = 9 by omega]
        have hpos : 0 < 2 ^ (i + 1) := Nat.pow_pos (by omega)
        have hsd : s / 2 ^ (i + 1) = val30 st base / 2 ^ (i + 1) + 144027 * 2 ^ (9 - (i + 1)) := by
          have h2 : s = val30 st base + (144027 * 2 ^ (9 - (i + 1))) * 2 ^ (i + 1) := by
            simp only [s]; rw [hK0, hp, Nat.mul_assoc]
          rw [h2, Nat.add_mul_div_right _ _ hpos]
        have heven : (144027 * 2 ^ (9 - (i + 1))) % 2 = 0 := by
          have h1 : 9 - (i + 1) = (8 - (i + 1)) + 1 := by omega
          rw [h1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
        rw [hsd, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, hbit (i + 1) (by omega), hlo (i + 1) (by omega) h8]
        rfl
      · by_cases h9eq : i + 1 = 9
        · rw [h9eq]
          have hpos : 0 < 2 ^ 9 := by decide
          have hsd : s / 2 ^ 9 = val30 st base / 2 ^ 9 + 144027 := by
            have : s = val30 st base + 144027 * 2 ^ 9 := by simp [s, K_ROUTER]
            rw [this, Nat.add_mul_div_right _ _ hpos]
          rw [hsd, Nat.add_mod, hbit 9 (by omega), h9]
          rfl
        · have hge10 : 10 ≤ i + 1 := by omega
          have hle28 : i + 1 ≤ 28 := by omega
          have hs0 := hsum (i + 1) hge10 hle28
          simp only [addSumBit, beq_eq_false_iff_ne, ne_eq] at hs0
          have hlt2 : (s / 2 ^ (i + 1)) % 2 < 2 := Nat.mod_lt _ (by omega)
          have hne1 : (s / 2 ^ (i + 1)) % 2 ≠ 1 := hs0
          omega
    have hmod28 := nat_eq_zero_of_bits_zero (s / 2) 28 hsBits
    -- So (val30 + K_ROUTER) % 2^29 ∈ {0, 1}, with val30 ≥ C_ROUTER and val30 < 2^30!
    have hmod29 : s % 2 ^ 29 < 2 := by
      have h1 := Nat.div_add_mod s 2
      have h2 := Nat.div_add_mod (s / 2) (2 ^ 28)
      rw [hmod28, Nat.add_zero] at h2
      have h3 : s = s % 2 + (s / 2 / 2 ^ 28) * 2 ^ 29 := by
        have : 2 * 2 ^ 28 = 2 ^ 29 := by decide
        omega
      have h4 : s % 2 < 2 := Nat.mod_lt _ (by omega)
      have h29 : 2 ≤ 2 ^ 29 := by decide
      have h5 : s % 2 ^ 29 = s % 2 := by
        conv_lhs => rw [h3]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      omega
    have hgeS : 2 ^ 30 ≤ s := by
      have h30 : 2 ^ 30 = 1073741824 := by decide
      simp only [s, C_ROUTER, K_ROUTER] at hge ⊢; omega
    have hltS : s < 2 ^ 30 + 2 ^ 29 := by
      have h30 : 2 ^ 30 = 1073741824 := by decide
      have h29 : 2 ^ 29 = 536870912 := by decide
      simp only [s, K_ROUTER] at hvLt ⊢; omega
    have hdiv29 : s / 2 ^ 29 = 2 := by
      have hpos : 0 < 2 ^ 29 := by decide
      have h29 : 2 ^ 29 = 536870912 := by decide
      have h30 : 2 ^ 30 = 1073741824 := by decide
      have ha : 2 * 2 ^ 29 ≤ s := by omega
      have hb : s < 3 * 2 ^ 29 := by omega
      have h1 := (Nat.le_div_iff_mul_le hpos).mpr ha
      have h2 := (Nat.div_lt_iff_lt_mul hpos).mpr hb
      omega
    have hdm := Nat.div_add_mod s (2 ^ 29)
    have h29 : 2 ^ 29 = 536870912 := by decide
    rw [hdiv29] at hdm
    simp only [s, C_ROUTER, K_ROUTER] at hdm hmod29 ⊢
    omega
  · intro hEq
    have hVal : val30 st base = C_ROUTER ∨ val30 st base = C_ROUTER + 1 := hEq
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hbit 9 (by omega)
      rcases hVal with hv | hv <;> rw [hv] at h <;> cases hst : st (base + 9) <;> simp [hst, C_ROUTER] at h ⊢
    · intro i hi1 hi8
      have h := hbit i (by omega)
      rcases hVal with hv | hv <;> rw [hv] at h
      · have hzero : (C_ROUTER / 2 ^ i) % 2 = 0 := by
          have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        cases hst : st (base + i) <;> simp [hst, hzero] at h ⊢
      · have hzero : ((C_ROUTER + 1) / 2 ^ i) % 2 = 0 := by
          have hi_cases : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
          rcases hi_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        cases hst : st (base + i) <;> simp [hst, hzero] at h ⊢
    · intro k hk1 hk2
      simp only [addSumBit]
      rcases hVal with hv | hv <;> rw [hv]
      · have hs : C_ROUTER + K_ROUTER = 2 ^ 30 := by decide
        rw [hs]
        have hpow : 2 ^ 30 = 2 ^ (30 - k) * 2 ^ k := by rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        rw [hpow, Nat.mul_div_cancel _ hpos]
        have h1 : 30 - k = (29 - k) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_mod_left]; rfl
      · have hs : C_ROUTER + 1 + K_ROUTER = 2 ^ 30 + 1 := by decide
        rw [hs]
        have hpow : 2 ^ 30 = 2 ^ (30 - k) * 2 ^ k := by rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        have hgt1 : 1 < 2 ^ k := by
          have : 2 ^ 10 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk1
          omega
        rw [hpow, Nat.add_comm, Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt hgt1, Nat.zero_add]
        have h1 : 30 - k = (29 - k) + 1 := by omega
        rw [h1, Nat.pow_succ, Nat.mul_mod_left]; rfl
    · simp only [geCPred, decide_eq_true_eq]; omega

private theorem eqm1_iff (st : Nat → Bool) (base : Nat) :
    (st (base + 29) = true ∧
      st (base + 9) = false ∧
      (∀ i, i ≤ 8 → st (base + i) = true) ∧
      (∀ k, 10 ≤ k → k ≤ 28 → addSumBit st base k = true)) ↔
    val30 st base = C_ROUTER - 1 := by
  have hvLt : val30 st base < 2 ^ 30 := valN_lt st base 30
  have hbit : ∀ i < 30, (val30 st base / 2 ^ i) % 2 = if st (base + i) then 1 else 0 :=
    fun i hi => valN_mod_bit st base i 30 hi
  constructor
  · rintro ⟨h29, h9, hlo, hsum⟩
    let s := val30 st base + K_ROUTER
    have hsBits : ∀ i < 29, (s / 2 ^ i) % 2 = 1 := by
      intro i hi
      by_cases h8 : i ≤ 8
      · have hK0 : K_ROUTER = 144027 * 2 ^ 9 := by decide
        have hp : 2 ^ 9 = 2 ^ (9 - i) * 2 ^ i := by rw [← Nat.pow_add, show 9 - i + i = 9 by omega]
        have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
        have hsd : s / 2 ^ i = val30 st base / 2 ^ i + 144027 * 2 ^ (9 - i) := by
          have h1 : s = val30 st base + (144027 * 2 ^ (9 - i)) * 2 ^ i := by
            simp only [s]; rw [hK0, hp, Nat.mul_assoc]
          rw [h1, Nat.add_mul_div_right _ _ hpos]
        have heven : (144027 * 2 ^ (9 - i)) % 2 = 0 := by
          have h1 : 9 - i = (8 - i) + 1 := by omega
          rw [h1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
        rw [hsd, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod, hbit i (by omega), hlo i h8]
        rfl
      · by_cases h9eq : i = 9
        · rw [h9eq]
          have hpos : 0 < 2 ^ 9 := by decide
          have hsd : s / 2 ^ 9 = val30 st base / 2 ^ 9 + 144027 := by
            have : s = val30 st base + 144027 * 2 ^ 9 := by simp [s, K_ROUTER]
            rw [this, Nat.add_mul_div_right _ _ hpos]
          rw [hsd, Nat.add_mod, hbit 9 (by omega), h9]
          rfl
        · have hs1 := hsum i (by omega) (by omega)
          simp only [addSumBit, beq_iff_eq] at hs1
          apply hs1
    have hmod29 := nat_eq_ones_of_bits_one s 29 hsBits
    have h29ge : 2 ^ 29 ≤ val30 st base := by
      have hb := hbit 29 (by omega)
      rw [h29] at hb
      simp only [↓reduceIte] at hb
      have hpos : 0 < 2 ^ 29 := by decide
      have hge1 : 1 ≤ val30 st base / 2 ^ 29 := by omega
      have hmul := (Nat.le_div_iff_mul_le hpos).mp hge1
      omega
    have hdm := Nat.div_add_mod s (2 ^ 29)
    rw [hmod29] at hdm
    have hltS : s < 2 ^ 30 + K_ROUTER := by simp [s]; omega
    have hgeS : 2 ^ 29 + K_ROUTER ≤ s := by simp [s]; omega
    have hdiv1 : s / 2 ^ 29 = 1 := by
      have hpos : 0 < 2 ^ 29 := by decide
      have h1 : 1 * 2 ^ 29 ≤ s := by simp [K_ROUTER] at hgeS; omega
      have h2 : s < 2 * 2 ^ 29 := by
        --Wait: if s/2^29 = 2, then s = 2*2^29 + (2^29 - 1) = 3*2^29 - 1 > 2^30 + K_ROUTER!
        have hdm2 := Nat.div_add_mod s (2 ^ 29)
        rw [hmod29] at hdm2
        simp [K_ROUTER] at hltS
        omega
      have ha := (Nat.le_div_iff_mul_le hpos).mpr h1
      have hb := (Nat.div_lt_iff_lt_mul hpos).mpr h2
      omega
    rw [hdiv1] at hdm
    simp only [s, C_ROUTER, K_ROUTER] at hdm ⊢
    omega
  · intro hv
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h := hbit 29 (by omega)
      rw [hv] at h; cases hst : st (base + 29) <;> simp [hst, C_ROUTER] at h ⊢
    · have h := hbit 9 (by omega)
      rw [hv] at h; cases hst : st (base + 9) <;> simp [hst, C_ROUTER] at h ⊢
    · intro i hi8
      have h := hbit i (by omega)
      rw [hv] at h
      have hone : ((C_ROUTER - 1) / 2 ^ i) % 2 = 1 := by
        have hic : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
        rcases hic with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      cases hst : st (base + i) <;> simp [hst, hone] at h ⊢
    · intro k hk1 hk2
      simp only [addSumBit, hv]
      have hs : C_ROUTER - 1 + K_ROUTER = 2 ^ 30 - 1 := by decide
      rw [hs]
      have h1 : (2 ^ 30 - 1) / 2 ^ k = 2 ^ (30 - k) - 1 := by
        have hpow : 2 ^ 30 = 2 ^ (30 - k) * 2 ^ k := by rw [← Nat.pow_add, show 30 - k + k = 30 by omega]
        have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
        have hge1 : 1 ≤ 2 ^ (30 - k) := Nat.pow_pos (by omega)
        have hlo : (2 ^ (30 - k) - 1) * 2 ^ k ≤ 2 ^ 30 - 1 := by
          rw [Nat.sub_mul, Nat.one_mul, ← hpow]; omega
        have hhi : 2 ^ 30 - 1 < 2 ^ (30 - k) * 2 ^ k := by rw [← hpow]; omega
        have ha := (Nat.le_div_iff_mul_le hpos).mpr hlo
        have hb := (Nat.div_lt_iff_lt_mul hpos).mpr hhi
        omega
      rw [h1]
      have hodd : (2 ^ (30 - k) - 1) % 2 = 1 := by
        have h2 : 30 - k = (29 - k) + 1 := by omega
        have hp : 0 < 2 ^ (29 - k) := Nat.pow_pos (by omega)
        rw [h2, Nat.pow_succ]; omega
      rw [hodd]; rfl

private theorem carry29_false_of_all_ones (st : Nat → Bool) (base : Nat)
    (h9 : st (base + 9) = false)
    (hlo : ∀ i ≤ 8, st (base + i) = true)
    (hsum : ∀ k, 10 ≤ k → k ≤ 28 → addSumBit st base k = true) :
    addCarry st base 29 = false := by
  let s := val30 st base + K_ROUTER
  have hsBits : ∀ i < 29, (s / 2 ^ i) % 2 = 1 := by
    intro i hi
    by_cases h8 : i ≤ 8
    · have hK0 : K_ROUTER = 144027 * 2 ^ 9 := by decide
      have hp : 2 ^ 9 = 2 ^ (9 - i) * 2 ^ i := by rw [← Nat.pow_add, show 9 - i + i = 9 by omega]
      have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
      have hsd : s / 2 ^ i = val30 st base / 2 ^ i + 144027 * 2 ^ (9 - i) := by
        have h1 : s = val30 st base + (144027 * 2 ^ (9 - i)) * 2 ^ i := by
          simp only [s]; rw [hK0, hp, Nat.mul_assoc]
        rw [h1, Nat.add_mul_div_right _ _ hpos]
      have heven : (144027 * 2 ^ (9 - i)) % 2 = 0 := by
        have h1 : 9 - i = (8 - i) + 1 := by omega
        rw [h1, Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
      rw [hsd, Nat.add_mod, heven, Nat.add_zero, Nat.mod_mod]
      simp only [val30, valN_mod_bit st base i 30 (by omega), hlo i h8]
      rfl
    · by_cases h9eq : i = 9
      · rw [h9eq]
        have hpos : 0 < 2 ^ 9 := by decide
        have hsd : s / 2 ^ 9 = val30 st base / 2 ^ 9 + 144027 := by
          have : s = val30 st base + 144027 * 2 ^ 9 := by simp [s, K_ROUTER]
          rw [this, Nat.add_mul_div_right _ _ hpos]
        rw [hsd, Nat.add_mod]
        simp only [val30, valN_mod_bit st base 9 30 (by omega), h9]
        rfl
      · have hs1 := hsum i (by omega) (by omega)
        simp only [addSumBit, beq_iff_eq] at hs1; apply hs1
  have hmod29 := nat_eq_ones_of_bits_one s 29 hsBits
  have hVmod := val30_mod_eq st base 29 (by omega)
  have hKmod : K_ROUTER % 2 ^ 29 = K_ROUTER := by decide
  have hSmod : (valN st base 29 + K_ROUTER) % 2 ^ 29 = 2 ^ 29 - 1 := by
    rw [← hVmod, Nat.mod_add_mod]
    apply hmod29
  have hVlt := valN_lt st base 29
  simp only [addCarry, hKmod, decide_eq_false_iff_not]
  have hKlt : K_ROUTER < 2 ^ 27 := by decide
  have h29 : 2 ^ 29 = 536870912 := by decide
  have h27 : 2 ^ 27 = 134217728 := by decide
  omega

private theorem x_eq01_of_chain (st : Nat → Bool)
    (h181 : st 181 = geCPred (val30 st 2))
    (h187 : st 187 = (!st 3 && !st 4))
    (h225 : st 225 = (st 187 && xEq29Chain.all (fun s => st s.2.1 ^^ s.2.2)))
    (hXs : ∀ step ∈ xAdderSteps, (st step.sOut ^^ step.sOutInv) = addSumBit st 2 step.k) :
    (st 181 && st 225) = decide (val30 st 2 = C_ROUTER ∨ val30 st 2 = C_ROUTER + 1) := by
  have s10 := hXs ⟨10, 481, true, 171, true⟩ (by decide)
  have s11 := hXs ⟨11, 486, false, 167, false⟩ (by decide)
  have s12 := hXs ⟨12, 493, true, 166, true⟩ (by decide)
  have s13 := hXs ⟨13, 498, true, 163, true⟩ (by decide)
  have s14 := hXs ⟨14, 504, false, 159, false⟩ (by decide)
  have s15 := hXs ⟨15, 515, false, 158, true⟩ (by decide)
  have s16 := hXs ⟨16, 518, true, 155, true⟩ (by decide)
  have s17 := hXs ⟨17, 523, false, 151, false⟩ (by decide)
  have s18 := hXs ⟨18, 530, true, 150, true⟩ (by decide)
  have s19 := hXs ⟨19, 535, false, 146, false⟩ (by decide)
  have s20 := hXs ⟨20, 546, false, 145, true⟩ (by decide)
  have s21 := hXs ⟨21, 66, true, 142, true⟩ (by decide)
  have s22 := hXs ⟨22, 67, true, 72, true⟩ (by decide)
  have s23 := hXs ⟨23, 74, false, 79, false⟩ (by decide)
  have s24 := hXs ⟨24, 87, false, 86, true⟩ (by decide)
  have s25 := hXs ⟨25, 95, false, 94, true⟩ (by decide)
  have s26 := hXs ⟨26, 98, true, 102, true⟩ (by decide)
  have s27 := hXs ⟨27, 104, false, 109, false⟩ (by decide)
  have s28 := hXs ⟨28, 117, false, 116, true⟩ (by decide)
  clear hXs
  simp only [Bool.xor_true, Bool.xor_false] at s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← eq29_iff st 2, h225, h187, h181]
  simp only [xEq29Chain, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, Bool.xor_true,
             Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨by grind, ?_, ?_, by grind⟩
    · intro i hi1 hi8
      have hc : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    · intro k hk1 hk2
      have hc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
  · rintro ⟨h9, hlo, hsum, hge⟩
    have hi1 := hlo 1 (by omega) (by omega); have hi2 := hlo 2 (by omega) (by omega)
    have hi3 := hlo 3 (by omega) (by omega); have hi4 := hlo 4 (by omega) (by omega)
    have hi5 := hlo 5 (by omega) (by omega); have hi6 := hlo 6 (by omega) (by omega)
    have hi7 := hlo 7 (by omega) (by omega); have hi8 := hlo 8 (by omega) (by omega)
    have hk10 := hsum 10 (by omega) (by omega); have hk11 := hsum 11 (by omega) (by omega)
    have hk12 := hsum 12 (by omega) (by omega); have hk13 := hsum 13 (by omega) (by omega)
    have hk14 := hsum 14 (by omega) (by omega); have hk15 := hsum 15 (by omega) (by omega)
    have hk16 := hsum 16 (by omega) (by omega); have hk17 := hsum 17 (by omega) (by omega)
    have hk18 := hsum 18 (by omega) (by omega); have hk19 := hsum 19 (by omega) (by omega)
    have hk20 := hsum 20 (by omega) (by omega); have hk21 := hsum 21 (by omega) (by omega)
    have hk22 := hsum 22 (by omega) (by omega); have hk23 := hsum 23 (by omega) (by omega)
    have hk24 := hsum 24 (by omega) (by omega); have hk25 := hsum 25 (by omega) (by omega)
    have hk26 := hsum 26 (by omega) (by omega); have hk27 := hsum 27 (by omega) (by omega)
    have hk28 := hsum 28 (by omega) (by omega)
    grind

private theorem y_eq01_of_chain (st : Nat → Bool)
    (h267 : st 267 = geCPred (val30 st 32))
    (h419 : st 419 = (!st 33 && !st 34))
    (h457 : st 457 = (st 419 && yEq29Chain.all (fun s => st s.2.1 ^^ s.2.2)))
    (hYs : ∀ step ∈ yAdderSteps, (st step.sOut ^^ step.sOutInv) = addSumBit st 32 step.k) :
    (st 267 && st 457) = decide (val30 st 32 = C_ROUTER ∨ val30 st 32 = C_ROUTER + 1) := by
  have s10 := hYs ⟨10, 230, true, 278, true⟩ (by decide)
  have s11 := hYs ⟨11, 232, false, 283, false⟩ (by decide)
  have s12 := hYs ⟨12, 235, true, 287, true⟩ (by decide)
  have s13 := hYs ⟨13, 237, true, 292, true⟩ (by decide)
  have s14 := hYs ⟨14, 239, false, 297, false⟩ (by decide)
  have s15 := hYs ⟨15, 240, false, 304, true⟩ (by decide)
  have s16 := hYs ⟨16, 243, true, 308, true⟩ (by decide)
  have s17 := hYs ⟨17, 245, false, 313, false⟩ (by decide)
  have s18 := hYs ⟨18, 248, true, 317, true⟩ (by decide)
  have s19 := hYs ⟨19, 250, false, 322, false⟩ (by decide)
  have s20 := hYs ⟨20, 251, false, 329, true⟩ (by decide)
  have s21 := hYs ⟨21, 254, true, 333, true⟩ (by decide)
  have s22 := hYs ⟨22, 256, true, 338, true⟩ (by decide)
  have s23 := hYs ⟨23, 258, false, 343, false⟩ (by decide)
  have s24 := hYs ⟨24, 259, false, 350, true⟩ (by decide)
  have s25 := hYs ⟨25, 260, false, 357, true⟩ (by decide)
  have s26 := hYs ⟨26, 263, true, 361, true⟩ (by decide)
  have s27 := hYs ⟨27, 265, false, 366, false⟩ (by decide)
  have s28 := hYs ⟨28, 266, false, 373, true⟩ (by decide)
  clear hYs
  simp only [Bool.xor_true, Bool.xor_false] at s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← eq29_iff st 32, h457, h419, h267]
  simp only [yEq29Chain, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, Bool.xor_true,
             Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨by grind, ?_, ?_, by grind⟩
    · intro i hi1 hi8
      have hc : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    · intro k hk1 hk2
      have hc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
  · rintro ⟨h9, hlo, hsum, hge⟩
    have hi1 := hlo 1 (by omega) (by omega); have hi2 := hlo 2 (by omega) (by omega)
    have hi3 := hlo 3 (by omega) (by omega); have hi4 := hlo 4 (by omega) (by omega)
    have hi5 := hlo 5 (by omega) (by omega); have hi6 := hlo 6 (by omega) (by omega)
    have hi7 := hlo 7 (by omega) (by omega); have hi8 := hlo 8 (by omega) (by omega)
    have hk10 := hsum 10 (by omega) (by omega); have hk11 := hsum 11 (by omega) (by omega)
    have hk12 := hsum 12 (by omega) (by omega); have hk13 := hsum 13 (by omega) (by omega)
    have hk14 := hsum 14 (by omega) (by omega); have hk15 := hsum 15 (by omega) (by omega)
    have hk16 := hsum 16 (by omega) (by omega); have hk17 := hsum 17 (by omega) (by omega)
    have hk18 := hsum 18 (by omega) (by omega); have hk19 := hsum 19 (by omega) (by omega)
    have hk20 := hsum 20 (by omega) (by omega); have hk21 := hsum 21 (by omega) (by omega)
    have hk22 := hsum 22 (by omega) (by omega); have hk23 := hsum 23 (by omega) (by omega)
    have hk24 := hsum 24 (by omega) (by omega); have hk25 := hsum 25 (by omega) (by omega)
    have hk26 := hsum 26 (by omega) (by omega); have hk27 := hsum 27 (by omega) (by omega)
    have hk28 := hsum 28 (by omega) (by omega)
    grind

private theorem y_eqm1_of_chain (st : Nat → Bool)
    (h375 : st 375 = (st 32 && !st 41))
    (h416 : st 416 = (st 375 && yEqm1Chain.all (fun s => st s.2.1 ^^ s.2.2)))
    (hYs : ∀ step ∈ yAdderSteps, (st step.sOut ^^ step.sOutInv) = addSumBit st 32 step.k) :
    st 416 = decide (val30 st 32 = C_ROUTER - 1) := by
  have s10 := hYs ⟨10, 230, true, 278, true⟩ (by decide)
  have s11 := hYs ⟨11, 232, false, 283, false⟩ (by decide)
  have s12 := hYs ⟨12, 235, true, 287, true⟩ (by decide)
  have s13 := hYs ⟨13, 237, true, 292, true⟩ (by decide)
  have s14 := hYs ⟨14, 239, false, 297, false⟩ (by decide)
  have s15 := hYs ⟨15, 240, false, 304, true⟩ (by decide)
  have s16 := hYs ⟨16, 243, true, 308, true⟩ (by decide)
  have s17 := hYs ⟨17, 245, false, 313, false⟩ (by decide)
  have s18 := hYs ⟨18, 248, true, 317, true⟩ (by decide)
  have s19 := hYs ⟨19, 250, false, 322, false⟩ (by decide)
  have s20 := hYs ⟨20, 251, false, 329, true⟩ (by decide)
  have s21 := hYs ⟨21, 254, true, 333, true⟩ (by decide)
  have s22 := hYs ⟨22, 256, true, 338, true⟩ (by decide)
  have s23 := hYs ⟨23, 258, false, 343, false⟩ (by decide)
  have s24 := hYs ⟨24, 259, false, 350, true⟩ (by decide)
  have s25 := hYs ⟨25, 260, false, 357, true⟩ (by decide)
  have s26 := hYs ⟨26, 263, true, 361, true⟩ (by decide)
  have s27 := hYs ⟨27, 265, false, 366, false⟩ (by decide)
  have s28 := hYs ⟨28, 266, false, 373, true⟩ (by decide)
  clear hYs
  simp only [Bool.xor_true, Bool.xor_false] at s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← eqm1_iff st 32, h416, h375]
  simp only [yEqm1Chain, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, Bool.xor_true,
             Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨by grind, by grind, ?_, ?_⟩
    · intro i hi8
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    · intro k hk1 hk2
      have hc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
  · rintro ⟨h29, h9, hlo, hsum⟩
    have hi0 := hlo 0 (by omega); have hi1 := hlo 1 (by omega); have hi2 := hlo 2 (by omega)
    have hi3 := hlo 3 (by omega); have hi4 := hlo 4 (by omega); have hi5 := hlo 5 (by omega)
    have hi6 := hlo 6 (by omega); have hi7 := hlo 7 (by omega); have hi8 := hlo 8 (by omega)
    have hk10 := hsum 10 (by omega) (by omega); have hk11 := hsum 11 (by omega) (by omega)
    have hk12 := hsum 12 (by omega) (by omega); have hk13 := hsum 13 (by omega) (by omega)
    have hk14 := hsum 14 (by omega) (by omega); have hk15 := hsum 15 (by omega) (by omega)
    have hk16 := hsum 16 (by omega) (by omega); have hk17 := hsum 17 (by omega) (by omega)
    have hk18 := hsum 18 (by omega) (by omega); have hk19 := hsum 19 (by omega) (by omega)
    have hk20 := hsum 20 (by omega) (by omega); have hk21 := hsum 21 (by omega) (by omega)
    have hk22 := hsum 22 (by omega) (by omega); have hk23 := hsum 23 (by omega) (by omega)
    have hk24 := hsum 24 (by omega) (by omega); have hk25 := hsum 25 (by omega) (by omega)
    have hk26 := hsum 26 (by omega) (by omega); have hk27 := hsum 27 (by omega) (by omega)
    have hk28 := hsum 28 (by omega) (by omega)
    grind

private theorem x_eqm1_of_chain (st : Nat → Bool)
    (h124 : (!st 124) = (st 31 ^^ addCarry st 2 29))
    (h127 : st 127 = (!st 11 && !st 124))
    (h180 : st 180 = (st 127 && xEqm1Chain.all (fun s => st s.2.1 ^^ s.2.2)))
    (hXs : ∀ step ∈ xAdderSteps, (st step.sOut ^^ step.sOutInv) = addSumBit st 2 step.k) :
    st 180 = decide (val30 st 2 = C_ROUTER - 1) := by
  have s10 := hXs ⟨10, 481, true, 171, true⟩ (by decide)
  have s11 := hXs ⟨11, 486, false, 167, false⟩ (by decide)
  have s12 := hXs ⟨12, 493, true, 166, true⟩ (by decide)
  have s13 := hXs ⟨13, 498, true, 163, true⟩ (by decide)
  have s14 := hXs ⟨14, 504, false, 159, false⟩ (by decide)
  have s15 := hXs ⟨15, 515, false, 158, true⟩ (by decide)
  have s16 := hXs ⟨16, 518, true, 155, true⟩ (by decide)
  have s17 := hXs ⟨17, 523, false, 151, false⟩ (by decide)
  have s18 := hXs ⟨18, 530, true, 150, true⟩ (by decide)
  have s19 := hXs ⟨19, 535, false, 146, false⟩ (by decide)
  have s20 := hXs ⟨20, 546, false, 145, true⟩ (by decide)
  have s21 := hXs ⟨21, 66, true, 142, true⟩ (by decide)
  have s22 := hXs ⟨22, 67, true, 72, true⟩ (by decide)
  have s23 := hXs ⟨23, 74, false, 79, false⟩ (by decide)
  have s24 := hXs ⟨24, 87, false, 86, true⟩ (by decide)
  have s25 := hXs ⟨25, 95, false, 94, true⟩ (by decide)
  have s26 := hXs ⟨26, 98, true, 102, true⟩ (by decide)
  have s27 := hXs ⟨27, 104, false, 109, false⟩ (by decide)
  have s28 := hXs ⟨28, 117, false, 116, true⟩ (by decide)
  clear hXs
  simp only [Bool.xor_true, Bool.xor_false] at s10 s11 s12 s13 s14 s15 s16 s17 s18 s19 s20 s21 s22 s23 s24 s25 s26 s27 s28
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, ← eqm1_iff st 2, h180, h127]
  simp only [xEqm1Chain, List.all_cons, List.all_nil, Bool.and_true, Bool.xor_false, Bool.xor_true,
             Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    have h9 : st 11 = false := by grind
    have hlo : ∀ i ≤ 8, st (2 + i) = true := by
      intro i hi8
      have hc : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    have hsum : ∀ k, 10 ≤ k → k ≤ 28 → addSumBit st 2 k = true := by
      intro k hk1 hk2
      have hc : k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨
                k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 ∨ k = 26 ∨ k = 27 ∨ k = 28 := by omega
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                     rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> grind
    have hc29 := carry29_false_of_all_ones st 2 h9 hlo hsum
    have h31 : st 31 = true := by rw [hc29, Bool.xor_false] at h124; grind
    refine ⟨h31, h9, hlo, hsum⟩
  · rintro ⟨h29, h9, hlo, hsum⟩
    have hc29 := carry29_false_of_all_ones st 2 h9 hlo hsum
    have h124f : st 124 = false := by rw [hc29, Bool.xor_false, h29] at h124; grind
    have hi0 := hlo 0 (by omega); have hi1 := hlo 1 (by omega); have hi2 := hlo 2 (by omega)
    have hi3 := hlo 3 (by omega); have hi4 := hlo 4 (by omega); have hi5 := hlo 5 (by omega)
    have hi6 := hlo 6 (by omega); have hi7 := hlo 7 (by omega); have hi8 := hlo 8 (by omega)
    have hk10 := hsum 10 (by omega) (by omega); have hk11 := hsum 11 (by omega) (by omega)
    have hk12 := hsum 12 (by omega) (by omega); have hk13 := hsum 13 (by omega) (by omega)
    have hk14 := hsum 14 (by omega) (by omega); have hk15 := hsum 15 (by omega) (by omega)
    have hk16 := hsum 16 (by omega) (by omega); have hk17 := hsum 17 (by omega) (by omega)
    have hk18 := hsum 18 (by omega) (by omega); have hk19 := hsum 19 (by omega) (by omega)
    have hk20 := hsum 20 (by omega) (by omega); have hk21 := hsum 21 (by omega) (by omega)
    have hk22 := hsum 22 (by omega) (by omega); have hk23 := hsum 23 (by omega) (by omega)
    have hk24 := hsum 24 (by omega) (by omega); have hk25 := hsum 25 (by omega) (by omega)
    have hk26 := hsum 26 (by omega) (by omega); have hk27 := hsum 27 (by omega) (by omega)
    have hk28 := hsum 28 (by omega) (by omega)
    grind

private theorem router_base_spec (env : NetEnv) (hv : epfl_router_base.valid env)
    (p : Port) (hp : p ∈ epfl_router_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = routerPortSpec p (env t) := by
  have hS := router_base_struct_ok
  simp only [checkRouterBaseStruct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hXadd, h181⟩, h124⟩, h187⟩, hX29⟩, h127⟩, hXm1⟩,
           hYadd⟩, h267⟩, h419⟩, hY29⟩, h375⟩, hYm1⟩,
           h184⟩, h227⟩, h459⟩, h62⟩, h473⟩, h64⟩, h269⟩, h274⟩, h464⟩, h63⟩, hPorts⟩ := hS
  -- 1. X adder soundness
  have hX10 : (env t 11 ^^ false) = addCarry (env t) 2 10 := by
    simp only [Bool.xor_false, addCarry_10]
  have ⟨hXsums, hXlast⟩ := checkAdderChain_sound hv t xAdderSteps 10 (11, false) hX10 hXadd
  have h117 : env t 117 = addCarry (env t) 2 29 := by
    have h := hXlast ⟨28, 117, false, 116, true⟩ (by rfl)
    simpa [show 10 + xAdderSteps.length = 29 by decide] using h
  have h181v : env t 181 = geCPred (val30 (env t) 2) := by
    have h := checkCone2_sound hv t h181
    simp only [evalBitAt] at h
    rw [h, h117, ← addCarry_30_eq_geC (env t) 2, addCarry_step (env t) 2 29]
    have hK29 : ((K_ROUTER / 2 ^ 29) % 2 == 1) = false := by decide
    simp only [show 2 + 29 = 31 by omega, hK29, Bool.and_false, Bool.or_false]
    cases env t 31 <;> cases addCarry (env t) 2 29 <;> rfl
  have h124v : (!env t 124) = (env t 31 ^^ addCarry (env t) 2 29) := by
    have h := checkCone2_sound hv t h124
    simp only [evalBitAt] at h
    rw [h, h117]; cases env t 31 <;> cases addCarry (env t) 2 29 <;> rfl
  -- 2. Y adder soundness
  have hY10 : (env t 41 ^^ false) = addCarry (env t) 32 10 := by
    simp only [Bool.xor_false, addCarry_10]
  have ⟨hYsums, hYlast⟩ := checkAdderChain_sound hv t yAdderSteps 10 (41, false) hY10 hYadd
  have h266 : env t 266 = addCarry (env t) 32 29 := by
    have h := hYlast ⟨28, 266, false, 373, true⟩ (by rfl)
    simpa [show 10 + yAdderSteps.length = 29 by decide] using h
  have h267v : env t 267 = geCPred (val30 (env t) 32) := by
    have h := checkCone2_sound hv t h267
    simp only [evalBitAt] at h
    rw [h, h266, ← addCarry_30_eq_geC (env t) 32, addCarry_step (env t) 32 29]
    have hK29 : ((K_ROUTER / 2 ^ 29) % 2 == 1) = false := by decide
    simp only [show 32 + 29 = 61 by omega, hK29, Bool.and_false, Bool.or_false]
    cases env t 61 <;> cases addCarry (env t) 32 29 <;> rfl
  -- 3. X & Y eq29 / eqm1 chains
  have h187v := checkCone2_sound hv t h187; simp only [evalBitAt] at h187v
  have h225v := checkAndChain_sound hv t xEq29Chain (187, false) hX29 (225, 11, false) (by rfl)
  have h127v := checkCone2_sound hv t h127; simp only [evalBitAt] at h127v
  have h180v := checkAndChain_sound hv t xEqm1Chain (127, false) hXm1 (180, 2, false) (by rfl)
  have h419v := checkCone2_sound hv t h419; simp only [evalBitAt] at h419v
  have h457v := checkAndChain_sound hv t yEq29Chain (419, false) hY29 (457, 41, false) (by rfl)
  have h375v := checkCone2_sound hv t h375; simp only [evalBitAt] at h375v
  have h416v := checkAndChain_sound hv t yEqm1Chain (375, false) hYm1 (416, 33, false) (by rfl)
  have hXeq01 := x_eq01_of_chain (env t) h181v h187v (by simpa using h225v) hXsums
  have hYeq01 := y_eq01_of_chain (env t) h267v h419v (by simpa using h457v) hYsums
  have hYeqm1 := y_eqm1_of_chain (env t) h375v (by simpa using h416v) hYsums
  have hXeqm1 := x_eqm1_of_chain (env t) h124v h127v (by simpa using h180v) hXsums
  -- 4. Combine top-level outputs n62, n63, n64
  have h184v := checkCone2_sound hv t h184; simp only [evalBitAt] at h184v
  have h227v := checkCone2_sound hv t h227; simp only [evalBitAt] at h227v
  have h459v := checkCone2_sound hv t h459; simp only [evalBitAt] at h459v
  have h62v  := checkCone2_sound hv t h62;  simp only [evalBitAt] at h62v
  have h473v := checkCone3_sound hv t h473; simp only [evalBitAt] at h473v
  have h64v  := checkCone3_sound hv t h64;  simp only [evalBitAt] at h64v
  have h269v := checkCone2_sound hv t h269; simp only [evalBitAt] at h269v
  have h274v := checkCone3_sound hv t h274; simp only [evalBitAt] at h274v
  have h464v := checkCone3_sound hv t h464; simp only [evalBitAt] at h464v
  have h63v  := checkCone4_sound hv t h63;  simp only [evalBitAt] at h63v
  have hP := hPorts p hp
  clear hXadd h181 h124 h187 hX29 h127 hXm1 hYadd h267 h419 hY29 h375 hYm1
        h184 h227 h459 h62 h473 h64 h269 h274 h464 h63 hPorts
        hX10 hXsums hXlast h117 h124v hY10 hYsums hYlast h266
        h187v h225v h127v h180v h419v h457v h375v h416v hv
  have hx0 : env t 2 = (val30 (env t) 2 % 2 == 1) := by
    have h := val30_bit_eq (env t) 2 0 (by omega); simpa using h.symm
  have hy0 : env t 32 = (val30 (env t) 32 % 2 == 1) := by
    have h := val30_bit_eq (env t) 32 0 (by omega); simpa using h.symm
  have h184_eq : env t 184 = decide (val30 (env t) 2 < C_ROUTER - 1) := by
    rw [h184v, hXeqm1, h181v]; simp only [geCPred, C_ROUTER]; grind
  have h227_eq : env t 227 = decide (C_ROUTER + 2 ≤ val30 (env t) 2) := by
    have : env t 227 = (env t 181 && !(env t 181 && env t 225)) := by
      rw [h227v]; cases env t 181 <;> cases env t 225 <;> rfl
    rw [this, hXeq01, h181v]; simp only [geCPred, C_ROUTER]; grind
  have h459_eq : env t 459 = decide (C_ROUTER + 2 ≤ val30 (env t) 32) := by
    have : env t 459 = (env t 267 && !(env t 267 && env t 457)) := by
      rw [h459v]; cases env t 267 <;> cases env t 457 <;> rfl
    rw [this, hYeq01, h267v]; simp only [geCPred, C_ROUTER]; grind
  have h62_eq : env t 62 = routerOut0 (val30 (env t) 2) := by
    rw [h62v, h184_eq, h227_eq]; simp only [routerOut0, in3Pred, C_ROUTER]; grind
  have h64_eq : env t 64 = routerOut2 (val30 (env t) 2) (val30 (env t) 32) := by
    rw [h64v, h62_eq, h459_eq, h473v, h267v, hx0, hy0]
    simp only [routerOut0, routerOut2, in3Pred, geCPred, C_ROUTER]
    grind
  have h63_eq : env t 63 = routerOut1 (val30 (env t) 2) (val30 (env t) 32) := by
    rw [h63v, h227_eq, h269v, h184_eq, h464v, h274v, hYeqm1, h459_eq, h267v, hx0, hy0]
    simp only [routerOut1, in3Pred, geCPred, C_ROUTER]
    have hpx : val30 (env t) 2 % 2 < 2 := Nat.mod_lt _ (by omega)
    have hpy : val30 (env t) 32 % 2 < 2 := Nat.mod_lt _ (by omega)
    have hnx : (val30 (env t) 2 % 2 == 0) = !(val30 (env t) 2 % 2 == 1) := by
      cases h : val30 (env t) 2 % 2 with
      | zero => rfl
      | succ m =>
        have hm : m = 0 := by omega
        subst hm; rfl
    have hny : (val30 (env t) 32 % 2 == 0) = !(val30 (env t) 32 % 2 == 1) := by
      cases h : val30 (env t) 32 % 2 with
      | zero => rfl
      | succ m =>
        have hm : m = 0 := by omega
        subst hm; rfl
    rw [hnx, hny]
    grind
  rcases hP with hB | hB | hB | hB
  · have h := evalBitsW_port_singleton_eq hB (show evalBitAt (env t) (.net 62) = routerOut0 (val30 (env t) 2) from h62_eq)
    simpa [routerPortSpec, hB] using h
  · have h := evalBitsW_port_singleton_eq hB (show evalBitAt (env t) (.net 63) = routerOut1 (val30 (env t) 2) (val30 (env t) 32) from h63_eq)
    simpa [routerPortSpec, hB] using h
  · have h := evalBitsW_port_singleton_eq hB (show evalBitAt (env t) (.net 64) = routerOut2 (val30 (env t) 2) (val30 (env t) 32) from h64_eq)
    simpa [routerPortSpec, hB] using h
  · have h := evalBitsW_port_singleton_eq hB (show evalBitAt (env t) .zero = false from rfl)
    simpa [routerPortSpec, hB] using h

/-! ## 6. Verified Proof for `epfl_router_opt` (6-Bit Chunk Arithmetic) -/

private def optWires : CoordWires × CoordWires :=
  (buildRouterAig 552).1

private def pack3b (b0 b1 b2 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0)

private def pack5b (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
  8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0)

private def pack6b (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  pack5b b0 b1 b2 b3 b4 + 32 * (if b5 then 1 else 0)

private def checkCoordOpt (depth : Nat) (tr : BitTrie (Option Cell)) (base : Nat) (w : CoordWires) : Bool :=
  checkCone3 depth tr 6 (.net (base + 27)) (.net (base + 28)) (.net (base + 29)) (.net w.eqTop)
    (fun a b c => decide (pack3b a b c = 7)) &&
  checkCone6 depth tr 12 (.net (base + 21)) (.net (base + 22)) (.net (base + 23))
    (.net (base + 24)) (.net (base + 25)) (.net (base + 26)) (.net w.gt2)
    (fun b0 b1 b2 b3 b4 b5 => decide (28 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone6 depth tr 12 (.net (base + 21)) (.net (base + 22)) (.net (base + 23))
    (.net (base + 24)) (.net (base + 25)) (.net (base + 26)) (.net w.eq2)
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 28)) &&
  checkCone6 depth tr 12 (.net (base + 15)) (.net (base + 16)) (.net (base + 17))
    (.net (base + 18)) (.net (base + 19)) (.net (base + 20)) (.net w.gt1)
    (fun b0 b1 b2 b3 b4 b5 => decide (53 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone6 depth tr 12 (.net (base + 15)) (.net (base + 16)) (.net (base + 17))
    (.net (base + 18)) (.net (base + 19)) (.net (base + 20)) (.net w.eq1)
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 53)) &&
  checkCone6 depth tr 12 (.net (base + 9)) (.net (base + 10)) (.net (base + 11))
    (.net (base + 12)) (.net (base + 13)) (.net (base + 14)) (.net w.ge0)
    (fun b0 b1 b2 b3 b4 b5 => decide (37 ≤ pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone5 depth tr 12 (.net (base + 10)) (.net (base + 11)) (.net (base + 12))
    (.net (base + 13)) (.net (base + 14)) (.net w.eq0)
    (fun b0 b1 b2 b3 b4 => decide (pack5b b0 b1 b2 b3 b4 = 18)) &&
  checkCone5 depth tr 12 (.net (base + 5)) (.net (base + 6)) (.net (base + 7))
    (.net (base + 8)) (.net (base + 9)) (.net w.loA)
    (fun b5 b6 b7 b8 b9 => if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)) &&
  checkCone6 depth tr 12 (.net (base + 0)) (.net (base + 1)) (.net (base + 2))
    (.net (base + 3)) (.net (base + 4)) (.net (base + 9)) (.net w.loB)
    (fun b0 b1 b2 b3 b4 b9 => if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4)) &&
  checkCone6 depth tr 14 (.net w.eqTop) (.net w.gt2) (.net w.eq2)
    (.net w.gt1) (.net w.eq1) (.net w.ge0) (.net w.geC)
    (fun et g2 e2 g1 e1 g0 => et && (g2 || (e2 && (g1 || (e1 && g0))))) &&
  checkCone6 depth tr 10 (.net w.eqTop) (.net w.eq2) (.net w.eq1)
    (.net w.eq0) (.net w.loA) (.net w.loB) (.net w.in3)
    (fun et e2 e1 e0 la lb => et && e2 && e1 && e0 && la && lb)

private def checkRouterOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  let (wx, wy) := optWires
  checkCoordOpt 10 tr 2 wx &&
  checkCoordOpt 10 tr 32 wy &&
  checkCone1 10 tr 2 (.net wx.in3) (.net 62) (fun x => !x) &&
  checkCone6 10 tr 16 (.net wx.in3) (.net wx.geC) (.net wy.in3) (.net wy.geC) (.net 2) (.net 32) (.net 63)
    (fun xi xg yi yg x0 y0 => (!xg || xi) && ((!xi) || ((!(yi && !x0) || !y0) && ((yi && !x0) || !yg)))) &&
  checkCone5 10 tr 10 (.net wx.in3) (.net wy.in3) (.net wy.geC) (.net 2) (.net 32) (.net 64)
    (fun xi yi yg x0 y0 => xi && yg && (!yi || (x0 && y0)))

set_option maxRecDepth 32768 in
private theorem router_opt_struct_ok : checkRouterOptStruct epfl_router_opt = true := by
  decide

private theorem mul_ite_one (c : Nat) (b : Bool) :
    c * (if b then 1 else 0) = if b then c else 0 := by
  cases b <;> simp

private theorem valN_add (st : Nat → Bool) (base k m : Nat) :
    valN st base (k + m) = valN st base k + 2 ^ k * valN st (base + k) m := by
  induction m with
  | zero => simp [valN]
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, valN, valN, ih, Nat.mul_add,
        show base + k + m = base + (k + m) by omega]
    cases st (base + (k + m)) <;> simp [Nat.pow_add] <;> omega

private theorem valN3_eq_pack3 (st : Nat → Bool) (base : Nat) :
    valN st base 3 = pack3b (st (base + 0)) (st (base + 1)) (st (base + 2)) := by
  simp only [valN, pack3b, mul_ite_one]
  simp only [show 2 ^ 0 = 1 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide]
  omega

private theorem valN6_eq_pack6 (st : Nat → Bool) (base : Nat) :
    valN st base 6 = pack6b (st (base + 0)) (st (base + 1)) (st (base + 2))
      (st (base + 3)) (st (base + 4)) (st (base + 5)) := by
  simp only [valN, pack6b, pack5b, mul_ite_one]
  simp only [show 2 ^ 0 = 1 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide,
             show 2 ^ 3 = 8 by decide, show 2 ^ 4 = 16 by decide, show 2 ^ 5 = 32 by decide]
  omega

private theorem pack3b_lt (b0 b1 b2 : Bool) : pack3b b0 b1 b2 < 8 := by
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  simp only [pack3b]; have := h b0; have := h b1; have := h b2; omega

private theorem pack5b_lt (b0 b1 b2 b3 b4 : Bool) : pack5b b0 b1 b2 b3 b4 < 32 := by
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  simp only [pack5b]; have := h b0; have := h b1; have := h b2; have := h b3; have := h b4; omega

private theorem pack6b_lt (b0 b1 b2 b3 b4 b5 : Bool) : pack6b b0 b1 b2 b3 b4 b5 < 64 := by
  have h5 := pack5b_lt b0 b1 b2 b3 b4
  have h : (if b5 then 1 else 0) ≤ 1 := by cases b5 <;> simp
  simp only [pack6b]; omega

private theorem val30_chunk_decomp (st : Nat → Bool) (base : Nat) :
    let v := val30 st base
    let c3 := pack3b (st (base + 27)) (st (base + 28)) (st (base + 29))
    let c2 := pack6b (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24)) (st (base + 25)) (st (base + 26))
    let c1 := pack6b (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19)) (st (base + 20))
    let c0 := pack6b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13)) (st (base + 14))
    let lo := valN st base 9
    v = lo + 512 * c0 + 32768 * c1 + 2097152 * c2 + 134217728 * c3 ∧
    c3 < 8 ∧ c2 < 64 ∧ c1 < 64 ∧ c0 < 64 ∧ lo < 512 := by
  have hlo : valN st base 9 < 512 := by simpa using valN_lt st base 9
  have h1 := valN_add st base 27 3
  have h2 := valN_add st base 21 6
  have h3 := valN_add st base 15 6
  have h4 := valN_add st base 9 6
  have hp3 := valN3_eq_pack3 st (base + 27)
  have hp2 := valN6_eq_pack6 st (base + 21)
  have hp1 := valN6_eq_pack6 st (base + 15)
  have hp0 := valN6_eq_pack6 st (base + 9)
  have hval : val30 st base = valN st base 9 +
      512 * pack6b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13)) (st (base + 14)) +
      32768 * pack6b (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19)) (st (base + 20)) +
      2097152 * pack6b (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24)) (st (base + 25)) (st (base + 26)) +
      134217728 * pack3b (st (base + 27)) (st (base + 28)) (st (base + 29)) := by
    have e27 : 2 ^ 27 = 134217728 := by decide
    have e21 : 2 ^ 21 = 2097152 := by decide
    have e15 : 2 ^ 15 = 32768 := by decide
    have e9  : 2 ^ 9  = 512 := by decide
    simp only [val30, show (30 : Nat) = 27 + 3 by omega]
    rw [h1, show (27 : Nat) = 21 + 6 by omega, h2, show (21 : Nat) = 15 + 6 by omega, h3,
        show (15 : Nat) = 9 + 6 by omega, h4, hp3, hp2, hp1, hp0, e27, e21, e15, e9]
  refine ⟨hval, pack3b_lt .., pack6b_lt .., pack6b_lt .., pack6b_lt .., hlo⟩

private theorem valN9_decomp (st : Nat → Bool) (base : Nat) :
    valN st base 9 =
      (if st (base + 0) then 1 else 0) + 2 * (if st (base + 1) then 1 else 0) +
      4 * (if st (base + 2) then 1 else 0) + 8 * (if st (base + 3) then 1 else 0) +
      16 * (if st (base + 4) then 1 else 0) + 32 * (if st (base + 5) then 1 else 0) +
      64 * (if st (base + 6) then 1 else 0) + 128 * (if st (base + 7) then 1 else 0) +
      256 * (if st (base + 8) then 1 else 0) := by
  simp only [valN, mul_ite_one, Nat.zero_add]

private theorem geC_chunk_iff (c3 c2 c1 c0 lo : Nat)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0 : c0 < 64) (hlo : lo < 512) :
    (decide (c3 = 7) && (decide (28 < c2) || (decide (c2 = 28) && (decide (53 < c1) || (decide (c1 = 53) && decide (37 ≤ c0)))))) =
    geCPred (lo + 512 * c0 + 32768 * c1 + 2097152 * c2 + 134217728 * c3) := by
  apply Bool.eq_iff_iff.mpr
  simp only [geCPred, C_ROUTER, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  grind

private theorem in3_chunk_nat (c3 c2 c1 c0hi lo : Nat) (b9 : Bool)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0hi : c0hi < 32) (hlo : lo < 512) :
    (c3 = 7 ∧ c2 = 28 ∧ c1 = 53 ∧ c0hi = 18 ∧ (if b9 then lo ≤ 1 else lo = 511)) ↔
    (C_ROUTER - 1 ≤ lo + 512 * ((if b9 then 1 else 0) + 2 * c0hi) +
                    32768 * c1 + 2097152 * c2 + 134217728 * c3 ∧
     lo + 512 * ((if b9 then 1 else 0) + 2 * c0hi) +
     32768 * c1 + 2097152 * c2 + 134217728 * c3 ≤ C_ROUTER + 1) := by
  simp only [C_ROUTER]
  cases b9 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem in3_chunk_iff (c3 c2 c1 c0hi : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0hi : c0hi < 32) :
    (decide (c3 = 7) && decide (c2 = 28) && decide (c1 = 53) && decide (c0hi = 18) &&
     (if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)) &&
     (if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4))) =
    in3Pred (((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
              4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
              16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
              64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
              256 * (if b8 then 1 else 0)) +
             512 * ((if b9 then 1 else 0) + 2 * c0hi) +
             32768 * c1 + 2097152 * c2 + 134217728 * c3) := by
  have hb : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  have hb0 := hb b0; have hb1 := hb b1; have hb2 := hb b2; have hb3 := hb b3
  have hb4 := hb b4; have hb5 := hb b5; have hb6 := hb b6; have hb7 := hb b7; have hb8 := hb b8
  set lo := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
            4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
            16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
            64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
            256 * (if b8 then 1 else 0)
  have hloLt : lo < 512 := by omega
  have hEq1 : ∀ b : Bool, (if b then 1 else 0) = 1 ↔ b = true := fun b => by cases b <;> simp
  have hEq0 : ∀ b : Bool, (if b then 1 else 0) = 0 ↔ b = false := fun b => by cases b <;> simp
  have h511 : lo = 511 ↔ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
                           b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) := by
    constructor
    · intro h
      refine ⟨(hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hle1 : lo ≤ 1 ↔ (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
                        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) := by
    constructor
    · intro h
      refine ⟨(hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [lo]; omega
  have hNat := in3_chunk_nat c3 c2 c1 c0hi lo b9 hc3 hc2 hc1 hc0hi hloLt
  clear hb hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hEq1 hEq0
  apply Bool.eq_iff_iff.mpr
  simp only [in3Pred, decide_eq_true_eq]
  rw [← hNat]
  cases b9
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, h511]
    grind
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ↓reduceIte, hle1]
    grind

private theorem checkCoordOpt_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {base : Nat} {w : CoordWires}
    (h : checkCoordOpt depth (buildOutCellTrie depth m.cells) base w = true) :
    env t w.geC = geCPred (val30 (env t) base) ∧
    env t w.in3 = in3Pred (val30 (env t) base) := by
  simp only [checkCoordOpt, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEt, hG2⟩, hE2⟩, hG1⟩, hE1⟩, hG0⟩, hE0⟩, hLoA⟩, hLoB⟩, hGeC⟩, hIn3⟩ := h
  have eEt  := checkCone3_sound hv t hEt;  simp only [evalBitAt] at eEt
  have eG2  := checkCone6_sound hv t hG2;  simp only [evalBitAt] at eG2
  have eE2  := checkCone6_sound hv t hE2;  simp only [evalBitAt] at eE2
  have eG1  := checkCone6_sound hv t hG1;  simp only [evalBitAt] at eG1
  have eE1  := checkCone6_sound hv t hE1;  simp only [evalBitAt] at eE1
  have eG0  := checkCone6_sound hv t hG0;  simp only [evalBitAt] at eG0
  have eE0  := checkCone5_sound hv t hE0;  simp only [evalBitAt] at eE0
  have eLoA := checkCone5_sound hv t hLoA; simp only [evalBitAt] at eLoA
  have eLoB := checkCone6_sound hv t hLoB; simp only [evalBitAt] at eLoB
  have eGeC := checkCone6_sound hv t hGeC; simp only [evalBitAt] at eGeC
  have eIn3 := checkCone6_sound hv t hIn3; simp only [evalBitAt] at eIn3
  have ⟨hDecomp, hc3, hc2, hc1, hc0, hlo⟩ := val30_chunk_decomp (env t) base
  have hlo9 := valN9_decomp (env t) base
  have hc0_split : pack6b (env t (base + 9)) (env t (base + 10)) (env t (base + 11))
      (env t (base + 12)) (env t (base + 13)) (env t (base + 14)) =
      (if env t (base + 9) then 1 else 0) +
      2 * pack5b (env t (base + 10)) (env t (base + 11)) (env t (base + 12))
                 (env t (base + 13)) (env t (base + 14)) := by
    simp only [pack6b, pack5b]; omega
  have hc0hi : pack5b (env t (base + 10)) (env t (base + 11)) (env t (base + 12))
      (env t (base + 13)) (env t (base + 14)) < 32 := pack5b_lt ..
  constructor
  · rw [eGeC, eEt, eG2, eE2, eG1, eE1, eG0, hDecomp]
    apply geC_chunk_iff _ _ _ _ _ hc3 hc2 hc1 hc0 hlo
  · rw [eIn3, eEt, eE2, eE1, eE0, eLoA, eLoB, hDecomp, hc0_split, hlo9]
    apply in3_chunk_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc3 hc2 hc1 hc0hi

private theorem not_mod2_eq_one (n : Nat) : (!(n % 2 == 1)) = (n % 2 == 0) := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : n % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

private theorem router_opt_spec (env : NetEnv) (hv : epfl_router_opt.valid env)
    (p : Port) (hp : p ∈ epfl_router_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = routerPortSpec p (env t) := by
  have hB := router_base_struct_ok
  simp only [checkRouterBaseStruct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  have hP := hB.2 p hp
  have hS := router_opt_struct_ok
  simp only [checkRouterOptStruct, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨hX, hY⟩, h62⟩, h63⟩, h64⟩ := hS
  have ⟨hXge, hXin⟩ := checkCoordOpt_sound hv t hX
  have ⟨hYge, hYin⟩ := checkCoordOpt_sound hv t hY
  have e62 := checkCone1_sound hv t h62; simp only [evalBitAt] at e62
  have e63 := checkCone6_sound hv t h63; simp only [evalBitAt] at e63
  have e64 := checkCone5_sound hv t h64; simp only [evalBitAt] at e64
  have hx0 : env t 2 = (val30 (env t) 2 % 2 == 1) := by
    have h := val30_bit_eq (env t) 2 0 (by omega); simpa using h.symm
  have hy0 : env t 32 = (val30 (env t) 32 % 2 == 1) := by
    have h := val30_bit_eq (env t) 32 0 (by omega); simpa using h.symm
  have h62_eq : env t 62 = routerOut0 (val30 (env t) 2) := by
    rw [e62, hXin]; rfl
  have h63_eq : env t 63 = routerOut1 (val30 (env t) 2) (val30 (env t) 32) := by
    rw [e63, hXin, hXge, hYin, hYge, hx0, hy0]
    simp only [routerOut1, not_mod2_eq_one]
    cases in3Pred (val30 (env t) 2) <;> cases geCPred (val30 (env t) 2) <;>
      cases in3Pred (val30 (env t) 32) <;> cases geCPred (val30 (env t) 32) <;>
      cases (val30 (env t) 2 % 2 == 0) <;> cases (val30 (env t) 32 % 2 == 0) <;> rfl
  have h64_eq : env t 64 = routerOut2 (val30 (env t) 2) (val30 (env t) 32) := by
    rw [e64, hXin, hYin, hYge, hx0, hy0]; rfl
  clear hB hX hY h62 h63 h64 hv
  rcases hP with hBits | hBits | hBits | hBits
  · have h := evalBitsW_port_singleton_eq hBits (show evalBitAt (env t) (.net 62) = routerOut0 (val30 (env t) 2) from h62_eq)
    simpa [routerPortSpec, hBits] using h
  · have h := evalBitsW_port_singleton_eq hBits (show evalBitAt (env t) (.net 63) = routerOut1 (val30 (env t) 2) (val30 (env t) 32) from h63_eq)
    simpa [routerPortSpec, hBits] using h
  · have h := evalBitsW_port_singleton_eq hBits (show evalBitAt (env t) (.net 64) = routerOut2 (val30 (env t) 2) (val30 (env t) 32) from h64_eq)
    simpa [routerPortSpec, hBits] using h
  · have h := evalBitsW_port_singleton_eq hBits (show evalBitAt (env t) .zero = false from rfl)
    simpa [routerPortSpec, hBits] using h

/-! ## 7. End-to-End Unconditional `≃_sync` Theorem -/

set_option maxRecDepth 32768 in
private def router_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_router_base)

set_option maxRecDepth 32768 in
private def router_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_router_opt)

set_option maxRecDepth 32768 in
private theorem router_base_dag_ok : checkCombDag 10 epfl_router_base router_base_topo = true := by
  decide

set_option maxRecDepth 32768 in
private theorem router_opt_dag_ok : checkCombDag 10 epfl_router_opt router_opt_topo = true := by
  decide

private theorem router_ports_eq : epfl_router_base.ports = epfl_router_opt.ports := by rfl

private theorem router_inputs_present :
    (List.range 60).all (fun i =>
      epfl_router_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem valN_congr {st₁ st₂ : Nat → Bool} {base n : Nat}
    (h : ∀ i < n, st₁ (base + i) = st₂ (base + i)) :
    valN st₁ base n = valN st₂ base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem router_spec_dep (p : Port) (_ : p ∈ epfl_router_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_router_base.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    routerPortSpec p st₁ = routerPortSpec p st₂ := by
  have hAll := List.all_eq_true.mp router_inputs_present
  have hbit : ∀ i < 60, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hvx : val30 st₁ 2 = val30 st₂ 2 := valN_congr (fun i hi => hbit i (by omega))
  have hvy : val30 st₁ 32 = val30 st₂ 32 :=
    valN_congr (fun i hi => by simpa [show 2 + (30 + i) = 32 + i by omega] using hbit (30 + i) (by omega))
  simp only [routerPortSpec, hvx, hvy]

/-- **Main Theorem (`epfl_router_syncEquiv`):**
    The real EPFL `router` benchmark (`490` cells, `64` LUT-6s / `11` levels direct, `42` / `5` agg,
    `257` AIG ANDs / `72` LTP direct, `232` CMOS2 / `20` LTP) and our 6-bit-chunked parallel
    comparator + pure-AIG netlist (`215` cells, `24` LUT-6s / `3` levels direct, `26` / `4` agg,
    `119` AIG ANDs / `19` LTP direct, `145` CMOS2 / `12` LTP) are unconditionally synchronously
    equivalent (`≃_sync`) over all `2⁶⁰` input bit patterns. -/
theorem epfl_router_syncEquiv :
    epfl_router_base.toStreamModule ≃_sync epfl_router_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec routerPortSpec router_ports_eq router_base_dag_ok router_opt_dag_ok
    router_spec_dep router_base_spec router_opt_spec

#print axioms epfl_router_syncEquiv

end Graphiti.RTLIL.EpflRouterOpt
