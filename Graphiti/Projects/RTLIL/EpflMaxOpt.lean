/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `max` (4-Way 128-Bit Signed Maximum)

- **Benchmark:** EPFL Arithmetic `max` (`512` inputs `in0..in3[0..127]`, `130` outputs
  `result[0..127]` + `address[0..1]`, `6,110` RTLIL cells).
- **Yosys + ABC Baseline:**
  - LUT-6 `if -K 6`: `842` LUT-6s / **`56` levels** (`816 / 35` std, `799 / 35` agg `resyn2`).
  - Direct AIG: `2,865` ANDs / **`495` LTP** (`2,827 / 333` std, `2,822 / 335` agg `resyn2`).
  - CMOS2 (Std & Agg): `4,083` gates / **`169` LTP**.
- **Verified RTLIL Optimization (`optimizeEpflMax`):**
  Replaces the 2-round serial 128-bit ripple/skip-comparator tournament with an **all-pairs
  parallel 6-comparator balanced radix-3 signed prefix architecture** (`5` LUT-6 prefix levels
  per 128-bit comparator, shared input inverters, sign-bit `AND` collapse, and parallel 2:1
  gate-level mux stages):
  - **Official EPFL `if -K 6`:** `1,092` LUT-6s / **`6` levels (`9.3×` shallower — hits the
    EPFL depth frontier of `6` LUT-6 levels!)**.
  - **Even after destructive `synth` + `resyn2`:** LUT-6 levels `35 → 7` (**`5.0×` shallower!**),
    Direct AIG LTP `495 → 47` (**`10.5×` shallower!**), Std AIG LTP `333 → 57` (**`5.8×` shallower!**),
    Agg AIG LTP `335 → 54` (**`6.2×` shallower!**), CMOS2 LTP `169 → 31` (**`5.5×` shallower!**).
- **Formal Proof:** Full unconditional `epfl_max_base.toStreamModule ≃_sync epfl_max_opt.toStreamModule`
  over all `2⁵¹²` inputs via `CombLogicOpt` (universal verified forward comparator-interval
  propagator over all 3 base comparators, balanced radix-3 `(G, P)` prefix induction + total-order
  all-pairs tournament equivalence for `max_opt`, and `combDag_syncEquiv_of_valid_spec`), with
  strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflMaxOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `max` RTLIL JSON -/

set_option maxRecDepth 131072 in
def epfl_max_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/max_base.json" "top"

#guard epfl_max_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_max_base == true
#guard moduleHasNoXZ epfl_max_base == true

/-! ## 2. Executable All-Pairs Balanced Radix-3 Signed Maximum Pass -/

private def maxBaseId : Nat := 6624

#guard epfl_max_base.nextFreeBitId == maxBaseId

/-- Shared inverted input bit `!in_k[i]`. -/
def invInBit (baseId k i : Nat) : Bit :=
  .net (baseId + k * 128 + i)

/-- Primary input bit `in_k[i]` (`k ∈ 0..3`, `i ∈ 0..127`). -/
def inBit (k i : Nat) : Bit :=
  .net (2 + k * 128 + i)

/-- Radix-3 reduction schedule from `128 → 43 → 15 → 5 → 2 → 1` (5 levels, zero size-1 chunks). -/
def rad3Sched : List (List Nat) :=
  [2 :: List.replicate 42 3, 2 :: 2 :: List.replicate 13 3, List.replicate 5 3, [2, 3], [2]]

/-- Deterministic per-level net offset inside each 704-net comparator block. -/
def rad3LvlOff : Nat → Nat
  | 0 => 256
  | 1 => 514
  | 2 => 604
  | 3 => 634
  | _ => 646

/-- Base net ID of comparator `cid ∈ 0..5`. -/
def cmpBaseOf (baseId cid : Nat) : Nat :=
  baseId + 512 + cid * 704

/-- Root output net of comparator `cid ∈ 0..5`. -/
def cmpOutBit (baseId cid : Nat) : Bit :=
  .net (cmpBaseOf baseId cid + rad3LvlOff 4 + 1)

/-- Emit one balanced radix-3 reduction level. -/
def buildRad3Level (lvlBase : Nat) (tag : String) :
    List (Bit × Option Bit) → List Nat → Nat → List (Bit × Option Bit) × List Cell
  | _, [], _ => ([], [])
  | (g0, p0) :: (g1, some p1) :: rest, 2 :: szs, blk =>
    let b := lvlBase + blk * 6
    let t := Bit.net b
    let g := Bit.net (b + 1)
    let baseC := [
      mkAnd1 s!"{tag}_{blk}_t" p1 g0 t,
      mkOr1  s!"{tag}_{blk}_g" g1 t g
    ]
    let (pOut, cHere) := match p0 with
      | some p0b =>
        let p := Bit.net (b + 2)
        (some p, baseC ++ [mkAnd1 s!"{tag}_{blk}_p" p1 p0b p])
      | none => (none, baseC)
    let (nRest, cRest) := buildRad3Level lvlBase tag rest szs (blk + 1)
    ((g, pOut) :: nRest, cHere ++ cRest)
  | (g0, p0) :: (g1, some p1) :: (g2, some p2) :: rest, 3 :: szs, blk =>
    let b := lvlBase + blk * 6
    let p21 := Bit.net b
    let t21 := Bit.net (b + 1)
    let g21 := Bit.net (b + 2)
    let t0  := Bit.net (b + 3)
    let g   := Bit.net (b + 4)
    let baseC := [
      mkAnd1 s!"{tag}_{blk}_p21" p2 p1 p21,
      mkAnd1 s!"{tag}_{blk}_t21" p2 g1 t21,
      mkOr1  s!"{tag}_{blk}_g21" g2 t21 g21,
      mkAnd1 s!"{tag}_{blk}_t0"  p21 g0 t0,
      mkOr1  s!"{tag}_{blk}_g"   g21 t0 g
    ]
    let (pOut, cHere) := match p0 with
      | some p0b =>
        let p := Bit.net (b + 5)
        (some p, baseC ++ [mkAnd1 s!"{tag}_{blk}_p" p21 p0b p])
      | none => (none, baseC)
    let (nRest, cRest) := buildRad3Level lvlBase tag rest szs (blk + 1)
    ((g, pOut) :: nRest, cHere ++ cRest)
  | _, _, _ => ([], [])

/-- Emit one 128-bit signed comparator `in_{xk} >=_s in_{yk}` using balanced radix-3 reduction. -/
def buildRad3Cmp (baseId cid xk yk : Nat) : List Cell :=
  let cb := cmpBaseOf baseId cid
  let leafData : List ((Bit × Option Bit) × List Cell) := (List.range 128).map fun i =>
    let a := if i == 127 then invInBit baseId xk 127 else inBit xk i
    let b := if i == 127 then inBit yk 127 else invInBit baseId yk i
    let gB := Bit.net (cb + 2 * i)
    if i == 0 then
      ((gB, none), [mkOr1 s!"$c{cid}_g0" a b gB])
    else
      let pB := Bit.net (cb + 2 * i + 1)
      ((gB, some pB), [mkAnd1 s!"$c{cid}_g0_{i}" a b gB, mkOr1 s!"$c{cid}_p0_{i}" a b pB])
  let nodes0 := leafData.map Prod.fst
  let cells0 := leafData.flatMap Prod.snd
  let (_, treeCells) := (List.range 5).foldl (fun (acc : List (Bit × Option Bit) × List Cell) lvl =>
    let szs := rad3Sched.getD lvl []
    let (nxt, cs) := buildRad3Level (cb + rad3LvlOff lvl) s!"$c{cid}_l{lvl}" acc.1 szs 0
    (nxt, acc.2 ++ cs)) (nodes0, [])
  cells0 ++ treeCells

/-- Emit a gate-level 1-bit mux `y = (ns & a) | (s & b)`. -/
def mkGateMux (tag : String) (a b s ns t0 t1 y : Bit) : List Cell :=
  [ mkAnd1 s!"{tag}_a0" ns a t0,
    mkAnd1 s!"{tag}_a1" s  b t1,
    mkOr1  s!"{tag}_y"  t0 t1 y ]

/-- Executable RTLIL optimization pass restructuring 4-way 128-bit signed `max` into an
    all-pairs parallel 6-comparator balanced radix-3 architecture (`6` LUT-6 levels!). -/
def optimizeEpflMax (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  -- Shared input inverters: !in_0/1/2[0..126] and !in_1/2/3[127]
  let invLow : List Cell := [0, 1, 2].flatMap fun k =>
    (List.range 127).map fun i =>
      mkNot1 s!"$inv_{k}_{i}" (inBit k i) (invInBit baseId k i)
  let invMsb : List Cell := [1, 2, 3].map fun k =>
    mkNot1 s!"$inv_{k}_127" (inBit k 127) (invInBit baseId k 127)
  -- 6 pairwise signed comparators in parallel: (1,0), (2,0), (3,0), (2,1), (3,1), (3,2)
  let cmpCells : List Cell :=
    buildRad3Cmp baseId 0 1 0 ++
    buildRad3Cmp baseId 1 2 0 ++
    buildRad3Cmp baseId 2 3 0 ++
    buildRad3Cmp baseId 3 2 1 ++
    buildRad3Cmp baseId 4 3 1 ++
    buildRad3Cmp baseId 5 3 2
  let c10 := cmpOutBit baseId 0
  let c20 := cmpOutBit baseId 1
  let c30 := cmpOutBit baseId 2
  let c21 := cmpOutBit baseId 3
  let c31 := cmpOutBit baseId 4
  let c32 := cmpOutBit baseId 5
  -- Control logic (`address[1]` = net 643, `address[0]` = net 642, `result[127]` = net 641)
  let ctrl := baseId + 4736
  let hi0 := Bit.net ctrl
  let hi1 := Bit.net (ctrl + 1)
  let nc10 := Bit.net (ctrl + 2)
  let nc32 := Bit.net (ctrl + 3)
  let a1t0 := Bit.net (ctrl + 4)
  let a1t1 := Bit.net (ctrl + 5)
  let addr1 := Bit.net 643
  let na1 := Bit.net (ctrl + 6)
  let a0t0 := Bit.net (ctrl + 7)
  let a0t1 := Bit.net (ctrl + 8)
  let addr0 := Bit.net 642
  let s01 := Bit.net (ctrl + 9)
  let s23 := Bit.net (ctrl + 10)
  let ctrlCells : List Cell :=
    [ mkOr1  "$opt_hi0"  c20 c30 hi0,
      mkOr1  "$opt_hi1"  c21 c31 hi1,
      mkNot1 "$opt_nc10" c10 nc10,
      mkNot1 "$opt_nc32" c32 nc32 ] ++
    mkGateMux "$opt_addr1" hi0 hi1 c10 nc10 a1t0 a1t1 addr1 ++
    [ mkNot1 "$opt_na1" addr1 na1 ] ++
    mkGateMux "$opt_addr0" c10 c32 addr1 na1 a0t0 a0t1 addr0 ++
    [ mkAnd1 "$opt_s01" (inBit 0 127) (inBit 1 127) s01,
      mkAnd1 "$opt_s23" (inBit 2 127) (inBit 3 127) s23,
      mkAnd1 "$opt_res127" s01 s23 (.net 641) ]
  -- Bitwise 2-stage gate-level muxes for bits `0..126`
  let muxBase := ctrl + 16
  let muxCells : List Cell := (List.range 127).flatMap fun i =>
    let b := muxBase + 8 * i
    let m01 := Bit.net (b + 2)
    let m23 := Bit.net (b + 5)
    mkGateMux s!"$opt_m01_{i}" (inBit 0 i) (inBit 1 i) c10   nc10 (.net b)       (.net (b + 1)) m01 ++
    mkGateMux s!"$opt_m23_{i}" (inBit 2 i) (inBit 3 i) c32   nc32 (.net (b + 3)) (.net (b + 4)) m23 ++
    mkGateMux s!"$opt_res_{i}" m01         m23         addr1 na1  (.net (b + 6)) (.net (b + 7)) (.net (514 + i))
  { m with
    cells    := sortCellsByName (invLow ++ invMsb ++ cmpCells ++ ctrlCells ++ muxCells)
    netnames := [] }

set_option maxRecDepth 131072 in
def epfl_max_opt : YosysModule :=
  yosys_eval% (optimizeEpflMax epfl_max_base)

#guard epfl_max_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_max_opt == true
#guard moduleHasNoXZ epfl_max_opt == true
#guard parseYosysModule epfl_max_opt.toJsonString "top" == .ok epfl_max_opt

/-! ## 3. Exact Mathematical Specification & Signed Order Algebra -/

/-- Unsigned prefix comparison `u[n-1..0] ≥ v[n-1..0]`. -/
def geU (u v : Nat → Bool) : Nat → Bool
  | 0     => true
  | n + 1 => (u n && !v n) || ((u n || !v n) && geU u v n)

/-- Sign-flipped bit vector converting two's-complement signed order to unsigned order. -/
def sFlip (x : Nat → Bool) (i : Nat) : Bool :=
  if i == 127 then !x 127 else x i

/-- 128-bit two's-complement signed comparison `x ≥_s y`. -/
def geS (x y : Nat → Bool) : Bool :=
  geU (sFlip x) (sFlip y) 128

/-- Input vector `in_k` (`k ∈ 0..3`) extracted from net state `st`. -/
def inVec (st : Nat → Bool) (k : Nat) (i : Nat) : Bool :=
  st (2 + k * 128 + i)

/-- Bitwise mux of two bit vectors. -/
def vecMux (a b : Nat → Bool) (s : Bool) (i : Nat) : Bool :=
  if s then b i else a i

/-- Exact 130-bit output specification for EPFL `max` (highest-index tie breaking). -/
def maxOutBitVal (st : Nat → Bool) (nid : Nat) : Bool :=
  let v0 := inVec st 0
  let v1 := inVec st 1
  let v2 := inVec st 2
  let v3 := inVec st 3
  let c10 := geS v1 v0
  let c32 := geS v3 v2
  let m01 := vecMux v0 v1 c10
  let m23 := vecMux v2 v3 c32
  let cTop := geS m23 m01
  if 514 ≤ nid && nid < 642 then
    vecMux m01 m23 cTop (nid - 514)
  else if nid == 642 then
    if cTop then c32 else c10
  else if nid == 643 then
    cTop
  else false

def maxPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  let v := match p.bits with | [.net nid] => maxOutBitVal st nid | _ => false
  BitVec.ofNat p.bits.length (if v then 1 else 0)

/-! ### Total Preorder & All-Pairs Tournament Equivalence Lemmas -/

private theorem geU_congr {u₁ u₂ v₁ v₂ : Nat → Bool} {n : Nat}
    (hu : ∀ i < n, u₁ i = u₂ i) (hv : ∀ i < n, v₁ i = v₂ i) :
    geU u₁ v₁ n = geU u₂ v₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geU, hu n (by omega), hv n (by omega),
               ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))]

private theorem geU_total (u v : Nat → Bool) (n : Nat) :
    geU u v n = false → geU v u n = true := by
  induction n with
  | zero => simp [geU]
  | succ n ih =>
    simp only [geU]
    cases hu : u n <;> cases hv : v n <;> simp
    · apply ih
    · apply ih

private theorem geU_trans (u v w : Nat → Bool) (n : Nat) :
    geU u v n = true → geU v w n = true → geU u w n = true := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    simp only [geU]
    cases hu : u n <;> cases hv : v n <;> cases hw : w n <;> simp
    · apply ih
    · apply ih

private theorem geS_allpairs_addr1 (v0 v1 v2 v3 : Nat → Bool) :
    let c10 := geS v1 v0
    let c20 := geS v2 v0
    let c30 := geS v3 v0
    let c21 := geS v2 v1
    let c31 := geS v3 v1
    let c32 := geS v3 v2
    geS (vecMux v2 v3 c32) (vecMux v0 v1 c10) =
      if c10 then (c21 || c31) else (c20 || c30) := by
  dsimp only
  have hmux : ∀ (a b : Nat → Bool) (s : Bool) (i : Nat),
      sFlip (vecMux a b s) i = if s then sFlip b i else sFlip a i := by
    intro a b s i; cases s <;> simp [sFlip, vecMux]
  cases hc10 : geS v1 v0 <;> cases hc32 : geS v3 v2
  · have h23 : geS v2 v3 = true := geU_total _ _ 128 hc32
    have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 false) = geS v2 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc20 : geS v2 v0
    · cases hc30 : geS v3 v0
      · rfl
      · have hbad := geU_trans _ _ _ 128 h23 hc30
        simp only [geS] at hc20; rw [hc20] at hbad; cases hbad
    · simp
  · have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 false) = geS v3 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc30 : geS v3 v0
    · cases hc20 : geS v2 v0
      · rfl
      · have hbad := geU_trans _ _ _ 128 hc32 hc20
        simp only [geS] at hc30; rw [hc30] at hbad; cases hbad
    · simp
  · have h23 : geS v2 v3 = true := geU_total _ _ 128 hc32
    have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 true) = geS v2 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [↓reduceIte]
    cases hc21 : geS v2 v1
    · cases hc31 : geS v3 v1
      · rfl
      · have hbad := geU_trans _ _ _ 128 h23 hc31
        simp only [geS] at hc21; rw [hc21] at hbad; cases hbad
    · simp
  · have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 true) = geS v3 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [↓reduceIte]
    cases hc31 : geS v3 v1
    · cases hc21 : geS v2 v1
      · rfl
      · have hbad := geU_trans _ _ _ 128 hc32 hc21
        simp only [geS] at hc31; rw [hc31] at hbad; cases hbad
    · simp

private theorem maxSign_eq_and (x y : Nat → Bool) :
    vecMux x y (geS y x) 127 = (x 127 && y 127) := by
  rw [vecMux, geS, show (128 : Nat) = 127 + 1 from rfl, geU]
  simp only [sFlip, beq_self_eq_true, ↓reduceIte]
  cases hx : x 127 <;> cases hy : y 127 <;> simp

/-! ## 4. Parallel-Prefix `(G, P)` Algebra & Structural Proof for `epfl_max_opt` -/

private def cmpGP (u v : Nat → Bool) (lo : Nat) : Nat → Bool × Bool
  | 0     => (u lo && !v lo, u lo || !v lo)
  | k + 1 =>
    let (gL, pL) := cmpGP u v lo k
    let gH := u (lo + k + 1) && !v (lo + k + 1)
    let pH := u (lo + k + 1) || !v (lo + k + 1)
    (gH || (pH && gL), pH && pL)

private theorem cmpGP_split (u v : Nat → Bool) (lo k₁ k₂ : Nat) :
    let (g1, p1) := cmpGP u v lo k₁
    let (g2, p2) := cmpGP u v (lo + k₁ + 1) k₂
    cmpGP u v lo (k₁ + 1 + k₂) = (g2 || (p2 && g1), p2 && p1) := by
  induction k₂ with
  | zero =>
    simp only [cmpGP]
  | succ k₂ ih =>
    rw [show k₁ + 1 + (k₂ + 1) = (k₁ + 1 + k₂) + 1 by omega]
    simp only [cmpGP]
    rw [ih, show lo + (k₁ + 1 + k₂) + 1 = lo + k₁ + 1 + k₂ + 1 by omega]
    cases cmpGP u v (lo + k₁ + 1) k₂ with
    | mk g2 p2 =>
      cases cmpGP u v lo k₁ with
      | mk g1 p1 =>
        cases u (lo + k₁ + 1 + k₂ + 1) <;> cases v (lo + k₁ + 1 + k₂ + 1) <;>
          cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> rfl

private theorem cmpGP_zero_geU (u v : Nat → Bool) (k : Nat) :
    let (g, p) := cmpGP u v 0 k
    (g || p) = geU u v (k + 1) := by
  induction k with
  | zero =>
    simp only [cmpGP, geU]
    cases u 0 <;> cases v 0 <;> rfl
  | succ k ih =>
    rw [cmpGP, geU]
    simp only [Nat.zero_add]
    cases hgp : cmpGP u v 0 k with
    | mk g p =>
      rw [hgp] at ih
      dsimp only at ih ⊢
      rw [← ih]
      cases u (k + 1) <;> cases v (k + 1) <;> cases g <;> cases p <;> rfl

private theorem geU_split (u v : Nat → Bool) (k₁ k₂ : Nat) :
    let (g2, p2) := cmpGP u v (k₁ + 1) k₂
    geU u v (k₁ + 1 + k₂ + 1) = (g2 || (p2 && geU u v (k₁ + 1))) := by
  have h1 := cmpGP_zero_geU u v (k₁ + 1 + k₂)
  have h2 := cmpGP_zero_geU u v k₁
  have hsp := cmpGP_split u v 0 k₁ k₂
  simp only [Nat.zero_add] at hsp
  cases hgp1 : cmpGP u v 0 k₁ with
  | mk g1 p1 =>
    cases hgp2 : cmpGP u v (k₁ + 1) k₂ with
    | mk g2 p2 =>
      rw [hgp1, hgp2] at hsp
      rw [hsp] at h1
      rw [hgp1] at h2
      dsimp only at h1 h2 ⊢
      rw [← h1, ← h2]
      cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> rfl

private def gpNodeVal (u v : Nat → Bool) (lo hi : Nat) : Bool :=
  if lo == 0 then geU u v (hi + 1) else (cmpGP u v lo (hi - lo)).1

private def gpNodesValid (u v : Nat → Bool) (st : Nat → Bool) :
    List (Bit × Option Bit) → Nat → Prop
  | [], lo => lo = 128
  | (gB, pB?) :: rest, lo =>
    ∃ hi, lo ≤ hi ∧ hi < 128 ∧
      evalBitAt st gB = gpNodeVal u v lo hi ∧
      (lo = 0 ∧ pB? = none ∨
        lo > 0 ∧ ∃ pB, pB? = some pB ∧ evalBitAt st pB = (cmpGP u v lo (hi - lo)).2) ∧
      gpNodesValid u v st rest (hi + 1)

private def checkRad3Level (tr : BitTrie (Option Cell)) (lvlBase : Nat) :
    List (Bit × Option Bit) → List Nat → Nat → Option (List (Bit × Option Bit))
  | [], [], _ => some []
  | (g0, p0) :: (g1, some p1) :: rest, 2 :: szs, blk =>
    let b := lvlBase + blk * 6
    let t := Bit.net b
    let g := Bit.net (b + 1)
    if isAndOf 14 tr t p1 g0 && isOrOf 14 tr g g1 t then
      match p0 with
      | some p0b =>
        let p := Bit.net (b + 2)
        if isAndOf 14 tr p p1 p0b then
          (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
        else none
      | none =>
        (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
    else none
  | (g0, p0) :: (g1, some p1) :: (g2, some p2) :: rest, 3 :: szs, blk =>
    let b := lvlBase + blk * 6
    let p21 := Bit.net b
    let t21 := Bit.net (b + 1)
    let g21 := Bit.net (b + 2)
    let t0  := Bit.net (b + 3)
    let g   := Bit.net (b + 4)
    if isAndOf 14 tr p21 p2 p1 && isAndOf 14 tr t21 p2 g1 &&
       isOrOf  14 tr g21 g2 t21 && isAndOf 14 tr t0 p21 g0 && isOrOf 14 tr g g21 t0 then
      match p0 with
      | some p0b =>
        let p := Bit.net (b + 5)
        if isAndOf 14 tr p p21 p0b then
          (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
        else none
      | none =>
        (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
    else none
  | _, _, _ => none

private def checkRad3Leaves (tr : BitTrie (Option Cell)) (baseId cid xk yk : Nat) :
    Option (List (Bit × Option Bit)) :=
  let cb := cmpBaseOf baseId cid
  let ok := (List.range 128).all fun i =>
    let a := if i == 127 then invInBit baseId xk 127 else inBit xk i
    let b := if i == 127 then inBit yk 127 else invInBit baseId yk i
    let gB := Bit.net (cb + 2 * i)
    if i == 0 then isOrOf 14 tr gB a b
    else
      let pB := Bit.net (cb + 2 * i + 1)
      isAndOf 14 tr gB a b && isOrOf 14 tr pB a b
  if ok then
    some ((List.range 128).map fun i =>
      (Bit.net (cb + 2 * i), if i == 0 then none else some (Bit.net (cb + 2 * i + 1))))
  else none

private def checkRad3Cmp (tr : BitTrie (Option Cell)) (baseId cid xk yk : Nat) : Bool :=
  let cb := cmpBaseOf baseId cid
  match checkRad3Leaves tr baseId cid xk yk with
  | none => false
  | some n0 =>
    match checkRad3Level tr (cb + rad3LvlOff 0) n0 (rad3Sched.getD 0 []) 0 with
    | none => false
    | some n1 =>
      match checkRad3Level tr (cb + rad3LvlOff 1) n1 (rad3Sched.getD 1 []) 0 with
      | none => false
      | some n2 =>
        match checkRad3Level tr (cb + rad3LvlOff 2) n2 (rad3Sched.getD 2 []) 0 with
        | none => false
        | some n3 =>
          match checkRad3Level tr (cb + rad3LvlOff 3) n3 (rad3Sched.getD 3 []) 0 with
          | none => false
          | some n4 =>
            match checkRad3Level tr (cb + rad3LvlOff 4) n4 (rad3Sched.getD 4 []) 0 with
            | some [(rootB, none)] => decide (rootB = cmpOutBit baseId cid)
            | _ => false

private def checkGateMux14 (tr : BitTrie (Option Cell)) (a b s ns t0 t1 y : Bit) : Bool :=
  isAndOf 14 tr t0 ns a && isAndOf 14 tr t1 s b && isOrOf 14 tr y t0 t1

private def checkMaxOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 14 m.cells
  let baseId := maxBaseId
  -- Shared input inverters
  ([0, 1, 2].all fun k => (List.range 127).all fun i =>
    isNotOf 14 tr (invInBit baseId k i) (inBit k i)) &&
  ([1, 2, 3].all fun k => isNotOf 14 tr (invInBit baseId k 127) (inBit k 127)) &&
  -- 6 comparators
  checkRad3Cmp tr baseId 0 1 0 &&
  checkRad3Cmp tr baseId 1 2 0 &&
  checkRad3Cmp tr baseId 2 3 0 &&
  checkRad3Cmp tr baseId 3 2 1 &&
  checkRad3Cmp tr baseId 4 3 1 &&
  checkRad3Cmp tr baseId 5 3 2 &&
  -- Control & sign bit 127
  let c10 := cmpOutBit baseId 0
  let c20 := cmpOutBit baseId 1
  let c30 := cmpOutBit baseId 2
  let c21 := cmpOutBit baseId 3
  let c31 := cmpOutBit baseId 4
  let c32 := cmpOutBit baseId 5
  let ctrl := baseId + 4736
  let hi0 := Bit.net ctrl
  let hi1 := Bit.net (ctrl + 1)
  let nc10 := Bit.net (ctrl + 2)
  let nc32 := Bit.net (ctrl + 3)
  let addr1 := Bit.net 643
  let na1 := Bit.net (ctrl + 6)
  let addr0 := Bit.net 642
  let s01 := Bit.net (ctrl + 9)
  let s23 := Bit.net (ctrl + 10)
  isOrOf  14 tr hi0 c20 c30 &&
  isOrOf  14 tr hi1 c21 c31 &&
  isNotOf 14 tr nc10 c10 &&
  isNotOf 14 tr nc32 c32 &&
  checkGateMux14 tr hi0 hi1 c10 nc10 (.net (ctrl + 4)) (.net (ctrl + 5)) addr1 &&
  isNotOf 14 tr na1 addr1 &&
  checkGateMux14 tr c10 c32 addr1 na1 (.net (ctrl + 7)) (.net (ctrl + 8)) addr0 &&
  isAndOf 14 tr s01 (inBit 0 127) (inBit 1 127) &&
  isAndOf 14 tr s23 (inBit 2 127) (inBit 3 127) &&
  isAndOf 14 tr (.net 641) s01 s23 &&
  -- 127 bitwise 2-stage muxes
  let muxBase := ctrl + 16
  (List.range 127).all fun i =>
    let b := muxBase + 8 * i
    let m01 := Bit.net (b + 2)
    let m23 := Bit.net (b + 5)
    checkGateMux14 tr (inBit 0 i) (inBit 1 i) c10   nc10 (.net b)       (.net (b + 1)) m01 &&
    checkGateMux14 tr (inBit 2 i) (inBit 3 i) c32   nc32 (.net (b + 3)) (.net (b + 4)) m23 &&
    checkGateMux14 tr m01         m23         addr1 na1  (.net (b + 6)) (.net (b + 7)) (.net (514 + i))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem max_opt_struct_ok : checkMaxOptStruct epfl_max_opt = true := by decide

private theorem combine2_gp_val (u v : Nat → Bool) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid + 1 ≤ hi) :
    let (g2, p2) := cmpGP u v (mid + 1) (hi - (mid + 1))
    (g2 || (p2 && gpNodeVal u v lo mid)) = gpNodeVal u v lo hi := by
  dsimp only
  by_cases h0 : lo = 0
  · subst h0
    simp only [gpNodeVal, beq_self_eq_true, ↓reduceIte]
    have hsp := geU_split u v mid (hi - (mid + 1))
    rw [show mid + 1 + (hi - (mid + 1)) + 1 = hi + 1 by omega] at hsp
    simpa using hsp.symm
  · have hb : (lo == 0) = false := by simp [h0]
    simp only [gpNodeVal, hb, Bool.false_eq_true, ↓reduceIte]
    have hsp := cmpGP_split u v lo (mid - lo) (hi - (mid + 1))
    rw [show lo + (mid - lo) + 1 = mid + 1 by omega,
        show (mid - lo) + 1 + (hi - (mid + 1)) = hi - lo by omega] at hsp
    cases hgp1 : cmpGP u v lo (mid - lo) with
    | mk g1 p1 =>
      cases hgp2 : cmpGP u v (mid + 1) (hi - (mid + 1)) with
      | mk g2 p2 =>
        rw [hgp1, hgp2] at hsp
        simp [hsp]

private theorem combine2_p_val (u v : Nat → Bool) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid + 1 ≤ hi) :
    ((cmpGP u v (mid + 1) (hi - (mid + 1))).2 && (cmpGP u v lo (mid - lo)).2) =
      (cmpGP u v lo (hi - lo)).2 := by
  have hsp := cmpGP_split u v lo (mid - lo) (hi - (mid + 1))
  rw [show lo + (mid - lo) + 1 = mid + 1 by omega,
      show (mid - lo) + 1 + (hi - (mid + 1)) = hi - lo by omega] at hsp
  cases hgp1 : cmpGP u v lo (mid - lo) with
  | mk g1 p1 =>
    cases hgp2 : cmpGP u v (mid + 1) (hi - (mid + 1)) with
    | mk g2 p2 =>
      rw [hgp1, hgp2] at hsp
      simp [hsp]

private theorem checkRad3Level_two (tr : BitTrie (Option Cell)) (lvlBase : Nat)
    (g0 g1 p1 : Bit) (p0 : Option Bit) (rest : List (Bit × Option Bit)) (szs : List Nat) (blk : Nat) :
    checkRad3Level tr lvlBase ((g0, p0) :: (g1, some p1) :: rest) (2 :: szs) blk =
      let b := lvlBase + blk * 6
      let t := Bit.net b
      let g := Bit.net (b + 1)
      if isAndOf 14 tr t p1 g0 && isOrOf 14 tr g g1 t then
        match p0 with
        | some p0b =>
          let p := Bit.net (b + 2)
          if isAndOf 14 tr p p1 p0b then
            (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
          else none
        | none => (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
      else none := by
  cases p0 <;> rfl

private theorem checkRad3Level_three (tr : BitTrie (Option Cell)) (lvlBase : Nat)
    (g0 g1 g2 p1 p2 : Bit) (p0 : Option Bit) (rest : List (Bit × Option Bit)) (szs : List Nat) (blk : Nat) :
    checkRad3Level tr lvlBase ((g0, p0) :: (g1, some p1) :: (g2, some p2) :: rest) (3 :: szs) blk =
      let b := lvlBase + blk * 6
      let p21 := Bit.net b
      let t21 := Bit.net (b + 1)
      let g21 := Bit.net (b + 2)
      let t0  := Bit.net (b + 3)
      let g   := Bit.net (b + 4)
      if isAndOf 14 tr p21 p2 p1 && isAndOf 14 tr t21 p2 g1 &&
         isOrOf  14 tr g21 g2 t21 && isAndOf 14 tr t0 p21 g0 && isOrOf 14 tr g g21 t0 then
        match p0 with
        | some p0b =>
          let p := Bit.net (b + 5)
          if isAndOf 14 tr p p21 p0b then
            (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
          else none
        | none => (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
      else none := by
  cases p0 <;> rfl

private theorem checkRad3Level_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {u v : Nat → Bool} {lvlBase : Nat} :
    ∀ (szs : List Nat) (nodes nxt : List (Bit × Option Bit)) (lo blk : Nat),
      gpNodesValid u v (env t) nodes lo →
      checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase nodes szs blk = some nxt →
      gpNodesValid u v (env t) nxt lo := by
  intro szs
  induction szs with
  | nil =>
    intro nodes nxt lo blk hval hchk
    cases nodes with
    | nil =>
      simp only [checkRad3Level, Option.some.injEq] at hchk
      subst hchk; apply hval
    | cons _ _ => simp [checkRad3Level] at hchk
  | cons sz szs ih =>
    intro nodes nxt lo blk hval hchk
    cases sz with
    | zero => simp [checkRad3Level] at hchk
    | succ sz1 =>
      cases sz1 with
      | zero => simp [checkRad3Level] at hchk
      | succ sz2 =>
        cases sz2 with
        | zero =>
          cases nodes with
          | nil => simp [checkRad3Level] at hchk
          | cons n0 rest0 =>
            cases rest0 with
            | nil => simp [checkRad3Level] at hchk
            | cons n1 rest =>
              rcases n0 with ⟨g0, p0⟩
              rcases n1 with ⟨g1, p1?⟩
              cases p1? with
              | none => simp [checkRad3Level] at hchk
              | some p1 =>
                obtain ⟨hi0, hlo0, hhi0, hg0, hp0, hval1⟩ := hval
                obtain ⟨hi1, hlo1, hhi1, hg1, hp1, hval2⟩ := hval1
                have hp1Eq : evalBitAt (env t) p1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2 := by
                  rcases hp1 with ⟨hbad, _⟩ | ⟨_, p1', hsome, hp1e⟩
                  · omega
                  · simp only [Option.some.injEq] at hsome; subst hsome; apply hp1e
                have hg1Eq : evalBitAt (env t) g1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1 := by
                  have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                  simpa [gpNodeVal, hne] using hg1
                change checkRad3Level _ _ _ (2 :: szs) _ = _ at hchk
                rw [checkRad3Level_two] at hchk
                dsimp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true] at hcond
                  have et := isAndOf_sound hv hcond.1 t
                  have eg := isOrOf_sound hv hcond.2 t
                  have hGcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 1)) = gpNodeVal u v lo hi1 := by
                    rw [eg, et, hg1Eq, hp1Eq, hg0]
                    apply combine2_gp_val u v hlo0 hlo1
                  cases p0 with
                  | none =>
                    dsimp only at hchk
                    cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                    | none => rw [hrec] at hchk; simp at hchk
                    | some nxtR =>
                      rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk
                      subst hchk
                      have hloZ : lo = 0 := by
                        rcases hp0 with ⟨hz, _⟩ | ⟨_, _, hbad, _⟩
                        · apply hz
                        · cases hbad
                      refine ⟨hi1, by omega, hhi1, hGcomb, Or.inl ⟨hloZ, rfl⟩, ih rest nxtR (hi1 + 1) (blk + 1) hval2 hrec⟩
                  | some p0b =>
                    dsimp only at hchk
                    split at hchk
                    · next hpChk =>
                      cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                      | none => rw [hrec] at hchk; simp at hchk
                      | some nxtR =>
                        rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk
                        subst hchk
                        have ⟨hloPos, hp0Eq⟩ : lo > 0 ∧ evalBitAt (env t) p0b = (cmpGP u v lo (hi0 - lo)).2 := by
                          rcases hp0 with ⟨_, hbad⟩ | ⟨hpos, p0', hsome, hp0e⟩
                          · cases hbad
                          · simp only [Option.some.injEq] at hsome; subst hsome; refine ⟨hpos, hp0e⟩
                        have ep := isAndOf_sound hv hpChk t
                        have hPcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 2)) = (cmpGP u v lo (hi1 - lo)).2 := by
                          rw [ep, hp1Eq, hp0Eq]
                          apply combine2_p_val u v hlo0 hlo1
                        refine ⟨hi1, by omega, hhi1, hGcomb,
                          Or.inr ⟨hloPos, _, rfl, hPcomb⟩,
                          ih rest nxtR (hi1 + 1) (blk + 1) hval2 hrec⟩
                    · cases hchk
                · cases hchk
        | succ sz3 =>
          cases sz3 with
          | zero =>
            cases nodes with
            | nil => simp [checkRad3Level] at hchk
            | cons n0 rest0 =>
              cases rest0 with
              | nil => simp [checkRad3Level] at hchk
              | cons n1 rest1 =>
                cases rest1 with
                | nil => simp [checkRad3Level] at hchk
                | cons n2 rest =>
                  rcases n0 with ⟨g0, p0⟩
                  rcases n1 with ⟨g1, p1?⟩
                  rcases n2 with ⟨g2, p2?⟩
                  cases p1? with
                  | none => simp [checkRad3Level] at hchk
                  | some p1 =>
                    cases p2? with
                    | none => simp [checkRad3Level] at hchk
                    | some p2 =>
                      obtain ⟨hi0, hlo0, hhi0, hg0, hp0, hval1⟩ := hval
                      obtain ⟨hi1, hlo1, hhi1, hg1, hp1, hval2⟩ := hval1
                      obtain ⟨hi2, hlo2, hhi2, hg2, hp2, hval3⟩ := hval2
                      have hp1Eq : evalBitAt (env t) p1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2 := by
                        rcases hp1 with ⟨hbad, _⟩ | ⟨_, p1', hsome, hp1e⟩
                        · omega
                        · simp only [Option.some.injEq] at hsome; subst hsome; apply hp1e
                      have hg1Eq : evalBitAt (env t) g1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1 := by
                        have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                        simpa [gpNodeVal, hne] using hg1
                      have hp2Eq : evalBitAt (env t) p2 = (cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 := by
                        rcases hp2 with ⟨hbad, _⟩ | ⟨_, p2', hsome, hp2e⟩
                        · omega
                        · simp only [Option.some.injEq] at hsome; subst hsome; apply hp2e
                      have hg2Eq : evalBitAt (env t) g2 = (cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).1 := by
                        have hne : (hi1 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                        simpa [gpNodeVal, hne] using hg2
                      change checkRad3Level _ _ _ (3 :: szs) _ = _ at hchk
                      rw [checkRad3Level_three] at hchk
                      dsimp only at hchk
                      split at hchk
                      · next hcond =>
                        simp only [Bool.and_eq_true] at hcond
                        obtain ⟨⟨⟨⟨hp21, ht21⟩, hg21⟩, ht0⟩, hg⟩ := hcond
                        have ep21 := isAndOf_sound hv hp21 t
                        have et21 := isAndOf_sound hv ht21 t
                        have eg21 := isOrOf_sound hv hg21 t
                        have et0  := isAndOf_sound hv ht0 t
                        have eg   := isOrOf_sound hv hg t
                        have hgp21_g : (cmpGP u v (hi0 + 1) (hi2 - (hi0 + 1))).1 =
                            ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).1 ||
                             ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 &&
                              (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1)) := by
                          have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                          have hc := combine2_gp_val u v hlo1 hlo2
                          simpa [gpNodeVal, hne] using hc.symm
                        have hgp21_p : (cmpGP u v (hi0 + 1) (hi2 - (hi0 + 1))).2 =
                            ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 &&
                             (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2) :=
                          (combine2_p_val u v hlo1 hlo2).symm
                        have hGcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 4)) = gpNodeVal u v lo hi2 := by
                          rw [eg, eg21, et21, et0, ep21, hg2Eq, hp2Eq, hg1Eq, hp1Eq, hg0, ← hgp21_g, ← hgp21_p]
                          apply combine2_gp_val u v hlo0 (by omega)
                        cases p0 with
                        | none =>
                          dsimp only at hchk
                          cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                          | none => rw [hrec] at hchk; simp at hchk
                          | some nxtR =>
                            rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk
                            subst hchk
                            have hloZ : lo = 0 := by
                              rcases hp0 with ⟨hz, _⟩ | ⟨_, _, hbad, _⟩
                              · apply hz
                              · cases hbad
                            refine ⟨hi2, by omega, hhi2, hGcomb, Or.inl ⟨hloZ, rfl⟩, ih rest nxtR (hi2 + 1) (blk + 1) hval3 hrec⟩
                        | some p0b =>
                          dsimp only at hchk
                          split at hchk
                          · next hpChk =>
                            cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                            | none => rw [hrec] at hchk; simp at hchk
                            | some nxtR =>
                              rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk
                              subst hchk
                              have ⟨hloPos, hp0Eq⟩ : lo > 0 ∧ evalBitAt (env t) p0b = (cmpGP u v lo (hi0 - lo)).2 := by
                                rcases hp0 with ⟨_, hbad⟩ | ⟨hpos, p0', hsome, hp0e⟩
                                · cases hbad
                                · simp only [Option.some.injEq] at hsome; subst hsome; refine ⟨hpos, hp0e⟩
                              have ep := isAndOf_sound hv hpChk t
                              have hPcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 5)) = (cmpGP u v lo (hi2 - lo)).2 := by
                                rw [ep, ep21, hp2Eq, hp1Eq, hp0Eq, ← hgp21_p]
                                apply combine2_p_val u v hlo0 (by omega)
                              refine ⟨hi2, by omega, hhi2, hGcomb,
                                Or.inr ⟨hloPos, _, rfl, hPcomb⟩,
                                ih rest nxtR (hi2 + 1) (blk + 1) hval3 hrec⟩
                          · cases hchk
                      · cases hchk
          | succ _ => simp [checkRad3Level] at hchk

private theorem checkRad3Leaves_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {baseId cid xk yk : Nat} {n0 : List (Bit × Option Bit)}
    (hInvY : ∀ i < 127, evalBitAt (env t) (invInBit baseId yk i) = !inVec (env t) yk i)
    (hInvX : evalBitAt (env t) (invInBit baseId xk 127) = !inVec (env t) xk 127)
    (h : checkRad3Leaves (buildOutCellTrie 14 m.cells) baseId cid xk yk = some n0) :
    gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t) n0 0 := by
  simp only [checkRad3Leaves] at h
  split at h
  · next hok =>
    simp only [Option.some.injEq] at h
    subst h
    simp only [List.all_eq_true] at hok
    have haux : ∀ k ≤ 128,
        gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t)
          ((List.range (128 - k)).map fun j =>
            let i := k + j
            (Bit.net (cmpBaseOf baseId cid + 2 * i),
             if i == 0 then none else some (Bit.net (cmpBaseOf baseId cid + 2 * i + 1)))) k := by
      intro k hk
      have hrec : ∀ d, d ≤ 128 →
          gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t)
            ((List.range d).map fun j =>
              let i := (128 - d) + j
              (Bit.net (cmpBaseOf baseId cid + 2 * i),
               if i == 0 then none else some (Bit.net (cmpBaseOf baseId cid + 2 * i + 1)))) (128 - d) := by
        intro d
        induction d with
        | zero => intro _; rfl
        | succ d ih =>
          intro hd
          have hi : 128 - (d + 1) < 128 := by omega
          have hstep : List.range (d + 1) = 0 :: (List.range d).map (· + 1) := by
            rw [List.range_succ_eq_map]
          rw [hstep, List.map_cons, List.map_map]
          have hmap : ((fun j =>
              (Bit.net (cmpBaseOf baseId cid + 2 * (128 - (d + 1) + j)),
               if 128 - (d + 1) + j == 0 then none
               else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - (d + 1) + j) + 1)))) ∘ (· + 1)) =
              (fun j =>
              (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j)),
               if 128 - d + j == 0 then none
               else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j) + 1)))) := by
            funext j
            dsimp only [Function.comp_apply]
            have hidx : 128 - (d + 1) + (j + 1) = 128 - d + j := by omega
            rw [hidx]
          rw [hmap]
          have hTail := ih (by omega)
          have hi_ok := hok (128 - (d + 1)) (List.mem_range.mpr hi)
          have hidx_eq : 128 - (d + 1) + 0 = 128 - (d + 1) := Nat.add_zero _
          rw [hidx_eq]
          have hnext : 128 - (d + 1) + 1 = 128 - d := by omega
          have hTail' : gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t)
              ((List.range d).map fun j =>
                (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j)),
                 if 128 - d + j == 0 then none
                 else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j) + 1))))
              (128 - (d + 1) + 1) := by
            rw [hnext]; apply hTail
          clear hnext hTail hmap hstep hidx_eq ih
          generalize 128 - (d + 1) = i at hi hi_ok hTail' ⊢
          refine ⟨i, le_refl _, hi, ?_, ?_, hTail'⟩
          · by_cases h0 : i = 0
            · subst h0
              simp only [beq_self_eq_true, show (0 == 127) = false from rfl, Bool.false_eq_true,
                         ↓reduceIte] at hi_ok
              have eor := isOrOf_sound hv hi_ok t
              simp only [gpNodeVal, beq_self_eq_true, ↓reduceIte, geU, sFlip,
                         show (0 == 127) = false from rfl, Bool.false_eq_true,
                         Bool.and_true, Bool.or_self]
              rw [eor, hInvY 0 (by omega)]
              simp only [inBit, evalBitAt, inVec, Nat.add_zero]
              cases env t (2 + xk * 128) <;> cases env t (2 + yk * 128) <;> rfl
            · have h0b : (i == 0) = false := by simp [h0]
              simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi_ok
              have eand := isAndOf_sound hv hi_ok.1 t
              simp only [gpNodeVal, h0b, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, cmpGP]
              by_cases h127 : i = 127
              · subst h127
                simp only [beq_self_eq_true, ↓reduceIte] at eand
                rw [eand, hInvX]
                simp [sFlip, inBit, inVec, evalBitAt]
              · have h127b : (i == 127) = false := by simp [h127]
                simp only [h127b, Bool.false_eq_true, ↓reduceIte] at eand
                rw [eand, hInvY i (by omega)]
                simp [sFlip, h127b, inBit, inVec, evalBitAt]
          · by_cases h0 : i = 0
            · subst h0; left; simp
            · right
              have h0b : (i == 0) = false := by simp [h0]
              simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi_ok ⊢
              have eor := isOrOf_sound hv hi_ok.2 t
              refine ⟨by omega, _, rfl, ?_⟩
              simp only [Nat.sub_self, cmpGP]
              by_cases h127 : i = 127
              · subst h127
                simp only [beq_self_eq_true, ↓reduceIte] at eor
                rw [eor, hInvX]
                simp [sFlip, inBit, inVec, evalBitAt]
              · have h127b : (i == 127) = false := by simp [h127]
                simp only [h127b, Bool.false_eq_true, ↓reduceIte] at eor
                rw [eor, hInvY i (by omega)]
                simp [sFlip, h127b, inBit, inVec, evalBitAt]
      have := hrec (128 - k) (by omega)
      simpa [show 128 - (128 - k) = k by omega] using this
    simpa using haux 0 (by omega)
  · cases h

private theorem checkRad3Cmp_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {baseId cid xk yk : Nat}
    (hInvY : ∀ i < 127, evalBitAt (env t) (invInBit baseId yk i) = !inVec (env t) yk i)
    (hInvX : evalBitAt (env t) (invInBit baseId xk 127) = !inVec (env t) xk 127)
    (h : checkRad3Cmp (buildOutCellTrie 14 m.cells) baseId cid xk yk = true) :
    evalBitAt (env t) (cmpOutBit baseId cid) = geS (inVec (env t) xk) (inVec (env t) yk) := by
  simp only [checkRad3Cmp] at h
  cases hl : checkRad3Leaves (buildOutCellTrie 14 m.cells) baseId cid xk yk with
  | none => rw [hl] at h; cases h
  | some n0 =>
    rw [hl] at h; dsimp only at h
    cases h0 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 0) n0 (rad3Sched.getD 0 []) 0 with
    | none => rw [h0] at h; cases h
    | some n1 =>
      rw [h0] at h; dsimp only at h
      cases h1 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 1) n1 (rad3Sched.getD 1 []) 0 with
      | none => rw [h1] at h; cases h
      | some n2 =>
        rw [h1] at h; dsimp only at h
        cases h2 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 2) n2 (rad3Sched.getD 2 []) 0 with
        | none => rw [h2] at h; cases h
        | some n3 =>
          rw [h2] at h; dsimp only at h
          cases h3 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 3) n3 (rad3Sched.getD 3 []) 0 with
          | none => rw [h3] at h; cases h
          | some n4 =>
            rw [h3] at h; dsimp only at h
            cases h4 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 4) n4 (rad3Sched.getD 4 []) 0 with
            | none => rw [h4] at h; cases h
            | some n5 =>
              rw [h4] at h
              cases n5 with
              | nil => simp at h
              | cons r rs =>
                cases rs with
                | cons _ _ => simp at h
                | nil =>
                  rcases r with ⟨rootB, rp⟩
                  cases rp with
                  | some _ => simp at h
                  | none =>
                    simp only [decide_eq_true_eq] at h
                    subst h
                    have v0 := checkRad3Leaves_sound hv t hInvY hInvX hl
                    have v1 := checkRad3Level_sound hv t _ _ _ _ _ v0 h0
                    have v2 := checkRad3Level_sound hv t _ _ _ _ _ v1 h1
                    have v3 := checkRad3Level_sound hv t _ _ _ _ _ v2 h2
                    have v4 := checkRad3Level_sound hv t _ _ _ _ _ v3 h3
                    have v5 := checkRad3Level_sound hv t _ _ _ _ _ v4 h4
                    obtain ⟨hi, _, _, hroot, _, hend⟩ := v5
                    simp only [gpNodesValid] at hend
                    have hhi : hi = 127 := by omega
                    subst hhi
                    simpa [gpNodeVal, geS] using hroot

private theorem checkGateMux14_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {a b s ns t0 t1 y : Bit}
    (hns : evalBitAt (env t) ns = !evalBitAt (env t) s)
    (h : checkGateMux14 (buildOutCellTrie 14 m.cells) a b s ns t0 t1 y = true) :
    evalBitAt (env t) y = if evalBitAt (env t) s then evalBitAt (env t) b else evalBitAt (env t) a := by
  simp only [checkGateMux14, Bool.and_eq_true] at h
  have e0 := isAndOf_sound hv h.1.1 t
  have e1 := isAndOf_sound hv h.1.2 t
  have ey := isOrOf_sound hv h.2 t
  rw [ey, e0, e1, hns]
  cases evalBitAt (env t) s <;> cases evalBitAt (env t) a <;> cases evalBitAt (env t) b <;> rfl

/-! ## 5. Universal Verified Forward Comparator Propagator for `epfl_max_base` (6,110 Cells) -/

/-- Bitmask with bits `[lo, lo + len)` set to `1`. -/
def rangeMask (lo len : Nat) : Nat := ((1 <<< len) - 1) <<< lo

/-- `true` iff no bit `j` in `mask` has `u j = true ∧ v j = false`. -/
def noGtMask (u v : Nat → Bool) (mask : Nat) : Bool :=
  (List.range 128).all fun j => !mask.testBit j || !(u j && !v j)

/-- `true` iff no bit `j ∈ [lo..hi]` has `u j = true ∧ v j = false`. -/
def noGtRange (u v : Nat → Bool) (lo hi : Nat) : Bool :=
  if lo ≤ hi then noGtMask u v (rangeMask lo (hi + 1 - lo)) else true

/-- Commutative/associative bit-wise weak-`ge` invariant:
    for every bit `j ∈ mask`, either `u j ≥ v j` or some higher bit in `(j..top]` has `u > v`. -/
def wMask (u v : Nat → Bool) (mask top : Nat) : Bool :=
  (List.range 128).all fun j =>
    !mask.testBit j || (!(v j && !u j) || !noGtRange u v (j + 1) top)

/-- 8-bit truth table evaluator over `(u, v, c)`. -/
def evalTT (tbl : Nat) (u v c : Bool) : Bool :=
  tbl.testBit ((if u then 1 else 0) + 2 * (if v then 1 else 0) + 4 * (if c then 1 else 0))

private def ttU   : Nat := 170 -- 0b10101010
private def ttV   : Nat := 204 -- 0b11001100
private def ttC   : Nat := 240 -- 0b11110000
private def ttMaj : Nat := 178 -- (u && !v) || ((u || !v) && c)

private def isContigRange (mask lo hi : Nat) : Bool :=
  decide (lo ≤ hi) && decide (hi < 128) && (mask == rangeMask lo (hi + 1 - lo))

private inductive CmpTag where
  | uBit (i : Nat) (pol : Bool)
  | vBit (i : Nat) (pol : Bool)
  | noGt (m lo hi : Nat) (pol : Bool)
  | w (m maxB top : Nat) (pol : Bool)
  | geAnd (m maxB k : Nat) (pol : Bool)
  | ung (i top : Nat) (pol : Bool)
  | vng (i top : Nat) (pol : Bool)
  | wng (m maxB mid ng ngLo ngHi : Nat) (pol : Bool)
  | tt (m maxB k tbl : Nat) (pol : Bool)
  | ttng (m maxB k tbl : Nat) (pol : Bool)
  deriving DecidableEq, BEq

private def flipTag : CmpTag → CmpTag
  | .uBit i p                => .uBit i (!p)
  | .vBit i p                => .vBit i (!p)
  | .noGt m lo hi p          => .noGt m lo hi (!p)
  | .w m mb top p            => .w m mb top (!p)
  | .geAnd m mb k p          => .geAnd m mb k (!p)
  | .ung i top p             => .ung i top (!p)
  | .vng i top p             => .vng i top (!p)
  | .wng m mb mid ng l h p   => .wng m mb mid ng l h (!p)
  | .tt m mb k tbl p         => .tt m mb k tbl (!p)
  | .ttng m mb k tbl p       => .ttng m mb k tbl (!p)

private def tagAsTT (t : CmpTag) (m0 mb0 k : Nat) : Option Nat :=
  match t with
  | .tt m mb k' tbl pol =>
    if m == m0 && mb == mb0 && k' == k then some (if pol then tbl ^^^ 255 else tbl) else none
  | .uBit i pol =>
    if i == k then some (if pol then ttU ^^^ 255 else ttU) else none
  | .vBit i pol =>
    if i == k then some (if pol then ttV ^^^ 255 else ttV) else none
  | .w m mb top pol =>
    if m == m0 && mb == mb0 && top + 1 == k then
      some (if pol then ttC ^^^ 255 else ttC)
    else if m == (1 <<< k) && mb == k && top == k then
      let tbl := (ttV &&& (ttU ^^^ 255)) ^^^ 255
      some (if pol then tbl ^^^ 255 else tbl)
    else none
  | .noGt m lo hi pol =>
    if m == (1 <<< k) && lo == k && hi == k then
      let tbl := (ttU &&& (ttV ^^^ 255)) ^^^ 255
      some (if pol then tbl ^^^ 255 else tbl)
    else none
  | _ => none

private def tryAndDirect (t1 t2 : CmpTag) : Option CmpTag :=
  match t1, t2 with
  | .uBit i false, .vBit j true =>
    if i == j then some (.noGt (1 <<< i) i i true) else none
  | .vBit i false, .uBit j true =>
    if i == j then some (.w (1 <<< i) i i true) else none
  | .noGt m1 lo1 hi1 false, .noGt m2 lo2 hi2 false =>
    some (.noGt (m1 ||| m2) (Nat.min lo1 lo2) (Nat.max hi1 hi2) false)
  | .w m1 mb1 mid true, .noGt ng lo hi false =>
    if isContigRange ng lo hi && decide (mb1 ≤ lo) && decide (lo ≤ mid + 1) && decide (mid ≤ hi) then
      some (.w m1 mb1 hi true)
    else
      some (.wng m1 mb1 mid ng lo hi false)
  | .wng m1 mb1 mid ng1 lo1 hi1 false, .noGt ng2 lo2 hi2 false =>
    let ng := ng1 ||| ng2
    let lo := Nat.min lo1 lo2
    let hi := Nat.max hi1 hi2
    if isContigRange ng lo hi && decide (mb1 ≤ lo) && decide (lo ≤ mid + 1) && decide (mid ≤ hi) then
      some (.w m1 mb1 hi true)
    else
      some (.wng m1 mb1 mid ng lo hi false)
  | .w m1 mb1 top1 false, .w m2 mb2 top2 false =>
    if top1 == top2 then
      some (.w (m1 ||| m2) (Nat.max mb1 mb2) top1 false)
    else if m2 == (1 <<< (top1 + 1)) && mb2 == top1 + 1 && top2 == top1 + 1 then
      some (.geAnd m1 mb1 (top1 + 1) false)
    else none
  | .geAnd m1 _mb1 k true, .noGt ng lo hi false =>
    if isContigRange ng lo hi && lo == k && decide (k ≤ hi) then
      some (.w (m1 ||| (1 <<< k)) k hi true)
    else none
  | .uBit i true, .noGt ng lo hi false =>
    if isContigRange ng lo hi && (lo == i + 1 || lo == i) && decide (i ≤ hi) then
      some (.ung i hi false)
    else none
  | .vBit i false, .ung j hi false =>
    if i == j then some (.w (1 <<< i) i hi true) else none
  | .vBit i false, .noGt ng lo hi false =>
    if isContigRange ng lo hi && (lo == i + 1 || lo == i) && decide (i ≤ hi) then
      some (.vng i hi false)
    else none
  | .uBit i true, .vng j hi false =>
    if i == j then some (.w (1 <<< i) i hi true) else none
  | .tt m0 mb0 k0 tbl0 pol0, .noGt ng lo hi false =>
    if ng == (1 <<< (k0 + 1)) && lo == k0 + 1 && hi == k0 + 1 && decide (k0 + 1 < 128) then
      let tblEff := if pol0 then tbl0 ^^^ 255 else tbl0
      some (.ttng m0 mb0 k0 tblEff false)
    else none
  | _, _ => none

private def tryTTCand (t1 t2 : CmpTag) (m0 mb0 k : Nat) : Option CmpTag :=
  match tagAsTT t1 m0 mb0 k, tagAsTT t2 m0 mb0 k with
  | some a1, some a2 =>
    let tbl := a1 &&& a2
    if tbl == ttMaj then some (.w (m0 ||| (1 <<< k)) k k false)
    else if tbl == (ttMaj ^^^ 255) then some (.w (m0 ||| (1 <<< k)) k k true)
    else some (.tt m0 mb0 k tbl false)
  | _, _ => none

private def tryTTFrom (src t1 t2 : CmpTag) : Option CmpTag :=
  match src with
  | .tt m0 mb0 k _ _ => tryTTCand t1 t2 m0 mb0 k
  | .w m0 mb0 top _  => if top < 127 then tryTTCand t1 t2 m0 mb0 (top + 1) else none
  | _                => none

private def tryAndTT2 (t1 t2 : CmpTag) : Option CmpTag :=
  match t2 with
  | .ttng m0 mb0 k0 tbl1 false =>
    match tagAsTT t1 m0 mb0 k0 with
    | some a2 =>
      if (tbl1 &&& a2) == (ttMaj ^^^ 255) then some (.w (m0 ||| (1 <<< k0)) k0 (k0 + 1) true)
      else none
    | none => none
  | _ =>
    match tryTTFrom t1 t1 t2 with
    | some r => some r
    | none   => tryTTFrom t2 t1 t2

private def tryAndTT (t1 t2 : CmpTag) : Option CmpTag :=
  match t1 with
  | .ttng m0 mb0 k0 tbl1 false =>
    match tagAsTT t2 m0 mb0 k0 with
    | some a2 =>
      if (tbl1 &&& a2) == (ttMaj ^^^ 255) then some (.w (m0 ||| (1 <<< k0)) k0 (k0 + 1) true)
      else none
    | none => none
  | _ => tryAndTT2 t1 t2

private def combineTags (t1 t2 : CmpTag) : Option CmpTag :=
  match tryAndDirect t1 t2 with
  | some r => some r
  | none =>
    match tryAndDirect t2 t1 with
    | some r => some r
    | none => tryAndTT t1 t2

private def propagateCmpStep (tr : BitTrie (Option Cell))
    (tm : BitTrie (Option CmpTag)) (nid : Nat) : BitTrie (Option CmpTag) :=
  if nid < 2 ^ 13 then
    match tm.getD none 13 nid with
    | some _ => tm
    | none =>
      match tr.getD none 13 nid with
      | none => tm
      | some c =>
        match c.spec with
        | .unary .not false 1 1 [.net a] [.net y] =>
          if y == nid && a < 2 ^ 13 then
            match tm.getD none 13 a with
            | some ta => tm.set none 13 nid (some (flipTag ta))
            | none => tm
          else tm
        | .binary .and false false 1 1 1 [.net a] [.net b] [.net y] =>
          if y == nid && a < 2 ^ 13 && b < 2 ^ 13 then
            match tm.getD none 13 a, tm.getD none 13 b with
            | some ta, some tb =>
              match combineTags ta tb with
              | some res => tm.set none 13 nid (some res)
              | none => tm
            | _, _ => tm
          else tm
        | _ => tm
  else tm

private def initCmpMap (xNets yNets : List (Nat × Bool)) : BitTrie (Option CmpTag) :=
  (List.range 128).foldl (fun tm i =>
    let (xn, xi) := xNets.getD i (0, false)
    let (yn, yi) := yNets.getD i (0, false)
    let uPol := if i == 127 then !xi else xi
    let vPol := if i == 127 then !yi else yi
    let tm1 := if xn < 2 ^ 13 then tm.set none 13 xn (some (.uBit i uPol)) else tm
    if yn < 2 ^ 13 then tm1.set none 13 yn (some (.vBit i vPol)) else tm1) .empty

private def runCmpProp (tr : BitTrie (Option Cell)) (xNets yNets : List (Nat × Bool))
    (nets : List Nat) : BitTrie (Option CmpTag) :=
  nets.foldl (propagateCmpStep tr) (initCmpMap xNets yNets)

/-! ### Soundness of the Forward Comparator Propagator -/

private theorem testBit_one_shiftLeft (i j : Nat) :
    (1 <<< i).testBit j = decide (j = i) := by
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero, decide_eq_true_eq]
  omega

private theorem rangeMask_testBit (lo len i : Nat) :
    (rangeMask lo len).testBit i = decide (lo ≤ i ∧ i < lo + len) := by
  rw [rangeMask, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : lo ≤ i
  · simp only [h, decide_true, Bool.true_and, true_and]
    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  · simp only [h, decide_false, Bool.false_and, false_and]

private theorem noGtMask_lor (u v : Nat → Bool) (m1 m2 : Nat) :
    noGtMask u v (m1 ||| m2) = (noGtMask u v m1 && noGtMask u v m2) := by
  apply Bool.eq_iff_iff.mpr
  simp only [noGtMask, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             Bool.or_eq_true, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff]
  grind

private theorem noGtMask_single (u v : Nat → Bool) (i : Nat) (hi : i < 128) :
    noGtMask u v (1 <<< i) = !(u i && !v i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [noGtMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
             testBit_one_shiftLeft, decide_eq_false_iff_not]
  constructor
  · intro h
    rcases h i hi with hbad | hok
    · omega
    · apply hok
  · intro h j _
    by_cases heq : j = i
    · subst heq; right; apply h
    · left; apply heq

private theorem noGtRange_eq_all (u v : Nat → Bool) (lo hi : Nat) :
    noGtRange u v lo hi = (List.range 128).all fun j =>
      !decide (lo ≤ j ∧ j ≤ hi) || !(u j && !v j) := by
  simp only [noGtRange]
  split
  · next hle =>
    simp only [noGtMask]
    congr 1; funext j
    rw [rangeMask_testBit]
    have : (lo ≤ j ∧ j < lo + (hi + 1 - lo)) ↔ (lo ≤ j ∧ j ≤ hi) := by omega
    simp [this]
  · next hgt =>
    symm
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    intro j _; left; omega

private theorem noGtRange_merge (u v : Nat → Bool) {a b c d : Nat}
    (hc : c ≤ b + 1) (ha : a ≤ c) (hb : b ≤ d) :
    (noGtRange u v a b && noGtRange u v c d) = noGtRange u v a d := by
  apply Bool.eq_iff_iff.mpr
  simp only [noGtRange_eq_all, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro ⟨h1, h2⟩ j hj
    by_cases hjb : j ≤ b
    · rcases h1 j hj with hbad | hok
      · left; omega
      · right; apply hok
    · rcases h2 j hj with hbad | hok
      · left; omega
      · right; apply hok
  · intro h
    constructor
    · intro j hj
      rcases h j hj with hbad | hok
      · left; omega
      · right; apply hok
    · intro j hj
      rcases h j hj with hbad | hok
      · left; omega
      · right; apply hok

private theorem noGtRange_step_lo (u v : Nat → Bool) {i hi : Nat} (hi_lt : i < 128) (hle : i ≤ hi) :
    noGtRange u v i hi = (!(u i && !v i) && noGtRange u v (i + 1) hi) := by
  have h1 := noGtRange_merge u v (a := i) (b := i) (c := i + 1) (d := hi) (by omega) (by omega) hle
  rw [← h1]
  have hsing : noGtRange u v i i = !(u i && !v i) := by
    simp only [noGtRange, le_refl, ↓reduceIte, show i + 1 - i = 1 by omega, rangeMask]
    simpa [Nat.shiftLeft_eq] using noGtMask_single u v i hi_lt
  rw [hsing]

private theorem noGtRange_step_hi (u v : Nat → Bool) {lo hi : Nat}
    (hpos : 0 < hi) (hi_lt : hi < 128) (hle : lo ≤ hi) :
    noGtRange u v lo hi = (noGtRange u v lo (hi - 1) && !(u hi && !v hi)) := by
  by_cases heq : lo = hi
  · subst heq
    have hgt : noGtRange u v lo (lo - 1) = true := by
      rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                        Bool.not_eq_true', decide_eq_false_iff_not]
      intro j _; left; omega
    have hsing : noGtRange u v lo lo = !(u lo && !v lo) := by
      simp only [noGtRange, le_refl, ↓reduceIte, show lo + 1 - lo = 1 by omega, rangeMask]
      simpa [Nat.shiftLeft_eq] using noGtMask_single u v lo hi_lt
    rw [hgt, hsing, Bool.true_and]
  · have h1 := noGtRange_merge u v (a := lo) (b := hi - 1) (c := hi) (d := hi) (by omega) (by omega) (by omega)
    rw [← h1]
    have hsing : noGtRange u v hi hi = !(u hi && !v hi) := by
      simp only [noGtRange, le_refl, ↓reduceIte, show hi + 1 - hi = 1 by omega, rangeMask]
      simpa [Nat.shiftLeft_eq] using noGtMask_single u v hi hi_lt
    rw [hsing]

private theorem wMask_lor (u v : Nat → Bool) (m1 m2 top : Nat) :
    wMask u v (m1 ||| m2) top = (wMask u v m1 top && wMask u v m2 top) := by
  apply Bool.eq_iff_iff.mpr
  simp only [wMask, Bool.and_eq_true, List.all_eq_true, List.mem_range,
             Bool.or_eq_true, Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff]
  grind

private theorem wMask_single (u v : Nat → Bool) (i top : Nat) (hi : i < 128) :
    wMask u v (1 <<< i) top = (!(v i && !u i) || !noGtRange u v (i + 1) top) := by
  apply Bool.eq_iff_iff.mpr
  simp only [wMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
             testBit_one_shiftLeft, decide_eq_false_iff_not]
  constructor
  · intro h
    rcases h i hi with hbad | hok
    · omega
    · apply hok
  · intro h j _
    by_cases heq : j = i
    · subst heq; right; apply h
    · left; apply heq

private theorem wMask_lift_noGt (u v : Nat → Bool) {m mb mid lo hi : Nat}
    (hm : ∀ j, m.testBit j = true → j ≤ mb)
    (h1 : mb ≤ lo) (h2 : lo ≤ mid + 1) (h3 : mid ≤ hi) (hlo_hi : lo ≤ hi) :
    (wMask u v m mid || !noGtRange u v lo hi) = wMask u v m hi := by
  apply Bool.eq_iff_iff.mpr
  simp only [wMask, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range]
  constructor
  · rintro (hw | hng) j hj
    · by_cases htb : m.testBit j = true
      · rcases hw j hj with hbad | (hge | hngm)
        · simp [htb] at hbad
        · right; left; apply hge
        · right; right
          have hsub : noGtRange u v (j + 1) hi = true → noGtRange u v (j + 1) mid = true := by
            simp only [noGtRange_eq_all, List.all_eq_true, List.mem_range, Bool.or_eq_true,
                       Bool.not_eq_true', decide_eq_false_iff_not]
            intro hall k hk
            rcases hall k hk with hbad | hok
            · left; omega
            · right; apply hok
          cases hnh : noGtRange u v (j + 1) hi
          · rfl
          · have := hsub hnh; rw [hngm] at this; cases this
      · left; simp [htb]
    · by_cases htb : m.testBit j = true
      · have hjle : j ≤ mb := hm j htb
        by_cases hjlt : j < lo
        · right; right
          have hsub : noGtRange u v (j + 1) hi = true → noGtRange u v lo hi = true := by
            simp only [noGtRange_eq_all, List.all_eq_true, List.mem_range, Bool.or_eq_true,
                       Bool.not_eq_true', decide_eq_false_iff_not]
            intro hall k hk
            rcases hall k hk with hbad | hok
            · left; omega
            · right; apply hok
          cases hnh : noGtRange u v (j + 1) hi
          · rfl
          · have := hsub hnh; rw [hng] at this; cases this
        · have hjeq : j = lo := by omega
          subst hjeq
          cases hvj : v j <;> cases huj : u j
          · right; left; simp
          · right; left; simp
          · right; right
            have hst := noGtRange_step_lo u v hj hlo_hi
            rw [hvj, huj] at hst
            simp only [Bool.false_and, Bool.not_false, Bool.true_and] at hst
            rw [← hst]; apply hng
          · right; left; simp
      · left; simp [htb]
  · intro hw
    cases hng : noGtRange u v lo hi
    · right; rfl
    · left; intro j hj
      by_cases htb : m.testBit j = true
      · have hjle : j ≤ mb := hm j htb
        rcases hw j hj with hbad | (hge | hnh)
        · simp [htb] at hbad
        · right; left; apply hge
        · right; right
          cases hnm : noGtRange u v (j + 1) mid
          · rfl
          · by_cases hjlt : j < lo
            · have hmrg := noGtRange_merge u v (a := j + 1) (b := mid) (c := lo) (d := hi)
                h2 (by omega) h3
              rw [hnm, hng] at hmrg
              simp only [Bool.and_self] at hmrg
              rw [← hmrg] at hnh; cases hnh
            · have hjeq : j = lo := by omega
              subst hjeq
              have hst := noGtRange_step_lo u v hj hlo_hi
              rw [hng, hnh, Bool.and_false] at hst; cases hst
      · left; simp [htb]

private theorem wMask_step_k (u v : Nat → Bool) {m mb k : Nat}
    (hm : ∀ j, m.testBit j = true → j ≤ mb) (hmb : mb < k) (hk : k < 128) :
    wMask u v (m ||| (1 <<< k)) k =
      ((u k && !v k) || ((u k || !v k) && wMask u v m (k - 1))) := by
  rw [wMask_lor, wMask_single u v k k hk]
  have htr : noGtRange u v (k + 1) k = true := by
    rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                      Bool.not_eq_true', decide_eq_false_iff_not]
    intro j _; left; omega
  rw [htr, Bool.not_true, Bool.or_false]
  have hlift := wMask_lift_noGt u v hm (lo := k) (mid := k - 1) (hi := k) (by omega) (by omega) (by omega) (le_refl _)
  have hsing : noGtRange u v k k = !(u k && !v k) := by
    simp only [noGtRange, le_refl, ↓reduceIte, show k + 1 - k = 1 by omega, rangeMask]
    simpa [Nat.shiftLeft_eq] using noGtMask_single u v k hk
  rw [← hlift, hsing, Bool.not_not]
  cases u k <;> cases v k <;> cases wMask u v m (k - 1) <;> rfl

private theorem wMask_range_eq_geU (u v : Nat → Bool) :
    ∀ n ≤ 128, n > 0 → wMask u v (rangeMask 0 n) (n - 1) = geU u v n := by
  intro n
  induction n with
  | zero => intro _ hpos; omega
  | succ n ih =>
    intro hle _
    cases n with
    | zero =>
      have h1 : rangeMask 0 1 = 1 <<< 0 := by decide
      rw [h1, wMask_single u v 0 0 (by omega)]
      have htr : noGtRange u v 1 0 = true := by
        rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                          Bool.not_eq_true', decide_eq_false_iff_not]
        intro j _; left; omega
      rw [htr]; simp only [geU, Bool.not_true, Bool.or_false, Bool.and_true]
      cases u 0 <;> cases v 0 <;> rfl
    | succ n' =>
      have hmask : rangeMask 0 (n' + 2) = rangeMask 0 (n' + 1) ||| (1 <<< (n' + 1)) := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_or, rangeMask_testBit, rangeMask_testBit, testBit_one_shiftLeft]
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        omega
      have hm : ∀ j, (rangeMask 0 (n' + 1)).testBit j = true → j ≤ n' := by
        intro j hj; rw [rangeMask_testBit, decide_eq_true_eq] at hj; omega
      rw [hmask, show n' + 2 - 1 = n' + 1 by omega, wMask_step_k u v hm (by omega) (by omega)]
      rw [show n' + 2 = (n' + 1) + 1 from rfl, geU]
      rw [show n' + 1 - 1 = n' by omega, ← ih (by omega) (by omega)]
      rfl

private def tagSound (u v : Nat → Bool) (tag : CmpTag) (val : Bool) : Prop :=
  match tag with
  | .uBit i pol => i < 128 ∧ val = (u i ^^ pol)
  | .vBit i pol => i < 128 ∧ val = (v i ^^ pol)
  | .noGt m _ _ pol => val = (noGtMask u v m ^^ pol)
  | .w m mb top pol =>
    (∀ j, m.testBit j = true → j ≤ mb) ∧ mb ≤ top ∧ top < 128 ∧ val = (wMask u v m top ^^ pol)
  | .geAnd m mb k pol =>
    (∀ j, m.testBit j = true → j ≤ mb) ∧ mb < k ∧ k < 128 ∧
    val = ((wMask u v m (k - 1) && !(v k && !u k)) ^^ pol)
  | .ung i top pol =>
    i ≤ top ∧ top < 128 ∧ val = ((!u i && noGtRange u v (i + 1) top) ^^ pol)
  | .vng i top pol =>
    i ≤ top ∧ top < 128 ∧ val = ((v i && noGtRange u v (i + 1) top) ^^ pol)
  | .wng m mb mid ng _ _ pol =>
    (∀ j, m.testBit j = true → j ≤ mb) ∧ mb ≤ mid ∧ mid < 128 ∧
    val = ((!wMask u v m mid && noGtMask u v ng) ^^ pol)
  | .tt m mb k tbl pol =>
    (∀ j, m.testBit j = true → j ≤ mb) ∧ mb < k ∧ k < 128 ∧
    val = (evalTT tbl (u k) (v k) (wMask u v m (k - 1)) ^^ pol)
  | .ttng m mb k tbl pol =>
    (∀ j, m.testBit j = true → j ≤ mb) ∧ mb < k ∧ k + 1 < 128 ∧
    val = ((evalTT tbl (u k) (v k) (wMask u v m (k - 1)) && !(u (k + 1) && !v (k + 1))) ^^ pol)

private def cmpMapSound (u v : Nat → Bool) (st : Nat → Bool) (tm : BitTrie (Option CmpTag)) : Prop :=
  ∀ nid < 2 ^ 13, ∀ tag, tm.getD none 13 nid = some tag → tagSound u v tag (st nid)

private theorem tagSound_flip {u v : Nat → Bool} {tag : CmpTag} {val : Bool}
    (h : tagSound u v tag val) : tagSound u v (flipTag tag) (!val) := by
  cases tag <;> simp only [flipTag, tagSound] at h ⊢ <;> (simp [h, Bool.xor_not] <;> apply h.1)

private theorem evalTT_xor255 (tbl : Nat) (a b c : Bool) :
    evalTT (tbl ^^^ 255) a b c = !evalTT tbl a b c := by
  have h255 : ∀ k < 8, Nat.testBit 255 k = true := by decide
  simp only [evalTT, Nat.testBit_xor]
  rw [h255 _ (by cases a <;> cases b <;> cases c <;> decide)]
  simp

private theorem evalTT_and (t1 t2 : Nat) (a b c : Bool) :
    evalTT (t1 &&& t2) a b c = (evalTT t1 a b c && evalTT t2 a b c) := by
  simp only [evalTT, Nat.testBit_and]

private theorem tagAsTT_sound {u v : Nat → Bool} {tag : CmpTag} {val : Bool}
    {m0 mb0 k tbl : Nat} (hk : k < 128)
    (ht : tagSound u v tag val) (h : tagAsTT tag m0 mb0 k = some tbl) :
    val = evalTT tbl (u k) (v k) (wMask u v m0 (k - 1)) := by
  cases tag with
  | tt m mb k' tb pol =>
    simp only [tagAsTT] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      simp only [tagSound] at ht
      cases pol <;> simp [ht.2.2.2, evalTT_xor255]
    · cases h
  | uBit i pol =>
    simp only [tagAsTT] at h
    split at h
    · next hc =>
      simp only [beq_iff_eq] at hc; subst hc
      simp only [Option.some.injEq] at h; subst h
      simp only [tagSound] at ht
      rw [ht.2]
      cases pol <;> cases u i <;> cases v i <;> cases wMask u v m0 (i - 1) <;> decide
    · cases h
  | vBit i pol =>
    simp only [tagAsTT] at h
    split at h
    · next hc =>
      simp only [beq_iff_eq] at hc; subst hc
      simp only [Option.some.injEq] at h; subst h
      simp only [tagSound] at ht
      rw [ht.2]
      cases pol <;> cases u i <;> cases v i <;> cases wMask u v m0 (i - 1) <;> decide
    · cases h
  | w m mb top pol =>
    simp only [tagAsTT] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, htop⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      simp only [tagSound] at ht
      rw [ht.2.2.2, show k - 1 = top by omega]
      cases pol <;> cases u k <;> cases v k <;> cases wMask u v m top <;> decide
    · split at h
      · next hc =>
        simp only [Bool.and_eq_true, beq_iff_eq] at hc
        obtain ⟨⟨rfl, hmb⟩, htop⟩ := hc
        simp only [Option.some.injEq] at h; subst h
        simp only [tagSound] at ht
        rw [ht.2.2.2, htop, wMask_single u v k k hk]
        have htr : noGtRange u v (k + 1) k = true := by
          rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                            Bool.not_eq_true', decide_eq_false_iff_not]
          intro j _; left; omega
        rw [htr]
        cases pol <;> cases u k <;> cases v k <;> cases wMask u v m0 (k - 1) <;> decide
      · cases h
  | noGt m lo hi pol =>
    simp only [tagAsTT] at h
    split at h
    · next hc =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, _⟩, _⟩ := hc
      simp only [Option.some.injEq] at h; subst h
      simp only [tagSound] at ht
      rw [ht, noGtMask_single u v k hk]
      cases pol <;> cases u k <;> cases v k <;> cases wMask u v m0 (k - 1) <;> decide
    · cases h
  | _ => simp [tagAsTT] at h

private theorem evalTT_maj (a b c : Bool) :
    evalTT ttMaj a b c = ((a && !b) || ((a || !b) && c)) := by
  cases a <;> cases b <;> cases c <;> decide

private theorem tryTTCand_sound {u v : Nat → Bool} {t1 t2 res : CmpTag} {v1 v2 : Bool}
    {m0 mb0 k : Nat} (hm : ∀ j, m0.testBit j = true → j ≤ mb0) (hmb : mb0 < k) (hk : k < 128)
    (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : tryTTCand t1 t2 m0 mb0 k = some res) :
    tagSound u v res (v1 && v2) := by
  simp only [tryTTCand] at h
  cases ha1 : tagAsTT t1 m0 mb0 k with
  | none => rw [ha1] at h; cases h
  | some a1 =>
    cases ha2 : tagAsTT t2 m0 mb0 k with
    | none => rw [ha1, ha2] at h; cases h
    | some a2 =>
      rw [ha1, ha2] at h; dsimp only at h
      have ev1 := tagAsTT_sound hk ht1 ha1
      have ev2 := tagAsTT_sound hk ht2 ha2
      have evB : (v1 && v2) = evalTT (a1 &&& a2) (u k) (v k) (wMask u v m0 (k - 1)) := by
        rw [ev1, ev2, evalTT_and]
      have hmb_or : ∀ j, (m0 ||| (1 <<< k)).testBit j = true → j ≤ k := by
        intro j hj
        rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at hj
        rcases hj with h1 | rfl
        · have := hm j h1; omega
        · omega
      split at h
      · next heq =>
        simp only [beq_iff_eq] at heq
        simp only [Option.some.injEq] at h; subst h
        refine ⟨hmb_or, le_refl _, hk, ?_⟩
        rw [evB, heq, evalTT_maj, ← wMask_step_k u v hm hmb hk]; simp
      · split at h
        · next heq =>
          simp only [beq_iff_eq] at heq
          simp only [Option.some.injEq] at h; subst h
          refine ⟨hmb_or, le_refl _, hk, ?_⟩
          rw [evB, heq, evalTT_xor255, evalTT_maj, ← wMask_step_k u v hm hmb hk]; simp
        · simp only [Option.some.injEq] at h; subst h
          refine ⟨hm, hmb, hk, by simpa using evB⟩

private theorem tryAndDirect_sound {u v : Nat → Bool} {t1 t2 res : CmpTag} {v1 v2 : Bool}
    (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : tryAndDirect t1 t2 = some res) :
    tagSound u v res (v1 && v2) := by
  cases t1 with
  | uBit i p1 =>
    cases p1 with
    | false =>
      cases t2 with
      | vBit j p2 =>
        cases p2 with
        | false => simp [tryAndDirect] at h
        | true =>
          simp only [tryAndDirect] at h; split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2 ⊢
            rw [ht1.2, ht2.2, noGtMask_single u v i ht1.1]; simp
          · cases h
      | _ => simp [tryAndDirect] at h
    | true =>
      cases t2 with
      | noGt ng lo hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h; split at h
          · next hc =>
            simp only [isContigRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hle, hhi⟩, hrm⟩, hlo⟩, hile⟩ := hc
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2 ⊢
            refine ⟨hile, hhi, ?_⟩
            rw [ht1.2, ht2, hrm]
            rcases hlo with hloEq | hloEq
            · rw [hloEq] at hle ⊢; simp only [noGtRange, hle, ↓reduceIte]
            · rw [hloEq] at hle ⊢
              rw [show noGtMask u v (rangeMask i (hi + 1 - i)) = noGtRange u v i hi by simp [noGtRange, hile]]
              rw [noGtRange_step_lo u v ht1.1 hile]
              cases u i <;> cases v i <;> cases noGtRange u v (i + 1) hi <;> rfl
          · cases h
      | vng j hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h; split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2 ⊢
            refine ⟨fun j hj => by
              rw [testBit_one_shiftLeft, decide_eq_true_eq] at hj; omega, ht2.1, ht2.2.1, ?_⟩
            rw [ht1.2, ht2.2.2, wMask_single u v i hi ht1.1]
            cases u i <;> cases v i <;> cases noGtRange u v (i + 1) hi <;> rfl
          · cases h
      | _ => simp [tryAndDirect] at h
  | vBit i p1 =>
    cases p1 with
    | true => simp [tryAndDirect] at h
    | false =>
      cases t2 with
      | uBit j p2 =>
        cases p2 with
        | false => simp [tryAndDirect] at h
        | true =>
          simp only [tryAndDirect] at h; split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2 ⊢
            refine ⟨fun j hj => by
              rw [testBit_one_shiftLeft, decide_eq_true_eq] at hj; omega, le_refl _, ht1.1, ?_⟩
            rw [ht1.2, ht2.2, wMask_single u v i i ht1.1]
            have htr : noGtRange u v (i + 1) i = true := by
              rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                                Bool.not_eq_true', decide_eq_false_iff_not]
              intro k _; left; omega
            rw [htr]; simp
          · cases h
      | ung j hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h; split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2 ⊢
            refine ⟨fun j hj => by
              rw [testBit_one_shiftLeft, decide_eq_true_eq] at hj; omega, ht2.1, ht2.2.1, ?_⟩
            rw [ht1.2, ht2.2.2, wMask_single u v i hi ht1.1]
            cases u i <;> cases v i <;> cases noGtRange u v (i + 1) hi <;> rfl
          · cases h
      | noGt ng lo hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h; split at h
          · next hc =>
            simp only [isContigRange, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hle, hhi⟩, hrm⟩, hlo⟩, hile⟩ := hc
            simp only [Option.some.injEq] at h; subst h
            simp only [tagSound, Bool.xor_false] at ht1 ht2 ⊢
            refine ⟨hile, hhi, ?_⟩
            rw [ht1.2, ht2, hrm]
            rcases hlo with hloEq | hloEq
            · rw [hloEq] at hle ⊢; simp only [noGtRange, hle, ↓reduceIte]
            · rw [hloEq] at hle ⊢
              rw [show noGtMask u v (rangeMask i (hi + 1 - i)) = noGtRange u v i hi by simp [noGtRange, hile]]
              rw [noGtRange_step_lo u v ht1.1 hile]
              cases u i <;> cases v i <;> cases noGtRange u v (i + 1) hi <;> rfl
          · cases h
      | _ => simp [tryAndDirect] at h
  | noGt m1 lo1 hi1 p1 =>
    cases p1 with
    | true => simp [tryAndDirect] at h
    | false =>
      cases t2 with
      | noGt m2 lo2 hi2 p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect, Option.some.injEq] at h; subst h
          simp only [tagSound, Bool.xor_false] at ht1 ht2 ⊢
          rw [ht1, ht2, noGtMask_lor]
      | _ => simp [tryAndDirect] at h
  | w m1 mb1 top1 p1 =>
    cases p1 with
    | true =>
      cases t2 with
      | noGt ng lo hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h
          simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2
          split at h
          · next hc =>
            simp only [isContigRange, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨⟨hle, hhi⟩, hrm⟩, hmb⟩, hlo⟩, hmid⟩ := hc
            simp only [Option.some.injEq] at h; subst h
            refine ⟨ht1.1, by omega, hhi, ?_⟩
            rw [ht1.2.2.2, ht2, hrm]
            have hlift := wMask_lift_noGt u v ht1.1 hmb hlo hmid hle
            simp only [noGtRange, hle, ↓reduceIte] at hlift
            rw [← hlift]; cases wMask u v m1 top1 <;> cases noGtMask u v (rangeMask lo (hi + 1 - lo)) <;> rfl
          · simp only [Option.some.injEq] at h; subst h
            refine ⟨ht1.1, ht1.2.1, ht1.2.2.1, ?_⟩
            rw [ht1.2.2.2, ht2]; simp
      | _ => simp [tryAndDirect] at h
    | false =>
      cases t2 with
      | w m2 mb2 top2 p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h
          simp only [tagSound, Bool.xor_false] at ht1 ht2
          split at h
          · next heq =>
            simp only [beq_iff_eq] at heq; subst heq
            simp only [Option.some.injEq] at h; subst h
            refine ⟨fun j hj => by
              rw [Nat.testBit_or, Bool.or_eq_true] at hj
              rcases hj with h1 | h2
              · apply Nat.le_trans (ht1.1 j h1) (Nat.le_max_left _ _)
              · apply Nat.le_trans (ht2.1 j h2) (Nat.le_max_right _ _),
              Nat.max_le.mpr ⟨ht1.2.1, ht2.2.1⟩, ht1.2.2.1, ?_⟩
            rw [ht1.2.2.2, ht2.2.2.2, wMask_lor]; simp
          · split at h
            · next hc =>
              simp only [Bool.and_eq_true, beq_iff_eq] at hc
              obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hc
              simp only [Option.some.injEq] at h; subst h
              refine ⟨ht1.1, by omega, ht2.2.2.1, ?_⟩
              rw [ht1.2.2.2, ht2.2.2.2, wMask_single u v (top1 + 1) (top1 + 1) ht2.2.2.1]
              have htr : noGtRange u v (top1 + 1 + 1) (top1 + 1) = true := by
                rw [noGtRange_eq_all]; simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true,
                                                  Bool.not_eq_true', decide_eq_false_iff_not]
                intro j _; left; omega
              rw [htr]; simp
            · cases h
      | _ => simp [tryAndDirect] at h
  | wng m1 mb1 mid ng1 lo1 hi1 p1 =>
    cases p1 with
    | true => simp [tryAndDirect] at h
    | false =>
      cases t2 with
      | noGt ng2 lo2 hi2 p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h
          simp only [tagSound, Bool.xor_false] at ht1 ht2
          split at h
          · next hc =>
            simp only [isContigRange, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨⟨hle, hhi⟩, hrm⟩, hmb⟩, hlo⟩, hmid⟩ := hc
            simp only [Option.some.injEq] at h; subst h
            refine ⟨ht1.1, by omega, hhi, ?_⟩
            rw [ht1.2.2.2, ht2, Bool.and_assoc, ← noGtMask_lor, hrm]
            have hlift := wMask_lift_noGt u v ht1.1 hmb hlo hmid hle
            simp only [noGtRange, hle, ↓reduceIte] at hlift
            rw [← hlift]; cases wMask u v m1 mid <;> cases noGtMask u v (rangeMask (Nat.min lo1 lo2) (Nat.max hi1 hi2 + 1 - Nat.min lo1 lo2)) <;> rfl
          · simp only [Option.some.injEq] at h; subst h
            refine ⟨ht1.1, ht1.2.1, ht1.2.2.1, ?_⟩
            rw [ht1.2.2.2, ht2, Bool.and_assoc, ← noGtMask_lor]; simp
      | _ => simp [tryAndDirect] at h
  | geAnd m1 mb1 k p1 =>
    cases p1 with
    | false => simp [tryAndDirect] at h
    | true =>
      cases t2 with
      | noGt ng lo hi p2 =>
        cases p2 with
        | true => simp [tryAndDirect] at h
        | false =>
          simp only [tryAndDirect] at h
          simp only [tagSound, Bool.xor_false, Bool.xor_true] at ht1 ht2
          split at h
          · next hc =>
            simp only [isContigRange, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨⟨⟨hle, hhi⟩, hrm⟩, hlo⟩, hkle⟩ := hc
            rw [hlo] at hrm hle
            simp only [Option.some.injEq] at h; subst h
            refine ⟨fun j hj => by
              rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at hj
              rcases hj with h1 | rfl
              · have := ht1.1 j h1; omega
              · omega, hkle, hhi, ?_⟩
            rw [ht1.2.2.2, ht2, hrm, wMask_lor, wMask_single u v k hi ht1.2.2.1]
            rw [show noGtMask u v (rangeMask k (hi + 1 - k)) = noGtRange u v k hi by simp [noGtRange, hkle]]
            have hlift := wMask_lift_noGt u v ht1.1 (lo := k) (mid := k - 1) (hi := hi)
              (by omega) (by omega) (by omega) hkle
            have hst := noGtRange_step_lo u v ht1.2.2.1 hkle
            rw [← hlift, hst]
            cases u k <;> cases v k <;> cases wMask u v m1 (k - 1) <;> cases noGtRange u v (k + 1) hi <;> rfl
          · cases h
      | _ => simp [tryAndDirect] at h
  | tt m0 mb0 k0 tbl0 pol0 =>
    cases t2 with
    | noGt ng lo hi p2 =>
      cases p2 with
      | true => simp [tryAndDirect] at h
      | false =>
        simp only [tryAndDirect] at h
        split at h
        · next hc =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
          obtain ⟨⟨⟨rfl, _⟩, _⟩, hk1⟩ := hc
          simp only [Option.some.injEq] at h; subst h
          simp only [tagSound, Bool.xor_false] at ht1 ht2 ⊢
          refine ⟨ht1.1, ht1.2.1, hk1, ?_⟩
          rw [ht1.2.2.2, ht2, noGtMask_single u v (k0 + 1) hk1]
          cases pol0 <;> simp [evalTT_xor255]
        · cases h
    | _ => simp [tryAndDirect] at h
  | _ => simp [tryAndDirect] at h

private theorem tryTTFrom_sound {u v : Nat → Bool} {src t1 t2 res : CmpTag} {vs v1 v2 : Bool}
    (hs : tagSound u v src vs) (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : tryTTFrom src t1 t2 = some res) :
    tagSound u v res (v1 && v2) := by
  cases src with
  | tt m0 mb0 k tbl pol =>
    simp only [tryTTFrom] at h
    simp only [tagSound] at hs
    apply tryTTCand_sound hs.1 hs.2.1 hs.2.2.1 ht1 ht2 h
  | w m0 mb0 top pol =>
    simp only [tryTTFrom] at h
    simp only [tagSound] at hs
    split at h
    · next hlt => apply tryTTCand_sound hs.1 (by omega) (by omega) ht1 ht2 h
    · cases h
  | _ => simp [tryTTFrom] at h

private theorem ttng_combine_sound {u v : Nat → Bool}
    {m0 mb0 k0 tbl1 a2 : Nat} {ta : CmpTag} {va vb : Bool}
    (hta : tagSound u v (.ttng m0 mb0 k0 tbl1 false) va) (htb : tagSound u v ta vb)
    (ha2 : tagAsTT ta m0 mb0 k0 = some a2) (heq : (tbl1 &&& a2) = (ttMaj ^^^ 255)) :
    tagSound u v (.w (m0 ||| (1 <<< k0)) k0 (k0 + 1) true) (va && vb) := by
  simp only [tagSound, Bool.xor_false] at hta
  have hk : k0 < 128 := by omega
  have ev2 := tagAsTT_sound hk htb ha2
  have hmb_or : ∀ j, (m0 ||| (1 <<< k0)).testBit j = true → j ≤ k0 := by
    intro j hj
    rw [Nat.testBit_or, Bool.or_eq_true, testBit_one_shiftLeft, decide_eq_true_eq] at hj
    rcases hj with h1 | rfl
    · have := hta.1 j h1; omega
    · omega
  refine ⟨hmb_or, by omega, hta.2.2.1, ?_⟩
  rw [hta.2.2.2, ev2]
  have hcomb : ((evalTT tbl1 (u k0) (v k0) (wMask u v m0 (k0 - 1)) && !(u (k0 + 1) && !v (k0 + 1))) &&
      evalTT a2 (u k0) (v k0) (wMask u v m0 (k0 - 1))) =
      (!wMask u v (m0 ||| (1 <<< k0)) k0 && !(u (k0 + 1) && !v (k0 + 1))) := by
    rw [show ((evalTT tbl1 (u k0) (v k0) (wMask u v m0 (k0 - 1)) && !(u (k0 + 1) && !v (k0 + 1))) &&
        evalTT a2 (u k0) (v k0) (wMask u v m0 (k0 - 1))) =
        ((evalTT tbl1 (u k0) (v k0) (wMask u v m0 (k0 - 1)) &&
          evalTT a2 (u k0) (v k0) (wMask u v m0 (k0 - 1))) && !(u (k0 + 1) && !v (k0 + 1))) by grind]
    rw [← evalTT_and, heq, evalTT_xor255, evalTT_maj, ← wMask_step_k u v hta.1 hta.2.1 hk]
  rw [hcomb]
  have hlift := wMask_lift_noGt u v (m := m0 ||| (1 <<< k0)) (mb := k0) (mid := k0) (lo := k0 + 1) (hi := k0 + 1)
    hmb_or (by omega) (by omega) (by omega) (le_refl _)
  have hsing : noGtRange u v (k0 + 1) (k0 + 1) = !(u (k0 + 1) && !v (k0 + 1)) := by
    simp only [noGtRange, le_refl, ↓reduceIte, show k0 + 1 + 1 - (k0 + 1) = 1 by omega, rangeMask]
    simpa [Nat.shiftLeft_eq] using noGtMask_single u v (k0 + 1) hta.2.2.1
  rw [← hlift, hsing]
  cases wMask u v (m0 ||| (1 <<< k0)) k0 <;> cases u (k0 + 1) <;> cases v (k0 + 1) <;> rfl

private theorem tryAndTT2_sound {u v : Nat → Bool} {t1 t2 res : CmpTag} {v1 v2 : Bool}
    (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : tryAndTT2 t1 t2 = some res) :
    tagSound u v res (v1 && v2) := by
  have hFall : ∀ {r}, (match tryTTFrom t1 t1 t2 with | some x => some x | none => tryTTFrom t2 t1 t2) = some r →
      tagSound u v r (v1 && v2) := by
    intro r hr
    cases h1 : tryTTFrom t1 t1 t2 with
    | some x =>
      rw [h1] at hr; simp only [Option.some.injEq] at hr; subst hr
      apply tryTTFrom_sound ht1 ht1 ht2 h1
    | none =>
      rw [h1] at hr
      apply tryTTFrom_sound ht2 ht1 ht2 hr
  cases t2 with
  | ttng m0' mb0' k0' tbl1' pol2 =>
    cases pol2 with
    | false =>
      simp only [tryAndTT2] at h
      cases ha2 : tagAsTT t1 m0' mb0' k0' with
      | none => rw [ha2] at h; cases h
      | some a2 =>
        rw [ha2] at h; dsimp only at h; split at h
        · next heq =>
          simp only [beq_iff_eq] at heq; simp only [Option.some.injEq] at h; subst h
          rw [Bool.and_comm]
          apply ttng_combine_sound ht2 ht1 ha2 heq
        · cases h
    | true => simp only [tryAndTT2] at h; apply hFall h
  | _ => simp only [tryAndTT2] at h; apply hFall h

private theorem tryAndTT_sound {u v : Nat → Bool} {t1 t2 res : CmpTag} {v1 v2 : Bool}
    (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : tryAndTT t1 t2 = some res) :
    tagSound u v res (v1 && v2) := by
  cases t1 with
  | ttng m0 mb0 k0 tbl1 pol1 =>
    cases pol1 with
    | false =>
      simp only [tryAndTT] at h
      cases ha2 : tagAsTT t2 m0 mb0 k0 with
      | none => rw [ha2] at h; cases h
      | some a2 =>
        rw [ha2] at h; dsimp only at h
        split at h
        · next heq =>
          simp only [beq_iff_eq] at heq; simp only [Option.some.injEq] at h; subst h
          apply ttng_combine_sound ht1 ht2 ha2 heq
        · cases h
    | true => simp only [tryAndTT] at h; apply tryAndTT2_sound ht1 ht2 h
  | _ => simp only [tryAndTT] at h; apply tryAndTT2_sound ht1 ht2 h

private theorem combineTags_sound {u v : Nat → Bool} {t1 t2 res : CmpTag} {v1 v2 : Bool}
    (ht1 : tagSound u v t1 v1) (ht2 : tagSound u v t2 v2)
    (h : combineTags t1 t2 = some res) :
    tagSound u v res (v1 && v2) := by
  simp only [combineTags] at h
  cases h1 : tryAndDirect t1 t2 with
  | some r => rw [h1] at h; simp only [Option.some.injEq] at h; subst h; apply tryAndDirect_sound ht1 ht2 h1
  | none =>
    rw [h1] at h
    cases h2 : tryAndDirect t2 t1 with
    | some r =>
      rw [h2] at h; simp only [Option.some.injEq] at h; subst h
      rw [Bool.and_comm]; apply tryAndDirect_sound ht2 ht1 h2
    | none =>
      rw [h2] at h; apply tryAndTT_sound ht1 ht2 h

private theorem cmpMapSound_set {u v st : Nat → Bool} {tm : BitTrie (Option CmpTag)}
    (hTm : cmpMapSound u v st tm) {nid : Nat} (hn : nid < 2 ^ 13)
    {tag : CmpTag} (ht : tagSound u v tag (st nid)) :
    cmpMapSound u v st (tm.set none 13 nid (some tag)) := by
  intro q hq tag' hget
  by_cases hqn : q = nid
  · subst hqn; rw [BitTrie.getD_set_self] at hget
    simp only [Option.some.injEq] at hget; subst hget; apply ht
  · rw [BitTrie.getD_set_ne none 13 tm nid q _ hn hq (Ne.symm hqn)] at hget
    apply hTm q hq tag' hget

private theorem propagateCmpStep_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {u v : Nat → Bool} {tm : BitTrie (Option CmpTag)}
    (hTm : cmpMapSound u v (env t) tm) (nid : Nat) :
    cmpMapSound u v (env t) (propagateCmpStep (buildOutCellTrie 13 m.cells) tm nid) := by
  simp only [propagateCmpStep]
  split
  · next hn =>
    cases hm0 : tm.getD none 13 nid with
    | some _ => simp only [hm0]; apply hTm
    | none =>
      simp only [hm0]
      cases hg : (buildOutCellTrie 13 m.cells).getD none 13 nid with
      | none => simp only [hg]; apply hTm
      | some c =>
        simp only [hg]
        have hcv := outCellTrie_valid hv hg
        cases hsp : c.spec with
        | unary op aS wA wY a y =>
          cases op <;> try (simpa using hTm)
          cases aS <;> try (simpa using hTm)
          cases wA with | zero => simpa using hTm | succ wA' =>
          cases wA' with | succ _ => simpa using hTm | zero =>
          cases wY with | zero => simpa using hTm | succ wY' =>
          cases wY' with | succ _ => simpa using hTm | zero =>
          cases a with | nil => simpa using hTm | cons a0 as =>
          cases as with | cons _ _ => simpa using hTm | nil =>
          cases a0 with | zero | one | x | z => simpa using hTm | net na =>
          cases y with | nil => simpa using hTm | cons y0 ys =>
          cases ys with | cons _ _ => simpa using hTm | nil =>
          cases y0 with | zero | one | x | z => simpa using hTm | net ny =>
          simp only [Nat.zero_add]
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨rfl, ha⟩ := hc
            cases hta : tm.getD none 13 na with
            | none => apply hTm
            | some ta =>
              dsimp only
              have h1 := valid_bit_not hcv hsp t
              simp only [evalBitAt] at h1
              apply cmpMapSound_set hTm hn
              rw [h1]; apply tagSound_flip (hTm na ha ta hta)
          · apply hTm
        | binary op aS bS wA wB wY a b y =>
          cases op <;> try (simpa using hTm)
          cases aS <;> try (simpa using hTm)
          cases bS <;> try (simpa using hTm)
          cases wA with | zero => simpa using hTm | succ wA' =>
          cases wA' with | succ _ => simpa using hTm | zero =>
          cases wB with | zero => simpa using hTm | succ wB' =>
          cases wB' with | succ _ => simpa using hTm | zero =>
          cases wY with | zero => simpa using hTm | succ wY' =>
          cases wY' with | succ _ => simpa using hTm | zero =>
          cases a with | nil => simpa using hTm | cons a0 as =>
          cases as with | cons _ _ => simpa using hTm | nil =>
          cases a0 with | zero | one | x | z => simpa using hTm | net na =>
          cases b with | nil => simpa using hTm | cons b0 bs =>
          cases bs with | cons _ _ => simpa using hTm | nil =>
          cases b0 with | zero | one | x | z => simpa using hTm | net nb =>
          cases y with | nil => simpa using hTm | cons y0 ys =>
          cases ys with | cons _ _ => simpa using hTm | nil =>
          cases y0 with | zero | one | x | z => simpa using hTm | net ny =>
          simp only [Nat.zero_add]
          split
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            obtain ⟨⟨rfl, ha⟩, hb⟩ := hc
            cases hta : tm.getD none 13 na with
            | none => apply hTm
            | some ta =>
              cases htb : tm.getD none 13 nb with
              | none => apply hTm
              | some tb =>
                dsimp only
                cases hcb : combineTags ta tb with
                | none => apply hTm
                | some res =>
                  dsimp only
                  have h1 := valid_bit_and hcv hsp t
                  simp only [evalBitAt] at h1
                  apply cmpMapSound_set hTm hn
                  rw [h1]
                  apply combineTags_sound (hTm na ha ta hta) (hTm nb hb tb htb) hcb
          · apply hTm
        | _ => simpa using hTm
  · apply hTm

private theorem runCmpProp_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {xVec yVec : Nat → Bool} {xNets yNets : List (Nat × Bool)} (nets : List Nat)
    (hX : ∀ i < 128, (env t (xNets.getD i (0, false)).1 ^^ (xNets.getD i (0, false)).2) = xVec i)
    (hY : ∀ i < 128, (env t (yNets.getD i (0, false)).1 ^^ (yNets.getD i (0, false)).2) = yVec i) :
    cmpMapSound (sFlip xVec) (sFlip yVec) (env t)
      (runCmpProp (buildOutCellTrie 13 m.cells) xNets yNets nets) := by
  have hInit : cmpMapSound (sFlip xVec) (sFlip yVec) (env t) (initCmpMap xNets yNets) := by
    have haux : ∀ (xs : List Nat), (∀ i ∈ xs, i < 128) →
        ∀ (acc : BitTrie (Option CmpTag)), cmpMapSound (sFlip xVec) (sFlip yVec) (env t) acc →
        cmpMapSound (sFlip xVec) (sFlip yVec) (env t)
          (xs.foldl (fun tm i =>
            let (xn, xi) := xNets.getD i (0, false)
            let (yn, yi) := yNets.getD i (0, false)
            let uPol := if i == 127 then !xi else xi
            let vPol := if i == 127 then !yi else yi
            let tm1 := if xn < 2 ^ 13 then tm.set none 13 xn (some (.uBit i uPol)) else tm
            if yn < 2 ^ 13 then tm1.set none 13 yn (some (.vBit i vPol)) else tm1) acc) := by
      intro xs hxs acc hAcc
      induction xs generalizing acc with
      | nil => apply hAcc
      | cons i is ih =>
        simp only [List.foldl_cons]
        have hi : i < 128 := hxs i (by simp)
        apply ih (fun j hj => hxs j (by simp [hj]))
        have h1 : cmpMapSound (sFlip xVec) (sFlip yVec) (env t)
            (if (xNets.getD i (0, false)).1 < 2 ^ 13 then
              acc.set none 13 (xNets.getD i (0, false)).1 (some (.uBit i (if i == 127 then !(xNets.getD i (0, false)).2 else (xNets.getD i (0, false)).2)))
            else acc) := by
          split
          · next hlt =>
            apply cmpMapSound_set hAcc hlt
            refine ⟨hi, ?_⟩
            have hx := hX i hi
            by_cases h127 : i = 127
            · subst h127; simp only [sFlip, beq_self_eq_true, ↓reduceIte]
              rw [← hx]; cases env t (xNets.getD 127 (0, false)).1 <;> cases (xNets.getD 127 (0, false)).2 <;> rfl
            · have h127b : (i == 127) = false := by simp [h127]
              simp only [sFlip, h127b, Bool.false_eq_true, ↓reduceIte]
              rw [← hx]; cases env t (xNets.getD i (0, false)).1 <;> cases (xNets.getD i (0, false)).2 <;> rfl
          · apply hAcc
        split
        · next hlt =>
          apply cmpMapSound_set h1 hlt
          refine ⟨hi, ?_⟩
          have hy := hY i hi
          by_cases h127 : i = 127
          · subst h127; simp only [sFlip, beq_self_eq_true, ↓reduceIte]
            rw [← hy]; cases env t (yNets.getD 127 (0, false)).1 <;> cases (yNets.getD 127 (0, false)).2 <;> rfl
          · have h127b : (i == 127) = false := by simp [h127]
            simp only [sFlip, h127b, Bool.false_eq_true, ↓reduceIte]
            rw [← hy]; cases env t (yNets.getD i (0, false)).1 <;> cases (yNets.getD i (0, false)).2 <;> rfl
        · apply h1
    apply haux (List.range 128) (fun i hi => List.mem_range.mp hi) .empty
    intro _ _ _ h; simp at h
  have hFold : ∀ (ns : List Nat) (acc : BitTrie (Option CmpTag)),
      cmpMapSound (sFlip xVec) (sFlip yVec) (env t) acc →
      cmpMapSound (sFlip xVec) (sFlip yVec) (env t)
        (ns.foldl (propagateCmpStep (buildOutCellTrie 13 m.cells)) acc) := by
    intro ns
    induction ns with
    | nil => intro acc hAcc; apply hAcc
    | cons n ns ih =>
      intro acc hAcc
      simp only [List.foldl_cons]
      apply ih _ (propagateCmpStep_sound hv t hAcc n)
  apply hFold nets _ hInit

/-! ## 6. Verified Structural Proof for `epfl_max_base` (6,110 Cells) -/

private def m01BaseNets : List Nat :=
  [3541, 3556, 3564, 3521, 3515, 3503, 3491, 3471, 3634, 3649, 3445, 3431, 3417, 3403, 3389, 3375,
   3712, 3727, 3349, 3335, 3321, 3307, 3293, 3279, 3790, 3805, 3253, 3239, 3225, 3211, 3197, 3183,
   3175, 3931, 3965, 3945, 3899, 3913, 3888, 3868, 3122, 3108, 3091, 3075, 3043, 3057, 3032, 3010,
   4055, 4126, 4160, 4140, 4114, 4094, 4083, 4063, 2963, 2949, 2932, 2916, 2884, 2898, 2873, 2851,
   2829, 2837, 2812, 2792, 2765, 2751, 2740, 2718, 4336, 4316, 4305, 4285, 2691, 2677, 2666, 2644,
   2591, 2630, 2619, 2599, 2558, 2544, 2533, 2511, 4481, 4461, 4450, 4430, 2484, 2470, 2459, 2437,
   2384, 2423, 2412, 2392, 2351, 2337, 2326, 2304, 4626, 4606, 4595, 4575, 2277, 2263, 2252, 2230,
   2177, 2216, 2205, 2185, 2130, 2136, 2119, 2093, 4771, 4751, 4740, 4720, 4807, 4837, 4823]

private def m23BaseNets : List Nat :=
  [3547, 3535, 3570, 3527, 3509, 3497, 3485, 3477, 3465, 3459, 3451, 3437, 3423, 3409, 3395, 3381,
   3369, 3363, 3355, 3341, 3327, 3313, 3299, 3285, 3273, 3267, 3259, 3245, 3231, 3217, 3203, 3189,
   3169, 3937, 3959, 3951, 3905, 3919, 3882, 3874, 3128, 3114, 3097, 3081, 3049, 3063, 3026, 3016,
   4049, 4132, 4154, 4146, 4108, 4100, 4077, 4069, 2969, 2955, 2938, 2922, 2890, 2904, 2867, 2857,
   2823, 2843, 2806, 2798, 2771, 2757, 2734, 2724, 4330, 4322, 4299, 4291, 2697, 2683, 2660, 2650,
   2585, 2636, 2613, 2605, 2564, 2550, 2527, 2517, 4475, 4467, 4444, 4436, 2490, 2476, 2453, 2443,
   2378, 2429, 2406, 2398, 2357, 2343, 2320, 2310, 4620, 4612, 4589, 4581, 2283, 2269, 2246, 2236,
   2171, 2222, 2199, 2191, 2150, 2142, 2113, 2103, 4765, 4757, 4734, 4726, 4813, 4843, 4829]

private def inNetsOf (k : Nat) : List (Nat × Bool) := (List.range 128).map fun i => (2 + k * 128 + i, false)
private def m01AllNets : List (Nat × Bool) := (m01BaseNets.map (·, true)) ++ [(2081, false)]
private def m23AllNets : List (Nat × Bool) := (m23BaseNets.map (·, true)) ++ [(808, false)]

set_option maxRecDepth 131072 in
private def max_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_max_base)

/-- Extract the topo-sorted net IDs inside the transitive fanin cone of `root` stopping at `stops`. -/
private def coneNetsInTopo (m : YosysModule) (topo : List Nat) (root : Nat) (stops : List Nat) : List Nat :=
  let tr := buildOutCellTrie 13 m.cells
  let stopTr := stops.foldl (fun t n => if n < 2 ^ 13 then t.set false 13 n true else t) BitTrie.empty
  let rec bfs (fuel : Nat) (q : List Nat) (seen : BitTrie Bool) : BitTrie Bool :=
    match fuel, q with
    | 0, _ | _, [] => seen
    | fuel' + 1, u :: qs =>
      if u < 2 ^ 13 && !seen.getD false 13 u && !stopTr.getD false 13 u then
        let seen' := seen.set false 13 u true
        match tr.getD none 13 u with
        | none => bfs fuel' qs seen'
        | some c =>
          let ins := (combCellInBits c.spec).filterMap fun b => match b with | .net n => some n | _ => none
          bfs fuel' (ins ++ qs) seen'
      else bfs fuel' qs seen
  let seen := bfs 16384 [root] .empty
  let idxTr := buildIdxCellTrie 13 m.cells
  topo.filterMap fun idx =>
    match idxTr.getD none 13 idx with
    | some c =>
      match combCellOutBits c.spec with
      | [.net nid] => if nid < 2 ^ 13 && seen.getD false 13 nid then some nid else none
      | _ => none
    | none => none

set_option maxRecDepth 131072 in
private def c10_cone : List Nat :=
  nat_list_eval% (coneNetsInTopo epfl_max_base max_base_topo 2087 (List.range 256 |>.map (2 + ·)))

set_option maxRecDepth 131072 in
private def c32_cone : List Nat :=
  nat_list_eval% (coneNetsInTopo epfl_max_base max_base_topo 2097 (List.range 256 |>.map (258 + ·)))

set_option maxRecDepth 131072 in
private def ctop_cone : List Nat :=
  nat_list_eval% (coneNetsInTopo epfl_max_base max_base_topo 643
    (m01AllNets.map Prod.fst ++ m23AllNets.map Prod.fst))

private def checkBaseCmp (tr : BitTrie (Option Cell)) (xNets yNets : List (Nat × Bool))
    (cone : List Nat) (root w126 : Nat) : Bool :=
  let tm := runCmpProp tr xNets yNets cone
  decide (tm.getD none 13 root = some (.w (rangeMask 0 128) 127 127 false)) &&
  decide (tm.getD none 13 w126 = some (.w (rangeMask 0 127) 126 127 false))

private def checkMaxBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 13 m.cells
  -- All 3 128-bit signed comparators via universal forward propagator
  checkBaseCmp tr (inNetsOf 1) (inNetsOf 0) c10_cone 2087 2077 &&
  checkBaseCmp tr (inNetsOf 3) (inNetsOf 2) c32_cone 2097 804 &&
  checkBaseCmp tr m23AllNets m01AllNets ctop_cone 643 4874 &&
  -- Sign-bit 127 gates (`a && !( !b && w126 ) = a && b`)
  checkCone3 13 tr 4 (.net 129) (.net 257) (.net 2077) (.net 2081) (fun a b w => a && !(!b && w)) &&
  checkCone3 13 tr 4 (.net 385) (.net 513) (.net 804)  (.net 808)  (fun a b w => a && !(!b && w)) &&
  checkCone3 13 tr 4 (.net 2081) (.net 808) (.net 4874) (.net 641) (fun a b w => a && !(!b && w)) &&
  -- 127-bit inverted muxes `m01`, `m23`, positive `result[0..126]`, and `address[0]`
  (List.range 127).all (fun i =>
    checkCone3 13 tr 4 (.net (2 + i)) (.net (130 + i)) (.net 2087) (.net (m01BaseNets.getD i 0))
      (fun a b s => !(if s then b else a)) &&
    checkCone3 13 tr 4 (.net (258 + i)) (.net (386 + i)) (.net 2097) (.net (m23BaseNets.getD i 0))
      (fun a b s => !(if s then b else a)) &&
    checkCone3 13 tr 4 (.net (m01BaseNets.getD i 0)) (.net (m23BaseNets.getD i 0)) (.net 643) (.net (514 + i))
      (fun a b s => if s then !b else !a)) &&
  checkCone3 13 tr 4 (.net 2087) (.net 2097) (.net 643) (.net 642) (fun a b s => if s then b else a) &&
  -- Output ports are single-bit nets in `514..643`
  m.outputPorts.all (fun p =>
    match p.bits with
    | [.net nid] => decide (514 ≤ nid && nid ≤ 643)
    | _ => false)

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 131072 in
private theorem max_base_struct_ok : checkMaxBaseStruct epfl_max_base = true := by decide

private theorem w126_of_sign_gt {x y : Nat → Bool}
    (hx : x 127 = true) (hy : y 127 = false) :
    wMask (sFlip y) (sFlip x) (rangeMask 0 127) 127 = true := by
  simp only [wMask, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  intro j hj
  by_cases htb : (rangeMask 0 127).testBit j = true
  · rw [rangeMask_testBit, decide_eq_true_eq] at htb
    right; right
    have hst := noGtRange_step_hi (sFlip y) (sFlip x) (lo := j + 1) (hi := 127) (by omega) (by omega) (by omega)
    rw [hst]
    simp [sFlip, hx, hy]
  · left; simp [htb]

private theorem checkBaseCmp_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {xVec yVec : Nat → Bool} {xNets yNets : List (Nat × Bool)} {cone : List Nat}
    {root w126 : Nat} (hroot : root < 2 ^ 13) (hw : w126 < 2 ^ 13)
    (hX : ∀ i < 128, (env t (xNets.getD i (0, false)).1 ^^ (xNets.getD i (0, false)).2) = xVec i)
    (hY : ∀ i < 128, (env t (yNets.getD i (0, false)).1 ^^ (yNets.getD i (0, false)).2) = yVec i)
    (h : checkBaseCmp (buildOutCellTrie 13 m.cells) xNets yNets cone root w126 = true) :
    env t root = geS xVec yVec ∧
    env t w126 = wMask (sFlip xVec) (sFlip yVec) (rangeMask 0 127) 127 := by
  simp only [checkBaseCmp, Bool.and_eq_true, decide_eq_true_eq] at h
  have hTm := runCmpProp_sound hv t cone hX hY
  have hr := hTm root hroot _ h.1
  have hw' := hTm w126 hw _ h.2
  simp only [tagSound, Bool.xor_false] at hr hw'
  refine ⟨?_, hw'.2.2.2⟩
  rw [hr.2.2.2, wMask_range_eq_geU (sFlip xVec) (sFlip yVec) 128 (by omega) (by omega)]
  rfl

private theorem max_base_spec (env : NetEnv) (hv : epfl_max_base.valid env)
    (p : Port) (hp : p ∈ epfl_max_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hS := max_base_struct_ok
  simp only [checkMaxBaseStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hc10, hc32⟩, hctop⟩, hs01⟩, hs23⟩, hsres⟩, hMux⟩, ha0⟩, hPorts⟩ := hS
  have hInNet : ∀ k i, i < 128 →
      (env t ((inNetsOf k).getD i (0, false)).1 ^^ ((inNetsOf k).getD i (0, false)).2) = inVec (env t) k i := by
    intro k i hi
    simp only [inNetsOf, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi,
               Option.map_some, Option.getD_some, Bool.xor_false, inVec]
  -- Comparator 1: in1 >=_s in0 (`net 2087`)
  have ⟨h10, hw10⟩ := checkBaseCmp_sound hv t (xVec := inVec (env t) 1) (yVec := inVec (env t) 0)
    (by omega) (by omega) (hInNet 1) (hInNet 0) hc10
  -- Comparator 2: in3 >=_s in2 (`net 2097`)
  have ⟨h32, hw32⟩ := checkBaseCmp_sound hv t (xVec := inVec (env t) 3) (yVec := inVec (env t) 2)
    (by omega) (by omega) (hInNet 3) (hInNet 2) hc32
  -- Intermediate vectors m01 and m23
  let m01V := vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))
  let m23V := vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2))
  have hm01_127 : env t 2081 = m01V 127 := by
    have h1 := checkCone3_sound hv t hs01
    simp only [evalBitAt] at h1
    dsimp only [m01V]
    rw [h1, hw10, maxSign_eq_and]
    simp only [inVec, show 2 + 0 * 128 + 127 = 129 from rfl, show 2 + 1 * 128 + 127 = 257 from rfl]
    cases hx : env t 129 <;> cases hy : env t 257
    · simp
    · simp
    · have hwT := w126_of_sign_gt (x := inVec (env t) 0) (y := inVec (env t) 1)
        (by simpa [inVec] using hx) (by simpa [inVec] using hy)
      simp [hwT]
    · simp
  have hm23_127 : env t 808 = m23V 127 := by
    have h1 := checkCone3_sound hv t hs23
    simp only [evalBitAt] at h1
    dsimp only [m23V]
    rw [h1, hw32, maxSign_eq_and]
    simp only [inVec, show 2 + 2 * 128 + 127 = 385 from rfl, show 2 + 3 * 128 + 127 = 513 from rfl]
    cases hx : env t 385 <;> cases hy : env t 513
    · simp
    · simp
    · have hwT := w126_of_sign_gt (x := inVec (env t) 2) (y := inVec (env t) 3)
        (by simpa [inVec] using hx) (by simpa [inVec] using hy)
      simp [hwT]
    · simp
  have hm01_lo : ∀ i < 127, env t (m01BaseNets.getD i 0) = !m01V i := by
    intro i hi
    have h1 := checkCone3_sound hv t (hMux i (List.mem_range.mpr hi)).1.1
    change evalBitAt (env t) (.net (m01BaseNets.getD i 0)) = _
    rw [h1]; simp [evalBitAt_net, h10, m01V, vecMux, inVec]
  have hm23_lo : ∀ i < 127, env t (m23BaseNets.getD i 0) = !m23V i := by
    intro i hi
    have h1 := checkCone3_sound hv t (hMux i (List.mem_range.mpr hi)).1.2
    change evalBitAt (env t) (.net (m23BaseNets.getD i 0)) = _
    rw [h1]; simp [evalBitAt_net, h32, m23V, vecMux, inVec]
  have hm01_all : ∀ i < 128, (env t (m01AllNets.getD i (0, false)).1 ^^ (m01AllNets.getD i (0, false)).2) = m01V i := by
    intro i hi
    by_cases h127 : i = 127
    · subst h127
      have hget : m01AllNets.getD 127 (0, false) = (2081, false) := rfl
      rw [hget]; simp [hm01_127]
    · have hlt : i < 127 := by omega
      have hlen : m01BaseNets.length = 127 := by rfl
      have hget : m01AllNets.getD i (0, false) = (m01BaseNets.getD i 0, true) := by
        have happ : (m01BaseNets.map (·, true) ++ [(2081, false)])[i]? = (m01BaseNets.map (·, true))[i]? :=
          List.getElem?_append_left (by rw [List.length_map, hlen]; omega)
        have hme : m01BaseNets[i]? = some m01BaseNets[i] :=
          List.getElem?_eq_getElem (by omega : i < m01BaseNets.length)
        simp only [m01AllNets, List.getD_eq_getElem?_getD, happ, List.getElem?_map, hme,
                   Option.map_some, Option.getD_some]
      rw [hget, hm01_lo i hlt]; simp
  have hm23_all : ∀ i < 128, (env t (m23AllNets.getD i (0, false)).1 ^^ (m23AllNets.getD i (0, false)).2) = m23V i := by
    intro i hi
    by_cases h127 : i = 127
    · subst h127
      have hget : m23AllNets.getD 127 (0, false) = (808, false) := rfl
      rw [hget]; simp [hm23_127]
    · have hlt : i < 127 := by omega
      have hlen : m23BaseNets.length = 127 := by rfl
      have hget : m23AllNets.getD i (0, false) = (m23BaseNets.getD i 0, true) := by
        have happ : (m23BaseNets.map (·, true) ++ [(808, false)])[i]? = (m23BaseNets.map (·, true))[i]? :=
          List.getElem?_append_left (by rw [List.length_map, hlen]; omega)
        have hme : m23BaseNets[i]? = some m23BaseNets[i] :=
          List.getElem?_eq_getElem (by omega : i < m23BaseNets.length)
        simp only [m23AllNets, List.getD_eq_getElem?_getD, happ, List.getElem?_map, hme,
                   Option.map_some, Option.getD_some]
      rw [hget, hm23_lo i hlt]; simp
  -- Comparator 3: m23 >=_s m01 (`net 643`)
  have ⟨htop, hwtop⟩ := checkBaseCmp_sound hv t (xVec := m23V) (yVec := m01V)
    (by omega) (by omega) hm23_all hm01_all hctop
  -- Final outputs: result[0..126], result[127] (641), address[0] (642), address[1] (643)
  have hResLo : ∀ i < 127, env t (514 + i) = vecMux m01V m23V (geS m23V m01V) i := by
    intro i hi
    have h1 := checkCone3_sound hv t (hMux i (List.mem_range.mpr hi)).2
    change evalBitAt (env t) (.net (514 + i)) = _
    rw [h1]; simp only [evalBitAt_net, htop, hm01_lo i hi, hm23_lo i hi, Bool.not_not, vecMux]
  have hRes127 : env t 641 = vecMux m01V m23V (geS m23V m01V) 127 := by
    have h1 := checkCone3_sound hv t hsres
    simp only [evalBitAt] at h1
    rw [h1, hm01_127, hm23_127, hwtop, maxSign_eq_and]
    cases hx : m01V 127 <;> cases hy : m23V 127
    · simp
    · simp
    · have hwT := w126_of_sign_gt (x := m01V) (y := m23V) hx hy
      simp [hwT]
    · simp
  have hAddr0 : env t 642 = if geS m23V m01V then geS (inVec (env t) 3) (inVec (env t) 2) else geS (inVec (env t) 1) (inVec (env t) 0) := by
    have h1 := checkCone3_sound hv t ha0
    change evalBitAt (env t) (.net 642) = _
    rw [h1]; simp [evalBitAt_net, h10, h32, htop]
  have hpOk := hPorts p hp
  clear hp hc10 hc32 hctop hs01 hs23 hsres hMux ha0 hPorts hw10 hw32 hwtop hm01_127 hm23_127 hm01_lo hm23_lo hm01_all hm23_all h10 h32 hInNet
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hpOk
    | nil =>
      cases b with
      | net nid =>
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = maxOutBitVal (env t) nid := by
          simp only [evalBitAt, maxOutBitVal]
          by_cases hlt : nid < 642
          · simp only [hpOk.1, hlt, decide_true, Bool.and_self, ↓reduceIte]
            by_cases h127 : nid = 641
            · subst h127; apply hRes127
            · have hr := hResLo (nid - 514) (by omega)
              rw [show 514 + (nid - 514) = nid by omega] at hr
              apply hr
          · by_cases ha0eq : nid = 642
            · subst ha0eq; simp [hAddr0, m01V, m23V]
            · have ha1eq : nid = 643 := by omega
              subst ha1eq; simp [htop, m01V, m23V]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [maxPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ## 7. End-to-End Spec Proof for `epfl_max_opt` -/

private theorem max_opt_spec (env : NetEnv) (hv : epfl_max_opt.valid env)
    (p : Port) (hp : p ∈ epfl_max_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hS := max_opt_struct_ok
  have hB := max_base_struct_ok
  simp only [checkMaxBaseStruct, Bool.and_eq_true, List.all_eq_true] at hB
  have hPorts := hB.2
  simp only [checkMaxOptStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hInvLow, hInvMsb⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi0, hhi1⟩, hnc10⟩, hnc32⟩, haddr1⟩, hna1⟩, haddr0⟩, hs01⟩, hs23⟩, hs127⟩, hMux⟩⟩ := hS
  have hIL : ∀ k ∈ [0, 1, 2], ∀ i < 127,
      evalBitAt (env t) (invInBit maxBaseId k i) = !inVec (env t) k i := by
    intro k hk i hi
    have h1 := isNotOf_sound hv (hInvLow k hk i (List.mem_range.mpr hi)) t
    simpa [inBit, inVec, evalBitAt] using h1
  have hIM : ∀ k ∈ [1, 2, 3],
      evalBitAt (env t) (invInBit maxBaseId k 127) = !inVec (env t) k 127 := by
    intro k hk
    have h1 := isNotOf_sound hv (hInvMsb k hk) t
    simpa [inBit, inVec, evalBitAt] using h1
  have e10 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 1 (by simp)) hc0
  have e20 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 2 (by simp)) hc1
  have e30 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 3 (by simp)) hc2
  have e21 := checkRad3Cmp_sound hv t (hIL 1 (by simp)) (hIM 2 (by simp)) hc3
  have e31 := checkRad3Cmp_sound hv t (hIL 1 (by simp)) (hIM 3 (by simp)) hc4
  have e32 := checkRad3Cmp_sound hv t (hIL 2 (by simp)) (hIM 3 (by simp)) hc5
  let m01V := vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))
  let m23V := vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2))
  have ehi0 := isOrOf_sound hv hhi0 t
  have ehi1 := isOrOf_sound hv hhi1 t
  have enc10 := isNotOf_sound hv hnc10 t
  have enc32 := isNotOf_sound hv hnc32 t
  have eaddr1 := checkGateMux14_sound hv t enc10 haddr1
  have hAddr1 : env t 643 = geS m23V m01V := by
    change evalBitAt (env t) (.net 643) = _
    simp only [eaddr1, ehi0, ehi1, e10, e20, e30, e21, e31]
    dsimp only [m01V, m23V]
    symm; apply geS_allpairs_addr1
  have ena1 := isNotOf_sound hv hna1 t
  have eaddr0 := checkGateMux14_sound hv t ena1 haddr0
  have hAddr0 : env t 642 = if geS m23V m01V then geS (inVec (env t) 3) (inVec (env t) 2) else geS (inVec (env t) 1) (inVec (env t) 0) := by
    change evalBitAt (env t) (.net 642) = _
    simp only [eaddr0, evalBitAt_net, hAddr1, e10, e32]
  have hRes127 : env t 641 = vecMux m01V m23V (geS m23V m01V) 127 := by
    have e01 := isAndOf_sound hv hs01 t
    have e23 := isAndOf_sound hv hs23 t
    have er  := isAndOf_sound hv hs127 t
    simp only [evalBitAt, inBit] at e01 e23 er
    rw [er, e01, e23, maxSign_eq_and m01V m23V]
    dsimp only [m01V, m23V]
    rw [maxSign_eq_and (inVec (env t) 0) (inVec (env t) 1),
        maxSign_eq_and (inVec (env t) 2) (inVec (env t) 3)]
    simp [inVec]
  have hResLo : ∀ i < 127, env t (514 + i) = vecMux m01V m23V (geS m23V m01V) i := by
    intro i hi
    have hm := hMux i (List.mem_range.mpr hi)
    have em01 := checkGateMux14_sound hv t enc10 hm.1.1
    have em23 := checkGateMux14_sound hv t enc32 hm.1.2
    have eres := checkGateMux14_sound hv t ena1 hm.2
    change evalBitAt (env t) (.net (514 + i)) = _
    simp only [eres, em01, em23, evalBitAt_net, hAddr1, e10, e32, inBit, m01V, m23V, vecMux, inVec]
  have hpOk := hPorts p hp
  clear hp hB hPorts hInvLow hInvMsb hc0 hc1 hc2 hc3 hc4 hc5 hhi0 hhi1 hnc10 hnc32 haddr1 hna1 haddr0 hs01 hs23 hs127 hMux
  clear hIL hIM e10 e20 e30 e21 e31 e32 ehi0 ehi1 enc10 enc32 eaddr1 ena1 eaddr0
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hpOk
    | nil =>
      cases b with
      | net nid =>
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = maxOutBitVal (env t) nid := by
          simp only [evalBitAt, maxOutBitVal]
          by_cases hlt : nid < 642
          · simp only [hpOk.1, hlt, decide_true, Bool.and_self, ↓reduceIte]
            by_cases h127 : nid = 641
            · subst h127; apply hRes127
            · have hr := hResLo (nid - 514) (by omega)
              rw [show 514 + (nid - 514) = nid by omega] at hr
              apply hr
          · by_cases ha0eq : nid = 642
            · subst ha0eq; simp [hAddr0, m01V, m23V]
            · have ha1eq : nid = 643 := by omega
              subst ha1eq; simp [hAddr1, m01V, m23V]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [maxPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ## 8. End-to-End Unconditional `≃_sync` Theorem -/

set_option maxRecDepth 131072 in
private def max_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_max_opt)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem max_base_dag_ok : checkCombDag 13 epfl_max_base max_base_topo = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem max_opt_dag_ok : checkCombDag 14 epfl_max_opt max_opt_topo = true := by decide

private theorem max_ports_eq : epfl_max_base.ports = epfl_max_opt.ports := rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 131072 in
private theorem max_inputs_present :
    (List.range 512).all (fun i => epfl_max_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem max_spec_dep (p : Port) (hp : p ∈ epfl_max_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_max_base.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    maxPortSpec p st₁ = maxPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp max_inputs_present
  have hbit : ∀ i < 512, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hVec : ∀ k < 4, ∀ i < 128, inVec st₁ k i = inVec st₂ k i := fun k hk i hi => by
    simpa [inVec, show 2 + (k * 128 + i) = 2 + k * 128 + i by omega] using hbit (k * 128 + i) (by omega)
  have hgeS : ∀ u₁ u₂ v₁ v₂ : Nat → Bool,
      (∀ i < 128, u₁ i = u₂ i) → (∀ i < 128, v₁ i = v₂ i) → geS u₁ v₁ = geS u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv
    simp only [geS]
    apply geU_congr <;> intro i hi <;> simp [sFlip, hu i hi, hv i hi, hu 127 (by omega), hv 127 (by omega)]
  have hc10 : geS (inVec st₁ 1) (inVec st₁ 0) = geS (inVec st₂ 1) (inVec st₂ 0) :=
    hgeS _ _ _ _ (hVec 1 (by omega)) (hVec 0 (by omega))
  have hc32 : geS (inVec st₁ 3) (inVec st₁ 2) = geS (inVec st₂ 3) (inVec st₂ 2) :=
    hgeS _ _ _ _ (hVec 3 (by omega)) (hVec 2 (by omega))
  have hm01 : ∀ i < 128,
      vecMux (inVec st₁ 0) (inVec st₁ 1) (geS (inVec st₁ 1) (inVec st₁ 0)) i =
      vecMux (inVec st₂ 0) (inVec st₂ 1) (geS (inVec st₂ 1) (inVec st₂ 0)) i := by
    intro i hi; simp [vecMux, hc10, hVec 0 (by omega) i hi, hVec 1 (by omega) i hi]
  have hm23 : ∀ i < 128,
      vecMux (inVec st₁ 2) (inVec st₁ 3) (geS (inVec st₁ 3) (inVec st₁ 2)) i =
      vecMux (inVec st₂ 2) (inVec st₂ 3) (geS (inVec st₂ 3) (inVec st₂ 2)) i := by
    intro i hi; simp [vecMux, hc32, hVec 2 (by omega) i hi, hVec 3 (by omega) i hi]
  have hctop := hgeS _ _ _ _ hm23 hm01
  clear hAll hIn hbit hVec hgeS
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [maxPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [maxPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [maxPortSpec]
      | nil =>
        simp only [maxPortSpec, maxOutBitVal]
        by_cases h1 : (decide (514 ≤ nid) && decide (nid < 642)) = true
        · have h1' : 514 ≤ nid ∧ nid < 642 := by simpa [Bool.and_eq_true] using h1
          simp only [if_pos h1]
          have hmuxEq : ∀ (a₁ a₂ b₁ b₂ : Nat → Bool) (s₁ s₂ : Bool) (i : Nat),
              a₁ i = a₂ i → b₁ i = b₂ i → s₁ = s₂ → vecMux a₁ b₁ s₁ i = vecMux a₂ b₂ s₂ i := by
            intro a₁ a₂ b₁ b₂ s₁ s₂ i ha hb hs; simp [vecMux, ha, hb, hs]
          simp only [hmuxEq _ _ _ _ _ _ _ (hm01 (nid - 514) (by omega)) (hm23 (nid - 514) (by omega)) hctop]
        · simp only [if_neg h1]
          by_cases h2 : nid = 642
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, hctop]; simp only [hc10, hc32]
          · by_cases h3 : nid = 643
            · subst h3; simp [hctop]
            · simp [h2, h3]

/-- **Main Theorem (`epfl_max_syncEquiv`):**
    The real 6,110-cell EPFL `max` benchmark (`56` LUT-6 levels, `495` Direct AIG LTP) and our
    all-pairs parallel balanced radix-3 signed maximum netlist (`6` LUT-6 levels under `if -K 6`,
    **9.3× shallower**; `7` levels after `synth`+`resyn2`; `31` CMOS2 LTP; `47` Direct AIG LTP)
    are unconditionally synchronously equivalent (`≃_sync`) over all `2⁵¹²` inputs. -/
theorem epfl_max_syncEquiv :
    epfl_max_base.toStreamModule ≃_sync epfl_max_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec maxPortSpec max_ports_eq max_base_dag_ok max_opt_dag_ok
    max_spec_dep max_base_spec max_opt_spec

#print axioms epfl_max_syncEquiv

end Graphiti.RTLIL.EpflMaxOpt
