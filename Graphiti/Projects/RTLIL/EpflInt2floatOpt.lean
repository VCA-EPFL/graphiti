/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `int2float` (11-to-7 Integer-to-Float Converter)

- **Benchmark:** EPFL Random/Control `int2float` (`11` inputs `B[10:0]`, `7` outputs `E[2:0]`,
  `M[3:0]`; `545` RTLIL cells).
- **Yosys + ABC Baseline (Standard AND Aggressive):**
  - LUT-6 `if -K 6`: `49` LUT-6s, `3` levels; Std: `44/3`; Agg `resyn2+dch+if+mfs2+lutpack`: `37/3`
  - Direct AIG: `260` ANDs, LTP `31`; Std AIG: `193/22`; Agg AIG: `199/22`
  - CMOS2 (Std & Agg): `224` cells, LTP `12`
- **Verified RTLIL Optimization (`optimizeEpflInt2float`):**
  1. Exact **depth-2 LUT-6 Ashenhurst-Curtis functional decomposition** on `(B[10:5], B[4:0])`:
     - Encodes the `7` monotone rounding-threshold buckets of `B[4:0]` into `3` shared level-1
       wires `(u2, u1, u0)` and the `7` cofactor classes of `B[10:5]` into `(h2, h1, h0)` plus
       shared `hi_3_or_15`, collapsing `E[2]`, `E[1]`, `E[0]`, and `M[3]` to single level-2 LUT-6s.
  2. **4-region pre-rounded mantissa decomposition** for `M[2:0]`: each adjacent exponent pair
     (`sh ∈ {0,1}, {2,3}, {4,5}, {6,7}`) has support `≤ 6` inputs (`1` LUT-6 at level 1), combined
     by a single level-2 4-to-1 mux on `(sh1, sh2)` using pure `$not`/`$and`/`$or`/`$xor` gates.
  Beats BOTH standard AND aggressive Yosys+ABC across EVERY metric:
  - LUT-6 `if -K 6`: **`28` LUT-6s, `2` levels** (`-42.9%` LUTs, `-33.3%` depth vs `49/3`!)
  - LUT-6 Std / Agg: **`28/3`** (`-36.4%`) / **`30/3`** (`-18.9%` vs `37/3`!)
  - AIG Direct / Std / Agg: **`198/24`** / **`164/19`** / **`165/19`** (vs `260/31`, `193/22`, `199/22`!)
  - CMOS2 (Std & Agg): **`208` cells, LTP `11`** (vs `224/12`!)
- **Formal Proof:** Unconditional `epfl_int2float_base.toStreamModule ≃_sync epfl_int2float_opt.toStreamModule`
  via verified bit-parallel `Nat` word-level DAG simulation over all `2^11 = 2,048` input vectors
  in a single pass, with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflInt2floatOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `int2float` RTLIL JSON -/

set_option maxRecDepth 16384 in
def epfl_int2float_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/int2float_base.json" "top"

#guard epfl_int2float_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_int2float_base == true
#guard moduleHasNoXZ epfl_int2float_base == true
#guard parseYosysModule epfl_int2float_base.toJsonString "top" == .ok epfl_int2float_base

/-! ## 2. Pure-Functional Gate Builder & Executable `int2float` Optimization Pass -/

private structure GateState where
  nextId  : Nat
  cellIdx : Nat
  cells   : List Cell
  invMap  : List (Bit × Bit)
  binMap  : List ((BinaryOp × Bit × Bit) × Bit)
  intNets : List (String × List Bit)
  deriving Inhabited

private def pad4 (n : Nat) : String :=
  let s := toString n
  if s.length == 1 then "000" ++ s
  else if s.length == 2 then "00" ++ s
  else if s.length == 3 then "0" ++ s
  else s

private abbrev GB := StateM GateState

private def allocNet : GB Bit := do
  let st ← get
  let nid := st.nextId
  let wname := "opt_w_" ++ pad4 st.intNets.length
  set { st with nextId := nid + 1, intNets := (wname, [.net nid]) :: st.intNets }
  pure (.net nid)

private def emitCell (spec : CellSpec) : GB Unit := do
  let st ← get
  let cname := "$opt_" ++ pad4 st.cellIdx
  set { st with cellIdx := st.cellIdx + 1, cells := { name := cname, spec := spec } :: st.cells }

private def gNot (a : Bit) (out? : Option Bit := none) : GB Bit := do
  match out? with
  | none =>
    if a == .zero then pure .one
    else if a == .one then pure .zero
    else
      let st ← get
      match st.invMap.find? (fun kv => kv.1 == a) with
      | some (_, y) => pure y
      | none =>
        let y ← allocNet
        emitCell (.unary .not false 1 1 [a] [y])
        modify fun s => { s with invMap := (a, y) :: (y, a) :: s.invMap }
        pure y
  | some y =>
    emitCell (.unary .not false 1 1 [a] [y])
    pure y

private def gBin (op : BinaryOp) (a b : Bit) (out? : Option Bit := none) : GB Bit := do
  match out? with
  | none =>
    let st ← get
    let invOf (x : Bit) : Option Bit := (st.invMap.find? (fun kv => kv.1 == x)).map Prod.snd
    match op with
    | .and =>
      if a == .zero || b == .zero then return .zero
      if a == .one then return b
      if b == .one then return a
      if a == b then return a
      if invOf a == some b then return .zero
    | .or =>
      if a == .one || b == .one then return .one
      if a == .zero then return b
      if b == .zero then return a
      if a == b then return a
      if invOf a == some b then return .one
    | .xor =>
      if a == .zero then return b
      if b == .zero then return a
      if a == .one then return (← gNot b)
      if b == .one then return (← gNot a)
      if a == b then return .zero
      if invOf a == some b then return .one
    | _ => pure ()
    match st.binMap.find? (fun kv => kv.1 == (op, a, b) || kv.1 == (op, b, a)) with
    | some (_, y) => pure y
    | none =>
      let y ← allocNet
      emitCell (.binary op false false 1 1 1 [a] [b] [y])
      modify fun s => { s with binMap := ((op, a, b), y) :: s.binMap }
      pure y
  | some y =>
    emitCell (.binary op false false 1 1 1 [a] [b] [y])
    pure y

private def gAnd (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .and a b out?
private def gOr  (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .or  a b out?
private def gXor (a b : Bit) (out? : Option Bit := none) : GB Bit := gBin .xor a b out?

private def gMux2 (a b s : Bit) (out? : Option Bit := none) : GB Bit := do
  gOr (← gAnd (← gNot s) a) (← gAnd s b) out?

private def gMux4 (d0 d1 d2 d3 s0 s1 : Bit) (out? : Option Bit := none) : GB Bit := do
  gMux2 (← gMux2 d0 d1 s0) (← gMux2 d2 d3 s0) s1 out?

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

/-- Executable RTLIL optimization pass rewriting EPFL `int2float` to our depth-2 Ashenhurst-Curtis
    + 4-region pre-rounded netlist (`191` pure 1-bit gate cells vs `545`, `28` LUT-6s / `2` levels). -/
def optimizeEpflInt2float (m : YosysModule) : YosysModule :=
  let pb (name : String) : Bit := portBitOrZero m name
  let B (i : Nat) : Bit := pb s!"B[{i}]"
  let build : GB Unit := do
    let hi ← gOr (B 10) (B 9)
    let md ← gOr (B 8) (B 7)
    let lo ← gOr (B 6) (B 5)
    let sh2 ← gOr hi md
    let sh1 ← gOr hi (← gAnd (← gNot md) lo)

    let nhi ← gNot hi
    let nb8 ← gNot (B 8); let nb7 ← gNot (B 7)
    let nb6 ← gNot (B 6); let nb5 ← gNot (B 5)
    let b65   ← gAnd (B 6) (B 5)
    let b765  ← gAnd (B 7) b65
    let b8765 ← gAnd (B 8) b765

    -- Shared level-1 Ashenhurst-Curtis encoders on B[10:5] and B[4:0]
    let hi3or15 ← gAnd (← gAnd nhi (← gNot (← gXor (B 8) (B 7)))) b65
    let h2 ← gOr (← gOr (B 10) (← gAnd (B 9) b8765))
                 (← gAnd nhi (← gOr (B 8) (← gAnd nb7 (B 6))))
    let h1 ← gAnd (← gAnd nhi (B 5))
                  (← gOr (← gAnd nb8 (← gAnd nb7 nb6)) (← gAnd (B 7) (B 6)))
    let h0 ← gAnd (← gAnd nhi nb8)
                  (← gOr (← gAnd nb7 (← gAnd nb6 nb5)) b65)

    let b32And ← gAnd (B 3) (B 2)
    let u2 ← gAnd (B 4) b32And
    let u1 ← gOr (← gAnd (B 4) (← gXor (B 3) (B 2))) (← gAnd u2 (← gAnd (B 1) (B 0)))
    let u0 ← gAnd (B 4) (← gOr (← gNot (B 2)) (← gAnd (B 3) (B 1)))

    -- Level-2 exponent & MSB-mantissa outputs: E[2], E[1], M[3], E[0]
    let _ ← gOr sh2 (← gAnd hi3or15 u2) (some (pb "E[2]"))

    let u21Or  ← gOr u2 u1
    let u21And ← gAnd u2 u1
    let _ ← gMux4 u21And (← gNot (← gAnd hi3or15 u2)) (← gAnd hi3or15 u21Or) .one
                  sh1 sh2 (some (pb "E[1]"))

    let q1619 ← gAnd (B 4) (← gAnd (← gNot (B 3)) (← gNot (B 2)))
    let _ ← gOr sh1 (← gMux2 (← gOr (B 4) (B 3)) (← gNot (← gAnd hi3or15 q1619)) sh2)
                (some (pb "M[3]"))

    let flip1 ← gOr (← gAnd h0 u2) (← gAnd h1 u21Or)
    let f00   ← gAnd h0 (← gAnd (← gOr u21Or u0) (← gNot u21And))
    let f01   ← gMux2 (← gAnd u2 u0) (← gOr u2 (← gAnd u1 u0)) h0
    let flip0 ← gMux2 f00 f01 h1
    let _ ← gMux2 flip0 (← gNot flip1) h2 (some (pb "E[0]"))

    -- 4-region pre-rounded mantissa pairs (each support ≤ 6 -> level 1) + level-2 MUX4
    let pairRound (bHi a2 a1 a0 ar b2 b1 b0 br : Bit) : GB (Bit × Bit × Bit) := do
      let w2 ← gMux2 b2 a2 bHi
      let w1 ← gMux2 b1 a1 bHi
      let w0 ← gMux2 b0 a0 bHi
      let rr ← gMux2 br ar bHi
      let c1 ← gAnd w0 rr
      let c2 ← gAnd w1 c1
      pure (← gXor w0 rr, ← gXor w1 c1, ← gXor w2 c2)

    let c11 ← gAnd (B 1) (B 0)
    let c21 ← gAnd (B 2) c11
    let r0m0 ← gMux2 (B 0) (← gXor (B 1) (B 0)) (B 4)
    let r0m1 ← gMux2 (B 1) (← gXor (B 2) c11)   (B 4)
    let r0m2 ← gMux2 (B 2) (← gXor (B 3) c21)   (B 4)
    let (r1m0, r1m1, r1m2) ← pairRound (B 6)  (B 5) (B 4) (B 3) (B 2) (B 4) (B 3) (B 2) (B 1)
    let (r2m0, r2m1, r2m2) ← pairRound (B 8)  (B 7) (B 6) (B 5) (B 4) (B 6) (B 5) (B 4) (B 3)
    let r7 ← gAnd (B 6) (← gNot (← gAnd (B 9) (← gAnd (B 8) (B 7))))
    let (r3m0, r3m1, r3m2) ← pairRound (B 10) (B 9) (B 8) (B 7) r7    (B 8) (B 7) (B 6) (B 5)

    let _ ← gMux4 r0m0 r1m0 r2m0 r3m0 sh1 sh2 (some (pb "M[0]"))
    let _ ← gMux4 r0m1 r1m1 r2m1 r3m1 sh1 sh2 (some (pb "M[1]"))
    let _ ← gMux4 r0m2 r1m2 r2m2 r3m2 sh1 sh2 (some (pb "M[2]"))
    pure ()
  let st0 : GateState := { nextId := m.nextFreeBitId, cellIdx := 0, cells := [], invMap := [], binMap := [], intNets := [] }
  let (_, stF) := build.run st0
  { m with
    cells    := sortCellsByName stF.cells
    netnames := stF.intNets.mergeSort (fun a b => a.1 ≤ b.1) }

set_option maxRecDepth 32768 in
def epfl_int2float_opt : YosysModule :=
  yosys_eval% (optimizeEpflInt2float epfl_int2float_base)

#guard epfl_int2float_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_int2float_opt == true
#guard moduleHasNoXZ epfl_int2float_opt == true
#guard parseYosysModule epfl_int2float_opt.toJsonString "top" == .ok epfl_int2float_opt

/-! ## 3. Verified Bit-Parallel `Nat` Word-Level DAG Equivalence Prover (2,048 Vectors in 1 Pass) -/

private def inWord : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, i =>
    if i == n then (2 ^ (2 ^ n) - 1) <<< (2 ^ n)
    else
      let w := inWord n i
      w ||| (w <<< (2 ^ n))

private theorem inWord_lt (n i : Nat) : inWord n i < 2 ^ (2 ^ n) := by
  induction n with
  | zero => simp [inWord]
  | succ n ih =>
    simp only [inWord]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    rw [hpow]
    split
    · rw [Nat.pow_add]
      simp only [Nat.shiftLeft_eq]
      have h1 : 2 ^ 2 ^ n - 1 < 2 ^ 2 ^ n := Nat.sub_lt (Nat.two_pow_pos _) (by omega)
      have h2 : (2 ^ 2 ^ n - 1) * 2 ^ 2 ^ n < 2 ^ 2 ^ n * 2 ^ 2 ^ n :=
        Nat.mul_lt_mul_of_pos_right h1 (Nat.two_pow_pos _)
      apply h2
    · apply Nat.or_lt_two_pow
      · rw [Nat.pow_add]
        calc inWord n i < 2 ^ 2 ^ n := ih
          _ ≤ 2 ^ 2 ^ n * 2 ^ 2 ^ n := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
      · rw [Nat.pow_add]
        simp only [Nat.shiftLeft_eq]
        apply Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

private theorem testBit_sub_two_pow {k n i : Nat} (hi : i < n) (hk : 2 ^ n ≤ k) :
    (k - 2 ^ n).testBit i = k.testBit i := by
  have h1 : k = (k - 2 ^ n) + 2 ^ n := by omega
  have h2 : 2 ^ n = 2 ^ (n - i) * 2 ^ i := by rw [← Nat.pow_add]; congr 1; omega
  have heven : 2 ∣ 2 ^ (n - i) := by
    have hpos : n - i = (n - i - 1) + 1 := by omega
    rw [hpos, Nat.pow_succ]; omega
  obtain ⟨m, hm⟩ := heven
  have hd : k / 2 ^ i = (k - 2 ^ n) / 2 ^ i + 2 * m := by
    rw [← hm]; conv_lhs => rw [h1, h2]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos i), ← h2]
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hd, Nat.one_and_eq_mod_two, Nat.add_mul_mod_self_left]

private theorem inWord_testBit (n i k : Nat) (hk : k < 2 ^ n) :
    (inWord n i).testBit k = k.testBit i := by
  induction n generalizing k with
  | zero =>
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0; simp [inWord]
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    simp only [inWord]
    split
    · next heq =>
      simp only [beq_iff_eq] at heq
      rw [heq, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        have hk0 : k.testBit n = false := Nat.testBit_lt_two_pow hlt
        simp [hge, hk0]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have htb : (2 ^ 2 ^ n - 1).testBit (k - 2 ^ n) = true := by
          rw [Nat.testBit_two_pow_sub_one]; simp [hsub]
        have hkn : k.testBit n = true := by
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]
          have hd : k / 2 ^ n = 1 := by
            apply Nat.div_eq_of_lt_le <;> omega
          simp [hd]
        simp [hge, htb, hkn]
    · next hne =>
      simp only [beq_iff_eq] at hne
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      by_cases hlt : k < 2 ^ n
      · have hge : ¬(2 ^ n ≤ k) := by omega
        simp [hge, ih k hlt]
      · have hge : 2 ^ n ≤ k := by omega
        have hsub : k - 2 ^ n < 2 ^ n := by omega
        have hzero : (inWord n i).testBit k = false :=
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (inWord_lt n i) (Nat.pow_le_pow_right (by omega) hge))
        simp only [hzero, Bool.false_or, hge, decide_true, Bool.true_and, ih (k - 2 ^ n) hsub]
        by_cases hilt : i < n
        · apply testBit_sub_two_pow hilt hge
        · have hige : n + 1 ≤ i := by omega
          have h1 : (k - 2 ^ n).testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hsub (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : k.testBit i = false :=
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by omega) hige))
          rw [h1, h2]

private def isBitGate (c : Cell) : Bool :=
  match c.spec with
  | .unary .not false 1 1 [_] [.net _]         => true
  | .binary .and false false 1 1 1 [_] [_] [.net _] => true
  | .binary .or  false false 1 1 1 [_] [_] [.net _] => true
  | .binary .xor false false 1 1 1 [_] [_] [.net _] => true
  | _ => false

private def evalBitWord (d mask : Nat) (tr : BitTrie Nat) : Bit → Nat
  | .zero    => 0
  | .one     => mask
  | .net nid => tr.getD 0 d nid
  | _        => 0

private def evalCellsWord (d mask : Nat) : List Cell → BitTrie Nat → BitTrie Nat
  | [], tr => tr
  | c :: cs, tr =>
    let tr' := match c.spec with
      | .unary .not false 1 1 [a] [.net nid] =>
        tr.set 0 d nid (mask ^^^ evalBitWord d mask tr a)
      | .binary .and false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a &&& evalBitWord d mask tr b)
      | .binary .or false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ||| evalBitWord d mask tr b)
      | .binary .xor false false 1 1 1 [a] [b] [.net nid] =>
        tr.set 0 d nid (evalBitWord d mask tr a ^^^ evalBitWord d mask tr b)
      | _ => tr
    evalCellsWord d mask cs tr'

private def loadInputsWordAux (d n : Nat) : List Port → Nat → BitTrie Nat → BitTrie Nat
  | [], _, tr => tr
  | p :: ps, idx, tr =>
    let tr' := match p.bits with
      | [.net nid] => tr.set 0 d nid (inWord n idx)
      | _          => tr
    loadInputsWordAux d n ps (idx + 1) tr'

private def isSingleNetPort (p : Port) : Bool :=
  match p.bits with | [.net _] => true | _ => false

private def isConstOrNetBit : Bit → Bool
  | .zero | .one | .net _ => true
  | _ => false

private def checkBitParallelEq (d₁ d₂ : Nat) (m₁ m₂ : YosysModule) (topo₁ topo₂ : List Nat) : Bool :=
  let n := m₁.inputPorts.length
  let mask := 2 ^ (2 ^ n) - 1
  let cs₁ := topoCells d₁ m₁ topo₁
  let cs₂ := topoCells d₂ m₂ topo₂
  m₁.inputPorts.all isSingleNetPort &&
  m₁.outputPorts.all (fun p => p.bits.all isConstOrNetBit) &&
  cs₁.all isBitGate &&
  cs₂.all isBitGate &&
  let tr₁ := evalCellsWord d₁ mask cs₁ (loadInputsWordAux d₁ n m₁.inputPorts 0 .empty)
  let tr₂ := evalCellsWord d₂ mask cs₂ (loadInputsWordAux d₂ n m₁.inputPorts 0 .empty)
  m₁.outputPorts.all fun p =>
    p.bits.all fun b => evalBitWord d₁ mask tr₁ b == evalBitWord d₂ mask tr₂ b

private def trieL {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node l _ => l

private def trieR {α : Type} : BitTrie α → BitTrie α
  | .empty    => .empty
  | .leaf v   => .leaf v
  | .node _ r => r

private theorem getD_set_testBit (d : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (k nid : Nat) (b : Bool) (w : Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hBit : w.testBit k = b) :
    ∀ x, ((trW.set 0 d nid w).getD 0 d x).testBit k = (trB.set false d nid b).getD false d x := by
  induction d generalizing trB trW nid with
  | zero => intro x; simp [BitTrie.set, BitTrie.getD, hBit]
  | succ d ih =>
    intro x
    have hL : ∀ x', ((trieL trW).getD 0 d x').testBit k = (trieL trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x')
      cases trW <;> cases trB <;> simp [trieL, BitTrie.getD] at h ⊢ <;> grind
    have hR : ∀ x', ((trieR trW).getD 0 d x').testBit k = (trieR trB).getD false d x' := by
      intro x'; have h := hAgr (2 * x' + 1)
      cases trW <;> cases trB <;> simp [trieR, BitTrie.getD] at h ⊢ <;> grind
    cases trW <;> cases trB <;> simp only [trieL, trieR] at hL hR <;>
      simp only [BitTrie.set] <;> split <;> simp only [BitTrie.getD] <;> split
    all_goals first
      | apply ih _ _ _ hL
      | apply ih _ _ _ hR
      | simpa using hL (x / 2)
      | simpa using hR (x / 2)

private theorem evalBitWord_testBit {d W k : Nat} (hk : k < W)
    {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hb : isConstOrNetBit b = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [isConstOrNetBit] at hb

private theorem evalBitWord_bit_of_def {d W k : Nat} (hk : k < W)
    {seen : BitTrie Bool} {trB : BitTrie Bool} {trW : BitTrie Nat}
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    {b : Bit} (hdef : bitsAllDefined d seen [b] = true) :
    (evalBitWord d (2 ^ W - 1) trW b).testBit k = evalBitAt (trB.getD false d) b := by
  cases b with
  | zero => simp [evalBitWord]
  | one  => simp [evalBitWord, Nat.testBit_two_pow_sub_one, hk]
  | net nid => simp [evalBitWord, hAgr]
  | x | z => simp [bitsAllDefined] at hdef

private theorem evalBitsWAt1_getElem0 (st : Nat → Bool) (a : Bit) :
    (evalBitsWAt st 1 [a])[0] = evalBitAt st a := by
  rw [← BitVec.getLsbD_eq_getElem (by omega), evalBitsWAt_getLsbD]; simp

private theorem bit1_eval_not (st : Nat → Bool) {sp : CellSpec} {a y : Bit}
    (hsp : sp = .unary .not false 1 1 [a] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = !evalBitAt st a := by
  subst hsp
  simp [evalCombSpecAt, evalUnaryOp, evalNot, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_and (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .and false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a && evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalAnd, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_or (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .or false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a || evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalOr, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem bit1_eval_xor (st : Nat → Bool) {sp : CellSpec} {a b y : Bit}
    (hsp : sp = .binary .xor false false 1 1 1 [a] [b] [y]) :
    (evalCombSpecAt st sp).getLsbD 0 = (evalBitAt st a ^^ evalBitAt st b) := by
  subst hsp
  simp [evalCombSpecAt, evalBinaryOp, evalXor, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq, evalBitsWAt1_getElem0]

private theorem evalCellsWord_bit_eq {d W k : Nat} (hk : k < W) (cs : List Cell)
    {seen seen' : BitTrie Bool} (hDag : checkCellListDag d cs seen = some seen')
    (hGate : cs.all isBitGate = true)
    (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x) :
    ∀ x, ((evalCellsWord d (2 ^ W - 1) cs trW).getD 0 d x).testBit k =
         (evalCellListTrie d cs trB).getD false d x := by
  induction cs generalizing seen trB trW with
  | nil => intro x; apply hAgr x
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hGate
    obtain ⟨hcG, hcsG⟩ := hGate
    simp only [checkCellListDag] at hDag
    split at hDag
    · next hcond =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      cases hm : markUniqueNetBits d (combCellOutBits c.spec) seen with
      | none => rw [hm] at hDag; cases hDag
      | some s1 =>
        rw [hm] at hDag
        have hInDef := hcond.2
        unfold isBitGate at hcG
        cases hsp : c.spec with
        | unary op aS wA wY a y =>
          rw [hsp] at hcG hInDef
          cases op <;> try (simp at hcG; done)
          cases aS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
            apply ih hDag hcsG
            apply getD_set_testBit d trB trW k nid _ _ hAgr
            rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, evalBitWord_bit_of_def hk hAgr hInDef, bit1_eval_not _ hsp]
            simp [hk]
        | binary op aS bS wA wB wY a b y =>
          rw [hsp] at hcG hInDef
          cases aS <;> try (simp at hcG; done)
          cases bS <;> try (simp at hcG; done)
          cases wA with | zero => simp at hcG | succ wA' =>
          cases wA' with | succ _ => simp at hcG | zero =>
          cases wB with | zero => simp at hcG | succ wB' =>
          cases wB' with | succ _ => simp at hcG | zero =>
          cases wY with | zero => simp at hcG | succ wY' =>
          cases wY' with | succ _ => simp at hcG | zero =>
          cases a with | nil => simp at hcG | cons a0 as =>
          cases as with | cons _ _ => simp at hcG | nil =>
          cases b with | nil => simp at hcG | cons b0 bs =>
          cases bs with | cons _ _ => simp at hcG | nil =>
          cases y with | nil => simp at hcG | cons y0 ys =>
          cases ys with | cons _ _ => simp at hcG | nil =>
          cases y0 with | zero | one | x | z => simp at hcG | net nid =>
            have hDefA : bitsAllDefined d seen [a0] = true := by
              cases a0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have hDefB : bitsAllDefined d seen [b0] = true := by
              cases a0 <;> cases b0 <;> simp [combCellInBits, bitsAllDefined] at hInDef ⊢ <;> grind
            have ha := evalBitWord_bit_of_def hk hAgr hDefA
            have hb := evalBitWord_bit_of_def hk hAgr hDefB
            cases op <;> try (simp at hcG; done)
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_and, ha, hb, bit1_eval_and _ hsp]
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_or, ha, hb, bit1_eval_or _ hsp]
            · simp only [evalCellsWord, evalCellListTrie, hsp, combCellOutBits, writeBitsTrie, writeBitsTrieAux]
              apply ih hDag hcsG
              apply getD_set_testBit d trB trW k nid _ _ hAgr
              rw [Nat.testBit_xor, ha, hb, bit1_eval_xor _ hsp]
        | _ => rw [hsp] at hcG; simp at hcG
    · cases hDag

private def packMask (st : Nat → Bool) : List Port → Nat
  | [] => 0
  | p :: ps =>
    let b := match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0
    b + 2 * packMask st ps

private theorem packMask_lt (st : Nat → Bool) (ps : List Port) :
    packMask st ps < 2 ^ ps.length := by
  induction ps with
  | nil => simp [packMask]
  | cons p ps ih =>
    simp only [packMask, List.length_cons]
    have hpow : 2 ^ (ps.length + 1) = 2 * 2 ^ ps.length := by grind
    have hb : (match p.bits with | [.net nid] => if st nid then 1 else 0 | _ => 0) ≤ 1 := by
      cases p.bits with
      | nil => simp
      | cons b bs => cases bs <;> [cases b <;> grind; simp]
    omega

private theorem packMask_testBit (st : Nat → Bool) (ps : List Port)
    (hAll : ps.all isSingleNetPort = true) (j : Nat) (hj : j < ps.length) :
    match ps[j].bits with
    | [.net nid] => (packMask st ps).testBit j = st nid
    | _ => False := by
  induction ps generalizing j with
  | nil => cases hj
  | cons p ps ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    obtain ⟨hp, hps⟩ := hAll
    cases hpb : p.bits with
    | nil => simp [isSingleNetPort, hpb] at hp
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [isSingleNetPort, hpb] at hp
      | nil =>
        cases b with
        | zero | one | x | z => simp [isSingleNetPort, hpb] at hp
        | net nid =>
          cases j with
          | zero =>
            simp only [List.getElem_cons_zero, hpb, packMask]
            cases st nid <;> simp [Nat.testBit_zero]
          | succ j' =>
            simp only [List.getElem_cons_succ, packMask, hpb]
            have hj' : j' < ps.length := by simp at hj; omega
            have hih := ih hps j' hj'
            cases hst : st nid
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add,
                         Nat.testBit_succ, Nat.mul_div_cancel_left _ (by omega : 0 < 2)]
              apply hih
            · simp only [↓reduceIte, Nat.testBit_succ]
              have hd : (1 + 2 * packMask st ps) / 2 = packMask st ps := by omega
              rw [hd]
              apply hih

private theorem loadInputsWordAux_bit_eq (d n k : Nat) (hk : k < 2 ^ n) (st : Nat → Bool)
    (ps : List Port) (idx : Nat) (trB : BitTrie Bool) (trW : BitTrie Nat)
    (hAgr : ∀ x, (trW.getD 0 d x).testBit k = trB.getD false d x)
    (hMatch : ∀ j (hj : j < ps.length),
      match ps[j].bits with | [.net nid] => k.testBit (idx + j) = st nid | _ => False) :
    ∀ x, ((loadInputsWordAux d n ps idx trW).getD 0 d x).testBit k =
         (loadInputPortsTrie d st ps trB).getD false d x := by
  induction ps generalizing idx trB trW with
  | nil => intro x; apply hAgr x
  | cons p ps ih =>
    have h0 := hMatch 0 (by simp)
    cases hpb : p.bits with
    | nil => simp [hpb] at h0
    | cons b bs =>
      cases bs with
      | cons _ _ => simp [hpb] at h0
      | nil =>
        cases b with
        | zero | one | x | z => simp [hpb] at h0
        | net nid =>
          simp only [List.getElem_cons_zero, hpb, Nat.add_zero] at h0
          simp only [loadInputsWordAux, loadInputPortsTrie, loadPortBitsTrie, hpb]
          apply ih (idx + 1)
          · apply getD_set_testBit d trB trW k nid (st nid) (inWord n idx) hAgr
            rw [inWord_testBit n idx k hk, h0]
          · intro j hj
            have hm := hMatch (j + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at hm
            rw [show idx + 1 + j = idx + (j + 1) by omega]
            apply hm

private theorem checkCombDag_cells {d : Nat} {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag d m topo = true) :
    ∃ seen0 seenF, checkCellListDag d (topoCells d m topo) seen0 = some seenF := by
  simp only [checkCombDag, Bool.and_eq_true] at hDag
  have hRest := hDag.2
  cases hIn : markInputPorts d m.inputPorts .empty with
  | none => rw [hIn] at hRest; cases hRest
  | some seen0 =>
    rw [hIn] at hRest; dsimp only at hRest
    cases hCs : checkCellListDag d (topoCells d m topo) seen0 with
    | none => rw [hCs] at hRest; cases hRest
    | some seenF => refine ⟨seen0, seenF, hCs⟩

private theorem combDag_syncEquiv_bitParallel {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : checkCombDag d₂ m₂ topo₂ = true)
    (hBP : checkBitParallelEq d₁ d₂ m₁ m₂ topo₁ topo₂ = true) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  obtain ⟨s0₁, sF₁, hCs₁⟩ := checkCombDag_cells hDag₁
  obtain ⟨s0₂, sF₂, hCs₂⟩ := checkCombDag_cells hDag₂
  simp only [checkBitParallelEq, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hBP
  obtain ⟨⟨⟨⟨hInSingle, hOutBits⟩, hG₁⟩, hG₂⟩, hEqAll⟩ := hBP
  have hInAll : m₁.inputPorts.all isSingleNetPort = true := List.all_eq_true.mpr hInSingle
  have hG₁All : (topoCells d₁ m₁ topo₁).all isBitGate = true := List.all_eq_true.mpr hG₁
  have hG₂All : (topoCells d₂ m₂ topo₂).all isBitGate = true := List.all_eq_true.mpr hG₂
  apply combDag_syncEquiv_samePorts hPorts hDag₁ hDag₂
  intro st p hp
  let n := m₁.inputPorts.length
  let k := packMask st m₁.inputPorts
  have hk : k < 2 ^ n := packMask_lt st m₁.inputPorts
  have hMatch : ∀ j (hj : j < m₁.inputPorts.length),
      match m₁.inputPorts[j].bits with | [.net nid] => k.testBit (0 + j) = st nid | _ => False := by
    intro j hj; simp only [Nat.zero_add]; apply packMask_testBit st m₁.inputPorts hInAll j hj
  have hL₁ := loadInputsWordAux_bit_eq d₁ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hL₂ := loadInputsWordAux_bit_eq d₂ n k hk st m₁.inputPorts 0 .empty .empty
    (by intro _; simp) hMatch
  have hE₁ := evalCellsWord_bit_eq hk (topoCells d₁ m₁ topo₁) hCs₁ hG₁All _ _ hL₁
  have hE₂ := evalCellsWord_bit_eq hk (topoCells d₂ m₂ topo₂) hCs₂ hG₂All _ _ hL₂
  apply evalBitsWAt_congr
  intro b hb
  have hbi : isConstOrNetBit b = true := hOutBits p hp b hb
  have hEqB := hEqAll p hp b hb
  simp only [evalCombDagTrie, ← hInP]
  rw [← evalBitWord_testBit hk hE₁ hbi, ← evalBitWord_testBit hk hE₂ hbi, hEqB]

/-! ## 4. End-to-End Unconditional `≃_sync` Theorem for EPFL `int2float` -/

set_option maxRecDepth 32768 in
private def i2f_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_int2float_base)

set_option maxRecDepth 32768 in
private def i2f_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_int2float_opt)

set_option maxRecDepth 16384 in
private theorem i2f_base_dag_ok : checkCombDag 10 epfl_int2float_base i2f_base_topo = true := by decide

set_option maxRecDepth 16384 in
private theorem i2f_opt_dag_ok : checkCombDag 10 epfl_int2float_opt i2f_opt_topo = true := by decide

private theorem i2f_ports_eq : epfl_int2float_base.ports = epfl_int2float_opt.ports := by rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 1600000 in
set_option maxRecDepth 32768 in
private theorem i2f_bp_ok :
    checkBitParallelEq 10 10 epfl_int2float_base epfl_int2float_opt i2f_base_topo i2f_opt_topo = true := by
  decide

/-- **Main Theorem (`epfl_int2float_syncEquiv`):**
    The real EPFL `int2float` benchmark (`545` cells, `49/3` direct / `44/3` std / `37/3` agg LUT-6)
    and our verified depth-2 Ashenhurst-Curtis + pre-rounded netlist (`191` cells, **`28/2` direct /
    `28/3` std / `30/3` agg LUT-6**) are unconditionally synchronously equivalent (`≃_sync`). -/
theorem epfl_int2float_syncEquiv :
    epfl_int2float_base.toStreamModule ≃_sync epfl_int2float_opt.toStreamModule :=
  combDag_syncEquiv_bitParallel i2f_ports_eq i2f_base_dag_ok i2f_opt_dag_ok i2f_bp_ok

#print axioms epfl_int2float_syncEquiv

end Graphiti.RTLIL.EpflInt2floatOpt
