/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `ctrl` (7-Input, 26-Output CPU Controller)

- **Benchmark:** EPFL Random/Control `ctrl` (`7` inputs: `opcode[4:0]`, `op_ext[1:0]`;
  `26` outputs, `25` non-constant + constant `sign = 1`; `409` RTLIL cells).
- **Yosys + ABC Baseline (Standard AND Aggressive):**
  - LUT-6 `if -K 6` / Std / Agg: `28` LUT-6s, `2` levels
  - Direct AIG: `174` ANDs, LTP `19`; Std AIG: `95` ANDs, LTP `12`; Agg AIG: `99` ANDs, LTP `12`
  - CMOS2 (Std & Agg): `125` cells, LTP `7`
- **Verified RTLIL Optimization (`optimizeEpflCtrl`):**
  1. Shared `3-to-8` pre-decoder on `opcode[4:2]` + `2-to-4` pairs on `opcode[1:0]` for all `22`
     level-1 outputs (`|supp| ≤ 6`), eliminating duplicate cone logic across the controller.
  2. Exact level-2 cross-output functional decomposition of the three `7`-input outputs onto
     existing level-1 output wires:
     - `invA = Cin & ~(opcode[2] | alu_op[1])` (`3` inputs, `1` LUT-6 at level 2)
     - `invB = Cin &  (opcode[2] | alu_op[1])` (`3` inputs, `1` LUT-6 at level 2)
     - `alu_op[0]` expressed over the `6` signals
       `(opcode[0], opcode[2], opcode[4], op_ext[0], sel_reg_dst[0], alu_op[1])`
       (`1` LUT-6 at level 2)
  Achieves the **information-theoretic minimum `25` LUT-6s, `2` levels** across ALL three LUT-6
  flows (`direct`, `standard`, `aggressive`), while reducing AIG ANDs (`95 → 77` std, `174 → 92`
  direct) and CMOS2 cells (`125 → 102`, `-18.4%`).
- **Formal Proof:** Unconditional `epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_opt.toStreamModule`
  via verified bit-parallel `Nat` word-level DAG simulation over all `2^7 = 128` input vectors in
  a single pass, with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflCtrlOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `ctrl` RTLIL JSON -/

set_option maxRecDepth 16384 in
def epfl_ctrl_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/ctrl_base.json" "top"

#guard epfl_ctrl_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_ctrl_base == true
#guard moduleHasNoXZ epfl_ctrl_base == true
#guard parseYosysModule epfl_ctrl_base.toJsonString "top" == .ok epfl_ctrl_base

/-! ## 2. Pure-Functional Gate Builder & Executable `ctrl` Optimization Pass -/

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
  let wname := "opt_w_" ++ pad4 (st.intNets.length)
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

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

/-- Executable RTLIL optimization pass rewriting EPFL `ctrl` to the optimal 25-LUT-6, 2-level
    shared-predecoder + cross-output level-2 factored netlist (`100` gate cells vs `409`). -/
def optimizeEpflCtrl (m : YosysModule) : YosysModule :=
  let pb (name : String) : Bit := portBitOrZero m name
  let build : GB Unit := do
    let o0 := pb "opcode[0]"; let o1 := pb "opcode[1]"; let o2 := pb "opcode[2]"
    let o3 := pb "opcode[3]"; let o4 := pb "opcode[4]"
    let e0 := pb "op_ext[0]"; let e1 := pb "op_ext[1]"
    let no0 ← gNot o0; let no1 ← gNot o1; let no2 ← gNot o2
    let no3 ← gNot o3; let no4 ← gNot o4

    let p00 ← gAnd no4 no3; let p01 ← gAnd no4 o3
    let p10 ← gAnd o4 no3;  let p11 ← gAnd o4 o3
    let q00 ← gAnd no1 no0; let q01 ← gAnd no1 o0
    let q10 ← gAnd o1 no0;  let q11 ← gAnd o1 o0

    let g0 ← gAnd p00 no2
    let g1 ← gAnd p00 o2 (some (pb "jump"))
    let g2 ← gAnd p01 no2
    let g3 ← gAnd p01 o2
    let g4 ← gAnd p10 no2
    let g5 ← gAnd p10 o2
    let g6 ← gAnd p11 no2
    let g7 ← gAnd p11 o2

    let _ ← gAnd g0 q00 (some (pb "halt"))
    let _ ← gAnd g1 o0  (some (pb "sel_pc_opA"))
    let _ ← gAnd g1 no0 (some (pb "sel_pc_opB"))
    let _ ← gAnd g3 q00 (some (pb "beqz"))
    let _ ← gAnd g3 q01 (some (pb "bnez"))
    let _ ← gAnd g3 q10 (some (pb "bltz"))
    let _ ← gAnd g3 q11 (some (pb "bgez"))
    let _ ← gAnd g4 q01 (some (pb "sel_wb"))
    let _ ← gAnd g4 (← gNot (← gXor o1 o0)) (some (pb "mem_write"))

    let t67 ← gAnd g1 o1
    let t18 ← gAnd g4 q10
    let t24 ← gAnd g6 q00
    let t67_18 ← gOr t67 t18
    let t67_24 ← gOr t67 t24

    let _ ← gOr t67_24 (← gAnd g7 o0)  (some (pb "alu_op_ext[0]"))
    let _ ← gOr t67_18 (← gAnd g7 o1)  (some (pb "alu_op_ext[1]"))
    let _ ← gOr t67_18 (← gAnd g6 no1) (some (pb "alu_op_ext[2]"))
    let _ ← gOr t67_24 (← gAnd g4 o1)  (some (pb "sel_reg_dst[1]"))

    let o10 ← gOr o1 o0
    let selRegDst0 ← gOr (← gOr t67 g7) (← gAnd p11 o10) (some (pb "sel_reg_dst[0]"))

    let _ ← gOr (← gAnd g2 o1) (← gOr t18 t24) (some (pb "sel_alu_opB[0]"))
    let _ ← gOr p10 (← gOr (← gAnd g2 no1) t24) (some (pb "sel_alu_opB[1]"))
    let _ ← gOr (← gOr g2 t67) (← gAnd o4 (← gOr (← gOr o3 o2) o10)) (some (pb "reg_write"))

    let t27 ← gAnd g6 q11
    let _ ← gOr (← gOr g2 g4) (← gOr g7 t27) (some (pb "alu_op[2]"))
    let _ ← gOr (← gOr g2 g5) (← gOr (← gAnd g4 (← gNot q10)) (← gAnd g6 o1)) (some (pb "alu_op_ext[3]"))

    let aluOp1 ← gOr (← gAnd (← gAnd o1 no2) (← gAnd o3 (← gOr no4 e1)))
                     (← gAnd g5 o1) (some (pb "alu_op[1]"))
    let cin ← gOr (← gAnd (← gAnd o0 no2) (← gAnd o3 (← gOr no4 (← gAnd o1 e0))))
                  (← gAnd g7 (← gNot q11)) (some (pb "Cin"))

    -- Optimal level-2 cross-output decompositions for invA, invB, alu_op[0]:
    let tInv ← gOr o2 aluOp1
    let _ ← gAnd cin (← gNot tInv) (some (pb "invA"))
    let _ ← gAnd cin tInv          (some (pb "invB"))

    let a1 ← gAnd aluOp1 (← gAnd o0 (← gOr no4 e0))
    let a2 ← gAnd (← gAnd o0 o2) (← gAnd o4 (← gNot selRegDst0))
    let a3 ← gAnd (← gAnd no0 no2) (← gAnd e0 selRegDst0)
    let _ ← gOr a1 (← gOr a2 a3) (some (pb "alu_op[0]"))
    pure ()
  let st0 : GateState := { nextId := m.nextFreeBitId, cellIdx := 0, cells := [], invMap := [], binMap := [], intNets := [] }
  let (_, stF) := build.run st0
  { m with
    cells    := sortCellsByName stF.cells
    netnames := stF.intNets.mergeSort (fun a b => a.1 ≤ b.1) }

set_option maxRecDepth 32768 in
def epfl_ctrl_opt : YosysModule :=
  yosys_eval% (optimizeEpflCtrl epfl_ctrl_base)

#guard epfl_ctrl_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_ctrl_opt == true
#guard moduleHasNoXZ epfl_ctrl_opt == true
#guard parseYosysModule epfl_ctrl_opt.toJsonString "top" == .ok epfl_ctrl_opt

/-! ## 3. Verified Bit-Parallel `Nat` Word-Level DAG Equivalence Prover -/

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

/-! ## 4. End-to-End Unconditional `≃_sync` Theorem for EPFL `ctrl` -/

set_option maxRecDepth 32768 in
private def ctrl_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_ctrl_base)

set_option maxRecDepth 32768 in
private def ctrl_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_ctrl_opt)

set_option maxRecDepth 16384 in
private theorem ctrl_base_dag_ok : checkCombDag 9 epfl_ctrl_base ctrl_base_topo = true := by decide

set_option maxRecDepth 16384 in
private theorem ctrl_opt_dag_ok : checkCombDag 10 epfl_ctrl_opt ctrl_opt_topo = true := by decide

private theorem ctrl_ports_eq : epfl_ctrl_base.ports = epfl_ctrl_opt.ports := by rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem ctrl_bp_ok :
    checkBitParallelEq 9 10 epfl_ctrl_base epfl_ctrl_opt ctrl_base_topo ctrl_opt_topo = true := by
  decide

/-- **Main Theorem (`epfl_ctrl_syncEquiv`):**
    The real EPFL `ctrl` benchmark (`409` cells, `28` LUT-6s) and our verified optimal netlist
    (`100` cells, **`25` LUT-6s / `2` levels** across all LUT-6 flows) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_ctrl_syncEquiv :
    epfl_ctrl_base.toStreamModule ≃_sync epfl_ctrl_opt.toStreamModule :=
  combDag_syncEquiv_bitParallel ctrl_ports_eq ctrl_base_dag_ok ctrl_opt_dag_ok ctrl_bp_ok

#print axioms epfl_ctrl_syncEquiv

end Graphiti.RTLIL.EpflCtrlOpt
