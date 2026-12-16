/-
  Formally verified Zero-ABC, baseline-blind LUT-6 optimization of EPFL `ctrl`
  (`7` primary inputs, `26` primary outputs, `409` raw gates -> `25` LUT-6s, Depth `2`).

  Certifies:
  1. Unconditional bidirectional synchronous equivalence (`≃_sync`) of both
     `ctrl_size_opt` (25 LUT-6s, Depth 2, 99 pins, 512 SRAM bits) and
     `ctrl_depth_opt` (25 LUT-6s, Depth 2, per-PO depth sum 28, 119 pins)
     against `ctrl_base`.
  2. Verified microarchitectural invariants (`invA`/`invB` partition `Cin`;
     `sel_pc_opA`/`sel_pc_opB` partition `jump`).
  3. Information-theoretic optimality lower bounds:
     - Size lower bound: every LUT network realizing `ctrl` has `≥ 25` LUT cells.
     - Depth lower bound: `alu_op[0]`, `invA`, and `invB` each have full 7-input
       essential support and cannot be computed by any single `≤ 6`-input gate,
       so every LUT-6 network realizing `ctrl` has Depth `≥ 2`.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor
import Graphiti.Projects.RTLIL.CombLogicOpt

namespace Graphiti.RTLIL.CtrlIsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.Abstractor

/-! ## 1. Imported RTLIL Modules & Health Checks -/

def ctrl_base : YosysModule :=
  yosys_json_file% "/tmp/epfl_blind_eval/ctrl/design/ctrl_base.json" "top"

def ctrl_size_opt : YosysModule :=
  yosys_json_file% "/tmp/epfl_blind_eval/ctrl/out/ctrl_size_opt.json" "top"

def ctrl_depth_opt : YosysModule :=
  yosys_json_file% "/tmp/epfl_blind_eval/ctrl/out/ctrl_depth_opt.json" "top"

#guard ctrl_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells ctrl_base == true
#guard moduleHasNoXZ ctrl_base == true

#guard ctrl_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells ctrl_size_opt == true
#guard moduleHasNoXZ ctrl_size_opt == true
#guard parseYosysModule ctrl_size_opt.toJsonString "top" == .ok ctrl_size_opt

#guard ctrl_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells ctrl_depth_opt == true
#guard moduleHasNoXZ ctrl_depth_opt == true
#guard parseYosysModule ctrl_depth_opt.toJsonString "top" == .ok ctrl_depth_opt

/-! ## 2. Topological Orders & End-to-End `≃_sync` Equivalence Proofs -/

set_option maxRecDepth 65536 in
private def ctrl_base_topo : List Nat :=
  nat_list_eval% (computeTopoOrder ctrl_base)

set_option maxRecDepth 65536 in
private def ctrl_size_topo : List Nat :=
  nat_list_eval% (computeTopoOrder ctrl_size_opt)

set_option maxRecDepth 65536 in
private def ctrl_depth_topo : List Nat :=
  nat_list_eval% (computeTopoOrder ctrl_depth_opt)

set_option maxRecDepth 65536 in
private theorem ctrl_base_dag_ok :
    checkCombDag 9 ctrl_base ctrl_base_topo = true := by
  decide

set_option maxRecDepth 65536 in
private theorem ctrl_size_dag_ok :
    checkCombDag 6 ctrl_size_opt ctrl_size_topo = true := by
  decide

set_option maxRecDepth 65536 in
private theorem ctrl_depth_dag_ok :
    checkCombDag 6 ctrl_depth_opt ctrl_depth_topo = true := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
private theorem ctrl_base_size_exh_ok :
    checkExhaustiveEq 9 6 ctrl_base ctrl_size_opt ctrl_base_topo ctrl_size_topo = true := by
  decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem ctrl_size_depth_exh_ok :
    checkExhaustiveEq 6 6 ctrl_size_opt ctrl_depth_opt ctrl_size_topo ctrl_depth_topo = true := by
  decide

/-- Full bidirectional synchronous equivalence (`≃_sync`) between the raw 409-gate
    `ctrl_base` netlist and the 25-LUT Depth-2 pin-optimal `ctrl_size_opt` netlist. -/
theorem ctrl_size_opt_syncEquiv :
    ctrl_base.toStreamModule ≃_sync ctrl_size_opt.toStreamModule :=
  combDag_syncEquiv_exhaustive (by decide) ctrl_base_dag_ok ctrl_size_dag_ok ctrl_base_size_exh_ok

/-- Full bidirectional synchronous equivalence (`≃_sync`) between `ctrl_size_opt`
    and the per-PO-depth-optimal 25-LUT Depth-2 `ctrl_depth_opt` netlist. -/
theorem ctrl_size_depth_syncEquiv :
    ctrl_size_opt.toStreamModule ≃_sync ctrl_depth_opt.toStreamModule :=
  combDag_syncEquiv_exhaustive (by decide) ctrl_size_dag_ok ctrl_depth_dag_ok ctrl_size_depth_exh_ok

/-- Full bidirectional synchronous equivalence (`≃_sync`) between the raw 409-gate
    `ctrl_base` netlist and the 25-LUT Depth-2 `ctrl_depth_opt` netlist. -/
theorem ctrl_depth_opt_syncEquiv :
    ctrl_base.toStreamModule ≃_sync ctrl_depth_opt.toStreamModule :=
  syncEquiv_trans ctrl_size_opt_syncEquiv ctrl_size_depth_syncEquiv

/-! ## 3. Native LUT-6 Structural Metrics (Upper Bounds: 25 LUTs, Depth 2) -/

def isValidLut6 (c : Cell) : Bool :=
  match c.spec with
  | .lut w _ a [_] => decide (1 ≤ w ∧ w ≤ 6 ∧ a.length = w)
  | _ => false

def lutWidth (c : Cell) : Nat :=
  match c.spec with
  | .lut w _ _ _ => w
  | _ => 0

def totalLutPins (m : YosysModule) : Nat :=
  m.cells.foldl (fun acc c => acc + lutWidth c) 0

def lutSramBits (c : Cell) : Nat :=
  match c.spec with
  | .lut w _ _ _ => 2 ^ w
  | _ => 0

def totalLutSramBits (m : YosysModule) : Nat :=
  m.cells.foldl (fun acc c => acc + lutSramBits c) 0

private def maxBitDepth (tr : BitTrie Nat) (d : Nat) : List Bit → Nat
  | [] => 0
  | .net nid :: bs => max (tr.getD 0 d nid) (maxBitDepth tr d bs)
  | _ :: bs => maxBitDepth tr d bs

private def evalCellDepths (d : Nat) : List Cell → BitTrie Nat → BitTrie Nat
  | [], tr => tr
  | c :: cs, tr =>
    let lv := maxBitDepth tr d (combCellInBits c.spec) + 1
    let tr' := match combCellOutBits c.spec with
      | [.net nid] => tr.set 0 d nid lv
      | _ => tr
    evalCellDepths d cs tr'

def computeLutDepth (d : Nat) (m : YosysModule) (topo : List Nat) : Nat :=
  let tr := evalCellDepths d (topoCells d m topo) .empty
  m.outputPorts.foldl (fun acc p => max acc (maxBitDepth tr d p.bits)) 0

def computeSumPoDepth (d : Nat) (m : YosysModule) (topo : List Nat) : Nat :=
  let tr := evalCellDepths d (topoCells d m topo) .empty
  m.outputPorts.foldl (fun acc p => acc + maxBitDepth tr d p.bits) 0

set_option maxRecDepth 65536 in
theorem ctrl_size_opt_metrics :
    ctrl_size_opt.cells.length = 25 ∧
    ctrl_size_opt.cells.all isValidLut6 = true ∧
    computeLutDepth 6 ctrl_size_opt ctrl_size_topo = 2 ∧
    totalLutPins ctrl_size_opt = 99 ∧
    totalLutSramBits ctrl_size_opt = 512 := by
  decide

set_option maxRecDepth 65536 in
theorem ctrl_depth_opt_metrics :
    ctrl_depth_opt.cells.length = 25 ∧
    ctrl_depth_opt.cells.all isValidLut6 = true ∧
    computeLutDepth 6 ctrl_depth_opt ctrl_depth_topo = 2 ∧
    computeSumPoDepth 6 ctrl_depth_opt ctrl_depth_topo = 28 ∧
    totalLutPins ctrl_depth_opt = 119 ∧
    totalLutSramBits ctrl_depth_opt = 760 := by
  decide

/-! ## 4. Canonical Truth-Table Specification & Microarchitectural Invariants -/

/-- Canonical 128-bit truth table `(netId, tt128)` for all 25 non-constant output nets
    (`9..33`) of `ctrl`, indexed by `m ∈ 0..127` matching `loadBitVecInputs` port order
    `(op_ext[0], op_ext[1], opcode[0], opcode[1], opcode[2], opcode[3], opcode[4])`. -/
def ctrlNonConstSpec : List (Nat × Nat) :=
  [ (9,  0xfffffff00000000000000000ff000000),  -- sel_reg_dst[0]
    (10, 0x0000000f0000ff0000000000ff000000),  -- sel_reg_dst[1]
    (11, 0x0000000f00000f000000ff0000000000),  -- sel_alu_opB[0]
    (12, 0x0000000fffffffff000000ff00000000),  -- sel_alu_opB[1]
    (13, 0x00008a00f0f000000000f00000000000),  -- alu_op[0]
    (14, 0x0000cc00ff0000000000ff0000000000),  -- alu_op[1]
    (15, 0xfffff0000000ffff0000ffff00000000),  -- alu_op[2]
    (16, 0xf0f0000f0000000000000000ff000000),  -- alu_op_ext[0]
    (17, 0xff00000000000f0000000000ff000000),  -- alu_op_ext[1]
    (18, 0x000000ff00000f0000000000ff000000),  -- alu_op_ext[2]
    (19, 0x0000ff00fffff0ff0000ffff00000000),  -- alu_op_ext[3]
    (20, 0x0000000000000000000000000000000f),  -- halt
    (21, 0xfffffffffffffff00000ffffff000000),  -- reg_write
    (22, 0x000000000000000000000000f0f00000),  -- sel_pc_opA
    (23, 0x0000000000000000000000000f0f0000),  -- sel_pc_opB
    (24, 0x0000000000000000000f000000000000),  -- beqz
    (25, 0x000000000000000000f0000000000000),  -- bnez
    (26, 0x0000000000000000f000000000000000),  -- bgez
    (27, 0x00000000000000000f00000000000000),  -- bltz
    (28, 0x000000000000000000000000ffff0000),  -- jump
    (29, 0x0fffa000000000000000f0f000000000),  -- Cin
    (30, 0x0000200000000000000000f000000000),  -- invA
    (31, 0x0fff8000000000000000f00000000000),  -- invB
    (32, 0x000000000000f00f0000000000000000),  -- mem_write
    (33, 0x00000000000000f00000000000000000)   -- sel_wb
  ]

def evalCtrlSizeAt (m : Nat) : BitTrie Bool :=
  evalCellListTrie 6 (topoCells 6 ctrl_size_opt ctrl_size_topo)
    (loadBitVecInputs 6 ctrl_size_opt.inputPorts m .empty)

private def checkSpecWith (tr : BitTrie Bool) (m : Nat) : Bool :=
  ctrlNonConstSpec.all fun p => tr.getD false 6 p.1 == p.2.testBit m

private def checkSpecAt (m : Nat) : Bool :=
  checkSpecWith (evalCtrlSizeAt m) m

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem ctrl_size_matches_spec :
    (List.range 128).all checkSpecAt = true := by
  decide

theorem ctrl_size_eval_eq_spec (m : Nat) (hm : m < 128) (p : Nat × Nat)
    (hp : p ∈ ctrlNonConstSpec) :
    (evalCtrlSizeAt m).getD false 6 p.1 = p.2.testBit m := by
  have hall := List.all_eq_true.mp ctrl_size_matches_spec m (List.mem_range.mpr hm)
  simp only [checkSpecAt, checkSpecWith, List.all_eq_true, beq_iff_eq] at hall
  apply hall p hp

def ttAluOp0   : Nat := 0x00008a00f0f000000000f00000000000
def ttAluOp1   : Nat := 0x0000cc00ff0000000000ff0000000000
def ttCin      : Nat := 0x0fffa000000000000000f0f000000000
def ttInvA     : Nat := 0x0000200000000000000000f000000000
def ttInvB     : Nat := 0x0fff8000000000000000f00000000000
def ttJump     : Nat := 0x000000000000000000000000ffff0000
def ttSelPcOpA : Nat := 0x000000000000000000000000f0f00000
def ttSelPcOpB : Nat := 0x0000000000000000000000000f0f0000

/-- Key ALU control invariant: `invA` and `invB` form a mutually exclusive 3-LUT partition
    of `Cin` over `(opcode[2], Cin, alu_op[1])`, eliminating all extra internal LUTs. -/
theorem ctrl_invA_invB_partition_Cin :
    ∀ m < 128,
      ttInvA.testBit m = (ttCin.testBit m && !m.testBit 4 && !ttAluOp1.testBit m) ∧
      ttInvB.testBit m = (ttCin.testBit m && (m.testBit 4 || ttAluOp1.testBit m)) ∧
      (ttInvA.testBit m && ttInvB.testBit m) = false ∧
      (ttInvA.testBit m || ttInvB.testBit m) = ttCin.testBit m := by
  have h : (List.range 128).all (fun m =>
      (ttInvA.testBit m == (ttCin.testBit m && !m.testBit 4 && !ttAluOp1.testBit m)) &&
      (ttInvB.testBit m == (ttCin.testBit m && (m.testBit 4 || ttAluOp1.testBit m))) &&
      ((ttInvA.testBit m && ttInvB.testBit m) == false) &&
      ((ttInvA.testBit m || ttInvB.testBit m) == ttCin.testBit m)) = true := by
    decide
  intro m hm
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  apply h1

/-- Key PC-select invariant: `sel_pc_opA` and `sel_pc_opB` form a mutually exclusive 2-LUT
    partition of `jump` via `opcode[0]`. -/
theorem ctrl_sel_pc_partition_jump :
    ∀ m < 128,
      ttSelPcOpA.testBit m = (ttJump.testBit m && m.testBit 2) ∧
      ttSelPcOpB.testBit m = (ttJump.testBit m && !m.testBit 2) ∧
      (ttSelPcOpA.testBit m && ttSelPcOpB.testBit m) = false ∧
      (ttSelPcOpA.testBit m || ttSelPcOpB.testBit m) = ttJump.testBit m := by
  have h : (List.range 128).all (fun m =>
      (ttSelPcOpA.testBit m == (ttJump.testBit m && m.testBit 2)) &&
      (ttSelPcOpB.testBit m == (ttJump.testBit m && !m.testBit 2)) &&
      ((ttSelPcOpA.testBit m && ttSelPcOpB.testBit m) == false) &&
      ((ttSelPcOpA.testBit m || ttSelPcOpB.testBit m) == ttJump.testBit m)) = true := by
    decide
  intro m hm
  have h1 := List.all_eq_true.mp h m (List.mem_range.mpr hm)
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  apply h1

/-! ## 5. Information-Theoretic Lower Bounds (Size ≥ 25 LUTs, Depth ≥ 2 Levels) -/

private def listMemDec {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => decide (y = x) || listMemDec x ys

private theorem listMemDec_eq_true {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : listMemDec x xs = true := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [listMemDec, Bool.or_eq_true, decide_eq_true_eq]
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hmem
    · left; rfl
    · right; apply ih hmem

private theorem mem_of_listMemDec_eq_true {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (h : listMemDec x xs = true) : x ∈ xs := by
  induction xs with
  | nil => simp [listMemDec] at h
  | cons y ys ih =>
    simp only [listMemDec, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [List.mem_cons]
    rcases h with rfl | htl
    · left; rfl
    · right; apply ih htl

private theorem exists_not_mem_of_all_false {α : Type} [DecidableEq α] (xs ys : List α)
    (h : xs.all (fun x => listMemDec x ys) = false) :
    ∃ x ∈ xs, ¬ (x ∈ ys) := by
  induction xs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.all_cons] at h
    cases ha : listMemDec a ys with
    | false =>
      refine ⟨a, List.mem_cons_self .., ?_⟩
      intro hmem
      have ht := listMemDec_eq_true hmem
      rw [ht] at ha
      cases ha
    | true =>
      rw [ha] at h
      simp only [Bool.true_and] at h
      obtain ⟨x, hxMem, hxNot⟩ := ih h
      refine ⟨x, List.mem_cons_of_mem _ hxMem, hxNot⟩

private def listNoDupsDec {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(listMemDec x xs) && listNoDupsDec xs

private def removeFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: removeFirst x ys

private theorem removeFirst_length {α : Type} [DecidableEq α] (x : α) (ys : List α) (hx : x ∈ ys) :
    (removeFirst x ys).length + 1 = ys.length := by
  induction ys with
  | nil => cases hx
  | cons y ys ih =>
    simp only [removeFirst]
    by_cases heq : y = x
    · simp [heq]
    · simp only [heq, ↓reduceIte, List.length_cons]
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hmem
      · simp at heq
      · have h := ih hmem
        omega

private theorem mem_removeFirst_of_ne {α : Type} [DecidableEq α] {x z : α} {ys : List α}
    (hz : z ∈ ys) (hne : z ≠ x) : z ∈ removeFirst x ys := by
  induction ys with
  | nil => cases hz
  | cons y ys ih =>
    simp only [removeFirst]
    by_cases heq : y = x
    · simp only [heq, ↓reduceIte]
      simp only [List.mem_cons] at hz
      rcases hz with hzy | hmem
      · rw [heq] at hzy
        simp [hzy] at hne
      · apply hmem
    · simp only [heq, ↓reduceIte, List.mem_cons]
      simp only [List.mem_cons] at hz
      rcases hz with hzy | hmem
      · left; apply hzy
      · right; apply ih hmem

private theorem pigeonhole_length_le {α : Type} [DecidableEq α]
    (xs ys : List α)
    (hnd : listNoDupsDec xs = true)
    (hsub : ∀ x, x ∈ xs → x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    simp only [listNoDupsDec, Bool.and_eq_true, Bool.not_eq_true'] at hnd
    have hxMem : x ∈ ys := hsub x (List.mem_cons_self ..)
    have hlen := removeFirst_length x ys hxMem
    have hsub' : ∀ z, z ∈ xs → z ∈ removeFirst x ys := by
      intro z hz
      have hne : z ≠ x := by
        intro hzx
        rw [hzx] at hz
        have hm := listMemDec_eq_true hz
        rw [hm] at hnd
        cases hnd.1
      apply mem_removeFirst_of_ne (hsub z (List.mem_cons_of_mem _ hz)) hne
    have hih := ih (removeFirst x ys) hnd.2 hsub'
    simp only [List.length_cons]
    omega

private def packBitsAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => (if f n then 2 ^ n else 0) + packBitsAux f n

private theorem packBitsAux_congr {f g : Nat → Bool} :
    ∀ n, (∀ m < n, f m = g m) → packBitsAux f n = packBitsAux g n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [packBitsAux]
    rw [h n (by omega), packBitsAux_congr n (fun m hm => h m (by omega))]

private theorem list_map_congr_mem {α β : Type} {f g : α → β} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.map f = l.map g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons]
    rw [h x (List.mem_cons_self ..),
        list_map_congr_mem xs (fun y hy => h y (List.mem_cons_of_mem _ hy))]

def ctrlNonConstTTs : List Nat :=
  ctrlNonConstSpec.map Prod.snd

set_option maxRecDepth 65536 in
private theorem ctrlNonConstTTs_pack_eq :
    ctrlNonConstTTs.all (fun tt => packBitsAux tt.testBit 128 == tt) = true := by
  decide

private theorem ctrlNonConstTTs_nodup :
    listNoDupsDec ctrlNonConstTTs = true := by
  decide

set_option maxRecDepth 65536 in
private def ctrlPiTTs : List Nat :=
  nat_list_eval% ((List.range 7).map fun i => packBitsAux (fun m => m.testBit i) 128)

/-- All 25 non-constant outputs of `ctrl` are pairwise distinct, pairwise non-complementary,
    and distinct from every constant and primary input literal (`0`, `1`, `x_i`, `~x_i`). -/
set_option maxRecDepth 65536 in
theorem ctrl_outputs_distinct_and_nontrivial :
    ctrlNonConstTTs.length = 25 ∧
    listNoDupsDec ctrlNonConstTTs = true ∧
    (List.range 7).all (fun i => ctrlPiTTs[i]? == some (packBitsAux (fun m => m.testBit i) 128)) = true ∧
    ctrlNonConstTTs.all (fun tt =>
      tt != 0 && tt != (2 ^ 128 - 1) &&
      ctrlPiTTs.all (fun piTT => tt != piTT && tt != ((2 ^ 128 - 1) - piTT)) &&
      ctrlNonConstTTs.all (fun tt2 => tt + tt2 != (2 ^ 128 - 1))) = true := by
  decide

/-- **Global LUT-Count Lower Bound (`≥ 25` LUTs):**
    Any LUT network (of arbitrary fanin `K`) whose list of cell output Boolean functions
    `lutFuns : List (Nat → Bool)` realizes all 25 non-constant outputs of `ctrl`
    must contain at least 25 distinct LUT cells. -/
theorem ctrl_lut_size_lower_bound (lutFuns : List (Nat → Bool))
    (hCov : ∀ tt ∈ ctrlNonConstTTs, ∃ f ∈ lutFuns, ∀ m < 128, f m = tt.testBit m) :
    25 ≤ lutFuns.length := by
  have hLen25 : ctrlNonConstTTs.length = 25 := by decide
  have hSub : ∀ tt, tt ∈ ctrlNonConstTTs → tt ∈ lutFuns.map (fun f => packBitsAux f 128) := by
    intro tt htt
    obtain ⟨f, hfMem, hfEq⟩ := hCov tt htt
    have hPack : packBitsAux tt.testBit 128 = tt := by
      have hall := List.all_eq_true.mp ctrlNonConstTTs_pack_eq tt htt
      simp only [beq_iff_eq] at hall
      apply hall
    have hEq : packBitsAux f 128 = tt := by
      rw [packBitsAux_congr 128 hfEq, hPack]
    rw [← hEq]
    apply List.mem_map.mpr
    refine ⟨f, hfMem, rfl⟩
  have hP := pigeonhole_length_le ctrlNonConstTTs (lutFuns.map (fun f => packBitsAux f 128))
    ctrlNonConstTTs_nodup hSub
  rw [hLen25, List.length_map] at hP
  apply hP

def checkFullSupport7 (tt : Nat) (wits : List (Nat × Nat)) : Bool :=
  decide (wits.length = 7) &&
  (List.range 7).all fun i =>
    match wits[i]? with
    | none => false
    | some (m0, m1) =>
      decide (m0 < 128) && decide (m1 < 128) &&
      decide (tt.testBit m0 ≠ tt.testBit m1) &&
      (List.range 7).all fun j =>
        if j == i then true else (m0.testBit j == m1.testBit j)

private theorem no_single_lut6_of_fullSupport7 (tt : Nat) (wits : List (Nat × Nat))
    (hFull : checkFullSupport7 tt wits = true)
    (inputs : List Nat) (hLen : inputs.length ≤ 6)
    (hDom : ∀ j ∈ inputs, j < 7)
    (g : List Bool → Bool) :
    ¬ (∀ m < 128, tt.testBit m = g (inputs.map fun j => m.testBit j)) := by
  intro hEq
  have hMissing : ∃ i ∈ List.range 7, ¬ (i ∈ inputs) := by
    cases hAll : (List.range 7).all (fun i => listMemDec i inputs) with
    | true =>
      have hnd : listNoDupsDec (List.range 7) = true := by decide
      have hSub : ∀ i, i ∈ List.range 7 → i ∈ inputs := by
        intro i hi
        apply mem_of_listMemDec_eq_true (List.all_eq_true.mp hAll i hi)
      have hP := pigeonhole_length_le (List.range 7) inputs hnd hSub
      have h7 : (List.range 7).length = 7 := by decide
      omega
    | false =>
      apply exists_not_mem_of_all_false (List.range 7) inputs hAll
  obtain ⟨i, hiRange, hiNot⟩ := hMissing
  simp only [checkFullSupport7, Bool.and_eq_true, List.all_eq_true] at hFull
  have hWit := hFull.2 i hiRange
  cases hw : wits[i]? with
  | none => rw [hw] at hWit; simp at hWit
  | some pair =>
    rw [hw] at hWit
    rcases pair with ⟨m0, m1⟩
    dsimp only at hWit
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hWit
    obtain ⟨hm0, hm1, hDiff, hAgree⟩ := hWit
    have hMapEq : inputs.map (fun j => m0.testBit j) = inputs.map (fun j => m1.testBit j) := by
      apply list_map_congr_mem
      intro j hj
      have hj7 : j < 7 := hDom j hj
      have hjNe : j ≠ i := by
        intro hji
        rw [hji] at hj
        apply hiNot hj
      have hag := hAgree j (List.mem_range.mpr hj7)
      have hbeq : (j == i) = false := by
        cases hq : (j == i) with
        | false => rfl
        | true =>
          have heq : j = i := beq_iff_eq.mp hq
          apply False.elim (hjNe heq)
      rw [hbeq] at hag
      simp only [Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hag
      apply hag
    have he0 := hEq m0 hm0
    have he1 := hEq m1 hm1
    rw [hMapEq] at he0
    rw [he0, ← he1] at hDiff
    apply hDiff rfl

/-- **Global LUT-6 Depth Lower Bound (Output `alu_op[0]`):**
    `alu_op[0]` depends essentially on all 7 primary inputs and cannot be computed
    by any single `≤ 6`-input gate (forcing LUT-6 depth `≥ 2`). -/
theorem ctrl_alu_op0_needs_depth_ge_2
    (inputs : List Nat) (hLen : inputs.length ≤ 6) (hDom : ∀ j ∈ inputs, j < 7)
    (g : List Bool → Bool) :
    ¬ (∀ m < 128, ttAluOp0.testBit m = g (inputs.map fun j => m.testBit j)) :=
  no_single_lut6_of_fullSupport7 ttAluOp0
    [(104, 105), (109, 111), (40, 44), (36, 44), (44, 60), (12, 44), (20, 84)]
    (by decide) inputs hLen hDom g

/-- **Global LUT-6 Depth Lower Bound (Output `invA`):**
    `invA` depends essentially on all 7 primary inputs and cannot be computed
    by any single `≤ 6`-input gate (forcing LUT-6 depth `≥ 2`). -/
theorem ctrl_invA_needs_depth_ge_2
    (inputs : List Nat) (hLen : inputs.length ≤ 6) (hDom : ∀ j ∈ inputs, j < 7)
    (g : List Bool → Bool) :
    ¬ (∀ m < 128, ttInvA.testBit m = g (inputs.map fun j => m.testBit j)) :=
  no_single_lut6_of_fullSupport7 ttInvA
    [(108, 109), (109, 111), (32, 36), (36, 44), (36, 52), (4, 36), (36, 100)]
    (by decide) inputs hLen hDom g

/-- **Global LUT-6 Depth Lower Bound (Output `invB`):**
    `invB` depends essentially on all 7 primary inputs and cannot be computed
    by any single `≤ 6`-input gate (forcing LUT-6 depth `≥ 2`). -/
theorem ctrl_invB_needs_depth_ge_2
    (inputs : List Nat) (hLen : inputs.length ≤ 6) (hDom : ∀ j ∈ inputs, j < 7)
    (g : List Bool → Bool) :
    ¬ (∀ m < 128, ttInvB.testBit m = g (inputs.map fun j => m.testBit j)) :=
  no_single_lut6_of_fullSupport7 ttInvB
    [(110, 111), (109, 111), (40, 44), (36, 44), (44, 60), (12, 44), (44, 108)]
    (by decide) inputs hLen hDom g

#print axioms ctrl_size_opt_syncEquiv
#print axioms ctrl_size_depth_syncEquiv
#print axioms ctrl_depth_opt_syncEquiv
#print axioms ctrl_size_opt_metrics
#print axioms ctrl_depth_opt_metrics
#print axioms ctrl_size_matches_spec
#print axioms ctrl_size_eval_eq_spec
#print axioms ctrl_invA_invB_partition_Cin
#print axioms ctrl_sel_pc_partition_jump
#print axioms ctrl_outputs_distinct_and_nontrivial
#print axioms ctrl_lut_size_lower_bound
#print axioms ctrl_alu_op0_needs_depth_ge_2
#print axioms ctrl_invA_needs_depth_ge_2
#print axioms ctrl_invB_needs_depth_ge_2

end Graphiti.RTLIL.CtrlIsolatedOpt
