/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Memory

/-!
# One instruction of the model, and one of our machine

`Good st r`: the registers of the model hold the state `st` of our machine.  Each theorem says what `instruction` does from there.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-! ## The words on the bus -/

theorem offset {a : Word} : (a.extractLsb' 0 2).toNat = a.toNat % 4 := by simp

theorem load_lanes {op} {a : Word} (ha : a.toNat % (loadOp op).2 = 0) : lanes (loadOp op).2 a = loadSel op a := by
  have h : a.toNat % 4 = 0 ∨ a.toNat % 4 = 1 ∨ a.toNat % 4 = 2 ∨ a.toNat % 4 = 3 := by omega
  cases op <;> simp only [loadOp, lanes, loadSel, offset] at * <;> rcases h with h | h | h | h <;> simp only [h] <;> first | rfl | omega

theorem load_value {op} {a w : Word} (ha : a.toNat % (loadOp op).2 = 0) : extend_value (loadOp op).1 (bytesAt (loadOp op).2 a w) = loadExtract op a w := by
  cases op <;> simp_all [loadOp, bytesAt, loadExtract, extend_value, sign_extend, zero_extend, Sail.BitVec.signExtend, Sail.BitVec.zeroExtend]

theorem store_lanes {op} {a v : Word} (ha : a.toNat % storeOp op = 0) : lanes (storeOp op) a = (storeFormat op a v).2 := by
  have h : a.toNat % 4 = 0 ∨ a.toNat % 4 = 1 ∨ a.toNat % 4 = 2 ∨ a.toNat % 4 = 3 := by omega
  cases op <;> simp only [storeOp, lanes, storeFormat, offset] at * <;> rcases h with h | h | h | h <;> simp only [h] <;> first | rfl | omega

theorem masks {v : Word} : (Sail.BitVec.extractLsb v 7 0).setWidth 32 = v &&& 0xFF#32 ∧ (Sail.BitVec.extractLsb v 15 0).setWidth 32 = v &&& 0xFFFF#32 := by
  have h : ∀ i < 32, (0xFF#32).getLsbD i = decide (i < 8) ∧ (0xFFFF#32).getLsbD i = decide (i < 16) := by decide
  constructor <;> refine BitVec.eq_of_getLsbD_eq fun i hi => ?_ <;>
    simp only [Sail.BitVec.extractLsb, BitVec.getLsbD_and, h i hi, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb] <;> grind

theorem store_value {op} {a v : Word} (ha : a.toNat % storeOp op = 0) :
    (((Sail.BitVec.extractLsb v ((storeOp op : Int) * 8 - 1).toNat 0).setWidth (8 * storeOp op)).setWidth 32 : Word) <<< (8 * (a.toNat % 4)) = (storeFormat op a v).1 := by
  cases op
  · exact congrArg (· <<< _) ((congrArg _ (BitVec.setWidth_eq _)).trans masks.1) |>.trans (by simp [storeFormat])
  · exact congrArg (· <<< _) ((congrArg _ (BitVec.setWidth_eq _)).trans masks.2) |>.trans (by simp [storeFormat])
  · simp_all [storeOp, storeFormat, Sail.BitVec.extractLsb, whole]

/-! ## `execute` -/

theorem width_cases {op} : (loadOp op).2 = 1 ∨ (loadOp op).2 = 2 ∨ (loadOp op).2 = 4 := by cases op <;> simp [loadOp]

theorem width_cases' {op} : storeOp op = 1 ∨ storeOp op = 2 ∨ storeOp op = 4 := by cases op <;> simp [storeOp]

theorem no_transform (c : Calm small r) {a k} (hk : Asks k) : run prog (transform_effective_address (.Virtaddr a) k) r = .done (.Virtaddr a) r := by
  have h := machine_mode (prog := prog) c hk
  have same : pm_transform_PA (.Virtaddr a) 0 = .Virtaddr a := congrArg virtaddr.Virtaddr (by
    change BitVec.setWidth 32 (BitVec.extractLsb 31 0 a) = a
    simp [whole])
  rcases hk with rfl | rfl | rfl <;> follow [c.mode, ↓h, same]

theorem execute_load {regs next op rd rs1 imm i} (h : Holds small regs next r) (hd : Same (.load op rd rs1 imm) i) :
    let a := readReg regs rs1 + imm
    ((a.toNat % (loadOp op).2 = 0 ∧ may small a (.Load .Data)) ∧ ∃ k, run prog (execute i) r = .ask { addr := wordAlign a, wdata := 0, sel := loadSel op a, we := false } k r ∧
      ∀ w, run prog (k w) r = .done (.Retire_Success ()) (setX r rd.toNat (loadExtract op a w))) ∨
    (¬(a.toNat % (loadOp op).2 = 0 ∧ may small a (.Load .Data)) ∧ ∃ e pc, run prog (execute i) r = .done (.Trap (.Machine, e, pc)) r) := by
  cases hd with | load =>
  rename_i imm
  have hr := h.regs
  have hn : ((loadOp op).2 ≤b Functions.xlen_bytes) = true := by cases op <;> rfl
  dsimp only
  rcases load (prog := prog) h.calm (a := readReg regs rs1 + sign_extend (m := 32) imm) (width_cases (op := op)) with ⟨⟨ha, hm⟩, k, hl, hk⟩ | ⟨no, e, pc, hl⟩
  · refine .inl ⟨⟨ha, hm⟩, ?_⟩
    rw [load_lanes ha] at hl
    generalize hs : run _ _ _ = s
    follow [↓hn, ↓run_rX, hr _, ↓no_transform h.calm (.inr (.inl rfl)), ↓hl] at hs
    refine ⟨_, hs.symm, fun w => ?_⟩
    follow [↓hk, load_value ha, ↓run_wX, RETIRE_SUCCESS]
    rfl
  · exact .inr ⟨no, e, pc, by follow [↓hn, ↓run_rX, hr _, ↓no_transform h.calm (.inr (.inl rfl)), ↓hl]⟩

theorem execute_store {regs next op rs1 rs2 imm i} (h : Holds small regs next r) (hd : Same (.store op rs1 rs2 imm) i) :
    let a := readReg regs rs1 + imm
    let f := storeFormat op a (readReg regs rs2)
    ((a.toNat % storeOp op = 0 ∧ may small a (.Store .Data)) ∧ ∃ k, run prog (execute i) r = .ask { addr := wordAlign a, wdata := f.1, sel := f.2, we := true } k r ∧
      ∀ w, run prog (k w) r = .done (.Retire_Success ()) r) ∨
    (¬(a.toNat % storeOp op = 0 ∧ may small a (.Store .Data)) ∧ ∃ e pc, run prog (execute i) r = .done (.Trap (.Machine, e, pc)) r) := by
  cases hd with | store =>
  rename_i imm
  have hr := h.regs
  have hn : (storeOp op ≤b Functions.xlen_bytes) = true := by cases op <;> rfl
  dsimp only
  rcases store (prog := prog) h.calm (a := readReg regs rs1 + sign_extend (m := 32) imm) (v := (Sail.BitVec.extractLsb (readReg regs rs2) (((storeOp op : Int) * 8) - 1).toNat 0).setWidth _)
    (width_cases' (op := op)) with ⟨⟨ha, hm⟩, k, hl, hk⟩ | ⟨no, e, pc, hl⟩
  · refine .inl ⟨⟨ha, hm⟩, ?_⟩
    rw [store_value ha, store_lanes ha] at hl
    generalize hs : run _ _ _ = s
    follow [↓hn, ↓run_rX, hr _, ↓no_transform h.calm (.inr (.inr rfl)), ↓hl] at hs
    refine ⟨_, hs.symm, fun w => ?_⟩
    follow [↓hk, RETIRE_SUCCESS]
  · exact .inr ⟨no, e, pc, by follow [↓hn, ↓run_rX, hr _, ↓no_transform h.calm (.inr (.inr rfl)), ↓hl]⟩

/-! ## The whole instruction -/

/-- The registers of the model hold the state `st`, between two instructions. -/
structure Good (small : Bool) (st : RV32IState) (r : RegFile) : Prop where
  calm : Calm small r
  pc : r .PC = st.pc
  aligned : st.pc.toNat % 4 = 0
  regs : Regs st.regs r

theorem Finished.good {r' r'' : RegFile} {regs next} (f : Finished small r' r'') (h : Holds small regs next r') (hn : next.toNat % 4 = 0) :
    Good small ⟨next, regs⟩ r'' :=
  ⟨f.calm, f.pc.trans h.next, hn, fun i => (f.regs _).trans (h.regs i)⟩

theorem Good.ready {st} (g : Good small st r) {v} : Holds small st.regs (st.pc + 4) (ready r v) ∧ ready r v .PC = st.pc :=
  ⟨⟨calm_ready g.calm, fun i => by simp [getX_update, g.regs i], by simp [g.pc, BitVec.addInt]⟩, by simp [g.pc]⟩

variable {st : RV32IState} (g : Good small st r)
include g

/-- What is known when `decodeRV32I` knows the instruction. -/
theorem Good.start {d} (hd : decodeRV32I (prog st.pc) = some d) : (run prog instruction r = .trap ∧ st.pc[31] = true) ∨
    ((r .PC : Word)[31] = false ∧ isRVC (Sail.BitVec.extractLsb (prog (r .PC)) 15 0) = false ∧
      ∃ i, (∀ r', run prog (encdec_backwards (prog (r .PC))) r' = .done i r') ∧ Same d i ∧ is_lpad_instruction i = false) := by
  rw [← g.pc] at hd
  cases h : (r .PC : Word)[31]
  · obtain ⟨i, hi, hs⟩ := decode_same (prog := prog) hd
    exact .inr ⟨rfl, not_compressed hd, i, hi, hs, by cases hs <;> rfl⟩
  · exact .inl ⟨fetch_trap g.calm (by simpa [g.pc] using g.aligned) h, g.pc ▸ h⟩

/-! In the next three theorems, the first case is a trap, and it says why: the instruction is at a device, or the last condition is false. -/

/-- **An instruction that does not use the memory.** -/
theorem plain_instruction {d st'} (hd : decodeRV32I (prog st.pc) = some d) (he : execNonMem st d = some st') :
    (run prog instruction r = .trap ∧ ¬(st.pc[31] = false ∧ st'.pc.toNat % 4 = 0)) ∨ ∃ b r', run prog instruction r = .done b r' ∧ Good small st' r' := by
  have hp : (r .PC : Word).toNat % 4 = 0 := by simpa [g.pc] using g.aligned
  rcases g.start hd with h | ⟨h31, hc, i, hi, hs, hl⟩
  · exact .inl ⟨h.1, by simp [h.2]⟩
  have key (v) := execute_plain (prog := prog) (st' := st') g.ready.1 hs (by simpa [g.pc] using g.aligned) (by rw [g.ready.2]; exact he) (by rw [(g.ready (v := v)).2])
  by_cases ha : st'.pc.toNat % 4 = 0
  · have key' (v) := (key v).resolve_right (fun h => h.1 ha)
    choose r' hx using fun v => (key' v).2
    obtain ⟨v, b, r'', hrun, f⟩ := execute_done g.calm hp h31 hc hi hl r' (fun v => (hx v).2.calm) (fun v => (hx v).1)
    exact .inr ⟨b, r'', hrun, f.good (hx v).2 ha⟩
  · exact .inl ⟨execute_trap g.calm hp h31 hc hi hl fun v => ⟨_, calm_ready g.calm, .inl ((key v).resolve_left (fun h => ha h.1)).2⟩, fun h => ha h.2⟩

/-- **A load.** -/
theorem load_instruction {op rd rs1 imm} (hd : decodeRV32I (prog st.pc) = some (.load op rd rs1 imm)) : let a := readReg st.regs rs1 + imm
    (run prog instruction r = .trap ∧ ¬(st.pc[31] = false ∧ a.toNat % (loadOp op).2 = 0 ∧ may small a (.Load .Data))) ∨ may small a (.Load .Data) ∧
      ∃ k r', run prog instruction r = .ask { addr := wordAlign a, wdata := 0, sel := loadSel op a, we := false } k r' ∧
        ∀ w, ∃ b r'', run prog (k w) r' = .done b r'' ∧ Good small ⟨st.pc + 4, writeReg st.regs rd (loadExtract op a w)⟩ r'' := by
  intro a
  have hp : (r .PC : Word).toNat % 4 = 0 := by simpa [g.pc] using g.aligned
  have hp' : (st.pc + 4 : Word).toNat % 4 = 0 := by have := g.aligned; bv_omega
  rcases g.start hd with h | ⟨h31, hc, i, hi, hs, hl⟩
  · exact .inl ⟨h.1, by simp [h.2]⟩
  have key (v) := execute_load (prog := prog) (g.ready (v := v)).1 hs
  by_cases ha : a.toNat % (loadOp op).2 = 0 ∧ may small a (.Load .Data)
  · choose k hk using fun v => ((key v).resolve_right (fun h => h.1 ha)).2
    obtain ⟨k', r₂, hrun, v, f⟩ := execute_ask g.calm hp h31 hc hi hl k _ _ (fun v w => ((g.ready (v := v)).1.write).calm) (fun v => (hk v).1) (fun v w => (hk v).2 w)
    refine .inr ⟨ha.2, k', r₂, hrun, fun w => ?_⟩
    obtain ⟨b, r'', h, f⟩ := f w
    exact ⟨b, r'', h, f.good (g.ready.1.write) hp'⟩
  · exact .inl ⟨execute_trap g.calm hp h31 hc hi hl fun v => ⟨_, calm_ready g.calm, .inl ((key v).resolve_left (fun h => ha h.1)).2⟩, fun h => ha h.2⟩

/-- **A store.** -/
theorem store_instruction {op rs1 rs2 imm} (hd : decodeRV32I (prog st.pc) = some (.store op rs1 rs2 imm)) :
    let a := readReg st.regs rs1 + imm
    let f := storeFormat op a (readReg st.regs rs2)
    (run prog instruction r = .trap ∧ ¬(st.pc[31] = false ∧ a.toNat % storeOp op = 0 ∧ may small a (.Store .Data))) ∨ may small a (.Store .Data) ∧
      ∃ k r', run prog instruction r = .ask { addr := wordAlign a, wdata := f.1, sel := f.2, we := true } k r' ∧
        ∀ w, ∃ b r'', run prog (k w) r' = .done b r'' ∧ Good small ⟨st.pc + 4, st.regs⟩ r'' := by
  intro a f
  have hp : (r .PC : Word).toNat % 4 = 0 := by simpa [g.pc] using g.aligned
  have hp' : (st.pc + 4 : Word).toNat % 4 = 0 := by have := g.aligned; bv_omega
  rcases g.start hd with h | ⟨h31, hc, i, hi, hs, hl⟩
  · exact .inl ⟨h.1, by simp [h.2]⟩
  have key (v) := execute_store (prog := prog) (g.ready (v := v)).1 hs
  by_cases ha : a.toNat % storeOp op = 0 ∧ may small a (.Store .Data)
  · choose k hk using fun v => ((key v).resolve_right (fun h => h.1 ha)).2
    obtain ⟨k', r₂, hrun, v, f⟩ := execute_ask g.calm hp h31 hc hi hl k _ _ (fun v w => (g.ready (v := v)).1.calm) (fun v => (hk v).1) (fun v w => (hk v).2 w)
    refine .inr ⟨ha.2, k', r₂, hrun, fun w => ?_⟩
    obtain ⟨b, r'', h, f⟩ := f w
    exact ⟨b, r'', h, f.good g.ready.1 hp'⟩
  · exact .inl ⟨execute_trap g.calm hp h31 hc hi hl fun v => ⟨_, calm_ready g.calm, .inl ((key v).resolve_left (fun h => ha h.1)).2⟩, fun h => ha h.2⟩

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.plain_instruction
#print axioms Graphiti.AtomicActions.Rv32.SailTop.load_instruction
#print axioms Graphiti.AtomicActions.Rv32.SailTop.store_instruction
