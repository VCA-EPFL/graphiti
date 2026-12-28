/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Registers

/-!
# Instructions that do not use the memory
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-- The registers of the model, when `execute` starts or ends: `next` is the address of the instruction that comes after. -/
structure Holds (small : Bool) (regs : Fin 32 → Word) (next : Word) (r : RegFile) : Prop where
  calm : Calm small r
  regs : Regs regs r
  next : r .nextPC = next

theorem Holds.write {regs next} (h : Holds small regs next r) {rd v} : Holds small (writeReg regs rd v) next (setX r rd.toNat v) :=
  ⟨(setX_other (small := small)).2.2 h.calm, h.regs.write, (setX_other (small := small)).2.1.trans h.next⟩

/-- `execute` finds something wrong. -/
def Traps (small : Bool) (s : Stop ExecutionResult) : Prop := ∃ r', Calm small r' ∧ ∃ e pc, s = .done (.Trap (.Machine, e, pc)) r'

theorem jump {t : Word} (c : Calm small r) (h : BitVec.access t 0 = 0#1) :
    run prog (jump_to t) r = if BitVec.access t 1 = 0#1 then .done (.Retire_Success ()) (Function.update r .nextPC t)
      else .done (.Trap (.Machine, make_sync_exception (.E_Fetch_Addr_Align ()) t, r .PC)) r := by
  have ht : BitVec.access t 1 = 0#1 ∨ BitVec.access t 1 = 1#1 := by grind
  rcases ht with ht | ht <;>
    follow [ht, RETIRE_SUCCESS, ext_control_check_pc, h, ↓run_enabled no_Zca, Functions.not, c.mode, bit_to_bool, bool_bit_backwards, bits_of_virtaddr]

/-! ## The operations -/

theorem less {a b : Word} : (zero_extend (bool_to_bit (zopz0zI_s a b)) : Word) = (if a.slt b then 1#32 else 0#32) ∧
    (zero_extend (bool_to_bit (zopz0zI_u a b)) : Word) = (if a.ult b then 1#32 else 0#32) := by
  constructor <;>
    simp only [zero_extend, Sail.BitVec.zeroExtend, bool_to_bit, bool_bit_forwards, zopz0zI_s, zopz0zI_u, BitVec.toNatInt, BitVec.slt, BitVec.ult, Int.ofNat_eq_natCast, Int.ofNat_lt] <;>
    split <;> simp_all

theorem shifts {a : Word} {s : BitVec 5} : shift_bits_left a s = a <<< s.toNat ∧ shift_bits_right a s = a >>> s.toNat ∧ shift_bits_right_arith a s = a.sshiftRight s.toNat := by
  simp [shift_bits_left, shift_bits_right, shift_bits_right_arith, BitVec.toNatInt]

theorem amount {b : Word} : Sail.BitVec.extractLsb b 4 0 = b.extractLsb' 0 5 := rfl

theorem compare {a b : Word} : zopz0zI_s a b = a.slt b ∧ zopz0zI_u a b = a.ult b ∧ zopz0zKzJ_s a b = !a.slt b ∧ zopz0zKzJ_u a b = !a.ult b := by
  simp only [zopz0zI_s, zopz0zI_u, zopz0zKzJ_s, zopz0zKzJ_u, BitVec.toNatInt, BitVec.slt, BitVec.ult]
  grind

/-! ## Jumps -/

theorem aligned_iff {t : Word} : t.toNat % 4 = 0 ↔ BitVec.access t 0 = 0#1 ∧ BitVec.access t 1 = 0#1 := by
  refine ⟨low_bits, fun ⟨h₀, h₁⟩ => ?_⟩
  have h : t.extractLsb' 0 2 = 0#2 := by ext i hi; simp [BitVec.access] at h₀ h₁ ⊢; grind
  have := congrArg BitVec.toNat h
  simpa using this

theorem even_target {n} (hn : 1 < n) {i : BitVec n} (hi : i.getLsbD 0 = false) (hp : (r .PC : Word).toNat % 4 = 0) : BitVec.access (r .PC + sign_extend (m := 32) i : Word) 0 = 0#1 := by
  have h₀ := (low_bits hp).1
  simp [BitVec.access, sign_extend, Sail.BitVec.signExtend, BitVec.getElem_add] at h₀ ⊢
  simp [h₀, BitVec.getElem_signExtend, BitVec.msb_eq_getLsbD_last]
  grind

theorem jalr_target {t : Word} : BitVec.update t 0 0#1 = t &&& 0xFFFFFFFE#32 := by
  ext i hi
  simp only [BitVec.update, BitVec.updateSubrange', BitVec.zeroExtend]
  interval_cases i <;> simp

/-- A jump: to an aligned address, or a trap. -/
theorem jump_or_trap {t : Word} (c : Calm small r) (h : BitVec.access t 0 = 0#1) :
    (t.toNat % 4 = 0 ∧ run prog (jump_to t) r = .done (.Retire_Success ()) (Function.update r .nextPC t)) ∨
      (t.toNat % 4 ≠ 0 ∧ ∃ e pc, run prog (jump_to t) r = .done (.Trap (.Machine, e, pc)) r) := by
  have hj := jump (prog := prog) c h
  by_cases h₁ : BitVec.access t 1 = 0#1
  · exact .inl ⟨aligned_iff.mpr ⟨h, h₁⟩, by simpa [h₁] using hj⟩
  · exact .inr ⟨fun h => h₁ (aligned_iff.mp h).2, _, _, by simpa [h₁] using hj⟩

theorem Holds.goto {regs next} (h : Holds small regs next r) {t} : Holds small regs t (Function.update r .nextPC t) :=
  ⟨h.calm.update (by simp [Free]), fun i => by simp [getX_update, h.regs i], by simp⟩

theorem execute_plain {regs next d i st'} (h : Holds small regs next r) (hd : Same d i) (hp : (r .PC : Word).toNat % 4 = 0)
    (he : execNonMem ⟨r .PC, regs⟩ d = some st') (hn : next = r .PC + 4) :
    (st'.pc.toNat % 4 = 0 ∧ ∃ r', run prog (execute i) r = .done (.Retire_Success ()) r' ∧ Holds small st'.regs st'.pc r') ∨
      (st'.pc.toNat % 4 ≠ 0 ∧ ∃ e pc, run prog (execute i) r = .done (.Trap (.Machine, e, pc)) r) := by
  have hr := h.regs
  have hnext := h.next
  have hn4 : (r .PC + 4 : Word).toNat % 4 = 0 := by bv_omega
  subst hn
  cases hd <;> simp only [execNonMem, Option.some.injEq, reduceCtorEq] at he <;> (try subst he)
  case opReg op rd rs1 rs2 =>
    refine .inl ⟨hn4, _, ?_, h.write⟩
    cases op <;> follow [RETIRE_SUCCESS, regOp, execAluOp, ↓run_rX, ↓run_wX, hr _, less, Functions.log2_xlen, amount, shifts]
  case opImm op op' rd rs1 imm hop =>
    refine .inl ⟨hn4, _, ?_, h.write⟩
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hop
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      follow [RETIRE_SUCCESS, execAluOp, ↓run_rX, ↓run_wX, hr _, less, sign_extend, Sail.BitVec.signExtend]
  case shift op op' rd rs1 imm hop =>
    refine .inl ⟨hn4, _, ?_, h.write⟩
    have hs : (Sail.BitVec.extractLsb imm 4 0).toNat = imm.toNat % 32 := by simp [Sail.BitVec.extractLsb]
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hop
    rcases hop with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      follow [RETIRE_SUCCESS, execAluOp, ↓run_rX, ↓run_wX, hr _, Functions.log2_xlen, shifts, hs]
  case lui rd imm =>
    refine .inl ⟨hn4, _, ?_, h.write⟩
    follow [RETIRE_SUCCESS, ↓run_wX, sign_extend, Sail.BitVec.signExtend]
  case auipc rd imm =>
    refine .inl ⟨hn4, _, ?_, h.write⟩
    follow [RETIRE_SUCCESS, ↓run_wX, sign_extend, Sail.BitVec.signExtend, BitVec.add_comm]
  case jal rd imm even =>
    rcases jump_or_trap (prog := prog) h.calm (even_target (by simp) even hp) with ⟨ht, hj⟩ | ⟨ht, e, pc, hj⟩
    · exact .inl ⟨ht, _, by follow [↓hj, ↓run_wX, hnext]; rfl, h.goto.write⟩
    · exact .inr ⟨ht, e, pc, by follow [↓hj]⟩
  case jalr rd rs1 imm =>
    rcases jump_or_trap (prog := prog) (t := BitVec.update (readReg regs rs1 + sign_extend (m := 32) imm) 0 0#1) h.calm
      (by simp [jalr_target, BitVec.access]) with ⟨ht, hj⟩ | ⟨ht, e, pc, hj⟩
    · exact .inl ⟨jalr_target ▸ ht, _, by follow [↓hj, ↓run_rX, hr _, ↓run_wX, hnext, ↓run_enabled no_Zicfilp]; rw [jalr_target]; rfl, h.goto.write⟩
    · exact .inr ⟨jalr_target ▸ ht, e, pc, by follow [↓hj, ↓run_rX, hr _, ↓run_enabled no_Zicfilp]⟩
  case branch op rs1 rs2 imm even =>
    have ht : run prog (execute (.BTYPE (imm, .Regidx rs2, .Regidx rs1, branchOp op))) r =
        if execBranch op (readReg regs rs1) (readReg regs rs2) then run prog (jump_to (r .PC + sign_extend (m := 32) imm)) r else .done (.Retire_Success ()) r := by
      rcases jump_or_trap (prog := prog) h.calm (even_target (by simp) even hp) with ⟨_, hj⟩ | ⟨ht, e, pc, hj⟩ <;>
        cases op <;> follow [branchOp, ↓hj, ↓run_rX, hr _, execBranch, RETIRE_SUCCESS, compare]
    rw [ht]
    cases execBranch op (readReg regs rs1) (readReg regs rs2)
    · exact .inl ⟨by simpa using hn4, r, by simp, by simpa using h⟩
    · rcases jump_or_trap (prog := prog) h.calm (even_target (by simp) even hp) with ⟨ha, hj⟩ | ⟨ht, e, pc, hj⟩
      · exact .inl ⟨by simpa [sign_extend, Sail.BitVec.signExtend] using ha, _, by simpa using hj, by simpa [sign_extend, Sail.BitVec.signExtend] using h.goto⟩
      · exact .inr ⟨by simpa [sign_extend, Sail.BitVec.signExtend] using ht, e, pc, by simpa using hj⟩

end Graphiti.AtomicActions.Rv32.SailTop
