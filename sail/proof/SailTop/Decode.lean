/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Around

/-!
# The two decoders agree
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem}

/-- The operations of the model, for the ones of `decodeRV32I`. -/
def branchOp : BranchOp → bop
  | .beq => .BEQ | .bne => .BNE | .blt => .BLT | .bge => .BGE | .bltu => .BLTU | .bgeu => .BGEU

def regOp : AluOp → rop
  | .add => .ADD | .sub => .SUB | .sll => .SLL | .slt => .SLT | .sltu => .SLTU | .xor => .XOR | .srl => .SRL | .sra => .SRA | .or => .OR | .and => .AND

def loadOp : LoadOp → Bool × Nat
  | .lb => (false, 1) | .lh => (false, 2) | .lw => (false, 4) | .lbu => (true, 1) | .lhu => (true, 2)

def storeOp : StoreOp → Nat
  | .sb => 1 | .sh => 2 | .sw => 4

/-- The same instruction, in our words and in those of the model.  In the model, an immediate operand is not extended yet. -/
inductive Same : RV32IInsn → LeanRV32I.instruction → Prop
  | lui {rd} {i : BitVec 20} : Same (.lui rd (i ++ 0#12)) (.UTYPE (i, .Regidx rd, .LUI))
  | auipc {rd} {i : BitVec 20} : Same (.auipc rd (i ++ 0#12)) (.UTYPE (i, .Regidx rd, .AUIPC))
  | jal {rd} {i : BitVec 21} (even : i.getLsbD 0 = false) : Same (.jal rd (i.signExtend 32)) (.JAL (i, .Regidx rd))
  | jalr {rd rs1} {i : BitVec 12} : Same (.jalr rd rs1 (i.signExtend 32)) (.JALR (i, .Regidx rs1, .Regidx rd))
  | branch {op rs1 rs2} {i : BitVec 13} (even : i.getLsbD 0 = false) : Same (.branch op rs1 rs2 (i.signExtend 32)) (.BTYPE (i, .Regidx rs2, .Regidx rs1, branchOp op))
  | load {op rd rs1} {i : BitVec 12} : Same (.load op rd rs1 (i.signExtend 32)) (.LOAD (i, .Regidx rs1, .Regidx rd, (loadOp op).1, (loadOp op).2))
  | store {op rs1 rs2} {i : BitVec 12} : Same (.store op rs1 rs2 (i.signExtend 32)) (.STORE (i, .Regidx rs2, .Regidx rs1, storeOp op))
  | opImm {op op' rd rs1} {i : BitVec 12} (h : (op, op') ∈ [(AluOp.add, iop.ADDI), (.slt, .SLTI), (.sltu, .SLTIU), (.xor, .XORI), (.or, .ORI), (.and, .ANDI)]) :
      Same (.opImm op rd rs1 (i.signExtend 32)) (.ITYPE (i, .Regidx rs1, .Regidx rd, op'))
  | shift {op op' rd rs1} {i : BitVec 6} (h : (op, op') ∈ [(AluOp.sll, sop.SLLI), (.srl, .SRLI), (.sra, .SRAI)]) :
      Same (.opImm op rd rs1 ((i.extractLsb' 0 5).setWidth 32)) (.SHIFTIOP (i, .Regidx rs1, .Regidx rd, op'))
  | opReg {op rd rs1 rs2} : Same (.opReg op rd rs1 rs2) (.RTYPE (.Regidx rs2, .Regidx rs1, .Regidx rd, regOp op))

theorem whole_reg {i : BitVec 5} : regidx.Regidx (Sail.BitVec.extractLsb i (((Functions.regidx_bit_width : Nat) : Int) - 1).toNat 0) = .Regidx i := by
  congr
  change BitVec.extractLsb 4 0 i = i
  exact BitVec.eq_of_getLsbD_eq fun j hj => by simp; omega

theorem run_reg {i : BitVec 5} {r} : run prog (encdec_reg_backwards i) r = .done (.Regidx i) r := by
  follow [Functions.base_E_enabled, Functions.not, Functions.regidx_bit_width, Sail.BitVec.extractLsb]
  ext i hi
  simp [BitVec.getLsbD_eq_getElem hi]

section

variable {w : Word}

theorem opcode_field : Sail.BitVec.extractLsb w 6 0 = w.extractLsb' 0 7 := rfl
theorem rd_field : Sail.BitVec.extractLsb w 11 7 = w.extractLsb' 7 5 := rfl
theorem funct3_field : Sail.BitVec.extractLsb w 14 12 = w.extractLsb' 12 3 := rfl
theorem rs1_field : Sail.BitVec.extractLsb w 19 15 = w.extractLsb' 15 5 := rfl
theorem rs2_field : Sail.BitVec.extractLsb w 24 20 = w.extractLsb' 20 5 := rfl
theorem funct7_field : Sail.BitVec.extractLsb w 31 25 = w.extractLsb' 25 7 := rfl

theorem parts : Sail.BitVec.extractLsb w 31 26 = (w.extractLsb' 25 7).extractLsb' 1 6 ∧ Sail.BitVec.extractLsb w 14 14 = (w.extractLsb' 12 3).extractLsb' 2 1 ∧
    Sail.BitVec.extractLsb w 13 12 = (w.extractLsb' 12 3).extractLsb' 0 2 ∧ BitVec.access (Sail.BitVec.extractLsb w 25 20) 5 = (w.extractLsb' 25 7).extractLsb' 0 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i hi <;> simp [Sail.BitVec.extractLsb, BitVec.extractLsb, BitVec.access] <;> grind

theorem shift_same {op op' rd rs1} (h : (op, op') ∈ [(AluOp.sll, sop.SLLI), (.srl, .SRLI), (.sra, .SRAI)]) :
    Same (.opImm op rd rs1 ((w.extractLsb' 20 5).zeroExtend 32)) (.SHIFTIOP (Sail.BitVec.extractLsb w 25 20, .Regidx rs1, .Regidx rd, op')) := by
  have : (w.extractLsb' 20 5) = (Sail.BitVec.extractLsb w 25 20).extractLsb' 0 5 := by
    ext i hi
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb]
    grind
  rw [this]
  exact .shift h

end

/-- An instruction of RV32I is not compressed. -/
theorem not_compressed {w : Word} {d} (h : decodeRV32I w = some d) : isRVC (Sail.BitVec.extractLsb w 15 0) = false := by
  have : Sail.BitVec.extractLsb (Sail.BitVec.extractLsb w 15 0) 1 0 = (w.extractLsb' 0 7).extractLsb' 0 2 := by
    ext i hi
    simp [Sail.BitVec.extractLsb, BitVec.extractLsb] <;> grind
  rw [isRVC, this]
  unfold decodeRV32I at h
  dsimp only at h
  split at h <;> simp_all [Functions.not]

/-- Follow the decoder of the model.  It asks for the fields of the word, and we know them. -/
macro "follow_decode" at':(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| follow [↓run_enabled no_Zicfilp, ↓run_reg, encdec_reg_backwards_matches, Functions.base_E_enabled, Functions.not,
      opcode_field, rd_field, funct3_field, rs1_field, rs2_field, funct7_field, parts, Functions.xlen, Functions.xlen_bytes,
      encdec_uop_backwards_matches, encdec_bop_backwards_matches, encdec_iop_backwards_matches, width_enc_backwards_matches, valid_load_encdec,
      bool_bit_backwards, width_enc_backwards, *] $[$at']?)

/-- **The two decoders agree**, on the instructions of RV32I. -/
theorem decode_same {w : Word} {d} (h : decodeRV32I w = some d) : ∃ i, (∀ r, run prog (encdec_backwards w) r = .done i r) ∧ Same d i := by
  unfold decodeRV32I at h
  dsimp only at h
  split at h
  all_goals (repeat' split at h) <;> try contradiction
  all_goals
    obtain rfl := Option.some.inj h
    clear h
    try simp only [beq_iff_eq] at *
    exact ⟨_, fun r => by
      generalize hs : run _ _ _ = s
      follow_decode at hs
      exact hs.symm, by first | (refine (congrArg (fun x => Same _ (.ITYPE (_, _, x, _))) whole_reg).mpr (Same.opImm ?_); simp; done) | (apply Same.opImm; simp; done) | (apply shift_same; simp; done) | (constructor; done) | (constructor; rw [BitVec.getLsbD_append]; simp)⟩

end Graphiti.AtomicActions.Rv32.SailTop
