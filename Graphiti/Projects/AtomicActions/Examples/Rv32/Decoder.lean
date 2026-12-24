/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Alu

/-!
# The decoder

Gates that say which kind of instruction this is, and if it is legal (`decoder_eq`).
`shape` is the other half, without gates: what the spec's decoder takes from the bits of
each kind.
-/

namespace Graphiti.AtomicActions.Rv32.Datapath

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Alu (f3_cases)

/-! ## The nets -/

/-! From the parts: the instruction and its program counter, the two words read, the answer
of the memory and what to do with it (`next`, `rd`, `funct3`, `off`). -/

def pc := 100
def insn := 200
def v1 := 300
def v2 := 400
def answer := 500
def todo := 600

/-! Kind of the instruction, one net each. -/

def isLui := 1001
def isAuipc := 1002
def isJal := 1003
def isJalr := 1004
def isBranch := 1005
def isLoad := 1006
def isStore := 1007
def isImm := 1008
def isReg := 1009

/-! Results. -/

def isExec := 1010
def isMem := 1011
def next := 1100
def rd := 1200
def value := 1300
def reqData := 1500
def reqSel := 1600
def pc4 := 1700
def loaded := 1800

/-- The second adder. -/
def addr := 1900

/-- The ALU, with its inner nets. -/
def alu := 3000

/-- Inner nets. -/
def n := 5000

/-! ## The gates -/

/-- `z := a op b`, on one bit. -/
def and1 (a b z : Nat) : Cell := ⟨s!"and{z}", .binary .and false false 1 1 1 [.net a] [.net b] [.net z]⟩
def or1 (a b z : Nat) : Cell := ⟨s!"or{z}", .binary .or false false 1 1 1 [.net a] [.net b] [.net z]⟩
def not1 (a z : Nat) : Cell := ⟨s!"not{z}", .unary .not false 1 1 [.net a] [.net z]⟩

def isOp (name : String) (op z : Nat) : Cell :=
  ⟨name, .binary .eq false false 7 7 1 (bus 7 (insn + 0)) (constBits 7 op) [.net z]⟩

/-- Which instruction this is, and if it is legal. -/
def decoder : List Cell := [
  isOp "is_lui" 0x37 isLui, isOp "is_auipc" 0x17 isAuipc, isOp "is_jal" 0x6F isJal,
  isOp "is_jalr" 0x67 isJalr, isOp "is_branch" 0x63 isBranch, isOp "is_load" 0x03 isLoad,
  isOp "is_store" 0x23 isStore, isOp "is_imm" 0x13 isImm, isOp "is_reg" 0x33 isReg,
  -- `funct7` is 0, or 0x20
  ⟨"f7_zero", .binary .eq false false 7 7 1 (bus 7 (insn + 25)) (constBits 7 0) [.net n]⟩,
  ⟨"f7_alt", .binary .eq false false 7 7 1 (bus 7 (insn + 25)) (constBits 7 0x20) [.net (n + 1)]⟩,
  ⟨"f3_zero", .binary .eq false false 3 3 1 (bus 3 (insn + 12)) (constBits 3 0) [.net (n + 2)]⟩,
  ⟨"f3_five", .binary .eq false false 3 3 1 (bus 3 (insn + 12)) (constBits 3 5) [.net (n + 3)]⟩,
  ⟨"f3_one", .binary .eq false false 3 3 1 (bus 3 (insn + 12)) (constBits 3 1) [.net (n + 4)]⟩,
  not1 (insn + 14) (n + 5),
  -- `jalr`: `funct3` is 0
  and1 isJalr (n + 2) (n + 6),
  -- branches: not 2 or 3
  and1 (insn + 13) (n + 5) (n + 7), not1 (n + 7) (n + 8), and1 isBranch (n + 8) (n + 9),
  -- loads: not 3, 6 or 7
  or1 (insn + 12) (insn + 14) (n + 10), and1 (insn + 13) (n + 10) (n + 11),
  not1 (n + 11) (n + 12), and1 isLoad (n + 12) (n + 13),
  -- stores: 0, 1 or 2
  and1 (insn + 12) (insn + 13) (n + 14), or1 (n + 14) (insn + 14) (n + 15),
  not1 (n + 15) (n + 16), and1 isStore (n + 16) (n + 17),
  -- arithmetic with an immediate: shifts have a `funct7`
  and1 (n + 1) (n + 3) (n + 18), or1 (n + 18) n (n + 19), or1 (n + 3) (n + 4) (n + 20),
  not1 (n + 20) (n + 21), or1 (n + 21) (n + 19) (n + 22), and1 isImm (n + 22) (n + 23),
  -- arithmetic on registers: `sub` and `sra` have 0x20
  or1 (n + 2) (n + 3) (n + 24), and1 (n + 1) (n + 24) (n + 25), or1 (n + 25) n (n + 26),
  and1 isReg (n + 26) (n + 27),
  or1 isLui isAuipc (n + 28), or1 (n + 28) isJal (n + 29), or1 (n + 29) (n + 6) (n + 30),
  or1 (n + 30) (n + 9) (n + 31), or1 (n + 31) (n + 23) (n + 32), or1 (n + 32) (n + 27) isExec,
  or1 (n + 13) (n + 17) isMem]

/-! ## What they compute -/

variable {env : NetEnv}

/-- Part of an instruction. -/
theorem field {t i : Nat} (k n : Nat) (h : k + n ≤ 32 := by omega) : evalBitsW env t n (bus n (i + k)) =
    (evalBitsW env t 32 (bus 32 i)).extractLsb' k n := bus_part k h

/-- For `isExec` and `isMem`.  An illegal instruction is neither. -/
def kind : Option RV32IInsn → BitVec 1 × BitVec 1
  | none => (0#1, 0#1)
  | some (.load ..) | some (.store ..) => (0#1, 1#1)
  | some _ => (1#1, 0#1)

theorem decoder_eq (h : ∀ c ∈ decoder, cellValid env c) (t : Nat) :
    (evalBitsW env t 1 [.net isExec], evalBitsW env t 1 [.net isMem]) =
      kind (decodeRV32I (evalBitsW env t 32 (bus 32 insn))) := by
  gates [decoder, isOp, not1, and1, or1, constBits_eq] at h
  have f0 := bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) 0 (by omega)
  have f1 := bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) 1 (by omega)
  have f2 := bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) 2 (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at f0 f1 f2
  simp only [h, f0, f1, f2, field (i := insn) 0 7, field (i := insn) 12 3,
    field (i := insn) 25 7, decodeRV32I]
  clear h f0 f1 f2
  generalize evalBitsW env t 32 (bus 32 insn) = i
  generalize i.extractLsb' 0 7 = op, i.extractLsb' 12 3 = f3, i.extractLsb' 25 7 = f7
  simp only [beq_eq_decide]
  split
  case h_10 => simp_all [kind]
  all_goals
    rcases f3_cases f3 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> try rfl
  all_goals
    by_cases h : f7 = 0#7
    · subst h; rfl
    by_cases h' : f7 = 32#7
    · subst h'; rfl
    simp [h, h', kind]

/-! ## The fields of a legal instruction -/

abbrev opcode (i : Word) : BitVec 7 := i.extractLsb' 0 7
abbrev funct3 (i : Word) : BitVec 3 := i.extractLsb' 12 3
abbrev rdField (i : Word) : BitVec 5 := i.extractLsb' 7 5

/-- Bit 30 of the instruction. -/
abbrev altBit (i : Word) : BitVec 1 := .ofBool ((i.extractLsb' 25 7).getLsbD 5)

/-- The immediate of a shift is only the low bits of `immI`, but a shift looks at no others. -/
def Shape (i : Word) : RV32IInsn → Prop
  | .lui rd imm => opcode i = 0x37#7 ∧ rd = rdField i ∧ imm = immU i
  | .auipc rd imm => opcode i = 0x17#7 ∧ rd = rdField i ∧ imm = immU i
  | .jal rd imm => opcode i = 0x6F#7 ∧ rd = rdField i ∧ imm = immJ i
  | .jalr rd _ imm => opcode i = 0x67#7 ∧ rd = rdField i ∧ imm = immI i
  | .branch op _ _ imm => opcode i = 0x63#7 ∧ op = branchOp (funct3 i) ∧ imm = immB i ∧
      funct3 i ≠ 2#3 ∧ funct3 i ≠ 3#3
  | .load op rd _ imm => opcode i = 0x03#7 ∧ rd = rdField i ∧ imm = immI i ∧ loadF3 op = funct3 i
  | .store op _ _ imm => opcode i = 0x23#7 ∧ imm = immS i ∧ storeF3 op = funct3 i
  | .opImm op rd _ imm => opcode i = 0x13#7 ∧ rd = rdField i ∧
      op = aluOp (funct3 i) (altBit i &&& .ofBool ((funct3 i).getLsbD 0)) ∧
      ∀ v, execAluOp op v imm = execAluOp op v (immI i)
  | .opReg op rd _ _ => opcode i = 0x33#7 ∧ rd = rdField i ∧ op = aluOp (funct3 i) (altBit i)

theorem shift_imm {i : Word} : ((i.extractLsb' 20 5).zeroExtend 32).extractLsb' 0 5 =
    (immI i).extractLsb' 0 5 := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [immI, BitVec.getLsbD_signExtend]
  grind

theorem shape {i dec} (h : decodeRV32I i = some dec) : Shape i dec := by
  revert h
  fun_cases decodeRV32I i
  all_goals (intro h; cases h)
  all_goals
    simp +zetaDelta only [beq_iff_eq] at *
    simp only [Shape, opcode, funct3, rdField, altBit, aluOp, branchOp, loadF3, storeF3, execAluOp,
      shift_imm, *]
    try simp

end Graphiti.AtomicActions.Rv32.Datapath

#print axioms Graphiti.AtomicActions.Rv32.Datapath.decoder_eq
#print axioms Graphiti.AtomicActions.Rv32.Datapath.shape
