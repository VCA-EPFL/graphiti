/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.GeneralizedRV32ISpec
import Mathlib.Tactic.IntervalCases

/-!
# What an RV32I instruction does, as a function

The spec, `multicycleRV32I`, gives the meaning of an instruction on the whole register
file.  A processor reads two registers, computes, and writes one.  `act` is that
computation: from the program counter and the two words read, either a register to write and
the next program counter, or a request to the data memory and what to do with the answer.

`execNonMem_eq`, `store_data`, `mem_spec` and `value_eq` say that this is the spec.

Two conventions remove special cases:
- every instruction reads the two registers named in its bits, used or not;
- every instruction writes a register: a branch and a store write `x0`, which does nothing.
-/

namespace Graphiti.AtomicActions.Rv32

open Graphiti.RTLIL.GeneralizedRV32ISpec

abbrev Word := BitVec 32
abbrev Regs := Fin 32 → Word

def rs1 (insn : Word) : BitVec 5 := insn.extractLsb' 15 5
def rs2 (insn : Word) : BitVec 5 := insn.extractLsb' 20 5

/-- What is left to do when the memory answers: the program counter after this
instruction, the register to write, and which bytes of the answer to take. -/
structure Pend where
  next : Word
  rd : BitVec 5
  funct3 : BitVec 3
  off : BitVec 2

inductive Act where
  | write (next : Word) (rd : BitVec 5) (v : Word)
  | mem (q : DMemReq) (p : Pend)

def loadF3 : LoadOp → BitVec 3
  | .lb => 0#3 | .lh => 1#3 | .lw => 2#3 | .lbu => 4#3 | .lhu => 5#3

def storeF3 : StoreOp → BitVec 3
  | .sb => 0#3 | .sh => 1#3 | .sw => 2#3

/-! The next three look at `funct3`: the low bits are the size, bit 2 is "unsigned". -/

/-- How far the bytes are from the bottom of the word. -/
def shift (f3 : BitVec 3) (off : BitVec 2) : BitVec 5 :=
  if f3.getLsbD 1 then 0#5 else off ++ 0#3

def lanes (f3 : BitVec 3) (off : BitVec 2) : BitVec 4 :=
  if f3.getLsbD 1 then 0xF#4 else (if f3.getLsbD 0 then 0x3#4 else 0x1#4) <<< off.toNat

/-- The value that a load takes from the word `w`.  The size is extended with a copy of its
top bit, or with 0 if the load is unsigned. -/
def Pend.value (p : Pend) (w : Word) : Word :=
  let x := w >>> (shift p.funct3 p.off).toNat
  let top := fun s : Bool => !p.funct3.getLsbD 2 && s
  if p.funct3.getLsbD 1 then w
  else if p.funct3.getLsbD 0 then ((x.setWidth 16).cons (top (x.getLsbD 15))).signExtend 32
  else ((x.setWidth 8).cons (top (x.getLsbD 7))).signExtend 32

/-- A request of size `f3`.  The data is only meant for the bytes in `sel`. -/
def memReq (f3 : BitVec 3) (we : Bool) (addr v2 : Word) : DMemReq where
  addr := wordAlign addr
  wdata := v2 <<< (shift f3 (addr.extractLsb' 0 2)).toNat
  sel := lanes f3 (addr.extractLsb' 0 2)
  we := we

/-- What an instruction does, at `pc`, with the two words `v1` and `v2` read. -/
def act (pc v1 v2 : Word) : RV32IInsn → Act
  | .lui rd imm => .write (pc + 4#32) rd imm
  | .auipc rd imm => .write (pc + 4#32) rd (pc + imm)
  | .jal rd imm => .write (pc + imm) rd (pc + 4#32)
  | .jalr rd _ imm => .write ((v1 + imm) &&& 0xFFFFFFFE#32) rd (pc + 4#32)
  | .branch op _ _ imm => .write (if execBranch op v1 v2 then pc + imm else pc + 4#32) 0#5 0#32
  | .opImm op rd _ imm => .write (pc + 4#32) rd (execAluOp op v1 imm)
  | .opReg op rd _ _ => .write (pc + 4#32) rd (execAluOp op v1 v2)
  | .load op rd _ imm => .mem (memReq (loadF3 op) false (v1 + imm) v2)
      ⟨pc + 4#32, rd, loadF3 op, (v1 + imm).extractLsb' 0 2⟩
  | .store op _ _ imm => .mem (memReq (storeF3 op) true (v1 + imm) v2)
      ⟨pc + 4#32, 0#5, storeF3 op, (v1 + imm).extractLsb' 0 2⟩

/-! ## It is the spec -/

/-- The registers that an instruction reads are those named in its bits. -/
def Reads (insn : Word) : RV32IInsn → Prop
  | .jalr _ r _ | .load _ _ r _ | .opImm _ _ r _ => r = rs1 insn
  | .branch _ r r' _ | .store _ r r' _ | .opReg _ _ r r' => r = rs1 insn ∧ r' = rs2 insn
  | _ => True

theorem reads {insn dec} (h : decodeRV32I insn = some dec) : Reads insn dec := by
  revert h
  fun_cases decodeRV32I insn <;> simp_all [Reads] <;> grind [Reads, rs1, rs2]

theorem execNonMem_eq {st insn dec} (h : decodeRV32I insn = some dec) : execNonMem st dec =
    match act st.pc (readReg st.regs (rs1 insn)) (readReg st.regs (rs2 insn)) dec with
    | .write next rd v => some ⟨next, writeReg st.regs rd v⟩
    | .mem _ _ => none := by
  have := reads h
  cases dec <;> simp_all [Reads, act, execNonMem]

theorem offs (o : BitVec 2) : o = 0#2 ∨ o = 1#2 ∨ o = 2#2 ∨ o = 3#2 := by revert o; decide

theorem maskBytes_bit {w sel i} (hi : i < 32) :
    (maskBytes w sel).getLsbD i = (w.getLsbD i && sel.getLsbD (i / 8)) := by
  refine (BitVec.getLsbD_append (n := 24) (m := 8)).trans ?_
  rw [show ∀ a b c : BitVec 8, (a ++ b ++ c : BitVec 24).getLsbD (i - 8) = if i - 8 < 8 then
      c.getLsbD (i - 8) else if i - 16 < 8 then b.getLsbD (i - 16) else a.getLsbD (i - 24) by
    intro a b c
    refine (BitVec.getLsbD_append (n := 16) (m := 8)).trans ?_
    rw [show (a ++ b : BitVec 16).getLsbD (i - 8 - 8) = _ from
      BitVec.getLsbD_append (n := 8) (m := 8)]
    simp [Nat.sub_sub]]
  have : i / 8 = 0 ∧ i < 8 ∨ i / 8 = 1 ∧ 8 ≤ i ∧ i < 16 ∨ i / 8 = 2 ∧ 16 ≤ i ∧ i < 24 ∨
    i / 8 = 3 ∧ 24 ≤ i := by omega
  rcases this with ⟨h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _⟩ <;> rw [h] <;> grind

theorem store_data {op a v} : maskBytes (memReq (storeF3 op) true a v).wdata
    (memReq (storeF3 op) true a v).sel = (storeFormat op a v).1 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [maskBytes_bit hi]
  rcases offs (a.extractLsb' 0 2) with h | h | h | h <;> cases op <;>
    simp only [memReq, storeF3, storeFormat, shift, lanes, h] <;> interval_cases i <;> simp

theorem value_eq {op a next rd w} :
    (Pend.mk next rd (loadF3 op) (a.extractLsb' 0 2)).value w = loadExtract op a w := by
  rcases offs (a.extractLsb' 0 2) with h | h | h | h <;> cases op <;>
    simp [Pend.value, loadF3, loadExtract, shift, h] <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp [BitVec.getLsbD_signExtend, BitVec.getLsbD_cons]
     grind)

/-- A load or a store sends a request that the spec allows, and then the spec waits for an
answer `w`, to do what `Pend` says. -/
theorem mem_spec {pc regs insn dec q p} (h : decodeRV32I insn = some dec)
    (ha : act pc (readReg regs (rs1 insn)) (readReg regs (rs2 insn)) dec = .mem q p) :
    ∃ s, multicycleDbusReq ⟨⟨pc, regs⟩, .exec insn⟩ q s ∧
      ∀ w, multicycleDbusResp s w ⟨⟨p.next, writeReg regs p.rd (p.value w)⟩, .fetch⟩ := by
  have hr := reads h
  cases dec <;> simp only [act, reduceCtorEq, Act.mem.injEq] at ha <;> obtain ⟨rfl, rfl⟩ := ha <;>
    simp only [Reads] at hr
  · rename_i op rd r imm
    subst hr
    refine ⟨_, ⟨insn, rfl, .inl ⟨op, rd, _, imm, h, rfl, ?_, rfl, rfl⟩⟩, fun w => .inl ⟨_, _, _, rfl, ?_⟩⟩
    · cases op <;> rfl
    · simp [value_eq]
  · rename_i op r r' imm
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨_, ⟨insn, rfl, .inr ⟨op, _, _, imm, h, rfl, store_data, ?_, rfl, rfl⟩⟩, fun w => .inr ⟨rfl, ?_⟩⟩
    · cases op <;> rfl
    · simp

end Graphiti.AtomicActions.Rv32
