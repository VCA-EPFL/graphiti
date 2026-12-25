/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Micro
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Board
import Graphiti.Projects.AtomicActions.Examples.Rv32.Datapath

/-!
# The decode stage

From an instruction, its address and the two words read, the bits that go into the queue `d`
(`decode_eq`).  Net `use1` or `use2` is 0 if the instruction does not depend on that word
(`enough`).

The operands are chosen by a few bits of the opcode, not by the kind of the instruction: the
words come late in the cycle.
-/

namespace Graphiti.AtomicActions.Rv32.Decode

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath hiding cells n next value rd loads

/-! ## The nets -/

/-- Inner nets. -/
def m := 5100

/-- What goes into `d`: the operands, `pc4` and `funct3`, and some of the control bits. -/
def out := 8500
def use1 := m + 17
def use2 := m + 19
def dst := 7460

/-- What goes into `d`, in the order of `microOf`. -/
def bits : List Bit := bus 134 out ++ [.net isJalr, .net isJal, .net isBranch, .net isMem,
  .net isStore, .net (m + 16)]

/-! ## The gates -/

/-- The first operand: the word read, the address of the instruction, or 0 for `lui`. -/
def first : List Cell := [
  not1 (insn + 6) (m + 1), and1 (insn + 2) (m + 1) (m + 2), or1 (insn + 3) (m + 2) (m + 3),
  and1 (insn + 5) (m + 1) (m + 4), not1 (m + 3) use1,
  ⟨"pc_or_0", .mux 32 (bus 32 pc) (constBits 32 0) [.net (m + 4)] (bus 32 (m + 100))⟩,
  ⟨"operand1", .mux 32 (bus 32 v1) (bus 32 (m + 100)) [.net (m + 3)] (bus 32 out)⟩]

/-- The second one: the word read, an immediate, or 4. -/
def second : List Cell := [
  ⟨"imm_or_4", .mux 32 (immIBits insn) (constBits 32 4) [.net (insn + 3)] (bus 32 (m + 140))⟩,
  ⟨"imm_upper", .mux 32 (immUBits insn) (bus 32 (m + 140)) [.net (insn + 6)] (bus 32 (m + 180))⟩,
  not1 (insn + 4) (m + 5), and1 (insn + 5) (m + 5) (m + 6),
  ⟨"imm_store", .mux 32 (immIBits insn) (immSBits insn) [.net (m + 6)] (bus 32 (m + 220))⟩,
  ⟨"reads2", .mux 1 [.net (insn + 6)] [.net (insn + 5)] [.net (insn + 4)] [.net (m + 7)]⟩,
  ⟨"imm_or_reg", .mux 32 (bus 32 (m + 220)) (bus 32 v2) [.net (m + 7)] (bus 32 (m + 260))⟩,
  ⟨"operand2", .mux 32 (bus 32 (m + 260)) (bus 32 (m + 180)) [.net (insn + 2)] (bus 32 (out + 32))⟩,
  or1 isBranch isStore (m + 18), or1 (m + 18) isReg use2]

/-- The target of a jump, or `pc + 4` for `jalr`; the data to store. -/
def third : List Cell := [
  ⟨"pc4", .binary .add false false 32 32 32 (bus 32 pc) (constBits 32 4) (bus 32 (out + 96))⟩,
  ⟨"disp_branch", .mux 32 (immBBits insn) (constBits 32 4) [.net (insn + 2)] (bus 32 (m + 300))⟩,
  ⟨"disp", .mux 32 (bus 32 (m + 300)) (immJBits insn) [.net (insn + 3)] (bus 32 (m + 340))⟩,
  ⟨"target", .binary .add false false 32 32 32 (bus 32 pc) (bus 32 (m + 340)) (bus 32 (m + 380))⟩,
  ⟨"operand3", .mux 32 (bus 32 v2) (bus 32 (m + 380)) [.net (insn + 6)] (bus 32 (out + 64))⟩]

/-- `funct3` is 0 (an addition) for the instructions that have none.  The adder subtracts for
`sub`, and to compare. -/
def control : List Cell := [
  or1 isImm isReg m, or1 m isBranch (m + 8), or1 (m + 8) isMem (m + 9),
  ⟨"funct3", .mux 3 (constBits 3 0) (bus 3 (insn + 12)) [.net (m + 9)] (bus 3 (out + 128))⟩,
  not1 (insn + 14) (m + 10), and1 (m + 10) (insn + 13) (m + 11), and1 isReg (insn + 30) (m + 12),
  or1 (m + 11) (m + 12) (m + 13), and1 m (m + 13) (m + 14), or1 isBranch (m + 14) (out + 131),
  ⟨"unsigned", .mux 1 [.net (insn + 12)] [.net (insn + 13)] [.net (insn + 14)] [.net (out + 132)]⟩,
  or1 isReg (insn + 12) (m + 15), and1 (insn + 30) (m + 15) (out + 133),
  or1 isExec isMem (m + 16),
  -- the register to write: `x0` for a branch or a store
  ⟨"no_rd", .binary .eq false false 6 6 1 (bus 6 insn) (constBits 6 0x23) [.net (m + 20)]⟩,
  ⟨"dst", .mux 5 (bus 5 (insn + 7)) (constBits 5 0) [.net (m + 20)] (bus 5 dst)⟩]

def cells : List Cell := decoder ++ first ++ second ++ third ++ control

/-! ## What they compute -/

variable {env : NetEnv} (h : ∀ c ∈ cells, cellValid env c) (t : Nat)
include h

/-- One bit of the instruction. -/
abbrev bitAt (env : NetEnv) (t k : Nat) : Bool := (evalBitsW env t 32 (bus 32 insn)).getLsbD k

theorem first_eq : let net := fun w l => evalBitsW env t w l
    net 32 (bus 32 out) = (if bitAt env t 3 || bitAt env t 2 && !bitAt env t 6 then
      if bitAt env t 5 && !bitAt env t 6 then 0#32 else net 32 (bus 32 pc) else net 32 (bus 32 v1)) ∧
    net 1 [.net use1] = .ofBool !(bitAt env t 3 || bitAt env t 2 && !bitAt env t 6) := by
  have h : ∀ c ∈ first, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates [first, not1, and1, or1, constBits_eq] at h
  have b := fun k (hk : k < 32) => bus_bit (env := env) (t := t) (w := 32) (lo := insn) k hk
  simp only [h, b 2 (by decide), b 3 (by decide), b 5 (by decide), b 6 (by decide),
    BitVec.not_ofBool, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, ofBool_eq_one, and_self]

theorem second_eq : let net := fun w l => evalBitsW env t w l
    let i := net 32 (bus 32 insn)
    net 32 (bus 32 (out + 32)) = (if bitAt env t 2 then
      if bitAt env t 6 then if bitAt env t 3 then 4#32 else immI i else immU i
      else if (if bitAt env t 4 then bitAt env t 5 else bitAt env t 6) then net 32 (bus 32 v2)
      else if bitAt env t 5 && !bitAt env t 4 then immS i else immI i) ∧
    net 1 [.net use2] = net 1 [.net isBranch] ||| net 1 [.net isStore] ||| net 1 [.net isReg] := by
  have h : ∀ c ∈ second, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates [second, not1, and1, or1, constBits_eq, immI_eq, immU_eq, immS_eq] at h
  have b := fun k (hk : k < 32) => bus_bit (env := env) (t := t) (w := 32) (lo := insn) k hk
  have ite : ∀ (p : Prop) [Decidable p] (x y : Bool), (if p then BitVec.ofBool x else .ofBool y) =
    .ofBool (if p then x else y) := by intros; split <;> rfl
  simp only [h, b 2 (by decide), b 3 (by decide), b 4 (by decide), b 5 (by decide), b 6 (by decide),
    BitVec.not_ofBool, BitVec.ofBool_and_ofBool, ite, ofBool_eq_one, and_self]

theorem third_eq : let net := fun w l => evalBitsW env t w l
    let i := net 32 (bus 32 insn)
    net 32 (bus 32 (out + 96)) = net 32 (bus 32 pc) + 4#32 ∧
    net 32 (bus 32 (out + 64)) = if bitAt env t 6 then net 32 (bus 32 pc) +
      (if bitAt env t 3 then immJ i else if bitAt env t 2 then 4#32 else immB i)
      else net 32 (bus 32 v2) := by
  have h : ∀ c ∈ third, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates [third, constBits_eq, immB_eq, immJ_eq] at h
  have b := fun k (hk : k < 32) => bus_bit (env := env) (t := t) (w := 32) (lo := insn) k hk
  simp only [h, b 2 (by decide), b 3 (by decide), b 6 (by decide), ofBool_eq_one, and_self]

theorem control_eq : let net := fun w l => evalBitsW env t w l
    let i := net 32 (bus 32 insn)
    let arith := net 1 [.net isImm] ||| net 1 [.net isReg]
    net 3 (bus 3 (out + 128)) = (if arith ||| net 1 [.net isBranch] ||| net 1 [.net isMem] = 1#1 then
      funct3 i else 0#3) ∧
    net 1 [.net (out + 131)] = net 1 [.net isBranch] ||| arith &&&
      (.ofBool (!(funct3 i).getLsbD 2 && (funct3 i).getLsbD 1) ||| net 1 [.net isReg] &&& altBit i) ∧
    net 1 [.net (out + 132)] = Alu.unsigned (funct3 i) ∧
    net 1 [.net (out + 133)] = altBit i &&& (net 1 [.net isReg] ||| .ofBool ((funct3 i).getLsbD 0)) ∧
    net 1 [.net (m + 16)] = net 1 [.net isExec] ||| net 1 [.net isMem] ∧
    net 5 (bus 5 dst) = Rv32.rd i := by
  have h : ∀ c ∈ control, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates [control, not1, and1, or1, constBits_eq] at h
  have f := field (env := env) (t := t) (i := insn) 12 3
  have b := fun k (hk : k < 3) => bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) k hk
  have b₃ := bus_bit (env := env) (t := t) (w := 7) (lo := insn + 25) 5 (by omega)
  rw [field (i := insn) 25 7] at b₃
  rw [f] at b
  have b₀ := b 0 (by decide)
  have b₁ := b 1 (by decide)
  have b₂ := b 2 (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at b₀ b₁ b₂ b₃
  have op := field (env := env) (t := t) (i := insn) 0 6
  rw [Nat.add_zero] at op
  simp only [h, f, b₀, b₁, b₂, b₃, op, field (i := insn) 7 5, true_and]
  refine ⟨?_, ?_, ?_⟩
  · simp only [BitVec.not_ofBool, BitVec.ofBool_and_ofBool, altBit]
  · simp only [Alu.unsigned, ofBool_eq_one]
    split <;> rfl
  · simp only [Rv32.rd, ofBool_eq_one]
    grind

omit h in
theorem bits_eq : microOf (evalBitsW env t 140 bits) =
    let net := fun w l => evalBitsW env t w l
    ⟨net 32 (bus 32 out), net 32 (bus 32 (out + 32)), net 32 (bus 32 (out + 64)),
      net 32 (bus 32 (out + 96)), net 3 (bus 3 (out + 128)), net 1 [.net (out + 131)],
      net 1 [.net (out + 132)], net 1 [.net (out + 133)], net 1 [.net isJalr], net 1 [.net isJal],
      net 1 [.net isBranch], net 1 [.net isMem], net 1 [.net isStore], net 1 [.net (m + 16)]⟩ := by
  simp only [microOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- **What goes into `d` is what the instruction does.** -/
theorem decode_eq : let net := fun w l => evalBitsW env t w l
    (microOf (net 140 bits)).token =
      does (net 32 (bus 32 pc)) (net 32 (bus 32 v1)) (net 32 (bus 32 v2)) (net 32 (bus 32 insn)) := by
  have hd : ∀ c ∈ decoder, cellValid env c := fun c hc => h c (by simp [cells, hc])
  have hk := decoder_eq hd t
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := kinds hd t
  obtain ⟨a, -⟩ := first_eq h t
  obtain ⟨b, -⟩ := second_eq h t
  obtain ⟨p, c⟩ := third_eq h t
  obtain ⟨f, mi, un, al, le, -⟩ := control_eq h t
  dsimp only at *
  rw [bits_eq]
  dsimp only
  rw [a, b, c, p, f, mi, un, al, le]
  have low : ∀ k < 7, bitAt env t k = (opcode (evalBitsW env t 32 (bus 32 insn))).getLsbD k := by
    intro k hk
    simp [hk]
  simp only [low 2 (by decide), low 3 (by decide), low 4 (by decide), low 5 (by decide),
    low 6 (by decide), k₃, k₄, k₅, k₆, k₇, k₈]
  clear low a b c p f mi un al le k₁ k₂ k₃ k₄ k₅ k₆ k₇ k₈ hd h
  generalize evalBitsW env t 32 (bus 32 insn) = i at *
  generalize evalBitsW env t 32 (bus 32 pc) = pc at *
  generalize evalBitsW env t 32 (bus 32 v1) = v₁ at *
  generalize evalBitsW env t 32 (bus 32 v2) = v₂ at *
  generalize evalBitsW env t 1 [.net isExec] = ex at *
  generalize evalBitsW env t 1 [.net isMem] = me at *
  cases hdec : decodeRV32I i with
  | none =>
    simp only [hdec, kind, Prod.mk.injEq] at hk
    simp [does, hdec, Micro.token, hk]
  | some dec =>
    have sh := shape hdec
    simp only [does, hdec, Option.map_some]
    cases dec <;> simp only [hdec, kind, Prod.mk.injEq] at hk <;> simp only [Datapath.Shape] at sh <;>
      obtain ⟨rfl, rfl⟩ := hk <;> 
      simp [sh, act, Act.op]
    case lui => simp [Micro.token_add]
    case auipc => simp [Micro.token_add]
    case jal => simp [Micro.token_jump]
    case jalr => simp [Micro.token_jalr]
    case branch => simp [Micro.token_branch sh.2.2.2.1 sh.2.2.2.2]
    case load => simp [Micro.token_mem]
    case store => simp [Micro.token_mem]
    -- arithmetic
    all_goals
      have bits : i[12] = (funct3 i).getLsbD 0 ∧ i[13] = (funct3 i).getLsbD 1 ∧
        i[14] = (funct3 i).getLsbD 2 ∧ altBit i = .ofBool i[30] := by simp [altBit]
    case opImm op _ _ imm =>
      obtain ⟨-, -, rfl, same⟩ := sh
      simp only [bits, BitVec.ofBool_and_ofBool] at same ⊢
      rw [same, Micro.token_alu ?_ ?_ rfl] <;> clear same <;> generalize funct3 i = f <;>
        generalize i[30] = s <;> revert f s <;> decide
    case opReg =>
      simp only [bits]
      rw [Micro.token_alu ?_ ?_ rfl] <;> generalize funct3 i = f <;> generalize i[30] = s <;>
        revert f s <;> decide

/-- The other instructions do not depend on the words that are not asked for. -/
theorem enough : let net := fun w l => evalBitsW env t w l
    Pipeline.Enough (net 32 (bus 32 insn)) (Board.opt (net 1 [.net use1]) (net 5 (bus 5 (insn + 15))),
      Board.opt (net 1 [.net use2]) (net 5 (bus 5 (insn + 20))), net 5 (bus 5 dst)) := by
  have hd : ∀ c ∈ decoder, cellValid env c := fun c hc => h c (by simp [cells, hc])
  obtain ⟨-, -, -, -, k₅, k₆, -, k₈⟩ := kinds hd t
  obtain ⟨-, u₁⟩ := first_eq h t
  obtain ⟨-, u₂⟩ := second_eq h t
  obtain ⟨-, -, -, -, -, d⟩ := control_eq h t
  dsimp only at *
  have low : ∀ k < 7, bitAt env t k = (opcode (evalBitsW env t 32 (bus 32 insn))).getLsbD k := by
    intro k hk
    simp [hk]
  rw [u₁, u₂, d, k₅, k₆, k₈, low 2 (by decide), low 3 (by decide), low 6 (by decide), field 15 5, field 20 5]
  clear low d u₁ u₂ k₅ k₆ k₈ hd h
  generalize evalBitsW env t 32 (bus 32 insn) = i at *
  refine ⟨?_, ?_, rfl⟩ <;> dsimp only <;> cases hdec : decodeRV32I i with
  | none => simp [does, hdec]
  | some dec =>
    have sh := shape hdec
    cases dec <;> simp only [Datapath.Shape] at sh <;>
      simp [does, hdec, sh, act, Act.op, Board.opt, rs1, rs2, clean, memReq]

end Graphiti.AtomicActions.Rv32.Decode

#print axioms Graphiti.AtomicActions.Rv32.Decode.enough
#print axioms Graphiti.AtomicActions.Rv32.Decode.decode_eq
