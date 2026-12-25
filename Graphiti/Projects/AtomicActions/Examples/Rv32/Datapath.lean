/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Decoder
import Graphiti.Projects.AtomicActions.Examples.Rv32.Core

/-!
# The datapath

Gates only, no registers and no rules.  From an instruction, its program counter and the two
words that it read:

- `exec_eq`: if `isExec` is 1, the instruction is legal, and the nets hold what it writes;
- `request_eq`: if `isMem` is 1, it is legal, and the nets hold the request to the memory;
- `live`: one of the two is 1 for every legal instruction.

And from an answer of the memory, `loaded_eq`: the value to write.

The adders and the ALU are shared.  The first adder computes the targets relative to the
program counter, the second one the addresses relative to a register.
-/

namespace Graphiti.AtomicActions.Rv32.Datapath

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-! ## Immediates are wires -/

def immIBits (i : Nat) : List Bit := bus 12 (i + 20) ++ List.replicate 20 (.net (i + 31))
def immSBits (i : Nat) : List Bit :=
  (bus 5 (i + 7) ++ bus 7 (i + 25)) ++ List.replicate 20 (.net (i + 31))
def immBBits (i : Nat) : List Bit :=
  (constBits 1 0 ++ (bus 4 (i + 8) ++ (bus 6 (i + 25) ++ (bus 1 (i + 7) ++ bus 1 (i + 31))))) ++
    List.replicate 19 (.net (i + 31))
def immUBits (i : Nat) : List Bit := constBits 12 0 ++ bus 20 (i + 12)
def immJBits (i : Nat) : List Bit :=
  (constBits 1 0 ++ (bus 10 (i + 21) ++ (bus 1 (i + 20) ++ (bus 8 (i + 12) ++ bus 1 (i + 31))))) ++
    List.replicate 11 (.net (i + 31))

section

variable {env : NetEnv} {t i : Nat}

theorem cat {m n lo : Nat} {l : List Bit} : evalBitsW env t (m + n) (bus n lo ++ l) =
    evalBitsW env t m l ++ evalBitsW env t n (bus n lo) := append_eq bus_length

theorem zeros {m n : Nat} {l : List Bit} : evalBitsW env t (m + n) (constBits n 0 ++ l) =
    evalBitsW env t m l ++ 0#n := by
  rw [append_eq (by simp [constBits]), constBits_eq]

theorem immI_eq : evalBitsW env t 32 (immIBits i) = immI (evalBitsW env t 32 (bus 32 i)) := by
  rw [immI, ← field 20 12]
  exact sign_eq rfl rfl (by omega)

theorem immS_eq : evalBitsW env t 32 (immSBits i) = immS (evalBitsW env t 32 (bus 32 i)) := by
  rw [immS, ← field 25 7, ← field 7 5, ← cat]
  exact sign_eq rfl rfl (by omega)

theorem immB_eq : evalBitsW env t 32 (immBBits i) = immB (evalBitsW env t 32 (bus 32 i)) := by
  rw [immB, ← field 31 1, ← field 7 1, ← field 25 6, ← field 8 4, ← cat, ← cat, ← cat, ← zeros]
  exact sign_eq rfl rfl (by omega)

theorem immU_eq : evalBitsW env t 32 (immUBits i) = immU (evalBitsW env t 32 (bus 32 i)) := by
  rw [immU, ← field 12 20, ← zeros]
  rfl

theorem immJ_eq : evalBitsW env t 32 (immJBits i) = immJ (evalBitsW env t 32 (bus 32 i)) := by
  rw [immJ, ← field 31 1, ← field 12 8, ← field 20 1, ← field 21 10, ← cat, ← cat, ← cat, ← zeros]
  exact sign_eq rfl rfl (by omega)

end

/-- The second operand of the ALU, and "subtract, or shift with the sign". -/
def operands : List Cell := [
  or1 isReg isBranch (n + 40),
  ⟨"operand", .mux 32 (immIBits insn) (bus 32 v2) [.net (n + 40)] (bus 32 (n + 100))⟩,
  or1 isReg (insn + 12) (n + 41), and1 (insn + 30) (n + 41) (n + 42)]

def results : List Cell := [
  -- targets relative to the program counter
  ⟨"pc4", .binary .add false false 32 32 32 (bus 32 pc) (constBits 32 4) (bus 32 pc4)⟩,
  ⟨"jump", .mux 32 (immBBits insn) (immJBits insn) [.net isJal] (bus 32 (n + 200))⟩,
  ⟨"offset", .mux 32 (bus 32 (n + 200)) (immUBits insn) [.net isAuipc] (bus 32 (n + 300))⟩,
  ⟨"target", .binary .add false false 32 32 32 (bus 32 pc) (bus 32 (n + 300)) (bus 32 (n + 400))⟩,
  -- addresses
  ⟨"displacement", .mux 32 (immIBits insn) (immSBits insn) [.net isStore] (bus 32 (n + 500))⟩,
  ⟨"addr", .binary .add false false 32 32 32 (bus 32 v1) (bus 32 (n + 500)) (bus 32 addr)⟩,
  -- the next program counter
  and1 isBranch (alu + 32) (n + 43), or1 (n + 43) isJal (n + 44),
  ⟨"relative", .mux 32 (bus 32 pc4) (bus 32 (n + 400)) [.net (n + 44)] (bus 32 (n + 600))⟩,
  ⟨"next", .mux 32 (bus 32 (n + 600)) (constBits 1 0 ++ bus 31 (addr + 1)) [.net isJalr]
    (bus 32 next)⟩,
  -- the register to write, and its value
  or1 isBranch isStore (n + 45), or1 isImm isReg (n + 46),
  ⟨"rd", .mux 5 (bus 5 (insn + 7)) (constBits 5 0) [.net (n + 45)] (bus 5 rd)⟩,
  ⟨"value1", .mux 32 (bus 32 pc4) (bus 32 (n + 400)) [.net isAuipc] (bus 32 (n + 700))⟩,
  ⟨"value2", .mux 32 (bus 32 (n + 700)) (immUBits insn) [.net isLui] (bus 32 (n + 800))⟩,
  ⟨"value", .mux 32 (bus 32 (n + 800)) (bus 32 alu) [.net (n + 46)] (bus 32 value)⟩]

/-- Net `size + 1`, bit 1 of `funct3`, means a word: no shift, and all bytes. -/
def shiftBits (off size z : Nat) : Cell :=
  ⟨s!"shift{z}", .mux 5 (constBits 3 0 ++ bus 2 off) (constBits 5 0) [.net (size + 1)] (bus 5 z)⟩

/-- The address of the request, a multiple of 4. -/
def reqAddr : List Bit := constBits 2 0 ++ bus 30 (addr + 2)

def requests : List Cell := [
  shiftBits addr (insn + 12) (n + 50),
  ⟨"req_data", .binary .shl false false 32 5 32 (bus 32 v2) (bus 5 (n + 50)) (bus 32 reqData)⟩,
  ⟨"bytes", .mux 4 (constBits 4 1) (constBits 4 3) [.net (insn + 12)] (bus 4 (n + 60))⟩,
  ⟨"lanes", .binary .shl false false 4 2 4 (bus 4 (n + 60)) (bus 2 addr) (bus 4 (n + 70))⟩,
  ⟨"req_sel", .mux 4 (bus 4 (n + 70)) (constBits 4 15) [.net (insn + 13)] (bus 4 reqSel)⟩]

/-- From the answer of a load. -/
def loads : List Cell := [
  shiftBits (todo + 40) (todo + 37) (n + 80),
  ⟨"moved", .binary .shr false false 32 5 32 (bus 32 answer) (bus 5 (n + 80)) (bus 32 (n + 900))⟩,
  not1 (todo + 39) (n + 90), and1 (n + 907) (n + 90) (n + 91), and1 (n + 915) (n + 90) (n + 92),
  ⟨"part", .mux 32 (bus 8 (n + 900) ++ List.replicate 24 (.net (n + 91)))
    (bus 16 (n + 900) ++ List.replicate 16 (.net (n + 92))) [.net (todo + 37)] (bus 32 (n + 1000))⟩,
  ⟨"load_value", .mux 32 (bus 32 (n + 1000)) (bus 32 answer) [.net (todo + 38)] (bus 32 loaded)⟩]

def cells : List Cell :=
  decoder ++ operands ++ Alu.cells (insn + 12) (.net (n + 42)) v1 (n + 100) alu ++
    results ++ requests ++ loads

/-! ## What they compute -/

variable {env : NetEnv}

/-! Wires as arithmetic. -/

theorem even_eq {i t : Nat} : evalBitsW env t 32 (constBits 1 0 ++ bus 31 (i + 1)) =
    evalBitsW env t 32 (bus 32 i) &&& 0xFFFFFFFE#32 := by
  refine zeros.trans ?_
  rw [field 1 31]
  generalize evalBitsW env t 32 (bus 32 i) = x
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  interval_cases k <;> simp

theorem align_eq {i t : Nat} : evalBitsW env t 32 (constBits 2 0 ++ bus 30 (i + 2)) =
    wordAlign (evalBitsW env t 32 (bus 32 i)) := by
  refine zeros.trans ?_
  rw [field 2 30, wordAlign]
  generalize evalBitsW env t 32 (bus 32 i) = x
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  interval_cases k <;> simp

theorem reqAddr_eq {t : Nat} :
    evalBitsW env t 32 reqAddr = wordAlign (evalBitsW env t 32 (bus 32 addr)) := align_eq

theorem shift_eq {t off size z : Nat} (h : cellValid env (shiftBits off size z)) :
    evalBitsW env t 5 (bus 5 z) =
      shift (evalBitsW env t 3 (bus 3 size)) (evalBitsW env t 2 (bus 2 off)) := by
  have h := h t
  have hz := zeros (env := env) (t := t) (m := 2) (n := 3) (l := bus 2 off)
  simp only [gate_mux, constBits_eq, bus_bit (w := 3) (lo := size) 1 (by omega), ofBool_eq_one] at h
  rw [h, shift, ← hz]

/-- The kinds, from the opcode. -/
theorem kinds (h : ∀ c ∈ decoder, cellValid env c) (t : Nat) :
    let net := fun k => evalBitsW env t 1 [.net k]
    let op := opcode (evalBitsW env t 32 (bus 32 insn))
    net isLui = .ofBool (op == 0x37#7) ∧ net isAuipc = .ofBool (op == 0x17#7) ∧
    net isJal = .ofBool (op == 0x6F#7) ∧ net isJalr = .ofBool (op == 0x67#7) ∧
    net isBranch = .ofBool (op == 0x63#7) ∧ net isStore = .ofBool (op == 0x23#7) ∧
    net isImm = .ofBool (op == 0x13#7) ∧ net isReg = .ofBool (op == 0x33#7) := by
  gates [decoder, isOp, not1, and1, or1, constBits_eq, field (i := insn) 0 7] at h
  simp only [h]
  trivial

/-- For a legal instruction, one of `isExec` and `isMem` is 1, and the nets hold what
`act` says. -/
theorem cells_eq (h : ∀ c ∈ cells, cellValid env c) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    let i := net 32 (bus 32 insn)
    ∀ dec, decodeRV32I i = some dec →
      match act (net 32 (bus 32 pc)) (net 32 (bus 32 v1)) (net 32 (bus 32 v2)) dec with
      | .write next' r v => net 1 [.net isExec] = 1#1 ∧ net 1 [.net isMem] = 0#1 ∧
          net 32 (bus 32 next) = next' ∧ Writes r v (net 5 (bus 5 rd), net 32 (bus 32 value))
      | .mem q p => net 1 [.net isExec] = 0#1 ∧ net 1 [.net isMem] = 1#1 ∧
          q = ⟨net 32 reqAddr, net 32 (bus 32 reqData), net 4 (bus 4 reqSel),
            net 1 [.net isStore] = 1#1⟩ ∧
          p = ⟨net 32 (bus 32 pc4), net 5 (bus 5 rd), funct3 i, net 2 (bus 2 addr)⟩ ∧
          net 32 (bus 32 next) = net 32 (bus 32 pc4) := by
  simp only [cells, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨hd, ho⟩, ha⟩, hr⟩, hq⟩, -⟩ := h
  have hk := decoder_eq hd t
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := kinds hd t
  obtain ⟨a₁, a₂⟩ := Alu.cells_eq ha t
  rw [requests, List.forall_mem_cons] at hq
  have s₁ := shift_eq (t := t) hq.1
  replace hq := hq.2
  gates [operands, results, or1, and1, constBits_eq, immI_eq, immS_eq, immB_eq, immU_eq,
    immJ_eq, even_eq] at ho hr hq
  have f := field (env := env) (t := t) (i := insn) 12 3
  have r := field (env := env) (t := t) (i := insn) 7 5
  have b₀ := bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) 0 (by omega)
  have b₁ := bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) 1 (by omega)
  have b₃ := bus_bit (env := env) (t := t) (w := 7) (lo := insn + 25) 5 (by omega)
  rw [field (i := insn) 25 7] at b₃
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero, f] at b₀ b₁ b₃ a₁ a₂ s₁
  intro net i dec hdec
  have sh := shape hdec
  rw [hdec] at hk
  have o := field (env := env) (t := t) (i := addr) 0 2
  rw [Nat.add_zero] at o
  cases dec <;> simp only [Shape, kind, Prod.mk.injEq] at sh hk
  case' opImm => obtain ⟨op, rd, rfl, imm⟩ := sh; have sh := And.intro op rd; simp only [act, net, i, imm]
  all_goals
    simp [act, Writes, memReq, lanes, funct3, altBit, net, i, hk, sh, hr, hq, ho, a₁, a₂, b₀, b₁, b₃,
      s₁, k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, r, o, reqAddr_eq, ofBool_eq_one]

section Rules

variable (h : ∀ c ∈ cells, cellValid env c) {t : Nat}
include h

/-- The instruction with its program counter, and the registers that it reads. -/
abbrev fetched (env : NetEnv) (t : Nat) : Fetched :=
  (evalBitsW env t 32 (bus 32 pc), evalBitsW env t 32 (bus 32 insn))

abbrev operandsAt (env : NetEnv) (t : Nat) : Ops :=
  ((evalBitsW env t 5 (bus 5 (insn + 15)), evalBitsW env t 5 (bus 5 (insn + 20))),
    evalBitsW env t 32 (bus 32 v1), evalBitsW env t 32 (bus 32 v2))

/-- What the rule `exec` needs. -/
theorem execs (on : evalBitsW env t 1 [.net isExec] = 1#1) :
    Execs (fetched env t) (operandsAt env t) ((evalBitsW env t 5 (bus 5 rd),
      evalBitsW env t 32 (bus 32 value)), evalBitsW env t 32 (bus 32 next)) := by
  have k := decoder_eq (fun c hc => h c (by simp [cells, hc])) t
  cases hd : decodeRV32I (evalBitsW env t 32 (bus 32 insn)) with
  | none => simp [hd, kind, on] at k
  | some dec =>
    have := cells_eq h t dec hd
    dsimp only at this
    split at this
    · rename_i nx r v ha
      exact ⟨r, v, ⟨by simp [field, rs1, rs2], dec, hd, by simp [ha, this]⟩, this.2.2.2⟩
    · simp [on] at this

/-- What the rule `request` needs. -/
theorem asks (on : evalBitsW env t 1 [.net isMem] = 1#1) :
    Requests (fetched env t) (operandsAt env t)
      (⟨evalBitsW env t 32 reqAddr, evalBitsW env t 32 (bus 32 reqData),
        evalBitsW env t 4 (bus 4 reqSel), evalBitsW env t 1 [.net isStore] = 1#1⟩,
      ⟨evalBitsW env t 32 (bus 32 pc4), evalBitsW env t 5 (bus 5 rd),
        evalBitsW env t 3 (bus 3 (insn + 12)), evalBitsW env t 2 (bus 2 addr)⟩) := by
  have k := decoder_eq (fun c hc => h c (by simp [cells, hc])) t
  cases hd : decodeRV32I (evalBitsW env t 32 (bus 32 insn)) with
  | none => simp [hd, kind, on] at k
  | some dec =>
    have := cells_eq h t dec hd
    dsimp only at this
    split at this
    · simp [on] at this
    · rename_i q p ha
      exact ⟨by simp [field, rs1, rs2], dec, hd, by simp [ha, this, field]⟩

/-- After a load or a store, the next instruction is the one that follows. -/
theorem asks_next (on : evalBitsW env t 1 [.net isMem] = 1#1) :
    evalBitsW env t 32 (bus 32 next) = evalBitsW env t 32 (bus 32 pc4) := by
  have k := decoder_eq (fun c hc => h c (by simp [cells, hc])) t
  cases hd : decodeRV32I (evalBitsW env t 32 (bus 32 insn)) with
  | none => simp [hd, kind, on] at k
  | some dec =>
    have := cells_eq h t dec hd
    dsimp only at this
    split at this <;> simp_all

end Rules

/-- Copies of one bit above a bus. -/
theorem extend_eq {t m k lo w : Nat} {b : Bit} {x : Bool} (h : evalBitsW env t 1 [b] = .ofBool x)
    (hw : w ≤ m + k) : evalBitsW env t w (bus m lo ++ List.replicate k b) =
      ((evalBitsW env t m (bus m lo)).cons x).signExtend w := by
  have hx : evalBit env t b = x := by
    rw [evalBitsW_singleton] at h
    simpa using congrArg (BitVec.getLsbD · 0) h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, evalBitsW_getLsbD, BitVec.getLsbD_cons, List.length_append,
    List.length_replicate, List.getElem_append, bus_length, BitVec.msb_cons]
  grind

/-- What a load takes from the answer of the memory. -/
theorem loaded_eq (h : ∀ c ∈ loads, cellValid env c) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    ∀ p : Pend, p.funct3 = net 3 (bus 3 (todo + 37)) → p.off = net 2 (bus 2 (todo + 40)) →
      net 32 (bus 32 loaded) = p.value (net 32 (bus 32 answer)) := by
  rw [loads, List.forall_mem_cons] at h
  have s := shift_eq (t := t) h.1
  replace h := h.2
  gates [and1, not1] at h
  have b₀ := bus_bit (env := env) (t := t) (w := 3) (lo := todo + 37) 0 (by omega)
  have b₁ := bus_bit (env := env) (t := t) (w := 3) (lo := todo + 37) 1 (by omega)
  have b₂ := bus_bit (env := env) (t := t) (w := 3) (lo := todo + 37) 2 (by omega)
  have c₇ := bus_bit (env := env) (t := t) (w := 32) (lo := n + 900) 7 (by omega)
  have c₈ := bus_bit (env := env) (t := t) (w := 32) (lo := n + 900) 15 (by omega)
  have byte := field (env := env) (t := t) (i := n + 900) 0 8
  have half := field (env := env) (t := t) (i := n + 900) 0 16
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at b₀ b₁ b₂ c₇ c₈ byte half
  intro net p hf ho
  have top : ∀ a b : Bool, BitVec.ofBool a &&& ~~~.ofBool b = .ofBool (!b && a) := by decide
  have e₇ := extend_eq (k := 24) (w := 32) (m := 8) (lo := n + 900) ((h.2.2.1 t).trans
    (by rw [c₇, h.2.1, b₂, top])) (by omega)
  have e₈ := extend_eq (k := 16) (w := 32) (m := 16) (lo := n + 900) ((h.2.2.2.1 t).trans
    (by rw [c₈, h.2.1, b₂, top])) (by omega)
  have low : ∀ {w m} (x : BitVec w), x.extractLsb' 0 m = x.setWidth m := by
    intro w m x
    apply BitVec.eq_of_toNat_eq
    simp
  simp only [Pend.value, hf, ho, net, h, b₀, b₁, e₇, e₈, byte, half, s, ofBool_eq_one, low]

end Graphiti.AtomicActions.Rv32.Datapath

#print axioms Graphiti.AtomicActions.Rv32.Datapath.cells_eq
#print axioms Graphiti.AtomicActions.Rv32.Datapath.loaded_eq
