/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Micro

/-!
# The decode stage

The gates for `Micro.decode`: from an instruction and its address, and what the scoreboard
answers for the two operands, the bits that go into the queue `d` (`bits_eq`).

The gates for the control bits look at the opcode, and those for the operands only choose among
words that go into registers of their own.
-/

namespace Graphiti.AtomicActions.Rv32.Decode

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath hiding cells n next value rd loads pc4

/-! ## The nets -/

/-- The word that the execute stage computes now, and the one that the commit stage writes now. -/
def filling := 8600
def writing := 8640

/-- What the scoreboard says of each operand: it is `filling`, it is `writing`. -/
def filled₁ := 8680
def written₁ := 8681
def filled₂ := 8682
def written₂ := 8683
def tag := 8684

/-- Control bits. -/
def o := 8000
/-- Inner nets. -/
def n := 8700

def imm := o + 200
def pc4 := o + 240
def target := o + 280
def noDst := n + 41

/-- What goes into `d`, in the order of `microOf`. -/
def bits : List Bit := bus 32 v1 ++ (bus 32 v2 ++ (bus 32 filling ++ (bus 32 writing ++ (bus 32 pc ++
  (bus 32 imm ++ (bus 32 pc4 ++ (bus 32 target ++ (bus 3 (insn + 12) ++ ([.net o, .net (o + 1),
  .net (insn + 30)] ++ bus 21 (o + 2) ++ [.net tag])))))))))

/-! ## The gates -/

def words : List Cell := open Gate in [
  mux 32 (immIBits insn) (constBits 32 4) (insn + 3) (n + 100),
  mux 32 (immUBits insn) (bus 32 (n + 100)) (insn + 6) (n + 140),
  all [insn + 5, n + 4] (n + 9), mux 32 (immIBits insn) (immSBits insn) (n + 9) (n + 180),
  mux 32 (bus 32 (n + 180)) (bus 32 (n + 140)) (insn + 2) imm,
  add 32 (bus 32 pc) (constBits 32 4) pc4,
  mux 32 (immBBits insn) (immJBits insn) (insn + 3) (n + 220),
  add 32 (bus 32 pc) (bus 32 (n + 220)) target]

/-- The bits that say where the operands are. -/
def selects : List Cell := open Gate in [
  any [insn + 3, n + 6] (n + 11), all [insn + 2, n + 11] (n + 12),
  mux 1 [.net (insn + 6)] [.net (insn + 5)] (insn + 4) (n + 13), all [n + 2, n + 13] (n + 14),
  not (n + 14) (n + 15), not filled₁ (n + 16), all [written₁, n + 16] (n + 17),
  not filled₂ (n + 18), all [written₂, n + 18] (n + 19),
  any [filled₁, n + 12] (o + 16), any [n + 17, n + 12] (o + 17),
  any [filled₂, n + 15] (o + 18), any [n + 19, n + 15] (o + 19),
  any [filled₂, insn + 6] (o + 20), any [n + 19, insn + 6] (o + 21)]

/-- Net `n + k` is the inverse of bit `k` of the opcode, and `n + 20 + k` says that `funct3` is `k`. -/
def control : List Cell := open Gate in
  [not (insn + 2) (n + 2), not (insn + 3) (n + 3), not (insn + 4) (n + 4), not (insn + 5) (n + 5),
    not (insn + 6) (n + 6), all [insn + 4, n + 2] (n + 10)] ++
  [eq 3 (bus 3 (insn + 12)) (constBits 3 0) (n + 20), eq 3 (bus 3 (insn + 12)) (constBits 3 1) (n + 21),
    eq 3 (bus 3 (insn + 12)) (constBits 3 2) (n + 22), eq 3 (bus 3 (insn + 12)) (constBits 3 3) (n + 23),
    eq 3 (bus 3 (insn + 12)) (constBits 3 4) (n + 24), eq 3 (bus 3 (insn + 12)) (constBits 3 5) (n + 25),
    eq 3 (bus 3 (insn + 12)) (constBits 3 6) (n + 26), eq 3 (bus 3 (insn + 12)) (constBits 3 7) (n + 27)] ++
  [-- `minus` and `uns`
    all [insn + 6, n + 2] (n + 30), all [n + 20, insn + 5, insn + 30] (n + 31),
    any [n + 22, n + 23, n + 31] (n + 32), all [n + 10, n + 32] (n + 33), any [n + 30, n + 33] o,
    mux 1 [.net (insn + 12)] [.net (insn + 13)] (insn + 14) (o + 1),
    -- `jalr`, `ld`, `st`, `late`
    all [insn + 6, insn + 2, n + 3] (o + 2), all [n + 6, n + 5, n + 4] (o + 3),
    all [n + 6, insn + 5, n + 4] (o + 4), any [n + 21, n + 25] (n + 34), all [n + 10, n + 34] (n + 35),
    all [n + 4, n + 6] (n + 36), any [n + 35, n + 36] (o + 5),
    -- `op`
    mux 3 (constBits 3 5) (constBits 3 2) (n + 27) (n + 50), mux 3 (bus 3 (n + 50)) (constBits 3 1) (n + 26) (n + 53),
    mux 3 (bus 3 (n + 53)) (constBits 3 0) (n + 24) (n + 56), all [insn + 4, insn + 5] (n + 40),
    mux 3 (constBits 3 4) (constBits 3 3) (n + 40) (n + 60),
    mux 3 (bus 3 (n + 60)) (bus 3 (n + 56)) (n + 10) (o + 6),
    -- `right`, `left`, `less`, `sum`
    all [n + 10, n + 25] (o + 9), all [n + 10, n + 21] (o + 10), any [n + 22, n + 23] (n + 37),
    all [n + 10, n + 37] (o + 11), all [insn + 6, insn + 3] (n + 39),
    mux 1 [.net (n + 39)] [.net (n + 5)] (insn + 4) (n + 38), mux 1 [.net (n + 38)] [.net (n + 20)] (n + 10) (o + 12),
    -- `t`
    mux 3 [.net (insn + 12), .one, .zero] [.net (insn + 12), .zero, .one] (insn + 14) (n + 63),
    mux 3 (constBits 3 0) (bus 3 (n + 63)) (n + 30) (n + 66), mux 3 (bus 3 (n + 66)) (constBits 3 1) (insn + 3) (o + 13),
    any [isExec, isMem] (o + 22), all [insn + 5, n + 4, n + 2] noDst]

def cells : List Cell := decoder ++ control ++ words ++ selects

/-! ## What they compute -/

/-- The other operands of `pick` are not needed together. -/
theorem pick_eq {f w : BitVec 1} {p : Bool} {word fill wrote other : Word} :
    pick (f ||| .ofBool p) (w &&& ~~~f ||| .ofBool p) word wrote fill other =
      if p then other else (Board.Answer.mk word f w).value fill wrote := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases w with rfl | rfl <;> cases p <;>
    simp [pick, Board.Answer.value]

variable {env : NetEnv} (h : ∀ c ∈ cells, cellValid env c) (t : Nat)
include h

/-- The words of the operands. -/
abbrev operand₁ (env : NetEnv) (t : Nat) : Word := (Board.Answer.mk (evalBitsW env t 32 (bus 32 v1))
  (evalBitsW env t 1 [.net filled₁]) (evalBitsW env t 1 [.net written₁])).value
    (evalBitsW env t 32 (bus 32 filling)) (evalBitsW env t 32 (bus 32 writing))
abbrev operand₂ (env : NetEnv) (t : Nat) : Word := (Board.Answer.mk (evalBitsW env t 32 (bus 32 v2))
  (evalBitsW env t 1 [.net filled₂]) (evalBitsW env t 1 [.net written₂])).value
    (evalBitsW env t 32 (bus 32 filling)) (evalBitsW env t 32 (bus 32 writing))

omit h in
/-- What `bits` says, on the nets. -/
theorem micro_eq : microOf (evalBitsW env t 284 bits) =
    let net := fun k => evalBitsW env t 1 [.net k]
    let word := fun k => evalBitsW env t 32 (bus 32 k)
    { a := pick (net (o + 16)) (net (o + 17)) (word v1) (word writing) (word filling) (word pc)
      b := pick (net (o + 18)) (net (o + 19)) (word v2) (word writing) (word filling) (word imm)
      c := pick (net (o + 20)) (net (o + 21)) (word v2) (word writing) (word filling) (word pc4)
      pc4 := word pc4, target := word target, f3 := evalBitsW env t 3 (bus 3 (insn + 12)), minus := net o
      uns := net (o + 1), alt := net (insn + 30), jalr := net (o + 2), ld := net (o + 3), st := net (o + 4)
      late := net (o + 5), op := evalBitsW env t 3 (bus 3 (o + 6)), right := net (o + 9), left := net (o + 10)
      less := net (o + 11), sum := net (o + 12), t := evalBitsW env t 3 (bus 3 (o + 13)), legal := net (o + 22) } := by
  simp only [microOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

/-- One bit of the instruction. -/
abbrev bitAt (env : NetEnv) (t k : Nat) : Bool := (evalBitsW env t 32 (bus 32 insn)).getLsbD k

omit h in
theorem bit (k : Nat) (hk : k < 32) : evalBitsW env t 1 [.net (insn + k)] = .ofBool (bitAt env t k) :=
  bus_bit k hk

theorem words_eq : let word := fun k => evalBitsW env t 32 (bus 32 k)
    let i := word insn
    word imm = (if bitAt env t 2 then if bitAt env t 6 then if bitAt env t 3 then 4#32 else immI i else immU i
      else if bitAt env t 5 && !bitAt env t 4 then immS i else immI i) ∧
    word pc4 = word pc + 4#32 ∧ word target = word pc + if bitAt env t 3 then immJ i else immB i := by
  have w : ∀ c ∈ words, cellValid env c := fun c hc => h c (by simp [cells, hc])
  have n₄ := h (Gate.not (insn + 4) (n + 4)) (by simp [cells, control])
  simp only [words] at w
  gates! [immI_eq, immU_eq, immS_eq, immB_eq, immJ_eq] at w n₄
  simp only [w, n₄, bit _ 2 (by decide), bit _ 3 (by decide), bit _ 4 (by decide), bit _ 5 (by decide),
    bit _ 6 (by decide), BitVec.not_ofBool, BitVec.ofBool_and_ofBool, ofBool_eq_one, and_self]

theorem operands_eq : let net := fun k => evalBitsW env t 1 [.net k]
    let b := bitAt env t
    (∀ w x y z, pick (net (o + 16)) (net (o + 17)) w x y z = if b 2 && (b 3 || !b 6) then z else
      (Board.Answer.mk w (net filled₁) (net written₁)).value y x) ∧
    (∀ w x y z, pick (net (o + 18)) (net (o + 19)) w x y z = if !b 2 && (if b 4 then b 5 else b 6) then
      (Board.Answer.mk w (net filled₂) (net written₂)).value y x else z) ∧
    (∀ w x y z, pick (net (o + 20)) (net (o + 21)) w x y z = if b 6 then z else
      (Board.Answer.mk w (net filled₂) (net written₂)).value y x) := by
  have s : ∀ c ∈ selects, cellValid env c := fun c hc => h c (by simp [cells, hc])
  have n₂ := h (Gate.not (insn + 2) (n + 2)) (by simp [cells, control])
  have n₆ := h (Gate.not (insn + 6) (n + 6)) (by simp [cells, control])
  simp only [selects] at s
  gates! [] at s n₂ n₆
  have ite : ∀ (p : Prop) [Decidable p] (x y : Bool), (if p then BitVec.ofBool x else .ofBool y) =
    .ofBool (if p then x else y) := by intros; split <;> rfl
  simp only [s, n₂, n₆, bit _ 2 (by decide), bit _ 3 (by decide), bit _ 4 (by decide), bit _ 5 (by decide),
    bit _ 6 (by decide), BitVec.not_ofBool, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, ite, ofBool_eq_one]
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> rw [pick_eq]
  generalize (!bitAt env t 2 && if bitAt env t 4 = true then bitAt env t 5 else bitAt env t 6) = x
  cases x <;> rfl

/-- The control bits, for the bits `b` of the opcode and `f` of `funct3`. -/
theorem control_eq : let net := fun k => evalBitsW env t 1 [.net k]
    let b := bitAt env t
    let f := funct3 (evalBitsW env t 32 (bus 32 insn))
    let arith := b 4 && !b 2
    net o = .ofBool (b 6 && !b 2 || arith && (f == 2#3 || f == 3#3 || f == 0#3 && b 5 && b 30)) ∧
    net (o + 1) = Alu.unsigned f ∧ net (o + 2) = .ofBool (b 6 && b 2 && !b 3) ∧
    net (o + 3) = .ofBool (!b 6 && !b 5 && !b 4) ∧ net (o + 4) = .ofBool (!b 6 && b 5 && !b 4) ∧
    net (o + 5) = .ofBool (arith && (f == 1#3 || f == 5#3) || !b 4 && !b 6) ∧
    evalBitsW env t 3 (bus 3 (o + 6)) = (if arith then if f = 4#3 then 0#3 else if f = 6#3 then 1#3
      else if f = 7#3 then 2#3 else 5#3 else if b 4 && b 5 then 3#3 else 4#3) ∧
    net (o + 9) = .ofBool (arith && f == 5#3) ∧ net (o + 10) = .ofBool (arith && f == 1#3) ∧
    net (o + 11) = .ofBool (arith && (f == 2#3 || f == 3#3)) ∧
    net (o + 12) = .ofBool (if arith then f == 0#3 else if b 4 then !b 5 else b 6 && b 3) ∧
    evalBitsW env t 3 (bus 3 (o + 13)) = (if b 3 then 1#3 else if b 6 && !b 2 then
      if f.getLsbD 2 then 4#3 ||| (f &&& 1#3) else 2#3 ||| (f &&& 1#3) else 0#3) ∧
    net noDst = .ofBool (b 5 && !b 4 && !b 2) := by
  have k : ∀ c ∈ control, cellValid env c := fun c hc => h c (by simp [cells, hc])
  simp only [control, List.cons_append, List.nil_append] at k
  gates! [] at k
  have f : _ = funct3 _ := field (env := env) (t := t) (i := insn) 12 3
  have low := fun k (hk : k < 3) => bus_bit (env := env) (t := t) (w := 3) (lo := insn + 12) k hk
  rw [f] at low
  have f₀ := low 0 (by decide)
  have f₁ := low 1 (by decide)
  have f₂ := low 2 (by decide)
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero] at f₀ f₁ f₂
  have ite : ∀ (p : Prop) [Decidable p] (x y : Bool), (if p then BitVec.ofBool x else .ofBool y) =
    .ofBool (if p then x else y) := by intros; split <;> rfl
  have code : ∀ a b c : Bit, evalBitsW env t 3 [a, b, c] = evalBitsW env t 1 [c] ++ (evalBitsW env t 1 [b] ++ evalBitsW env t 1 [a]) := by
    intro a b c
    rw [show [a, b, c] = [a] ++ ([b] ++ [c]) from rfl, append_eq (m := 2) (n := 1) rfl, append_eq (m := 1) (n := 1) rfl]
    apply BitVec.eq_of_getLsbD_eq
    grind
  simp only [k, f, f₀, f₁, f₂, code, bit _ 2 (by decide), bit _ 3 (by decide), bit _ 4 (by decide), bit _ 5 (by decide),
    bit _ 6 (by decide), bit _ 30 (by decide), BitVec.not_ofBool, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, ite,
    ofBool_eq_one, zero_bit, one_bit]
  clear k f low f₀ f₁ f₂ ite code
  generalize funct3 (evalBitsW env t 32 (bus 32 insn)) = f
  simp only [Alu.unsigned]
  generalize bitAt env t 2 = b₂
  generalize bitAt env t 3 = b₃
  generalize bitAt env t 4 = b₄
  generalize bitAt env t 5 = b₅
  generalize bitAt env t 6 = b₆
  generalize bitAt env t 30 = b₇
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 => simp
  case refine_12 =>
    have (f : BitVec 3) : 1#1 ++ (0#1 ++ BitVec.ofBool (f.getLsbD 0)) = 4#3 ||| f &&& 1#3 ∧
      0#1 ++ (1#1 ++ BitVec.ofBool (f.getLsbD 0)) = 2#3 ||| f &&& 1#3 := by revert f; decide
    simp only [this]
  all_goals simp [Bool.and_assoc, Bool.or_assoc]

theorem bits_eq : microOf (evalBitsW env t 284 bits) =
    .decode (evalBitsW env t 32 (bus 32 pc)) (operand₁ env t) (operand₂ env t)
      (evalBitsW env t 32 (bus 32 insn)) (evalBitsW env t 1 [.net (o + 22)]) := by
  obtain ⟨w₁, w₂, w₃⟩ := words_eq h t
  obtain ⟨p₁, p₂, p₃⟩ := operands_eq h t
  obtain ⟨c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, -⟩ := control_eq h t
  dsimp only at w₁ w₂ w₃ p₁ p₂ p₃ c₁ c₂ c₃ c₄ c₅ c₆ c₇ c₈ c₉ c₁₀ c₁₁ c₁₂
  rw [micro_eq]
  simp only [p₁, p₂, p₃, w₁, w₂, w₃, c₁, c₂, c₃, c₄, c₅, c₆, c₇, c₈, c₉, c₁₀, c₁₁, c₁₂, field (i := insn) 12 3,
    bit _ 30 (by decide)]
  rfl

/-- **What goes into `d` is what the instruction does.** -/
theorem decode_eq : (microOf (evalBitsW env t 284 bits)).token =
    does (evalBitsW env t 32 (bus 32 pc)) (operand₁ env t) (operand₂ env t) (evalBitsW env t 32 (bus 32 insn)) := by
  have k := h (Gate.any [isExec, isMem] (o + 22)) (by simp [cells, control])
  gates! [] at k
  have d := decoder_eq (fun c hc => h c (by simp [cells, hc])) t
  rw [bits_eq h, Micro.decode_token]
  rw [k, ← d]

theorem kept : Kept (evalBitsW env t 284 bits) := by
  rw [Kept, bits_eq h]
  exact ⟨Micro.decode_late, Micro.decode_one⟩

/-- What the scoreboard is asked for is enough. -/
theorem enough : Pipeline.Enough (evalBitsW env t 32 (bus 32 insn)) (some (evalBitsW env t 5 (bus 5 (insn + 15))),
    Board.opt (evalBitsW env t 1 [.net (insn + 5)]) (evalBitsW env t 5 (bus 5 (insn + 20))),
    if evalBitsW env t 1 [.net noDst] = 1#1 then 0#5 else evalBitsW env t 5 (bus 5 (insn + 7))) := by
  have d := (control_eq h t).2.2.2.2.2.2.2.2.2.2.2.2
  dsimp only at d
  rw [d, field (i := insn) 15 5, field (i := insn) 20 5, field (i := insn) 7 5, bit _ 5 (by decide)]
  simp only [ofBool_eq_one]
  exact Micro.enough

end Graphiti.AtomicActions.Rv32.Decode

#print axioms Graphiti.AtomicActions.Rv32.Decode.decode_eq
#print axioms Graphiti.AtomicActions.Rv32.Decode.enough
