/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Todos
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Board
import Graphiti.Projects.AtomicActions.Examples.Rv32.Datapath

/-!
# A decoded instruction, as the circuit keeps it

In the design, the queue `d` holds what an instruction does (`Token`).  In the circuit it holds
operands and control bits, so that the arithmetic can wait until the next cycle.  `Micro.token`
is what these bits stand for.

- `decode_token`: the bits that `Micro.decode` takes from an instruction stand for what it does.
- `steps`: what the bits stand for is what the execute stage does.  It leaves half of a shift for
  the commit stage (`late`): shifts by 1, 2, 4 and 8.

These are facts about functions.  `Decode.lean` and `Execute.lean` have the gates.
-/

namespace Graphiti.AtomicActions.Rv32

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (funct3 opcode kind shape altBit rdField)

namespace Alu

/-- The carry of `x + ~y`: is `x` at most `y`?  With `less` it also tells if they are equal. -/
def atMost (m u : BitVec 1) (x y : BitVec 32) : BitVec 1 :=
  let y := if m = 1#1 then ~~~y else y
  (((if u = 1#1 then 0#1 else .ofBool x[31]) ++ x) + ((if u = 1#1 then 1#1 else .ofBool y[31]) ++ y)).extractLsb' 32 1

theorem toNat_cons {h : BitVec 1} {x : BitVec 32} : (h ++ x).toNat = 2 ^ 32 * h.toNat + x.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt x.isLt, Nat.shiftLeft_eq]
  omega

theorem top_eq {x : BitVec 33} : x.extractLsb' 32 1 = .ofBool (decide (2 ^ 32 ≤ x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  have := x.isLt
  by_cases h : 4294967296 ≤ x.toNat <;> simp [Nat.shiftRight_eq_div_pow, h] <;> omega

theorem atMost_unsigned {x y : BitVec 32} : atMost 1#1 1#1 x y = .ofBool (x.ule y) := by
  have := x.isLt
  have := y.isLt
  simp only [atMost, ite_true, top_eq, BitVec.toNat_add, toNat_cons, BitVec.toNat_not, BitVec.ule]
  congr 1
  simp
  omega

theorem atMost_signed {x y : BitVec 32} : atMost 1#1 0#1 x y = .ofBool (x.sle y) := by
  have := x.isLt
  have := y.isLt
  have sign : ∀ z : BitVec 32, z[31] = decide (2147483648 ≤ z.toNat) := by
    intro z
    rw [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    congr 1
    simp
    omega
  simp only [atMost, ite_true, top_eq, BitVec.toNat_add, toNat_cons, BitVec.toNat_not, BitVec.sle,
    BitVec.toInt_eq_toNat_cond, sign]
  congr 1
  have small : ∀ n : Nat, 2 * n < 2 ^ 32 ↔ ¬ 2147483648 ≤ n := by omega
  have hy' : 2147483648 ≤ 2 ^ 32 - 1 - y.toNat ↔ ¬ 2147483648 ≤ y.toNat := by omega
  simp only [small, hy']
  by_cases hx : 2147483648 ≤ x.toNat <;> by_cases hy : 2147483648 ≤ y.toNat <;>
    simp [hx, hy] <;> omega

end Alu

/-! ## The first half of a shift -/

/-- Shift by 16 if `far`; the bits `f` come in.  With `left`, it works on the reversed word. -/
def firstShift (left far f : BitVec 1) (x : Word) : Word :=
  let x := if left = 1#1 then x.reverse else x
  if far = 1#1 then (f ++ x.extractLsb' 16 16).signExtend 32 else x

theorem bit33 {f : BitVec 1} {x : Word} {k : Nat} : (f ++ x).getLsbD k =
    if k < 32 then x.getLsbD k else f.getLsbD (k - 32) := BitVec.getLsbD_append

theorem far_bit {f : BitVec 1} {x : Word} {k : Nat} (h : k < 32) :
    ((f ++ x.extractLsb' 16 16).signExtend 32).getLsbD k = if k < 16 then x.getLsbD (k + 16) else f.getLsbD 0 := by
  have b : ∀ k, (f ++ x.extractLsb' 16 16).getLsbD k = if k < 16 then (x.extractLsb' 16 16).getLsbD k
    else f.getLsbD (k - 16) := fun k => BitVec.getLsbD_append
  simp only [BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, b]
  grind

/-- The two halves together. -/
theorem shift_halves {left f : BitVec 1} {x y : Word} :
    lastShift left f (y.extractLsb' 0 4) (firstShift left (y.extractLsb' 4 1) f x) =
      let z := ((f ++ if left = 1#1 then x.reverse else x).sshiftRight
        (y.extractLsb' 0 5).toNat).extractLsb' 0 32
      if left = 1#1 then z.reverse else z := by
  simp only [lastShift, firstShift]
  generalize (if left = 1#1 then x.reverse else x) = x
  have key : (BitVec.signExtend 48 (f ++ if y.extractLsb' 4 1 = 1#1 then
        (f ++ x.extractLsb' 16 16).signExtend 32 else x) >>> (y.extractLsb' 0 4).toNat).extractLsb' 0 32 =
      ((f ++ x).sshiftRight (y.extractLsb' 0 5).toNat).extractLsb' 0 32 := by
    have parts : (y.extractLsb' 0 5).toNat = (y.extractLsb' 0 4).toNat + 16 * (y.extractLsb' 4 1).toNat := by
      simp
      omega
    have small := (y.extractLsb' 0 4).isLt
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [parts]
    generalize (y.extractLsb' 0 4).toNat = n at *
    rcases bit_cases (y.extractLsb' 4 1) with e | e <;>
      simp only [e, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend,
        BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, bit33, ite_true]
    · grind
    · by_cases h : n + i < 32
      · simp [h]
        grind
      · grind
  rw [key]

theorem no_shift {f : BitVec 1} {w : Word} : lastShift 0#1 f 0#4 w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [lastShift, BitVec.getLsbD_signExtend, hi]
  try grind

/-! ## The bits -/

/-- `c` is the data to store, or the address of the next instruction.  `t` says when to jump to
`target`.  The value to write comes from the adder (`sum`), the shifter (`left`, `right`), or the
bitwise operation `op`; with `less`, its bit 0 is a comparison. -/
structure Micro where
  (a b c pc4 target : Word) (f3 : BitVec 3) (minus uns alt jalr ld st late : BitVec 1)
  (op : BitVec 3) (right left less sum : BitVec 1) (t : BitVec 3) (legal : BitVec 1)

namespace Micro

variable (m : Micro)

def total : BitVec 34 := Alu.sum m.minus m.uns m.a m.b
def result : Word := m.total.extractLsb' 1 32
def isLess : BitVec 1 := .ofBool m.total[33]

/-- The codes: 1 always, 2 if equal, 3 if not, 4 if less, 5 if not. -/
def taken : BitVec 1 :=
  let equal := Alu.atMost m.minus m.uns m.a m.b &&& ~~~m.isLess
  let test := if m.t.getLsbD 2 then m.isLess else if m.t.getLsbD 1 then equal else 0#1
  test ^^^ .ofBool (m.t.getLsbD 0)

def next : Word :=
  if m.taken = 1#1 then m.target else if m.jalr = 1#1 then m.result &&& 0xFFFFFFFE#32 else m.pc4

/-- What comes in at the top of a shift. -/
def fill : BitVec 1 := m.alt &&& (m.right &&& .ofBool m.a[31])

/-- The bitwise operation. -/
def bitwise : Word :=
  let b := if m.minus = 1#1 then ~~~m.b else m.b
  if m.op.getLsbD 2 then if m.op.getLsbD 0 then 0#32 else m.c
  else if m.op.getLsbD 1 then if m.op.getLsbD 0 then b else m.a &&& b
  else if m.op.getLsbD 0 then m.a ||| b else m.a ^^^ b

/-- The word that `x` keeps. -/
def choice : Board.Choice := ⟨m.sum, m.right ||| m.left, m.less, m.result,
  firstShift m.left (m.b.extractLsb' 4 1) m.fill m.a, m.bitwise, m.isLess⟩

/-! What is left for the commit stage. -/

def turn : BitVec 1 := m.left &&& m.late
def amount : BitVec 4 := if m.late = 1#1 then m.b.extractLsb' 0 4 else 0#4

def value : Word := lastShift m.turn m.fill m.amount m.choice.word

def todo : Todo :=
  let mem := memOf (m.result.extractLsb' 2 30) m.f3 (m.result.extractLsb' 0 2)
  if m.ld = 1#1 then mem 0#1 else if m.st = 1#1 then mem 1#1
  else .done (lastShift m.turn m.fill m.amount)

/-- **What the bits stand for.** -/
def token : Token :=
  if m.legal = 1#1 then some
    (if m.ld ||| m.st = 1#1 then .mem m.next (clean (memReq m.f3 (m.ld = 0#1) m.result m.c))
        ⟨m.f3, m.result.extractLsb' 0 2⟩
      else if m.t.getLsbD 1 || m.t.getLsbD 2 then .jump m.next else .write m.next m.value)
  else none

variable {m}

theorem align {x : Word} : x.extractLsb' 2 30 ++ 0#2 = wordAlign x := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [wordAlign, BitVec.getLsbD_append]
  interval_cases k <;> simp

/-- The execute stage does what the bits stand for.  Then the word is right at once, unless the
bit `late` says that something is missing. -/
theorem steps (on : m.legal = 1#1) (late : m.ld ||| m.st = 1#1 → m.late = 1#1 ∧ m.choice.word = m.c) :
    Pipeline.Steps m.token (m.next, ⟨m.late = 0#1, m.choice.word⟩) m.todo := by
  have known : m.late = 0#1 → m.choice.word = m.value := by
    intro h
    simp [value, turn, amount, h, no_shift]
  simp only [token, on, ite_true, todo]
  split
  · obtain ⟨h₁, h₂⟩ := late ‹_›
    rcases bit_cases m.ld with e | e <;>
      simp_all [Pipeline.Steps, memOf, Dest.send, clean, memReq, align]
  · have : m.ld = 0#1 ∧ m.st = 0#1 := by
      rcases bit_cases m.ld with e | e <;> rcases bit_cases m.st with e' | e' <;> simp_all
    simp only [this, BitVec.reduceEq, ite_false]
    split
    · exact ⟨rfl, _, rfl⟩
    · exact ⟨rfl, _, rfl, rfl, fun h => known (by simpa using h)⟩

/-! ## From an instruction -/

/-- Each control bit looks at a few bits of the opcode, and at `funct3`.  That is enough for a legal
instruction, and the words `v₁` and `v₂` come late in the cycle. -/
def decode (pc v₁ v₂ i : Word) (legal : BitVec 1) : Micro :=
  let b := fun k => i.getLsbD k
  let f := funct3 i
  let arith := b 4 && !b 2
  { a := if b 2 && (b 3 || !b 6) then pc else v₁
    b := if !b 2 && (if b 4 then b 5 else b 6) then v₂
      else if b 2 then if b 6 then if b 3 then 4#32 else immI i else immU i
      else if b 5 && !b 4 then immS i else immI i
    c := if b 6 then pc + 4#32 else v₂
    pc4 := pc + 4#32
    target := pc + if b 3 then immJ i else immB i
    f3 := f
    minus := .ofBool (b 6 && !b 2 || arith && (f == 2#3 || f == 3#3 || f == 0#3 && b 5 && b 30))
    uns := Alu.unsigned f
    alt := .ofBool (b 30)
    jalr := .ofBool (b 6 && b 2 && !b 3)
    ld := .ofBool (!b 6 && !b 5 && !b 4)
    st := .ofBool (!b 6 && b 5 && !b 4)
    late := .ofBool (arith && (f == 1#3 || f == 5#3) || !b 4 && !b 6)
    op := if arith then if f = 4#3 then 0#3 else if f = 6#3 then 1#3 else if f = 7#3 then 2#3 else 5#3
      else if b 4 && b 5 then 3#3 else 4#3
    right := .ofBool (arith && f == 5#3)
    left := .ofBool (arith && f == 1#3)
    less := .ofBool (arith && (f == 2#3 || f == 3#3))
    sum := .ofBool (if arith then f == 0#3 else if b 4 then !b 5 else b 6 && b 3)
    t := if b 3 then 1#3 else if b 6 && !b 2 then
      if f.getLsbD 2 then 4#3 ||| (f &&& 1#3) else 2#3 ||| (f &&& 1#3) else 0#3
    legal := legal }

theorem decode_one {pc v₁ v₂ i l} : (decode pc v₁ v₂ i l).ld &&& (decode pc v₁ v₂ i l).st = 0#1 := by
  simp only [decode]
  cases i.getLsbD 6 <;> cases i.getLsbD 5 <;> cases i.getLsbD 4 <;> rfl

/-- For a load or a store there is always something left to do. -/
theorem decode_late {pc v₁ v₂ i l} : (decode pc v₁ v₂ i l).ld ||| (decode pc v₁ v₂ i l).st = 1#1 →
    (decode pc v₁ v₂ i l).late = 1#1 ∧ (decode pc v₁ v₂ i l).choice.word = (decode pc v₁ v₂ i l).c := by
  have bits : ∀ x y : Bool, BitVec.ofBool x ||| .ofBool y = 1#1 ↔ x = true ∨ y = true := by decide
  intro h
  have h : i.getLsbD 4 = false ∧ i.getLsbD 6 = false := by
    simp only [decode, bits] at h
    grind
  simp only [decode, choice, Board.Choice.word, bitwise, h]
  simp

section

variable {a b c pc4 tg : Word} {f3 f : BitVec 3} {alt s s' jalr ld st late right left less sum legal mi u : BitVec 1}
  {op t : BitVec 3}

theorem taken_eq (h : f ≠ 2#3) (h' : f ≠ 3#3) :
    (Micro.mk a b c pc4 tg f3 1#1 (Alu.unsigned f) alt jalr ld st late op right left less sum
      (if f.getLsbD 2 then 4#3 ||| (f &&& 1#3) else 2#3 ||| (f &&& 1#3)) legal).taken =
        .ofBool (execBranch (branchOp f) a b) := by
  have same : ∀ x y : Word, (x.ule y && !x.ult y) = (x == y) := by
    intro x y
    have := @BitVec.toNat_inj _ x y
    simp only [BitVec.ule, BitVec.ult]
    grind
  have same' : ∀ x y : Word, (x.sle y && !x.slt y) = (x == y) := by
    intro x y
    have := @BitVec.toInt_inj _ x y
    simp only [BitVec.sle, BitVec.slt]
    grind
  have and_not : ∀ x y : Bool, BitVec.ofBool x &&& ~~~.ofBool y = .ofBool (x && !y) := by decide
  rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [taken, isLess, total, Alu.unsigned, branchOp, execBranch, Alu.sum, Alu.less_signed,
      Alu.less_unsigned, Alu.atMost_unsigned, Alu.atMost_signed, Alu.flip] <;> rfl

theorem not_taken : (Micro.mk a b c pc4 tg f3 mi u alt jalr ld st late op right left less sum 0#3 legal).taken = 0#1 := by
  simp [taken]

theorem word_of_bit {x : Bool} : 0#31 ++ BitVec.ofBool x = if x then 1#32 else 0#32 := by
  cases x <;> rfl

/-- The value of an arithmetic instruction. -/
theorem value_eq (h : f = 0#3 → mi = s') (hs : f = 5#3 → s = s') (h' : f = 2#3 ∨ f = 3#3 → mi = 1#1)
    (h'' : f = 4#3 ∨ f = 6#3 ∨ f = 7#3 → mi = 0#1) :
    (Micro.mk a b c pc4 tg f3 mi (Alu.unsigned f) s jalr ld st (.ofBool (f == 1#3 || f == 5#3))
      (if f = 4#3 then 0#3 else if f = 6#3 then 1#3 else if f = 7#3 then 2#3 else 5#3)
      (.ofBool (f == 5#3)) (.ofBool (f == 1#3)) (.ofBool (f == 2#3 || f == 3#3)) (.ofBool (f == 0#3))
      t legal).value = execAluOp (aluOp f s') a b := by
  rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases s' with rfl | rfl <;>
    simp_all [value, turn, amount, no_shift, choice, Board.Choice.word, bitwise, aluOp, execAluOp, result,
      isLess, total, Alu.unsigned, Alu.sum, Alu.sum_add, Alu.sum_sub, Alu.less_signed, Alu.less_unsigned,
      shift_halves, fill, Alu.shift_zero, Alu.shift_sign, Alu.shift_left]
  all_goals exact word_of_bit

theorem result_add : (Micro.mk a b c pc4 tg f3 0#1 u alt jalr ld st late op right left less sum t legal).result = a + b := by
  simp [result, total, Alu.sum, Alu.sum_add]

end

/-- **What the bits stand for is what the instruction does.** -/
theorem decode_token {pc v₁ v₂ i : Word} {l : BitVec 1}
    (h : l = (kind (decodeRV32I i)).1 ||| (kind (decodeRV32I i)).2) :
    (decode pc v₁ v₂ i l).token = does pc v₁ v₂ i := by
  cases hdec : decodeRV32I i with
  | none =>
    simp only [hdec, kind] at h
    simp [does, hdec, token, decode, h]
  | some dec =>
    have sh := shape hdec
    have on : l = 1#1 := by rw [h, hdec]; cases dec <;> simp [kind]
    have low : ∀ k < 7, i.getLsbD k = (opcode i).getLsbD k := by
      intro k hk
      simp [opcode, hk]
    simp only [does, hdec, Option.map_some, token, decode, low 2 (by decide), low 3 (by decide),
      low 4 (by decide), low 5 (by decide), low 6 (by decide), on, ite_true]
    cases dec <;> simp only [Datapath.Shape] at sh <;> simp [sh, act, Act.op]
    case opImm op _ _ imm =>
      obtain ⟨-, -, rfl, same⟩ := sh
      have alt : .ofBool (i[30] && i[12]) = altBit i &&& .ofBool ((funct3 i).getLsbD 0) := by
        simp [altBit]
      refine ⟨by simp [next, not_taken], ?_⟩
      rw [alt, same, ← alt, value_eq (s' := .ofBool (i[30] && (funct3 i).getLsbD 0)) ?_ ?_ ?_ ?_]
      · simp
      all_goals generalize funct3 i = f; generalize i[30] = s; revert f s; decide
    case opReg =>
      refine ⟨by simp [next, not_taken], ?_⟩
      rw [show altBit i = .ofBool i[30] by simp [altBit], value_eq (s' := .ofBool i[30]) ?_ ?_ ?_ ?_]
      all_goals generalize funct3 i = f; generalize i[30] = s; revert f s; decide
    case branch =>
      have three : i[14] = (funct3 i).getLsbD 2 := by simp
      have code : ∀ f : BitVec 3, (if f.getLsbD 2 = true then 4#3 ||| f &&& 1#3 else 2#3 ||| f &&& 1#3)[1] = true ∨
        (if f.getLsbD 2 = true then 4#3 ||| f &&& 1#3 else 2#3 ||| f &&& 1#3)[2] = true := by decide
      rw [three, ite_eq_left (code _), next, taken_eq sh.2.2.2.1 sh.2.2.2.2]
      simp [ofBool_eq_one]
    all_goals
      simp [next, not_taken, taken, value, turn, amount, no_shift, choice, Board.Choice.word, bitwise,
        result_add]

/-- The second register matters only if bit 5 of the opcode is 1. -/
theorem enough {i : Word} : Pipeline.Enough i (some (rs1 i), Board.opt (.ofBool (i.getLsbD 5)) (rs2 i), rd i) := by
  refine ⟨.inl rfl, ?_, rfl⟩
  dsimp only
  cases hdec : decodeRV32I i with
  | none => simp [does, hdec]
  | some dec =>
    have sh := shape hdec
    have low : i.getLsbD 5 = (opcode i).getLsbD 5 := by simp [opcode]
    rw [low]
    cases dec <;> simp only [Datapath.Shape] at sh <;>
      simp [does, hdec, sh, act, Act.op, Board.opt, clean, memReq]

end Micro

/-! ## As bits

Each operand is one out of four words, and two bits say which: this is a late choice, as in
`Board.lean`.  Bit 283 is not about the instruction: it goes to `p`. -/

def pick (s₁ s₀ : BitVec 1) (x₀ x₁ x₂ x₃ : Word) : Word :=
  if s₁ = 1#1 then if s₀ = 1#1 then x₃ else x₂ else if s₀ = 1#1 then x₁ else x₀

def microOf (b : BitVec 284) : Micro :=
  let word := fun k => b.extractLsb' k 32
  let bit := fun k => b.extractLsb' k 1
  { a := pick (bit 276) (bit 277) (word 0) (word 96) (word 64) (word 128)
    b := pick (bit 278) (bit 279) (word 32) (word 96) (word 64) (word 160)
    c := pick (bit 280) (bit 281) (word 32) (word 96) (word 64) (word 192)
    pc4 := word 192, target := word 224, f3 := b.extractLsb' 256 3, minus := bit 259, uns := bit 260
    alt := bit 261, jalr := bit 262, ld := bit 263, st := bit 264, late := bit 265
    op := b.extractLsb' 266 3, right := bit 269, left := bit 270, less := bit 271, sum := bit 272
    t := b.extractLsb' 273 3, legal := bit 282 }

/-- What always holds for the instruction in `d`: a load or a store leaves its word `c` to `x`, and it is
not both. -/
def Kept (b : BitVec 284) : Prop := let m := microOf b
  (m.ld ||| m.st = 1#1 → m.late = 1#1 ∧ m.choice.word = m.c) ∧ m.ld &&& m.st = 0#1

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Micro.steps
#print axioms Graphiti.AtomicActions.Rv32.Micro.decode_token
