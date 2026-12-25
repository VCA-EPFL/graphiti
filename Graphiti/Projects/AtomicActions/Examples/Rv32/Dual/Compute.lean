/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Micro
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Blocks

/-!
# What the pieces compute

`Blocks.lean` computes words from words.  Here is what these words are, for an instruction `w`:

- `effect`: a legal instruction writes the register `rd w` and goes to `next w`, or it uses the memory;
- `unit`: the unit that computes gives the value to write, `value w`, one cycle later for a shift;
- `placed_eq`, `places_eq`, `takes_eq`: the bytes of loads and stores.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (Shape shape funct3)

/-! ## Facts about an instruction

A block that looks at an instruction gives the same bits for the same word, on any nets.  So it is a
function of the word: `is isBr w` is the condition `isBr`, and `of offset w` is the word `offset`. -/

/-- Any word, as an expression. -/
abbrev given (w : Word) : Exp 32 := .lit 32 w.toNat

@[simp] theorem eval_given {σ} {w : Word} : (given w).eval σ = w := by simp [given]

abbrev is (f : Exp 32 → Exp 1) (w : Word) : Bool := (f (given w)).on fun _ => false
abbrev of {n : Nat} (f : Exp 32 → Exp n) (w : Word) : BitVec n := (f (given w)).eval fun _ => false

namespace Insn

/-- The register that it writes. -/
abbrev rd (w : Word) : BitVec 5 := w.extractLsb' 7 5

/-- The second number to compute with. -/
def arg (w b : Word) : Word := if is uses₂ w && !is isSt w then b else of imm w

/-- The operation, for arithmetic. -/
def op (w : Word) : AluOp :=
  aluOp (funct3 w) (.ofBool (w.getLsbD 30 && (w.getLsbD 5 || w.getLsbD 12)))

/-- Where to go after `w`, an instruction at `pc` that reads `a` and `b`. -/
def next (w pc a b : Word) : Word :=
  if is isJal w || is isBr w && execBranch (branchOp (funct3 w)) a b then pc + of offset w
  else if is isJalr w then (a + of imm w) &&& 0xFFFFFFFE#32 else pc + 4#32

/-- What `w` writes. -/
def value (w pc a b : Word) : Word :=
  if is isLui w then of imm w else if is isAuipc w then pc + of offset w
  else if is isAr w then execAluOp (op w) a (arg w b) else pc + 4#32

end Insn

/-- Two words are equal if their bits are. -/
macro "by_bits" : tactic => `(tactic| (
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  grind))

theorem imm_eq {w : Word} : of imm w = if w.getLsbD 2 && w.getLsbD 4 then immU w
    else if w.getLsbD 5 && !w.getLsbD 2 then immS w else immI w := by
  simp only [of, imm, immU, immS, immI, Exp.eval_mux, Exp.on_and, Exp.on_part, Exp.on_not, Exp.eval_cat, Exp.eval_rep, Exp.eval_part,
    Exp.eval_num, eval_given]
  repeat' split
  all_goals first | rfl | by_bits

theorem offset_eq {w : Word} : of offset w = if w.getLsbD 4 then immU w
    else if w.getLsbD 3 then immJ w else immB w := by
  simp only [of, offset, immU, immJ, immB, Exp.eval_mux, Exp.on_part, Exp.eval_cat, Exp.eval_rep, Exp.eval_part,
    Exp.eval_num, eval_given]
  repeat' split
  all_goals first | rfl | by_bits

/-! ## The decoder -/

/-- The blocks that look at an instruction, without the word itself. -/
macro "flags" : tactic => `(tactic| simp only [is, of, isLegal, isBr, isJal, isJalr, isLd, isSt, isLui, isAuipc, isAr, isOp, f3, writes,
  uses₁, uses₂, usesUnit, isLast, isFirst, pairs, imm, offset, ctl, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_xor, Exp.on_eq, Exp.on_mux,
  Exp.on_part, Exp.on_any, Exp.eval_mux, Exp.eval_cat, Exp.eval_part, Exp.eval_rep, Exp.eval_lit, Exp.eval_num,
  BitVec.ofNat_toNat, BitVec.setWidth_eq] at *)

/-- The bits that the blocks look at, from the three fields that the decoder of the spec looks at. -/
theorem fields {w : Word} : let o := w.extractLsb' 0 7; let f := w.extractLsb' 12 3; let g := w.extractLsb' 25 7
    w.extractLsb' 2 5 = o.extractLsb' 2 5 ∧ w.extractLsb' 0 2 = o.extractLsb' 0 2 ∧ w.getLsbD 2 = o.getLsbD 2 ∧
    w.getLsbD 3 = o.getLsbD 3 ∧ w.getLsbD 4 = o.getLsbD 4 ∧ w.getLsbD 5 = o.getLsbD 5 ∧ w.getLsbD 6 = o.getLsbD 6 ∧
    w.getLsbD 12 = f.getLsbD 0 ∧ w.getLsbD 13 = f.getLsbD 1 ∧ w.getLsbD 14 = f.getLsbD 2 ∧ w.getLsbD 30 = g.getLsbD 5 ∧
    (w.extractLsb' 25 5 ++ BitVec.extractLsb' 31 1 w = 0#6 ↔ g = 0#7 ∨ g = 32#7) := by
  refine ⟨by by_bits, by by_bits, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, ?_⟩
  rw [show w.extractLsb' 25 5 = (w.extractLsb' 25 7).extractLsb' 0 5 by by_bits,
    show w.extractLsb' 31 1 = (w.extractLsb' 25 7).extractLsb' 6 1 by by_bits]
  generalize w.extractLsb' 25 7 = g
  revert g
  decide

theorem legal_decodes {w : Word} (h : is isLegal w) : decodeRV32I w ≠ none := by
  flags
  simp only [@fields w] at h
  simp only [decodeRV32I]
  revert h
  generalize w.extractLsb' 25 7 = g, w.extractLsb' 12 3 = f, w.extractLsb' 0 7 = o
  generalize w.getLsbD 8 = x, w.getLsbD 21 = y
  intro h
  have codes : ∀ o : BitVec 7, o.extractLsb' 0 2 = 3#2 → o = o.extractLsb' 2 5 ++ 3#2 := by decide
  have ho := codes o (by simp at h; exact h.1)
  split
  case h_10 =>
    simp at h
    rcases h.2 with (((((((h | h) | h) | h) | h) | h) | h) | h) | h <;> simp [h] at ho <;> contradiction
  all_goals
    clear ho codes
    by_cases h₀ : g = 0#7
    · subst h₀
      rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    by_cases h₁ : g = 32#7
    · subst h₁
      rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all
    rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

/-- **What a legal instruction does.** -/
theorem effect {w : Word} (h : is isLegal w) : ∃ dec, decodeRV32I w = some dec ∧ ∀ pc a b, act pc a b dec =
    if is isLd w || is isSt w then .mem (memReq (funct3 w) (is isSt w) (a + of imm w) b)
      ⟨pc + 4#32, if is isSt w then 0#5 else Insn.rd w, funct3 w, (a + of imm w).extractLsb' 0 2⟩
    else .write (Insn.next w pc a b) (if is isBr w then 0#5 else Insn.rd w)
      (if is isBr w then 0#32 else Insn.value w pc a b) := by
  have hd := legal_decodes h
  have hs := @shape w
  clear h
  simp only [Insn.next, Insn.value, Insn.op, Insn.arg, imm_eq, offset_eq]
  flags
  simp only [@fields w] at *
  revert hd hs
  fun_cases decodeRV32I w <;> intro hd hs <;> try contradiction
  all_goals
    simp only [Option.some.injEq, forall_eq', Datapath.Shape] at hs
    simp +zetaDelta at hs
    simp [hs, act]
    try grind

/-! ## The unit that computes -/

variable {v : Nat → Nat → Bool} {n : Nat}

/-- What comes in at the top. -/
theorem filled {f : Exp 1} {w : Word} {σ} : (if f.on σ then BitVec.allOnes 16 else 0#16) ++ w = (f.eval σ ++ w).signExtend 48 := by
  rw [Exp.eval_bit]
  cases f.on σ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> by_bits

theorem ending_eq {w : Exp 32} {k : Exp 4} {turn fill : Exp 1} (h : ∀ l ∈ ending n w k turn fill, l.Holds v) (t : Nat) :
    (ended n).eval (v t) = lastShift (turn.eval (v t)) (fill.eval (v t)) (k.eval (v t)) (w.eval (v t)) := by
  simp only [ending, List.forall_mem_cons, Line.holds_word, Exp.mux8, Exp.mux4, Exp.eval_mux, Exp.on_part, Exp.eval_part, Exp.eval_cat,
    Exp.eval_rep, Exp.eval_rev, filled] at h
  simp only [h, lastShift]
  rw [Exp.eval_bit (c := turn)]
  generalize (fill.eval (v t) ++ w.eval (v t)).signExtend 48 = x
  generalize k.eval (v t) = k
  have : ∀ k : BitVec 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨
    k = 13 ∨ k = 14 ∨ k = 15 := by decide
  rcases this k with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases turn.on (v t) <;> simp <;> (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.getLsbD_reverse]; try grind)

theorem zero_append {p : BitVec 34} : (0#1 ++ p).toNat = p.toNat := by
  rw [BitVec.toNat_append]
  simp

/-- The two inputs of the adder make the sum of `Alu.lean`. -/
theorem total_eq {p q : BitVec 34} : (0#1 ++ p + (0#1 ++ q)).extractLsb' 0 34 = p + q := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, zero_append]
  omega

theorem filled16 {f : Exp 1} {w : BitVec 16} {σ} : (if f.on σ then BitVec.allOnes 16 else 0#16) ++ w = (f.eval σ ++ w).signExtend 32 := by
  rw [Exp.eval_bit]
  cases f.on σ <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> by_bits

theorem bit_at {w : Nat} {x : BitVec w} {k : Nat} : x.extractLsb' k 1 = .ofBool (x.getLsbD k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [show i = 0 by omega]

/-- What the lines of the unit say, for the operands `x` and `y`. -/
structure Unit' (σ : Nat → Bool) (n : Nat) (c : (c : Ctl) → Exp c.w) (x y link : Word) : Prop where
  add : (c .minus).on σ = false → (Alu2.sum n).eval σ = x + y
  sub : (c .minus).on σ = true → (Alu2.sum n).eval σ = x - y
  less : (c .minus).on σ = true → (Alu2.isLess n).on σ = if (c .uns).on σ then x.ult y else x.slt y
  more : (c .minus).on σ = true → (Alu2.isMore n).on σ = !(if (c .uns).on σ then x.ule y else x.sle y)
  result : (result n).eval σ = if (c .less).on σ then 0#31 ++ (Alu2.isLess n).eval σ
    else if (c .sum).on σ then (Alu2.sum n).eval σ else
      let y := if (c .minus).on σ then ~~~y else y
      if (c .right).on σ || (c .left).on σ then
        firstShift ((c .left).eval σ) (y.extractLsb' 4 1) ((c .alt).eval σ &&& ((c .right).eval σ &&& .ofBool x[31])) x
      else if (c .link).on σ then link else if (c .lui).on σ then y else if (c .both).on σ then x &&& y
      else if (c .either).on σ then x ||| y else x ^^^ y

theorem unit {c : (c : Ctl) → Exp c.w} {a b link : Exp 32} (h : ∀ l ∈ Alu2.lines n c a b link, l.Holds v) (t : Nat) {y : Word}
    (hb : b.eval (v t) = if (c .minus).on (v t) then ~~~y else y) :
    Unit' (v t) n c (a.eval (v t)) y (link.eval (v t)) := by
  simp only [Alu2.lines, List.forall_mem_cons, Line.holds_word, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := h
  have all : ((total n).eval (v t)).extractLsb' 0 34 =
      Alu.sum ((c .minus).eval (v t)) ((c .uns).eval (v t)) (a.eval (v t)) y := by
    rw [h₁]
    simp only [Exp.eval_add, Exp.eval_cat, Exp.eval_num, total_eq, hb, Exp.eval_mux, Alu.sum, Alu.wrap, Exp.eval_bit (c := c .minus),
      Exp.eval_bit (c := c .uns), Exp.eval_part, bit_at]
    by_cases m : (c .minus).on (v t) = true <;> by_cases u : (c .uns).on (v t) = true <;> simp [m, u] <;> exact total_eq
  have top : ((most n).eval (v t)).extractLsb' 32 1 =
      Alu.atMost ((c .minus).eval (v t)) ((c .uns).eval (v t)) (a.eval (v t)) y := by
    rw [h₂]
    simp only [Exp.eval_add, Exp.eval_cat, Exp.eval_num, hb, Exp.eval_mux, Alu.atMost, Exp.eval_bit (c := c .minus),
      Exp.eval_bit (c := c .uns), Exp.eval_part, bit_at]
    by_cases m : (c .minus).on (v t) = true <;> by_cases u : (c .uns).on (v t) = true <;> simp [m, u]
  have sum : (Alu2.sum n).eval (v t) = (((total n).eval (v t)).extractLsb' 0 34).extractLsb' 1 32 := by
    simp only [Alu2.sum, Exp.eval_part]
    by_bits
  have less : (Alu2.isLess n).on (v t) = (((total n).eval (v t)).extractLsb' 0 34)[33] := by
    simp [Alu2.isLess]
  have more : (Alu2.isMore n).on (v t) = !(((most n).eval (v t)).extractLsb' 32 1).getLsbD 0 := by
    simp [Alu2.isMore]
  rw [all] at sum less
  rw [top] at more
  refine ⟨fun e => ?_, fun e => ?_, fun e => ?_, fun e => ?_, ?_⟩
  · rw [sum, Exp.eval_bit, e, Alu.sum]
    simp [Alu.sum_add]
  · rw [sum, Exp.eval_bit, e, Alu.sum]
    simp [Alu.sum_sub]
  · rw [less, Exp.eval_bit, e, Exp.eval_bit]
    cases (c .uns).on (v t) <;> simp [Alu.sum, Alu.less_signed, Alu.less_unsigned, Alu.flip]
  · rw [more, Exp.eval_bit, e, Exp.eval_bit]
    cases (c .uns).on (v t) <;> simp [Alu.atMost_signed, Alu.atMost_unsigned]
  · simp only [h₅, h₄, h₃, Exp.mux4, Exp.eval_mux, Exp.eval_cat, Exp.eval_rep, filled16]
    simp only [Alu2.fill, Exp.eval_num, hb, Exp.on_or, Exp.on_and, Exp.on_part, Exp.eval_and, Exp.eval_or, Exp.eval_xor,
      Exp.eval_part, Exp.eval_rev, firstShift, bit_at, Exp.eval_bit (c := c .left), ofBool_eq_one]
    generalize hy : (if (c .minus).on (v t) = true then ~~~y else y) = z
    split <;> try rfl
    split <;> try rfl
    by_cases r : (c .right).on (v t) = true <;> by_cases l : (c .left).on (v t) = true <;> simp [r, l]

/-- The control bits are those of the instruction `w`. -/
def Controls (σ : Nat → Bool) (c : (c : Ctl) → Exp c.w) (w : Word) : Prop :=
  ∀ k, (c k).eval σ = (ctl (given w) k).eval fun _ => false

/-- The bits that `ctl` looks at, from the kind of the instruction and `funct3`. -/
theorem op_bits {w : Word} : let p := w.extractLsb' 2 5; let f := w.extractLsb' 12 3
    w.getLsbD 2 = p.getLsbD 0 ∧ w.getLsbD 3 = p.getLsbD 1 ∧ w.getLsbD 4 = p.getLsbD 2 ∧ w.getLsbD 5 = p.getLsbD 3 ∧
    w.getLsbD 6 = p.getLsbD 4 ∧ w.getLsbD 12 = f.getLsbD 0 ∧ w.getLsbD 13 = f.getLsbD 1 ∧ w.getLsbD 14 = f.getLsbD 2 ∧
    w.extractLsb' 12 2 = f.extractLsb' 0 2 := by
  refine ⟨by simp, by simp, by simp, by simp, by simp, by simp, by simp, by simp, by by_bits⟩

/-- The two halves of each shift. -/
theorem shifts {x y : Word} :
    lastShift 1#1 0#1 (y.extractLsb' 0 4) (firstShift 1#1 (y.extractLsb' 4 1) 0#1 x) = x <<< (y.extractLsb' 0 5).toNat ∧
    lastShift 0#1 0#1 (y.extractLsb' 0 4) (firstShift 0#1 (y.extractLsb' 4 1) 0#1 x) = x >>> (y.extractLsb' 0 5).toNat ∧
    lastShift 0#1 (.ofBool x[31]) (y.extractLsb' 0 4) (firstShift 0#1 (y.extractLsb' 4 1) (.ofBool x[31]) x) =
      x.sshiftRight (y.extractLsb' 0 5).toNat := by
  simp only [shift_halves, Alu.shift_zero, Alu.shift_sign, Alu.shift_left, ite_true, BitVec.reduceEq, ite_false, and_self]

theorem one_bit {b : Bool} : 0#31 ++ BitVec.ofBool b = if b then 1#32 else 0#32 := by cases b <;> rfl

section

variable {σ : Nat → Bool} {c : (c : Ctl) → Exp c.w} {x b link w pc : Word}

/-- **The unit computes what an arithmetic instruction, `lui`, `auipc` or a jump writes.**  The second half of a
shift is done by `lastShift`. -/
theorem value_unit (u : Unit' σ n c x (Insn.arg w b) link) (hc : Controls σ c w) (legal : is isLegal w)
    (mem : is isLd w = false ∧ is isSt w = false ∧ is isBr w = false)
    (hl : link = if is isAuipc w then pc + of offset w else pc + 4#32) :
    lastShift ((c .left).eval σ) ((c .alt).eval σ &&& ((c .right).eval σ &&& .ofBool x[31]))
      (if (c .late).on σ then (Insn.arg w b).extractLsb' 0 4 else 0#4) ((result n).eval σ) = Insn.value w pc x b := by
  obtain ⟨add, sub, less, -, res⟩ := u
  have k := fun k => hc k
  rw [res]
  have h₁ := Exp.bit_inj.mp (hc .minus)
  have h₂ := Exp.bit_inj.mp (hc .uns)
  have h₃ := Exp.bit_inj.mp (hc .alt)
  have h₄ := Exp.bit_inj.mp (hc .both)
  have h₅ := Exp.bit_inj.mp (hc .either)
  have h₆ := Exp.bit_inj.mp (hc .sum)
  have h₇ := Exp.bit_inj.mp (hc .less)
  have h₈ := Exp.bit_inj.mp (hc .right)
  have h₉ := Exp.bit_inj.mp (hc .left)
  have h₁₀ := Exp.bit_inj.mp (hc .lui)
  have h₁₁ := Exp.bit_inj.mp (hc .link)
  have h₁₂ := Exp.bit_inj.mp (hc .late)
  clear k hc res
  simp only [Exp.eval_bit (c := c .left), Exp.eval_bit (c := c .alt), Exp.eval_bit (c := c .right), Exp.eval_bit (c := Alu2.isLess n)]
  simp only [Insn.value]
  have lui : is isLui w = true → Insn.arg w b = of imm w := fun h => by
    simp only [Insn.arg]
    flags
    simp only [@op_bits w] at *
    simp at h
    simp [h]
  generalize Insn.arg w b = y at *
  rw [Insn.op]
  generalize of imm w = im, of offset w = off at *
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p, w.getLsbD 30 = alt at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at legal mem lui
  obtain ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ := legal
  case inl.inr | inr =>
    obtain ⟨rfl, h⟩ := h
    rcases Alu.f3_cases (w.extractLsb' 12 3) with f | f | f | f | f | f | f | f <;> cases alt <;>
      simp [f] at * <;> simp [*, no_shift, shifts, aluOp, execAluOp, one_bit, -BitVec.extractLsb'_toNat]
  all_goals simp [h] at * <;> simp [*, no_shift]

end

section

variable {σ : Nat → Bool} {c : (c : Ctl) → Exp c.w} {x b link w pc : Word}

/-- If nothing is left to do, the word is complete. -/
theorem value_now (u : Unit' σ n c x (Insn.arg w b) link) (hc : Controls σ c w) (legal : is isLegal w)
    (mem : is isLd w = false ∧ is isSt w = false ∧ is isBr w = false)
    (hl : link = if is isAuipc w then pc + of offset w else pc + 4#32) (late : (c .late).on σ = false) :
    (result n).eval σ = Insn.value w pc x b := by
  have h := value_unit u hc legal mem hl
  have h₁ := Exp.bit_inj.mp (hc .left)
  have h₂ := Exp.bit_inj.mp (hc .late)
  have left : (c .left).on σ = false := by
    flags
    simp only [@op_bits w] at *
    rcases Alu.f3_cases (w.extractLsb' 12 3) with f | f | f | f | f | f | f | f <;> simp [f] at * <;> simp_all
  simpa [late, Exp.eval_bit (c := c .left), left, no_shift] using h

/-- The sum is the address of a load or a store, and the goal of an indirect jump. -/
theorem address (u : Unit' σ n c x (Insn.arg w b) link) (hc : Controls σ c w)
    (h : is isLd w || is isSt w || is isJalr w) :
    (Alu2.sum n).eval σ = x + of imm w ∧ (is isJalr w = false → (result n).eval σ = x + of imm w) := by
  have h₁ := Exp.bit_inj.mp (hc .minus)
  have h₆ := Exp.bit_inj.mp (hc .sum)
  have h₇ := Exp.bit_inj.mp (hc .less)
  have arg : Insn.arg w b = of imm w := by
    simp only [Insn.arg]
    flags
    simp only [@op_bits w] at *
    simp at h
    rcases h with (h | h) | h <;> simp [h]
  rw [arg] at u
  obtain ⟨add, -, -, -, res⟩ := u
  generalize of imm w = im at *
  flags
  simp only [@op_bits w] at *
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with (h | h) | h <;> simp [h] at * <;> simp [*]

/-- **A branch**: `t` is `testL`, `e` is `testE`. -/
theorem branch (u : Unit' σ n c x (Insn.arg w b) link) (hc : Controls σ c w) (legal : is isLegal w)
    (h : is isBr w) : (((Alu2.isLess n).on σ && w.getLsbD 14 || !(Alu2.isLess n).on σ && !(Alu2.isMore n).on σ && !w.getLsbD 14)
      ^^ w.getLsbD 12) = execBranch (branchOp (funct3 w)) x b := by
  have same : (x.ule b && !x.ult b) = (x == b) := by
    have := @BitVec.toNat_inj _ x b
    simp only [BitVec.ule, BitVec.ult]
    grind
  have same' : (x.sle b && !x.slt b) = (x == b) := by
    have := @BitVec.toInt_inj _ x b
    simp only [BitVec.sle, BitVec.slt]
    grind
  have differ : (x.slt b || !x.sle b) = !(x == b) := by simp [← same', Bool.or_comm]
  have h₁ := Exp.bit_inj.mp (hc .minus)
  have h₂ := Exp.bit_inj.mp (hc .uns)
  have arg : Insn.arg w b = b := by
    simp only [Insn.arg]
    flags
    simp only [@op_bits w] at *
    simp at h
    simp [h]
  rw [arg] at u
  obtain ⟨-, -, less, more, -⟩ := u
  flags
  simp only [@op_bits w] at *
  simp only [decide_eq_true_eq] at h
  rcases Alu.f3_cases (w.extractLsb' 12 3) with f | f | f | f | f | f | f | f <;>
    simp [h, f] at * <;> simp [*, branchOp, execBranch, bne, Bool.and_comm]

end

/-! ## Bytes -/

/-- The word to store. -/
theorem placed_eq {d : Exp 32} {f : Exp 3} {o : Exp 2} {σ} :
    (placed d f o).eval σ = d.eval σ <<< (shift (f.eval σ) (o.eval σ)).toNat := by
  simp only [placed, shift, Exp.mux4, Exp.eval_mux, Exp.on_part, Exp.eval_cat, Exp.eval_part, Exp.eval_num]
  rcases offs (o.eval σ) with h | h | h | h <;> cases (f.eval σ).getLsbD 1 <;> simp [h] <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi; simp; try grind)

/-- Which bytes to store. -/
theorem places_eq {f : Exp 3} {o : Exp 2} {σ} : (places f o).eval σ = lanes (f.eval σ) (o.eval σ) := by
  simp only [places, lanes, Exp.eval_cat, Exp.eval_or, Exp.eval_and, Exp.eval_part, bit_at, Exp.eval_bit (c := Exp.eq _ _), Exp.on_eq,
    Exp.eval_lit]
  rcases offs (o.eval σ) with h | h | h | h <;> cases (f.eval σ).getLsbD 1 <;> cases (f.eval σ).getLsbD 0 <;> simp [h]

theorem bits_append {k m n i : Nat} {a : BitVec k} {b : BitVec m} {c : BitVec n} : (a ++ (b ++ c)).getLsbD i =
    if i < n then c.getLsbD i else if i < m + n then b.getLsbD (i - n) else a.getLsbD (i - (m + n)) := by
  simp only [BitVec.getLsbD_append]
  grind

theorem bit_ite {k i : Nat} {p : Prop} [Decidable p] {a b : BitVec k} :
    (if p then a else b).getLsbD i = if p then a.getLsbD i else b.getLsbD i := by split <;> rfl

/-- What a load takes from the answer of the memory. -/
theorem takes_eq {d : Exp 32} {f : Exp 3} {o : Exp 2} (h : ∀ l ∈ takes n d f o, l.Holds v) (t : Nat) {a r} :
    (taken n).eval (v t) = (Pend.mk a r (f.eval (v t)) (o.eval (v t))).value (d.eval (v t)) := by
  simp only [takes, List.forall_mem_cons] at h
  obtain ⟨h₁, h₂, -⟩ := h
  rw [Line.holds_bit] at h₁
  rw [Line.holds_word] at h₂
  simp only [h₂, h₁, Pend.value, shift, Exp.mux4, Exp.eval_mux, Exp.on_mux, Exp.on_part, Exp.on_or, Exp.on_and, Exp.on_not, Exp.on_xor,
    Exp.on_eq, Exp.eval_cat, Exp.eval_rep, Exp.eval_part, Exp.eval_num, Exp.eval_lit]
  generalize d.eval (v t) = d
  clear h₁ h₂
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rcases offs (o.eval (v t)) with h | h | h | h <;> cases (f.eval (v t)).getLsbD 1 <;> cases (f.eval (v t)).getLsbD 0 <;>
    simp only [h, bits_append, bit_ite, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_extractLsb',
      BitVec.getLsbD_cons, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero] <;>
    simp <;> grind

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.effect
#print axioms Graphiti.AtomicActions.Rv32.Dual.value_unit
#print axioms Graphiti.AtomicActions.Rv32.Dual.branch
#print axioms Graphiti.AtomicActions.Rv32.Dual.takes_eq
