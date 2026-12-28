/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickOperand

/-!
# The 200 MHz processor: what the two units compute

A shift is by 0, 8, 16 or 24 places in the execute stage, and by at most 7 in the finish stage.  In `Dual` it is by 0 or 16, then by at
most 15.  The rest of a unit computes the same.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Exp (mux mux4 mux8 rep lit)
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool}

set_option maxRecDepth 100000

theorem net_bit {n w i : Nat} (hi : i < w) : ((Exp.net n w).eval σ).getLsbD i = σ (n + i) := by
  simp only [Exp.eval, Nets.eval, evalBitsW_getLsbD, bus_length, hi]
  simp [bus]

theorem net_congr {τ : Nat → Bool} {n w : Nat} (h : ∀ i < w, σ (n + i) = τ (n + i)) : (Exp.net n w).eval σ = (Exp.net n w).eval τ := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [net_bit hi, net_bit hi, h i hi]

/-! ## The units of `Dual` -/

/-- The control bits as numbers. -/
def lits (σ : Nat → Bool) (c : (c : Ctl) → Exp c.w) : (c : Ctl) → Exp c.w := fun k => .lit _ ((c k).eval σ).toNat

theorem lits_eval {τ : Nat → Bool} {c : (c : Ctl) → Exp c.w} (k : Ctl) : (lits σ c k).eval τ = (c k).eval σ := by simp [lits]
theorem lits_on {τ : Nat → Bool} {c : (c : Ctl) → Exp c.w} : (lits σ c .minus).on τ = (c .minus).on σ ∧
    (lits σ c .uns).on τ = (c .uns).on σ ∧
    (lits σ c .alt).on τ = (c .alt).on σ ∧
    (lits σ c .both).on τ = (c .both).on σ ∧
    (lits σ c .either).on τ = (c .either).on σ ∧
    (lits σ c .sum).on τ = (c .sum).on σ ∧
    (lits σ c .less).on τ = (c .less).on σ ∧
    (lits σ c .right).on τ = (c .right).on σ ∧
    (lits σ c .left).on τ = (c .left).on σ ∧
    (lits σ c .lui).on τ = (c .lui).on σ ∧
    (lits σ c .link).on τ = (c .link).on σ ∧
    (lits σ c .late).on τ = (c .late).on σ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Exp.bit_inj.mp (lits_eval _)

/-- **The unit of `Dual` for the same operands.**  It has the same sum and the same comparisons. -/
theorem alu {n : Nat} {c : (c : Ctl) → Exp c.w} {a b e : Exp 32} {y link : Word}
    (h : ∀ l ∈ Alu2.lines n c a b e, l.key = n ∨ l.key = n + 35 → l.At σ σ') (hb : b.eval σ = if (c .minus).on σ then ~~~y else y) :
    ∃ τ, Unit' τ n (lits σ c) (a.eval σ) y link ∧ (Alu2.sum n).eval τ = (Alu2.sum n).eval σ ∧ (Alu2.isLess n).on τ = (Alu2.isLess n).on σ ∧
      (Alu2.isMore n).on τ = (Alu2.isMore n).on σ := by
  obtain ⟨h₁, h₂⟩ : (total n ::= ((0 : Exp 1) ++ (mux (c .uns) 0 (a.bit 31) ++ (a ++ (1 : Exp 1)))) + ((0 : Exp 1) ++ (mux (c .uns) 1 (b.bit 31) ++ (b ++ c .minus)))).At σ σ' ∧
      (most n ::= (mux (c .uns) 0 (a.bit 31) ++ a) + (mux (c .uns) 1 (b.bit 31) ++ b)).At σ σ' :=
    ⟨h _ (by simp [Alu2.lines]) (.inl rfl), h _ (by simp [Alu2.lines]) (.inr rfl)⟩
  let shift := (c .right).on σ || (c .left).on σ
  let turned : Word := if (c .left).on σ then (a.eval σ).reverse else a.eval σ
  let L : Word := if (c .link).on σ then link else if (c .lui).on σ then b.eval σ else if (c .both).on σ then a.eval σ &&& b.eval σ
    else if (c .either).on σ then a.eval σ ||| b.eval σ else a.eval σ ^^^ b.eval σ
  let W : Word := if shift then if (b.eval σ).getLsbD 4 then (if (c .alt).on σ && ((c .right).on σ && (a.eval σ).getLsbD 31) then BitVec.allOnes 16 else 0#16) ++ turned.extractLsb' 16 16
    else turned else L
  let R : Word := if (c .less).on σ then 0#31 ++ (Alu2.isLess n).eval σ else if (c .sum).on σ then (Alu2.sum n).eval σ else W
  let τ : Nat → Bool := fun m => if n + 68 ≤ m ∧ m < n + 100 then L.getLsbD (m - (n + 68)) else if n + 100 ≤ m ∧ m < n + 132 then W.getLsbD (m - (n + 100))
    else if n + 132 ≤ m ∧ m < n + 164 then R.getLsbD (m - (n + 132)) else σ m
  have t : (total n).eval τ = (total n).eval σ := net_congr fun i hi => by simp only [τ]; grind
  have m : (most n).eval τ = (most n).eval σ := net_congr fun i hi => by simp only [τ]; grind
  have l : (logic n).eval τ = L := BitVec.eq_of_getLsbD_eq fun i hi => by rw [logic, net_bit hi]; simp only [τ]; grind
  have w : (word n).eval τ = W := BitVec.eq_of_getLsbD_eq fun i hi => by rw [word, net_bit hi]; simp only [τ]; grind
  have r : (result n).eval τ = R := BitVec.eq_of_getLsbD_eq fun i hi => by rw [result, net_bit hi]; simp only [τ]; grind
  refine ⟨τ, ?_, by simp only [Alu2.sum, Exp.eval_part, t], by simp only [Alu2.isLess, Exp.on_part, t], by simp only [Alu2.isMore, Exp.on_not, Exp.on_part, m]⟩
  clear_value τ
  have := unit (σ := τ) (σ' := τ) (n := n) (c := lits σ c) (a := given (a.eval σ)) (b := given (b.eval σ)) (link := given link) (y := y) ?_ ?_
  · simpa only [eval_given] using this
  · simp only [Alu2.lines, List.forall_mem_cons, Line.at_wire, t, m, l, w, r]
    rw [Line.at_wire] at h₁ h₂
    simp only [Exp.mux4, Alu2.fill, Alu2.isLess, Alu2.sum, Exp.eval_mux, Exp.eval_cat, Exp.eval_add, Exp.eval_num, Exp.eval_part, Exp.eval_rep, Exp.eval_rev, eval_given, Exp.on_part,
      Exp.on_or, Exp.on_and, lits_on, lits_eval, Exp.eval_and, Exp.eval_or, Exp.eval_xor, t]
    refine ⟨h₁, h₂, rfl, ?_, by simp only [R, Alu2.isLess, Alu2.sum, Exp.eval_part, w], by simp⟩
    simp only [W, shift, turned, l, L]
    clear * -
    cases (c .right).on σ <;> cases (c .left).on σ <;> simp
  · rw [eval_given, hb, lits_on.1]

/-! ## Shifts -/

/-- The first half of a shift: by 0, 8, 16 or 24 places. -/
def farShift (left : Bool) (far : BitVec 2) (f : BitVec 1) (x : Word) : Word :=
  ((f ++ if left then x.reverse else x).sshiftRight (8 * far.toNat)).extractLsb' 0 32

/-- **Both ways to shift give the same.** -/
theorem shift_quick {left : Bool} {f : BitVec 1} {x y : Word} :
    lastShift (.ofBool left) f (0#1 ++ y.extractLsb' 0 3) (farShift left (y.extractLsb' 3 2) f x) =
      lastShift (.ofBool left) f (y.extractLsb' 0 4) (firstShift (.ofBool left) (y.extractLsb' 4 1) f x) := by
  rw [shift_halves]
  simp only [lastShift, farShift, ofBool_eq_one]
  generalize (if left then x.reverse else x) = x
  have key : (BitVec.signExtend 48 (f ++ ((f ++ x).sshiftRight (8 * (y.extractLsb' 3 2).toNat)).extractLsb' 0 32) >>> (0#1 ++ y.extractLsb' 0 3).toNat).extractLsb' 0 32 =
      ((f ++ x).sshiftRight (y.extractLsb' 0 5).toNat).extractLsb' 0 32 := by
    have front : (0#1 ++ y.extractLsb' 0 3).toNat = (y.extractLsb' 0 3).toNat := by
      rw [BitVec.toNat_append]
      simp
    rw [front]
    have parts : (y.extractLsb' 0 5).toNat = (y.extractLsb' 0 3).toNat + 8 * (y.extractLsb' 3 2).toNat := by
      simp [Nat.shiftRight_eq_div_pow]
      omega
    have small : (y.extractLsb' 0 3).toNat < 8 := by
      simp
      omega
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [parts]
    generalize (y.extractLsb' 0 3).toNat = n, (y.extractLsb' 3 2).toNat = m at *
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, bit33]
    grind
  rw [key]

/-! ## The units -/

/-- A control bit of the instruction `w`. -/
abbrev bitOf' (w : Word) (k : Ctl) : Bool := ((ctl (given w) k).eval fun _ => false).getLsbD 0

/-- The control bits that the units of this circuit have beside those of `Dual`: `fn` chooses the operation, `side` one of the other words. -/
structure Copied (σ : Nat → Bool) (w : Word) (shifts side none : Exp 1) (fn : Exp 2) : Prop where
  shifts : shifts.on σ = (bitOf' w .right || bitOf' w .left)
  side : side.on σ = (bitOf' w .link || bitOf' w .less || bitOf' w .right || bitOf' w .left)
  none : none.on σ = (bitOf' w .less || bitOf' w .right || bitOf' w .left)
  fn₁ : (fn.eval σ).getLsbD 1 = (bitOf' w .lui || !bitOf' w .sum && bitOf' w .both)
  fn₀ : (fn.eval σ).getLsbD 0 = (bitOf' w .lui || !bitOf' w .sum && bitOf' w .either)

/-- Which control bits come together, except for a branch. -/
theorem ctl_kinds {w : Word} (h : is isLegal w) (br : is isBr w = false) : (bitOf' w .right → bitOf' w .left = false) ∧
    (bitOf' w .right || bitOf' w .left → bitOf' w .less = false ∧ bitOf' w .sum = false ∧ bitOf' w .minus = false ∧ bitOf' w .late) ∧
    (bitOf' w .less → bitOf' w .sum = false) ∧ (bitOf' w .link → bitOf' w .sum = false ∧ bitOf' w .less = false) ∧
    (bitOf' w .sum → bitOf' w .lui = false ∧ bitOf' w .link = false) ∧
    (bitOf' w .link = false → bitOf' w .sum = false → bitOf' w .less = false → bitOf' w .right = false → bitOf' w .left = false → bitOf' w .minus = false) ∧
    (bitOf' w .late → bitOf' w .right || bitOf' w .left || is isLd w) ∧ (bitOf' w .both → bitOf' w .either = false) := by
  have e : ∀ k, bitOf' w k = ((ctl (given w) k).eval fun _ => false).getLsbD 0 := fun k => rfl
  have on : ∀ e : Exp 1, (e.eval fun _ => false).getLsbD 0 = e.on fun _ => false := fun _ => rfl
  simp only [bitOf', on]
  clear e on
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p, w.getLsbD 30 = alt at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_false_iff_not] at h br
  obtain ⟨-, ((((((((⟨⟨rfl, -⟩, -⟩ | ⟨rfl, -⟩) | ⟨rfl, -⟩) | rfl) | rfl) | ⟨rfl, -⟩) | ⟨rfl, -⟩) | ⟨rfl, -⟩) | ⟨rfl, -⟩)⟩ := h
  all_goals generalize w.extractLsb' 12 3 = f at *
  all_goals rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at br ⊢

/-- **One of the two units**: it computes from the word `b`, before that is inverted. -/
structure Unit₂ (σ : Nat → Bool) (n : Nat) (c : (c : Ctl) → Exp c.w) (shifts side none : Exp 1) (fn : Exp 2) (a b : Exp 32) (low : Exp 1) : Prop where
  other : (Quick.other n).eval σ = if side.on σ then if none.on σ then 0#32 else linkWord.eval σ
    else if (fn.eval σ).getLsbD 1 then if (fn.eval σ).getLsbD 0 then b.eval σ else a.eval σ &&& b.eval σ
      else if (fn.eval σ).getLsbD 0 then a.eval σ ||| b.eval σ else a.eval σ ^^^ b.eval σ
  far : (Quick.far n).eval σ = if shifts.on σ then farShift ((c .left).on σ) ((b.eval σ).extractLsb' 3 2) ((Alu2.fill c a).eval σ) (a.eval σ) else 0#32
  first : low.on σ = if (c .less).on σ then (Alu2.isLess n).on σ else ((Quick.other n).eval σ).getLsbD 0
  result : (Dual.result n).eval σ = (Quick.far n).eval σ ||| quick σ n (c .sum) low

theorem far_eq {s l f : Exp 1} {a b : Exp 32} : (rep 32 s &&& mux4 (b.bit 4) (b.bit 3) (mux l a.rev a) (rep 8 f ++ (mux l a.rev a).part 8 24)
      (rep 16 f ++ (mux l a.rev a).part 16 16) (rep 24 f ++ (mux l a.rev a).part 24 8)).eval σ =
    if s.on σ then farShift (l.on σ) ((b.eval σ).extractLsb' 3 2) (f.eval σ) (a.eval σ) else 0#32 := by
  simp only [Exp.mux4, Exp.eval_and, Exp.eval_mux, Exp.eval_cat, Exp.eval_part, Exp.eval_rep, Exp.eval_rev, Exp.on_part, farShift, Exp.eval_bit (c := f)]
  have e : ((b.eval σ).extractLsb' 3 2).toNat = (if (b.eval σ).getLsbD 4 then 2 else 0) + if (b.eval σ).getLsbD 3 then 1 else 0 := by
    generalize b.eval σ = b
    rw [show b.getLsbD 3 = (b.extractLsb' 3 2).getLsbD 0 by simp, show b.getLsbD 4 = (b.extractLsb' 3 2).getLsbD 1 by simp]
    generalize b.extractLsb' 3 2 = c
    revert c
    decide
  rw [e]
  generalize (if l.on σ then (a.eval σ).reverse else a.eval σ) = x
  cases s.on σ <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.zero_and, BitVec.allOnes_and]
  cases (b.eval σ).getLsbD 4 <;> cases (b.eval σ).getLsbD 3 <;> cases f.on σ <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    (apply BitVec.eq_of_getLsbD_eq; intro i hi
     simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
     grind)

theorem units₂ (h : ∀ l ∈ others, l.At σ σ') : Unit₂ σ alu0 (ctlOf 0) shifts0 side0 none0 fn0 (keep opA0) (keep opB0) low0 ∧
    Unit₂ σ alu1 (ctlOf 1) shifts1 side1 none1 fn1 (keep opA1) (keep opB1) low1 := by
  simp only [others, logics, List.forall_mem_append, List.forall_mem_cons, Line.at_wire, ite_true, one_ne_zero, ite_false] at h
  obtain ⟨⟨⟨o₀, f₀, -⟩, ⟨o₁, f₁, -⟩⟩, l₀, l₁, -, -, -, -, r₀, r₁, -⟩ := h
  rw [far_eq] at f₀ f₁
  rw [Exp.bit_inj] at l₀ l₁
  simp only [Exp.mux4, Exp.eval_mux, Exp.eval_and, Exp.eval_or, Exp.eval_xor, Exp.eval_num, Exp.on_part, Exp.on_mux] at o₀ o₁ l₀ l₁
  simp only [Exp.eval_or, Exp.eval_cat, Exp.eval_mux, Exp.eval_part] at r₀ r₁
  refine ⟨⟨o₀, f₀, l₀, r₀⟩, o₁, f₁, l₁, r₁⟩

/-- The control bits, as conditions. -/
theorem controls {c : (c : Ctl) → Exp c.w} {w : Word} (h : Controls σ c w) : (c .minus).on σ = bitOf' w .minus ∧
    (c .uns).on σ = bitOf' w .uns ∧
    (c .alt).on σ = bitOf' w .alt ∧
    (c .both).on σ = bitOf' w .both ∧
    (c .either).on σ = bitOf' w .either ∧
    (c .sum).on σ = bitOf' w .sum ∧
    (c .less).on σ = bitOf' w .less ∧
    (c .right).on σ = bitOf' w .right ∧
    (c .left).on σ = bitOf' w .left ∧
    (c .lui).on σ = bitOf' w .lui ∧
    (c .link).on σ = bitOf' w .link ∧
    (c .late).on σ = bitOf' w .late := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> refine Exp.bit_inj.mp (h _)

/-- The lowest bit needs no carry. -/
theorem low_bit {x y : Word} : (x ^^^ y).getLsbD 0 = (x + y).getLsbD 0 ∧ (x ^^^ y).getLsbD 0 = (x - y).getLsbD 0 := by
  have odd : ∀ z : Word, z.getLsbD 0 = decide (z.toNat % 2 = 1) := by simp [BitVec.getLsbD, Nat.testBit_zero]
  rw [BitVec.getLsbD_xor, odd, odd, odd, odd, BitVec.toNat_add, BitVec.toNat_sub]
  have := y.isLt
  constructor <;> rcases Nat.mod_two_eq_zero_or_one x.toNat with a | a <;> rcases Nat.mod_two_eq_zero_or_one y.toNat with b | b <;> simp [a, b] <;> omega

/-- **What the unit writes**: a shift is finished by `lastShift` with the three low bits of the second operand. -/
theorem value_quick {n : Nat} {c : (c : Ctl) → Exp c.w} {shifts side none low : Exp 1} {fn : Exp 2} {a a' b e m : Exp 32} {w y pc r : Word}
    (q : Unit₂ σ n c shifts side none fn a b low) (k : Copied σ w shifts side none fn) (hc : Controls σ c w) (legal : is isLegal w)
    (mem : is isLd w = false ∧ is isSt w = false ∧ is isBr w = false) (hy : y = Insn.arg w r) (hb : b.eval σ = y)
    (ha : a'.eval σ = a.eval σ) (h : ∀ l ∈ Alu2.lines n c a' e m, l.key = n ∨ l.key = n + 35 → l.At σ σ') (he : e.eval σ = if (c .minus).on σ then ~~~y else y)
    (hl : bitOf' w .link → linkWord.eval σ = if is isAuipc w then pc + Dual.of offset w else pc + 4#32) :
    lastShift ((c .left).eval σ) ((Alu2.fill c a).eval σ) (0#1 ++ if (c .late).on σ then y.extractLsb' 0 3 else 0#3) ((result n).eval σ) = Insn.value w pc (a.eval σ) r ∧
    ((c .late).on σ = false → quick σ n (c .sum) low = Insn.value w pc (a.eval σ) r) := by
  obtain ⟨τ, u, s, l, -⟩ := alu (link := if is isAuipc w then pc + Dual.of offset w else pc + 4#32) h he
  rw [ha] at u
  have ct : Controls τ (lits σ c) w := fun k => by rw [lits_eval, hc k]
  subst hy
  have v := value_unit u ct legal mem rfl
  obtain ⟨add, sub, -, -, res⟩ := u
  obtain ⟨o, f, lo, r'⟩ := q
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈⟩ := ctl_kinds legal mem.2.2
  have c' := controls ct
  have d' := controls hc
  have fill : ∀ {τ} {c : (c : Ctl) → Exp c.w}, Controls τ c w → (Alu2.fill c a).eval τ = .ofBool (bitOf' w .alt && (bitOf' w .right && (a.eval τ).getLsbD 31)) := by
    intro τ c h
    rw [Exp.eval_bit]
    simp only [Alu2.fill, Exp.on_and, Exp.on_part, controls h]
  have bits : ∀ x y : Bool, BitVec.ofBool x &&& .ofBool y = .ofBool (x && y) := by decide
  simp only [c', s, Exp.eval_bit (c := lits σ c .left), Exp.eval_bit (c := lits σ c .right), Exp.eval_bit (c := lits σ c .alt), Exp.eval_bit (c := Alu2.isLess n), l, bits] at add sub res v
  simp only [d', g₁, g₂, g₃, g₄, g₅, fill hc, hb, quick] at o f lo r' ⊢
  simp only [Exp.eval_bit (c := c .left), Exp.eval_bit (c := low), d', lo, o] at r' ⊢
  clear c' d' fill g₁ g₂ g₃ g₄ g₅ hb o lo ct hc h he legal s l
  generalize a.eval σ = x, linkWord.eval σ = link, Insn.arg w r = y, (if is isAuipc w then pc + Dual.of offset w else pc + 4#32) = link' at *
  generalize Insn.value w pc x r = z at *
  have whole : ∀ z : Word, z.extractLsb' 1 31 ++ BitVec.ofBool (z.getLsbD 0) = z := by intro z; by_bits
  have top : x[31] = x.getLsbD 31 := by simp
  have none : (0#31 ++ BitVec.ofBool false : Word) = 0#32 := by decide
  have none' : (0#32).extractLsb' 1 31 = 0#31 := by decide
  have low₀ : (x ^^^ y).getLsbD 0 = ((Alu2.sum n).eval σ).getLsbD 0 := by
    cases m : bitOf' w .minus
    · rw [add m, low_bit.1]
    · rw [sub m, low_bit.2]
  clear add sub
  rw [top] at res v
  have ld := mem.1
  clear mem
  generalize (Alu2.sum n).eval σ = S, (Alu2.isLess n).on σ = L, (Dual.result n).eval τ = R, (Dual.result n).eval σ = R', (far n).eval σ = F at *
  generalize bitOf' w .right = right, bitOf' w .left = left, bitOf' w .less = less, bitOf' w .sum = sum, bitOf' w .minus = minus, bitOf' w .late = late,
    bitOf' w .lui = lui, bitOf' w .link = lnk, bitOf' w .both = both, bitOf' w .either = either, bitOf' w .alt = alt at *
  by_cases sh : (right || left) = true
  · obtain ⟨rfl, rfl, rfl, rfl⟩ := k₂ sh
    simp only [sh, Bool.or_true, Bool.or_assoc, ite_true, ite_false, Bool.false_eq_true] at res v f r' ⊢
    rw [whole, BitVec.or_zero, f] at r'
    rw [r', shift_quick, ← res, v]
    simp
  · have : right = false ∧ left = false ∧ late = false := by grind
    obtain ⟨rfl, rfl, rfl⟩ := this
    have ns : ∀ f w, lastShift (.ofBool false) f 0#4 w = w := fun _ _ => no_shift
    have z₀ : (0#1 ++ 0#3 : BitVec 4) = 0#4 := by decide
    simp only [Bool.or_false, ite_false, Bool.false_eq_true, Bool.false_and, Bool.and_false, ns, z₀, true_implies] at res v f r' ⊢
    rw [f, BitVec.zero_or] at r'
    rw [r', and_self, ← v, res]
    clear r' f v k₇ k₂ k₁ res
    cases less <;> cases sum <;> cases lnk <;> simp_all
    all_goals cases lui <;> cases both <;> cases either <;> simp_all

theorem place_kinds {w : Word} (h : is isLd w || is isSt w) : bitOf' w .right = false ∧ bitOf' w .left = false ∧ bitOf' w .less = false ∧
    bitOf' w .sum = true ∧ bitOf' w .minus = false ∧ bitOf' w .link = false ∧ bitOf' w .lui = false := by
  have on : ∀ e : Exp 1, (e.eval fun _ => false).getLsbD 0 = e.on fun _ => false := fun _ => rfl
  simp only [bitOf', on]
  clear on
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p at *
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | rfl <;> simp

/-- For a load or a store, the result is the address. -/
theorem place_quick {n : Nat} {c : (c : Ctl) → Exp c.w} {shifts side none low : Exp 1} {fn : Exp 2} {a a' b e m : Exp 32} {w r : Word}
    (q : Unit₂ σ n c shifts side none fn a b low) (k : Copied σ w shifts side none fn) (hc : Controls σ c w) (g : is isLd w || is isSt w)
    (hb : b.eval σ = Insn.arg w r) (ha : a'.eval σ = a.eval σ) (h : ∀ l ∈ Alu2.lines n c a' e m, l.key = n ∨ l.key = n + 35 → l.At σ σ')
    (he : e.eval σ = if (c .minus).on σ then ~~~Insn.arg w r else Insn.arg w r) : (result n).eval σ = (Alu2.sum n).eval σ := by
  obtain ⟨τ, ⟨add, -⟩, s, -⟩ := alu (link := 0#32) h he
  obtain ⟨o, f, lo, r'⟩ := q
  obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := k
  obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇⟩ := place_kinds g
  have d := controls hc
  have c' := lits_on (σ := σ) (c := c) (τ := τ)
  rw [s, ha] at add
  have add := add (c'.1.trans (d.1.trans k₅))
  simp only [k₁, k₂, k₃, k₄, k₆, k₇, d, g₁, g₂, g₃, g₄, g₅, quick, hb, Exp.eval_bit (c := low), lo, Bool.or_false, Bool.not_true, Bool.false_and, ite_true, ite_false,
    Bool.false_eq_true] at o f r'
  rw [r', f, o, BitVec.zero_or, low_bit.1, ← add]
  generalize (Alu2.sum n).eval σ = z
  by_bits

/-- The address of a load or a store, the goal of an indirect jump, and the tests of a branch. -/
theorem sum_quick {n : Nat} {c : (c : Ctl) → Exp c.w} {a a' e m : Exp 32} {w r : Word} (hc : Controls σ c w) (ha : a'.eval σ = a.eval σ)
    (h : ∀ l ∈ Alu2.lines n c a' e m, l.key = n ∨ l.key = n + 35 → l.At σ σ') (he : e.eval σ = if (c .minus).on σ then ~~~Insn.arg w r else Insn.arg w r) :
    (is isLd w || is isSt w || is isJalr w → (Alu2.sum n).eval σ = a.eval σ + Dual.of imm w) ∧
    (is isLegal w → is isBr w → (((Alu2.isLess n).on σ && w.getLsbD 14 || !(Alu2.isLess n).on σ && !(Alu2.isMore n).on σ && !w.getLsbD 14)
      ^^ w.getLsbD 12) = execBranch (branchOp (funct3 w)) (a.eval σ) r) := by
  obtain ⟨τ, u, s, l, m'⟩ := alu (link := 0#32) h he
  rw [ha] at u
  have ct : Controls τ (lits σ c) w := fun k => by rw [lits_eval, hc k]
  rw [← s, ← l, ← m']
  refine ⟨fun g => (address u ct g).1, branch u ct⟩

end Graphiti.AtomicActions.Rv32.Dual.Quick

#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.value_quick
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.sum_quick
