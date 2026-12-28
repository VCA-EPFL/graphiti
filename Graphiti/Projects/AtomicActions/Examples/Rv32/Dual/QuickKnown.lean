/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickReads

/-!
# The 200 MHz processor: which results the next pair needs

Each operand of the pair in front has four bits: whether its register is a result of the pair in the execute stage (`mr1`, `mr0`)
or in the finish stage (`md1`, `md0`).  They too are found out a cycle before.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' σ'' : Nat → Bool}

set_option maxRecDepth 100000

/-- The register `a` of an instruction: 0 the first, 1 and 2 the second. -/
def regAt (a : Nat) (w : Word) : BitVec 5 := if a = 0 then rs1 w else rs2 w
def useBit (a : Nat) : More := if a = 0 then .u1 else if a = 1 then .u2 else .uB

theorem hit_eq (h : ∀ l ∈ lines, l.At σ σ') {k a t : Nat} (hk : k < 6) (ha : a < 3) (ht : t < 6) : (hit' k a t).on σ =
    ((if k < 4 then (result' t).2.on σ else true) && (candM k (useBit a)).on σ && decide ((result' t).1.eval σ = regAt a ((cand k).eval σ))) := by
  have p := (parts h).2.2.2.2.2.2.1
  simp only [operands, List.forall_mem_append, matches', List.forall_mem_flatMap, List.mem_range] at p
  have u := used_eq h hk
  replace p := p.1.1.1.1.1.1.1
  have q := p k hk (min a 1) (by omega) t ht
  replace p := p k hk a ha t ht
  have sp := split5 ((result' t).1.eval σ) (regAt a ((cand k).eval σ))
  have on : (if k < 4 then (result' t).2 else 1).on σ = if k < 4 then (result' t).2.on σ else true := by split <;> simp
  have m : min (min a 1) 1 = min a 1 := by omega
  have n : min a 1 ≠ 2 := by omega
  simp only [n, ite_false, List.forall_mem_cons, Line.at_wire_bit, Exp.on_and, Exp.on_eq, Exp.eval_part, eqH, eqM, eqL, m] at p q
  simp only [hit', eqH, eqM, eqL, Exp.on_and, p, q, on]
  clear p q on
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  all_goals simp [regAt, useBit, u, rs1, rs2] at sp ⊢
  all_goals grind

/-- The result `t` is the register `a` of the instruction `w`, and it has the bit `u`. -/
def near (σ : Nat → Bool) (t a : Nat) (w : Word) (u : Bool) : Bool := (result' t).2.on σ && (u && decide ((result' t).1.eval σ = regAt a w))

theorem known_eq (h : ∀ l ∈ lines, l.At σ σ') {n i a c u v : Nat} {z keeps : Exp 1} (hi : i < 2) (ha : a < 3) (hu : u < 6) (hv : v < 6) (hc : v ≠ 0)
    (k : ∀ l ∈ known n i a c u v z keeps, l.At σ σ') :
    z.on σ' = if leave.on σ then (u = 0 → Fast.two.on σ) && near σ u a ((queue i .insn).eval σ') ((more i (useBit a)).on σ')
      else keeps.on σ && near σ v a ((queue i .insn).eval σ') ((more i (useBit a)).on σ') := by
  have o := (parts h).2.2.2.2.2.2.1
  simp only [operands, List.forall_mem_append, List.forall_mem_map, List.mem_range] at o
  have res := o.1.1.1.1.1.1.2
  simp only [Line.at_wire_bit] at res
  have m := moves' h
  have F := fun t => in_front m hi (fun w u _ => near σ t a w u) (useBit a) (useBit a)
  have H := fun k hk t => hit_eq (t := t) h (k := k) hk ha
  simp only [← F]
  clear F m
  read [known] at k
  have pick : ∀ {c : Prop} [Decidable c] {x y : Exp 1}, (if c then x else y).on σ = if c then x.on σ else y.on σ := by
    intro c _ x y
    split <;> rfl
  simp only [k, near, res u hu, res v hv, hc, pick, Exp.on_and, Exp.on_mux, ite_false]
  rw [H i (by omega) v hv, H (i + 2) (by omega) u hu, H (i + 1) (by omega) u hu, H 4 (by decide) u hu, H 5 (by decide) u hu, H 4 (by decide) v hv, H 5 (by decide) v hv]
  clear k H res o
  simp only [next', hi, show i < 4 by omega, show i + 2 < 4 by omega, show i + 1 < 4 by omega, ite_true, show ¬4 < 4 by decide, show ¬5 < 4 by decide, ite_false, Bool.true_and]
  by_cases zero : u = 0
  · subst zero
    simp only [ite_true, true_implies]
    cases leave.on σ <;> cases Fast.two.on σ <;> simp <;> grind
  · simp only [zero, ite_false, false_implies]
    grind

/-- **The four bits of an operand.** -/
theorem knowns_eq (h : ∀ l ∈ lines, l.At σ σ') {n i a : Nat} (hi : i < 2) (ha : a < 3) (k : ∀ l ∈ knowns n i a, l.At σ σ')
    {w : Word} (hw : (queue i .insn).eval σ' = w) {b : Bool} (hb : (more i (useBit a)).on σ' = b) :
    (mr1 n).on σ' = (if leave.on σ then Fast.two.on σ && near σ 0 a w b else near σ 2 a w b) ∧
    (mr0 n).on σ' = (if leave.on σ then near σ 1 a w b else near σ 3 a w b) ∧
    (md1 n).on σ' = (if leave.on σ then near σ 2 a w b else !moves.on σ && near σ 4 a w b) ∧
    (md0 n).on σ' = (if leave.on σ then near σ 3 a w b else !moves.on σ && near σ 5 a w b) := by
  subst hw hb
  simp only [knowns, List.forall_mem_append] at k
  obtain ⟨⟨⟨k₁, k₂⟩, k₃⟩, k₄⟩ := k
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using known_eq h hi ha (by decide) (by decide) (by decide) k₁
  · simpa using known_eq h hi ha (by decide) (by decide) (by decide) k₂
  · simpa using known_eq h hi ha (by decide) (by decide) (by decide) k₃
  · simpa using known_eq h hi ha (by decide) (by decide) (by decide) k₄

end Graphiti.AtomicActions.Rv32.Dual.Quick
