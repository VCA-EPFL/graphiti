/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickLines
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Issue

/-!
# The 200 MHz processor: its queue

Everything that the queue knows of an instruction moves in the same way (`moves_eq`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool}

set_option maxRecDepth 100000

/-- What the place `i` gets: `v` is in the queue, and `e₀`, `e₁` are the new ones. -/
def next' {α : Type} (σ : Nat → Bool) (i : Nat) (v : Nat → α) (e₀ e₁ : α) : α :=
  if i < 2 then
    if leave.on σ then
      if (if i = 0 then Fast.rest0.on σ else Fast.rest1.on σ) then if Fast.two.on σ then v (i + 2) else v (i + 1)
      else if (if i = 0 then Fast.first0.on σ else Fast.first1.on σ) then e₀ else e₁
    else if (full.eval σ).getLsbD i then v i else if (if i = 0 then Fast.firstF0.on σ else Fast.firstF1.on σ) then e₀ else e₁
  else if (if i = 2 then Fast.new2.on σ else Fast.new3.on σ) then if (if i = 2 then Fast.one2.on σ else Fast.one3.on σ) then e₁ else e₀
  else if (if i = 2 then Fast.one2.on σ else Fast.one3.on σ) then v 3 else v i

/-- The registers of the queue. -/
structure Moves' (σ σ' : Nat → Bool) : Prop where
  both : both.on σ = ((full.eval σ).getLsbD 1 && ((more 1 .jR).on σ && (more 1 .jK).on σ))
  enter : enter.on σ = (here.on σ && room.on σ && !goal.on σ)
  room : room.on σ = !(full.eval σ).getLsbD 2
  full : full.eval σ' = if goal.on σ then 0#4 else (mux leave (Dual.more rest) (Dual.more full)).eval σ
  fields : ∀ i < 4, ∀ f ≠ Fld.joins, (queue i f).eval σ' = next' σ i (fun i => (queue i f).eval σ) ((ent0 f).eval σ) ((ent1 f).eval σ)
  bits : ∀ i < 4, ∀ f, (more i f).eval σ' = next' σ i (fun i => (more i f).eval σ) ((of W0 f).eval σ) ((of W1 f).eval σ)

theorem moves_eq {α : Type} (h : ∀ l ∈ lines, l.At σ σ') {n : Nat} (hn : n ≤ 4) (hf : full.eval σ = bar n) {v : Nat → α} {e₀ e₁ : α}
    {i : Nat} (hi : i < 4) :
    next' σ i v e₀ e₁ = if i < n - leaves σ then v (i + leaves σ) else if i = n - leaves σ ∧ hereK0.on σ then e₀ else e₁ := by
  have s := kept h (g := Fast.shape) [6150] (by simp only [Fast.lines, List.mem_append]; grind [in_old]) (by decide +kernel)
  have a := (parts h).2.2.2.1
  sift [Fast.shape] at s
  read [Exp.eval_mux, firstFree, Exp.eval_and, Exp.eval_not, Exp.eval_cat, Exp.eval_part, Exp.eval_num, hf] at s
  read [arrive', Exp.eval_part, hf] at a
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b, t⟩ := a.2
  rw [← b] at t
  simp only [next', leaves, t, hf]
  clear h a hf t
  by_cases l : leave.on σ = true <;> by_cases k : hereK0.on σ = true <;> by_cases c : both.on σ = true <;>
    interval_cases i <;> interval_cases n <;> simp [c, bar] at b <;> simp [s, l, k, c, b, bar]

theorem moves' (h : ∀ l ∈ lines, l.At σ σ') : Moves' σ σ' := by
  have p := parts h
  keep a : arrive [arrive] without [1183, 1184, 1100, 1179, 1180, 1181] from h
  keep s : held [held, slotLines, Fld.all, show List.range 4 = [0, 1, 2, 3] from rfl] without ([1709, 1704, 1341] ++ (held.map Line.key).filter fun k => 1500 ≤ k && k < 1700) from h
  have r := p.2.2.2.2.2.2.2.2.2.2.2.2
  have j := p.2.2.2.1
  have q := p.2.2.2.2.1
  have m := p.2.2.2.2.2.1
  read [arrive'] at j
  read [loop, Exp.eval_part] at r
  simp only [← Exp.bit_inj] at s
  simp only [places', predecoded, Mores, List.map_cons, List.map_nil, List.forall_mem_append, List.forall_mem_flatMap, List.mem_range, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, lowPlace, highPlace, moreLow, moreHigh, Line.at_wire, Line.at_reg, low', mux4, Exp.eval_mux, Exp.on_part] at q m
  obtain ⟨m, m'⟩ := m
  refine ⟨?_, a.1, r.2.2.2.2.1, ?_, fun i hi f hf => ?_, fun i hi f => ?_⟩
  · grind
  · have f : full'.eval σ = (rep 4 (~~~goal) &&& mux leave (Dual.more rest) (Dual.more full)).eval σ := by simp only [s]
    have f' : full.eval σ' = full'.eval σ := by simp only [s]
    rw [f', f, Exp.eval_and, Exp.eval_rep]
    cases h : goal.on σ <;> simp only [Exp.on_not, h, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
      BitVec.allOnes_and, BitVec.zero_and]
  · clear a r j m m' h p
    interval_cases i <;> cases f <;> first | exact absurd rfl hf | simp [s, q, next']
  · replace m' := m' i hi
    clear a r j q s h p
    interval_cases i <;> cases f <;> simp [m, m', next']

/-- The places that are full. -/
theorem full_step (m : Moves' σ σ') {n : Nat} (hn : n ≤ 4) (hf : full.eval σ = bar n) (hk : enter.on σ → hereK0.on σ ∨ hereK1.on σ) :
    full.eval σ' = if goal.on σ then 0#4 else bar (n - leaves σ + enters σ) := by
  have b := m.both
  have e := m.enter
  have r := m.room
  rw [m.full]
  rw [hf] at b r
  simp only [leaves, enters, Exp.eval_mux, Dual.more, firstFree, rest, Exp.eval_and, Exp.eval_rep, Exp.eval_or, Exp.eval_cat, Exp.eval_part,
    Exp.eval_not, Exp.eval_num, Exp.on_and, hf]
  clear m hf
  have he : enter.on σ → room.on σ := by grind
  clear e
  generalize goal.on σ = g, leave.on σ = l, both.on σ = c, enter.on σ = e, hereK0.on σ = k₀, hereK1.on σ = k₁, room.on σ = q,
    ((more 1 .jR).on σ && (more 1 .jK).on σ) = u at *
  revert g l c e k₀ k₁ u q
  interval_cases n <;> decide

/-! ## What the circuit finds out about a word that arrives -/

theorem about_eq {k : Nat} {i : Exp 32} {g : Exp 1} (h : ∀ l ∈ about k i g, l.At σ σ') :
    ((illA k).on σ || (illB k).on σ) = !is isLegal (i.eval σ) ∧ (uses1 k).on σ = is uses₁ (i.eval σ) ∧ (uses2 k).on σ = is uses₂ (i.eval σ) ∧
    (wr' k).on σ = is writes (i.eval σ) ∧ (is isLegal (i.eval σ) → (usesB k).on σ = (is uses₂ (i.eval σ) && !is isSt (i.eval σ))) ∧ (unitOf' k).on σ = (uS i g).on σ := by
  read [about] at h
  have F := flags_on (σ := σ) i
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, -, -, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆⟩ := h
  refine ⟨?_, by rw [h₁₄]; exact F.2.2.2.2.2.2.2.1, by rw [h₁₅]; exact F.2.2.2.2.2.2.2.2.1, ?_, ?_, h₁₀⟩
  · simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉]
    clear h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆ F
    flags
    obtain ⟨w, e⟩ : ∃ w, i.eval σ = w := ⟨_, rfl⟩
    simp only [e]
    have two : w.getLsbD 0 = (w.extractLsb' 0 2).getLsbD 0 ∧ w.getLsbD 1 = (w.extractLsb' 0 2).getLsbD 1 := by simp
    simp only [@op_bits w, two]
    generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = f, w.extractLsb' 0 2 = q, w.getLsbD 8 = b₁, w.getLsbD 21 = b₂, w.getLsbD 30 = b₃,
      w.extractLsb' 25 5 ++ BitVec.extractLsb' 31 1 w = l
    generalize decide (l = 0#6) = z
    revert p f q b₁ b₂ b₃ z
    decide +kernel
  · rw [h₁₃, h₁₂, h₁₁, ← writes_on]
    simp only [writes, Exp.on_and, Exp.on_not, Exp.on_part, Exp.on_any, Exp.eval_part, Bool.and_comm]
  · intro legal
    rw [h₁₆]
    revert legal
    simp only [uB']
    flags
    obtain ⟨w, e⟩ : ∃ w, i.eval σ = w := ⟨_, rfl⟩
    simp only [e, @op_bits w, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
    rintro ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ <;> simp [h]

/-- Of a legal instruction. -/
theorem unit_legal {i : Exp 32} {g : Exp 1} (h : is isLegal (i.eval σ)) : (uS i g).on σ = withGuess usesUnit (i.eval σ) (g.on σ) ∧
    (lS i g).on σ = withGuess isLast (i.eval σ) (g.on σ) := by
  rw [unit_eq, last_eq]
  simp only [uS, lS]
  revert h
  flags
  obtain ⟨w, e⟩ : ∃ w, i.eval σ = w := ⟨_, rfl⟩
  simp only [e, @op_bits w]
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = f
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rintro ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ <;> simp [h]

theorem split5 : ∀ a b : BitVec 5, a = b ↔ a.extractLsb' 3 2 = b.extractLsb' 3 2 ∧ a.extractLsb' 1 2 = b.extractLsb' 1 2 ∧ a.extractLsb' 0 1 = b.extractLsb' 0 1 := by
  decide +kernel

theorem meets_eq {k : Nat} {rd : Exp 5} {w : Exp 1} {i : Exp 32} (h : ∀ l ∈ meets k rd w i, l.At σ σ') {r : BitVec 5} {v : Word}
    (hr : rd.eval σ = r) (hv : i.eval σ = v) : (hits k).on σ =
    (w.on σ && !v.getLsbD 2 && (decide (r = v.extractLsb' 15 5) || v.getLsbD 5 && decide (r = v.extractLsb' 20 5))) := by
  subst hr hv
  read [meets, Exp.eval_part] at h
  simp only [h, split5 (rd.eval σ)]
  clear h
  grind

/-- **The two halves of "it may run in the same cycle as the instruction before it".** -/
theorem fits_joins {i : Exp 32} {g u l : Exp 1} {r : BitVec 5} {x : Bool} (f : (fits i g u l).on σ)
    (h : (x && !(i.eval σ).getLsbD 2 && (decide (r = (i.eval σ).extractLsb' 15 5) ||
      (i.eval σ).getLsbD 5 && decide (r = (i.eval σ).extractLsb' 20 5))) = false) :
    joinsOn r x (u.on σ) (l.on σ) (i.eval σ) (g.on σ) := by
  simp only [joinsOn]
  simp only [fits, uS] at f
  revert f h
  flags
  simp only [on_bit]
  obtain ⟨w, e⟩ : ∃ w, i.eval σ = w := ⟨_, rfl⟩
  have two : w.getLsbD 0 = (w.extractLsb' 0 2).getLsbD 0 ∧ w.getLsbD 1 = (w.extractLsb' 0 2).getLsbD 1 := by simp
  simp only [e, two, @op_bits w]
  have k : ∀ p : BitVec 5, (if p.getLsbD 4 then p.getLsbD 3 && !p.getLsbD 2 && !(p.getLsbD 1 ^^ p.getLsbD 0) else p.getLsbD 2 && !p.getLsbD 1) →
      p = 24#5 ∨ p = 27#5 ∨ p = 4#5 ∨ p = 5#5 ∨ p = 12#5 ∨ p = 13#5 := by decide
  have q : ∀ q : BitVec 2, q.getLsbD 0 → q.getLsbD 1 → q = 3#2 := by decide
  have k := k (w.extractLsb' 2 5)
  have q := q (w.extractLsb' 0 2)
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = v, w.extractLsb' 0 2 = t at *
  intro f h
  have : t = 3#2 := by grind
  subst this
  have k := k (by grind)
  rcases k with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases Alu.f3_cases v with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp at f h ⊢ <;> grind

end Graphiti.AtomicActions.Rv32.Dual.Quick
