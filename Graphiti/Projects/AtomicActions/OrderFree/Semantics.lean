/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Congruence

@[expose] public section

/-!
# Order-free action semantics (experimental)

The direction worked out in `notes/action-order.md`:
- the conflict matrix is the only source of order: an action fires its calls in
  *some* order that the matrix allows, and no order is fixed by hand;
- a wire is undirected: its two ends carry the same value, nothing more (W);
- an action that contradicts the matrix has no allowed order, so it never fires
  (void);
- commutation of conflict-free pairs is an optional property (`Commutes`), not
  a requirement.

This file holds the definitions and the generic lemmas used by `Litmus.lean`.
-/

namespace Graphiti

/-- Any order of `[a, b]` is `[a, b]` or `[b, a]`. -/
theorem List.perm_pair_iff {α : Type _} {a b : α} {o : List α} :
    o.Perm [a, b] ↔ o = [a, b] ∨ o = [b, a] := by
  classical
  constructor
  · intro h
    match o, h.length_eq with
    | [x, y], _ =>
      rw [List.cons_perm_iff_perm_erase] at h
      by_cases hx : x = a
      · subst hx
        simp_all
      · simp_all [List.erase_cons]
  · rintro (rfl | rfl)
    · simp
    · exact List.Perm.swap _ _ _

namespace CM

variable {Ident : Type _}

/-- A list of calls can be put in some allowed order only if every pair is
allowed one way or the other. -/
def Orderable (cm : CM Ident) (l : List (Ev Ident)) : Prop :=
  l.Pairwise (fun x y => cm x.ref y.ref ∨ cm y.ref x.ref)

theorem Admissible.orderable_of_perm {cm : CM Ident} {o l : List (Ev Ident)}
    (h : cm.Admissible o) (hp : o.Perm l) : cm.Orderable l :=
  (hp.pairwise_iff (fun h => Or.symm h)).mp (h.imp Or.inl)

/-- Ports that may never be together: conflict. -/
def writesBeforeReads : CM Ident
  | .inp _, .out _ => True
  | _, _ => False

end CM

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _}

/-- Order-free meaning of an action: one value per wire, and some order of its
calls that `cm` allows. -/
def fire (cm : CM Ident) (m : Module Ident S) (a : Action Ident) : RelInt S :=
  fun s s' => ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧
    ∃ o, o.Perm (a.events vs) ∧ cm.Admissible o ∧ m.evFires o s s'

/-- Conflict-free pairs commute.  An optional property, not a requirement. -/
def Commutes (cm : CM Ident) (m : Module Ident S) : Prop :=
  ∀ e f : Ev Ident, cm e.ref f.ref → cm f.ref e.ref → m.evFires [e, f] = m.evFires [f, e]

/-- **Void.** If the calls of an action cannot be ordered, it never fires. -/
theorem fire_void {cm : CM Ident} {m : Module Ident S} {a : Action Ident}
    (h : ∀ vs : List (Σ T : Type, T), vs.length = a.length → ¬ cm.Orderable (a.events vs))
    {s s'} : ¬ m.fire cm a s s' := by
  rintro ⟨vs, hl, o, hp, ha, -⟩
  exact h vs hl (ha.orderable_of_perm hp)

/-- An action with one wire fires its two calls in one of the two orders. -/
theorem fire_single {cm : CM Ident} {m : Module Ident S} {c : Connection Ident} {s s'} :
    m.fire cm [c] s s' ↔ ∃ v : Σ T : Type, T,
      (cm (.out c.output) (.inp c.input) ∧ m.evFires [.out c.output v, .inp c.input v] s s') ∨
      (cm (.inp c.input) (.out c.output) ∧ m.evFires [.inp c.input v, .out c.output v] s s') := by
  simp only [fire, List.length_cons, List.length_nil, exists_vals_succ, List.length_eq_zero_iff,
    exists_eq_left, Action.events, List.zipWith_cons_cons, List.zipWith_nil_right,
    List.singleton_append, List.perm_pair_iff]
  constructor
  · rintro ⟨v, o, ho, ha, hf⟩
    rcases ho with rfl | rfl <;> refine ⟨v, ?_⟩ <;> simp_all [CM.Admissible, Ev.ref]
  · rintro ⟨v, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩
    · exact ⟨v, _, Or.inl rfl, by simpa [CM.Admissible, Ev.ref] using hc, hf⟩
    · exact ⟨v, _, Or.inr rfl, by simpa [CM.Admissible, Ev.ref] using hc, hf⟩

section Product

variable {J K : Type _} {m₁ : Module Ident J} {m₂ : Module Ident K}

/-- On a product, an order splits into one order per side. -/
theorem fire_product {cm : CM Ident} {a : Action Ident} {x y x' y'} :
    (m₁.product m₂).fire cm a (x, y) (x', y') ↔
      ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ ∃ o, o.Perm (a.events vs) ∧
        cm.Admissible o ∧ m₁.evFires (o.filter (m₁.owns ·.ref)) x x' ∧
        m₂.evFires (o.filter (!m₁.owns ·.ref)) y y' := by
  simp [fire, evFires_product]

/-- On a product, each side fires its own calls in an order its part of the
matrix allows. -/
theorem fire_product_sides {cm : CM Ident} {a : Action Ident} {x y x' y'}
    (h : (m₁.product m₂).fire cm a (x, y) (x', y')) :
    ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ ∃ o₁ o₂,
      o₁.Perm ((a.events vs).filter (m₁.owns ·.ref)) ∧ cm.Admissible o₁ ∧ m₁.evFires o₁ x x' ∧
      o₂.Perm ((a.events vs).filter (!m₁.owns ·.ref)) ∧ cm.Admissible o₂ ∧ m₂.evFires o₂ y y' := by
  obtain ⟨vs, hl, o, hp, ha, h₁, h₂⟩ := fire_product.mp h
  exact ⟨vs, hl, _, _, hp.filter _, List.Pairwise.filter _ ha, h₁, hp.filter _,
    List.Pairwise.filter _ ha, h₂⟩

end Product

end Module

end Graphiti
