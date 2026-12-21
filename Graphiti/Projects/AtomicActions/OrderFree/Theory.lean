/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.OrderFree.Semantics

@[expose] public section

/-!
# Commutation: order irrelevance and compositionality

`Commutes cm m` (conflict-free pairs commute) is optional
(`notes/action-order.md`, Q2).  When it holds:

- **Order irrelevance** (`Commutes.evFires_eq`): all allowed orders of a bag of
  calls have the same effect, so an action is computed in any one allowed order
  (`Commutes.fireEv_iff`).  Without it, an action may be nondeterministic in
  its order (`Litmus.twoDeqs`).
- **Compositionality**: `Commutes` holds for a product whose sides have it
  (`Commutes.product`), and for any module under a matrix without
  conflict-free pairs (`Commutes.of_noCF`).  So it is proved at the leaves
  only (option (iii) of the note).
-/

namespace Graphiti

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _}
variable {cm : CM Ident} {m : Module Ident S}

/-- Two calls that commute can be swapped in front of any continuation. -/
theorem evFires_swap {e f : Ev Ident} (h : m.evFires [e, f] = m.evFires [f, e])
    (X : List (Ev Ident)) : m.evFires (e :: f :: X) = m.evFires (f :: e :: X) := by
  funext s s'
  rw [show e :: f :: X = [e, f] ++ X from rfl, show f :: e :: X = [f, e] ++ X from rfl]
  simp only [evFires_append, h]

/-- A call moves to the front past calls it is conflict-free with. -/
theorem Commutes.evFires_bubble (hc : m.Commutes cm) {l r : List (Ev Ident)} {b : Ev Ident}
    (h : ∀ z ∈ l, cm z.ref b.ref ∧ cm b.ref z.ref) :
    m.evFires (l ++ b :: r) = m.evFires (b :: (l ++ r)) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h
    rw [List.cons_append, List.cons_append, ← evFires_swap (hc z b h.1.1 h.1.2)]
    funext s s'
    simp [ih h.2]

/-- **Order irrelevance.**  Under `Commutes`, any two allowed orders of the
same calls have the same effect. -/
theorem Commutes.evFires_eq (hc : m.Commutes cm) {o₁ o₂ : List (Ev Ident)} (hp : o₁.Perm o₂)
    (h₁ : cm.Admissible o₁) (h₂ : cm.Admissible o₂) : m.evFires o₁ = m.evFires o₂ := by
  induction o₂ generalizing o₁ with
  | nil => simp_all
  | cons b o₂ ih =>
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (hp.symm.subset List.mem_cons_self)
    have hp' : (l ++ r).Perm o₂ := (List.perm_middle.symm.trans hp).cons_inv
    simp only [CM.Admissible, List.pairwise_append, List.pairwise_cons] at h₁ h₂
    rw [hc.evFires_bubble (fun z hz => ⟨h₁.2.2 z hz b List.mem_cons_self,
      h₂.1 z (hp'.subset (List.mem_append_left r hz))⟩)]
    funext s s'
    simp only [evFires_cons]
    rw [ih hp' (by simp only [CM.Admissible, List.pairwise_append]; grind) h₂.2]

/-- **One allowed order is enough.**  Under `Commutes`, a bag of calls fires
exactly as any one of its allowed orders. -/
theorem Commutes.fireEv_iff (hc : m.Commutes cm) {E o : List (Ev Ident)} (hp : o.Perm E)
    (ho : cm.Admissible o) {s s'} : m.fireEv cm E s s' ↔ m.evFires o s s' := by
  constructor
  · rintro ⟨o', hp', ho', hf⟩
    rwa [hc.evFires_eq (hp'.trans hp.symm) ho' ho] at hf
  · intro hf
    exact ⟨o, hp, ho, hf⟩

/-- Computing an action in the order it is written, when that order is
allowed. -/
theorem Commutes.fireEv_self (hc : m.Commutes cm) {E : List (Ev Ident)} (ho : cm.Admissible E)
    {s s'} : m.fireEv cm E s s' ↔ m.evFires E s s' :=
  hc.fireEv_iff (List.Perm.refl E) ho

/-- A module's commutation carries over to any sum matrix whose own part is
the module's matrix: the other calls never fire on it. -/
theorem Commutes.sum_left {cm₁ cm₂ : CM Ident} (hc : m.Commutes cm₁) :
    m.Commutes (CM.sum m.owns cm₁ cm₂) := by
  intro e f hef hfe
  cases he : m.owns e.ref <;> cases hf : m.owns f.ref <;> simp [CM.sum_iff, he, hf] at hef hfe
  all_goals first
    | exact hc e f hef hfe
    | funext s s'; simp [evStep_of_not_owns, he, hf]

/-- A matrix without conflict-free pairs: commutation holds for every module. -/
theorem Commutes.of_noCF (h : ∀ x y, cm x y → cm y x → False) : m.Commutes cm :=
  fun e f hef hfe => (h _ _ hef hfe).elim

/-- A stricter matrix has fewer conflict-free pairs. -/
theorem Commutes.mono {cm' : CM Ident} (hle : ∀ x y, cm' x y → cm x y) (hc : m.Commutes cm) :
    m.Commutes cm' :=
  fun e f hef hfe => hc e f (hle _ _ hef) (hle _ _ hfe)

section Product

variable {J K : Type _} {m₁ : Module Ident J} {m₂ : Module Ident K}

/-- **Compositionality.**  A product commutes under the sum of its sides'
matrices: calls of different sides touch disjoint state, and calls of one side
commute by that side's property. -/
theorem Commutes.product {cm₁ cm₂ : CM Ident} (h₁ : m₁.Commutes cm₁) (h₂ : m₂.Commutes cm₂) :
    (m₁.product m₂).Commutes (CM.sum m₁.owns cm₁ cm₂) := by
  intro e f hef hfe
  funext ⟨a, c⟩ ⟨a', c'⟩
  rw [eq_iff_iff, evFires_product, evFires_product]
  cases he : m₁.owns e.ref <;> cases hf : m₁.owns f.ref <;>
    simp only [List.filter_cons, List.filter_nil, he, hf, Bool.not_true, Bool.not_false,
      Bool.false_eq_true, ↓reduceIte] <;> simp [CM.sum_iff, he, hf] at hef hfe
  · rw [h₂ e f hef hfe]
  · rw [h₁ e f hef hfe]

end Product

/-! ## Directed wires are a stricter matrix

Directed wires (D) add one constraint to (W): the output of a wire fires
before its input.  That is just a stricter matrix, `cm.directed a`, so (D) is
(W) read against another matrix, and the matrix stays the only source of
order.  When `cm` already orients every wire of the action (registers read
before write, pipeline FIFOs), (D) and (W) coincide.  When `cm` allows an
input before the output wired to it, (D) removes exactly the orders that make
a loop (`Litmus.copy_bypass_directed`).  Port-level: a port used by two wires
gets both constraints. -/

/-- `cm`, minus "an input before the output wired to it in `a`". -/
def _root_.Graphiti.CM.directed (cm : CM Ident) (a : Action Ident) : CM Ident :=
  fun x y => cm x y ∧ ∀ c ∈ a, ¬ (x = .inp c.input ∧ y = .out c.output)

/-- What fires with directed wires fires with undirected wires. -/
theorem fire_of_directed {a : Action Ident} {s s'} (h : m.fire (cm.directed a) a s s') :
    m.fire cm a s s' := by
  obtain ⟨vs, hl, o, hp, ho, hf⟩ := h
  exact ⟨vs, hl, o, hp, ho.imp (fun h => h.1), hf⟩

/-- If `cm` never lets an input of the action come before the output wired to
it, directed and undirected wires are the same matrix. -/
theorem directed_eq {a : Action Ident} (h : ∀ c ∈ a, ¬ cm (.inp c.input) (.out c.output)) :
    cm.directed a = cm := by
  funext x y
  simp only [CM.directed, eq_iff_iff]
  grind

end Module

end Graphiti

#print axioms Graphiti.Module.Commutes.evFires_eq
#print axioms Graphiti.Module.Commutes.fireEv_iff
#print axioms Graphiti.Module.Commutes.product
#print axioms Graphiti.Module.fire_of_directed
#print axioms Graphiti.Module.directed_eq
