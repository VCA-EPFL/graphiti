/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Ports

@[expose] public section

/-!
# Movers of actions, from movers of calls

The bridge (`refines_cm_of_movers`) asks how each internal rule of the spec
moves past each port.  Here such a fact about a rule is reduced to facts about
its calls, and a fact about a call of a product to the component it touches:

- `fire_moves`, `moves_fire`: an action moves past an event if each of its
  calls does;
- `moves_product_left/right/cross`: calls of different components always move.

So for a rule and a port, only the calls on the port's own component are left.
-/

namespace Graphiti

/-! `ref` on a constructor only: unfolding `Ev.ref` would also open `x.ref`. -/

theorem Ev.ref_inp {Ident : Type _} {p : InternalPort Ident} {v} : (Ev.inp p v).ref = .inp p := rfl

theorem Ev.ref_out {Ident : Type _} {p : InternalPort Ident} {v} : (Ev.out p v).ref = .out p := rfl

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _} {m : Module Ident S} {cm : CM Ident}

theorem evFires_moves {o : List (Ev Ident)} {r : RelInt S} (h : ∀ x ∈ o, Moves (m.evStep x) r) :
    Moves (m.evFires o) r := by
  induction o with
  | nil => rintro s _ t rfl hr; exact ⟨t, hr, rfl⟩
  | cons x o ih =>
    rintro s s₁ s₂ ⟨u, hx, ho⟩ hr
    obtain ⟨u', hr', ho'⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ _ _ ho hr
    obtain ⟨u'', hr'', hx'⟩ := h x List.mem_cons_self _ _ _ hx hr'
    exact ⟨u'', hr'', _, hx', ho'⟩

theorem moves_evFires {o : List (Ev Ident)} {r : RelInt S} (h : ∀ x ∈ o, Moves r (m.evStep x)) :
    Moves r (m.evFires o) := by
  induction o with
  | nil => rintro s t _ hr rfl; exact ⟨s, rfl, hr⟩
  | cons x o ih =>
    rintro s s₁ s₂ hr ⟨u, hx, ho⟩
    obtain ⟨u', hx', hr'⟩ := h x List.mem_cons_self _ _ _ hr hx
    obtain ⟨u'', ho', hr''⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _ _ _ hr' ho
    exact ⟨u'', ⟨_, hx', ho'⟩, hr''⟩

theorem mem_ports_of_perm {a : Action Ident} {vs : List (Σ T : Type, T)} {o : List (Ev Ident)}
    (hl : vs.length = a.length) (hp : o.Perm (a.events vs)) {x} (hx : x ∈ o) : x.ref ∈ a.ports := by
  rw [← a.events_ref hl]
  simpa using ⟨x, hp.subset hx, rfl⟩

/-- An action moves past `r` if each of its calls does. -/
theorem fire_moves {a : Action Ident} {r : RelInt S}
    (h : ∀ p ∈ a.ports, ∀ x : Ev Ident, x.ref = p → Moves (m.evStep x) r) : Moves (m.fire cm a) r := by
  rintro s s₁ s₂ ⟨vs, hl, o, hp, ho, hf⟩ hr
  obtain ⟨t, hr', hf'⟩ :=
    evFires_moves (fun x hx => h _ (mem_ports_of_perm hl hp hx) x rfl) _ _ _ hf hr
  exact ⟨t, hr', vs, hl, o, hp, ho, hf'⟩

/-- `r` moves past an action if it moves past each of its calls. -/
theorem moves_fire {a : Action Ident} {r : RelInt S}
    (h : ∀ p ∈ a.ports, ∀ x : Ev Ident, x.ref = p → Moves r (m.evStep x)) : Moves r (m.fire cm a) := by
  rintro s s₁ s₂ hr ⟨vs, hl, o, hp, ho, hf⟩
  obtain ⟨t, hf', hr'⟩ :=
    moves_evFires (fun x hx => h _ (mem_ports_of_perm hl hp hx) x rfl) _ _ _ hr hf
  exact ⟨t, ⟨vs, hl, o, hp, ho, hf'⟩, hr'⟩

section Product

variable {J K : Type _} {m₁ : Module Ident J} {m₂ : Module Ident K} {x y : Ev Ident}

/-- Calls of different components always move past each other. -/
theorem moves_product_cross (h : m₁.owns x.ref ≠ m₁.owns y.ref) :
    Moves ((m₁.product m₂).evStep x) ((m₁.product m₂).evStep y) := by
  rintro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ hx hy
  simp only [evStep_product, Prod.exists] at *
  cases h₁ : m₁.owns x.ref <;> cases h₂ : m₁.owns y.ref <;>
    simp [h₁, h₂] at h hx hy ⊢ <;> grind

theorem moves_product_left (hx : m₁.owns x.ref) (hy : m₁.owns y.ref)
    (h : Moves (m₁.evStep x) (m₁.evStep y)) :
    Moves ((m₁.product m₂).evStep x) ((m₁.product m₂).evStep y) := by
  rintro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
  simp only [evStep_product, Prod.exists, hx, hy, if_true] at *
  obtain ⟨a', h₃, h₄⟩ := h _ _ _ h₁.1 h₂.1
  exact ⟨a', b, ⟨h₃, rfl⟩, h₄, h₁.2.trans h₂.2⟩

theorem moves_product_right (hx : m₁.owns x.ref = false) (hy : m₁.owns y.ref = false)
    (h : Moves (m₂.evStep x) (m₂.evStep y)) :
    Moves ((m₁.product m₂).evStep x) ((m₁.product m₂).evStep y) := by
  rintro ⟨a, b⟩ ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h₁ h₂
  simp only [evStep_product, Prod.exists, hx, hy, Bool.false_eq_true, if_false] at *
  obtain ⟨b', h₃, h₄⟩ := h _ _ _ h₁.1 h₂.1
  exact ⟨a, b', ⟨h₃, rfl⟩, h₄, h₁.2.trans h₂.2⟩

end Product

end Module

end Graphiti

#print axioms Graphiti.Module.fire_moves
#print axioms Graphiti.Module.moves_fire
#print axioms Graphiti.Module.moves_product_cross
