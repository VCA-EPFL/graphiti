/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Bridge
public import Graphiti.Projects.AtomicActions.Congruence

@[expose] public section

/-!
# Designs: the rule language

A `Design` is what a Bluespec module is, on top of Graphiti modules:

- a `body`: the submodules, side by side (`Module.product`);
- `rules`: atomic actions over the submodules' methods.

Its meaning, `Design.denote`, is `body.addActions rules`: each rule becomes one
internal step, and every port a rule uses becomes internal.  The ports no rule
uses stay visible: they are the design's methods.

The main theorem is **substitution** (`Design.refines`, `Design.refines_product`):
replacing submodules by implementations that refine them relative to their
conflict matrices is sound, as long as every rule is allowed by the matrix
(`Design.Schedulable`).  Since the result is again a `⊑[cm]` refinement, designs
nest: a design can be a submodule of a larger design.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

/-- Method `m` of submodule instance `n`. -/
abbrev port (n m : String) : InternalPort String := ⟨.internal n, m⟩

/-- Lookup in a one-port map; used by the primitives' datasheets. -/
theorem find?_single {β} {k p : InternalPort String} {x : β} :
    (AssocList.cons k x .nil).find? p = if k = p then some x else none := by
  by_cases h : k = p
  · subst h; simp
  · rw [AssocList.find?_cons_neq h]; simp [h]

/-- A design: submodules side by side, and atomic rules over their methods. -/
structure Design (Ident : Type _) (S : Type _) where
  body : Module Ident S
  rules : List (Action Ident)

namespace Design

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}

/-- The module a design denotes. -/
def denote (d : Design Ident S) : Module Ident S := d.body.addActions d.rules

/-- Every rule is allowed by the matrix: each of its ports may fire before the
ports that follow it. -/
def Schedulable (cm : CM Ident) (rules : List (Action Ident)) : Prop :=
  ∀ a ∈ rules, a.ports.Pairwise cm

theorem denote_internals {d : Design Ident S} :
    d.denote.internals = d.rules.map d.body.fireAction ++ d.body.internals := rfl

/-- The methods of a design are the body's ports that no rule uses. -/
theorem evStep_denote {d : Design Ident S} {e : Ev Ident} {s s'} :
    d.denote.evStep e s s' ↔
      ¬ e.ref.HiddenBy (d.rules.flatMap Action.inputs) (d.rules.flatMap Action.outputs)
        ∧ d.body.evStep e s s' := by
  simp [denote, Module.addActions, Module.evStep_hide]

/-- **Substitution.**  Implementing the body against the matrix implements the
design, and the matrix still holds for the design's methods. -/
theorem refines {cm : CM Ident} {bi : Module Ident I} {bs : Module Ident S} {rules : List (Action Ident)}
    (h : bi ⊑[cm] bs) (hs : Schedulable cm rules) :
    (Design.mk bi rules).denote ⊑[cm] (Design.mk bs rules).denote :=
  Module.refines_cm_addActions h hs

/-- **Substitution, two submodules.**  Implement each submodule against its own
matrix; the rules are checked against the combined matrix. -/
theorem refines_product {I₁ S₁ I₂ S₂ : Type _}
    {i₁ : Module Ident I₁} {s₁ : Module Ident S₁} {i₂ : Module Ident I₂} {s₂ : Module Ident S₂}
    {cm₁ cm₂ : CM Ident} {rules : List (Action Ident)}
    (h₁ : i₁ ⊑[cm₁] s₁) (h₂ : i₂ ⊑[cm₂] s₂) (hs : Schedulable (CM.sum s₁.owns cm₁ cm₂) rules) :
    (Design.mk (i₁.product i₂) rules).denote ⊑[CM.sum s₁.owns cm₁ cm₂]
      (Design.mk (s₁.product s₂) rules).denote := by
  have h := Module.refines_cm_product h₁ h₂
  obtain ⟨_, _⟩ := h₁
  rw [Module.owns_eq (imod := i₁) (smod := s₁)] at h
  exact refines h hs

end Design

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Design.refines
#print axioms Graphiti.AtomicActions.Design.refines_product
