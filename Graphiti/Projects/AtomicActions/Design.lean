/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Theory
public import Graphiti.Projects.AtomicActions.Bridge

@[expose] public section

/-!
# Designs under the order-free semantics

A design is a body (submodules side by side) with actions over its ports, all
read against one matrix `cm`: `body.withActions cm rules`.  Each action becomes
an internal rule that fires it in some order `cm` allows, and every port an
action uses leaves the interface; the other ports are the design's methods.

**Substitution** (`refines_cm_withActions`): if the body's implementation
refines its spec relative to `cm`, the design does too, relative to the same
`cm`.  There is *no schedulability hypothesis* (a first version of this
layer, with a fixed order inside actions, needed one): an action that
contradicts the matrix is void on both sides, and an action that fires does so
in an allowed order, which is exactly the kind of batch `⊑[cm]` transfers.
Substitution does not need the actions to be orderable; `Check.lean` requires it
of a `Design`, so that no rule is void unnoticed.

The result is again `⊑[cm]`, so a design can be used as a submodule of a bigger
design, and facts proved about it carry over (see `Examples/Pipeline.lean`).
-/

namespace Graphiti

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}

/-- Add actions under the matrix `cm`: each becomes an internal rule that fires
it in some allowed order, and the ports it uses leave the interface. -/
def withActions (cm : CM Ident) (m : Module Ident S) (as : List (Action Ident)) :
    Module Ident S :=
  (m.addRules (as.map (m.fire cm))).hide (as.flatMap Action.inputs) (as.flatMap Action.outputs)

instance MatchInterface_withActions {imod : Module Ident I} {smod : Module Ident S}
    [MatchInterface imod smod] {cm : CM Ident} {as : List (Action Ident)} :
    MatchInterface (imod.withActions cm as) (smod.withActions cm as) :=
  inferInstanceAs (MatchInterface ((imod.addRules _).hide _ _) ((smod.addRules _).hide _ _))

variable {cm : CM Ident} {m : Module Ident S} {as : List (Action Ident)}

theorem withActions_internals :
    (m.withActions cm as).internals = as.map (m.fire cm) ++ m.internals := rfl

/-- The methods of a design are the body's ports that no action uses. -/
theorem evStep_withActions {e : Ev Ident} {s s'} :
    (m.withActions cm as).evStep e s s' ↔
      ¬ e.ref.HiddenBy (as.flatMap Action.inputs) (as.flatMap Action.outputs) ∧
        m.evStep e s s' := by
  simp [withActions, evStep_hide]

theorem evFires_withActions {b : List (Ev Ident)} {s s'} :
    (m.withActions cm as).evFires b s s' ↔
      (∀ e ∈ b, ¬ e.ref.HiddenBy (as.flatMap Action.inputs) (as.flatMap Action.outputs)) ∧
        m.evFires b s s' := by
  simp [withActions, evFires_hide]

/-- `Commutes` survives adding actions: the remaining ports behave as in the
body. -/
theorem Commutes.withActions {cm' : CM Ident} (hc : m.Commutes cm) :
    (m.withActions cm' as).Commutes cm := by
  intro e f hef hfe
  funext s s'
  simp only [evFires_withActions, hc e f hef hfe, List.mem_cons, List.not_mem_nil, or_false]
  grind

section Substitution

variable {imod : Module Ident I} {smod : Module Ident S}

/-- One action of the implementation is one action of the spec, with internal
steps around it. -/
theorem sim_fire [MatchInterface imod smod] {φ} (h : refines_cm_φ imod smod cm φ)
    {a : Action Ident} {i s i'} (hφ : φ i s) (hf : imod.fire cm a i i') :
    ∃ s₁ s₂ s', existSR smod.internals s s₁ ∧ smod.fire cm a s₁ s₂ ∧
      existSR smod.internals s₂ s' ∧ φ i' s' := by
  obtain ⟨vs, hl, o, hp, ho, hf⟩ := hf
  obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := (h i s hφ).batch o _ ho hf
  exact ⟨s₁, s₂, s', hex₁, ⟨vs, hl, o, hp, ho, hfs⟩, hex₂, hφ'⟩

/-- **Substitution.**  Implementing the body relative to `cm` implements the
design relative to `cm`.  No condition on the actions. -/
theorem refines_cm_withActions (h : imod ⊑[cm] smod) :
    imod.withActions cm as ⊑[cm] smod.withActions cm as := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  refine ⟨inferInstance, φ, refines_cm_φ_hide (refines_cm_φ_addRules href ?_), hinit⟩
  intro ri hri i s i' hφ hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hri
  obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := sim_fire href hφ hr
  have hstep := existSR.step (rules := as.map (smod.fire cm) ++ smod.internals) s₁ s₂ s'
    (smod.fire cm a) (List.mem_append_left _ (List.mem_map_of_mem ha)) hfs
    (existSR_append_right _ _ _ _ hex₂)
  exact ⟨s', existSR_transitive _ _ _ _ (existSR_append_right _ _ _ _ hex₁) hstep, hφ'⟩

end Substitution

/-- `refines_cm_product`, with the matrix stated on the spec's ports. -/
theorem refines_cm_product_spec {I₁ S₁ I₂ S₂ : Type _}
    {i₁ : Module Ident I₁} {s₁ : Module Ident S₁} {i₂ : Module Ident I₂} {s₂ : Module Ident S₂}
    {cm₁ cm₂ : CM Ident} (h₁ : i₁ ⊑[cm₁] s₁) (h₂ : i₂ ⊑[cm₂] s₂) :
    i₁.product i₂ ⊑[CM.sum s₁.owns cm₁ cm₂] s₁.product s₂ := by
  have h := refines_cm_product h₁ h₂
  obtain ⟨_, _⟩ := h₁
  rwa [owns_eq (imod := i₁) (smod := s₁)] at h

/-- **Substitution, two submodules.**  Implement each submodule relative to its
own matrix; the design is read against the sum of the matrices. -/
theorem refines_cm_withActions_product {I₁ S₁ I₂ S₂ : Type _}
    {i₁ : Module Ident I₁} {s₁ : Module Ident S₁} {i₂ : Module Ident I₂} {s₂ : Module Ident S₂}
    {cm₁ cm₂ : CM Ident} (h₁ : i₁ ⊑[cm₁] s₁) (h₂ : i₂ ⊑[cm₂] s₂) :
    (i₁.product i₂).withActions (CM.sum s₁.owns cm₁ cm₂) as ⊑[CM.sum s₁.owns cm₁ cm₂]
      (s₁.product s₂).withActions (CM.sum s₁.owns cm₁ cm₂) as :=
  refines_cm_withActions (refines_cm_product_spec h₁ h₂)

end Module

end Graphiti

#print axioms Graphiti.Module.Commutes.withActions
#print axioms Graphiti.Module.refines_cm_withActions
#print axioms Graphiti.Module.refines_cm_withActions_product
