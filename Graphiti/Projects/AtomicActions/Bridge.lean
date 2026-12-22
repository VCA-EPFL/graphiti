/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.ConflictMatrix

@[expose] public section

/-!
# The bridge: from `⊑` and pairwise movers to `⊑[cm]`

Proving the `batch` clause of `⊑[cm]` directly means reasoning about whole
batches.  The bridge reduces it to facts about *one port and one internal rule
of the spec* at a time, which is what a Bluespec conflict matrix tabulates:

- `refines_cm_of_movers`: if the matrix never puts an input before an output
  (reads before writes), every output that may be followed by another output
  is a left mover w.r.t. the spec's internal rules, and the spec's internal
  rules move past every input that may follow another input, then ordinary
  refinement gives `⊑[cm]`;
- `refines_cm_of_no_internals`: a spec without internal rules satisfies every
  matrix;
- `refines_cm_of_lockstep`: so does a spec whose internal rules are not needed
  around port events.  Movers matter only when a port of the implementation
  does work that the spec does in internal rules.

Proof idea (Lipton reduction): an admissible batch is "outputs, then inputs".
The spec's preparation steps before each output are pulled to the front
(`sim_outputs`), and its tidy-up steps after each input are pushed to the end
(`sim_inputs`).
-/

open Batteries (AssocList)

namespace Graphiti

namespace Module

section Bridge

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}
variable {imod : Module Ident I} {smod : Module Ident S} [mm : MatchInterface imod smod]
variable {φ : I → S → Prop}

/-- Outputs phase: preparation steps before each output are pulled to the front. -/
theorem sim_outputs (href : imod ⊑_{φ} smod) {cm : CM Ident}
    (hL : ∀ p q v, cm (.out p) (.out q) → ∀ τ ∈ smod.internals, Moves (smod.evStep (.out p v)) τ) :
    ∀ os : List (Ev Ident), (∀ e ∈ os, e.IsOut) → cm.Admissible os →
    ∀ i s i', φ i s → imod.evFires os i i' →
      ∃ s₁ s₂, existSR smod.internals s s₁ ∧ smod.evFires os s₁ s₂ ∧ φ i' s₂ := by
  intro os
  induction os with
  | nil =>
    intro _ _ i s i' hφ hf
    simp only [evFires_nil] at hf
    subst hf
    exact ⟨s, s, .done _, rfl, hφ⟩
  | cons e es ih =>
    intro hout hadm i s i' hφ ⟨t, he, hf⟩
    cases e with
    | inp => simp [Ev.IsOut] at hout
    | out p v =>
    obtain ⟨a, m, hex, hs, hφt⟩ := sim_out href hφ he
    cases es with
    | nil =>
      simp only [evFires_nil] at hf
      subst hf
      exact ⟨a, m, hex, ⟨m, hs, rfl⟩, hφt⟩
    | cons e' es' =>
      rw [CM.Admissible, List.pairwise_cons] at hadm
      obtain ⟨m₁, s₂, hex₁, hf₁, hφ'⟩ := ih (fun x hx => hout x (by simp [hx])) hadm.2 _ _ _ hφt hf
      cases e' with
      | inp => simp [Ev.IsOut] at hout
      | out q w =>
      obtain ⟨a', hex', hs'⟩ := moves_existSR (hL p q v (hadm.1 (.out q w) (by simp))) _ _ _ hs hex₁
      exact ⟨a', s₂, existSR_transitive _ _ _ _ hex hex', ⟨m₁, hs', hf₁⟩, hφ'⟩

/-- Inputs phase: tidy-up steps after each input are pushed to the end. -/
theorem sim_inputs (href : imod ⊑_{φ} smod) {cm : CM Ident}
    (hR : ∀ p q v, cm (.inp p) (.inp q) → ∀ τ ∈ smod.internals, Moves τ (smod.evStep (.inp q v))) :
    ∀ is : List (Ev Ident), (∀ e ∈ is, e.IsInp) → cm.Admissible is →
    ∀ i s i', φ i s → imod.evFires is i i' →
      ∃ s₂ m, smod.evFires is s s₂ ∧ existSR smod.internals s₂ m ∧ φ i' m := by
  intro is
  induction is with
  | nil =>
    intro _ _ i s i' hφ hf
    simp only [evFires_nil] at hf
    subst hf
    exact ⟨s, s, rfl, .done _, hφ⟩
  | cons e es ih =>
    intro hinp hadm i s i' hφ ⟨t, he, hf⟩
    cases e with
    | out => simp [Ev.IsInp] at hinp
    | inp p v =>
    rw [CM.Admissible, List.pairwise_cons] at hadm
    obtain ⟨a, m, hs, hex, hφt⟩ := sim_inp href hφ he
    obtain ⟨s₂, m', hf₂, hex₂, hφ'⟩ := ih (fun x hx => hinp x (by simp [hx])) hadm.2 _ _ _ hφt hf
    have hmv : ∀ e' ∈ es, ∀ τ ∈ smod.internals, Moves τ (smod.evStep e') := by
      intro e' he' τ hτ
      cases e' with
      | out q w => simpa [Ev.IsInp] using hinp (.out q w) (by simp [he'])
      | inp q w => exact hR p q w (hadm.1 _ he') τ hτ
    obtain ⟨x, hfx, hexx⟩ := existSR_moves_evFires hmv _ _ _ hex hf₂
    exact ⟨x, m', ⟨a, hs, hfx⟩, existSR_transitive _ _ _ _ hexx hex₂, hφ'⟩

/-- **Bridge theorem.**  Ordinary one-event-at-a-time refinement, plus pairwise
mover facts about the spec's internal rules, gives refinement relative to the
interface matrix.  Every hypothesis is about one port and one internal rule. -/
theorem refines_cm_of_movers (href : imod ⊑_{φ} smod) {cm : CM Ident}
    (hno : ∀ p q, ¬ cm (.inp p) (.out q))
    (hL : ∀ p q v, cm (.out p) (.out q) → ∀ τ ∈ smod.internals, Moves (smod.evStep (.out p v)) τ)
    (hR : ∀ p q v, cm (.inp p) (.inp q) → ∀ τ ∈ smod.internals, Moves τ (smod.evStep (.inp q v))) :
    refines_cm_φ imod smod cm φ := by
  intro i s hφ
  refine ⟨(href i s hφ).internals, fun b mid hadm hf => ?_⟩
  obtain ⟨os, is, rfl, hos, his⟩ := CM.Admissible.split hno b hadm
  simp only [CM.Admissible, List.pairwise_append] at hadm
  obtain ⟨t, hf₁, hf₂⟩ := evFires_append.mp hf
  obtain ⟨s₁, s₂, hex₁, hfs₁, hφ₁⟩ := sim_outputs href hL os hos hadm.1 _ _ _ hφ hf₁
  obtain ⟨s₃, m, hfs₂, hex₂, hφ₂⟩ := sim_inputs href hR is his hadm.2.1 _ _ _ hφ₁ hf₂
  exact ⟨s₁, s₃, m, hex₁, evFires_append.mpr ⟨s₂, hfs₁, hfs₂⟩, hex₂, hφ₂⟩

/-- Specs without internal rules satisfy every matrix for free. -/
theorem refines_cm_of_no_internals (href : imod ⊑_{φ} smod) {cm : CM Ident}
    (hint : smod.internals = []) : refines_cm_φ imod smod cm φ := by
  intro i s hφ
  refine ⟨(href i s hφ).internals, fun b mid _ hf => ?_⟩
  suffices H : ∀ b i s mid, φ i s → imod.evFires b i mid → ∃ s', smod.evFires b s s' ∧ φ mid s' by
    obtain ⟨s', hfs, hφ'⟩ := H b i s mid hφ hf
    exact ⟨s, s', s', .done _, hfs, .done _, hφ'⟩
  intro b
  induction b with
  | nil => grind [evFires_nil]
  | cons e es ih =>
    intro i s mid hφ ⟨t, he, hf⟩
    cases e with
    | inp p v =>
      obtain ⟨a, m, hs, hex, hφt⟩ := sim_inp href hφ he
      rw [hint] at hex
      obtain rfl := existSR_norules _ _ hex
      obtain ⟨s', hfs, hφ'⟩ := ih _ _ _ hφt hf
      exact ⟨s', ⟨a, hs, hfs⟩, hφ'⟩
    | out p v =>
      obtain ⟨a, m, hex, hs, hφt⟩ := sim_out href hφ he
      rw [hint] at hex
      obtain rfl := existSR_norules _ _ hex
      obtain ⟨s', hfs, hφ'⟩ := ih _ _ _ hφt hf
      exact ⟨s', ⟨m, hs, hfs⟩, hφ'⟩

end Bridge

/-- At the level of `⊑`: implementations of a spec without internal rules
satisfy every matrix. -/
theorem refines_cm_of_refines_no_internals {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    {imod : Module Ident I} {smod : Module Ident S}
    {cm : CM Ident} (h : imod ⊑ smod) (hint : smod.internals = []) : imod ⊑[cm] smod := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  exact ⟨mm, φ, refines_cm_of_no_internals href hint, hinit⟩


/-- **Lockstep.**  If the spec answers every port event with that event alone,
no internal step around it, refinement holds relative to every matrix, with no
mover fact.  Internal rules are still free on both sides. -/
theorem refines_cm_of_lockstep {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    {imod : Module Ident I} {smod : Module Ident S} [MatchInterface imod smod] {φ : I → S → Prop}
    (hev : ∀ e i s i', φ i s → imod.evStep e i i' → ∃ s', smod.evStep e s s' ∧ φ i' s')
    (hint : ∀ r ∈ imod.internals, ∀ i s i', φ i s → r i i' →
      ∃ s', existSR smod.internals s s' ∧ φ i' s') {cm : CM Ident} :
    refines_cm_φ imod smod cm φ := by
  intro i s hφ
  refine ⟨fun r i' hr h => hint r hr i s i' hφ h, fun b i' hadm hf => ?_⟩
  clear hadm
  suffices H : ∃ s', smod.evFires b s s' ∧ φ i' s' by
    obtain ⟨s', hfs, hφ'⟩ := H
    exact ⟨s, s', s', .done _, hfs, .done _, hφ'⟩
  induction b generalizing i s with
  | nil => grind [evFires_nil]
  | cons e es ih =>
    obtain ⟨t, he, hf⟩ := hf
    obtain ⟨u, hu, hφu⟩ := hev e i s t hφ he
    obtain ⟨s', hfs, hφ'⟩ := ih t u hφu hf
    exact ⟨s', ⟨u, hu, hfs⟩, hφ'⟩

end Module

end Graphiti

#print axioms Graphiti.Module.refines_cm_of_movers
#print axioms Graphiti.Module.refines_cm_of_no_internals
#print axioms Graphiti.Module.refines_cm_of_refines_no_internals
#print axioms Graphiti.Module.refines_cm_of_lockstep
