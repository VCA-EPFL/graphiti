/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Bridge
public import Graphiti.Core.Trace

@[expose] public section

/-!
# Back to Graphiti: from `⊑[cm]` to `⊑` and to traces

`⊑[cm]` does not give `⊑` in general (`Litmus.lazy_not_refines`): the spec may
take internal steps before an input or after an output.  Two things do carry
over, for every matrix `cm`:

- `refines_of_refines_cm`: if the spec has no internal rules, `⊑[cm]` gives
  `⊑`.  With the bridge, the two are then equivalent (`refines_cm_iff_refines`);
- `refines_cm_trace_inclusion`: for every spec, each trace of the
  implementation is a trace of the spec, for Graphiti's own traces.

Both only use batches of one event, which every matrix allows.
-/

namespace Graphiti

/-- The event of Graphiti's traces. -/
def Ev.toIO {Ident : Type _} : Ev Ident → IOEvent Ident
  | .inp p v => .input p v
  | .out p v => .output p v

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}
variable {imod : Module Ident I} {smod : Module Ident S} {cm : CM Ident}

/-! ## Specs without internal rules -/

theorem existSR_nil {s s' : S} : existSR ([] : List (RelInt S)) s s' ↔ s = s' :=
  ⟨fun h => by cases h <;> simp_all, fun h => h ▸ .done _⟩

theorem refines_of_refines_cm (hint : smod.internals = []) (h : imod ⊑[cm] smod) :
    imod ⊑ smod := by
  obtain ⟨mm, φ, h, hinit⟩ := h
  refine ⟨mm, φ, refines_φ_of_evStep ?_ ?_ fun r hr i s i' hφ hi => (h i s hφ).internals r i' hr hi,
    hinit⟩ <;>
  · intro p v i s i' hφ he
    have := h.step hφ he
    simp_all [existSR_nil]

/-- For a spec without internal rules, the matrix does not matter. -/
theorem refines_cm_iff_refines (hint : smod.internals = []) : imod ⊑[cm] smod ↔ imod ⊑ smod :=
  ⟨refines_of_refines_cm hint, (refines_cm_of_refines_no_internals · hint)⟩

/-! ## Traces -/

private theorem sigma_mpr {α β : Type} (h : α = β) (v : β) :
    (⟨β, v⟩ : Σ T : Type, T) = ⟨α, h.mpr v⟩ := by
  subst h; rfl

theorem step_of_evStep {e : Ev Ident} {s s'} (h : smod.evStep e s s') :
    (state_transition smod).step ⟨s, smod⟩ [e.toIO] ⟨s', smod⟩ := by
  cases e <;> obtain ⟨hT, h⟩ := h
  · exact .input h (sigma_mpr hT _)
  · exact .output h (sigma_mpr hT _)

/-- A step of Graphiti's transition system is one event or one internal rule. -/
theorem step_cases {i l} {i' : State Ident I}
    (h : (state_transition imod).step ⟨i, imod⟩ l i') :
    i'.module = imod ∧ ((∃ e : Ev Ident, l = [e.toIO] ∧ imod.evStep e i i'.state) ∨
      (l = [] ∧ ∃ r ∈ imod.internals, r i i'.state)) := by
  cases h with
  | @input p _ v _ h hv => exact ⟨rfl, .inl ⟨.inp p ⟨_, v⟩, by simp [Ev.toIO, hv], rfl, h⟩⟩
  | @output p _ v _ h hv => exact ⟨rfl, .inl ⟨.out p ⟨_, v⟩, by simp [Ev.toIO, hv], rfl, h⟩⟩
  | internal hr h => exact ⟨rfl, .inr ⟨rfl, _, hr, h⟩⟩

theorem refines_cm_φ.star [MatchInterface imod smod] {φ} (h : refines_cm_φ imod smod cm φ)
    {i i' : State Ident I} {l} (hs : @Graphiti.star _ _ (state_transition imod) i l i') :
    i.module = imod → ∀ s, φ i.state s →
      ∃ s', @Graphiti.star _ _ (state_transition smod) ⟨s, smod⟩ l ⟨s', smod⟩ ∧ φ i'.state s' := by
  letI := state_transition smod
  induction hs with
  | refl => exact fun _ s hφ => ⟨s, .refl _, hφ⟩
  | step i₁ i₂ i₃ l₁ l₂ hstep _ ih =>
    obtain ⟨i, _⟩ := i₁
    rintro rfl s hφ
    obtain ⟨hm, ⟨e, rfl, he⟩ | ⟨rfl, r, hr, hi⟩⟩ := step_cases hstep
    · obtain ⟨s₁, s₂, s₃, hex₁, hs, hex₂, hφ'⟩ := h.step hφ he
      obtain ⟨s', hs', hφ''⟩ := ih hm s₃ hφ'
      exact ⟨s', (existSR_implies_empty_steps hex₁).trans_star _ _ _ _ _
        (.step _ _ _ _ _ (step_of_evStep hs)
          ((existSR_implies_empty_steps hex₂).trans_star _ _ _ _ _ hs')), hφ''⟩
    · obtain ⟨s₁, hex, hφ'⟩ := (h i s hφ).internals r _ hr hi
      obtain ⟨s', hs', hφ''⟩ := ih hm s₁ hφ'
      exact ⟨s', (existSR_implies_empty_steps hex).trans_star _ _ _ _ _ hs', hφ''⟩

/-- **`⊑[cm]` preserves traces**, for every matrix. -/
theorem refines_cm_trace_inclusion (h : imod ⊑[cm] smod) : trace_inclusion imod smod := by
  obtain ⟨mm, φ, h, hinit⟩ := h
  rintro l ⟨i, i', ⟨hi, hm⟩, hs⟩
  obtain ⟨s, hs₀, hφ⟩ := hinit _ hi
  obtain ⟨s', hs', -⟩ := h.star hs hm s hφ
  exact ⟨_, _, ⟨hs₀, rfl⟩, hs'⟩

end Module

end Graphiti

#print axioms Graphiti.Module.refines_of_refines_cm
#print axioms Graphiti.Module.refines_cm_iff_refines
#print axioms Graphiti.Module.refines_cm_trace_inclusion
