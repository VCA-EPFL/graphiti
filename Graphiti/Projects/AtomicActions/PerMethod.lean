/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Bridge

@[expose] public section

/-!
# One proof case per method

A discipline taken from Fjfj (*Making Concurrent Hardware Verification
Sequential*, PLDI 2025): a rule makes any number of reads and at most one
action on each submodule.  Here it is a matrix, `CM.readsBeforeWrite`, for
modules whose outputs are pure reads and whose inputs are the actions.

`refines_per_method` asks for one simulation case per port.  The spec answers
every read of the implementation in the state it is in, without internal steps
first, so all the reads of a rule agree on one spec state.

- `refines_cm_of_per_method`: this gives `⊑[CM.readsBeforeWrite]`;
- `refines_of_per_method`: and Graphiti's `⊑`.

`Examples/PerMethod.lean` shows that `⊑` alone is not enough (torn reads), and
that the converse of the first result fails.
-/

namespace Graphiti

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}

/-- Simulation, one method at a time. -/
structure sim_per_method (imod : Module Ident I) (smod : Module Ident S) (φ : I → S → Prop) :
    Prop where
  /-- Outputs are pure reads, and the spec allows them right now. -/
  read : ∀ p v i s i', φ i s → imod.evStep (.out p v) i i' → i' = i ∧ smod.evStep (.out p v) s s
  /-- The spec takes the action right now, and may tidy up after it. -/
  act : ∀ p v i s i', φ i s → imod.evStep (.inp p v) i i' →
    ∃ a s', smod.evStep (.inp p v) s a ∧ existSR smod.internals a s' ∧ φ i' s'
  rule : ∀ r ∈ imod.internals, ∀ i s i', φ i s → r i i' →
    ∃ s', existSR smod.internals s s' ∧ φ i' s'

/-- Refinement, one method at a time. -/
def refines_per_method (imod : Module Ident I) (smod : Module Ident S) : Prop :=
  ∃ (_ : MatchInterface imod smod) (φ : I → S → Prop),
    sim_per_method imod smod φ ∧ refines_initial imod smod φ

variable {imod : Module Ident I} {smod : Module Ident S} {φ : I → S → Prop}

/-- A group of reads and at most one action, from the cases of its methods. -/
theorem sim_per_method.batch (h : sim_per_method imod smod φ) {b : List (Ev Ident)} {i s i'}
    (hφ : φ i s) (hadm : CM.readsBeforeWrite.Admissible b) (hf : imod.evFires b i i') :
    ∃ a s', smod.evFires b s a ∧ existSR smod.internals a s' ∧ φ i' s' := by
  induction b generalizing i with
  | nil => exact ⟨s, s, rfl, .done _, by simp_all⟩
  | cons e es ih =>
    obtain ⟨t, he, hf⟩ := hf
    rw [CM.Admissible, List.pairwise_cons] at hadm
    cases e with
    | out p v =>
      obtain ⟨rfl, hs⟩ := h.read p v i s t hφ he
      grind [ih hφ hadm.2 hf, evFires_cons]
    | inp p v =>
      obtain rfl : es = [] := List.eq_nil_iff_forall_not_mem.mpr hadm.1
      grind [h.act p v i s t hφ he, evFires_cons, evFires_nil]

/-- **One case per method is enough** for rules that make reads and at most one
action. -/
theorem refines_cm_of_per_method (h : refines_per_method imod smod) :
    imod ⊑[CM.readsBeforeWrite] smod := by
  obtain ⟨mm, φ, h, hinit⟩ := h
  refine ⟨mm, φ, fun i s hφ => ⟨fun r i' hr => h.rule r hr i s i' hφ, fun b i' hadm hf => ?_⟩, hinit⟩
  obtain ⟨a, s', hfs, hex, hφ'⟩ := h.batch hφ hadm hf
  exact ⟨s, a, s', .done _, hfs, hex, hφ'⟩

/-- It also gives Graphiti's refinement. -/
theorem refines_of_per_method (h : refines_per_method imod smod) : imod ⊑ smod := by
  obtain ⟨mm, φ, h, hinit⟩ := h
  refine ⟨mm, φ, refines_φ_of_evStep h.act (fun p v i s i' hφ he => ?_) h.rule, hinit⟩
  obtain ⟨rfl, hs⟩ := h.read p v i s i' hφ he
  exact ⟨s, s, .done _, hs, hφ⟩

end Module

end Graphiti

#print axioms Graphiti.Module.refines_cm_of_per_method
#print axioms Graphiti.Module.refines_of_per_method
