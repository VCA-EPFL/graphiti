/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.PerMethod
public import Graphiti.Projects.AtomicActions.Primitives.Multi
public import Graphiti.Projects.AtomicActions.Examples.Litmus

@[expose] public section

/-!
# Example: the inbox again, one method at a time

`Inbox.lean` shows a queue that implements "an inbox, then a queue" for `⊑` but
not inside a rule that enqueues twice.  Here `deq` is split as in Bluespec into
a read, `first`, and an action, `deq`, and a rule makes at most one action
(`CM.readsBeforeWrite`).

1. `queue_per_method`: three cases, one per method.  `queue_refines_inbox`
   follows, for every rule that respects the matrix.
2. `torn_refines`, `torn_not_refines_cm`: `⊑` alone is not enough, even with no
   action at all.  Two reads can see two different states of the spec.
3. `lazy_not_per_method`: the converse of `refines_cm_of_per_method` fails.  The
   spec may need to prepare *before* a group.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace PerMethod

open Module

/-! ## 1. The inbox -/

section Inbox

variable (T : Type)

/-- One queue, with a read `first` and an action `deq`. -/
def queue : Module String (List T) :=
  (primN [(port "q" "enq", ⟨T, fun q x q' => q' = q ++ [x]⟩),
      (port "q" "deq", ⟨Unit, fun q _ q' => ∃ x, q = x :: q'⟩)]
    [(port "q" "first", ⟨T, fun q x q' => q.head? = some x ∧ q' = q⟩)] (· = [])).addRules []

/-- An inbox of one place, then a queue; an internal rule moves the item. -/
def inbox : Module String (Option T × List T) :=
  (primN [(port "q" "enq", ⟨T, fun s x s' => s.1 = none ∧ s' = (some x, s.2)⟩),
      (port "q" "deq", ⟨Unit, fun s _ s' => ∃ x, s.2 = x :: s'.2 ∧ s'.1 = s.1⟩)]
    [(port "q" "first", ⟨T, fun s x s' => s.2.head? = some x ∧ s' = s⟩)] (· = (none, []))).addRules
    [fun s s' => ∃ x, s.1 = some x ∧ s' = (none, s.2 ++ [x])]

variable {T}

instance : MatchInterface (queue T) (inbox T) := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [queue, inbox, addRules, primN, PortList.toMap, -AssocList.find?_eq]

/-- The spec moves right after each `enq`, so its inbox is always empty. -/
theorem queue_per_method : refines_per_method (queue T) (inbox T) := by
  refine ⟨inferInstance, fun q s => s = (none, q), ⟨?read, ?act, ?rule⟩, ?start⟩
  case read => simp +contextual [queue, inbox, PortList.Fires]
  case act =>
    rintro p v q _ q' rfl he
    simp only [queue, evStep_addRules, primN_inp, PortList.Fires] at he
    split at he
    · obtain ⟨x, rfl, rfl⟩ := he
      refine ⟨(some x, q), _, by simp_all [inbox, PortList.Fires], ?_, rfl⟩
      exact .step _ _ _ _ (List.mem_singleton.mpr rfl) ⟨x, rfl, rfl⟩ (.done _)
    · exact ⟨(none, q'), _, by simp_all [inbox, PortList.Fires], .done _, rfl⟩
  case rule => simp [queue, addRules]
  case start => simp [refines_initial, queue, inbox, addRules, primN]

theorem queue_refines_inbox : queue T ⊑[CM.readsBeforeWrite] inbox T :=
  refines_cm_of_per_method queue_per_method

end Inbox

/-! ## 2. Torn reads -/

section Torn

/-- Two reads of the same bit, which an internal rule flips at any time. -/
def flipping : Module String Bool :=
  (primN [] [(port "b" "read1", ⟨Bool, fun b x b' => x = b ∧ b' = b⟩),
    (port "b" "read2", ⟨Bool, fun b x b' => x = b ∧ b' = b⟩)] (· = false)).addRules
    [fun b b' => b' = !b]

/-- The two reads always disagree. -/
def torn : Module String Unit :=
  (primN [] [(port "b" "read1", ⟨Bool, fun _ x _ => x = false⟩),
    (port "b" "read2", ⟨Bool, fun _ x _ => x = true⟩)] (fun _ => True)).addRules []

instance : MatchInterface torn flipping := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [torn, flipping, addRules, primN, PortList.toMap, -AssocList.find?_eq]

theorem flip_to (b c : Bool) : existSR flipping.internals b c := by
  by_cases h : c = b
  · exact h ▸ .done _
  · exact .step _ c _ _ (List.mem_singleton.mpr rfl) (by cases b <;> cases c <;> simp_all) (.done _)

/-- One read at a time, the spec has time to flip. -/
theorem torn_refines : torn ⊑ flipping := by
  refine ⟨inferInstance, fun _ _ => True, refines_φ_of_evStep ?_ ?_ ?_, fun _ _ => ⟨false, rfl, trivial⟩⟩
  · simp [torn, PortList.Fires]
  · rintro p ⟨T, x⟩ _ s _ - he
    simp only [torn, evStep_addRules, primN_out, PortList.Fires] at he
    have : ∃ c, flipping.evStep (.out p ⟨T, x⟩) c c := by
      split at he
      · obtain ⟨y, hy, rfl⟩ := he
        exact ⟨false, by simp_all [flipping, PortList.Fires]⟩
      · split at he
        · obtain ⟨y, hy, rfl⟩ := he
          exact ⟨true, by simp_all [flipping, PortList.Fires]⟩
        · exact he.elim
    obtain ⟨c, hc⟩ := this
    exact ⟨c, c, flip_to s c, hc, trivial⟩
  · simp [torn, addRules]

/-- Both reads in one rule: the spec has a single bit for the two. -/
theorem torn_not_refines_cm : ¬ torn ⊑[CM.readsBeforeWrite] flipping := by
  rintro ⟨_, φ, h, hinit⟩
  obtain ⟨s, -, hφ⟩ := hinit () trivial
  obtain ⟨a, c, -, -, hf, -, -⟩ := (h _ _ hφ).batch
    [.out (port "b" "read1") ⟨Bool, false⟩, .out (port "b" "read2") ⟨Bool, true⟩] ()
    (by simp [CM.Admissible, Ev.ref]) (by simp [torn, PortList.Fires])
  simp [flipping, PortList.Fires] at hf
  grind

end Torn

/-! ## 3. The converse fails -/

/-- `Litmus.lazy_refines` holds for every matrix, but the spec is not ready for
its action at the start. -/
theorem lazy_not_per_method : ¬ refines_per_method Litmus.lazyImpl Litmus.lazySpec :=
  fun h => Litmus.lazy_not_refines (refines_of_per_method h)

end PerMethod

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.PerMethod.queue_refines_inbox
#print axioms Graphiti.AtomicActions.PerMethod.torn_refines
#print axioms Graphiti.AtomicActions.PerMethod.torn_not_refines_cm
#print axioms Graphiti.AtomicActions.PerMethod.lazy_not_per_method
