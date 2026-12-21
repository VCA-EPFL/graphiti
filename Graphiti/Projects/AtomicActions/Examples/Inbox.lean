/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Examples.Pipeline

@[expose] public section

/-!
# Counterexample: the matrix is part of the interface

The same pipeline as in `Pipeline.lean`, but the first stage has a single place
(`slot`, an inbox).  Then:

1. `queue_refines_inbox`: a queue still implements it for ordinary `⊑`.  Every
   `enq` is followed by an internal `move` that empties the inbox again.
2. `move_not_moves_enq`: but `move` is no longer a right mover for `enq`.  After
   a `move` the inbox is free for an `enq`; before it, the inbox is full.
3. `queue_not_refines_inbox`: so the queue does **not** implement the inbox
   pipeline relative to any matrix that allows two `enq`s in one batch.  A rule
   that enqueues twice fires on the queue, but never on the inbox pipeline.
4. `queue_refines_inbox_cm`: it does implement it relative to
   `CM.readsBeforeWrite` (at most one `enq`, after any `deq`s).  Only the left
   mover fact `deq_moves_move` is needed.

So `⊑` alone is not enough to swap implementations inside rules: two modules
that are `⊑`-equivalent can differ on which batches they support, and the
matrix records exactly that.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Inbox

open Chain (chain)
open Pipeline (move bigQueue)

variable (T : Type)

/-- An inbox and a FIFO side by side. -/
def body : Module String (Option T × List T) := (slot T "f1").product (fifo T "f2")

/-- The design: `rule move; f2.enq(f1.first); f1.deq; endrule`. -/
def inbox : Module String (Option T × List T) :=
  chain (slot T "f1") (fifo T "f2") (port "f1" "deq") (port "f2" "enq")

variable {T}

/-! ## Datasheet of the design -/

theorem inbox_enq {p v s l s' l'} :
    (inbox T).evStep (.inp p v) (s, l) (s', l') ↔
      p = port "f1" "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ s = none ∧ s' = some x ∧ l' = l := by
  simp [inbox, chain, Module.evStep_withActions, Module.evStep_product, Action.inputs, Ev.ref,
    PortRef.HiddenBy]
  grind

theorem inbox_deq {p v s l s' l'} :
    (inbox T).evStep (.out p v) (s, l) (s', l') ↔
      p = port "f2" "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l = x :: l' ∧ s' = s := by
  simp [inbox, chain, Module.evStep_withActions, Module.evStep_product, Action.outputs, Ev.ref,
    PortRef.HiddenBy]
  grind

theorem inbox_move {s l s' l'} :
    (body T).fire CM.top move (s, l) (s', l') ↔ ∃ x, s = some x ∧ s' = none ∧ l' = l ++ [x] := by
  rw [move, body, Module.fire_wire CM.top_separates (by simp) (by simp)]
  simp
  grind

theorem inbox_internals : (inbox T).internals = [(body T).fire CM.top move] := rfl

instance : MatchInterface (inbox T) (bigQueue T) := by
  apply MatchInterface_simpler <;> intro p <;> simp only [AssocList.find?_mapVal, inbox, chain,
    Module.withActions, Module.find?_fst_hide_inputs, Module.find?_fst_hide_outputs,
    Module.addRules_inputs, Module.addRules_outputs, Module.find?_fst_product_inputs,
    Module.find?_fst_product_outputs]
    <;> simp [fifo, slot, Chain.queue, prim1, find?_single, Action.inputs, Action.outputs,
      -AssocList.find?_eq]
    <;> grind

instance : MatchInterface (bigQueue T) (inbox T) := MatchInterface_symmetric _ inferInstance

/-! ## 1. Ordinary refinement holds -/

theorem queue_refines_inbox_φ :
    bigQueue T ⊑_{fun q (s : Option T × List T) => s.1 = none ∧ q = s.2} (inbox T) := by
  apply Module.refines_φ_of_evStep
  · rintro p v q ⟨s, l⟩ q' ⟨rfl, rfl⟩ he
    obtain ⟨rfl, x, rfl, rfl⟩ := Chain.queue_enq.mp he
    refine ⟨(some x, q), (none, q ++ [x]), inbox_enq.mpr ⟨rfl, x, rfl, rfl, rfl, rfl⟩, ?_, rfl, rfl⟩
    exact .step _ _ _ _ (by simp [inbox_internals]) (inbox_move.mpr ⟨x, rfl, rfl, rfl⟩) (.done _)
  · rintro p v q ⟨s, l⟩ q' ⟨rfl, rfl⟩ he
    obtain ⟨rfl, x, rfl, rfl⟩ := Chain.queue_deq.mp he
    exact ⟨(none, x :: q'), (none, q'), .done _, inbox_deq.mpr ⟨rfl, x, rfl, rfl, rfl⟩, rfl, rfl⟩
  · simp [bigQueue]

theorem queue_refines_inbox : bigQueue T ⊑ (inbox T) := by
  refine ⟨inferInstance, _, queue_refines_inbox_φ, ?_⟩
  intro q hq
  simp only [Chain.queue, prim1_init_state] at hq
  subst hq
  exact ⟨(none, []), ⟨rfl, rfl⟩, rfl, rfl⟩

/-! ## 2. The mover fact fails -/

theorem move_not_moves_enq (x y : T) :
    ¬ Module.Moves ((body T).fire CM.top move) ((inbox T).evStep (.inp (port "f1" "enq") ⟨T, x⟩)) := by
  intro h
  obtain ⟨⟨s, l⟩, he, -⟩ := h (some y, []) (none, [y]) (some x, [y])
    (inbox_move.mpr ⟨y, rfl, rfl, rfl⟩) (inbox_enq.mpr ⟨rfl, x, rfl, rfl, rfl, rfl⟩)
  simp [inbox_enq] at he

/-! ## 3. Refinement relative to a matrix allowing two `enq`s fails -/

/-- No internal step leaves an empty inbox. -/
theorem existSR_empty {l s'} (hex : existSR (inbox T).internals (none, l) s') : s' = (none, l) := by
  refine (Module.existSR_stuck (P := fun s : Option T × List T => s.1 = none) ?_ rfl hex).symm
  rintro r hr ⟨s, l⟩ ⟨s', l'⟩ rfl hstep
  simp only [inbox_internals, List.mem_singleton] at hr
  subst hr
  simp [inbox_move] at hstep

theorem queue_not_refines_inbox {cm : CM String} (hcm : cm (.inp (port "f1" "enq")) (.inp (port "f1" "enq")))
    (x : T) : ¬ bigQueue T ⊑[cm] (inbox T) := by
  rintro ⟨_, φ, h, hinit⟩
  obtain ⟨⟨s, l⟩, ⟨hs, hl⟩, hφ⟩ := hinit [] rfl
  simp only [slot, fifo, prim1_init_state] at hs hl
  subst hs hl
  let e : Ev String := .inp (port "f1" "enq") ⟨T, x⟩
  have hadm : cm.Admissible [e, e] := by simp [CM.Admissible, e, Ev.ref, hcm]
  have hq : (bigQueue T).evFires [e, e] [] [x, x] := by simp [e]
  obtain ⟨s₁, ⟨u, w⟩, -, hex, hf, -, -⟩ := (h _ _ hφ).batch _ _ hadm hq
  obtain rfl := existSR_empty hex
  simp [e, inbox_enq] at hf
  grind

/-! ## 4. Refinement relative to `CM.readsBeforeWrite` holds -/

theorem deq_moves_move {p v} :
    Module.Moves ((inbox T).evStep (.out p v)) ((body T).fire CM.top move) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h₁ h₂
  obtain ⟨rfl, x, rfl, rfl, rfl⟩ := inbox_deq.mp h₁
  obtain ⟨y, rfl, rfl, rfl⟩ := inbox_move.mp h₂
  exact ⟨(none, x :: b₂ ++ [y]), inbox_move.mpr ⟨y, rfl, rfl, rfl⟩, inbox_deq.mpr ⟨rfl, x, rfl, rfl, rfl⟩⟩

theorem queue_refines_inbox_cm : bigQueue T ⊑[CM.readsBeforeWrite] (inbox T) := by
  obtain ⟨mm, φ, -, hinit⟩ := queue_refines_inbox (T := T)
  refine ⟨mm, _, Module.refines_cm_of_movers queue_refines_inbox_φ ?_ ?_ ?_, ?_⟩
  · simp [CM.readsBeforeWrite]
  · intro p q v _ τ hτ
    simp only [inbox_internals, List.mem_singleton] at hτ
    subst hτ
    exact deq_moves_move
  · simp [CM.readsBeforeWrite]
  · intro q hq
    simp only [Chain.queue, prim1_init_state] at hq
    subst hq
    exact ⟨(none, []), ⟨rfl, rfl⟩, rfl, rfl⟩

end Inbox

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Inbox.queue_refines_inbox
#print axioms Graphiti.AtomicActions.Inbox.move_not_moves_enq
#print axioms Graphiti.AtomicActions.Inbox.queue_not_refines_inbox
#print axioms Graphiti.AtomicActions.Inbox.queue_refines_inbox_cm
