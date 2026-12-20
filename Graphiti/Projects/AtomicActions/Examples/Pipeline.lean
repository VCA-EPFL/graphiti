/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Fifo
public import Graphiti.Projects.AtomicActions.Primitives.Register

@[expose] public section

/-!
# Example: a two-stage pipeline is a queue, relative to its matrix

```
module mkPipe;
  FIFO#(t) f1 <- mkFIFO;   FIFO#(t) f2 <- mkFIFO;
  rule move; f2.enq(f1.first); f1.deq; endrule
  // methods: f1.enq, f2.deq
endmodule
```

The design `pipe` has an internal rule, so when it is used as a *spec*, its
matrix does not come for free.  This file shows both directions:

1. `pipe_refines_queue`: the pipeline implements a single queue.  The queue has
   no internal rules, so this holds for every matrix.
2. `queue_refines_pipe`: a single queue implements the pipeline, relative to
   `CM.outputsFirst` (several `deq`s and `enq`s per batch, `deq` before `enq`).
   This is the bridge theorem `refines_cm_of_movers`.  Its hypotheses are two
   mover facts, each about one port and the `move` rule:
   `deq_moves_move` and `move_moves_enq`.

So the queue and the pipeline can replace each other inside any design whose
rules respect `CM.outputsFirst`:

3. `producer_impl`, `producer_spec`: a design with a register and a queue, and
   a rule that enqueues the register's value twice in one atomic step.  The
   pipeline (itself a design) is used as a submodule, and the substitution
   theorem gives refinement both ways.

`Inbox.lean` shows that this fails when the first stage has only one place.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Pipeline

variable (T : Type)

/-- `rule move; f2.enq(f1.first); f1.deq; endrule` -/
def move : Action String := [⟨port "f1" "deq", port "f2" "enq"⟩]

/-- The two FIFOs side by side. -/
def body : Module String (List T × List T) := (fifo T "f1").product (fifo T "f2")

/-- The design. -/
def pipe : Design String (List T × List T) := ⟨body T, [move]⟩

/-- The spec: one queue, entered at `f1.enq` and left at `f2.deq`. -/
def queue : Module String (List T) :=
  prim1 T (port "f1" "enq") (port "f2" "deq") (fun q v q' => q' = q ++ [v])
    (fun q v q' => q = v :: q') (· = [])

variable {T}

/-! ## Datasheet of the design -/

theorem pipe_enq {p v l₁ l₂ l₁' l₂'} :
    (pipe T).denote.evStep (.inp p v) (l₁, l₂) (l₁', l₂') ↔
      p = port "f1" "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₁' = l₁ ++ [x] ∧ l₂' = l₂ := by
  simp [Design.evStep_denote, pipe, body, move, Action.inputs, Action.outputs, Module.evStep_product,
    Ev.ref, PortRef.HiddenBy]
  grind

theorem pipe_deq {p v l₁ l₂ l₁' l₂'} :
    (pipe T).denote.evStep (.out p v) (l₁, l₂) (l₁', l₂') ↔
      p = port "f2" "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₂ = x :: l₂' ∧ l₁' = l₁ := by
  simp [Design.evStep_denote, pipe, body, move, Action.inputs, Action.outputs, Module.evStep_product,
    Ev.ref, PortRef.HiddenBy]
  grind

theorem pipe_move {l₁ l₂ l₁' l₂' : List T} :
    (body T).fireAction move (l₁, l₂) (l₁', l₂') ↔ ∃ x, l₁ = x :: l₁' ∧ l₂' = l₂ ++ [x] := by
  simp [Module.fireAction, move, Action.events, exists_vals_succ, body, Module.evStep_product, Ev.ref]
  grind

theorem pipe_internals : (pipe T).denote.internals = [(body T).fireAction move] := rfl

instance : MatchInterface (pipe T).denote (queue T) := by
  apply MatchInterface_simpler <;> intro p <;> simp only [AssocList.find?_mapVal, Design.denote,
    Module.addActions, Module.find?_fst_hide_inputs, Module.find?_fst_hide_outputs, Module.addRules_inputs,
    Module.addRules_outputs, pipe, body, Module.find?_fst_product_inputs, Module.find?_fst_product_outputs]
    <;> simp [fifo, queue, prim1, find?_single, move, Action.inputs, Action.outputs, -AssocList.find?_eq]
    <;> grind

instance : MatchInterface (queue T) (pipe T).denote := MatchInterface_symmetric _ inferInstance

/-! ## 1. The pipeline implements the queue, for every matrix -/

theorem pipe_refines_queue {cm : CM String} : (pipe T).denote ⊑[cm] queue T := by
  apply Module.refines_cm_of_refines_no_internals _ rfl
  refine ⟨inferInstance, fun l q => q = l.2 ++ l.1, Module.refines_φ_of_evStep ?_ ?_ ?_, ?_⟩
  · rintro p v ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_enq.mp he
    exact ⟨l₂' ++ l₁ ++ [x], l₂' ++ l₁ ++ [x], by simp [queue, prim1_inp], .done _, by simp⟩
  · rintro p v ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_deq.mp he
    exact ⟨_, _, .done _, by simp [queue, prim1_out], rfl⟩
  · rintro r hr ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    simp only [pipe_internals, List.mem_singleton] at hr
    subst hr
    obtain ⟨x, rfl, rfl⟩ := pipe_move.mp he
    grind [existSR.done, existSR_transitive, existSR_cons, existSR_append_right]
  · rintro ⟨l₁, l₂⟩ ⟨rfl, rfl⟩
    exact ⟨[], rfl, rfl⟩

/-! ## 2. The queue implements the pipeline, relative to `CM.outputsFirst` -/

/-- `deq` is a left mover: it can be done before a `move`. -/
theorem deq_moves_move {p v} :
    Module.Moves ((pipe T).denote.evStep (.out p v)) ((body T).fireAction move) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h₁ h₂
  obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_deq.mp h₁
  obtain ⟨y, rfl, rfl⟩ := pipe_move.mp h₂
  exact ⟨(c₁, x :: b₂ ++ [y]), pipe_move.mpr ⟨y, rfl, rfl⟩, pipe_deq.mpr ⟨rfl, x, rfl, rfl, rfl⟩⟩

/-- `move` is a right mover: it can be done after an `enq`. -/
theorem move_moves_enq {p v} :
    Module.Moves ((body T).fireAction move) ((pipe T).denote.evStep (.inp p v)) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h₁ h₂
  obtain ⟨y, rfl, rfl⟩ := pipe_move.mp h₁
  obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_enq.mp h₂
  exact ⟨(y :: b₁ ++ [x], a₂), pipe_enq.mpr ⟨rfl, x, rfl, rfl, rfl⟩, pipe_move.mpr ⟨y, rfl, rfl⟩⟩

/-- Flushing the first stage. -/
theorem flush (l₁ l₂ : List T) :
    existSR (pipe T).denote.internals (l₁, l₂) ([], l₂ ++ l₁) := by
  induction l₁ generalizing l₂ with
  | nil => simpa using existSR.done _
  | cons x xs ih =>
    have := ih (l₂ ++ [x])
    simp only [List.append_assoc, List.singleton_append] at this
    exact .step _ (xs, l₂ ++ [x]) _ _ (by simp [pipe_internals]) (pipe_move.mpr ⟨x, rfl, rfl⟩) this

theorem queue_refines_pipe_φ :
    queue T ⊑_{fun q (l : List T × List T) => q = l.2 ++ l.1} (pipe T).denote := by
  apply Module.refines_φ_of_evStep
  · rintro p v q ⟨l₁, l₂⟩ q' rfl he
    simp only [queue, prim1_inp] at he
    obtain ⟨rfl, x, rfl, rfl⟩ := he
    exact ⟨(l₁ ++ [x], l₂), _, pipe_enq.mpr ⟨rfl, x, rfl, rfl, rfl⟩, .done _, by simp⟩
  · rintro p v q ⟨l₁, l₂⟩ q' rfl he
    simp only [queue, prim1_out] at he
    obtain ⟨rfl, x, rfl, he⟩ := he
    exact ⟨([], l₂ ++ l₁), ([], q'), flush l₁ l₂, pipe_deq.mpr ⟨rfl, x, rfl, by simp [he], rfl⟩, by simp⟩
  · simp [queue]

theorem queue_refines_pipe : queue T ⊑[CM.outputsFirst] (pipe T).denote := by
  refine ⟨inferInstance, _, Module.refines_cm_of_movers queue_refines_pipe_φ ?_ ?_ ?_, ?_⟩
  · simp [CM.outputsFirst]
  · intro p q v _ τ hτ
    simp only [pipe_internals, List.mem_singleton] at hτ
    subst hτ
    exact deq_moves_move
  · intro p q v _ τ hτ
    simp only [pipe_internals, List.mem_singleton] at hτ
    subst hτ
    exact move_moves_enq
  · intro q hq
    simp only [queue, prim1_init_state] at hq
    subst hq
    exact ⟨([], []), ⟨rfl, rfl⟩, rfl⟩

/-! ## 3. Using the pipeline inside a larger design -/

variable (T) in
/-- `rule dup; q.enq(r); q.enq(r); endrule`: two `enq`s in one atomic step. -/
def dup : Action String := [⟨port "r" "read", port "f1" "enq"⟩, ⟨port "r" "read", port "f1" "enq"⟩]

/-- The producer, over any queue-like submodule `q`. -/
def producer {Q : Type} (q : Module String Q) (init : T) : Design String (T × Q) :=
  ⟨(register T "r" init).product q, [dup]⟩

/-- The producer's matrix: the register's, and `outputsFirst` for the queue. -/
def producerCM (init : T) : CM String :=
  CM.sum (register T "r" init).owns CM.readsBeforeWrite CM.outputsFirst

theorem dup_schedulable {init : T} : Design.Schedulable (producerCM init) [dup] := by
  simp [Design.Schedulable, dup, Action.ports, producerCM, CM.sum, CM.readsBeforeWrite, CM.outputsFirst]

/-- The producer built on the pipeline implements the producer built on a queue. -/
theorem producer_impl {init : T} :
    (producer (pipe T).denote init).denote ⊑[producerCM init] (producer (queue T) init).denote :=
  Design.refines_product Module.refines_cm_refl pipe_refines_queue dup_schedulable

/-- And conversely: the queue implements the pipeline inside the producer. -/
theorem producer_spec {init : T} :
    (producer (queue T) init).denote ⊑[producerCM init] (producer (pipe T).denote init).denote :=
  Design.refines_product Module.refines_cm_refl queue_refines_pipe dup_schedulable

end Pipeline

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Pipeline.pipe_refines_queue
#print axioms Graphiti.AtomicActions.Pipeline.queue_refines_pipe
#print axioms Graphiti.AtomicActions.Pipeline.producer_impl
#print axioms Graphiti.AtomicActions.Pipeline.producer_spec
