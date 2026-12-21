/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Examples.Chain

@[expose] public section

/-!
# Example: a two-stage pipeline and a queue replace each other

```
module mkPipe;
  FIFO#(t) f1 <- mkFIFO;   FIFO#(t) f2 <- mkFIFO;
  rule move; f2.enq(f1.first); f1.deq; endrule
  // methods: f1.enq, f2.deq
endmodule
```

`pipe` is `Chain.chain` on two FIFOs.

1. `pipe_refines_queue`: the pipeline implements one queue, relative to every
   matrix (an instance of `Chain.fifo2`).
2. `queue_refines_pipe`: one queue implements the pipeline, relative to
   `CM.outputsFirst` (several `deq`s and `enq`s per batch, `deq` before `enq`).
   The pipeline has an internal rule, so this matrix does not come for free:
   the bridge `refines_cm_of_movers` reduces it to two mover facts,
   `deq_moves_move` and `move_moves_enq`.
3. `producer`: a register and a queue, and a rule that enqueues the register
   twice in one step (`dup_fire`).  The pipeline and the queue replace each
   other inside it (`producer_impl`, `producer_spec`), by substitution.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Pipeline

open Chain

variable {T : Type}

/-! ## The two-FIFO pipeline, both ways -/

section Pipe

variable (T) in
/-- The two FIFOs side by side. -/
def body : Module String (List T × List T) := (fifo T "f1").product (fifo T "f2")

/-- `rule move; f2.enq(f1.first); f1.deq; endrule` -/
def move : Action String := [⟨port "f1" "deq", port "f2" "enq"⟩]

variable (T) in
/-- The design. -/
def pipe : Module String (List T × List T) :=
  chain (fifo T "f1") (fifo T "f2") (port "f1" "deq") (port "f2" "enq")

variable (T) in
/-- The spec: one queue, entered at `f1.enq` and left at `f2.deq`. -/
abbrev bigQueue : Module String (List T) := queue T (port "f1" "enq") (port "f2" "deq")

theorem pipe_enq {p v l₁ l₂ l₁' l₂'} :
    (pipe T).evStep (.inp p v) (l₁, l₂) (l₁', l₂') ↔
      p = port "f1" "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₁' = l₁ ++ [x] ∧ l₂' = l₂ :=
  chain_enq (by simp)

theorem pipe_deq {p v l₁ l₂ l₁' l₂'} :
    (pipe T).evStep (.out p v) (l₁, l₂) (l₁', l₂') ↔
      p = port "f2" "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₂ = x :: l₂' ∧ l₁' = l₁ :=
  chain_deq (by simp)

theorem pipe_move {l₁ l₂ l₁' l₂' : List T} :
    (body T).fire CM.top move (l₁, l₂) (l₁', l₂') ↔ ∃ x, l₁ = x :: l₁' ∧ l₂' = l₂ ++ [x] :=
  chain_move (by simp)

theorem pipe_internals : (pipe T).internals = [(body T).fire CM.top move] := rfl

instance : MatchInterface (pipe T) (bigQueue T) := chain_matchInterface (by simp) (by simp)

instance : MatchInterface (bigQueue T) (pipe T) := MatchInterface_symmetric _ inferInstance

/-- The pipeline implements the queue, relative to every matrix. -/
theorem pipe_refines_queue {cm : CM String} : pipe T ⊑[cm] bigQueue T :=
  Module.refines_cm.mono (fun _ _ _ => trivial) (fifo2 (by simp))

/-- `deq` is a left mover: it can be done before a `move`. -/
theorem deq_moves_move {p v} :
    Module.Moves ((pipe T).evStep (.out p v)) ((body T).fire CM.top move) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h₁ h₂
  obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_deq.mp h₁
  obtain ⟨y, rfl, rfl⟩ := pipe_move.mp h₂
  exact ⟨(c₁, x :: b₂ ++ [y]), pipe_move.mpr ⟨y, rfl, rfl⟩, pipe_deq.mpr ⟨rfl, x, rfl, rfl, rfl⟩⟩

/-- `move` is a right mover: it can be done after an `enq`. -/
theorem move_moves_enq {p v} :
    Module.Moves ((body T).fire CM.top move) ((pipe T).evStep (.inp p v)) := by
  rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ ⟨c₁, c₂⟩ h₁ h₂
  obtain ⟨y, rfl, rfl⟩ := pipe_move.mp h₁
  obtain ⟨rfl, x, rfl, rfl, rfl⟩ := pipe_enq.mp h₂
  exact ⟨(y :: b₁ ++ [x], a₂), pipe_enq.mpr ⟨rfl, x, rfl, rfl, rfl⟩, pipe_move.mpr ⟨y, rfl, rfl⟩⟩

/-- Flushing the first stage. -/
theorem flush (l₁ l₂ : List T) : existSR (pipe T).internals (l₁, l₂) ([], l₂ ++ l₁) := by
  induction l₁ generalizing l₂ with
  | nil => simpa using existSR.done _
  | cons x xs ih =>
    have := ih (l₂ ++ [x])
    simp only [List.append_assoc, List.singleton_append] at this
    exact .step _ (xs, l₂ ++ [x]) _ _ (by simp [pipe_internals]) (pipe_move.mpr ⟨x, rfl, rfl⟩) this

theorem queue_refines_pipe_φ :
    bigQueue T ⊑_{fun q (l : List T × List T) => q = l.2 ++ l.1} pipe T := by
  apply Module.refines_φ_of_evStep
  · rintro p v q ⟨l₁, l₂⟩ q' rfl he
    obtain ⟨rfl, x, rfl, rfl⟩ := queue_enq.mp he
    exact ⟨(l₁ ++ [x], l₂), _, pipe_enq.mpr ⟨rfl, x, rfl, rfl, rfl⟩, .done _, by simp⟩
  · rintro p v q ⟨l₁, l₂⟩ q' rfl he
    obtain ⟨rfl, x, rfl, hq⟩ := queue_deq.mp he
    exact ⟨([], l₂ ++ l₁), ([], q'), flush l₁ l₂, pipe_deq.mpr ⟨rfl, x, rfl, by simpa using hq, rfl⟩,
      by simp⟩
  · simp [bigQueue]

/-- **The queue implements the pipeline**, relative to `CM.outputsFirst`. -/
theorem queue_refines_pipe : bigQueue T ⊑[CM.outputsFirst] pipe T := by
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

end Pipe

/-! ## Use in a larger design: the producer -/

section Producer

variable {init : T}

/-- `rule dup; q.enq(r); q.enq(r); endrule`: two `enq`s in one atomic step. -/
def dup : Action String :=
  [⟨port "r" "read", port "f1" "enq"⟩, ⟨port "r" "read", port "f1" "enq"⟩]

variable (T) in
/-- The producer's matrix: the register's, and `outputsFirst` for the queue,
which lets several `enq`s happen in one step. -/
def producerCM (init : T) : CM String :=
  CM.sum (register T "r" init).owns CM.readsBeforeWrite CM.outputsFirst

/-- The producer, over any queue-like submodule `q`. -/
def producer {Q : Type} (q : Module String Q) (init : T) : Module String (T × Q) :=
  ((register T "r" init).product q).withActions (producerCM T init) [dup]

theorem dup_orderable : dup.Orderable (producerCM T init) := by
  simp [Action.Orderable, dup, Action.ports, producerCM, CM.readsBeforeWrite, CM.outputsFirst,
    List.pairwise_cons]

/-- The rule enqueues the register twice.  Both `enq`s carry the same value,
so their two allowed orders agree. -/
theorem dup_fire {x x' : T} {q q' : List T} :
    ((register T "r" init).product (bigQueue T)).fire (producerCM T init) dup (x, q) (x', q') ↔
      x' = x ∧ q' = q ++ [x, x] := by
  simp [Module.fire, dup, Action.events, exists_vals_succ, producerCM, Ev.ref, List.filter_cons]
  simp [Module.fireEv, List.perm_pair_iff, Ev.ref, CM.readsBeforeWrite, CM.outputsFirst]
  constructor
  · grind
  · intro ⟨h₁, h₂⟩
    refine ⟨⟨T, x⟩, ⟨T, x⟩, ?_⟩
    simp [h₁, h₂]

/-- The producer built on the pipeline implements the producer built on a
queue. -/
theorem producer_impl :
    producer (pipe T) init ⊑[producerCM T init] producer (bigQueue T) init :=
  Module.refines_cm_withActions_product Module.refines_cm_refl pipe_refines_queue

/-- And conversely: the queue implements the pipeline inside the producer. -/
theorem producer_spec :
    producer (bigQueue T) init ⊑[producerCM T init] producer (pipe T) init :=
  Module.refines_cm_withActions_product Module.refines_cm_refl queue_refines_pipe

end Producer

end Pipeline

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Pipeline.pipe_refines_queue
#print axioms Graphiti.AtomicActions.Pipeline.queue_refines_pipe
#print axioms Graphiti.AtomicActions.Pipeline.dup_fire
#print axioms Graphiti.AtomicActions.Pipeline.producer_impl
#print axioms Graphiti.AtomicActions.Pipeline.producer_spec
