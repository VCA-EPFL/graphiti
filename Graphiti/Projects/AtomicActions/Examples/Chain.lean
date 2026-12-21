/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Design
public import Graphiti.Projects.AtomicActions.Primitives.Fifo
public import Graphiti.Projects.AtomicActions.Primitives.Register
public import Graphiti.Projects.AtomicActions.Primitives.Nodes

@[expose] public section

/-!
# Modularity: pipelines of any shape from one two-stage proof

`chain m₁ m₂ o i` is the design with body `m₁ × m₂` and one action, the wire
`o → i` from `m₁` to `m₂`.  Its methods are `m₁`'s other ports and `m₂`'s.

The only design proof in this file is `chain_refines_queue`: two queues in a
row implement one queue.  Everything else is modularity:

- `chain_left`, `chain_right`: substitution (`Module.refines_cm_withActions`)
  inside `chain`;
- `chain_queues`: **if `m₁` and `m₂` each implement a queue, so does
  `chain m₁ m₂`** — a fact about designs, used inside other designs;
- `fifo3`, `fifo4`: three- and four-stage pipelines, left-nested and balanced,
  each a one-line consequence;
- `fan_pipelined`: the pipeline reused in a different design (the fan-out of
  `Litmus.fanOut`, with a `fork2` node and two registers), whose own step is
  computed once on the simple queue (`fan_step`).

All refinements are relative to `CM.top`: every batch of the pipeline's methods,
in any order, is a batch of the queue.  By `refines_cm.mono`, they hold for
every other matrix too.

`Pipeline.lean` uses the two-FIFO chain in both directions; `Inbox.lean` shows
what goes wrong when the first stage has only one place.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Chain

variable (T : Type)

/-- An unbounded queue, entered at `i` and left at `o`. -/
def queue (i o : InternalPort String) : Module String (List T) :=
  prim1 T i o (fun q v q' => q' = q ++ [v]) (fun q v q' => q = v :: q') (· = [])

/-- A FIFO is a queue with its usual port names. -/
theorem fifo_eq_queue {n : String} : fifo T n = queue T (port n "enq") (port n "deq") := rfl

/-- Two stages: `m₁`'s output `o` feeds `m₂`'s input `i`. -/
def chain {S₁ S₂ : Type} (m₁ : Module String S₁) (m₂ : Module String S₂)
    (o i : InternalPort String) : Module String (S₁ × S₂) :=
  (m₁.product m₂).withActions CM.top [[⟨o, i⟩]]

variable {T} {i₁ o₁ i₂ o₂ : InternalPort String}

/-! ## Datasheets -/

@[simp] theorem queue_enq {i o p v q q'} :
    (queue T i o).evStep (.inp p v) q q' ↔ p = i ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [x] := by
  simp [queue, prim1_inp]

@[simp] theorem queue_deq {i o p v q q'} :
    (queue T i o).evStep (.out p v) q q' ↔ p = o ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q = x :: q' := by
  simp [queue, prim1_out]

@[simp] theorem queue_owns_inp {i o p} : (queue T i o).owns (.inp p) = decide (p = i) := by
  simp [queue]

@[simp] theorem queue_owns_out {i o p} : (queue T i o).owns (.out p) = decide (p = o) := by
  simp [queue]

@[simp] theorem queue_internals {i o} : (queue T i o).internals = [] := rfl

theorem chain_enq (hi : i₁ ≠ i₂) {p v l₁ l₂ l₁' l₂'} :
    (chain (queue T i₁ o₁) (queue T i₂ o₂) o₁ i₂).evStep (.inp p v) (l₁, l₂) (l₁', l₂') ↔
      p = i₁ ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₁' = l₁ ++ [x] ∧ l₂' = l₂ := by
  simp [chain, Module.evStep_withActions, Module.evStep_product, Action.inputs, Ev.ref,
    PortRef.HiddenBy]
  grind

theorem chain_deq (ho : o₁ ≠ o₂) {p v l₁ l₂ l₁' l₂'} :
    (chain (queue T i₁ o₁) (queue T i₂ o₂) o₁ i₂).evStep (.out p v) (l₁, l₂) (l₁', l₂') ↔
      p = o₂ ∧ ∃ x : T, v = ⟨T, x⟩ ∧ l₂ = x :: l₂' ∧ l₁' = l₁ := by
  simp [chain, Module.evStep_withActions, Module.evStep_product, Action.outputs, Ev.ref,
    PortRef.HiddenBy]
  grind

/-- The internal action moves the head of the first queue to the second. -/
theorem chain_move (hi : i₁ ≠ i₂) {l₁ l₂ l₁' l₂' : List T} :
    ((queue T i₁ o₁).product (queue T i₂ o₂)).fire CM.top [⟨o₁, i₂⟩] (l₁, l₂) (l₁', l₂') ↔
      ∃ x, l₁ = x :: l₁' ∧ l₂' = l₂ ++ [x] := by
  rw [Module.fire_wire CM.top_separates (by simp) (by simp [Ne.symm hi])]
  simp
  grind

theorem chain_matchInterface (hi : i₁ ≠ i₂) (ho : o₁ ≠ o₂) :
    MatchInterface (chain (queue T i₁ o₁) (queue T i₂ o₂) o₁ i₂) (queue T i₁ o₂) := by
  apply MatchInterface_simpler <;> intro p <;> simp only [AssocList.find?_mapVal, chain,
    Module.withActions, Module.find?_fst_hide_inputs, Module.find?_fst_hide_outputs,
    Module.addRules_inputs, Module.addRules_outputs, Module.find?_fst_product_inputs,
    Module.find?_fst_product_outputs]
    <;> simp [queue, prim1, find?_single, Action.inputs, Action.outputs, -AssocList.find?_eq]
    <;> grind

/-! ## The one design proof -/

theorem existSR_nil {S : Type _} {s s' : S} : existSR [] s s' ↔ s = s' :=
  ⟨existSR_norules s s', fun h => h ▸ .done s⟩

/-- **Two queues in a row implement one queue**, for every batch of methods.
The queue reads `l₂ ++ l₁`: the second stage holds the oldest values. -/
theorem chain_refines_queue (hi : i₁ ≠ i₂) (ho : o₁ ≠ o₂) :
    chain (queue T i₁ o₁) (queue T i₂ o₂) o₁ i₂ ⊑[CM.top] queue T i₁ o₂ := by
  have := chain_matchInterface (T := T) hi ho
  apply Module.refines_cm_of_refines_no_internals _ rfl
  refine ⟨inferInstance, fun l q => q = l.2 ++ l.1, Module.refines_φ_of_evStep ?_ ?_ ?_, ?_⟩
  · rintro p v ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    simp only [chain_enq hi] at he
    simp [existSR_nil]
    grind
  · rintro p v ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    simp only [chain_deq ho] at he
    simp [existSR_nil]
    grind
  · rintro r hr ⟨l₁, l₂⟩ q ⟨l₁', l₂'⟩ rfl he
    rw [show (chain (queue T i₁ o₁) (queue T i₂ o₂) o₁ i₂).internals =
      [((queue T i₁ o₁).product (queue T i₂ o₂)).fire CM.top [⟨o₁, i₂⟩]] from rfl,
      List.mem_singleton] at hr
    subst hr
    rw [chain_move hi] at he
    obtain ⟨x, rfl, rfl⟩ := he
    simp [existSR_nil]
  · rintro ⟨l₁, l₂⟩ ⟨rfl, rfl⟩
    simp [queue]

/-! ## Modularity -/

variable {S S' : Type} {m : Module String S} {s : Module String S'}

/-- Substitution in the first stage. -/
theorem chain_left {Q : Type} {q : Module String Q} {o i} (h : m ⊑[CM.top] s) :
    chain m q o i ⊑[CM.top] chain s q o i := by
  simpa [chain, CM.sum_top] using
    Module.refines_cm_withActions_product (as := [[⟨o, i⟩]]) h
      (Module.refines_cm_refl (cm := CM.top) (m := q))

/-- Substitution in the second stage. -/
theorem chain_right {Q : Type} {q : Module String Q} {o i} (h : m ⊑[CM.top] s) :
    chain q m o i ⊑[CM.top] chain q s o i := by
  simpa [chain, CM.sum_top] using
    Module.refines_cm_withActions_product (as := [[⟨o, i⟩]])
      (Module.refines_cm_refl (cm := CM.top) (m := q)) h

/-- **Pipelines compose.**  If each stage implements a queue, the two stages in
a row implement a queue. -/
theorem chain_queues {S₁ S₂ : Type} {m₁ : Module String S₁} {m₂ : Module String S₂}
    (h₁ : m₁ ⊑[CM.top] queue T i₁ o₁) (h₂ : m₂ ⊑[CM.top] queue T i₂ o₂)
    (hi : i₁ ≠ i₂) (ho : o₁ ≠ o₂) :
    chain m₁ m₂ o₁ i₂ ⊑[CM.top] queue T i₁ o₂ :=
  Module.refines_cm_trans (chain_left h₁)
    (Module.refines_cm_trans (chain_right (q := queue T i₁ o₁) h₂) (chain_refines_queue hi ho))

/-! ## Pipelines -/

theorem fifo_queue {n : String} : fifo T n ⊑[CM.top] queue T (port n "enq") (port n "deq") :=
  Module.refines_cm_refl

/-- Two FIFOs. -/
theorem fifo2 {a b : String} (h : a ≠ b) :
    chain (fifo T a) (fifo T b) (port a "deq") (port b "enq")
      ⊑[CM.top] queue T (port a "enq") (port b "deq") :=
  chain_queues fifo_queue fifo_queue (by simpa using h) (by simpa using h)

/-- Three FIFOs: the two-stage pipeline used as the first stage of another
design. -/
theorem fifo3 :
    chain (chain (fifo T "a") (fifo T "b") (port "a" "deq") (port "b" "enq")) (fifo T "c")
        (port "b" "deq") (port "c" "enq")
      ⊑[CM.top] queue T (port "a" "enq") (port "c" "deq") :=
  chain_queues (fifo2 (by simp)) fifo_queue (by simp) (by simp)

/-- Four FIFOs, as two two-stage pipelines. -/
theorem fifo4 :
    chain (chain (fifo T "a") (fifo T "b") (port "a" "deq") (port "b" "enq"))
        (chain (fifo T "c") (fifo T "d") (port "c" "deq") (port "d" "enq"))
        (port "b" "deq") (port "c" "enq")
      ⊑[CM.top] queue T (port "a" "enq") (port "d" "deq") :=
  chain_queues (fifo2 (by simp)) (fifo2 (by simp)) (by simp) (by simp)

/-! ## Reuse in another design: fan-out -/

section Fan

variable {S : Type} {i₁ i₂ : T}

/-- One value from `o` to two registers, through a `fork2` node. -/
def fanAction (o : InternalPort String) : Action String :=
  [⟨o, port "f" "in"⟩, ⟨port "f" "out0", port "r1" "write"⟩,
    ⟨port "f" "out1", port "r2" "write"⟩]

variable (T) in
/-- The registers and the fork. -/
def fanRest (i₁ i₂ : T) : Module String ((T × T) × (List T × List T)) :=
  ((register T "r1" i₁).product (register T "r2" i₂)).product (fork2Node T "f")

/-- The fan-out design around a queue-like module `m` with output `o`. -/
def fan (m : Module String S) (o : InternalPort String) (i₁ i₂ : T) :
    Module String (S × (T × T) × (List T × List T)) :=
  (m.product (fanRest T i₁ i₂)).withActions CM.top [fanAction o]

/-- Substitution in the fan-out design. -/
theorem fan_subst {S' : Type} {m : Module String S} {s : Module String S'} {o}
    (h : m ⊑[CM.top] s) : fan m o i₁ i₂ ⊑[CM.top] fan s o i₁ i₂ := by
  simpa [fan, CM.sum_top] using
    Module.refines_cm_withActions_product (as := [fanAction o]) h
      (Module.refines_cm_refl (cm := CM.top) (m := fanRest T i₁ i₂))

/-- **The pipeline, reused.**  The fan-out design around a two-stage pipeline
implements the fan-out design around a single queue: one line, from `fifo2`. -/
theorem fan_pipelined :
    fan (chain (fifo T "a") (fifo T "b") (port "a" "deq") (port "b" "enq")) (port "b" "deq") i₁ i₂
      ⊑[CM.top] fan (queue T (port "a" "enq") (port "b" "deq")) (port "b" "deq") i₁ i₂ :=
  fan_subst (fifo2 (by simp))

/-- The step of the spec design, from an empty fork: the queue is dequeued
once, both registers get its head, and the fork is empty again. -/
theorem fan_step {q q' : List T} {x₁ x₂ x₁' x₂' : T} {s'} :
    ((queue T (port "a" "enq") (port "b" "deq")).product (fanRest T i₁ i₂)).fire CM.top
        (fanAction (port "b" "deq")) (q, (x₁, x₂), ([], [])) (q', (x₁', x₂'), s') ↔
      s' = ([], []) ∧ ∃ v, q = v :: q' ∧ x₁' = v ∧ x₂' = v := by
  simp [Module.fire, fanRest, fanAction, Action.events, exists_vals_succ,
    Module.fireEv_product, Ev.ref, List.filter_cons]
  grind

end Fan

end Chain

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Chain.chain_refines_queue
#print axioms Graphiti.AtomicActions.Chain.chain_queues
#print axioms Graphiti.AtomicActions.Chain.fifo3
#print axioms Graphiti.AtomicActions.Chain.fifo4
#print axioms Graphiti.AtomicActions.Chain.fan_pipelined
#print axioms Graphiti.AtomicActions.Chain.fan_step
