/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Multi

@[expose] public section

/-!
# A queue with a separate read, and a source of `Unit`

- `queue T n`: an unbounded queue with a read `first` (output, state unchanged)
  and two actions, `enq` and `deq` (inputs; `deq` takes a `Unit`).  Unlike
  `fifo`, whose `deq` returns the item and removes it, its outputs are pure
  reads, so `CM.readsBeforeWrite` means "any reads, then at most one action".
- `tick n`: a node without state that always offers a `Unit`.  A rule calls an
  action without argument by wiring `tick` to it.
-/

namespace Graphiti

namespace AtomicActions

/-- An unbounded queue whose read, `first`, is separate from `deq`. -/
def queue (T : Type) (n : String) : Module String (List T) :=
  primN
    [(port n "enq", ⟨T, fun q x q' => q' = q ++ [x]⟩),
      (port n "deq", ⟨Unit, fun q _ q' => ∃ x, q = x :: q'⟩)]
    [(port n "first", ⟨T, fun q x q' => q' = q ∧ ∃ r, q = x :: r⟩)]
    (· = [])

/-- Always offers a `Unit`. -/
def tick (n : String) : Module String Unit :=
  primN [] [(port n "out", ⟨Unit, fun _ _ _ => True⟩)] (fun _ => True)

variable {T : Type} {n : String}

theorem exists_unit_val {v : Σ T : Type, T} : (∃ x : Unit, v = ⟨Unit, x⟩) ↔ v = ⟨Unit, ()⟩ :=
  ⟨fun ⟨_, h⟩ => h, fun h => ⟨(), h⟩⟩

/-! ## Datasheets -/

@[simp] theorem queue_inp {p v q q'} :
    (queue T n).evStep (.inp p v) q q' ↔
      (p = port n "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [x]) ∨
      (p = port n "deq" ∧ v = ⟨Unit, ()⟩ ∧ ∃ x, q = x :: q') := by
  simp only [queue, primN_inp, PortList.Fires]
  split <;> simp_all [exists_unit_val]

@[simp] theorem queue_out {p v q q'} :
    (queue T n).evStep (.out p v) q q' ↔
      p = port n "first" ∧ q' = q ∧ ∃ (x : T) (r : _), v = ⟨T, x⟩ ∧ q = x :: r := by
  simp only [queue, primN_out, PortList.Fires]
  grind

@[simp] theorem queue_owns_inp {p} :
    (queue T n).owns (.inp p) = decide (p = port n "enq" ∨ p = port n "deq") := by
  simp [queue]

@[simp] theorem queue_owns_out {p} : (queue T n).owns (.out p) = decide (p = port n "first") := by
  simp [queue]

@[simp] theorem queue_internals : (queue T n).internals = [] := rfl

@[simp] theorem tick_inp {p v s s'} : ¬ (tick n).evStep (.inp p v) s s' := by
  simp [tick, PortList.Fires]

@[simp] theorem tick_out {p v s s'} :
    (tick n).evStep (.out p v) s s' ↔ p = port n "out" ∧ v = ⟨Unit, ()⟩ := by
  simp [tick, PortList.Fires, exists_unit_val]

@[simp] theorem tick_owns_inp {p} : (tick n).owns (.inp p) = false := by
  simp [tick]

@[simp] theorem tick_owns_out {p} : (tick n).owns (.out p) = decide (p = port n "out") := by
  simp [tick]

end AtomicActions

end Graphiti
