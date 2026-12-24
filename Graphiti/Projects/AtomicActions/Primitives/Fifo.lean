/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Basic

@[expose] public section

/-!
# FIFOs

Two queues with methods `enq` (input) and `deq` (output):

- `fifo T n`: unbounded;
- `fifoFrom l n`: the same, with the elements `l` at the start;
- `slot T n`: one place (Bluespec's `mkFIFO1`): `enq` needs it empty, `deq`
  needs it full.

Neither has internal rules.
-/

namespace Graphiti

namespace AtomicActions

/-- An unbounded FIFO. -/
def fifo (T : Type) (n : String) : Module String (List T) :=
  prim1 T (port n "enq") (port n "deq") (fun q v q' => q' = q ++ [v]) (fun q v q' => q = v :: q')
    (· = [])

/-- An unbounded FIFO that starts with the elements `l`. -/
def fifoFrom {T : Type} (l : List T) (n : String) : Module String (List T) :=
  { fifo T n with init_state := (· = l) }

/-- A one-place buffer. -/
def slot (T : Type) (n : String) : Module String (Option T) :=
  prim1 T (port n "enq") (port n "deq") (fun s v s' => s = none ∧ s' = some v)
    (fun s v s' => s = some v ∧ s' = none) (· = none)

variable {T : Type} {n : String}

/-! ## Datasheets -/

@[simp] theorem fifo_enq {p v q q'} :
    (fifo T n).evStep (.inp p v) q q' ↔ p = port n "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [x] := by
  simp [fifo, prim1_inp]

@[simp] theorem fifo_deq {p v q q'} :
    (fifo T n).evStep (.out p v) q q' ↔ p = port n "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q = x :: q' := by
  simp [fifo, prim1_out]

@[simp] theorem fifo_owns_inp {p} : (fifo T n).owns (.inp p) = decide (p = port n "enq") := by
  simp [fifo]

@[simp] theorem fifo_owns_out {p} : (fifo T n).owns (.out p) = decide (p = port n "deq") := by
  simp [fifo]

@[simp] theorem fifo_internals : (fifo T n).internals = [] := rfl

@[simp] theorem fifoFrom_enq {l p v q q'} : (fifoFrom l n).evStep (.inp p v) q q' ↔
    p = port n "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [x] :=
  fifo_enq

@[simp] theorem fifoFrom_deq {l p v q q'} : (fifoFrom l n).evStep (.out p v) q q' ↔
    p = port n "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q = x :: q' :=
  fifo_deq

@[simp] theorem fifoFrom_owns_inp {l : List T} {p} :
    (fifoFrom l n).owns (.inp p) = decide (p = port n "enq") :=
  fifo_owns_inp

@[simp] theorem fifoFrom_owns_out {l : List T} {p} :
    (fifoFrom l n).owns (.out p) = decide (p = port n "deq") :=
  fifo_owns_out

@[simp] theorem fifoFrom_internals {l : List T} : (fifoFrom l n).internals = [] := rfl

@[simp] theorem slot_enq {p v s s'} :
    (slot T n).evStep (.inp p v) s s' ↔
      p = port n "enq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ s = none ∧ s' = some x := by
  simp [slot, prim1_inp]

@[simp] theorem slot_deq {p v s s'} :
    (slot T n).evStep (.out p v) s s' ↔
      p = port n "deq" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ s = some x ∧ s' = none := by
  simp [slot, prim1_out]

@[simp] theorem slot_owns_inp {p} : (slot T n).owns (.inp p) = decide (p = port n "enq") := by
  simp [slot]

@[simp] theorem slot_owns_out {p} : (slot T n).owns (.out p) = decide (p = port n "deq") := by
  simp [slot]

@[simp] theorem slot_internals : (slot T n).internals = [] := rfl

end AtomicActions

end Graphiti
