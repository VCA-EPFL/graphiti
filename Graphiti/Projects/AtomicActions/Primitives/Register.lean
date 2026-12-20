/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Basic

@[expose] public section

/-!
# Registers

`register T n init`: instance `n` holding a `T`, with methods
- `read` (output): returns the value, state unchanged;
- `write` (input): overwrites the value.

Its matrix is `CM.readsBeforeWrite` (Bluespec's `_read CF _read`,
`_read SB _write`, `_write C _write`).  A register has no internal rules, so any
implementation of it satisfies every matrix (`refines_cm_of_refines_no_internals`).
-/

namespace Graphiti

namespace AtomicActions

/-- A register. -/
def register (T : Type) (n : String) (init : T) : Module String T :=
  prim1 T (port n "write") (port n "read") (fun _ v s' => s' = v) (fun s v s' => v = s ∧ s' = s)
    (· = init)

variable {T : Type} {n : String} {init : T}

/-! ## Datasheet -/

@[simp] theorem register_write {p v s s'} :
    (register T n init).evStep (.inp p v) s s' ↔ p = port n "write" ∧ v = ⟨T, s'⟩ := by
  simp [register, prim1_inp]

@[simp] theorem register_read {p v s s'} :
    (register T n init).evStep (.out p v) s s' ↔ p = port n "read" ∧ v = ⟨T, s⟩ ∧ s' = s := by
  simp only [register, prim1_out]
  grind

@[simp] theorem register_owns_inp {p} : (register T n init).owns (.inp p) = decide (p = port n "write") := by
  simp [register]

@[simp] theorem register_owns_out {p} : (register T n init).owns (.out p) = decide (p = port n "read") := by
  simp [register]

@[simp] theorem register_internals : (register T n init).internals = [] := rfl

end AtomicActions

end Graphiti
