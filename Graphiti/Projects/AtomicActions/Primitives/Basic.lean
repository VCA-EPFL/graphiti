/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Congruence

@[expose] public section

/-!
# Primitives with one input and one output method

`prim1 T i o ri ro init` has one input method `i` and one output method `o`,
both carrying values of type `T`, and no internal rules.  Registers, FIFOs and
one-place buffers are all of this shape.

The datasheet lemmas describe each port without casts: an event on `i` is a
value `⟨T, x⟩` with `ri s x s'`, any other input port never fires; same for `o`.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

/-- Method `m` of submodule instance `n`. -/
abbrev port (n m : String) : InternalPort String := ⟨.internal n, m⟩

/-- Lookup in a one-port map; used by the primitives' datasheets. -/
theorem find?_single {β} {k p : InternalPort String} {x : β} :
    (AssocList.cons k x .nil).find? p = if k = p then some x else none := by
  by_cases h : k = p
  · subst h; simp
  · rw [AssocList.find?_cons_neq h]; simp [h]

/-- A primitive with one input and one output method. -/
def prim1 {S : Type _} (T : Type) (i o : InternalPort String) (ri ro : S → T → S → Prop)
    (init : S → Prop) : Module String S where
  inputs := .cons i ⟨T, ri⟩ .nil
  outputs := .cons o ⟨T, ro⟩ .nil
  init_state := init

variable {S T : Type} {i o : InternalPort String} {ri ro : S → T → S → Prop} {init : S → Prop}

theorem prim1_inp {p v s s'} :
    (prim1 T i o ri ro init).evStep (.inp p v) s s' ↔ p = i ∧ ∃ x : T, v = ⟨T, x⟩ ∧ ri s x s' := by
  by_cases h : p = i
  · subst h
    rw [Module.evStep_inp_of_find (m := prim1 T p o ri ro init) (r := ri) (by simp [prim1, -AssocList.find?_eq])]
    simp
  · simpa [h] using Module.evStep_inp_of_find_none (m := prim1 T i o ri ro init)
      (by simp [prim1, find?_single, Ne.symm h])

theorem prim1_out {p v s s'} :
    (prim1 T i o ri ro init).evStep (.out p v) s s' ↔ p = o ∧ ∃ x : T, v = ⟨T, x⟩ ∧ ro s x s' := by
  by_cases h : p = o
  · subst h
    rw [Module.evStep_out_of_find (m := prim1 T i p ri ro init) (r := ro) (by simp [prim1, -AssocList.find?_eq])]
    simp
  · simpa [h] using Module.evStep_out_of_find_none (m := prim1 T i o ri ro init)
      (by simp [prim1, find?_single, Ne.symm h])

@[simp] theorem prim1_owns_inp {p} : (prim1 T i o ri ro init).owns (.inp p) = decide (p = i) := by
  simp only [prim1, Module.owns, find?_single, eq_comm (b := p)]
  split <;> simp_all

@[simp] theorem prim1_owns_out {p} : (prim1 T i o ri ro init).owns (.out p) = decide (p = o) := by
  simp only [prim1, Module.owns, find?_single, eq_comm (b := p)]
  split <;> simp_all

@[simp] theorem prim1_internals : (prim1 T i o ri ro init).internals = [] := rfl

@[simp] theorem prim1_init_state {s} : (prim1 T i o ri ro init).init_state s ↔ init s := Iff.rfl

/-- Two one-method primitives with the same ports and types match. -/
instance prim1_MatchInterface {S' : Type} {ri' ro' : S' → T → S' → Prop} {init' : S' → Prop} :
    MatchInterface (prim1 T i o ri ro init) (prim1 T i o ri' ro' init') where
  inputs_present p := by by_cases h : i = p <;> simp [prim1, find?_single, h, -AssocList.find?_eq]
  outputs_present p := by by_cases h : o = p <;> simp [prim1, find?_single, h, -AssocList.find?_eq]
  input_types p := by by_cases h : i = p <;> simp [prim1, PortMap.getIO, find?_single, h, -AssocList.find?_eq]
  output_types p := by by_cases h : o = p <;> simp [prim1, PortMap.getIO, find?_single, h, -AssocList.find?_eq]

end AtomicActions

end Graphiti
