/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.OrderFree.Semantics
public import Graphiti.Projects.AtomicActions.Primitives.Basic

@[expose] public section

/-!
# Transient nodes: `pure f` and `fork2`

Under (F) (`notes/action-order.md`, Q4), an action is a list of one-to-one
connections; computation and fan-out are explicit nodes, as in Graphiti's
dataflow graphs.  These nodes are *transient*: every action that uses one fills
it and drains it.  Their datasheets below say what one action does to an empty
node: it comes back empty, and it only constrains the values on its ports.

- `pure f`: the output is `f` of the input.
- `fork2`: the input and both outputs carry the same value (a net).

With `Module.fireEv_elim`, such a node next to the rest of a design is replaced
by this value constraint, so the "empty between actions" invariant is proved
once per node, not once per example.

In both datasheets the matrix only has to *allow* the input first: the outputs
cannot fire on an empty node, so no other order ever fires.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

variable {T : Type} {n : String}

/-! ## `pure f` -/

variable (T) in
/-- A `pure f` node, as in Graphiti's dataflow library: a queue that applies `f`
on the way in. -/
def pureNode (f : T → T) (n : String) : Module String (List T) :=
  prim1 T (port n "in") (port n "out") (fun q x q' => q' = q ++ [f x]) (fun q y q' => q = y :: q')
    (· = [])

variable {f : T → T}

@[simp] theorem pureNode_in {p v q q'} :
    (pureNode T f n).evStep (.inp p v) q q' ↔
      p = port n "in" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [f x] := by
  simp [pureNode, prim1_inp]

@[simp] theorem pureNode_out {p v q q'} :
    (pureNode T f n).evStep (.out p v) q q' ↔
      p = port n "out" ∧ ∃ y : T, v = ⟨T, y⟩ ∧ q = y :: q' := by
  simp [pureNode, prim1_out]

/-- **Datasheet of `pure f`.** On an empty node, one `in` and one `out` fire
exactly when the output is `f` of the input, and the node is empty again. -/
theorem pureNode_fireEv {cm : CM String} (hcm : cm (.inp (port n "in")) (.out (port n "out")))
    {E : List (Ev String)} {a b} (hE : E.Perm [.inp (port n "in") a, .out (port n "out") b])
    {q'} :
    (pureNode T f n).fireEv cm E [] q' ↔ q' = [] ∧ ∃ x : T, a = ⟨T, x⟩ ∧ b = ⟨T, f x⟩ := by
  rw [Module.fireEv_perm hE]
  simp [Module.fireEv, List.perm_pair_iff, CM.Admissible, Ev.ref, hcm]
  grind

/-- The datasheet with the calls listed as `Action.events` lists them
(outputs first), for `simp`. -/
@[simp] theorem pureNode_fireEv_events {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "out"))) {a b q'} :
    (pureNode T f n).fireEv cm [.out (port n "out") b, .inp (port n "in") a] [] q' ↔
      q' = [] ∧ ∃ x : T, a = ⟨T, x⟩ ∧ b = ⟨T, f x⟩ :=
  pureNode_fireEv hcm (List.Perm.swap _ _ _)

/-! ## `fork2` -/

variable (T) in
/-- A `fork2` node, as in Graphiti's dataflow library
(`Core/Dataflow/Component.lean`): the input is copied into two queues, one per
output. -/
def fork2Node (n : String) : Module String (List T × List T) where
  inputs := .cons (port n "in") ⟨T, fun s x s' => s'.1 = s.1 ++ [x] ∧ s'.2 = s.2 ++ [x]⟩ .nil
  outputs :=
    .cons (port n "out0") ⟨T, fun s y s' => s.1 = y :: s'.1 ∧ s'.2 = s.2⟩
      (.cons (port n "out1") ⟨T, fun s y s' => s.2 = y :: s'.2 ∧ s'.1 = s.1⟩ .nil)
  init_state := (· = ([], []))

@[simp] theorem fork2Node_in {p v s s'} :
    (fork2Node T n).evStep (.inp p v) s s' ↔
      p = port n "in" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ s'.1 = s.1 ++ [x] ∧ s'.2 = s.2 ++ [x] := by
  by_cases h : p = port n "in"
  · subst h
    rw [Module.evStep_inp_of_find (T := T)
      (r := fun s x s' => s'.1 = s.1 ++ [x] ∧ s'.2 = s.2 ++ [x])
      (by simp [fork2Node, -AssocList.find?_eq])]
    simp
  · simpa [h] using Module.evStep_inp_of_find_none (m := fork2Node T n)
      (by simp [fork2Node, find?_single, Ne.symm h])

@[simp] theorem fork2Node_out {p v s s'} :
    (fork2Node T n).evStep (.out p v) s s' ↔
      (p = port n "out0" ∧ ∃ y : T, v = ⟨T, y⟩ ∧ s.1 = y :: s'.1 ∧ s'.2 = s.2) ∨
      (p = port n "out1" ∧ ∃ y : T, v = ⟨T, y⟩ ∧ s.2 = y :: s'.2 ∧ s'.1 = s.1) := by
  by_cases h₀ : p = port n "out0"
  · subst h₀
    rw [Module.evStep_out_of_find (T := T) (r := fun s y s' => s.1 = y :: s'.1 ∧ s'.2 = s.2)
      (by simp [fork2Node, -AssocList.find?_eq])]
    simp
  · by_cases h₁ : p = port n "out1"
    · subst h₁
      rw [Module.evStep_out_of_find (T := T) (r := fun s y s' => s.2 = y :: s'.2 ∧ s'.1 = s.1)
        (by simp_all [fork2Node, -AssocList.find?_eq])]
      simp_all
    · simpa [h₀, h₁] using Module.evStep_out_of_find_none (m := fork2Node T n)
        (by simp only [fork2Node, AssocList.find?_cons_neq (Ne.symm h₀),
          AssocList.find?_cons_neq (Ne.symm h₁)]; rfl)

@[simp] theorem fork2Node_owns_inp {p} :
    (fork2Node T n).owns (.inp p) = decide (p = port n "in") := by
  simp only [fork2Node, Module.owns, find?_single, eq_comm (b := p)]
  split <;> simp_all

@[simp] theorem fork2Node_owns_out {p} :
    (fork2Node T n).owns (.out p) = decide (p = port n "out0" ∨ p = port n "out1") := by
  by_cases h₀ : p = port n "out0"
  · subst h₀
    simp [fork2Node, Module.owns, -AssocList.find?_eq]
  · by_cases h₁ : p = port n "out1"
    · subst h₁
      simp_all [fork2Node, Module.owns, -AssocList.find?_eq]
    · simp only [fork2Node, Module.owns, AssocList.find?_cons_neq (Ne.symm h₀),
        AssocList.find?_cons_neq (Ne.symm h₁)]
      simp_all

/-- **Datasheet of `fork2`.** On an empty node, one `in` and both outputs fire
exactly when the three ports carry the same value, and the node is empty
again. -/
theorem fork2Node_fireEv {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "out0")) ∧
      cm (.inp (port n "in")) (.out (port n "out1")) ∧
      cm (.out (port n "out0")) (.out (port n "out1")))
    {E : List (Ev String)} {a b₀ b₁}
    (hE : E.Perm [.inp (port n "in") a, .out (port n "out0") b₀, .out (port n "out1") b₁])
    {s'} :
    (fork2Node T n).fireEv cm E ([], []) s' ↔
      s' = ([], []) ∧ ∃ x : T, a = ⟨T, x⟩ ∧ b₀ = ⟨T, x⟩ ∧ b₁ = ⟨T, x⟩ := by
  rw [Module.fireEv_perm hE]
  simp [Module.fireEv, List.perm_triple_iff, CM.Admissible, Ev.ref, hcm]
  grind

/-- The datasheet with the calls listed as `Action.events` lists them
(outputs first), for `simp`. -/
@[simp] theorem fork2Node_fireEv_events {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "out0")) ∧
      cm (.inp (port n "in")) (.out (port n "out1")) ∧
      cm (.out (port n "out0")) (.out (port n "out1")))
    {a b₀ b₁ s'} :
    (fork2Node T n).fireEv cm [.out (port n "out0") b₀, .out (port n "out1") b₁,
        .inp (port n "in") a] ([], []) s' ↔
      s' = ([], []) ∧ ∃ x : T, a = ⟨T, x⟩ ∧ b₀ = ⟨T, x⟩ ∧ b₁ = ⟨T, x⟩ :=
  fork2Node_fireEv hcm (List.perm_triple_iff.mpr (by simp))

end AtomicActions

end Graphiti
