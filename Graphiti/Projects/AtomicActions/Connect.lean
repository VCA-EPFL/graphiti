/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Design
public import Graphiti.Core.Graph.ExprLowLemmas

@[expose] public section

/-!
# Graph edges are one-connection actions

`Module.connect'`, which gives `ExprLow.connect` its meaning, fires the output
and then the input (`connect''` is relational composition in that order).  In
the action layer no order is built in: it comes from the matrix.  So a graph
edge is the one-connection action under any matrix that lets the edge's output
come before its input, and not the reverse:

- `withActions_single_eq_connect'`:
  `m.withActions cm [[c]] = m.connect' c.output c.input` for such a `cm`;
- `ExprLow.build_module'_connect`: an `ExprLow` edge is that action, under
  `CM.readsBeforeWrite`.

So the action layer is a conservative extension of the graph layer: every
Graphiti graph is a design whose actions each carry one connection.  (Under a
matrix that allows the input first, the action means more than the edge:
`Litmus.copy_bypass`.)
-/

open Batteries (AssocList)

namespace Graphiti

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _}

/-- `connect''` passes one value from an output rule to an input rule of the
same type. -/
theorem connect''_iff {To Ti : Type} {ro : S → To → S → Prop} {ri : S → Ti → S → Prop} {s s'} :
    connect'' ro ri s s' ↔
      ∃ v : Σ T : Type, T, ∃ s₁, (∃ h : To = v.1, ro s (h.mpr v.2) s₁)
        ∧ (∃ h : Ti = v.1, ri s₁ (h.mpr v.2) s') := by
  constructor
  · rintro ⟨hwf, hnwf⟩
    by_cases hT : To = Ti
    · subst hT
      obtain ⟨s₁, x, hro, hri⟩ := hwf rfl
      exact ⟨⟨To, x⟩, s₁, ⟨rfl, hro⟩, ⟨rfl, hri⟩⟩
    · grind
  · rintro ⟨⟨T, x⟩, s₁, ⟨h₁, hro⟩, ⟨h₂, hri⟩⟩
    simp only at h₁ h₂
    subst h₁ h₂
    exact ⟨fun _ => ⟨s₁, x, hro, hri⟩, fun h => h rfl⟩

/-- A one-connection action whose matrix orients the wire fires the output,
then the input. -/
theorem fire_single_oriented {cm : CM Ident} {m : Module Ident S} {c : Connection Ident}
    (h₁ : cm (.out c.output) (.inp c.input)) (h₂ : ¬ cm (.inp c.input) (.out c.output)) {s s'} :
    m.fire cm [c] s s' ↔ ∃ v, m.evFires [.out c.output v, .inp c.input v] s s' := by
  simp [fire_single, h₁, h₂]

theorem fire_single_eq_connect'' {cm : CM Ident} {m : Module Ident S} {o i : InternalPort Ident}
    (h₁ : cm (.out o) (.inp i)) (h₂ : ¬ cm (.inp i) (.out o)) :
    m.fire cm [⟨o, i⟩] = connect'' (m.outputs.getIO o).2 (m.inputs.getIO i).2 := by
  funext s s'
  simp only [fire_single_oriented (c := ⟨o, i⟩) h₁ h₂, connect''_iff, evFires_cons, evFires_nil,
    evStep]
  grind

/-- **A graph edge is a one-connection action**, under a matrix that orients
it. -/
theorem withActions_single_eq_connect' {cm : CM Ident} {m : Module Ident S}
    {c : Connection Ident} (h₁ : cm (.out c.output) (.inp c.input))
    (h₂ : ¬ cm (.inp c.input) (.out c.output)) :
    m.withActions cm [[c]] = m.connect' c.output c.input := by
  cases c
  simp [withActions, addRules, hide, connect', fire_single_eq_connect'' h₁ h₂, Action.inputs,
    Action.outputs]

end Module

namespace ExprLow

variable {Ident Typ : Type _} [DecidableEq Ident] (ε : Env Ident Typ)

/-- The meaning of an `ExprLow` edge is the one-connection action, under
`CM.readsBeforeWrite` (outputs first). -/
theorem build_module'_connect {c : Connection Ident} {e : ExprLow Ident Typ} :
    (ExprLow.connect c e).build_module' ε =
      (e.build_module' ε).map (fun m => ⟨_, m.2.withActions CM.readsBeforeWrite [[c]]⟩) := by
  cases h : e.build_module' ε <;>
    simp [build_module', h,
      Module.withActions_single_eq_connect' (cm := CM.readsBeforeWrite) CM.readsBeforeWrite_out
        CM.readsBeforeWrite_inp]

end ExprLow

end Graphiti

#print axioms Graphiti.Module.withActions_single_eq_connect'
#print axioms Graphiti.ExprLow.build_module'_connect
