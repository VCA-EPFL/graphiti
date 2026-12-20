/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Action
public import Graphiti.Core.Graph.ExprLowLemmas

@[expose] public section

/-!
# Graph edges are one-connection actions

`Module.connect'`, which gives `ExprLow.connect` its meaning, is *equal* to
adding the one-connection action `[c]`:

- `addAction_single_eq_connect'`: `m.addAction [c] = m.connect' c.output c.input`;
- `ExprLow.build_module'_connect`: an `ExprLow` edge is that action.

So the action layer is a conservative extension of the graph layer: every
Graphiti graph is a design whose actions each carry one connection.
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

/-- A one-connection action reads its output, then writes the value to its input. -/
theorem fireAction_single {m : Module Ident S} {c : Connection Ident} {s s'} :
    m.fireAction [c] s s' ↔ ∃ v, m.evFires [.out c.output v, .inp c.input v] s s' := by
  constructor
  · rintro ⟨vs, hlen, hf⟩
    match vs, hlen with
    | [v], _ => exact ⟨v, hf⟩
  · rintro ⟨v, hf⟩
    exact ⟨[v], rfl, hf⟩

theorem fireAction_single_eq_connect'' {m : Module Ident S} {o i : InternalPort Ident} :
    m.fireAction [⟨o, i⟩] = connect'' (m.outputs.getIO o).2 (m.inputs.getIO i).2 := by
  funext s s'
  simp only [fireAction_single, connect''_iff, evFires_cons, evFires_nil, evStep]
  grind

/-- **A graph edge is a one-connection action.** -/
theorem addAction_single_eq_connect' {m : Module Ident S} {c : Connection Ident} :
    m.addAction [c] = m.connect' c.output c.input := by
  cases c
  simp [addAction, addActions, addRules, hide, connect', fireAction_single_eq_connect'',
    Action.inputs, Action.outputs]

end Module

namespace ExprLow

variable {Ident Typ : Type _} [DecidableEq Ident] (ε : Env Ident Typ)

/-- The meaning of an `ExprLow` edge is the one-connection action. -/
theorem build_module'_connect {c : Connection Ident} {e : ExprLow Ident Typ} :
    (ExprLow.connect c e).build_module' ε = (e.build_module' ε).map (fun m => ⟨_, m.2.addAction [c]⟩) := by
  cases h : e.build_module' ε <;> simp [build_module', Module.addAction_single_eq_connect', h]

end ExprLow

end Graphiti

#print axioms Graphiti.Module.addAction_single_eq_connect'
#print axioms Graphiti.ExprLow.build_module'_connect
