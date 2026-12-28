/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Build
public import Graphiti.Projects.CFG.Semantics.Correct

/-!
# Checking that a CFG has a meaning

The correctness of the lowering assumes that the initial graph is `Meaningful`.  `CFG.check` is an executable test for
graphs that consist of instructions and merges, and `meaningful_of_check` shows that it implies `Meaningful`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

def TokenTy.denote : TokenTy → Type
  | .state => State
  | .result => Val × Mem

variable {ge : Genv}

theorem portTypes_sound {t : DFGandCFG} {i o} (h : t.portTypes = some (i, o)) : ∃ m, sem ge t = some m ∧
    m.2.inputs.mapVal (fun _ => Sigma.fst) = i.mapVal (fun _ => TokenTy.denote) ∧
    m.2.outputs.mapVal (fun _ => Sigma.fst) = o.mapVal (fun _ => TokenTy.denote) := by
  rcases t with i | c | _
  · cases i <;> simp only [DFGandCFG.portTypes, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq, and_false] at h <;> obtain ⟨hw, rfl, rfl⟩ := h <;> simp only [sem, Instruction.sem, hw, ↓reduceIte] <;>
      refine ⟨_, rfl, rfl, rfl⟩
  · rcases c with (_ | _ | _ | _ | _) | _ <;> simp only [DFGandCFG.portTypes, Option.some.injEq, Prod.mk.injEq,
      reduceCtorEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, rfl, rfl, rfl⟩
  · simp [DFGandCFG.portTypes] at h

theorem keysList_mapVal {α β γ} (f : α → β → γ) (m : AssocList α β) : (m.mapVal f).keysList = m.keysList := by
  simp [AssocList.keysList]

theorem ExprLow.check_sound {e : ExprLow String DFGandCFG} {i o} (h : ExprLow.check e = some (i, o)) :
    e.well_formed (sem ge) ∧
    Typed (sem ge) e (i.mapVal fun _ => TokenTy.denote) (o.mapVal fun _ => TokenTy.denote) := by
  induction e generalizing i o with
  | base m t =>
    simp only [ExprLow.check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨i', o'⟩, ht, h, rfl, rfl⟩ := h
    obtain ⟨m', hm, hi, ho⟩ := portTypes_sound (ge := ge) ht
    have hik := congrArg AssocList.keysList hi
    have hok := congrArg AssocList.keysList ho
    simp only [keysList_mapVal] at hik hok
    refine ⟨by simp_all [ExprLow.well_formed], trivial, ?_⟩
    simp [ExprLow.build_module_interface, hm, Module.toModuleInterface, Module.renamePorts, Module.mapPorts2,
      Module.mapInputPorts, Module.mapOutputPorts, AssocList.mapVal_mapKey, ← hi, ← ho]
  | product a b iha ihb =>
    simp only [ExprLow.check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨i₁, o₁⟩, ha, ⟨i₂, o₂⟩, hb, rfl, rfl⟩ := h
    obtain ⟨wa, ta⟩ := iha ha
    obtain ⟨wb, tb⟩ := ihb hb
    refine ⟨by simp_all [ExprLow.well_formed], ⟨ta.well_typed, tb.well_typed⟩, ?_⟩
    simp [ExprLow.build_module_interface, ta.interface, tb.interface, AssocList.mapVal_append]
  | connect c e ih =>
    simp only [ExprLow.check, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.ite_none_right_eq_some,
      Option.some.injEq, Prod.mk.injEq, Option.isSome_iff_exists] at h
    obtain ⟨⟨i', o'⟩, he, ⟨⟨T, hT⟩, h⟩, rfl, rfl⟩ := h
    obtain ⟨w, t⟩ := ih he
    refine ⟨by simpa [ExprLow.well_formed] using w, t.connect (T := T.denote) ?_ ?_ ?_ ?_⟩
    · rw [AssocList.find?_mapVal, hT]; rfl
    · rw [AssocList.find?_mapVal, ← h, hT]; rfl
    all_goals simp [AssocList.eraseAll_map_comm]

theorem meaningful_of_check {g : ExprHigh String DFGandCFG} (h : check g) : Meaningful ge g := by
  simp only [check, Option.isSome_iff_exists, Option.bind_eq_some_iff] at h
  obtain ⟨⟨i, o⟩, e, he, h⟩ := h
  have ⟨w, t⟩ := ExprLow.check_sound (ge := ge) h
  refine ⟨e, he, w, t.well_typed⟩

/-- info: 'Graphiti.CFG.meaningful_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms meaningful_of_check

end Graphiti.CFG
