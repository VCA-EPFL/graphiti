/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.MoveRW
public import Graphiti.Projects.CFG.PureCorrect

/-!
# Correctness of the normalisation of reads and writes

These rewrites give the reads and writes around a branch the same list of registers.  Registers that are read but not
written are written back with the value that was read, which does not change the state.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.MoveRW

variable {ge : Genv}

/-- `s` and `b` are the states that wait for the write. -/
@[simp] def normalize_rw_φ {S A B T : Type} (rd : S → T) (tk : T → A) (dr : T → B) (rdA : S → A) (f : A → B) :
    (List S × List Bool) × List S × (List S × List T) × List B × (List S × List S) × List T × (List A × List A) ×
      List A × List B →
    (List S × List Bool) × List S × (List S × List B) × List B × List S × List S → Prop :=
  fun ⟨vc, rs, ⟨s, t⟩, p, ⟨a, b⟩, tks, ⟨ta, tb⟩, x, y⟩ ⟨vc', rl, ⟨s', t'⟩, pl, l, r⟩ =>
    vc' = vc ∧ rl = [] ∧ pl = [] ∧ l = [] ∧ r = [] ∧ s' = s ++ b ∧ t' = (s ++ b).map (fun s => f (rdA s)) ∧
    t.map tk ++ x ++ tb ++ (tks ++ (rs ++ a).map rd).map tk = (s ++ b).map rdA ∧
    t.map dr ++ y ++ p ++ (ta ++ (tks ++ (rs ++ a).map rd).map tk).map f = (s ++ b).map (fun s => f (rdA s))

set_option maxHeartbeats 800000 in
theorem normalize_rw_sound : Sound ge normalize_rw := by
  cfg_rewrite normalize_rw 5
  generalize extractList _ = l₁ at *
  generalize extractList _ = l₂ at *
  generalize getPure _ = x at *
  obtain ⟨a, b, f⟩ := x
  obtain ⟨rfl, rfl⟩ : a = .tup l₁.length ∧ b = .tup l₂.length := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := .tup l₁.length) (b := .tup l₂.length) (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [sem_readsN List.length_append, sem_writesN List.length_append, hf, Option.bind_some]
  clear hf
  -- The proof only needs these equations about the operations on tuples.
  have h₁ s := @Tup.take_regs l₁ l₂ s (l₁.length + l₂.length) (by omega)
  have h₂ x y := @Tup.take_append l₁.length l₂.length x y
  have h₃ x y := @Tup.drop_append l₁.length l₂.length x y
  have h₄ s x := @State.sets_tuple_regs l₁ l₂ s x
  generalize Tup.take l₁.length (l₁.length + l₂.length) = tk at *
  generalize Tup.drop l₁.length (l₁.length + l₂.length) l₂.length = dr at *
  generalize Tup.regs (l₁ ++ l₂) (l₁.length + l₂.length) = rd at *
  generalize Tup.regs l₁ l₁.length = rdA at *
  generalize Tup.append l₁.length l₂.length = ap at *
  generalize Tup.toList (l₁.length + l₂.length) = tl at *
  generalize Tup.toList l₂.length = tl₂ at *
  generalize (Ty.tup (l₁.length + l₂.length)).denote = T at *
  generalize (Ty.tup l₁.length).denote = A at *
  generalize (Ty.tup l₂.length).denote = B at *
  simulation (normalize_rw_φ rd tk dr rdA f') inner [[], [], [], [], [], [], [], [], [4, 3, 2, 1, 0]]
  all_goals simp_all [Function.comp_def]
  grind

/-! ### The identity

`normalize_loop_rw2` and `normalize_loop_rw3` have the same graph on both sides.  They are only used to trigger the
generation of pure nodes.
-/

theorem normalize_loop_rw2_sound : Sound ge normalize_loop_rw2 := by
  refine ⟨fun _ _ => rfl, ?_⟩
  intro (v : Vector _ 8) n hp hwf
  dsimp only [normalize_loop_rw2, loopTypes] at hp hwf ⊢
  -- Only the types have to be checked.
  refine ⟨hwf, ?_, Module.refines_reflexive⟩
  cfg_lower at hwf ⊢
  generalize extractList _ = l₁ at *
  generalize extractList _ = l₂ at *
  generalize extractList _ = l₃ at *
  generalize getPure _ = x at *
  generalize getPure _ = y at *
  obtain ⟨⟨a, b, g⟩, c, d, f⟩ := x, y
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ : ((a = .tup l₁.length ∧ b = .bool) ∧ c = .tup l₂.length) ∧ d = .tup l₃.length := by
    simpa using hp
  obtain ⟨g', hg⟩ := pure_denote (a := .tup l₁.length) (b := .bool) (f := g) hwf (by simp [ExprLow.ident_list])
  obtain ⟨f', hf⟩ := pure_denote (a := .tup l₂.length) (b := .tup l₃.length) (f := f) hwf (by simp [ExprLow.ident_list])
  cfg_well_typed [hf, hg, Option.bind_some]

theorem normalize_loop_rw3_sound : Sound ge normalize_loop_rw3 := normalize_loop_rw2_sound.rename _

/-- info: 'Graphiti.CFG.MoveRW.normalize_rw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_rw_sound

/-- info: 'Graphiti.CFG.MoveRW.normalize_loop_rw2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_loop_rw2_sound

/-- info: 'Graphiti.CFG.MoveRW.normalize_loop_rw3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_loop_rw3_sound

end Graphiti.CFG.MoveRW
