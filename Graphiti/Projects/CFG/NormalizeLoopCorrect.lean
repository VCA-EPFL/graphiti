/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.MoveRW
public import Graphiti.Projects.CFG.PureCorrect

/-!
# Correctness of the normalisation of loops

This is `normalize_rw` for a branch whose condition is also computed from registers.  It is in a separate file because
the simulation has many rules, and therefore takes the longest to check.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.MoveRW

variable {ge : Genv}

/--
The nodes up to the branch take the same steps on both sides.  Behind the branch, `s` and `b` are the states that wait for
the write.
-/
@[simp] def normalize_loop_rw_φ {S A B C T U : Type} (rd : S → T) (tk : T → A) (dr : T → C) (rdA : S → A) (rdC : S → C)
    (tkU : U → A) (drU : U → B) (g : A → Bool) (f : C → B) :
    (List S × List S) × (List S × List S) × List S × List S × List Bool × List B × (List S × List Bool) ×
      (List S × List U) × (List T × List T) × List T × List T × List T × List A × List B →
    (List S × List S) × (List S × List S) × List S × List S × List Bool × List B × (List S × List Bool) ×
      List S × List B → Prop :=
  fun ⟨f₁, ⟨a, b⟩, r₁, r₂, p₁, p₂, vc, ⟨s, t⟩, ⟨ta, tb⟩, d, t₁, t₂, x, y⟩ ⟨f₁', f₂', r₁', r₂', p₁', p₂', vc', s', t'⟩ =>
    f₁' = f₁ ∧ r₁' = r₁ ∧ p₁' = p₁ ++ (t₂.map tk).map g ∧ vc' = vc ∧ f₂' = ([], []) ∧ r₂' = [] ∧ p₂' = [] ∧
    s' = s ++ b ∧ t' = (s ++ b).map (fun s => f (rdC s)) ∧
    t.map tkU ++ x ++ (t₁ ++ ta ++ (r₂ ++ a).map rd).map tk = (s ++ b).map rdA ∧
    t.map drU ++ y ++ p₂ ++ ((d ++ tb ++ (r₂ ++ a).map rd).map dr).map f = (s ++ b).map (fun s => f (rdC s))

set_option maxHeartbeats 1600000 in
theorem normalize_loop_rw_sound : Sound ge normalize_loop_rw := by
  cfg_rewrite normalize_loop_rw 8
  dsimp only [loopTypes] at hp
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
  clear hp hwf
  cfg_eval [sem_readsN List.length_append, sem_writesN List.length_append, sem_drop (Nat.add_sub_cancel_left ..), hf, hg,
    Option.bind_some]
  clear hf hg
  -- The proof only needs these equations about the operations on tuples.
  have h₁ s := @Tup.take_regs l₁ l₂ s (l₁.length + l₂.length) (by omega)
  have h₂ s := @Tup.drop_regs l₁ l₂ s
  have h₃ x y := @Tup.take_append l₁.length l₃.length x y
  have h₄ x y := @Tup.drop_append l₁.length l₃.length x y
  have h₅ s x := @State.sets_tuple_regs l₁ l₃ s x
  generalize Tup.take l₁.length (l₁.length + l₂.length) = tk at *
  generalize Tup.drop l₁.length (l₁.length + l₂.length) l₂.length = dr at *
  generalize Tup.take l₁.length (l₁.length + l₃.length) = tkU at *
  generalize Tup.drop l₁.length (l₁.length + l₃.length) l₃.length = drU at *
  generalize Tup.regs (l₁ ++ l₂) (l₁.length + l₂.length) = rd at *
  generalize Tup.regs l₁ l₁.length = rdA at *
  generalize Tup.regs l₂ l₂.length = rdC at *
  generalize Tup.append l₁.length l₃.length = ap at *
  generalize Tup.toList (l₁.length + l₃.length) = tl at *
  generalize Tup.toList l₃.length = tl₃ at *
  generalize (Ty.tup (l₁.length + l₂.length)).denote = T at *
  generalize (Ty.tup (l₁.length + l₃.length)).denote = U at *
  generalize (Ty.tup l₁.length).denote = A at *
  generalize (Ty.tup l₂.length).denote = C at *
  generalize (Ty.tup l₃.length).denote = B at *
  simulation (normalize_loop_rw_φ rd tk dr rdA rdC tkU drU g' f')
    inner [[], [7], [], [], [], [], [], [], [], [], [], [4, 3, 2, 1, 0], [5], [6], [8]]
  all_goals simp_all [Function.comp_def]
  all_goals grind

/-- info: 'Graphiti.CFG.MoveRW.normalize_loop_rw_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normalize_loop_rw_sound

end Graphiti.CFG.MoveRW
