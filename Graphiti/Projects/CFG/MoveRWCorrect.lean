/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.MoveRW
public import Graphiti.Projects.CFG.Semantics.Refinement

/-!
# Correctness of the rewrites that move reads and writes
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.MoveRW

variable {ge : Genv}

/-! ### Splitting and combining reads -/

@[simp] def expand_reads_2_φ (r₁ r₂ : Reg) :
    (List State × List State) × (Nat → List Val) × (List State × List State) × (Nat → List Val) →
    (List State × List State) × (Nat → List Val) → Prop :=
  fun ⟨⟨a, b⟩, q₁, ⟨c, d⟩, q₂⟩ ⟨⟨e, f⟩, q⟩ =>
    e = [] ∧ f = d ++ b ∧ q 0 = q₁ 0 ++ a.map (·.regs r₁) ∧ q 1 = q₂ 0 ++ (c ++ b).map (·.regs r₂)

theorem expand_reads_2_sound : Sound ge expand_reads_2 := by
  cfg_rewrite expand_reads_2 2
  generalize extractList _ = x at *
  obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂, x = [r₁, r₂] := by simpa [List.length_eq_two] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation (expand_reads_2_φ r₁ r₂) after (fun _ => [0])
  all_goals simulation_simp []

@[simp] def combine_rw_2_φ (r₁ r₂ : Reg) :
    (List State × List State) × (Nat → List Val) →
    (List State × List State) × (Nat → List Val) × (List State × List State) × (Nat → List Val) → Prop :=
  fun ⟨⟨a, b⟩, q⟩ ⟨⟨c, d⟩, q₁, ⟨e, f⟩, q₂⟩ =>
    c = [] ∧ d = [] ∧ e = [] ∧ f = b ∧ q₁ 0 = q 0 ++ a.map (·.regs r₁) ∧ q₂ 0 = q 1 ++ a.map (·.regs r₂)

theorem combine_rw_2_sound : Sound ge combine_rw_2 := by
  cfg_rewrite combine_rw_2 4
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, rfl⟩, r₂, rfl⟩ : (∃ r₁, x = [r₁]) ∧ ∃ r₂, y = [r₂] := by simpa [List.length_eq_one_iff] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation (combine_rw_2_φ r₁ r₂) after (fun _ => [2, 1, 0])
  all_goals simulation_simp []

@[simp] def combine_rw_3_φ (r₁ r₂ r₃ : Reg) :
    (List State × List State) × (Nat → List Val) →
    (List State × List State) × (Nat → List Val) × (List State × List State) × (Nat → List Val) → Prop :=
  fun ⟨⟨a, b⟩, q⟩ ⟨⟨c, d⟩, q₁, ⟨e, f⟩, q₂⟩ =>
    c = [] ∧ d = [] ∧ e = [] ∧ f = b ∧ q₁ 0 = q 0 ++ a.map (·.regs r₁) ∧ q₂ 0 = q 1 ++ a.map (·.regs r₂) ∧
      q₂ 1 = q 2 ++ a.map (·.regs r₃)

theorem combine_rw_3_sound : Sound ge combine_rw_3 := by
  cfg_rewrite combine_rw_3 4
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, rfl⟩, r₂, r₃, rfl⟩ : (∃ r₁, x = [r₁]) ∧ ∃ r₂ r₃, y = [r₂, r₃] := by
    simpa [List.length_eq_one_iff, List.length_eq_two] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation (combine_rw_3_φ r₁ r₂ r₃) after (fun _ => [2, 1, 0])
  all_goals simulation_simp []

/-! ### Combining writes -/

@[simp] def combine_write_2_φ :
    List State × (Nat → List Val) → (List State × (Nat → List Val)) × List State × (Nat → List Val) → Prop :=
  fun ⟨q, w⟩ ⟨⟨q₁, w₁⟩, q₂, w₂⟩ => q₁ = q ∧ q₂ = [] ∧ w₁ 0 = w 0 ∧ w₂ 0 = w 1

theorem combine_write_2_sound : Sound ge combine_write_2 := by
  cfg_rewrite combine_write_2 2
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, rfl⟩, r₂, rfl⟩ : (∃ r₁, x = [r₁]) ∧ ∃ r₂, y = [r₂] := by simpa [List.length_eq_one_iff] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation combine_write_2_φ before (fun _ => [0])
  all_goals simulation_simp []

@[simp] def combine_write_3_1_φ :
    List State × (Nat → List Val) → (List State × (Nat → List Val)) × List State × (Nat → List Val) → Prop :=
  fun ⟨q, w⟩ ⟨⟨q₁, w₁⟩, q₂, w₂⟩ => q₁ = q ∧ q₂ = [] ∧ w₁ 0 = w 0 ∧ w₁ 1 = w 1 ∧ w₂ 0 = w 2

theorem combine_write_3_1_sound : Sound ge combine_write_3_1 := by
  cfg_rewrite combine_write_3_1 2
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, r₂, rfl⟩, r₃, rfl⟩ : (∃ r₁ r₂, x = [r₁, r₂]) ∧ ∃ r₃, y = [r₃] := by
    simpa [List.length_eq_one_iff, List.length_eq_two] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation combine_write_3_1_φ before (fun _ => [0])
  all_goals simulation_simp []

@[simp] def combine_write_3_2_φ :
    List State × (Nat → List Val) → (List State × (Nat → List Val)) × List State × (Nat → List Val) → Prop :=
  fun ⟨q, w⟩ ⟨⟨q₁, w₁⟩, q₂, w₂⟩ => q₁ = q ∧ q₂ = [] ∧ w₁ 0 = w 0 ∧ w₂ 0 = w 1 ∧ w₂ 1 = w 2

theorem combine_write_3_2_sound : Sound ge combine_write_3_2 := by
  cfg_rewrite combine_write_3_2 2
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, rfl⟩, r₂, r₃, rfl⟩ : (∃ r₁, x = [r₁]) ∧ ∃ r₂ r₃, y = [r₂, r₃] := by
    simpa [List.length_eq_one_iff, List.length_eq_two] using hp
  clear hp hwf
  dsimp
  cfg_eval []
  simulation combine_write_3_2_φ before (fun _ => [0])
  all_goals simulation_simp []

/-! ### Overtaking a write -/

/--
`P` and `Q` are the pairs of a state and a value that the left-hand side has already combined, but that did not leave on
`o_ctx` and `o_v` yet.  At most one of the inputs has tokens that wait for a partner.
-/
@[simp] def rw_bypass_φ (r₁ r₂ : Reg) :
    (List State × (Nat → List Val)) × (List State × List State) × (Nat → List Val) × (List Val × List Val) ×
      (List Val × List Val) × List (Val × Val) →
    (List State × (Nat → List Val)) × (List State × List State) × (Nat → List Val) → Prop :=
  fun ⟨⟨s, v⟩, ⟨fr, fw⟩, rd, ⟨vj, vw⟩, ⟨j₁, j₂⟩, sel⟩ ⟨⟨a, b⟩, ⟨l, r⟩, q⟩ =>
    (a = [] ∨ b 0 = []) ∧ l = [] ∧ ∃ P Q : List (State × Val),
      s ++ fw = P.map (·.1) ++ a ∧ v 0 ++ vw = P.map (·.2) ++ b 0 ∧ r = P.map (fun p => p.1.set r₁ p.2) ∧
      sel.map (·.1) ++ j₁ ++ vj = Q.map (·.2) ++ b 0 ∧
      sel.map (·.2) ++ j₂ ++ rd 0 ++ fr.map (·.regs r₂) = Q.map (·.1.regs r₂) ++ a.map (·.regs r₂) ∧
      q 0 = Q.map (fun p => (p.1.set r₁ p.2).regs r₂)

theorem rw_bypass_sound : Sound ge rw_bypass := by
  cfg_rewrite rw_bypass 3
  generalize extractList _ = x at *
  generalize extractList _ = y at *
  obtain ⟨⟨r₁, rfl⟩, r₂, rfl⟩ : (∃ r₁, x = [r₁]) ∧ ∃ r₂, y = [r₂] := by simpa [List.length_eq_one_iff] using hp
  clear hp hwf
  have h : sem ge (.dfg (.tuple (.at (if [r₁] = [r₂] then 0 else 1) 2))) =
      some ⟨_, StringModule.unary_op fun x : Val × Val => if r₂ = r₁ then x.1 else x.2⟩ := by
    by_cases hr : r₂ = r₁
    · subst hr; simp only [ite_true]; rfl
    · simp only [List.cons.injEq, and_true, hr, Ne.symm hr, ite_false]; rfl
  cfg_eval [h]
  simulation (rw_bypass_φ r₁ r₂) after (fun ⟨⟨a, b⟩, _⟩ => if a.isEmpty || (b 0).isEmpty then [] else [1, 0])
  case hout.refine_1 P _ _ _ Q _ _ _ _ _ => cases P <;> grind
  case hout.refine_2.refine_1 Q _ _ _ _ _ _ => cases Q <;> grind
  case hin.refine_1 P Q _ _ _ _ _ =>
    split
    · refine ⟨_, _, _, P, rfl, ?_, ?_, ?_, Q, ?_, ?_, ?_⟩ <;> simp_all [← List.append_assoc]
    · obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil ‹_›
      simp_all [Runs]
      refine ⟨P ++ [(‹State›, b)], ?_, ?_, ?_, Q ++ [(‹State›, b)], ?_, ?_, ?_⟩ <;> simp <;> grind
  case hin.refine_2.refine_1 P Q _ _ _ _ _ =>
    split
    · refine ⟨_, _, _, P, rfl, ?_, ?_, ?_, Q, ?_, ?_, ?_⟩ <;> simp_all [← List.append_assoc]
    · obtain ⟨b, B, hB⟩ := List.exists_cons_of_ne_nil ‹_›
      simp_all [Runs]
      refine ⟨P ++ [(b, ‹Val›)], ?_, ?_, ?_, Q ++ [(b, ‹Val›)], ?_, ?_, ?_⟩ <;> simp <;> grind
  all_goals grind

/-! ### Tuples -/

theorem to_readsN_1_sound : Sound ge to_readsN_1 := by
  cfg_rewrite to_readsN_1 1
  generalize extractList _ = x at *
  obtain ⟨r₁, rfl⟩ : ∃ r₁, x = [r₁] := by simpa [List.length_eq_one_iff] using hp
  clear hp hwf
  have h : sem ge (.rw (.readsN [r₁])) = some ⟨_, StringModule.unary_op fun s : State => s.regs r₁⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun s q => q 0 = s.map (·.regs r₁))
  all_goals simulation_simp []

theorem to_readsN_2_sound : Sound ge to_readsN_2 := by
  cfg_rewrite to_readsN_2 1
  generalize extractList _ = x at *
  obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂, x = [r₁, r₂] := by simpa [List.length_eq_two] using hp
  clear hp hwf
  have h : sem ge (.rw (.readsN [r₁, r₂])) = some ⟨_, StringModule.unary_op fun s : State => (s.regs r₁, s.regs r₂)⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun ⟨s, v₁, v₂⟩ q => q 0 = v₁ ++ s.map (·.regs r₁) ∧ q 1 = v₂ ++ s.map (·.regs r₂))
  all_goals simulation_simp []

theorem to_readsN_3_sound : Sound ge to_readsN_3 := by
  cfg_rewrite to_readsN_3 1
  generalize extractList _ = x at *
  obtain ⟨r₁, r₂, r₃, rfl⟩ : ∃ r₁ r₂ r₃, x = [r₁, r₂, r₃] := by simpa [List.length_eq_three] using hp
  clear hp hwf
  have h : sem ge (.rw (.readsN [r₁, r₂, r₃])) = some ⟨_, StringModule.unary_op fun s : State => ((s.regs r₁, s.regs r₂), s.regs r₃)⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun ⟨s, ⟨t, v₃⟩, v₁, v₂⟩ q =>
    q 0 = v₁ ++ t.map (·.1) ++ s.map (·.regs r₁) ∧ q 1 = v₂ ++ t.map (·.2) ++ s.map (·.regs r₂) ∧
      q 2 = v₃ ++ s.map (·.regs r₃))
  all_goals simulation_simp []

theorem to_writesN_1_sound : Sound ge to_writesN_1 := by
  cfg_rewrite to_writesN_1 1
  generalize extractList _ = x at *
  obtain ⟨r₁, rfl⟩ : ∃ r₁, x = [r₁] := by simpa [List.length_eq_one_iff] using hp
  clear hp hwf
  have h : sem ge (.rw (.writesN [r₁])) =
      some ⟨_, StringModule.binary_op fun (s : State) (x : Val) => s.sets [r₁] [x]⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun ⟨s, t⟩ q => q.1 = s ∧ q.2 0 = t)
  simulation_simp []

theorem to_writesN_2_sound : Sound ge to_writesN_2 := by
  cfg_rewrite to_writesN_2 1
  generalize extractList _ = x at *
  obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂, x = [r₁, r₂] := by simpa [List.length_eq_two] using hp
  clear hp hwf
  have h : sem ge (.rw (.writesN [r₁, r₂])) =
      some ⟨_, StringModule.binary_op fun (s : State) (x : Val × Val) => s.sets [r₁, r₂] [x.1, x.2]⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun ⟨⟨s, t⟩, a, b⟩ q => q.1 = s ∧ q.2 0 = t.map (·.1) ++ a ∧ q.2 1 = t.map (·.2) ++ b)
  all_goals simulation_simp []

theorem to_writesN_3_sound : Sound ge to_writesN_3 := by
  cfg_rewrite to_writesN_3 1
  generalize extractList _ = x at *
  obtain ⟨r₁, r₂, r₃, rfl⟩ : ∃ r₁ r₂ r₃, x = [r₁, r₂, r₃] := by simpa [List.length_eq_three] using hp
  clear hp hwf
  have h : sem ge (.rw (.writesN [r₁, r₂, r₃])) =
      some ⟨_, StringModule.binary_op fun (s : State) (x : (Val × Val) × Val) => s.sets [r₁, r₂, r₃] [x.1.1, x.1.2, x.2]⟩ := rfl
  cfg_eval [h, Ty.tup]
  simulation (fun ⟨⟨s, t⟩, ⟨a, b⟩, ab, c⟩ q =>
    q.1 = s ∧ q.2 0 = t.map (·.1.1) ++ ab.map (·.1) ++ a ∧ q.2 1 = t.map (·.1.2) ++ ab.map (·.2) ++ b ∧
      q.2 2 = t.map (·.2) ++ c)
  all_goals simulation_simp []

theorem combine_writesN_sound : Sound ge combine_writesN := by
  cfg_rewrite combine_writesN 2
  generalize extractList _ = l₁ at *
  generalize extractList _ = l₂ at *
  clear hp hwf
  cfg_eval [sem_writesN List.length_append]
  simulation (fun ⟨⟨s, t⟩, a, b⟩ ⟨⟨s₁, x₁⟩, s₂, x₂⟩ => s₁ = s ∧ s₂ = [] ∧
    x₁ = t.map (Tup.take l₁.length (l₁.length + l₂.length)) ++ a ∧
    x₂ = t.map (Tup.drop l₁.length (l₁.length + l₂.length) l₂.length) ++ b) before (fun _ => [0])
  simulation_simp [State.sets_tuple]

theorem combine_readsN_sound : Sound ge combine_readsN := by
  cfg_rewrite combine_readsN 4
  generalize extractList _ = l₁ at *
  generalize extractList _ = l₂ at *
  clear hp hwf
  cfg_eval [sem_readsN List.length_append, sem_drop (Nat.add_sub_cancel_left ..)]
  simulation (fun ⟨⟨a, b⟩, s, ⟨tl, tr⟩, t, d⟩ ⟨⟨a', b'⟩, s₁, ⟨c', d'⟩, s₂⟩ => a' = [] ∧ b' = [] ∧ c' = [] ∧ d' = b ∧
    ∃ p q, s₁ = p ++ s ++ a ∧ s₂ = q ++ s ++ a ∧ t ++ tl = p.map (Tup.regs (l₁ ++ l₂) (l₁.length + l₂.length)) ∧
      d ++ tr = q.map (Tup.regs (l₁ ++ l₂) (l₁.length + l₂.length))) after (fun _ => [2, 1, 0])
  case hint.refine_2.refine_2.refine_1 s p q _ _ =>
    exact ⟨p ++ [s], by simp, q ++ [s], by simp, by simp_all [← List.append_assoc], by simp_all [← List.append_assoc]⟩
  case hout.refine_2.refine_1 p _ q _ _ => cases p <;> simp_all
  case hout.refine_2.refine_2.refine_1 p _ q _ _ => cases q <;> simp_all
  all_goals simp_all

/-! ### The pass -/

theorem move_rw_sound : move_rw.All (Sound ge) :=
  ⟨expand_reads_2_sound, rw_bypass_sound,
    ⟨⟨⟨⟨combine_rw_2_sound, combine_rw_3_sound⟩, combine_write_2_sound⟩, combine_write_3_1_sound⟩, combine_write_3_2_sound⟩,
    ⟨⟨⟨⟨⟨⟨to_readsN_3_sound, to_readsN_2_sound⟩, to_readsN_1_sound⟩, to_writesN_3_sound⟩, to_writesN_2_sound⟩,
      to_writesN_1_sound⟩, combine_readsN_sound⟩, combine_writesN_sound⟩

/-- Moving and combining the reads and writes of a graph produces a graph that implements the original graph. -/
theorem move_rw_correct {g g' st st'} (hg : Meaningful ge g.graph)
    (h : (RewriteHigh.lower <$> move_rw).exec g st = .ok g' st') : Implements ge g'.graph g.graph :=
  exec_implements (all_low move_rw_sound) hg h

/-- info: 'Graphiti.CFG.MoveRW.move_rw_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms move_rw_correct

/-- info: 'Graphiti.CFG.MoveRW.expand_reads_2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms expand_reads_2_sound

/-- info: 'Graphiti.CFG.MoveRW.combine_rw_2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_rw_2_sound

/-- info: 'Graphiti.CFG.MoveRW.combine_rw_3_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_rw_3_sound

/-- info: 'Graphiti.CFG.MoveRW.combine_write_2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_write_2_sound

/-- info: 'Graphiti.CFG.MoveRW.combine_write_3_1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_write_3_1_sound

/-- info: 'Graphiti.CFG.MoveRW.combine_write_3_2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms combine_write_3_2_sound

end Graphiti.CFG.MoveRW
