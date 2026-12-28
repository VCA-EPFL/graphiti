/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Refinement
public import Graphiti.Projects.CFG.PureSynthesis

/-!
# Correctness of the rewrites for pure nodes

The rewrites that turn the operations of a region into a single pure node are sound.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

variable {ge : Genv}

/-! ### Functions of pure nodes -/

/-- A pure node in a well-formed graph has a function of the annotated type. -/
theorem pure_denote {e : ExprLow String DFGandCFG} {a b f} (h : e.well_formed (sem ge))
    (hm : .dfg (.pure a b f) ∈ e.ident_list) : ∃ g, f.denote a = some ⟨b, g⟩ := by
  have := isSome_of_well_formed h _ hm
  simp only [sem, Component.sem] at this
  cases h' : f.denote a with
  | none => simp [h'] at this
  | some g =>
    obtain ⟨b', g⟩ := g
    by_cases hb : b' = b
    · subst hb; simp
    · simp [h', hb] at this

theorem denote_op1 {o : Operation} (h : o.arity = 1) :
    (Fn.op o).denote .val = some ⟨.val, fun v => o.unit [v]⟩ := Fn.on_tup1 h

theorem denote_op2 {o : Operation} (h : o.arity = 2) :
    (Fn.op o).denote (.prod .val .val) = some ⟨.val, fun v => o.unit [v.1, v.2]⟩ := Fn.on_tup2 h

theorem denote_cond1 {c : Condition} (h : c.arity = 1) :
    (Fn.cond c).denote .val = some ⟨.bool, fun v => c.unit [v]⟩ := Fn.on_tup1 h

theorem denote_cond2 {c : Condition} (h : c.arity = 2) :
    (Fn.cond c).denote (.prod .val .val) = some ⟨.bool, fun v => c.unit [v.1, v.2]⟩ := Fn.on_tup2 h

/-! ### Joins and splits -/

theorem joinAssocL_sound : Sound ge DFGandCFG.JoinAssocL.rewrite := by
  cfg_rewrite DFGandCFG.JoinAssocL.rewrite 2
  generalize getPair _ = y at *
  generalize getPair _ = x at *
  obtain ⟨⟨a, bc⟩, b, c⟩ := y, x
  obtain rfl : bc = .prod b c := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨⟨ab, c⟩, ⟨a, b⟩, p⟩ ⟨⟨b', c'⟩, a', bc⟩ =>
    b' = ab.map (·.2) ++ b ∧ c' = c ∧ a' = p.map (·.1) ++ ab.map (·.1) ++ a ∧ bc = p.map (·.2)) inner [[0], []]

theorem joinAssocR_sound : Sound ge DFGandCFG.JoinAssocR.rewrite := by
  cfg_rewrite DFGandCFG.JoinAssocR.rewrite 2
  generalize getPair _ = y at *
  generalize getPair _ = x at *
  obtain ⟨⟨ab, c⟩, a, b⟩ := y, x
  obtain rfl : ab = .prod a b := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨⟨a, bc⟩, ⟨b, c⟩, p⟩ ⟨⟨a', b'⟩, ab, c'⟩ =>
    a' = a ∧ b' = bc.map (·.1) ++ b ∧ ab = p.map (·.1) ∧ c' = p.map (·.2) ++ bc.map (·.2) ++ c) inner [[0], []]

theorem joinComm_sound : Sound ge DFGandCFG.JoinComm.rewrite := by
  cfg_rewrite DFGandCFG.JoinComm.rewrite 1
  generalize getPair _ = x at *
  obtain ⟨a, b⟩ := x
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨⟨b, a⟩, p⟩ ⟨a', b'⟩ => a' = p.map (·.1) ++ a ∧ b' = p.map (·.2) ++ b)

theorem joinSplitElim_sound : Sound ge DFGandCFG.JoinSplitElim.rewrite := by
  cfg_rewrite DFGandCFG.JoinSplitElim.rewrite 2
  generalize getPair _ = y at *
  generalize getPair _ = x at *
  obtain rfl : y = x := by simpa using hp
  obtain ⟨a, b⟩ := y
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun p ⟨⟨a, b⟩, c, d⟩ => a = p.map (·.1) ∧ b = p.map (·.2) ∧ c = [] ∧ d = []) after (fun _ => [0, 1])

theorem splitAssocL_sound : Sound ge DFGandCFG.SplitAssocL.rewrite := by
  cfg_rewrite DFGandCFG.SplitAssocL.rewrite 2
  generalize getPair _ = y at *
  generalize getPair _ = x at *
  obtain ⟨⟨a, bc⟩, b, c⟩ := y, x
  obtain rfl : bc = .prod b c := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨p, ⟨ab, c⟩, a, b⟩ ⟨⟨a', bc⟩, b', c'⟩ => bc = [] ∧ a' = a ++ ab.map (·.1) ++ p.map (·.1.1) ∧
    b' = b ++ ab.map (·.2) ++ p.map (·.1.2) ∧ c' = c ++ p.map (·.2)) after (fun _ => [0])

theorem splitAssocR_sound : Sound ge DFGandCFG.SplitAssocR.rewrite := by
  cfg_rewrite DFGandCFG.SplitAssocR.rewrite 2
  generalize getPair _ = y at *
  generalize getPair _ = x at *
  obtain ⟨⟨ab, c⟩, a, b⟩ := y, x
  obtain rfl : ab = .prod a b := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨p, ⟨a, bc⟩, b, c⟩ ⟨⟨ab, c'⟩, a', b'⟩ => ab = [] ∧ a' = a ++ p.map (·.1) ∧
    b' = b ++ bc.map (·.1) ++ p.map (·.2.1) ∧ c' = c ++ bc.map (·.2) ++ p.map (·.2.2)) after (fun _ => [0])

theorem splitComm_sound : Sound ge DFGandCFG.SplitComm.rewrite := by
  cfg_rewrite DFGandCFG.SplitComm.rewrite 1
  generalize getPair _ = x at *
  obtain ⟨a, b⟩ := x
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨p, b, a⟩ ⟨a', b'⟩ => a' = a ++ p.map (·.2) ∧ b' = b ++ p.map (·.1))

/-! ### Moving pure nodes -/

theorem pureSeqComp_sound : Sound ge DFGandCFG.PureSeqComp.rewrite := by
  cfg_rewrite DFGandCFG.PureSeqComp.rewrite 2
  generalize getPure _ = y at *
  generalize getPure _ = x at *
  obtain ⟨⟨b', c, g⟩, a, b, f⟩ := y, x
  obtain rfl : b' = b := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a) (b := b') (f := f) hwf (by simp [ExprLow.ident_list])
  obtain ⟨g', hg⟩ := pure_denote (a := b') (b := c) (f := g) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, hg, Option.bind_some, Option.map_some]
  simulation (fun p ⟨q₁, q₂⟩ => q₁ = [] ∧ q₂ = p) after (fun _ => [0])

theorem pureJoinLeft_sound : Sound ge DFGandCFG.PureJoinLeft.rewrite := by
  cfg_rewrite DFGandCFG.PureJoinLeft.rewrite 2
  generalize getPair _ = y at *
  generalize getPure _ = x at *
  obtain ⟨⟨b', c⟩, a, b, f⟩ := y, x
  obtain rfl : b' = b := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a) (b := b') (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some, Option.map_some]
  simulation (fun ⟨p, a, c⟩ ⟨q, b', c'⟩ => q = a.map f' ∧ b' = p.map (·.1) ∧ c' = p.map (·.2) ++ c) inner [[0]]

theorem pureJoinRight_sound : Sound ge DFGandCFG.PureJoinRight.rewrite := by
  cfg_rewrite DFGandCFG.PureJoinRight.rewrite 2
  generalize getPair _ = y at *
  generalize getPure _ = x at *
  obtain ⟨⟨c, b'⟩, a, b, f⟩ := y, x
  obtain rfl : b' = b := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a) (b := b') (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some, Option.map_some]
  simulation (fun ⟨p, c, a⟩ ⟨q, c', b'⟩ => q = a.map f' ∧ b' = p.map (·.2) ∧ c' = p.map (·.1) ++ c) inner [[0]]

theorem pureSplitRight_sound : Sound ge DFGandCFG.PureSplitRight.rewrite := by
  cfg_rewrite DFGandCFG.PureSplitRight.rewrite 2
  generalize getPair _ = y at *
  generalize getPure _ = x at *
  obtain ⟨⟨c, a'⟩, a, b, f⟩ := y, x
  obtain rfl : a' = a := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a') (b := b) (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some, Option.map_some]
  simulation (fun ⟨⟨c, b⟩, p⟩ ⟨⟨c', a'⟩, q⟩ => a' = [] ∧ q = b ++ p.map (·.2) ∧ c' = c ++ p.map (·.1)) after (fun _ => [0])

theorem pureSplitLeft_sound : Sound ge DFGandCFG.PureSplitLeft.rewrite := by
  cfg_rewrite DFGandCFG.PureSplitLeft.rewrite 2
  generalize getPair _ = y at *
  generalize getPure _ = x at *
  obtain ⟨⟨a', c⟩, a, b, f⟩ := y, x
  obtain rfl : a' = a := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a') (b := b) (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some, Option.map_some]
  simulation (fun ⟨⟨b, c⟩, p⟩ ⟨⟨a', c'⟩, q⟩ => a' = [] ∧ q = b ++ p.map (·.1) ∧ c' = c ++ p.map (·.2)) after (fun _ => [0])

/-! ### Sinks -/

theorem splitSinkRight_sound : Sound ge DFGandCFG.SplitSinkRight.rewrite := by
  cfg_rewrite DFGandCFG.SplitSinkRight.rewrite 2
  generalize getTy _ = t at *
  generalize getPair _ = x at *
  obtain ⟨a, b⟩ := x
  obtain rfl : t = b := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun p ⟨⟨a, b⟩, _⟩ => a = p ∧ b = []) after (fun _ => [0])

theorem splitSinkLeft_sound : Sound ge DFGandCFG.SplitSinkLeft.rewrite := by
  cfg_rewrite DFGandCFG.SplitSinkLeft.rewrite 2
  generalize getTy _ = t at *
  generalize getPair _ = x at *
  obtain ⟨a, b⟩ := x
  obtain rfl : t = a := by simpa using hp
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun p ⟨⟨a, b⟩, _⟩ => b = p ∧ a = []) after (fun _ => [0])

theorem pureSink_sound : Sound ge DFGandCFG.PureSink.rewrite := by
  cfg_rewrite DFGandCFG.PureSink.rewrite 2
  generalize getTy _ = t at *
  generalize getPure _ = x at *
  obtain ⟨a, b, f⟩ := x
  obtain rfl : t = b := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a) (b := t) (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some]
  simulation (fun _ ⟨q, _⟩ => q = []) after (fun _ => [0])

/-! ### Forks -/

theorem forkPure_sound : Sound ge DFGandCFG.ForkPure.rewrite := by
  cfg_rewrite DFGandCFG.ForkPure.rewrite 2
  generalize getTy _ = t at *
  generalize getPure _ = x at *
  obtain ⟨a, b, f⟩ := x
  obtain rfl : t = b := by simpa using hp
  obtain ⟨f', hf⟩ := pure_denote (a := a) (b := t) (f := f) hwf (by simp [ExprLow.ident_list])
  clear hp hwf
  cfg_eval [Fn.denote, hf, Option.bind_some]
  simulation (fun ⟨⟨a, b⟩, p₁, p₂⟩ ⟨q, l, r⟩ => q = [] ∧ l = p₁ ++ a.map f' ∧ r = p₂ ++ b.map f') after (fun _ => [0])

theorem forkToPure_sound : Sound ge DFGandCFG.ForkToPure.rewrite := by
  cfg_rewrite DFGandCFG.ForkToPure.rewrite 1
  generalize getTy _ = t at *
  clear hp hwf
  cfg_eval [Fn.denote, Option.bind_some]
  simulation (fun ⟨p, l, r⟩ ⟨l', r'⟩ => l' = l ++ p.map (·.1) ∧ r' = r ++ p.map (·.2))

/-- If only one of two queues has values that wait for a partner, then the oldest values of both are a complete pair. -/
theorem exists_pair {A B : Type} {l : List (A × B)} {a b x y p p' q q'} (h : a = [] ∨ b = [])
    (h₁ : x :: p ++ p' = l.map (·.1) ++ a) (h₂ : y :: q ++ q' = l.map (·.2) ++ b) :
    ∃ l', (x, y) :: l' = l ∧ p ++ p' = l'.map (·.1) ++ a ∧ q ++ q' = l'.map (·.2) ++ b := by
  cases l <;> grind

theorem forkJoin_sound : Sound ge DFGandCFG.ForkJoin.rewrite := by
  cfg_rewrite DFGandCFG.ForkJoin.rewrite 2
  generalize getTy _ = t at *
  generalize getPair _ = x at *
  obtain ⟨a, b⟩ := x
  obtain rfl : t = .prod a b := by simpa using hp
  clear hp hwf
  cfg_eval []
  simulation (fun ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩, ⟨c₁, d₁⟩, c₂, d₂⟩ ⟨⟨a, b⟩, l, r⟩ =>
      (a = [] ∨ b = []) ∧ c₁ ++ a₁ = l.map (·.1) ++ a ∧ d₁ ++ b₁ = l.map (·.2) ++ b ∧ c₂ ++ a₂ = r.map (·.1) ++ a ∧
        d₂ ++ b₂ = r.map (·.2) ++ b)
    after (fun ⟨⟨a, b⟩, _⟩ => if a.isEmpty || b.isEmpty then [] else [0])
  case hin.refine_1 | hin.refine_2.refine_1 =>
    split
    · simp_all [Runs, ← List.append_assoc]
    · obtain ⟨_, _, rfl⟩ := List.exists_cons_of_ne_nil ‹_›
      simp_all [Runs]
      grind
  all_goals grind [→ exists_pair]

/-! ### Turning nodes into pure nodes -/

/-- The number of inputs of the module for a node. -/
def inputs (ge : Genv) (t : DFGandCFG) : Nat := (sem ge t).elim 0 fun m => m.2.inputs.keysList.length

theorem inputs_of_well_formed {inst t} (h : (ExprLow.base inst t).well_formed (sem ge)) :
    inputs ge t = inst.input.keysList.length := by
  simp only [ExprLow.well_formed] at h
  cases h' : sem ge t <;> grind [inputs, List.Perm.length_eq]

/-- A node that computes a function of its input can be replaced by a pure node with this function. -/
theorem unaryToPure_sound {name node a b f}
    (h : ∀ t, inputs ge (node t) = 1 → ∃ g : (a t).denote → (b t).denote,
      sem ge (node t) = some ⟨_, StringModule.unary_op g⟩ ∧ (f t).denote (a t) = some ⟨b t, g⟩) :
    Sound ge (unaryToPure name node a b f) := by
  cfg_rewrite unaryToPure 1
  obtain ⟨g, h₁, h₂⟩ := h _ (inputs_of_well_formed hwf)
  clear hp hwf
  cfg_eval [h₁, h₂, Option.bind_some]
  simulation (fun p q => p = q.map g)
  simulation_simp [List.map_eq_cons_iff]

theorem binaryToPure_sound {name node a b c f}
    (h : ∀ t, inputs ge (node t) = 2 → ∃ g : (a t).denote → (b t).denote → (c t).denote,
      sem ge (node t) = some ⟨_, StringModule.binary_op g⟩ ∧
      (f t).denote (.prod (a t) (b t)) = some ⟨c t, fun x => g x.1 x.2⟩) :
    Sound ge (binaryToPure name node a b c f) := by
  cfg_rewrite binaryToPure 1
  obtain ⟨g, h₁, h₂⟩ := h _ (inputs_of_well_formed hwf)
  clear hp hwf
  cfg_eval [h₁, h₂, Option.bind_some]
  simulation (fun ⟨p, x, y⟩ ⟨x', y'⟩ =>
    ∃ l : List (_ × _), p = l.map (fun v => g v.1 v.2) ∧ x' = l.map (·.1) ++ x ∧ y' = l.map (·.2) ++ y)
  case hint l x y => exact ⟨l ++ [(x, y)], by simp⟩
  case hout l h => cases l <;> simp_all; grind
  all_goals exact ⟨_, rfl, rfl, rfl⟩

theorem opToPure1_sound : Sound ge DFGandCFG.OpToPure1.rewrite :=
  unaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    rcases h : (getOp t).arity with _ | _ | _ | _ <;> simp [h, drcomponents, AssocList.keysList] at ht
    simp [denote_op1 h]

theorem opToPure2_sound : Sound ge DFGandCFG.OpToPure2.rewrite :=
  binaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    rcases h : (getOp t).arity with _ | _ | _ | _ <;> simp [h, drcomponents, AssocList.keysList] at ht
    exact ⟨_, rfl, denote_op2 h⟩

theorem condToPure1_sound : Sound ge DFGandCFG.CondToPure1.rewrite :=
  unaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    rcases h : (getIcond t).arity with _ | _ | _ | _ <;> simp [h, drcomponents, AssocList.keysList] at ht
    simp [denote_cond1 h]

theorem condToPure2_sound : Sound ge DFGandCFG.CondToPure2.rewrite :=
  binaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    rcases h : (getIcond t).arity with _ | _ | _ | _ <;> simp [h, drcomponents, AssocList.keysList] at ht
    exact ⟨_, rfl, denote_cond2 h⟩

theorem tupleToPure1_sound : Sound ge DFGandCFG.TupleToPure1.rewrite :=
  unaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    cases h : getTuple t <;> simp [h, drcomponents, AssocList.keysList] at ht <;> exact ⟨_, rfl, Fn.on_self⟩

theorem tupleToPure2_sound : Sound ge DFGandCFG.TupleToPure2.rewrite :=
  binaryToPure_sound fun t ht => by
    simp only [inputs, sem, Component.sem] at ht ⊢
    cases h : getTuple t <;> simp [h, drcomponents, AssocList.keysList] at ht <;> exact ⟨_, rfl, Fn.on_self⟩

/-! ### The passes -/

theorem nodesToPure_sound : nodesToPure.All (Sound ge) :=
  ⟨⟨⟨⟨⟨opToPure2_sound, opToPure1_sound⟩, condToPure2_sound⟩, condToPure1_sound⟩, tupleToPure2_sound⟩, tupleToPure1_sound⟩

theorem moveForkUp_sound : moveForkUp.All (Sound ge) := ⟨forkPure_sound, forkJoin_sound⟩

theorem forkToPure_pass_sound : forkToPure.All (Sound ge) := forkToPure_sound

theorem normPure_sound : normPure.All (Sound ge) :=
  ⟨⟨pureSeqComp_sound, ⟨⟨pureJoinLeft_sound, pureJoinRight_sound⟩, pureSplitRight_sound⟩, pureSplitLeft_sound⟩,
    ⟨splitSinkRight_sound, splitSinkLeft_sound⟩, pureSink_sound⟩

/-- Every rewrite that the oracle can ask for is sound. -/
theorem mapToRewriteHigh_sound (js : JSLangRewrite) : Sound ge (mapToRewriteHigh js) := by
  rcases js with ⟨_, _ | _⟩ | ⟨_, _ | _⟩ | _ | _
  all_goals
    refine Sound.restrict ?_ _
    simp only [joinAssocL_sound, joinAssocR_sound, joinComm_sound, joinSplitElim_sound]

theorem composePure_sound : composePure.All (Sound ge) := pureSeqComp_sound

/-- Every step of the reduction of joins and splits is sound. -/
theorem step_sound (s : Step) : Sound ge s.rewrite := by
  rcases s with ⟨_ | _, _⟩
  all_goals
    refine Sound.restrict ?_ _
    simp only [pureSplitLeft_sound, pureSplitRight_sound, pureJoinLeft_sound, pureJoinRight_sound, splitAssocL_sound,
      splitAssocR_sound, splitComm_sound, joinSplitElim_sound]

/-- info: 'Graphiti.CFG.nodesToPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms nodesToPure_sound

/-- info: 'Graphiti.CFG.moveForkUp_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms moveForkUp_sound

/-- info: 'Graphiti.CFG.forkToPure_pass_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms forkToPure_pass_sound

/-- info: 'Graphiti.CFG.normPure_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms normPure_sound

/-- info: 'Graphiti.CFG.mapToRewriteHigh_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms mapToRewriteHigh_sound

/-- info: 'Graphiti.CFG.step_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_sound

end Graphiti.CFG
