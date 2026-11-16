/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.ForkJoin

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.ForkJoin

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the lhs nodes to be a `join` and a `fork2`, and the well-typedness of the
lhs forces the `fork2` to carry the pairs produced by the `join`.  The lhs is therefore determined by the data types `T1`
and `T2` of the two inputs.
-/
theorem env_types : ∃ (T1 T2 : Type),
    e.ε.find? ("join", e.types[0]) = some ⟨_, join T1 T2⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 (T1 × T2)⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨⟨T1, T2⟩, h0⟩, ⟨F, h1⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp only [h0, h1, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists T1, T2

def T1 := env_types.choose
def T2 := env_types.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("join", e.types[0]) = some ⟨_, join T1 T2⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 (T1 × T2)⟩ :=
  env_types.choose_spec.choose_spec

seal T1 T2 in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T1 T2 in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T1 T2 in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  Each input is copied
by its own `fork2`, and the two `join`s pair up the copies.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("fork2", e.max_type+1), ⟨_, fork2 T1⟩)
   , (("fork2", e.max_type+2), ⟨_, fork2 T2⟩)
   , (("join", e.max_type+3), ⟨_, join T1 T2⟩)
   , (("join", e.max_type+4), ⟨_, join T1 T2⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("fork2", e.max_type+1) = some ⟨_, fork2 T1⟩
    ∧ ε_rhs.find? ("fork2", e.max_type+2) = some ⟨_, fork2 T2⟩
    ∧ ε_rhs.find? ("join", e.max_type+3) = some ⟨_, join T1 T2⟩
    ∧ ε_rhs.find? ("join", e.max_type+4) = some ⟨_, join T1 T2⟩ := by
  simp [ε_rhs]

theorem ε_rhs_wf : ε_rhs.toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]
  grind

theorem ε_rhs_independent : e.ε.toEnv.independent ε_rhs.toEnv := by
  intro n m hfind
  have := FinEnv.max_typeD_none (n := n) e.h_wf.max_is_max
  simp [ε_rhs]
  grind [FinEnv.toEnv]

seal T1 T2 ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T1 T2 ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T1 T2 ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement -/

/--
In the rhs, the inputs not yet emitted on output `k` wait in `join{k}` followed by the `k`-th lists of the two `fork2`s.
In the lhs, they are the pairs in the `k`-th list of the `fork2` followed by the inputs that the `join` has not paired
up yet, which are common to both outputs.  The lhs only pairs up inputs (`join_step`) when an output needs them.
-/
def φ (i : rhsType) (s : lhsType) : Prop :=
  s.2.1.map Prod.fst ++ s.1.1 = i.2.2.1.1 ++ i.1.1
  ∧ s.2.1.map Prod.snd ++ s.1.2 = i.2.2.1.2 ++ i.2.1.1
  ∧ s.2.2.map Prod.fst ++ s.1.1 = i.2.2.2.1 ++ i.1.2
  ∧ s.2.2.map Prod.snd ++ s.1.2 = i.2.2.2.2 ++ i.2.1.2

/-- The lhs `join` can pair up the heads of its queues and send the pair to both lists of the `fork2`. -/
theorem join_step {x y l1 l2 f1 f2} :
    existSR lhsEvaled.internals ((x :: l1, y :: l2), (f1, f2)) ((l1, l2), (f1 ++ [(x, y)], f2 ++ [(x, y)])) := by
  refine .step _ _ _ _ (List.mem_cons_self ..) ?_ (.done _)
  dsimp [lhsEvaled, Module.liftL, Module.liftR]
  simp

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨⟨a1, a2⟩, ⟨b1, b2⟩, ⟨c1, d1⟩, ⟨c2, d2⟩⟩ ⟨⟨l1, l2⟩, ⟨f1, f2⟩⟩ ⟨h1, h2, h3, h4⟩
  constructor
  · intro ident ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', d1'⟩, ⟨c2', d2'⟩⟩ v h
    obtain rfl | rfl : ⟨.top, "i1"⟩ = ident ∨ ⟨.top, "i2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      refine ⟨((l1.concat v, l2), f1, f2), _, ⟨⟨rfl, rfl⟩, rfl⟩, .done _, ?_⟩
      simp at h
      grind [φ]
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      refine ⟨((l1, l2.concat v), f1, f2), _, ⟨⟨rfl, rfl⟩, rfl⟩, .done _, ?_⟩
      simp at h
      grind [φ]
  · intro ident ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', d1'⟩, ⟨c2', d2'⟩⟩ v h
    obtain rfl | rfl : ⟨.top, "o1"⟩ = ident ∨ ⟨.top, "o2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨x, y⟩ := v
      simp at h
      casesm* _ ∧ _; subst_vars
      rcases f1 with _ | ⟨⟨x', y'⟩, f1⟩
      · simp at h1 h2; subst_vars
        refine ⟨_, ((_, _), [], _), join_step, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
      · simp at h1 h2; casesm* _ ∧ _; subst_vars
        refine ⟨_, ((l1, l2), f1, f2), .done _, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨x, y⟩ := v
      simp at h
      casesm* _ ∧ _; subst_vars
      rcases f2 with _ | ⟨⟨x', y'⟩, f2⟩
      · simp at h3 h4; subst_vars
        refine ⟨_, ((_, _), _, []), join_step, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
      · simp at h3 h4; casesm* _ ∧ _; subst_vars
        refine ⟨_, ((l1, l2), f1, f2), .done _, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
  · intro rule ⟨⟨a1', a2'⟩, ⟨b1', b2'⟩, ⟨c1', d1'⟩, ⟨c2', d2'⟩⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule
    rcases hrule with rfl | rfl | rfl | rfl
    all_goals
      simp at h
      refine ⟨_, .done _, ?_⟩
      grind [φ]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨(([], []), [], []), ?_, ?_⟩ <;> simp_all [φ, rhsEvaled, lhsEvaled]

theorem refines : rhsEvaled ⊑ lhsEvaled := ⟨inferInstance, φ, refine, refines_init⟩

noncomputable def verified_rewrite : VerifiedRewrite Env.well_formed rewrite.pattern (rewrite.rewrite (e.types.map ("", ·)) ("", e.max_type)) e.ε where
  ε_ext := ε_rhs
  ε_ext_wf := ε_rhs_wf
  ε_compatible := FinEnv.independent_subset_of_union ε_rhs_independent
  rhs_wf := rhs_wf
  rhs_wt := rhs_wt
  lhs_locally_wf := by dsimp [rewrite]; apply lhsLower_locally_wf
  refinement := by
    intros
    apply Module.refines_eq_relax
    apply rhs_evaled_eq.symm
    rotate_left
    apply refines
    dsimp [rewrite]; rw [Vector.map_map]; dsimp; rw [Vector.map_id]
    apply lhs_evaled_eq.symm

/--
info: 'Graphiti.ForkJoin.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof
