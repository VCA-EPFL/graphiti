/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.PureRewrites

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.PureRewrites.CondOperator2

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the single `cond_operator2` node of the lhs to be an `operator2`, which is
determined by its input types `T1` and `T2`, its (inhabited) output type `T` and the name `s` of the operation.
-/
theorem env_types : ∃ (T1 T2 T : Type) (_ : Inhabited T) (s : String),
    e.ε.find? ("cond_operator2", e.types[0]) = some ⟨_, operator2 T1 T2 T s⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨T1, T2, ⟨T, _⟩, s⟩, h⟩ := hwf
  exists T1, T2, T, inferInstance, s

def T1 := env_types.choose
def T2 := env_types.choose_spec.choose
def T := env_types.choose_spec.choose_spec.choose
noncomputable instance instInhabitedT : Inhabited T := env_types.choose_spec.choose_spec.choose_spec.choose
noncomputable def s : String := env_types.choose_spec.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find : e.ε.find? ("cond_operator2", e.types[0]) = some ⟨_, operator2 T1 T2 T s⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

-- `NatModule.operator2` is not tagged `drcomponents`, so unfold it to `binary_op` during module reduction.
attribute [local drcomponents] NatModule.operator2

seal T1 T2 T instInhabitedT s in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T1 T2 T instInhabitedT s in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T1 T2 T instInhabitedT s in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The rhs `join` pairs
the two operands, and the rhs `pure` applies the operation to each pair.
-/

/-- The function of the rhs `pure` node: the operation of the lhs `operator2`, uncurried. -/
noncomputable def f : T1 × T2 → T := fun x => @NatModule.op2_function T _ T1 T2 s x.1 x.2

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join T1 T2⟩)
   , (("pure", e.max_type+2), ⟨_, pure f⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join T1 T2⟩
    ∧ ε_rhs.find? ("pure", e.max_type+2) = some ⟨_, pure f⟩ := by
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

seal T1 T2 T instInhabitedT s f ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T1 T2 T instInhabitedT s f ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T1 T2 T instInhabitedT s f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 T instInhabitedT s f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 T instInhabitedT s f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The rhs `join` holds the operands that have not been paired yet, and the rhs `pure` the results of the pairs it already
consumed.  The lhs `operator2` therefore holds the operands of these pairs followed by the operands still waiting in the
rhs `join`.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  ∃ ab : List (T1 × T2), i.1 = ab.map f ∧ s.1 = ab.map Prod.fst ++ i.2.1 ∧ s.2 = ab.map Prod.snd ++ i.2.2

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨p, l1, l2⟩ ⟨k1, k2⟩ ⟨ab, hp, hk1, hk2⟩
  dsimp at hp hk1 hk2; subst p k1 k2
  constructor
  · intro ident ⟨p', l1', l2'⟩ v h
    obtain rfl | rfl : ⟨.top, "i1"⟩ = ident ∨ ⟨.top, "i2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨(_, _), _, ⟨rfl, rfl⟩, .done _, ab, ?_⟩
      simp; rfl
  · intro ident ⟨p', l1', l2'⟩ v h
    obtain rfl : ⟨.top, "o"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h ⊢
    obtain ⟨hv, ⟨⟩⟩ := h
    obtain _ | ⟨x, ab⟩ := ab <;> simp at hv
    obtain ⟨rfl, rfl⟩ := hv
    refine ⟨_, (ab.map Prod.fst ++ l1, ab.map Prod.snd ++ l2), .done _, ⟨x.1, x.2, rfl, rfl, rfl⟩, ab, ?_⟩
    simp
  · intro rule ⟨p', l1', l2'⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule; subst rule
    simp at h; obtain ⟨a, b, ⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨_, .done _, ab ++ [(a, b)], ?_⟩
    simp

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨([], []), rfl, [], ?_⟩
  simp_all [rhsEvaled]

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
info: 'Graphiti.PureRewrites.CondOperator2.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureRewrites.CondOperator2
