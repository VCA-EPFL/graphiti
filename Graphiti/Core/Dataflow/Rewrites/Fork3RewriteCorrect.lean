/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.Fork3Rewrite
public import Graphiti.Core.Dataflow.Rewrites.ForkRewriteLemmas

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.Fork3Rewrite

open StringModule ForkRewrite

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/-- The well-formedness of the environment fixes the single node of the lhs to be a three-way `fork` of some type `T`. -/
theorem env_types : ∃ (T : Type), e.ε.find? ("fork3", e.types[0]) = some ⟨_, fork T 3⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  assumption

def T := env_types.choose

@[drenv] theorem lhs_ε_find : e.ε.find? ("fork3", e.types[0]) = some ⟨_, fork T 3⟩ :=
  env_types.choose_spec

seal T in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]
reduction_by fork_reduce_module

seal T in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]
reduction_by fork_reduce_module

seal T in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  fork_reduce_module; rfl

/-! ### Right-hand side

The rhs is a `fork2` whose second output feeds a second `fork2`, both of the data type `T` of the lhs.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("fork2", e.max_type+1), ⟨_, fork2 T⟩)
   , (("fork2", e.max_type+2), ⟨_, fork2 T⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("fork2", e.max_type+1) = some ⟨_, fork2 T⟩
    ∧ ε_rhs.find? ("fork2", e.max_type+2) = some ⟨_, fork2 T⟩ := by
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

seal T ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The first `fork2` holds the queue `L` of its first output `o1` and the queue `R` of elements that still have to be sent to
the second `fork2`, which holds the queues `A` and `B` of `o2` and `o3`.  The lhs fork therefore holds the queues `L`,
`A ++ R` and `B ++ R`.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  s = [i.1.1, i.2.1 ++ i.1.2, i.2.2 ++ i.1.2]

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨⟨L, R⟩, ⟨A, B⟩⟩ s hφ
  dsimp [φ] at hφ; subst s
  constructor
  · intro ident ⟨⟨L', R'⟩, ⟨A', B'⟩⟩ v h
    obtain rfl : ⟨.top, "i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL] at v h ⊢
    obtain ⟨⟨rfl, rfl⟩, ⟨⟩⟩ := h
    refine ⟨_, _, (push_n_eq rfl).symm, .done _, ?_⟩
    simp [φ]; rfl
  · intro ident ⟨⟨L', R'⟩, ⟨A', B'⟩⟩ v h
    obtain rfl | rfl | rfl : ⟨.top, "o1"⟩ = ident ∨ ⟨.top, "o2"⟩ = ident ∨ ⟨.top, "o3"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      refine ⟨_, [L', A' ++ R', B' ++ R'], .done _, ?_, rfl⟩
      simp at h; casesm* _ ∧ _; subst_vars; rfl
  · intro rule ⟨⟨L', R'⟩, ⟨A', B'⟩⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule; subst rule
    simp at h; obtain ⟨_, rfl, ⟨rfl, rfl⟩, rfl⟩ := h
    refine ⟨_, .done _, ?_⟩
    simp [φ]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨[[], [], []], rfl, ?_⟩
  simp_all [φ, rhsEvaled]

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
info: 'Graphiti.Fork3Rewrite.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.Fork3Rewrite
