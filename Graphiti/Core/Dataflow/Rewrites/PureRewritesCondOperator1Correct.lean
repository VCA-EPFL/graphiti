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

namespace Graphiti.PureRewrites.CondOperator1

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the single node of the lhs (of type `cond_operator1`) to be an `operator1`,
which is determined by its input type `T₁`, its output type `T` (with an `Inhabited` instance) and the name of the
operation.
-/
theorem env_types : ∃ (T₁ T : Type) (inh : Inhabited T) (name : String),
    e.ε.find? ("cond_operator1", e.types[0]) = some ⟨_, @operator1 T₁ T inh name⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨T₁, ⟨T, inh⟩, name⟩, h⟩ := hwf
  exists T₁, T, inh, name

def T₁ := env_types.choose
def T := env_types.choose_spec.choose
noncomputable instance inh : Inhabited T := env_types.choose_spec.choose_spec.choose
noncomputable def name : String := env_types.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find : e.ε.find? ("cond_operator1", e.types[0]) = some ⟨_, operator1 T₁ T name⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec

/-- The (opaque) function computed by the operator. -/
noncomputable def f : T₁ → T := NatModule.op1_function name

seal T₁ T inh name in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T₁ T inh name in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T₁ T inh name in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs is a `pure` node computing the same function `f` as the operator.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("pure", e.max_type+1), ⟨_, pure f⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("pure", e.max_type+1) = some ⟨_, pure f⟩ := by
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

seal T₁ T inh name f ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T₁ T inh name f ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]

seal T₁ T inh name f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T₁ T inh name f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T₁ T inh name f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The `operator1` node buffers its inputs and applies `f` when emitting, while the `pure` node applies `f` on input and
buffers the results.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  i = s.map f

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro i s hφ
  dsimp [φ] at hφ; subst i
  constructor
  · intro ident i' v h
    obtain rfl : ⟨.top, "i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL] at v h ⊢
    refine ⟨_, _, rfl, .done _, ?_⟩
    simp [φ, h]; rfl
  · intro ident i' v h
    obtain rfl : ⟨.top, "o"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftR] at v h ⊢
    refine ⟨_, s.tail, .done _, ?_⟩
    cases s <;> simp_all [φ, f]
    rfl
  · intro rule i' hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨[], rfl, ?_⟩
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
info: 'Graphiti.PureRewrites.CondOperator1.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureRewrites.CondOperator1
