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

namespace Graphiti.PureRewrites.Operator3

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the single node of the lhs to be an `operator3`, which is determined by
its input types `T₁`, `T₂` and `T₃`, its output type `T` (with an `Inhabited` instance) and the name of the operation.
-/
theorem env_types : ∃ (T₁ T₂ T₃ T : Type) (inh : Inhabited T) (name : String),
    e.ε.find? ("operator3", e.types[0]) = some ⟨_, @operator3 T₁ T₂ T₃ T inh name⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨T₁, T₂, T₃, ⟨T, inh⟩, name⟩, h⟩ := hwf
  exists T₁, T₂, T₃, T, inh, name

def T₁ := env_types.choose
def T₂ := env_types.choose_spec.choose
def T₃ := env_types.choose_spec.choose_spec.choose
def T := env_types.choose_spec.choose_spec.choose_spec.choose
noncomputable instance inh : Inhabited T := env_types.choose_spec.choose_spec.choose_spec.choose_spec.choose
noncomputable def name : String := env_types.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find : e.ε.find? ("operator3", e.types[0]) = some ⟨_, operator3 T₁ T₂ T₃ T name⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

seal T₁ T₂ T₃ T inh name in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T₁ T₂ T₃ T inh name in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T₁ T₂ T₃ T inh name in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The rhs `join1` pairs
the second and third operands, `join2` pairs the first operand with these pairs, and `pure` applies the operation to the
resulting triples.
-/

/-- The function of the rhs `pure` node: the operation of the lhs `operator3`, uncurried. -/
noncomputable def f : T₁ × (T₂ × T₃) → T := fun x => @NatModule.op3_function T _ T₁ T₂ T₃ name x.1 x.2.1 x.2.2

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join T₂ T₃⟩)
   , (("join", e.max_type+2), ⟨_, join T₁ (T₂ × T₃)⟩)
   , (("pure", e.max_type+3), ⟨_, pure f⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join T₂ T₃⟩
    ∧ ε_rhs.find? ("join", e.max_type+2) = some ⟨_, join T₁ (T₂ × T₃)⟩
    ∧ ε_rhs.find? ("pure", e.max_type+3) = some ⟨_, pure f⟩ := by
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

seal T₁ T₂ T₃ T inh name f ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T₁ T₂ T₃ T inh name f ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T₁ T₂ T₃ T inh name f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T₁ T₂ T₃ T inh name f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T₁ T₂ T₃ T inh name f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The rhs `join1` holds the second and third operands that have not been paired yet, `join2` the first operands and the
pairs that have not been combined into triples yet, and `pure` the results of the triples it already consumed.  The lhs
`operator3` therefore holds, for each operand, the components of these triples, followed by the components of the pairs
waiting in `join2`, followed by the operands still waiting in `join1` (respectively `join2` for the first operand).
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  ∃ abc : List (T₁ × (T₂ × T₃)), i.1 = abc.map f
    ∧ s = ( abc.map Prod.fst ++ i.2.2.1
          , abc.map (·.2.1) ++ i.2.2.2.map Prod.fst ++ i.2.1.1
          , abc.map (·.2.2) ++ i.2.2.2.map Prod.snd ++ i.2.1.2 )

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨p, ⟨lb, lc⟩, ⟨la, lbc⟩⟩ s ⟨abc, hp, hs⟩
  dsimp at hp hs; subst p s
  constructor
  · intro ident ⟨p', ⟨lb', lc'⟩, ⟨la', lbc'⟩⟩ v h
    obtain rfl | rfl | rfl : ⟨.top, "i2"⟩ = ident ∨ ⟨.top, "i3"⟩ = ident ∨ ⟨.top, "i1"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp at h; casesm* _ ∧ _; subst_vars
      refine ⟨_, _, ?_, .done _, abc, rfl, rfl⟩
      simp; rfl
  · intro ident ⟨p', ⟨lb', lc'⟩, ⟨la', lbc'⟩⟩ v h
    obtain rfl : ⟨.top, "o"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
    cases abc <;> simp at h
    casesm* _ ∧ _; subst_vars
    refine ⟨_, _, .done _, ?_, _, rfl, rfl⟩
    simp [f]; rfl
  · intro rule ⟨p', ⟨lb', lc'⟩, ⟨la', lbc'⟩⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule
    obtain rfl | rfl := hrule
    · refine ⟨_, .done _, ?_⟩
      simp at h; obtain ⟨a, b, c, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      exists abc ++ [(a, b, c)]
      simp
    · refine ⟨_, .done _, ?_⟩
      simp at h; obtain ⟨a, b, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
      exists abc
      simp

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨_, ?_, [], ?_, rfl⟩
  all_goals simp_all [rhsEvaled, lhsEvaled, NatModule.operator3, NatModule.ternary_op]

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
info: 'Graphiti.PureRewrites.Operator3.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureRewrites.Operator3
