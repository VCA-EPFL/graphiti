/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.PureJoinRight

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.PureJoinRight

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the nodes of the lhs to be a `pure` and a `join`, and the well-typedness
of the lhs forces the output type of the `pure` to be the second input type of the `join`.  The lhs is therefore
determined by the data type `T1` of the first join input and the function `f : S → T2` of the `pure`.
-/
theorem env_types : ∃ (S T1 T2 : Type) (f : S → T2),
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join T1 T2⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨⟨A, B, g⟩, h0⟩, ⟨⟨T1, T2⟩, h1⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp only [h0, h1, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists A, T1, T2, g

def S := env_types.choose
def T1 := env_types.choose_spec.choose
def T2 := env_types.choose_spec.choose_spec.choose
noncomputable def f : S → T2 := env_types.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join T1 T2⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec

seal S T1 T2 f in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal S T1 T2 f in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal S T1 T2 f in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The rhs `join` pairs
the raw inputs, and the rhs `pure` applies `f` to the second component of each pair.
-/

/-- The function of the rhs `pure` node: the identity on the first component, `f` on the second. -/
noncomputable def g : T1 × S → T1 × T2 := fun x => (x.1, f x.2)

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("pure", e.max_type+1), ⟨_, pure g⟩)
   , (("join", e.max_type+2), ⟨_, join T1 S⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("pure", e.max_type+1) = some ⟨_, pure g⟩
    ∧ ε_rhs.find? ("join", e.max_type+2) = some ⟨_, join T1 S⟩ := by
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

seal S T1 T2 f g ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal S T1 T2 f g ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal S T1 T2 f g ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal S T1 T2 f g ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal S T1 T2 f g ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The rhs `join` holds the raw inputs that have not been joined yet, and its `pure` the joined pairs with `f` already
applied.  After every input on `i_1` the lhs immediately moves the value through its `pure`, so the lhs `pure` is always
empty and the lhs `join` holds the pairs of the rhs `pure` followed by the waiting rhs inputs (with `f` applied to the
second ones).
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  s = ([], (i.1.map Prod.fst ++ i.2.1, i.1.map Prod.snd ++ i.2.2.map f))

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨p, la, lb⟩ _ rfl
  constructor
  · intro ident ⟨p', la', lb'⟩ v h
    obtain rfl | rfl : ⟨.top, "i_0"⟩ = ident ∨ ⟨.top, "i_1"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
    · refine ⟨_, _, ?_, .done _, rfl⟩
      simp; rfl
    · refine ⟨(_, _), _, ⟨rfl, rfl⟩, existSR_single_step' _ _ _ ?_, rfl⟩
      simp; rfl
  · intro ident ⟨p', la', lb'⟩ v h
    obtain rfl : ⟨.top, "o_out"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h ⊢
    obtain ⟨rfl, ⟨⟩⟩ := h
    refine ⟨_, _, .done _, ?_, rfl⟩
    and_intros <;> rfl
  · intro rule ⟨p', la', lb'⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule; subst rule
    simp at h; obtain ⟨_, _, ⟨rfl, rfl⟩, rfl, rfl⟩ := h
    refine ⟨_, .done _, ?_⟩
    simp [φ, g]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨_, ?_, rfl⟩
  simp_all [rhsEvaled, lhsEvaled]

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
info: 'Graphiti.PureJoinRight.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureJoinRight
