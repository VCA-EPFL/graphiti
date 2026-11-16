/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.JoinAssocR

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.JoinAssocR

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes both nodes of the lhs to be `join`s, and the well-typedness of the lhs
forces the first input of `join2` to have the output type of `join1`.  The lhs is therefore determined by the data
types `T1`, `T2` and `T3` of its three inputs.
-/
theorem env_types : ∃ (T1 T2 T3 : Type),
    e.ε.find? ("join", e.types[0]) = some ⟨_, join T1 T2⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join (T1 × T2) T3⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨⟨T1, T2⟩, h0⟩, ⟨⟨T12, T3⟩, h1⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp only [h0, h1, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists T1, T2, T3

def T1 := env_types.choose
def T2 := env_types.choose_spec.choose
def T3 := env_types.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("join", e.types[0]) = some ⟨_, join T1 T2⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join (T1 × T2) T3⟩ :=
  env_types.choose_spec.choose_spec.choose_spec

seal T1 T2 T3 in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T1 T2 T3 in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T1 T2 T3 in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.
-/

/-- Re-associates a nested tuple to the left. -/
def assocL {α β γ : Type} : α × (β × γ) → (α × β) × γ
  | (a, (b, c)) => ((a, b), c)

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join T2 T3⟩)
   , (("join", e.max_type+2), ⟨_, join T1 (T2 × T3)⟩)
   , (("pure", e.max_type+3), ⟨_, pure (@assocL T1 T2 T3)⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join T2 T3⟩
    ∧ ε_rhs.find? ("join", e.max_type+2) = some ⟨_, join T1 (T2 × T3)⟩
    ∧ ε_rhs.find? ("pure", e.max_type+3) = some ⟨_, pure (@assocL T1 T2 T3)⟩ := by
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

seal T1 T2 T3 ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T1 T2 T3 ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T1 T2 T3 ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 T3 ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 T3 ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The rhs `join2` holds the inputs of `i_1` and `i_2` that have not been joined yet, its `join1` the inputs of `i_0` and
the joined pairs still waiting, and `pure` the finished (re-associated) triples.  The lhs `join1` holds the inputs of
`i_0` still waiting in the rhs `join1` followed by all inputs of `i_1` that are not part of a triple yet, and the lhs
`join2` holds the pairs of the triples in `pure` and all inputs of `i_2` that have not been output yet.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  s = ( (i.1.1, i.1.2.map Prod.fst ++ i.2.1.1)
      , (i.2.2.map Prod.fst, i.2.2.map Prod.snd ++ i.1.2.map Prod.snd ++ i.2.1.2) )

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨⟨la, lbc⟩, ⟨lb, lc⟩, p⟩ _ rfl
  constructor
  · intro ident ⟨⟨la', lbc'⟩, ⟨lb', lc'⟩, p'⟩ v h
    obtain rfl | rfl | rfl : ⟨.top, "i_0"⟩ = ident ∨ ⟨.top, "i_1"⟩ = ident ∨ ⟨.top, "i_2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      refine ⟨_, _, ?_, .done _, rfl⟩
      simp at h; casesm* _ ∧ _; subst_vars
      simp; rfl
  · intro ident ⟨⟨la', lbc'⟩, ⟨lb', lc'⟩, p'⟩ v h
    obtain rfl : ⟨.top, "o_out"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h ⊢
    refine ⟨_, _, .done _, ?_, rfl⟩
    simp at h; casesm* _ ∧ _; subst_vars
    simp; and_intros <;> rfl
  · intro rule ⟨⟨la', lbc'⟩, ⟨lb', lc'⟩, p'⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule
    obtain rfl | rfl := hrule
    · refine ⟨_, existSR_single_step' _ _ _ ?_, rfl⟩
      simp at h; obtain ⟨_, _, _, ⟨rfl, rfl⟩, rfl, rfl, rfl⟩ := h
      simp [lhsEvaled, assocL, Module.liftL, Module.liftR]; rfl
    · refine ⟨_, .done _, ?_⟩
      simp at h; obtain ⟨_, _, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩ := h
      simp [φ]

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
info: 'Graphiti.JoinAssocR.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.JoinAssocR
