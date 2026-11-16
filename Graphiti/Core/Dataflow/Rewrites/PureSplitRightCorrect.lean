/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.PureSplitRight

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.PureSplitRight

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the nodes of the lhs to be a `split` and a `pure`, and the well-typedness
of the lhs forces the `pure` to take the data type of the second split output.  The lhs is therefore determined by the
data types `T1` and `T2` of the split outputs and the function `f : T2 → S` of the `pure`.
-/
theorem env_types : ∃ (T1 T2 S : Type) (f : T2 → S),
    e.ε.find? ("split", e.types[0]) = some ⟨_, split T1 T2⟩
    ∧ e.ε.find? ("pure", e.types[1]) = some ⟨_, pure f⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨⟨T1, T2⟩, h0⟩, ⟨⟨A, S, f⟩, h1⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists T1, _, _, f

def T1 := env_types.choose
def T2 := env_types.choose_spec.choose
def S := env_types.choose_spec.choose_spec.choose
noncomputable def f : T2 → S := env_types.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("split", e.types[0]) = some ⟨_, split T1 T2⟩
    ∧ e.ε.find? ("pure", e.types[1]) = some ⟨_, pure f⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec

seal T1 T2 S f in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T1 T2 S f in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T1 T2 S f in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  Its `pure` applies `f`
to the second component of each input pair and leaves the first one unchanged, and its `split` then separates the pair.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("split", e.max_type+1), ⟨_, split T1 S⟩)
   , (("pure", e.max_type+2), ⟨_, pure (Prod.map (@id T1) f)⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("split", e.max_type+1) = some ⟨_, split T1 S⟩
    ∧ ε_rhs.find? ("pure", e.max_type+2) = some ⟨_, pure (Prod.map (@id T1) f)⟩ := by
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

seal T1 T2 S f ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T1 T2 S f ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T1 T2 S f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 S f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T1 T2 S f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The states are `((split_left, split_right), pure)` on the lhs and `((split_left, split_right), pure)` on the rhs.  After
every input the lhs immediately moves the second component through its `pure`, so its split never holds a value on its
second output.  The lhs `pure` therefore holds the values on the second rhs split output followed by the second
components of the pairs in the rhs `pure`, and the first lhs split output holds the first rhs split output followed by
the first components of the pairs in the rhs `pure`.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  s = ((i.1.1 ++ i.2.map Prod.fst, []), i.1.2 ++ i.2.map Prod.snd)

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨⟨l, r⟩, p⟩ s hφ
  dsimp [φ] at hφ; subst s
  constructor
  · intro ident ⟨⟨l', r'⟩, p'⟩ v h
    obtain rfl : ⟨.top, "i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
    obtain ⟨rfl, ⟨⟩⟩ := h
    refine ⟨((l ++ p.map Prod.fst ++ [v.1], [v.2]), r ++ p.map Prod.snd),
      ((l ++ p.map Prod.fst ++ [v.1], []), r ++ p.map Prod.snd ++ [f v.2]), ?_, existSR_single_step' _ _ _ ?_, ?_⟩
    · simp; and_intros <;> rfl
    · simp
    · simp [φ]
  · intro ident ⟨⟨l', r'⟩, p'⟩ v h
    obtain rfl | rfl : ⟨.top, "o1"⟩ = ident ∨ ⟨.top, "o2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨_, _, .done _, ?_, rfl⟩
      and_intros <;> rfl
  · intro rule ⟨⟨l', r'⟩, p'⟩ hrule h
    dsimp [rhsEvaled] at hrule
    simp at hrule; subst rule
    dsimp [Module.liftL, Module.liftR] at h; simp at h
    obtain ⟨a, b, rfl, rfl, rfl⟩ := h
    refine ⟨_, .done _, ?_⟩
    simp [φ]; and_intros <;> rfl

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨(([], []), []), ?_, ?_⟩
  · simp [lhsEvaled]
  · simp_all [φ, rhsEvaled]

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
info: 'Graphiti.PureSplitRight.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureSplitRight
