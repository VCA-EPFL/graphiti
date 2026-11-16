/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.PureSink

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.PureSink

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the nodes of the lhs to be a `pure` and a `sink`.  The well-formedness of
the lhs forces the sink to have a single input, and its well-typedness forces that input to carry the output type of the
`pure`.  The lhs is therefore determined by the function `f : S → T` of the `pure`.
-/
theorem env_types : ∃ (S T : Type) (f : S → T),
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("sink", e.types[1]) = some ⟨_, sink T 1⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨⟨A, B, f⟩, h0⟩, ⟨⟨C, n⟩, h1⟩⟩ := hwf
  -- The lhs only connects `in1` of the sink, so its well-formedness forces the sink to have a single input.
  with_reducible have hwf := e.h_lhs_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed] at hwf
  simp only [h0, h1] at hwf
  simp [drcomponents, AssocList.keysList] at hwf
  have hn := congrArg List.length hwf.2.1
  simp at hn; subst n
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists _, _, f

def S := env_types.choose
def T := env_types.choose_spec.choose
noncomputable def f : S → T := env_types.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("sink", e.types[1]) = some ⟨_, sink T 1⟩ :=
  env_types.choose_spec.choose_spec.choose_spec

seal S T f in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal S T f in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal S T f in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses a fresh type above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  Its single `sink`
directly consumes the inputs of the `pure`.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("sink", e.max_type+1), ⟨_, sink S 1⟩) ].toAssocList)

@[drenv] theorem ε_rhs_find : ε_rhs.find? ("sink", e.max_type+1) = some ⟨_, sink S 1⟩ := by
  simp [ε_rhs]

theorem ε_rhs_wf : ε_rhs.toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]

theorem ε_rhs_independent : e.ε.toEnv.independent ε_rhs.toEnv := by
  intro n m hfind
  have := FinEnv.max_typeD_none (n := n) e.h_wf.max_is_max
  simp [ε_rhs]
  grind [FinEnv.toEnv]

seal S T f ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal S T f ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]

seal S T f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal S T f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]
reduction_by
  -- The rhs is a single node without connections, so the port renaming of the sink is not computed by
  -- `dr_reduce_module` and is reduced here.
  dr_reduce_module
  simp only [List.map, List.toAssocList, AssocList.mapKey, InternalPort.map, reduceStringifyInput,
    beq_self_eq_true, Option.getD_some]

seal S T f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement

The lhs state is `(pure, sink)` and the rhs `sink` has no state worth tracking.  After every input the lhs immediately
moves the value from the `pure` into its `sink`, so the lhs `pure` is always empty.
-/

def φ (_ : rhsType) (s : lhsType) : Prop := s.1 = []

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro i ⟨k, u⟩ hφ
  dsimp [φ] at hφ; subst k
  constructor
  · intro ident i' v h
    obtain rfl : ⟨.top, "i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
    refine ⟨([f v], u), ([], u), ?_, existSR_single_step' _ _ _ ?_, rfl⟩
    · and_intros <;> rfl
    · simp
  · intro ident i' v h
    simpa [rhsEvaled] using PortMap.rule_contains h
  · intro rule _ hrule
    simp [rhsEvaled] at hrule

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ _
  refine ⟨([], ()), ?_, ?_⟩
  · simp [lhsEvaled]
  · simp [φ]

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
info: 'Graphiti.PureSink.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.PureSink
