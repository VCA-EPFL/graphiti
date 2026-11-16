/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.ForkPure

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.ForkPure

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the lhs nodes to be a `pure` and a `fork2`, and the well-typedness of the
lhs forces the `fork2` to carry the outputs of the `pure`.  The lhs is therefore determined by the function `f`.
-/
theorem env_types : ∃ (S T : Type) (f : S → T),
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 T⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨⟨S, T, f⟩, h0⟩, ⟨F, h1⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp only [h0, h1, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left'] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  subst_vars
  exists _, _, f

def S := env_types.choose
def T := env_types.choose_spec.choose
noncomputable def f : S → T := env_types.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("pure", e.types[0]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 T⟩ :=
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

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The input is copied by
a `fork2`, and each copy goes through its own `pure f`.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("fork2", e.max_type+1), ⟨_, fork2 S⟩)
   , (("pure", e.max_type+2), ⟨_, pure f⟩)
   , (("pure", e.max_type+3), ⟨_, pure f⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("fork2", e.max_type+1) = some ⟨_, fork2 S⟩
    ∧ ε_rhs.find? ("pure", e.max_type+2) = some ⟨_, pure f⟩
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
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal S T f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal S T f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal S T f ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement -/

/--
In the rhs, the values not yet emitted on output `k` are the results waiting in `pure{k}` followed by the images under
`f` of the inputs waiting in the `k`-th list of the `fork2`.  In the lhs, they are the `k`-th list of the `fork2`
followed by the results in the `pure`, which are common to both outputs.  The lhs only moves a result from the `pure`
into the `fork2` (`pure_step`) when an output needs it.
-/
def φ (i : rhsType) (s : lhsType) : Prop :=
  s.2.1 ++ s.1 = i.2.1 ++ i.1.1.map f ∧ s.2.2 ++ s.1 = i.2.2 ++ i.1.2.map f

/-- The lhs `pure` can send the head of its queue to both lists of the `fork2`. -/
theorem pure_step {x p f1 f2} :
    existSR lhsEvaled.internals (x :: p, (f1, f2)) (p, (f1 ++ [x], f2 ++ [x])) := by
  refine .step _ _ _ _ (List.mem_cons_self ..) ?_ (.done _)
  dsimp [lhsEvaled, Module.liftL, Module.liftR]
  simp

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨⟨c1, c2⟩, q1, q2⟩ ⟨p, f1, f2⟩ ⟨h1, h2⟩
  constructor
  · intro ident ⟨⟨c1', c2'⟩, q1', q2'⟩ v h
    obtain rfl : ⟨.top, "i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
    refine ⟨(p.concat (f v), f1, f2), _, ⟨rfl, rfl⟩, .done _, ?_⟩
    simp at h
    grind [φ]
  · intro ident ⟨⟨c1', c2'⟩, q1', q2'⟩ v h
    obtain rfl | rfl : ⟨.top, "o1"⟩ = ident ∨ ⟨.top, "o2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp at h
      casesm* _ ∧ _; subst_vars
      rcases f1 with _ | ⟨x, f1⟩
      · rcases p with _ | ⟨x, p⟩
        · simp at h1
        · simp at h1; casesm* _ ∧ _; subst_vars
          refine ⟨_, (_, [], _), pure_step, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
          grind [φ]
      · simp at h1; casesm* _ ∧ _; subst_vars
        refine ⟨_, (_, _, _), .done _, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
    · dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp at h
      casesm* _ ∧ _; subst_vars
      rcases f2 with _ | ⟨x, f2⟩
      · rcases p with _ | ⟨x, p⟩
        · simp at h2
        · simp at h2; casesm* _ ∧ _; subst_vars
          refine ⟨_, (_, _, []), pure_step, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
          grind [φ]
      · simp at h2; casesm* _ ∧ _; subst_vars
        refine ⟨_, (_, _, _), .done _, ⟨⟨rfl, rfl⟩, rfl⟩, ?_⟩
        grind [φ]
  · intro rule ⟨⟨c1', c2'⟩, q1', q2'⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule
    rcases hrule with rfl | rfl
    all_goals
      simp at h
      refine ⟨_, .done _, ?_⟩
      grind [φ]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨([], [], []), ?_, ?_⟩ <;> simp_all [φ, rhsEvaled, lhsEvaled]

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
info: 'Graphiti.ForkPure.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.ForkPure
