/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.CombineMux

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CombineMux

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the nodes of the lhs to be two muxes and a fork, and the well-typedness of
the lhs forces the fork to carry the `Bool` condition.  The muxes are determined by their data types `T1` and `T2`.
-/
theorem env_types : ∃ (T1 T2 : Type),
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux T1⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T2⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  obtain ⟨⟨T1, h0⟩, ⟨T2, h1⟩, ⟨F, h2⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, h2, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left', AssocList.find?_eraseAll_neq] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  casesm* _ ∧ _; subst_vars
  exists T1, T2

def T1 := env_types.choose
def T2 := env_types.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux T1⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T2⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩ :=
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

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  Both joins pair a
value of the first mux with a value of the second one, and a single mux on pairs selects between them.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join T1 T2⟩)
   , (("join", e.max_type+2), ⟨_, join T1 T2⟩)
   , (("mux", e.max_type+3), ⟨_, mux (T1 × T2)⟩)
   , (("split", e.max_type+4), ⟨_, split T1 T2⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join T1 T2⟩
    ∧ ε_rhs.find? ("join", e.max_type+2) = some ⟨_, join T1 T2⟩
    ∧ ε_rhs.find? ("mux", e.max_type+3) = some ⟨_, mux (T1 × T2)⟩
    ∧ ε_rhs.find? ("split", e.max_type+4) = some ⟨_, split T1 T2⟩ := by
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

/-! ### Refinement

The rhs `split` holds values that have already been selected by the rhs mux; in the lhs they are still waiting in their
mux, so `φ` remembers them together with the condition that selected them (`l1` and `l2`).  The lhs muxes therefore hold
the selected values first, then the pairs waiting in the rhs mux, then the values still waiting in the rhs joins.  The
conditions waiting in the rhs mux are still in both outputs of the lhs fork.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  ∃ (l1 : List (T1 × Bool)) (l2 : List (T2 × Bool)),
    i.2.2.2 = (l1.map Prod.fst, l2.map Prod.fst)
    ∧ s = (((l1.filter (·.2)).map Prod.fst ++ i.1.1.map Prod.fst ++ i.2.2.1.1,
            (l1.filter (!·.2)).map Prod.fst ++ i.1.2.1.map Prod.fst ++ i.2.1.1,
            l1.map Prod.snd),
           ((l2.filter (·.2)).map Prod.fst ++ i.1.1.map Prod.snd ++ i.2.2.1.2,
            (l2.filter (!·.2)).map Prod.fst ++ i.1.2.1.map Prod.snd ++ i.2.1.2,
            l2.map Prod.snd),
           (i.1.2.2, i.1.2.2))

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

/-- The lhs `fork` forwards a condition to both muxes. -/
theorem lhs_fork_flush {t1 f1 c1 t2 f2 c2 c k1 k2} :
    existSR lhsEvaled.internals ((t1, f1, c1), (t2, f2, c2), (c :: k1, c :: k2))
      ((t1, f1, c1 ++ [c]), (t2, f2, c2 ++ [c]), (k1, k2)) := by
  refine .step _ ((t1, f1, c1), (t2, f2, c2 ++ [c]), (c :: k1, k2)) _ _ List.mem_cons_self ?_
    (.step _ _ _ _ (List.mem_cons_of_mem _ List.mem_cons_self) ?_ (.done _))
  all_goals dsimp [Module.liftL, Module.liftR]; cases c <;> simp

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨⟨mt, mf, mc⟩, ⟨jt1, jt2⟩, ⟨jf1, jf2⟩, ⟨s1, s2⟩⟩ _ ⟨l1, l2, ⟨⟩, rfl⟩
  constructor
  · intro ident ⟨⟨mt', mf', mc'⟩, ⟨jt1', jt2'⟩, ⟨jf1', jf2'⟩, ⟨s1', s2'⟩⟩ v h
    obtain rfl | rfl | rfl | rfl | rfl : ⟨.top, "cond_i"⟩ = ident ∨ ⟨.top, "b1_t_i"⟩ = ident
        ∨ ⟨.top, "b2_t_i"⟩ = ident ∨ ⟨.top, "b1_f_i"⟩ = ident ∨ ⟨.top, "b2_f_i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp at h; casesm* _ ∧ _; subst_vars
      refine ⟨_, _, ?_, .done _, l1, l2, ?_, rfl⟩
      all_goals simp <;> rfl
  · intro ident ⟨⟨mt', mf', mc'⟩, ⟨jt1', jt2'⟩, ⟨jf1', jf2'⟩, ⟨s1', s2'⟩⟩ v h
    obtain rfl | rfl : ⟨.top, "b1_o"⟩ = ident ∨ ⟨.top, "b2_o"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp [List.map_eq_cons_iff] at h
      casesm* _ ∧ _, ∃ _, _
      subst_vars
    · obtain ⟨l, rfl, rfl, rfl⟩ | ⟨l, rfl, rfl, rfl⟩ := ‹_ ∨ _›
      all_goals refine ⟨_, _, .done _, ?_, l, l2, ?_, rfl⟩ <;> simp; rfl
    · obtain ⟨l, rfl, rfl, rfl⟩ | ⟨l, rfl, rfl, rfl⟩ := ‹_ ∨ _›
      all_goals refine ⟨_, _, .done _, ?_, l1, l, ?_, rfl⟩ <;> simp; rfl
  · intro rule ⟨⟨mt', mf', mc'⟩, ⟨jt1', jt2'⟩, ⟨jf1', jf2'⟩, ⟨s1', s2'⟩⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule
    obtain rfl | rfl | rfl := hrule
    all_goals
      simp at h
      obtain ⟨a, b, h⟩ := h
      casesm* _ ∧ _; subst_vars
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ := ‹_ ∨ _›
      · refine ⟨_, lhs_fork_flush, l1 ++ [(a, false)], l2 ++ [(b, false)], ?_, ?_⟩ <;> simp
      · refine ⟨_, lhs_fork_flush, l1 ++ [(a, true)], l2 ++ [(b, true)], ?_, ?_⟩ <;> simp
    all_goals refine ⟨_, .done _, l1, l2, ?_, ?_⟩ <;> simp

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨(([], [], []), ([], [], []), ([], [])), by simp [lhsEvaled], [], [], ?_⟩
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
info: 'Graphiti.CombineMux.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.CombineMux
