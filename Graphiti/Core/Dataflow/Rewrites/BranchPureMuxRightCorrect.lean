/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.BranchPureMuxRight

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.BranchPureMuxRight

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes the nodes of the lhs to be a `branch`, a `mux` and a `fork2`.  The
well-typedness of the lhs then forces the fork to carry booleans (it feeds both conditions) and the branch and the mux
to carry the same data type `T` (the branch feeds the mux).
-/
theorem env_types : ∃ (T : Type),
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨B, h0⟩, ⟨M, h1⟩, ⟨F, h2⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, h2, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left', AssocList.find?_eraseAll_neq] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  casesm* _ ∧ _; subst_vars
  exists M

def T := env_types.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩ :=
  env_types.choose_spec

seal T in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The branch, mux and
fork are the same components as in the lhs, and the added `pure` node is the identity: the region between the branch and
the mux is empty.
-/

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("branch", e.max_type+1), ⟨_, branch T⟩)
   , (("mux", e.max_type+2), ⟨_, mux T⟩)
   , (("fork2", e.max_type+3), ⟨_, fork2 Bool⟩)
   , (("pure", e.max_type+4), ⟨_, pure (@id T)⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("branch", e.max_type+1) = some ⟨_, branch T⟩
    ∧ ε_rhs.find? ("mux", e.max_type+2) = some ⟨_, mux T⟩
    ∧ ε_rhs.find? ("fork2", e.max_type+3) = some ⟨_, fork2 Bool⟩
    ∧ ε_rhs.find? ("pure", e.max_type+4) = some ⟨_, pure (@id T)⟩ := by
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
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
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

The states are `(branch, (mux_true, mux_false, mux_cond), fork, pure)` on the rhs and
`(branch, (mux_true, mux_false, mux_cond), fork)` on the lhs.  The values in the rhs `pure` have already left the branch
on its false output but have not reached the mux yet, so in the lhs they are already queued on the false input of the
mux, behind the values that the rhs mux holds there.  Moving a value from the `pure` into the mux is therefore not
visible in the lhs.
-/

def φ (i : rhsType) (s : lhsType) : Prop :=
  s = (i.1, (i.2.1.1, i.2.1.2.1 ++ i.2.2.2, i.2.1.2.2), i.2.2.1)

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  intro ⟨⟨bv, bc⟩, ⟨mt, mf, mc⟩, ⟨fl, fr⟩, p⟩ s hφ
  dsimp [φ] at hφ; subst s
  constructor
  · intro ident ⟨⟨bv', bc'⟩, ⟨mt', mf', mc'⟩, ⟨fl', fr'⟩, p'⟩ v h
    obtain rfl | rfl | rfl : ⟨.top, "i2"⟩ = ident ∨ ⟨.top, "i3"⟩ = ident ∨ ⟨.top, "i1"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      refine ⟨_, _, ?_, .done _, rfl⟩
      simp_all; rfl
  · intro ident ⟨⟨bv', bc'⟩, ⟨mt', mf', mc'⟩, ⟨fl', fr'⟩, p'⟩ v h
    obtain rfl | rfl : ⟨.top, "o1"⟩ = ident ∨ ⟨.top, "o2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      simp at h
      casesm* _ ∧ _, _ ∨ _ <;> subst_vars <;> refine ⟨_, _, .done _, ?_, rfl⟩ <;> simp [*] <;> rfl
  · intro rule ⟨⟨bv', bc'⟩, ⟨mt', mf', mc'⟩, ⟨fl', fr'⟩, p'⟩ hrule h
    dsimp [rhsEvaled] at hrule
    simp only [List.mem_cons, List.map_nil, List.append_nil, List.not_mem_nil, or_false] at hrule
    rcases hrule with rfl | rfl | rfl | rfl
    all_goals
      dsimp [Module.liftL, Module.liftR] at h
      simp at h
    -- `pure` to `mux`: the lhs does not move.
    · casesm* ∃ _, _, _ ∧ _
      subst_vars
      refine ⟨_, .done _, ?_⟩
      simp [φ]
    -- The other connections are matched by the corresponding connection of the lhs.
    all_goals
      casesm* ∃ _, _, _ ∧ _, _ ∨ _ <;> subst_vars <;> refine ⟨_, existSR_single_step' _ _ _ ?_, rfl⟩ <;>
        dsimp [lhsEvaled, Module.liftL, Module.liftR] <;> simp [*]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨(([], []), ([], [], []), ([], [])), ?_, ?_⟩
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
info: 'Graphiti.BranchPureMuxRight.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.BranchPureMuxRight
