/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.CombineBranch

/-!
# `CombineBranch` is not a refinement

`CombineBranch.rewrite` cannot be given a `VerifiedRewrite`: under the semantics in `Component.lean`, its right-hand
side does not refine its left-hand side.  The rhs routes each output of the shared `branch` into a buffered `split`, so
a later `b1` token can leave on `b1_f_o` while an earlier one still waits for `b1_t_o`; the lhs `branch1` is a single
FIFO and cannot do that.  `not_refines_built` states this for exactly the modules of the `refinement` field.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CombineBranch

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

theorem env_types : ∃ (T1 T2 : Type),
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T1⟩
    ∧ e.ε.find? ("branch", e.types[1]) = some ⟨_, branch T2⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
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
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T1⟩
    ∧ e.ε.find? ("branch", e.types[1]) = some ⟨_, branch T2⟩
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

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join T1 T2⟩)
   , (("branch", e.max_type+2), ⟨_, branch (T1 × T2)⟩)
   , (("split", e.max_type+3), ⟨_, split T1 T2⟩)
   , (("split", e.max_type+4), ⟨_, split T1 T2⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join T1 T2⟩
    ∧ ε_rhs.find? ("branch", e.max_type+2) = some ⟨_, branch (T1 × T2)⟩
    ∧ ε_rhs.find? ("split", e.max_type+3) = some ⟨_, split T1 T2⟩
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
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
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

/-! ### Counterexample -/

/-- The conditions waiting for `branch1`, either still in `condFork` or already in `branch1`, in arrival order. -/
def conds1 (s : lhsType) : List Bool := s.1.2 ++ s.2.2.1

theorem existSR_conds1 {s s'} (h : existSR lhsEvaled.internals s s') : conds1 s' = conds1 s := by
  induction h with
  | done => rfl
  | step s m s' rule hrule hstep _ ih =>
    rw [ih]
    simp [lhsEvaled] at hrule
    rcases hrule with rfl | rfl <;> simp [Module.liftR, Module.liftL] at hstep <;> grind [conds1]

theorem input_b1_conds1 {s s' v} (h : (lhsEvaled.inputs.getIO ⟨.top, "b1_i"⟩).2 s v s') :
    conds1 s' = conds1 s := by
  dsimp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL] at h
  grind [conds1]

theorem input_b2_conds1 {s s' v} (h : (lhsEvaled.inputs.getIO ⟨.top, "b2_i"⟩).2 s v s') :
    conds1 s' = conds1 s := by
  dsimp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h
  grind [conds1]

theorem input_cond_conds1 {s s'} {v : Bool} (h : (lhsEvaled.inputs.getIO ⟨.top, "cond_i"⟩).2 s v s') :
    conds1 s' = conds1 s ++ [v] := by
  dsimp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h
  grind [conds1]

theorem output_b1_f_conds1 {s s' v l} (h : (lhsEvaled.outputs.getIO ⟨.top, "b1_f_o"⟩).2 s v s') :
    conds1 s ≠ true :: l := by
  dsimp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at h
  grind [conds1]

section Steps

variable {φ : rhsType → lhsType → Prop} [MatchInterface rhsEvaled lhsEvaled]
variable (href : rhsEvaled ⊑_{φ} lhsEvaled) {s s' : rhsType} {t : lhsType} (hφ : φ s t)
include href hφ

theorem step_b1 {v} (h : (rhsEvaled.inputs.getIO ⟨.top, "b1_i"⟩).2 s v s') :
    ∃ t', φ s' t' ∧ conds1 t' = conds1 t := by
  obtain ⟨_, t', hi, he, hφ'⟩ := (href _ _ hφ).inputs _ _ _ h
  exact ⟨t', hφ', by rw [existSR_conds1 he, input_b1_conds1 hi]⟩

theorem step_b2 {v} (h : (rhsEvaled.inputs.getIO ⟨.top, "b2_i"⟩).2 s v s') :
    ∃ t', φ s' t' ∧ conds1 t' = conds1 t := by
  obtain ⟨_, t', hi, he, hφ'⟩ := (href _ _ hφ).inputs _ _ _ h
  exact ⟨t', hφ', by rw [existSR_conds1 he, input_b2_conds1 hi]⟩

theorem step_cond {b : Bool} (h : (rhsEvaled.inputs.getIO ⟨.top, "cond_i"⟩).2 s b s') :
    ∃ t', φ s' t' ∧ conds1 t' = conds1 t ++ [b] := by
  obtain ⟨_, t', hi, he, hφ'⟩ := (href _ _ hφ).inputs _ _ _ h
  exact ⟨t', hφ', by rw [existSR_conds1 he, input_cond_conds1 hi]; rfl⟩

theorem step_internal {rule} (hr : rule ∈ rhsEvaled.internals) (h : rule s s') :
    ∃ t', φ s' t' ∧ conds1 t' = conds1 t := by
  obtain ⟨t', he, hφ'⟩ := (href _ _ hφ).internals _ _ hr h
  exact ⟨t', hφ', existSR_conds1 he⟩

theorem step_b1_f {v l} (h : (rhsEvaled.outputs.getIO ⟨.top, "b1_f_o"⟩).2 s v s') (hc : conds1 t = true :: l) :
    False := by
  obtain ⟨_, _, he, ho, -⟩ := (href _ _ hφ).outputs _ _ _ h
  exact output_b1_f_conds1 ho (by rw [existSR_conds1 he, hc])

end Steps

/-- Prove a concrete input or output step of `rhsEvaled`. -/
local macro "rhs_io" : tactic => `(tactic|
  (dsimp [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftR, Module.liftL]; simp))

/-- Select the `k`-th internal rule of `rhsEvaled`. -/
local macro "rhs_rule " k:num : tactic => `(tactic|
  (dsimp [rhsEvaled]; (iterate $k apply List.mem_cons_of_mem); apply List.mem_cons_self))

/-- Prove that the selected internal rule of `rhsEvaled` fires. -/
local macro "rhs_fire" : tactic => `(tactic| (simp [Module.liftR, Module.liftL]; and_intros <;> rfl))

/--
The rhs can emit a `b1` token on `b1_f_o` while an earlier `b1` token, routed to `b1_t_o`, still waits in `splitT`.  The
lhs `branch1` has no buffer after its outputs: its oldest condition is `true`, so it cannot emit anything on `b1_f_o`
before emitting the earlier token on `b1_t_o`.
-/
theorem not_refines (a : T1) (x : T2) : ¬ (rhsEvaled ⊑ lhsEvaled) := by
  rintro ⟨mm, φ, href, hinit⟩
  obtain ⟨t0, ht, hφ0⟩ := hinit (([], []), ([], []), ([], []), ([], [])) (by simp [rhsEvaled])
  have hc0 : conds1 t0 = [] := by simp_all [lhsEvaled, conds1]
  -- the first `b1`/`b2` tokens with condition `true` are joined and routed to `splitT`
  obtain ⟨t1, hφ1, hc1⟩ := step_b1 href hφ0 (s' := (([], []), ([a], []), ([], []), ([], []))) (v := a) (by rhs_io)
  obtain ⟨t2, hφ2, hc2⟩ := step_b2 href hφ1 (s' := (([], []), ([a], [x]), ([], []), ([], []))) (v := x) (by rhs_io)
  obtain ⟨t3, hφ3, hc3⟩ :=
    step_cond href hφ2 (s' := (([], [true]), ([a], [x]), ([], []), ([], []))) (b := true) (by rhs_io)
  obtain ⟨t4, hφ4, hc4⟩ :=
    step_internal href hφ3 (s' := (([(a, x)], [true]), ([], []), ([], []), ([], []))) (by rhs_rule 2) (by rhs_fire)
  obtain ⟨t5, hφ5, hc5⟩ :=
    step_internal href hφ4 (s' := (([], []), ([], []), ([a], [x]), ([], []))) (by rhs_rule 1) (by rhs_fire)
  -- the second `b1`/`b2` tokens with condition `false` are joined and routed to `splitF`
  obtain ⟨t6, hφ6, hc6⟩ := step_b1 href hφ5 (s' := (([], []), ([a], []), ([a], [x]), ([], []))) (v := a) (by rhs_io)
  obtain ⟨t7, hφ7, hc7⟩ := step_b2 href hφ6 (s' := (([], []), ([a], [x]), ([a], [x]), ([], []))) (v := x) (by rhs_io)
  obtain ⟨t8, hφ8, hc8⟩ :=
    step_cond href hφ7 (s' := (([], [false]), ([a], [x]), ([a], [x]), ([], []))) (b := false) (by rhs_io)
  obtain ⟨t9, hφ9, hc9⟩ :=
    step_internal href hφ8 (s' := (([(a, x)], [false]), ([], []), ([a], [x]), ([], []))) (by rhs_rule 2) (by rhs_fire)
  obtain ⟨t10, hφ10, hc10⟩ :=
    step_internal href hφ9 (s' := (([], []), ([], []), ([a], [x]), ([a], [x]))) (by rhs_rule 0) (by rhs_fire)
  -- the rhs now emits the second `b1` token on `b1_f_o`, which the lhs cannot do
  exact step_b1_f href hφ10 (s' := (([], []), ([], []), ([a], [x]), ([], [x]))) (v := a) (l := [false]) (by rhs_io)
    (by simp_all)

/-- The same counterexample, stated for the modules of the `refinement` field of `VerifiedRewrite` with `ε_ext := ε_rhs`. -/
theorem not_refines_built (a : T1) (x : T2) :
    ¬ ([e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ] ⊑ [e| (lhsLower e.types), e.ε.toEnv ]) :=
  fun h => not_refines a x (Module.refines_eq_relax rhs_evaled_eq lhs_evaled_eq h)

/--
info: 'Graphiti.CombineBranch.not_refines_built' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms not_refines_built

end Proof

end Graphiti.CombineBranch
