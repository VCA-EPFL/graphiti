/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.BranchMuxToPure

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.BranchMuxToPure

open StringModule

section Proof

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

/--
The well-formedness of the environment fixes which component each lhs node is, and the well-typedness of the lhs forces
their data types to agree: the `fork2` carries the `Bool` condition, the `branch` carries values of some type `T`, and
both `pure` nodes map `T` to the data type `T'` of the `mux`.
-/
theorem env_types : ∃ (T T' : Type) (f1 f2 : T → T'),
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T'⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("pure", e.types[3]) = some ⟨_, pure f1⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure f2⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨B, h0⟩, ⟨M, h1⟩, ⟨F, h2⟩, ⟨⟨A1, B1, g1⟩, h3⟩, ⟨⟨A2, B2, g2⟩, h4⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, h2, h3, h4, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left', AssocList.find?_eraseAll_neq] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  casesm* _ ∧ _; subst_vars
  exists _, _, g1, g2

def T := env_types.choose
def T' := env_types.choose_spec.choose
noncomputable def f1 : T → T' := env_types.choose_spec.choose_spec.choose
noncomputable def f2 : T → T' := env_types.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("branch", e.types[0]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T'⟩
    ∧ e.ε.find? ("fork2", e.types[2]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("pure", e.types[3]) = some ⟨_, pure f1⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure f2⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec

seal T T' f1 f2 in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T T' f1 f2 in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T T' f1 f2 in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side

The rhs uses fresh types above `e.max_type`, so its environment `ε_rhs` is independent of `e.ε`.  The rhs `join` pairs
each condition with its value, and the rhs `pure` applies the function of the path that the condition selects.
-/

/-- The function of the rhs `pure` node: `f1` on the `true` path and `f2` on the `false` path. -/
noncomputable def g : Bool × T → T' := fun x => if x.1 then f1 x.2 else f2 x.2

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join Bool T⟩)
   , (("pure", e.max_type+2), ⟨_, pure g⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("join", e.max_type+1) = some ⟨_, join Bool T⟩
    ∧ ε_rhs.find? ("pure", e.max_type+2) = some ⟨_, pure g⟩ := by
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

seal T T' f1 f2 g ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T T' f1 f2 g ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left, exists_eq_left']
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T T' f1 f2 g ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T T' f1 f2 g ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.max_type), ε_rhs.toEnv ]

seal T T' f1 f2 g ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Refinement -/

/--
The lhs state in which every condition/value pair that the rhs `join` has paired up has fully gone through the lhs and
waits in the `mux`, while the unpaired conditions `cs` and values `vs` still wait in the `fork` and the `branch`.
-/
noncomputable def canon (cs : List Bool) (vs : List T) (qs : List (Bool × T)) : lhsType :=
  ( (vs, [])
  , ((qs.filter (·.1)).map (f1 ·.2), (qs.filter (!·.1)).map (f2 ·.2), qs.map (·.1))
  , (cs, cs), [], [])

/-- The rhs `pure` holds the outputs `qs.map g` of the paired inputs `qs`. -/
def φ (i : rhsType) (s : lhsType) : Prop :=
  ∃ qs, i.2 = qs.map g ∧ s = canon i.1.1 i.1.2 qs

local macro "lhs_step " k:num : tactic => `(tactic| (
  apply existSR.step _ ((_, _), (_, _, _), (_, _), _, _)
  · (iterate $k apply List.mem_cons_of_mem); apply List.mem_cons_self
  · dsimp [Module.liftR, Module.liftL]
    and_intros <;> try (intro; contradiction)
    intro
    apply Exists.intro ((_, _), (_, _, _), (_, _), _, _)
    apply Exists.intro _
    dsimp
    and_intros <;> first | rfl | (apply Exists.intro; trivial)))

/-- A paired condition and value can be pushed through the lhs into the `mux`. -/
theorem flush {c x cs vs qs} :
    existSR lhsEvaled.internals (canon (c :: cs) (x :: vs) qs) (canon cs vs (qs ++ [(c, x)])) := by
  cases c <;> dsimp [canon, lhsEvaled]
  · lhs_step 5; lhs_step 4; lhs_step 1; lhs_step 0
    simp
    apply existSR.done
  · lhs_step 5; lhs_step 4; lhs_step 3; lhs_step 2
    simp
    apply existSR.done

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨⟨cs, vs⟩, ps⟩ _ ⟨qs, rfl, rfl⟩
  constructor
  · intro ident ⟨⟨cs', vs'⟩, ps'⟩ v h
    obtain rfl | rfl : ⟨.top, "i1"⟩ = ident ∨ ⟨.top, "i2"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨_, _, ?_, .done _, qs, rfl, rfl⟩
      dsimp [canon, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR]
      and_intros <;> rfl
  · intro ident ⟨⟨cs', vs'⟩, ps'⟩ v h
    obtain rfl : ⟨.top, "o1"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    dsimp [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h
    obtain ⟨h, ⟨⟩⟩ := h
    obtain _ | ⟨⟨c, x⟩, qs⟩ := qs <;> simp at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨_, _, .done _, ?_, qs, rfl, rfl⟩
    cases c <;> dsimp [canon, lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR]
    all_goals
      simp [g]
      rfl
  · intro rule ⟨⟨cs', vs'⟩, ps'⟩ hrule h
    dsimp [rhsEvaled, Module.liftL, Module.liftR] at hrule
    simp at hrule; subst rule
    simp at h
    obtain ⟨_, _, _, ⟨x, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩ | ⟨x, ⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl, rfl⟩⟩ := h
    all_goals
      refine ⟨_, flush, _, ?_, rfl⟩
      simp

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  rintro ⟨⟨_, _⟩, _⟩ h
  refine ⟨canon [] [] [], ?_, [], ?_⟩ <;> simp_all [canon, rhsEvaled, lhsEvaled]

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
info: 'Graphiti.BranchMuxToPure.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.BranchMuxToPure
