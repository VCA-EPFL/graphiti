/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.QueueAbsorption

/-!
# Soundness proofs for queue-absorption rewrites (`mux` and `join`)

Proves that absorbing a `queue` on either data input of a `mux` or `join` is a refinement, parameterized by `Side`.
The individual `*RewriteCorrect` modules instantiate `verified_rewrite` for `.left` and `.right`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.QueueAbsorption

open StringModule

local instance : BEq (String × Nat) := instBEqOfDecidableEq

theorem ε_rhs_independent_singleton {n : Nat} {lhs : Vector Nat n → ExprLow String (String × Nat)}
    [e : Environment Env.well_formed lhs] {tag : String} {m : TModule1 String} :
    e.ε.toEnv.independent (FinEnv.toEnv [((tag, e.max_type + 1), m)].toAssocList) := by
  intro k _ hfind
  have := FinEnv.max_typeD_none (n := k) e.h_wf.max_is_max
  simp
  grind [FinEnv.toEnv]

/-! ### Mux + Queue -/

namespace MuxQueue

section Proof

theorem lhsLower_locally_wf {side types} : (lhsLower side types).locally_wf := by
  cases side <;> rfl

/-- Shared proof that a `mux` refines `queue → mux` on either data port (`i_2` or `i_3`). -/
theorem refines_mux_queue {T S1 S2 S3 : Type} {lhs : StringModule (List T × (List S1 × List S2 × List S3))}
    {rhs' : StringModule (List S1 × List S2 × List S3)}
    (hmatch : MatchInterface rhs' lhs)
    (hinit_lhs : lhs.init_state ([], ([], [], [])))
    (hinit_rhs : ∀ i, rhs'.init_state i → i = ([], [], []))
    (hin_keys : ∀ ident s s' v, (rhs'.inputs.getIO ident).2 s v s' →
      ⟨.top, "i_3"⟩ = ident ∨ ⟨.top, "i_2"⟩ = ident ∨ ⟨.top, "i_1"⟩ = ident)
    (hout_keys : ∀ ident s s' v, (rhs'.outputs.getIO ident).2 s v s' → ⟨.top, "o_out"⟩ = ident)
    (hint_rhs : ∀ r, r ∉ rhs'.internals)
    (hin_step : ∀ (ident : InternalPort String) (r1 r2 r3 r1' r2' r3' : _) (v : (rhs'.inputs.getIO ident).1),
      ident ∈ [⟨.top, "i_3"⟩, ⟨.top, "i_2"⟩, ⟨.top, "i_1"⟩] →
      (rhs'.inputs.getIO ident).2 (r1, r2, r3) v (r1', r2', r3') →
      ∃ mid, (lhs.inputs.getIO ident).2 ([], (r1, r2, r3)) ((hmatch.input_types ident).mp v) mid ∧
        existSR lhs.internals mid ([], (r1', r2', r3')))
    (hout_step : ∀ (r1 r2 r3 r1' r2' r3' : _) (v : (rhs'.outputs.getIO ⟨.top, "o_out"⟩).1),
      (rhs'.outputs.getIO ⟨.top, "o_out"⟩).2 (r1, r2, r3) v (r1', r2', r3') →
      (lhs.outputs.getIO ⟨.top, "o_out"⟩).2 ([], (r1, r2, r3)) ((hmatch.output_types ⟨.top, "o_out"⟩).mp v)
        ([], (r1', r2', r3'))) :
    rhs' ⊑ lhs := by
  refine ⟨hmatch, fun i s => s = ([], i), ?_, ?_⟩
  · intro ⟨r1, r2, r3⟩ s hφ
    subst hφ
    constructor
    · intro ident ⟨r1', r2', r3'⟩ v h
      have hmem : ident ∈ [⟨.top, "i_3"⟩, ⟨.top, "i_2"⟩, ⟨.top, "i_1"⟩] := by
        have := hin_keys ident _ _ v h; grind
      obtain ⟨mid, h1, h2⟩ := hin_step ident r1 r2 r3 r1' r2' r3' v hmem h
      grind
    · intro ident ⟨r1', r2', r3'⟩ v h
      obtain rfl := hout_keys ident _ _ v h
      have := hout_step r1 r2 r3 r1' r2' r3' v h
      grind [existSR.done]
    · grind
  · intro i hi; rw [hinit_rhs i hi]; refine ⟨_, hinit_lhs, rfl⟩

-- Shared rhs environment and evaluation for both `MuxQueueLeft` and `MuxQueueRight`.
section SharedRhs

variable {side : Side} [e : Environment Env.well_formed (lhsLower side)]

theorem env_types : ∃ (T : Type),
    e.ε.find? ("queue", e.types[0]) = some ⟨_, queue T⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux T⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  with_reducible have hwt := e.h_lhs_wt
  cases side
  all_goals
    dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
      reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
    obtain ⟨⟨T, h0⟩, ⟨T', h1⟩⟩ := hwf
    dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
      reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
    simp (disch := decide) only [h0, h1, Option.map_some, Option.bind_some,
      Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
    simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
    subst_vars
    exists T'

def T := (env_types (side := side)).choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("queue", e.types[0]) = some ⟨_, queue (T (side := side))⟩
    ∧ e.ε.find? ("mux", e.types[1]) = some ⟨_, mux (T (side := side))⟩ :=
  (env_types (side := side)).choose_spec

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("mux", e.max_type+1), ⟨_, mux (T (side := side))⟩) ].toAssocList)

@[drenv] theorem ε_rhs_find :
    (ε_rhs (side := side)).find? ("mux", e.max_type+1) = some ⟨_, mux (T (side := side))⟩ := by
  simp [ε_rhs]

theorem ε_rhs_wf : (ε_rhs (side := side)).toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]
  grind

theorem ε_rhs_independent : e.ε.toEnv.independent (ε_rhs (side := side)).toEnv :=
  ε_rhs_independent_singleton

seal T ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed (ε_rhs (side := side)).toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed (ε_rhs (side := side)).toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]

seal T ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), (ε_rhs (side := side)).toEnv ]

seal T ε_rhs in
noncomputable def_module rhsEvaled : StringModule (rhsType (side := side)) :=
  [e| (rhsLower e.max_type), (ε_rhs (side := side)).toEnv ]

seal T ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled (side := side)⟩ : TModule1 String) =
      ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs (side := side)).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

end SharedRhs

section LeftProof

variable [e : Environment Env.well_formed (lhsLower .left)]

seal T in
@[reducible] def_module lhsTypeLeft : Type :=
  [T| (lhsLower .left e.types), e.ε.find? ]

seal T in
noncomputable def_module lhsEvaledLeft : StringModule lhsTypeLeft :=
  [e| (lhsLower .left e.types), e.ε.find? ]

seal T in
theorem lhs_evaled_eq_left :
    (⟨_, lhsEvaledLeft⟩ : TModule1 String) = ⟨_, [e| (lhsLower .left e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

theorem refines_left : rhsEvaled (side := .left) ⊑ lhsEvaledLeft := by
  have hm : MatchInterface (rhsEvaled (side := .left)) lhsEvaledLeft := by
    unfold rhsEvaled lhsEvaledLeft; solve_match_interface
  refine refines_mux_queue (lhs := lhsEvaledLeft) hm (by simp [lhsEvaledLeft]) (by simp [rhsEvaled])
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ h => by simp [rhsEvaled] at h) ?_ ?_
  · intro ident r1 r2 r3 r1' r2' r3' v hmem h
    rcases (by simpa using hmem : ident = ⟨.top, "i_3"⟩ ∨ ident = ⟨.top, "i_2"⟩ ∨ ident = ⟨.top, "i_1"⟩) with rfl | rfl | rfl
    all_goals
      dsimp [rhsEvaled, lhsEvaledLeft, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
    · refine ⟨_, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, .done _⟩
    · refine ⟨([v], _), ⟨rfl, rfl⟩, existSR_single_step' _ _ _ (by simp)⟩
    · refine ⟨_, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, .done _⟩
  · intro r1 r2 r3 r1' r2' r3' v h
    dsimp [rhsEvaled, lhsEvaledLeft, PortMap.getIO, reduceAssocListfind?, Module.liftR] at h ⊢
    obtain ⟨b, rfl, h⟩ := h
    refine ⟨⟨b, rfl, h⟩, rfl⟩

end LeftProof

section RightProof

variable [e : Environment Env.well_formed (lhsLower .right)]

seal T in
@[reducible] def_module lhsTypeRight : Type :=
  [T| (lhsLower .right e.types), e.ε.find? ]

seal T in
noncomputable def_module lhsEvaledRight : StringModule lhsTypeRight :=
  [e| (lhsLower .right e.types), e.ε.find? ]

seal T in
theorem lhs_evaled_eq_right :
    (⟨_, lhsEvaledRight⟩ : TModule1 String) = ⟨_, [e| (lhsLower .right e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

theorem refines_right : rhsEvaled (side := .right) ⊑ lhsEvaledRight := by
  have hm : MatchInterface (rhsEvaled (side := .right)) lhsEvaledRight := by
    unfold rhsEvaled lhsEvaledRight; solve_match_interface
  refine refines_mux_queue (lhs := lhsEvaledRight) hm (by simp [lhsEvaledRight]) (by simp [rhsEvaled])
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ h => by simp [rhsEvaled] at h) ?_ ?_
  · intro ident r1 r2 r3 r1' r2' r3' v hmem h
    rcases (by simpa using hmem : ident = ⟨.top, "i_3"⟩ ∨ ident = ⟨.top, "i_2"⟩ ∨ ident = ⟨.top, "i_1"⟩) with rfl | rfl | rfl
    all_goals
      dsimp [rhsEvaled, lhsEvaledRight, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨rfl, rfl, rfl⟩ := h
    · refine ⟨([v], _), ⟨rfl, rfl⟩, existSR_single_step' _ _ _ (by simp)⟩
    · refine ⟨_, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, .done _⟩
    · refine ⟨_, ⟨⟨rfl, rfl, rfl⟩, rfl⟩, .done _⟩
  · intro r1 r2 r3 r1' r2' r3' v h
    dsimp [rhsEvaled, lhsEvaledRight, PortMap.getIO, reduceAssocListfind?, Module.liftR] at h ⊢
    obtain ⟨b, rfl, h⟩ := h
    refine ⟨⟨b, rfl, h⟩, rfl⟩

end RightProof

noncomputable def verified_rewrite (side : Side) [e : Environment Env.well_formed (lhsLower side)] :
    VerifiedRewrite Env.well_formed (rewrite side).pattern
      ((rewrite side).rewrite (e.types.map ("", ·)) ("", e.max_type)) e.ε where
  ε_ext := ε_rhs (side := side)
  ε_ext_wf := ε_rhs_wf (side := side)
  ε_compatible := FinEnv.independent_subset_of_union (ε_rhs_independent (side := side))
  rhs_wf := rhs_wf (side := side)
  rhs_wt := rhs_wt (side := side)
  lhs_locally_wf := by dsimp [rewrite]; apply lhsLower_locally_wf
  refinement := by
    intros
    cases side
    · apply Module.refines_eq_relax (rhs_evaled_eq (side := .left)).symm _ refines_left
      dsimp only [rewrite]; rw [Vector.map_map]; dsimp; rw [Vector.map_id]
      apply lhs_evaled_eq_left.symm
    · apply Module.refines_eq_relax (rhs_evaled_eq (side := .right)).symm _ refines_right
      dsimp only [rewrite]; rw [Vector.map_map]; dsimp; rw [Vector.map_id]
      apply lhs_evaled_eq_right.symm

end Proof

end MuxQueue

/-! ### Join + Queue -/

namespace JoinQueue

section Proof

theorem lhsLower_locally_wf {side types} : (lhsLower side types).locally_wf := by
  cases side <;> rfl

/-- Shared proof that a `join` refines `queue → join` on either input port (`i_1` or `i_2`). -/
theorem refines_join_queue {T1 T2 Q : Type} {lhs : StringModule (List Q × (List T1 × List T2))}
    {rhs' : StringModule (List T1 × List T2)}
    (hmatch : MatchInterface rhs' lhs)
    (hinit_lhs : lhs.init_state ([], ([], [])))
    (hinit_rhs : ∀ i, rhs'.init_state i → i = ([], []))
    (hin_keys : ∀ ident s s' v, (rhs'.inputs.getIO ident).2 s v s' →
      ⟨.top, "i_1"⟩ = ident ∨ ⟨.top, "i_2"⟩ = ident)
    (hout_keys : ∀ ident s s' v, (rhs'.outputs.getIO ident).2 s v s' → ⟨.top, "o_out"⟩ = ident)
    (hint_rhs : ∀ r, r ∉ rhs'.internals)
    (hin_step : ∀ (ident : InternalPort String) (r1 r2 r1' r2' : _) (v : (rhs'.inputs.getIO ident).1),
      ident = ⟨.top, "i_1"⟩ ∨ ident = ⟨.top, "i_2"⟩ →
      (rhs'.inputs.getIO ident).2 (r1, r2) v (r1', r2') →
      ∃ mid, (lhs.inputs.getIO ident).2 ([], (r1, r2)) ((hmatch.input_types ident).mp v) mid ∧
        existSR lhs.internals mid ([], (r1', r2')))
    (hout_step : ∀ (r1 r2 r1' r2' : _) (v : (rhs'.outputs.getIO ⟨.top, "o_out"⟩).1),
      (rhs'.outputs.getIO ⟨.top, "o_out"⟩).2 (r1, r2) v (r1', r2') →
      (lhs.outputs.getIO ⟨.top, "o_out"⟩).2 ([], (r1, r2)) ((hmatch.output_types ⟨.top, "o_out"⟩).mp v)
        ([], (r1', r2'))) :
    rhs' ⊑ lhs := by
  refine ⟨hmatch, fun i s => s = ([], i), ?_, ?_⟩
  · intro ⟨r1, r2⟩ s hφ
    subst hφ
    constructor
    · intro ident ⟨r1', r2'⟩ v h
      have hmem := hin_keys ident _ _ v h
      obtain ⟨mid, h1, h2⟩ := hin_step ident r1 r2 r1' r2' v (by grind) h
      grind
    · intro ident ⟨r1', r2'⟩ v h
      obtain rfl := hout_keys ident _ _ v h
      have := hout_step r1 r2 r1' r2' v h
      grind [existSR.done]
    · grind
  · intro i hi; rw [hinit_rhs i hi]; refine ⟨_, hinit_lhs, rfl⟩

section SharedRhs

variable {side : Side} [e : Environment Env.well_formed (lhsLower side)]

def queueTy : Side → Type → Type → Type
  | .left, T1, _ => T1
  | .right, _, T2 => T2

theorem env_types : ∃ (T1 T2 : Type),
    e.ε.find? ("queue", e.types[0]) = some ⟨_, queue (queueTy side T1 T2)⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join T1 T2⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  with_reducible have hwt := e.h_lhs_wt
  cases side
  all_goals
    dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
      reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
    obtain ⟨⟨T, h0⟩, ⟨⟨T1, T2⟩, h1⟩⟩ := hwf
    dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
      reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
    simp (disch := decide) only [h0, h1, Option.map_some, Option.bind_some,
      Option.some.injEq, exists_and_left, exists_eq_left'] at hwt
    simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
    subst_vars
    exists T1, T2

def T1 := (env_types (side := side)).choose
def T2 := (env_types (side := side)).choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("queue", e.types[0]) = some ⟨_, queue (queueTy side (T1 (side := side)) (T2 (side := side)))⟩
    ∧ e.ε.find? ("join", e.types[1]) = some ⟨_, join (T1 (side := side)) (T2 (side := side))⟩ :=
  (env_types (side := side)).choose_spec.choose_spec

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("join", e.max_type+1), ⟨_, join (T1 (side := side)) (T2 (side := side))⟩) ].toAssocList)

@[drenv] theorem ε_rhs_find :
    (ε_rhs (side := side)).find? ("join", e.max_type+1) =
      some ⟨_, join (T1 (side := side)) (T2 (side := side))⟩ := by
  simp [ε_rhs]

theorem ε_rhs_wf : (ε_rhs (side := side)).toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]
  grind

theorem ε_rhs_independent : e.ε.toEnv.independent (ε_rhs (side := side)).toEnv :=
  ε_rhs_independent_singleton

seal T1 T2 ε_rhs in
theorem rhs_wf : (rhsLower e.max_type).well_formed (ε_rhs (side := side)).toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList]
  decide

seal T1 T2 ε_rhs in
theorem rhs_wt : (rhsLower e.max_type).well_typed (ε_rhs (side := side)).toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]

seal T1 T2 ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.max_type), (ε_rhs (side := side)).toEnv ]

seal T1 T2 ε_rhs in
noncomputable def_module rhsEvaled : StringModule (rhsType (side := side)) :=
  [e| (rhsLower e.max_type), (ε_rhs (side := side)).toEnv ]

seal T1 T2 ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled (side := side)⟩ : TModule1 String) =
      ⟨_, [e| (rhsLower e.max_type), (e.ε ++ ε_rhs (side := side)).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    (FinEnv.independent_subset_of_union ε_rhs_independent) (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

end SharedRhs

section LeftProof

variable [e : Environment Env.well_formed (lhsLower .left)]

seal T1 T2 in
@[reducible] def_module lhsTypeLeft : Type :=
  [T| (lhsLower .left e.types), e.ε.find? ]

seal T1 T2 in
noncomputable def_module lhsEvaledLeft : StringModule lhsTypeLeft :=
  [e| (lhsLower .left e.types), e.ε.find? ]

seal T1 T2 in
theorem lhs_evaled_eq_left :
    (⟨_, lhsEvaledLeft⟩ : TModule1 String) = ⟨_, [e| (lhsLower .left e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

theorem refines_left : rhsEvaled (side := .left) ⊑ lhsEvaledLeft := by
  have hm : MatchInterface (rhsEvaled (side := .left)) lhsEvaledLeft := by
    unfold rhsEvaled lhsEvaledLeft; solve_match_interface
  refine refines_join_queue (lhs := lhsEvaledLeft) hm (by simp [lhsEvaledLeft]) (by simp [rhsEvaled])
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ h => by simp [rhsEvaled] at h) ?_ ?_
  · intro ident r1 r2 r1' r2' v hmem h
    rcases hmem with rfl | rfl
    all_goals
      dsimp [rhsEvaled, lhsEvaledLeft, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨rfl, rfl⟩ := h
    · refine ⟨([v], (r1, r2')), ⟨rfl, rfl⟩, existSR_single_step' _ _ _ ?_⟩
      dsimp [lhsEvaledLeft, queueTy]; refine ⟨_, List.mem_cons_self, ?_⟩; simp
    · refine ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, .done _⟩
  · intro r1 r2 r1' r2' v h
    dsimp [rhsEvaled, lhsEvaledLeft, PortMap.getIO, reduceAssocListfind?, Module.liftR] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨rfl, rfl⟩, rfl⟩

end LeftProof

section RightProof

variable [e : Environment Env.well_formed (lhsLower .right)]

seal T1 T2 in
@[reducible] def_module lhsTypeRight : Type :=
  [T| (lhsLower .right e.types), e.ε.find? ]

seal T1 T2 in
noncomputable def_module lhsEvaledRight : StringModule lhsTypeRight :=
  [e| (lhsLower .right e.types), e.ε.find? ]

seal T1 T2 in
theorem lhs_evaled_eq_right :
    (⟨_, lhsEvaledRight⟩ : TModule1 String) = ⟨_, [e| (lhsLower .right e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

theorem refines_right : rhsEvaled (side := .right) ⊑ lhsEvaledRight := by
  have hm : MatchInterface (rhsEvaled (side := .right)) lhsEvaledRight := by
    unfold rhsEvaled lhsEvaledRight; solve_match_interface
  refine refines_join_queue (lhs := lhsEvaledRight) hm (by simp [lhsEvaledRight]) (by simp [rhsEvaled])
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ _ _ _ h => by simpa [rhsEvaled] using PortMap.rule_contains h)
    (fun _ h => by simp [rhsEvaled] at h) ?_ ?_
  · intro ident r1 r2 r1' r2' v hmem h
    rcases hmem with rfl | rfl
    all_goals
      dsimp [rhsEvaled, lhsEvaledRight, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h ⊢
      obtain ⟨rfl, rfl⟩ := h
    · refine ⟨_, ⟨⟨rfl, rfl⟩, rfl⟩, .done _⟩
    · refine ⟨([v], (r1', r2)), ⟨rfl, rfl⟩, existSR_single_step' _ _ _ ?_⟩
      dsimp [lhsEvaledRight, queueTy]; refine ⟨_, List.mem_cons_self, ?_⟩; simp
  · intro r1 r2 r1' r2' v h
    dsimp [rhsEvaled, lhsEvaledRight, PortMap.getIO, reduceAssocListfind?, Module.liftR] at h ⊢
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨rfl, rfl⟩, rfl⟩

end RightProof

noncomputable def verified_rewrite (side : Side) [e : Environment Env.well_formed (lhsLower side)] :
    VerifiedRewrite Env.well_formed (rewrite side).pattern
      ((rewrite side).rewrite (e.types.map ("", ·)) ("", e.max_type)) e.ε where
  ε_ext := ε_rhs (side := side)
  ε_ext_wf := ε_rhs_wf (side := side)
  ε_compatible := FinEnv.independent_subset_of_union (ε_rhs_independent (side := side))
  rhs_wf := rhs_wf (side := side)
  rhs_wt := rhs_wt (side := side)
  lhs_locally_wf := by dsimp [rewrite]; apply lhsLower_locally_wf
  refinement := by
    intros
    cases side
    · apply Module.refines_eq_relax (rhs_evaled_eq (side := .left)).symm _ refines_left
      dsimp only [rewrite]; rw [Vector.map_map]; dsimp; rw [Vector.map_id]
      apply lhs_evaled_eq_left.symm
    · apply Module.refines_eq_relax (rhs_evaled_eq (side := .right)).symm _ refines_right
      dsimp only [rewrite]; rw [Vector.map_map]; dsimp; rw [Vector.map_id]
      apply lhs_evaled_eq_right.symm

end Proof

end JoinQueue

end Graphiti.QueueAbsorption
