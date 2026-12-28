/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.TaggedLoop
public import Graphiti.Core.Dataflow.Rewrites.WhileLoopRewrite

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.WhileLoopRewrite

open StringModule TaggedLoop

/-! ### The rhs steps

This part only depends on the functions `f` and `g` of the nodes `cond` and `body`.
-/

section Generic

variable {α β : Type} (f : α → β × Bool) (g : β → α)

/--
The state of the rhs, listing the nodes `branch`, `cond_split`, `cond`, `body`, `merge`, `tagger`, `split_tag`,
`join_tag`, `split_tag_body` and `join_tag_body`.
-/
abbrev RState (α β : Type) :=
  (List (Nat × β) × List Bool) × (List β × List Bool) × List (β × Bool) × List α × List (Nat × α) ×
    (List Nat × AssocList Nat β × List α) × (List Nat × List α) × (List Nat × List β) × (List Nat × List β) ×
    (List Nat × List α)

@[simp, reducible] def RState.tgO (s : RState α β) : List Nat := s.2.2.2.2.2.1.1
@[simp, reducible] def RState.tgM (s : RState α β) : AssocList Nat β := s.2.2.2.2.2.1.2.1
@[simp, reducible] def RState.tgV (s : RState α β) : List α := s.2.2.2.2.2.1.2.2

/--
The internal steps of the rhs, one per connection.  The `branch` sends the oldest value whose condition is `false` to
the tagger (`exit`) and the oldest value whose condition is `true` to `split_tag_body` (`loop`).
-/
inductive RStep : RState α β → RState α β → Prop where
  | exit {brD brB brD' brB' cs cd bd mg tgO tgM tgV st jt sb jb} {p : Nat × β} :
      NatModule.branchPop false brD brB = some (p, brD', brB') → p.1 ∈ tgO → tgM.find? p.1 = none →
      RStep ((brD, brB), cs, cd, bd, mg, (tgO, tgM, tgV), st, jt, sb, jb)
        ((brD', brB'), cs, cd, bd, mg, (tgO, tgM.cons p.1 p.2, tgV), st, jt, sb, jb)
  | jb_out {br cs cd bd mg tg st jt sb jbT jbV} {p : Nat × α} :
      RStep (br, cs, cd, bd, mg, tg, st, jt, sb, (p.1 :: jbT, p.2 :: jbV))
        (br, cs, cd, bd, p :: mg, tg, st, jt, sb, (jbT, jbV))
  | bd_out {br cs cd bd mg tg st jt sb jbT jbV x} :
      RStep (br, cs, cd, x :: bd, mg, tg, st, jt, sb, (jbT, jbV))
        (br, cs, cd, bd, mg, tg, st, jt, sb, (jbT, jbV.concat x))
  | sb_tag {br cs cd bd mg tg st jt sbT sbV jbT jbV t} :
      RStep (br, cs, cd, bd, mg, tg, st, jt, (t :: sbT, sbV), (jbT, jbV))
        (br, cs, cd, bd, mg, tg, st, jt, (sbT, sbV), (jbT.concat t, jbV))
  | sb_val {br cs cd bd mg tg st jt sbT sbV jb y} :
      RStep (br, cs, cd, bd, mg, tg, st, jt, (sbT, y :: sbV), jb)
        (br, cs, cd, bd.concat (g y), mg, tg, st, jt, (sbT, sbV), jb)
  | loop {brD brB brD' brB' cs cd bd mg tg st jt sbT sbV jb} {p : Nat × β} :
      NatModule.branchPop true brD brB = some (p, brD', brB') →
      RStep ((brD, brB), cs, cd, bd, mg, tg, st, jt, (sbT, sbV), jb)
        ((brD', brB'), cs, cd, bd, mg, tg, st, jt, (sbT.concat p.1, sbV.concat p.2), jb)
  | cs_cond {brD brB csV csB cd bd mg tg st jt sb jb b} :
      RStep ((brD, brB), (csV, b :: csB), cd, bd, mg, tg, st, jt, sb, jb)
        ((brD, brB.concat b), (csV, csB), cd, bd, mg, tg, st, jt, sb, jb)
  | jt_out {brD brB cs cd bd mg tg st jtT jtV sb jb} {p : Nat × β} :
      RStep ((brD, brB), cs, cd, bd, mg, tg, st, (p.1 :: jtT, p.2 :: jtV), sb, jb)
        ((brD.concat p, brB), cs, cd, bd, mg, tg, st, (jtT, jtV), sb, jb)
  | cs_val {br csV csB cd bd mg tg st jtT jtV sb jb y} :
      RStep (br, (y :: csV, csB), cd, bd, mg, tg, st, (jtT, jtV), sb, jb)
        (br, (csV, csB), cd, bd, mg, tg, st, (jtT, jtV.concat y), sb, jb)
  | st_tag {br cs cd bd mg tg stT stV jtT jtV sb jb t} :
      RStep (br, cs, cd, bd, mg, tg, (t :: stT, stV), (jtT, jtV), sb, jb)
        (br, cs, cd, bd, mg, tg, (stT, stV), (jtT.concat t, jtV), sb, jb)
  | cd_out {br csV csB cd bd mg tg st jt sb jb} {q : β × Bool} :
      RStep (br, (csV, csB), q :: cd, bd, mg, tg, st, jt, sb, jb)
        (br, (csV.concat q.1, csB.concat q.2), cd, bd, mg, tg, st, jt, sb, jb)
  | st_val {br cs cd bd mg tg stT stV jt sb jb x} :
      RStep (br, cs, cd, bd, mg, tg, (stT, x :: stV), jt, sb, jb)
        (br, cs, cd.concat (f x), bd, mg, tg, (stT, stV), jt, sb, jb)
  | mg_out {br cs cd bd mg tg stT stV jt sb jb} (i : Fin mg.length) :
      RStep (br, cs, cd, bd, mg, tg, (stT, stV), jt, sb, jb)
        (br, cs, cd, bd, mg.eraseIdx i, tg, (stT.concat mg[i].1, stV.concat mg[i].2), jt, sb, jb)
  | alloc {br cs cd bd mg tgO tgM tgV st jt sb jb} {p : Nat × α} :
      p.1 ∉ tgO → tgM.find? p.1 = none →
      RStep (br, cs, cd, bd, mg, (tgO, tgM, p.2 :: tgV), st, jt, sb, jb)
        (br, cs, cd, bd, p :: mg, (tgO.concat p.1, tgM, tgV), st, jt, sb, jb)

/--
The tagged values in the pipeline between `merge` and `branch`, oldest first, each with the condition that `f` returned
for it.  Tags, values and conditions are in separate queues; values that have not gone through `cond` yet are counted
with `f` applied.
-/
def pipeline : RState α β → List ((Nat × β) × Bool)
  | ((brD, brB), (csV, csB), cd, _, _, _, (stT, stV), (jtT, jtV), _, _) =>
    (brD ++ (jtT ++ stT).zip (jtV ++ csV ++ cd.map Prod.fst ++ stV.map (fun x => (f x).1))).zip
      (brB ++ csB ++ cd.map Prod.snd ++ stV.map (fun x => (f x).2))

/--
The tagged values in `merge`, followed by those on the way back from `branch` to `merge`.  Values that have not gone
through `body` yet are counted with `g` applied.
-/
def waiting : RState α β → List (Nat × α)
  | (_, _, _, bd, mg, _, _, _, (sbT, sbV), (jbT, jbV)) => mg ++ (jbT ++ sbT).zip (jbV ++ bd ++ sbV.map g)

variable {f g}

/-- The queues of tags, values and conditions that are zipped in `pipeline` and `waiting` have the same length. -/
def aligned : RState α β → Prop
  | ((brD, brB), (csV, csB), cd, bd, _, _, (stT, stV), (jtT, jtV), (sbT, sbV), (jbT, jbV)) =>
    jtT.length + stT.length = jtV.length + csV.length + cd.length + stV.length
    ∧ brD.length + jtT.length + stT.length = brB.length + csB.length + cd.length + stV.length
    ∧ jbT.length + sbT.length = jbV.length + bd.length + sbV.length

variable (f g) in
/-- The invariant of the rhs state `s` for the in-flight tags `ord`. -/
def rinv (ord : List (Nat × α)) (s : RState α β) : Prop :=
  aligned s ∧ Inv f g ord (waiting g s) s.tgO s.tgM (pipeline f s)

theorem rinv_empty :
    rinv f g [] (([], []), ([], []), [], [], [], ([], .nil, []), ([], []), ([], []), ([], []), ([], [])) := by
  refine ⟨by simp [aligned], ?_⟩
  constructor <;> simp [pipeline, waiting]

/-- An output of `branch` removes its value from the pipeline, which keeps the other values up to permutation. -/
theorem pipeline_pop {b brD brB brD' brB' cs cd bd mg tg st jt sb jb} {p : Nat × β}
    (h : NatModule.branchPop b brD brB = some (p, brD', brB')) :
    (pipeline f ((brD, brB), cs, cd, bd, mg, tg, st, jt, sb, jb)).Perm
      ((p, b) :: pipeline f ((brD', brB'), cs, cd, bd, mg, tg, st, jt, sb, jb)) := by
  simp only [pipeline, List.append_assoc]
  apply NatModule.branchPop_perm (NatModule.branchPop_append_conds (NatModule.branchPop_append_vals h))

/--
Every internal step preserves the invariant.  Only the allocation of a tag changes the in-flight tags, and it moves the
input from the tagger queue to the in-flight tags, so the inputs waiting on the lhs stay the same.
-/
theorem RStep.preserves {s s' : RState α β} {ord} (h : RStep f g s s') (hi : rinv f g ord s) :
    ∃ ord', rinv f g ord' s' ∧
      ord'.map Prod.snd ++ s'.tgV = ord.map Prod.snd ++ s.tgV := by
  obtain ⟨ha, hinv⟩ := hi
  cases h
  case alloc p ht hm =>
    refine ⟨ord ++ [p], ⟨by simpa [aligned] using ha, ?_⟩, by simp⟩
    apply hinv.alloc ht hm
  case' exit hb _ _ | loop hb => have := NatModule.branchPop_length hb
  all_goals refine ⟨ord, ⟨by simp [aligned] at ha ⊢; omega, ?_⟩, rfl⟩
  all_goals simp only [aligned] at ha
  case exit => apply Inv.exit (hinv.perm .rfl (pipeline_pop hb))
  case loop p =>
    apply (Inv.loop (hinv.perm .rfl (pipeline_pop hb))).perm _ .rfl
    simp only [waiting, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
    rw [zip_concat (by simp; omega), ← List.append_assoc]
    apply List.perm_append_singleton _ _ |>.symm
  case jb_out => apply hinv.perm (by simp [waiting]) .rfl
  case mg_out i =>
    have := (hinv.perm ((List.getElem_cons_eraseIdx_perm i.2).symm.append_right _) .rfl).merge_out
    simp only [pipeline, waiting, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc] at this ⊢
    rw [zip_concat (by simp; omega), ← List.append_assoc, zip_concat (by simp; omega)]
    simpa using this
  all_goals simp only [pipeline, waiting] at hinv ⊢; simpa using hinv

end Generic

section Proof

variable (initNode : Option String)

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

theorem env_types : ∃ (A B : Type) (cond : A → B × Bool) (body : B → A),
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux A⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("branch", e.types[2]) = some ⟨_, branch B⟩
    ∧ e.ε.find? ("split", e.types[3]) = some ⟨_, split B Bool⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure cond⟩
    ∧ e.ε.find? ("initBool", e.types[5]) = some ⟨_, init Bool false⟩
    ∧ e.ε.find? ("pure", e.types[6]) = some ⟨_, pure body⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨M, h0⟩, ⟨F, h1⟩, ⟨Br, h2⟩, ⟨⟨S1, S2⟩, h3⟩, ⟨⟨A, B, g⟩, h4⟩, h5, ⟨⟨C, D, h⟩, h6⟩⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, h2, h3, h4, h5, h6, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left', AssocList.find?_eraseAll_neq] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  casesm* _ ∧ _; subst_vars
  exists _, _, g, h

def A := env_types.choose
def B := env_types.choose_spec.choose
noncomputable def cond : A → B × Bool := env_types.choose_spec.choose_spec.choose
noncomputable def body : B → A := env_types.choose_spec.choose_spec.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux A⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("branch", e.types[2]) = some ⟨_, branch B⟩
    ∧ e.ε.find? ("split", e.types[3]) = some ⟨_, split B Bool⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure cond⟩
    ∧ e.ε.find? ("initBool", e.types[5]) = some ⟨_, init Bool false⟩
    ∧ e.ε.find? ("pure", e.types[6]) = some ⟨_, pure body⟩ :=
  env_types.choose_spec.choose_spec.choose_spec.choose_spec

seal A B cond body in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal A B cond body in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal A B cond body in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side -/

abbrev TagT := Nat

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("tag_untagger_val", e.max_type+1), ⟨_, tagger_untagger_val TagT A B⟩)
   , (("merge2", e.max_type+2), ⟨_, merge (TagT × A) 2⟩)
   , (("split", e.max_type+3), ⟨_, split TagT A⟩)
   , (("split", e.max_type+4), ⟨_, split B Bool⟩)
   , (("join", e.max_type+5), ⟨_, join TagT B⟩)
   , (("branch", e.max_type+6), ⟨_, branch (TagT × B)⟩)
   , (("split", e.max_type+7), ⟨_, split TagT B⟩)
   , (("join", e.max_type+8), ⟨_, join TagT A⟩)
   , (("pure", e.types[4]), ⟨_, pure cond⟩)
   , (("pure", e.types[6]), ⟨_, pure body⟩)
   ].toAssocList)

/-- The nodes `cond` and `body` may have the same type number, but then they are also the same module. -/
@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("tag_untagger_val", e.max_type+1) = some ⟨_, tagger_untagger_val TagT A B⟩
    ∧ ε_rhs.find? ("merge2", e.max_type+2) = some ⟨_, merge (TagT × A) 2⟩
    ∧ ε_rhs.find? ("split", e.max_type+3) = some ⟨_, split TagT A⟩
    ∧ ε_rhs.find? ("split", e.max_type+4) = some ⟨_, split B Bool⟩
    ∧ ε_rhs.find? ("join", e.max_type+5) = some ⟨_, join TagT B⟩
    ∧ ε_rhs.find? ("branch", e.max_type+6) = some ⟨_, branch (TagT × B)⟩
    ∧ ε_rhs.find? ("split", e.max_type+7) = some ⟨_, split TagT B⟩
    ∧ ε_rhs.find? ("join", e.max_type+8) = some ⟨_, join TagT A⟩
    ∧ ε_rhs.find? ("pure", e.types[4]) = some ⟨_, pure cond⟩
    ∧ ε_rhs.find? ("pure", e.types[6]) = some ⟨_, pure body⟩ := by
  have := lhs_ε_find (e := e)
  have h4 : ε_rhs.find? ("pure", e.types[4]) = some ⟨_, pure cond⟩ := by simp [ε_rhs]
  have h6 : ε_rhs.find? ("pure", e.types[6]) = some ⟨_, pure body⟩ := by
    by_cases h : e.types[4] = e.types[6]
    · grind
    · simp [ε_rhs, h]
  simp only [h4, h6]; simp [ε_rhs]

theorem ε_rhs_wf : ε_rhs.toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]
  grind

theorem ε_rhs_compatible : Env.subsetOf ε_rhs.toEnv (e.ε ++ ε_rhs).toEnv := by
  rw [FinEnv.union_eq]
  intro n m hfind
  by_cases hn : n = ("pure", e.types[4]) ∨ n = ("pure", e.types[6])
  · rcases hn with rfl | rfl <;> simp only [FinEnv.toEnv, ε_rhs_find] at hfind <;>
      simpa [Env.union, lhs_ε_find, -AssocList.find?_eq] using hfind
  · have h2 : e.ε.find? n = none := by
      apply FinEnv.max_typeD_none e.h_wf.max_is_max
      simp [ε_rhs] at hfind
      grind
    simpa [Env.union, h2, -AssocList.find?_eq] using hfind

seal A B cond body ε_rhs in
theorem rhs_wf : (rhsLower e.types e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList, List.range, List.range.loop]
  decide

seal A B cond body ε_rhs in
theorem rhs_wt : (rhsLower e.types e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal A B cond body ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.types e.max_type), ε_rhs.toEnv ]

seal A B cond body ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.types e.max_type), ε_rhs.toEnv ]

seal A B cond body ε_rhs in
theorem rhs_evaled_eq :
    (⟨_, rhsEvaled⟩ : TModule1 String) = ⟨_, [e| (rhsLower e.types e.max_type), (e.ε ++ ε_rhs).toEnv ]⟩ := by
  rw [← ExprLow.build_module'_build_module_eq <| ExprLow.subset_build_module_isSome
    ε_rhs_compatible (ExprLow.well_formed_builds_module rhs_wf)]
  dr_reduce_module; rfl

/-! ### Running the left-hand side

The lhs is idle when all its buffers except the mux input list are empty.  On an output it runs the loop for the oldest
input with internal steps.
-/

/-- The idle lhs, with `muxF` waiting on the mux. -/
def lhsQ (init_s : List Bool × Bool) (muxF : List A) : lhsType :=
  (([], muxF, []), ([], []), ([], []), ([], []), [], init_s, [])

/-- The lhs while `cond` has just processed `x`. -/
noncomputable def lhsL (x : A) (rest : List A) : lhsType :=
  (([], rest, []), ([], []), ([], []), ([], []), [cond x], ([], true), [])

/-- The lhs ready to output `v`. -/
def lhsE (v : B) (rest : List A) : lhsType :=
  (([], rest, []), ([], []), ([v], [false]), ([], []), [], ([false], true), [])

/-- Take one internal step of `lhsEvaled` with its `k`-th internal rule, inferring the next state. -/
local macro "lhs_step " k:num : tactic => `(tactic| (
  apply existSR.step _ ((_, _, _), (_, _), (_, _), (_, _), _, (_, _), _)
  · (iterate $k apply List.mem_cons_of_mem); apply List.mem_cons_self
  · dsimp [Module.liftR, Module.liftL]
    and_intros <;> try (intro; contradiction)
    intro
    apply Exists.intro ((_, _, _), (_, _), (_, _), (_, _), _, (_, _), _)
    apply Exists.intro _
    dsimp
    and_intros <;> first | rfl | (apply Exists.intro; trivial)))

theorem flush_start {init_s i rest} (h : init_ok init_s) :
    existSR lhsEvaled.internals (lhsQ init_s (i :: rest)) (lhsL i rest) := by
  rcases h with rfl | rfl <;> (lhs_step 8; lhs_step 7; apply existSR.done)

theorem flush_continue {x y rest} (h : cond x = (y, true)) :
    existSR lhsEvaled.internals (lhsL x rest) (lhsL (body y) rest) := by
  unfold lhsL; rw [h]
  lhs_step 6; lhs_step 5; lhs_step 4; lhs_step 3; lhs_step 2; lhs_step 1; lhs_step 0; lhs_step 8; lhs_step 7
  apply existSR.done

theorem flush_exit {x v rest} (h : cond x = (v, false)) :
    existSR lhsEvaled.internals (lhsL x rest) (lhsE v rest) := by
  unfold lhsL; rw [h]
  lhs_step 6; lhs_step 5; lhs_step 4; lhs_step 3; lhs_step 2
  apply existSR.done

theorem flush {init_s i v rest} (h : init_ok init_s) (hd : Done cond body i v) :
    existSR lhsEvaled.internals (lhsQ init_s (i :: rest)) (lhsE v rest) :=
  flush_of (lhsQ := (lhsQ · (i :: rest))) (lhsL := (lhsL · rest)) (lhsE := (lhsE · rest))
    h hd flush_start (fun _ _ => flush_continue) (fun _ => flush_exit)

/-! ### Internal steps of the right-hand side -/

/-- Every internal rule of `rhsEvaled` is one of the steps `RStep`. -/
theorem rhs_step {s s' : rhsType} {rule} (h1 : rule ∈ rhsEvaled.internals) (h2 : rule s s') :
    RStep cond body s s' := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := s
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := s'
  dsimp only [rhsEvaled] at h1
  fin_cases h1 <;> dsimp only [Module.liftR, Module.liftL, cast_eq] at h2 <;>
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, _, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _, h⟩ := h2.1 rfl <;>
    simp only [Prod.mk.injEq] at h <;> casesm* _ ∧ _, ∃ _, _ <;> subst_vars
  all_goals first
    | (apply RStep.exit <;> assumption) | apply RStep.jb_out | apply RStep.bd_out | apply RStep.sb_tag
    | apply RStep.sb_val | (apply RStep.loop <;> assumption) | apply RStep.cs_cond | apply RStep.jt_out
    | apply RStep.cs_val | apply RStep.st_tag | apply RStep.cd_out | apply RStep.st_val | apply RStep.mg_out
    | (apply RStep.alloc <;> assumption)

/-! ### Refinement

The rhs runs several loop iterations concurrently, while the lhs runs one input at a time.  The lhs therefore stays
idle, with the inputs of all in-flight tags (oldest first) followed by the inputs still waiting in the tagger queued on
its mux.  When the rhs outputs the result of the oldest tag, the lhs runs the whole loop for that input.
-/

/-- The rhs state satisfies the invariant for some in-flight tags `ord`, whose inputs wait on the idle lhs. -/
def φ (s : rhsType) (l : lhsType) : Prop :=
  ∃ ord init_s, rinv cond body ord s ∧ init_ok init_s ∧ l = lhsQ init_s (ord.map Prod.snd ++ RState.tgV s)

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨br, cs, cd, bd, mg, ⟨tgO, tgM, tgV⟩, st, jt, sb, jb⟩ l ⟨ord, init_s, hinv, hinit, rfl⟩
  constructor
  · intro ident ⟨br', cs', cd', bd', mg', ⟨tgO', tgM', tgV'⟩, st', jt', sb', jb'⟩ v h
    obtain rfl : ⟨.top, "i_in"⟩ = ident := by
      have := PortMap.rule_contains h; dsimp only [rhsEvaled] at this; simpa using this
    dsimp only [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, Option.getD] at h v
    obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl, rfl⟩, h4⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    refine ⟨lhsQ init_s (ord.map Prod.snd ++ tgV.concat v), _, ?_, .done _, ord, init_s, hinv, hinit, rfl⟩
    dsimp only [lhsEvaled, lhsQ, PortMap.getIO, reduceAssocListfind?, Module.liftL, Option.getD]
    simp; rfl
  · intro ident ⟨br', cs', cd', bd', mg', ⟨tgO', tgM', tgV'⟩, st', jt', sb', jb'⟩ v h
    obtain rfl : ⟨.top, "o_out"⟩ = ident := by
      have := PortMap.rule_contains h; dsimp only [rhsEvaled] at this; simpa using this
    dsimp only [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, Option.getD] at h v
    obtain ⟨⟨⟨⟨⟨⟨⟨tag, rfl, hfind, rfl, rfl⟩, h4⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    obtain ⟨i, ord', rfl, hd, hinv'⟩ := hinv.2.output hfind
    refine ⟨_, _, flush hinit hd, ?_, ord', ([false], true), ⟨hinv.1, hinv'⟩, Or.inr rfl, rfl⟩
    dsimp only [lhsEvaled, lhsE, lhsQ, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, Option.getD]
    simp; rfl
  · intro rule s' hr hs
    obtain ⟨ord', h', heq⟩ := (rhs_step hr hs).preserves hinv
    refine ⟨_, .done _, ord', init_s, h', hinit, ?_⟩
    rw [heq]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  rintro ⟨br, cs, cd, bd, mg, ⟨tgO, tgM, tgV⟩, st, jt, sb, jb⟩ h
  dsimp only [rhsEvaled] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl, h6, rfl, rfl, rfl, rfl⟩ := h
  simp only [Prod.mk.injEq] at h6; obtain ⟨rfl, rfl, rfl⟩ := h6
  refine ⟨_, ?_, [], ([], false), rinv_empty, Or.inl rfl, rfl⟩
  dsimp only [lhsEvaled, lhsQ]
  and_intros <;> rfl

theorem refines : rhsEvaled ⊑ lhsEvaled := ⟨inferInstance, φ, refine, refines_init⟩

/-! ### The verified rewrite

The rewrite lowers both sides with the types `(e.types.map ("", ·)).map (·.2)`, which are `e.types`.
-/

seal lhsLower rhsLower in
theorem refines' :
    [e| (rhsLower ((e.types.map ("", ·)).map (·.2)) e.max_type), (e.ε ++ ε_rhs).toEnv ]
      ⊑ [e| (lhsLower ((e.types.map ("", ·)).map (·.2))), e.ε.toEnv ] := by
  rw [types_eq]
  apply Module.refines_eq_relax rhs_evaled_eq.symm lhs_evaled_eq.symm refines

seal rhsLower in
theorem rhs_wf' : (rhsLower ((e.types.map ("", ·)).map (·.2)) e.max_type).well_formed ε_rhs.toEnv := by
  rw [types_eq]; apply rhs_wf

seal rhsLower in
theorem rhs_wt' : (rhsLower ((e.types.map ("", ·)).map (·.2)) e.max_type).well_typed ε_rhs.toEnv := by
  rw [types_eq]; apply rhs_wt

/-
Elaborating a statement about `ExprLow.well_typed` may unfold it, which evaluates the lowering of the graph.  Sealing
`lhsLower` and `rhsLower` prevents this.
-/
seal lhsLower rhsLower in
noncomputable def verified_rewrite : VerifiedRewrite Env.well_formed (rewrite initNode).pattern
    ((rewrite initNode).rewrite (e.types.map ("", ·)) ("", e.max_type)) e.ε where
  ε_ext := ε_rhs
  ε_ext_wf := ε_rhs_wf
  ε_compatible := ε_rhs_compatible
  rhs_wf := rhs_wf'
  rhs_wt := rhs_wt'
  lhs_locally_wf := lhsLower_locally_wf
  refinement _ _ _ _ := refines'

/--
info: 'Graphiti.WhileLoopRewrite.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.WhileLoopRewrite
