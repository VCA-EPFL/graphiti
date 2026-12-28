/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.Dataflow.Rewrites.LoopRewrite2
public import Graphiti.Core.Dataflow.Rewrites.TaggedLoop

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.LoopRewrite2

open StringModule TaggedLoop

/-! ### The rhs steps

This part only depends on the loop body `g`, which is the function `f` of the `mod` node in the proof below.  The branch
sends values directly back to `merge`, so the invariant of `TaggedLoop` is used with the identity for the way back.
-/

section Generic

variable {α : Type} (g : α → α × Bool)

/--
The state of the rhs, listing the nodes `branch`, `tag_split`, `mod`, `merge`, `tagger`, `split_tag`, `split_bool`,
`join_tag` and `join_bool`.
-/
abbrev RState (α : Type) :=
  (List (Nat × α) × List Bool) × (List (Nat × α) × List Bool) × List (α × Bool) × List (Nat × α) ×
    (List Nat × AssocList Nat α × List α) × (List Nat × List α) × (List α × List Bool) × (List Nat × List α) ×
    (List (Nat × α) × List Bool)

@[simp, reducible] def RState.mg (s : RState α) : List (Nat × α) := s.2.2.2.1
@[simp, reducible] def RState.tgO (s : RState α) : List Nat := s.2.2.2.2.1.1
@[simp, reducible] def RState.tgM (s : RState α) : AssocList Nat α := s.2.2.2.2.1.2.1
@[simp, reducible] def RState.tgV (s : RState α) : List α := s.2.2.2.2.1.2.2

/--
The internal steps of the rhs with loop body `g`, one per connection.  The `branch` sends the oldest value whose
condition is `false` to the tagger (`exit`) and the oldest value whose condition is `true` to `merge` (`loop`).
-/
inductive RStep : RState α → RState α → Prop where
  | exit {brD brB brD' brB' ts md mg tgO tgM tgV st sb jt jb} {p : Nat × α} :
      NatModule.branchPop false brD brB = some (p, brD', brB') → p.1 ∈ tgO → tgM.find? p.1 = none →
      RStep ((brD, brB), ts, md, mg, (tgO, tgM, tgV), st, sb, jt, jb)
        ((brD', brB'), ts, md, mg, (tgO, tgM.cons p.1 p.2, tgV), st, sb, jt, jb)
  | loop {brD brB brD' brB' ts md mg tg st sb jt jb p} :
      NatModule.branchPop true brD brB = some (p, brD', brB') →
      RStep ((brD, brB), ts, md, mg, tg, st, sb, jt, jb) ((brD', brB'), ts, md, p :: mg, tg, st, sb, jt, jb)
  | ts_cond {brD brB tsD tsB md mg tg st sb jt jb b} :
      RStep ((brD, brB), (tsD, b :: tsB), md, mg, tg, st, sb, jt, jb)
        ((brD, brB.concat b), (tsD, tsB), md, mg, tg, st, sb, jt, jb)
  | ts_val {brD brB tsD tsB md mg tg st sb jt jb p} :
      RStep ((brD, brB), (p :: tsD, tsB), md, mg, tg, st, sb, jt, jb)
        ((brD.concat p, brB), (tsD, tsB), md, mg, tg, st, sb, jt, jb)
  | jb_out {br tsD tsB md mg tg st sb jt jbP jbB p b} :
      RStep (br, (tsD, tsB), md, mg, tg, st, sb, jt, (p :: jbP, b :: jbB))
        (br, (tsD.concat p, tsB.concat b), md, mg, tg, st, sb, jt, (jbP, jbB))
  | sb_cond {br ts md mg tg st sbV sbB jt jbP jbB b} :
      RStep (br, ts, md, mg, tg, st, (sbV, b :: sbB), jt, (jbP, jbB))
        (br, ts, md, mg, tg, st, (sbV, sbB), jt, (jbP, jbB.concat b))
  | jt_out {br ts md mg tg st sb jtT jtV jbP jbB} {p : Nat × α} :
      RStep (br, ts, md, mg, tg, st, sb, (p.1 :: jtT, p.2 :: jtV), (jbP, jbB))
        (br, ts, md, mg, tg, st, sb, (jtT, jtV), (jbP.concat p, jbB))
  | st_tag {br ts md mg tg stT stV sb jtT jtV jb t} :
      RStep (br, ts, md, mg, tg, (t :: stT, stV), sb, (jtT, jtV), jb)
        (br, ts, md, mg, tg, (stT, stV), sb, (jtT.concat t, jtV), jb)
  | sb_val {br ts md mg tg st sbV sbB jtT jtV jb y} :
      RStep (br, ts, md, mg, tg, st, (y :: sbV, sbB), (jtT, jtV), jb)
        (br, ts, md, mg, tg, st, (sbV, sbB), (jtT, jtV.concat y), jb)
  | md_out {br ts md mg tg st sbV sbB jt jb} {q : α × Bool} :
      RStep (br, ts, q :: md, mg, tg, st, (sbV, sbB), jt, jb)
        (br, ts, md, mg, tg, st, (sbV.concat q.1, sbB.concat q.2), jt, jb)
  | st_val {br ts md mg tg stT stV sb jt jb x} :
      RStep (br, ts, md, mg, tg, (stT, x :: stV), sb, jt, jb)
        (br, ts, md.concat (g x), mg, tg, (stT, stV), sb, jt, jb)
  | mg_out {br ts md mg tg stT stV sb jt jb} (i : Fin mg.length) :
      RStep (br, ts, md, mg, tg, (stT, stV), sb, jt, jb)
        (br, ts, md, mg.eraseIdx i, tg, (stT.concat mg[i].1, stV.concat mg[i].2), sb, jt, jb)
  | alloc {br ts md mg tgO tgM tgV st sb jt jb} {p : Nat × α} :
      p.1 ∉ tgO → tgM.find? p.1 = none →
      RStep (br, ts, md, mg, (tgO, tgM, p.2 :: tgV), st, sb, jt, jb)
        (br, ts, md, p :: mg, (tgO.concat p.1, tgM, tgV), st, sb, jt, jb)

/--
The tagged values in the pipeline between `merge` and `branch`, oldest first, each with the condition the loop body
returned for it.  The pipeline forks into three queues of tags, values and conditions, which are joined again before
`tag_split`; values that have not gone through `mod` yet are counted with `g` applied.
-/
def pipeline : RState α → List ((Nat × α) × Bool)
  | ((brD, brB), (tsD, tsB), md, _, _, (stT, stV), (sbV, sbB), (jtT, jtV), (jbP, jbB)) =>
    (brD ++ tsD).zip (brB ++ tsB) ++
      ((jbP.map Prod.fst ++ jtT ++ stT).zip
        (jbP.map Prod.snd ++ jtV ++ sbV ++ md.map Prod.fst ++ stV.map (fun x => (g x).1))).zip
        (jbB ++ sbB ++ md.map Prod.snd ++ stV.map (fun x => (g x).2))

variable {g}

/-- The three queues of the pipeline, and the two after `join_bool`, have the same length. -/
def aligned : RState α → Prop
  | ((brD, brB), (tsD, tsB), md, _, _, (stT, stV), (sbV, sbB), (jtT, jtV), (jbP, jbB)) =>
    brD.length + tsD.length = brB.length + tsB.length
    ∧ jtT.length + stT.length = jtV.length + sbV.length + md.length + stV.length
    ∧ jbP.length + jtT.length + stT.length = jbB.length + sbB.length + md.length + stV.length

variable (g) in
/-- The invariant of the rhs state `s` for the in-flight tags `ord`. -/
def rinv (ord : List (Nat × α)) (s : RState α) : Prop :=
  aligned s ∧ Inv g id ord s.mg s.tgO s.tgM (pipeline g s)

theorem rinv_empty :
    rinv g [] (([], []), ([], []), [], [], ([], .nil, []), ([], []), ([], []), ([], []), ([], [])) := by
  refine ⟨by simp [aligned], ?_⟩
  constructor <;> simp [pipeline]

/-- An output of `branch` removes its value from the pipeline, which keeps the other values up to permutation. -/
theorem pipeline_pop {b brD brB brD' brB' ts md mg tg st sb jt jb} {p : Nat × α}
    (h : NatModule.branchPop b brD brB = some (p, brD', brB')) :
    (pipeline g ((brD, brB), ts, md, mg, tg, st, sb, jt, jb)).Perm
      ((p, b) :: pipeline g ((brD', brB'), ts, md, mg, tg, st, sb, jt, jb)) := by
  have := NatModule.branchPop_perm
    (NatModule.branchPop_append_conds (ds := ts.2) (NatModule.branchPop_append_vals (ws := ts.1) h))
  simpa only [pipeline, ← List.cons_append, List.perm_append_right_iff] using this

/--
Every internal step preserves the invariant.  Only the allocation of a tag changes the in-flight tags, and it moves the
input from the tagger queue to the in-flight tags, so the inputs waiting on the lhs stay the same.
-/
theorem RStep.preserves {s s' : RState α} {ord} (h : RStep g s s') (hi : rinv g ord s) :
    ∃ ord', rinv g ord' s' ∧ ord'.map Prod.snd ++ s'.tgV = ord.map Prod.snd ++ s.tgV := by
  obtain ⟨ha, hinv⟩ := hi
  cases h
  case alloc p ht hm =>
    refine ⟨ord ++ [p], ⟨by simpa [aligned] using ha, ?_⟩, by simp⟩
    simp only [pipeline] at hinv ⊢; apply hinv.alloc ht hm
  case' exit hb _ _ | loop hb => have := NatModule.branchPop_length hb
  all_goals refine ⟨ord, ⟨by simp [aligned] at ha ⊢; omega, ?_⟩, rfl⟩
  all_goals simp only [aligned] at ha
  case exit => apply Inv.exit (hinv.perm .rfl (pipeline_pop hb))
  case loop => apply Inv.loop (hinv.perm .rfl (pipeline_pop hb))
  case mg_out i =>
    have := (hinv.perm (List.getElem_cons_eraseIdx_perm i.2).symm .rfl).merge_out
    simp only [pipeline, List.concat_eq_append, List.map_append, List.map_cons, List.map_nil,
      ← List.append_assoc] at this ⊢
    rw [zip_concat (by simp; omega), zip_concat (by simp; omega)]
    simpa using this
  case jb_out =>
    simp only [pipeline, List.concat_eq_append, ← List.append_assoc] at hinv ⊢
    rw [zip_concat (by simp; omega)]
    simpa using hinv
  all_goals simp only [pipeline] at hinv ⊢; simpa using hinv

end Generic

section Proof

variable (initNode : Option String)

theorem lhsLower_locally_wf {types} : (lhsLower types).locally_wf := rfl

variable [e : Environment Env.well_formed lhsLower]

local instance : BEq (String × Nat) := instBEqOfDecidableEq

/-! ### Left-hand side -/

theorem env_types : ∃ (T : Type) (f : T → T × Bool),
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux T⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("branch", e.types[2]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("split", e.types[3]) = some ⟨_, split T Bool⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("initBool", e.types[5]) = some ⟨_, init Bool false⟩ := by
  with_reducible have hwf := ExprLow.well_formed_wrt_from_well_typed e.h_lhs_wf e.h_wf.h_wf
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed_wrt, Env.well_formed'] at hwf
  simp only at hwf
  obtain ⟨⟨M, h0⟩, ⟨F, h1⟩, ⟨Br, h2⟩, ⟨⟨S1, S2⟩, h3⟩, ⟨⟨A, B, g⟩, h4⟩, h5⟩ := hwf
  with_reducible have hwt := e.h_lhs_wt
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface] at hwt
  simp (disch := decide) only [h0, h1, h2, h3, h4, h5, Option.map_some, Option.bind_some,
    Option.some.injEq, exists_and_left, exists_eq_left', AssocList.find?_eraseAll_neq] at hwt
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and] at hwt
  casesm* _ ∧ _; subst_vars
  exists _, g

def T := env_types.choose
noncomputable def f : T → T × Bool := env_types.choose_spec.choose

@[drenv] theorem lhs_ε_find :
    e.ε.find? ("mux", e.types[0]) = some ⟨_, mux T⟩
    ∧ e.ε.find? ("fork2", e.types[1]) = some ⟨_, fork2 Bool⟩
    ∧ e.ε.find? ("branch", e.types[2]) = some ⟨_, branch T⟩
    ∧ e.ε.find? ("split", e.types[3]) = some ⟨_, split T Bool⟩
    ∧ e.ε.find? ("pure", e.types[4]) = some ⟨_, pure f⟩
    ∧ e.ε.find? ("initBool", e.types[5]) = some ⟨_, init Bool false⟩ :=
  env_types.choose_spec.choose_spec

seal T f in
@[reducible] def_module lhsType : Type :=
  [T| (lhsLower e.types), e.ε.find? ]

seal T f in
noncomputable def_module lhsEvaled : StringModule lhsType :=
  [e| (lhsLower e.types), e.ε.find? ]

seal T f in
theorem lhs_evaled_eq :
    (⟨_, lhsEvaled⟩ : TModule1 String) = ⟨_, [e| (lhsLower e.types), e.ε.toEnv ]⟩ := by
  dr_reduce_module; rfl

/-! ### Right-hand side -/

abbrev TagT := Nat

noncomputable def ε_rhs : FinEnv String (String × Nat) :=
  ([ (("tag_untagger_val", e.max_type+1), ⟨_, tagger_untagger_val TagT T T⟩)
   , (("merge2", e.max_type+2), ⟨_, merge (TagT × T) 2⟩)
   , (("branch", e.max_type+3), ⟨_, branch (TagT × T)⟩)
   , (("split", e.max_type+4), ⟨_, split (TagT × T) Bool⟩)
   , (("split", e.max_type+5), ⟨_, split TagT T⟩)
   , (("split", e.max_type+6), ⟨_, split T Bool⟩)
   , (("join", e.max_type+7), ⟨_, join TagT T⟩)
   , (("join", e.max_type+8), ⟨_, join (TagT × T) Bool⟩)
   , (("pure", e.types[4]), ⟨_, pure f⟩)
   ].toAssocList)

@[drenv] theorem ε_rhs_find :
    ε_rhs.find? ("tag_untagger_val", e.max_type+1) = some ⟨_, tagger_untagger_val TagT T T⟩
    ∧ ε_rhs.find? ("merge2", e.max_type+2) = some ⟨_, merge (TagT × T) 2⟩
    ∧ ε_rhs.find? ("branch", e.max_type+3) = some ⟨_, branch (TagT × T)⟩
    ∧ ε_rhs.find? ("split", e.max_type+4) = some ⟨_, split (TagT × T) Bool⟩
    ∧ ε_rhs.find? ("split", e.max_type+5) = some ⟨_, split TagT T⟩
    ∧ ε_rhs.find? ("split", e.max_type+6) = some ⟨_, split T Bool⟩
    ∧ ε_rhs.find? ("join", e.max_type+7) = some ⟨_, join TagT T⟩
    ∧ ε_rhs.find? ("join", e.max_type+8) = some ⟨_, join (TagT × T) Bool⟩
    ∧ ε_rhs.find? ("pure", e.types[4]) = some ⟨_, pure f⟩ := by
  simp [ε_rhs]

theorem ε_rhs_wf : ε_rhs.toEnv.well_formed := by
  rw [Env.well_formed_alt_correct]
  simp [Env.well_formed_alt, Env.well_formed'', ε_rhs]
  grind

theorem ε_rhs_compatible : Env.subsetOf ε_rhs.toEnv (e.ε ++ ε_rhs).toEnv := by
  rw [FinEnv.union_eq]
  intro n m hfind
  by_cases hn : n = ("pure", e.types[4])
  · subst n
    simp only [FinEnv.toEnv, ε_rhs_find] at hfind
    simpa [Env.union, lhs_ε_find, -AssocList.find?_eq] using hfind
  · have h2 : e.ε.find? n = none := by
      apply FinEnv.max_typeD_none e.h_wf.max_is_max
      simp [ε_rhs] at hfind
      grind
    simpa [Env.union, h2, -AssocList.find?_eq] using hfind

seal T f ε_rhs in
theorem rhs_wf : (rhsLower e.types e.max_type).well_formed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_formed]
  simp only [drenv]
  simp [drcomponents, AssocList.keysList, List.range, List.range.loop]
  decide

seal T f ε_rhs in
theorem rhs_wt : (rhsLower e.types e.max_type).well_typed ε_rhs.toEnv := by
  dsimp [drunfold_defs, reduceAssocListfind?, reduceExprHighLower, reduceExprHighLowerProdTR,
    reduceExprHighLowerConnTR, ExprHigh.uncurry, ExprLow.well_typed, ExprLow.build_module_interface]
  simp (disch := decide) only [drenv, Option.map_some, Option.bind_some, Option.some.injEq, exists_and_left,
    exists_eq_left', AssocList.find?_eraseAll_neq]
  simp only [reduceAssocListfind?, Option.some.injEq, exists_eq_left', true_and]

seal T f ε_rhs in
@[reducible] def_module rhsType : Type :=
  [T| (rhsLower e.types e.max_type), ε_rhs.toEnv ]

seal T f ε_rhs in
noncomputable def_module rhsEvaled : StringModule rhsType :=
  [e| (rhsLower e.types e.max_type), ε_rhs.toEnv ]

seal T f ε_rhs in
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
def lhsQ (init_s : List Bool × Bool) (muxF : List T) : lhsType :=
  (([], muxF, []), ([], []), ([], []), ([], []), [], init_s)

/-- The lhs while the loop body has just processed `x`. -/
noncomputable def lhsL (x : T) (rest : List T) : lhsType :=
  (([], rest, []), ([], []), ([], []), ([], []), [f x], ([], true))

/-- The lhs ready to output `v`. -/
def lhsE (v : T) (rest : List T) : lhsType :=
  (([], rest, []), ([], []), ([v], [false]), ([], []), [], ([false], true))

/-- Take one internal step of `lhsEvaled` with its `k`-th internal rule, inferring the next state. -/
local macro "lhs_step " k:num : tactic => `(tactic| (
  apply existSR.step _ ((_, _, _), (_, _), (_, _), (_, _), _, (_, _))
  · (iterate $k apply List.mem_cons_of_mem); apply List.mem_cons_self
  · dsimp [Module.liftR, Module.liftL]
    and_intros <;> try (intro; contradiction)
    intro
    apply Exists.intro ((_, _, _), (_, _), (_, _), (_, _), _, (_, _))
    apply Exists.intro _
    dsimp
    and_intros <;> first | rfl | (apply Exists.intro; trivial)))

theorem flush_start {init_s i rest} (h : init_ok init_s) :
    existSR lhsEvaled.internals (lhsQ init_s (i :: rest)) (lhsL i rest) := by
  rcases h with rfl | rfl <;> (lhs_step 7; lhs_step 1; apply existSR.done)

theorem flush_continue {x y rest} (h : f x = (y, true)) :
    existSR lhsEvaled.internals (lhsL x rest) (lhsL y rest) := by
  unfold lhsL; rw [h]
  lhs_step 4; lhs_step 2; lhs_step 3; lhs_step 5; lhs_step 6; lhs_step 0; lhs_step 7; lhs_step 1
  apply existSR.done

theorem flush_exit {x v rest} (h : f x = (v, false)) :
    existSR lhsEvaled.internals (lhsL x rest) (lhsE v rest) := by
  unfold lhsL; rw [h]
  lhs_step 4; lhs_step 2; lhs_step 3; lhs_step 5; lhs_step 6
  apply existSR.done

theorem flush {init_s i v rest} (h : init_ok init_s) (hd : Done f id i v) :
    existSR lhsEvaled.internals (lhsQ init_s (i :: rest)) (lhsE v rest) :=
  flush_of (lhsQ := (lhsQ · (i :: rest))) (lhsL := (lhsL · rest)) (lhsE := (lhsE · rest))
    h hd flush_start (fun _ _ => flush_continue) (fun _ => flush_exit)

/-! ### Internal steps of the right-hand side -/

/-- Every internal rule of `rhsEvaled` is one of the steps `RStep`. -/
theorem rhs_step {s s' : rhsType} {rule} (h1 : rule ∈ rhsEvaled.internals) (h2 : rule s s') : RStep f s s' := by
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := s
  obtain ⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩ := s'
  dsimp only [rhsEvaled] at h1
  fin_cases h1 <;> dsimp only [Module.liftR, Module.liftL, cast_eq] at h2 <;>
    obtain ⟨⟨⟨_, _⟩, ⟨_, _⟩, _, _, ⟨_, _, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩, ⟨_, _⟩⟩, _, h⟩ := h2.1 rfl <;>
    simp only [Prod.mk.injEq] at h <;> casesm* _ ∧ _, ∃ _, _ <;> subst_vars
  all_goals first
    | (apply RStep.exit <;> assumption) | (apply RStep.loop <;> assumption) | apply RStep.ts_cond | apply RStep.ts_val
    | apply RStep.jb_out | apply RStep.sb_cond | apply RStep.jt_out | apply RStep.st_tag | apply RStep.sb_val
    | apply RStep.md_out | apply RStep.st_val | apply RStep.mg_out | (apply RStep.alloc <;> assumption)

/-! ### Refinement

The rhs runs several loop iterations concurrently, while the lhs runs one input at a time.  The lhs therefore stays
idle, with the inputs of all in-flight tags (oldest first) followed by the inputs still waiting in the tagger queued on
its mux.  When the rhs outputs the result of the oldest tag, the lhs runs the whole loop for that input.
-/

/-- The rhs state satisfies the invariant for some in-flight tags `ord`, whose inputs wait on the idle lhs. -/
def φ (s : rhsType) (l : lhsType) : Prop :=
  ∃ ord init_s, rinv f ord s ∧ init_ok init_s ∧ l = lhsQ init_s (ord.map Prod.snd ++ RState.tgV s)

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨br, ts, md, mg, ⟨tgO, tgM, tgV⟩, st, sb, jt, jb⟩ l ⟨ord, init_s, hinv, hinit, rfl⟩
  constructor
  · intro ident ⟨br', ts', md', mg', ⟨tgO', tgM', tgV'⟩, st', sb', jt', jb'⟩ v h
    obtain rfl : ⟨.top, "i_in"⟩ = ident := by
      have := PortMap.rule_contains h; dsimp only [rhsEvaled] at this; simpa using this
    dsimp only [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, Option.getD] at h v
    obtain ⟨⟨⟨⟨⟨⟨rfl, rfl, rfl⟩, h4⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
    simp only [Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, rfl, rfl⟩ := h4
    refine ⟨lhsQ init_s (ord.map Prod.snd ++ tgV.concat v), _, ?_, .done _, ord, init_s, hinv, hinit, rfl⟩
    dsimp only [lhsEvaled, lhsQ, PortMap.getIO, reduceAssocListfind?, Module.liftL, Option.getD]
    simp; rfl
  · intro ident ⟨br', ts', md', mg', ⟨tgO', tgM', tgV'⟩, st', sb', jt', jb'⟩ v h
    obtain rfl : ⟨.top, "o_out"⟩ = ident := by
      have := PortMap.rule_contains h; dsimp only [rhsEvaled] at this; simpa using this
    dsimp only [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, Option.getD] at h v
    obtain ⟨⟨⟨⟨⟨⟨tag, rfl, hfind, rfl, rfl⟩, h4⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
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
  rintro ⟨br, ts, md, mg, ⟨tgO, tgM, tgV⟩, st, sb, jt, jb⟩ h
  dsimp only [rhsEvaled] at h
  obtain ⟨rfl, rfl, rfl, rfl, h5, rfl, rfl, rfl, rfl⟩ := h
  simp only [Prod.mk.injEq] at h5; obtain ⟨rfl, rfl, rfl⟩ := h5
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
info: 'Graphiti.LoopRewrite2.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.LoopRewrite2
