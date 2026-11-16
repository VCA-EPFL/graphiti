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
# `CombineBranch` is a refinement

The rhs pairs the `b1` and `b2` tokens with a `join`, routes the pairs with a single `branch` and unpairs them again
with one `split` per output.  Each of the four output streams stays in order on both sides, and every rhs output waits
for `b1`, `b2` and the condition to arrive, so the lhs, whose `branch1` and `branch2` (and the two outputs of each) are
independent, can match every rhs step.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CombineBranch

open StringModule

section View

/-!
### The observable state of a `branch`

A `branch` state `(vs, cs)` pairs each value with the condition at the same position.  Everything its outputs can still
do is determined by `sel true vs cs` and `sel false vs cs`, the paired values with each condition in order, and by the
unpaired values `restV vs cs` or conditions `restC vs cs` (at most one of them is non-empty).
-/

variable {T T' : Type _} {b : Bool} {vs vs' ws us : List T} {cs cs' ds ds' es : List Bool} {x : T}

/-- The paired values of the branch `(vs, cs)` whose condition is `b`, in order. -/
def sel (b : Bool) : List T → List Bool → List T
  | v :: vs, c :: cs => if c = b then v :: sel b vs cs else sel b vs cs
  | _, _ => []

/-- The values of the branch `(vs, cs)` that wait for their condition. -/
def restV (vs : List T) (cs : List Bool) : List T := vs.drop cs.length

/-- The conditions of the branch `(vs, cs)` that wait for their value. -/
def restC (vs : List T) (cs : List Bool) : List Bool := cs.drop vs.length

theorem sel_append_vals : sel b (vs ++ us) cs = sel b vs cs ++ sel b us (restC vs cs) := by
  induction vs generalizing cs <;> cases cs <;> simp_all [sel, restC] <;> split <;> simp

theorem restV_append_vals : restV (vs ++ us) cs = restV vs cs ++ restV us (restC vs cs) := by
  induction vs generalizing cs <;> cases cs <;> simp_all [restV, restC]

theorem restC_append_vals : restC (vs ++ us) cs = restC us (restC vs cs) := by
  simp [restC, List.drop_drop]

theorem sel_append_conds : sel b vs (cs ++ es) = sel b vs cs ++ sel b (restV vs cs) es := by
  induction vs generalizing cs <;> cases cs <;> simp_all [sel, restV] <;> split <;> simp

theorem restV_append_conds : restV vs (cs ++ es) = restV (restV vs cs) es := by
  simp [restV, List.drop_drop]

theorem restC_append_conds : restC vs (cs ++ es) = restC vs cs ++ restC (restV vs cs) es := by
  induction vs generalizing cs <;> cases cs <;> simp_all [restV, restC]

/-- `branchPop b` removes the head of `sel b` and leaves the rest of the observable state unchanged. -/
theorem branchPop_sel (h : NatModule.branchPop b vs cs = some (x, vs', cs')) :
    sel b vs cs = x :: sel b vs' cs' ∧ sel (!b) vs cs = sel (!b) vs' cs'
      ∧ restV vs cs = restV vs' cs' ∧ restC vs cs = restC vs' cs' := by
  fun_induction NatModule.branchPop b vs cs generalizing vs' cs' <;>
    simp_all [sel, restV, restC, Option.map_eq_some_iff] <;> grind [sel]

theorem branchPop_of_sel (h : sel b vs cs = x :: us) : ∃ vs' cs', NatModule.branchPop b vs cs = some (x, vs', cs') := by
  fun_induction NatModule.branchPop b vs cs generalizing us <;> simp_all [sel]

theorem branchPop_map {f : T → T'} {us : List T'} (h : NatModule.branchPop b vs cs = some (x, vs', cs')) :
    NatModule.branchPop b (vs.map f ++ us) cs = some (f x, vs'.map f ++ us, cs') := by
  apply NatModule.branchPop_append_vals
  fun_induction NatModule.branchPop b vs cs generalizing vs' cs' <;> simp_all [Option.map_eq_some_iff] <;> grind

/--
The branch `(vs, cs)` behaves like the branch `(ws, ds)` whose outputs were first given `tl` and `fl`: they have the
same unpaired values and conditions, and `(vs, cs)` emits `tl` and `fl` before the paired values of `(ws, ds)`.
-/
def View (tl fl ws : List T) (ds : List Bool) (vs : List T) (cs : List Bool) : Prop :=
  sel true vs cs = tl ++ sel true ws ds ∧ sel false vs cs = fl ++ sel false ws ds
    ∧ restV vs cs = restV ws ds ∧ restC vs cs = restC ws ds

variable {tl fl : List T}

/-- A value that arrives at both branches. -/
theorem View.append_vals (h : View tl fl ws ds vs cs) : View tl fl (ws ++ us) ds (vs ++ us) cs := by
  simp_all [View, sel_append_vals, restV_append_vals, restC_append_vals]

/-- A condition that arrives at both branches. -/
theorem View.append_conds (h : View tl fl ws ds vs cs) : View tl fl ws (ds ++ es) vs (cs ++ es) := by
  simp_all [View, sel_append_conds, restV_append_conds, restC_append_conds]

/-- `(ws, ds)` hands its oldest value with condition `true` on to `tl`, as the rhs `branch` hands it to `splitT`. -/
theorem View.pop_true {f : T' → T} {bv bv' : List T'} {p : T'} {us : List T}
    (hp : NatModule.branchPop true bv ds = some (p, bv', ds')) (h : View tl fl (bv.map f ++ us) ds vs cs) :
    View (tl ++ [f p]) fl (bv'.map f ++ us) ds' vs cs := by
  have := branchPop_sel (branchPop_map (f := f) (us := us) hp)
  simp_all [View]

/-- `(ws, ds)` hands its oldest value with condition `false` on to `fl`, as the rhs `branch` hands it to `splitF`. -/
theorem View.pop_false {f : T' → T} {bv bv' : List T'} {p : T'} {us : List T}
    (hp : NatModule.branchPop false bv ds = some (p, bv', ds')) (h : View tl fl (bv.map f ++ us) ds vs cs) :
    View tl (fl ++ [f p]) (bv'.map f ++ us) ds' vs cs := by
  have := branchPop_sel (branchPop_map (f := f) (us := us) hp)
  simp_all [View]

/-- `(vs, cs)` can emit the head of `tl` on its `true` output. -/
theorem View.out_true (h : View (x :: tl) fl ws ds vs cs) :
    ∃ vs' cs', NatModule.branchPop true vs cs = some (x, vs', cs') ∧ View tl fl ws ds vs' cs' := by
  obtain ⟨vs', cs', hp⟩ := branchPop_of_sel h.1
  have := branchPop_sel hp
  grind [View]

/-- `(vs, cs)` can emit the head of `fl` on its `false` output. -/
theorem View.out_false (h : View tl (x :: fl) ws ds vs cs) :
    ∃ vs' cs', NatModule.branchPop false vs cs = some (x, vs', cs') ∧ View tl fl ws ds vs' cs' := by
  obtain ⟨vs', cs', hp⟩ := branchPop_of_sel h.2.1
  have := branchPop_sel hp
  grind [View]

end View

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

/-! ### Refinement

The `b1` tokens of the rhs that have not reached a `split` behave like the branch `(bv.map Prod.fst ++ jl, bb)`, and its
`b2` tokens like `(bv.map Prod.snd ++ jr, bb)`.  The lhs keeps its `condFork` empty and each lhs branch behaves like the
corresponding rhs branch, after first emitting the tokens that wait in the rhs `split`s.
-/

def φ : rhsType → lhsType → Prop
  | ((bv, bb), (jl, jr), (tl, tr), (fl, fr)), ((v1, c1), (v2, c2), (q1, q2)) =>
    q1 = [] ∧ q2 = [] ∧ View tl fl (bv.map Prod.fst ++ jl) bb v1 c1 ∧ View tr fr (bv.map Prod.snd ++ jr) bb v2 c2

instance : MatchInterface rhsEvaled lhsEvaled := by
  unfold rhsEvaled lhsEvaled
  solve_match_interface

theorem refine : rhsEvaled ⊑_{φ} lhsEvaled := by
  rintro ⟨⟨bv, bb⟩, ⟨jl, jr⟩, ⟨tl, tr⟩, ⟨fl, fr⟩⟩ ⟨⟨v1, c1⟩, ⟨v2, c2⟩, ⟨q1, q2⟩⟩ ⟨rfl, rfl, h1, h2⟩
  constructor
  · intro ident ⟨⟨bv', bb'⟩, ⟨jl', jr'⟩, ⟨tl', tr'⟩, ⟨fl', fr'⟩⟩ v h
    obtain rfl | rfl | rfl : ⟨.top, "cond_i"⟩ = ident ∨ ⟨.top, "b1_i"⟩ = ident ∨ ⟨.top, "b2_i"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h
      simp at h
      casesm* _ ∧ _; subst_vars
    -- The lhs `condFork` passes the condition on to both branches at once.
    · refine ⟨((v1, c1), (v2, c2), ([v], [v])), ((v1, c1 ++ [v]), (v2, c2 ++ [v]), ([], [])), ?_,
        existSR_transitive _ _ ((v1, c1 ++ [v]), (v2, c2), ([], [v])) _
          (existSR_single_step' _ _ _ ?_) (existSR_single_step' _ _ _ ?_), ?_⟩
      · simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR]
        rfl
      iterate 2
        dsimp [lhsEvaled, Module.liftL, Module.liftR]
        simp [-Bool.exists_bool]
      · simp [φ]
        grind [View.append_conds]
    · refine ⟨((v1 ++ [v], c1), (v2, c2), ([], [])), _, ?_, .done _, ?_⟩
      · simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR]
        rfl
      · simp [φ]
        grind [View.append_vals]
    · refine ⟨((v1, c1), (v2 ++ [v], c2), ([], [])), _, ?_, .done _, ?_⟩
      · simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR]
        rfl
      · simp [φ]
        grind [View.append_vals]
  · intro ident ⟨⟨bv', bb'⟩, ⟨jl', jr'⟩, ⟨tl', tr'⟩, ⟨fl', fr'⟩⟩ v h
    obtain rfl | rfl | rfl | rfl :
        ⟨.top, "b1_t_o"⟩ = ident ∨ ⟨.top, "b2_t_o"⟩ = ident ∨ ⟨.top, "b1_f_o"⟩ = ident ∨ ⟨.top, "b2_f_o"⟩ = ident := by
      simpa [rhsEvaled] using PortMap.rule_contains h
    all_goals
      dsimp [rhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR] at v h
      simp at h
      casesm* _ ∧ _; subst_vars
    -- Each rhs output is matched by the same output of the lhs.
    · obtain ⟨v1', c1', hp, h1⟩ := h1.out_true
      refine ⟨_, ((v1', c1'), (v2, c2), ([], [])), .done _, ?_, by simp [φ, h1, h2]⟩
      simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, hp]
      rfl
    · obtain ⟨v2', c2', hp, h2⟩ := h2.out_true
      refine ⟨_, ((v1, c1), (v2', c2'), ([], [])), .done _, ?_, by simp [φ, h1, h2]⟩
      simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, hp]
      rfl
    · obtain ⟨v1', c1', hp, h1⟩ := h1.out_false
      refine ⟨_, ((v1', c1'), (v2, c2), ([], [])), .done _, ?_, by simp [φ, h1, h2]⟩
      simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, hp]
      rfl
    · obtain ⟨v2', c2', hp, h2⟩ := h2.out_false
      refine ⟨_, ((v1, c1), (v2', c2'), ([], [])), .done _, ?_, by simp [φ, h1, h2]⟩
      simp [lhsEvaled, PortMap.getIO, reduceAssocListfind?, Module.liftL, Module.liftR, hp]
      rfl
  · intro rule ⟨⟨bv', bb'⟩, ⟨jl', jr'⟩, ⟨tl', tr'⟩, ⟨fl', fr'⟩⟩ hrule h
    dsimp [rhsEvaled] at hrule
    simp only [List.mem_cons, List.map_nil, List.append_nil, List.not_mem_nil, or_false] at hrule
    -- `dsimp` first, so that the connections do not leave casts in `h`
    rcases hrule with rfl | rfl | rfl <;> dsimp [Module.liftL, Module.liftR] at h <;> simp [-Bool.exists_bool] at h <;>
      casesm* _ ∧ _, ∃ _, _ <;> subst_vars
    -- The rhs `branch` moves a pair into a `split` and the rhs `join` moves a pair into the `branch`: the lhs does not
    -- step.
    all_goals
      refine ⟨_, .done _, ?_⟩
      simp [φ]
      grind [→ View.pop_false, → View.pop_true]

theorem refines_init : Module.refines_initial rhsEvaled lhsEvaled φ := by
  intro _ h
  refine ⟨(([], []), ([], []), ([], [])), ?_, ?_⟩
  · simp [lhsEvaled]
  · simp_all [rhsEvaled, φ, View]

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
info: 'Graphiti.CombineBranch.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.CombineBranch
