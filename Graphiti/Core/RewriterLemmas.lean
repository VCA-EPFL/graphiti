/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter

public import Graphiti.Core.Graph.ExprHighLemmas
public import Graphiti.Core.Graph.SpliceLemmas
public import Graphiti.Core.Graph.Environment
public import Graphiti.Core.Graph.WellTyped

@[expose] public section

namespace Graphiti

variable (env_well_formed : Env String (String × Nat) → Prop)

structure WellFormedEnv (ε : FinEnv String (String × Nat)) (max_type : Nat) : Prop where
  h_wf : env_well_formed ε.toEnv
  max_is_max : ε.max_typeD <= max_type

class Environment {n} (lhs : Vector Nat n → ExprLow String (String × Nat)) where
  ε : FinEnv String (String × Nat)
  max_type : Nat
  types : Vector Nat n
  h_wf : WellFormedEnv env_well_formed ε max_type
  h_lhs_wt : (lhs types).well_typed ε.toEnv
  h_lhs_wf : (lhs types).well_formed ε.toEnv

theorem EStateM.bind_eq_ok {ε σ α β} {x : EStateM ε σ α} {f : α → EStateM ε σ β} {s v s'} :
  x.bind f s = .ok v s' →
  ∃ (x_int : α) (s_int : σ),
    x s = .ok x_int s_int ∧ f x_int s_int = .ok v s' := by
  unfold EStateM.bind; split <;> grind

theorem ofOption_eq_ok {ε σ α} {e : ε} {o : Option α} {o' : α} {s s' : σ} :
  ofOption e o s = EStateM.Result.ok o' s' →
  o = o' ∧ s = s' := by
  unfold ofOption
  split <;> simp [pure, throw, EStateM.pure, EStateM.throw, throwThe, MonadExceptOf.throw]

theorem higher_correct_products_correct {Ident Typ} [Key Ident] {f} {e₂ : ExprLow Ident Typ} {v'} :
  e₂.higher_correct_products f = some v' →
  List.foldr ExprHigh.generate_product none v' = some e₂ := by
  induction e₂ generalizing v' with
  | base => rintro ⟨⟩; rfl
  | connect => rintro ⟨⟩
  | product e₁ e₂ _ ih =>
    cases e₁ <;> cases h : e₂.higher_correct_products f <;>
      simp_all [ExprLow.higher_correct_products, ExprHigh.generate_product, ExprHigh.uncurry, eq_comm (b := v')]

theorem refines_higher_correct_connections {Ident Typ} [Key Ident] {f} {e : ExprLow Ident Typ} {e' : ExprHigh Ident Typ} :
  e.higher_correct_connections f = .some e' →
  e'.lower = .some e := by
  induction e generalizing e' with
  | base => rintro ⟨⟩; rfl
  | connect c e ih =>
    cases h : e.higher_correct_connections f <;>
      grind [ExprLow.higher_correct_connections, ExprHigh.lower, ExprHigh.lower']
  | product e₁ e₂ =>
    intro h
    obtain ⟨v, ha, ⟨⟩⟩ := Option.bind_eq_some_iff.mp h
    cases e₁ with
    | base =>
      obtain ⟨v', hv', ⟨⟩⟩ := Option.bind_eq_some_iff.mp ha
      simp [ExprHigh.lower, ExprHigh.lower', higher_correct_products_correct hv', ExprHigh.uncurry]
    | _ => cases ha

structure VerifiedRewrite {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ]
          (env_well_formed : Env String Typ → Prop) {n}
          (pattern : Pattern String Typ n)
          (rewrite : DefiniteRewrite String Typ)
          (ε : FinEnv String Typ)
where
  ε_ext : FinEnv String Typ
  ε_ext_wf : env_well_formed ε_ext.toEnv
  /--
  Every component in `ε_ext` has the same meaning in `ε_ext ∪ ε`, so `ε_ext` may reuse node types from `ε` as long as it
  agrees with `ε` on them.  This holds in particular when `ε_ext` and `ε` are independent
  (`FinEnv.independent_subset_of_union`).
  -/
  ε_compatible : Env.subsetOf ε_ext.toEnv (ε_ext ∪ ε).toEnv
  rhs_wf : rewrite.output_expr.well_formed ε_ext.toEnv
  rhs_wt : rewrite.output_expr.well_typed ε_ext.toEnv
  lhs_locally_wf : rewrite.input_expr.locally_wf
  /--
  The refinement only has to hold if `rewrite.input_expr` comes from a matched subgraph: `pattern` matched the nodes
  `sub` in `g`, extracting `sub` from `g` produces `g₁`, and `rewrite.input_expr` is weakly α-equivalent to the lowered
  `g₁`.
  -/
  refinement {g sub types g₁ g₂ e_sub mapping} :
    pattern g = .ok (sub, types) →
    g.extract sub = .some (g₁, g₂) →
    g₁.lower = .some e_sub →
    rewrite.input_expr.weak_beq e_sub = .ok mapping →
    [e| rewrite.output_expr, (ε_ext ∪ ε).toEnv ] ⊑ [e| rewrite.input_expr, ε.toEnv ]

private theorem ofOption'_eq_ok {ε α} {e : ε} {o : Option α} {a : α} : ofOption' e o = .ok a ↔ o = some a := by
  cases o <;> simp [ofOption', pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

private theorem Except.bind_eq_ok {ε α β} {x : Except ε α} {f : α → Except ε β} {b} :
    x.bind f = .ok b ↔ ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x <;> simp [Except.bind]

private theorem Except.guard_eq_ok {ε} {e : ε} {b : Bool} {u} : Except.guard e b = .ok u ↔ b = true := by
  cases b <;> simp [Except.guard]

private theorem Except.mapError_eq_ok {ε ε' α} {x : Except ε α} {f : ε → ε'} {a} : x.mapError f = .ok a ↔ x = .ok a := by
  cases x <;> simp [Except.mapError]

/-- `weak_beq` only counts the connections of the second expression. -/
private theorem weak_beq_connects {Typ} [Repr Typ] [DecidableEq Typ] {e e' : ExprLow String Typ} {cs cs' : List (Connection String)}
    (h : cs.length = cs'.length) : e.weak_beq (ExprLow.connects cs e') = e.weak_beq (ExprLow.connects cs' e') := by
  unfold ExprLow.connects
  induction cs generalizing e cs' with
  | nil => simp_all [eq_comm (a := 0)]
  | cons c cs ih =>
    obtain _ | ⟨c', cs'⟩ := cs'
    · simp at h
    · cases e <;> simp [ExprLow.weak_beq, ih (Nat.succ.inj h)]

/--
Inversion of a successful `Rewrite.replace`.  It names the intermediate results and keeps the facts that the correctness
proofs below rely on; the log entry and the name of the result are dropped.
-/
private theorem replace_ok_inversion {Typ} [Repr Typ] [DecidableEq Typ] {g g' : IndexedGraph Typ}
    {rw : Rewrite String Typ} {b st sub types entry} (h : rw.replace g b st sub types = .ok (g', entry)) :
    ∃ (old : _) (e_sub : _) (mapping comb norm : _) (e_in e_out' e_out : _) (pat new : _),
      g.lookup.extract sub = some old ∧ old.lower = some e_sub ∧
      (rw.rewrite types st.fresh_type).input_expr.weak_beq e_sub = .ok mapping ∧
      (rw.rewrite types st.fresh_type).input_expr.renamePorts comb = some e_in ∧
      (rw.rewrite types st.fresh_type).output_expr.renamePorts comb = some e_out' ∧
      e_out'.ensureIOUnmodified norm ∧ e_out'.renamePorts norm = some e_out ∧
      pat.lower = some e_in ∧ new.lower = some e_out ∧ old.isPattern pat ∧ g.splice sub new = some g' := by
  simp only [Rewrite.replace, bind, Except.bind_eq_ok, ofOption'_eq_ok, Except.guard_eq_ok, Except.mapError_eq_ok,
    Except.ok.injEq, Prod.mk.injEq] at h
  grind [refines_higher_correct_connections]

/-- The original graph is returned if the pattern does not match. -/
theorem tryRun_inr {Typ} [Repr Typ] [DecidableEq Typ] {g g' : IndexedGraph Typ} {rw : Rewrite String Typ} {b st st'}
    (h : rw.tryRun g b st = .ok (.inr g') st') : g' = g := by
  grind [Rewrite.tryRun]

/-- Indexing the graph does not change the result of a rewrite. -/
theorem run'_eq_ok {Typ} [Repr Typ] [DecidableEq Typ] {g g' : ExprHigh String Typ} {rw : Rewrite String Typ} {b st st'} :
    Rewrite.run' g rw b st = .ok g' st' ↔
      ∃ i i' : IndexedGraph Typ, i.graph = g ∧ i'.graph = g' ∧ rw.tryRun i b st = .ok (.inl i') st' := by
  constructor
  · intro h
    obtain ⟨i, _, hi, h⟩ := EStateM.bind_eq_ok h
    obtain ⟨r, _, hr, h⟩ := EStateM.bind_eq_ok h
    obtain ⟨hi', rfl⟩ := ofOption_eq_ok hi
    cases r <;> cases h
    exact ⟨i, _, IndexedGraph.graph_of hi', rfl, hr⟩
  · rintro ⟨i, i', rfl, rfl, h⟩
    simp [Rewrite.run', indexGraph, ofOption, bind, EStateM.bind, pure, EStateM.pure, h]

private theorem tryRun_ok_inversion {Typ} [Repr Typ] [DecidableEq Typ] {g g' : IndexedGraph Typ} {b st st' rw}
    (h : Rewrite.tryRun (Typ := Typ) g rw b st = .ok (.inl g') st') :
    ∃ sub types entry, rw.pattern g.graph = .ok (sub, types) ∧
      rw.replace g b st sub types = .ok (g', entry) := by
  rw [Rewrite.tryRun, rw.search_eq _ _ g.lookup_for] at h
  grind

theorem run'_implies_pattern {Typ} [Repr Typ] [DecidableEq Typ] {g b st g' _st' rw}:
  Rewrite.run' (Typ := Typ) g rw b st = .ok g' _st' →
  ∃ out, rw.pattern g = .ok out := by
  grind [run'_eq_ok, tryRun_ok_inversion]

/--
A successful `Rewrite.run'` replaces the subgraph that matches the renamed left-hand side `e_in` by the renamed
right-hand side `e_out`.
-/
private theorem run'_ok_inversion {Typ} [Repr Typ] [DecidableEq Typ] {g g' : ExprHigh String Typ}
    {rw : Rewrite String Typ} {b st st' sub types g_lower} (hp : rw.pattern g = .ok (sub, types))
    (hl : g.lower = some g_lower) (h : Rewrite.run' g rw b st = .ok g' st') :
    ∃ g₁ g₂ e_sub mapping comb norm e_in e_out' e_out,
      g.extract sub = some (g₁, g₂) ∧ g₁.lower = some e_sub ∧
      (rw.rewrite types st.fresh_type).input_expr.weak_beq e_sub = .ok mapping ∧
      (rw.rewrite types st.fresh_type).input_expr.renamePorts comb = some e_in ∧
      (rw.rewrite types st.fresh_type).output_expr.renamePorts comb = some e_out' ∧
      e_out'.ensureIOUnmodified norm ∧ e_out'.renamePorts norm = some e_out ∧
      (∀ {ε}, g_lower.well_formed ε → g_lower.well_typed ε → e_in.well_formed ε ∧ e_in.well_typed ε) ∧
      ∃ e', g'.lower = some e' ∧ ∀ {ε}, ExprLow.Implements ε e_out e_in → ExprLow.Implements ε e' g_lower := by
  obtain ⟨g, g', rfl, rfl, hr⟩ := run'_eq_ok.mp h
  obtain ⟨_, _, _, hp', hr⟩ := tryRun_ok_inversion hr
  cases hp.symm.trans hp'
  obtain ⟨old, e_sub, mapping, comb, norm, e_in, e_out', e_out, pat, new, hx, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ :=
    replace_ok_inversion hr
  obtain ⟨_, _, hf, -⟩ := IndexedGraph.splice_eq_some h₁₀
  obtain ⟨g₁, g₂, hg, hm, hc⟩ := (g.lookup_for.extracted hx).extract g.unique hf.sub_nodup
  have hs := IndexedGraph.splice_correct h₁₀ hx h₉ hl h₁ h₇ h₈
  rw [ExprHigh.lower_eq, Option.map_eq_some_iff, ← hm] at h₁
  obtain ⟨n, hn, rfl⟩ := h₁
  exact ⟨g₁, g₂, _, mapping, comb, norm, e_in, e_out', e_out, hg, by simp [ExprHigh.lower_eq, hn],
    (weak_beq_connects hc.length_eq).trans h₂, h₃, h₄, h₅, h₆, hs⟩

/-- Renaming the ports of a locally well-formed expression reflects well-formedness. -/
private theorem run'_renamePorts_wf_rev {Typ} {ε : Env String Typ} {e e' : ExprLow String Typ} {p} :
    e.locally_wf → e.renamePorts p = some e' → e'.well_formed ε → e.well_formed ε := by
  grind [ExprLow.renamePorts, ExprLow.mapPorts2_well_formed2, Std.ExtTreeMap.bijectivePortRenaming_bijective]

theorem run'_implies_wt_lhs {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] {b} {ε_global : FinEnv String Typ}
  {g g' : ExprHigh String Typ}
  {e_g : ExprLow String Typ}
  {st _st'}
  {rw : Rewrite String Typ}
  {elems types}
  {grph} :
  rw.pattern g = .ok (elems, types) →
  g.lower = some e_g →
  e_g.well_formed ε_global.toEnv →
  e_g.well_typed ε_global.toEnv →
  Rewrite.run' g rw b st = .ok g' _st' →
  grph = (rw.rewrite types st.fresh_type).input_expr →
  grph.locally_wf →
  grph.well_typed ε_global.toEnv := by
  intro hpat hlower _ _ hrun rfl _
  have := run'_ok_inversion hpat hlower hrun
  grind [run'_renamePorts_wf_rev, ExprLow.renamePorts_well_typed]

theorem run'_implies_wf_lhs {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] {b} {ε_global : FinEnv String Typ}
  {g g' : ExprHigh String Typ}
  {e_g : ExprLow String Typ}
  {st _st'}
  {rw : Rewrite String Typ}
  {elems types}
  {grph} :
  rw.pattern g = .ok (elems, types) →
  g.lower = some e_g →
  e_g.well_formed ε_global.toEnv →
  e_g.well_typed ε_global.toEnv →
  Rewrite.run' g rw b st = .ok g' _st' →
  grph = (rw.rewrite types st.fresh_type).input_expr →
  grph.locally_wf →
  grph.well_formed ε_global.toEnv := by
  intro hpat hlower _ _ hrun rfl _
  have := run'_ok_inversion hpat hlower hrun
  grind [run'_renamePorts_wf_rev]

section RefinementCalc

/-- Refinement between modules with different state types is transitive, which lets `calc` chain refinements. -/
local instance {I J S : Type _} :
    @Trans (Module String I) (Module String J) (Module String S) Module.refines Module.refines Module.refines :=
  ⟨Module.refines_transitive _⟩

/--
The right-hand side of a verified rewrite, renamed and normalised as in `Rewrite.run'`, refines the renamed left-hand
side.
-/
private theorem run'_renamed_rhs_refines {Typ} [DecidableEq Typ] {ε ε' : Env String Typ}
    {rw : DefiniteRewrite String Typ} {comb norm} {e_in e_out' e_out : ExprLow String Typ} :
    ε.subsetOf ε' →
    rw.input_expr.well_formed ε →
    rw.output_expr.well_formed ε' →
    [e| rw.output_expr, ε' ] ⊑ [e| rw.input_expr, ε ] →
    rw.input_expr.renamePorts comb = some e_in →
    rw.output_expr.renamePorts comb = some e_out' →
    e_out'.ensureIOUnmodified norm →
    e_out'.renamePorts norm = some e_out →
    [e| e_out, ε' ] ⊑ [e| e_in, ε' ] := by
  intro hsub hin_wf hout_wf href hin hout hio hnorm
  have hout'_wf := ExprLow.refines_renamePorts_well_formed hout hout_wf
  calc [e| e_out, ε' ]
      _ ⊑ [e| e_out', ε' ].renamePorts norm := by grind [ExprLow.refines_renamePorts_2']
      _ = [e| e_out', ε' ] := by grind [ExprLow.ensureIOUnmodified_correct]
      _ ⊑ [e| rw.output_expr, ε' ].renamePorts comb := by grind [ExprLow.refines_renamePorts_2']
      _ ⊑ [e| rw.input_expr, ε ].renamePorts comb := by grind [Module.refines_renamePorts]
      _ ⊑ [e| rw.input_expr, ε' ].renamePorts comb := by
        grind [Module.refines_renamePorts, ExprLow.refines_subset_left]
      _ ⊑ [e| e_in, ε' ] := by grind [ExprLow.refines_renamePorts_1', ExprLow.refines_subset_well_formed]

/-- The result of a successful verified `Rewrite.run'` implements the original graph. -/
private theorem run'_ok_implements {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] (env_well_formed : Env String Typ → Prop)
    {b} {ε_global : FinEnv String Typ} {g g' : ExprHigh String Typ} {e_g : ExprLow String Typ} {st st'}
    {rw : Rewrite String Typ} {elems types}
    (vrw : VerifiedRewrite env_well_formed rw.pattern (rw.rewrite types st.fresh_type) ε_global) :
    rw.pattern g = .ok (elems, types) →
    g.lower = some e_g →
    e_g.well_formed ε_global.toEnv →
    e_g.well_typed ε_global.toEnv →
    Rewrite.run' g rw b st = .ok g' st' →
    ∃ e', g'.lower = some e' ∧ e'.well_formed (vrw.ε_ext ∪ ε_global).toEnv ∧
      e'.well_typed (vrw.ε_ext ∪ ε_global).toEnv ∧
      [e| e', (vrw.ε_ext ∪ ε_global).toEnv ] ⊑ [e| e_g, ε_global.toEnv ] := by
  intro hpat hlower hwf hwt hrun
  obtain ⟨g₁, g₂, e_sub, mapping, comb, norm, e_in, e_out', e_out, hextract, hlower₁, hbeq, hin, hout, hio, hnorm,
    hpat_wf, e', hlower', himp⟩ := run'_ok_inversion hpat hlower hrun
  have hsub : ε_global.toEnv.subsetOf (vrw.ε_ext ∪ ε_global).toEnv := FinEnv.subset_of_union
  have hsub_ext : vrw.ε_ext.toEnv.subsetOf (vrw.ε_ext ∪ ε_global).toEnv := vrw.ε_compatible
  have hin_wf := run'_renamePorts_wf_rev vrw.lhs_locally_wf hin (hpat_wf hwf hwt).1
  have hout_wf := ExprLow.refines_subset_well_formed _ hsub_ext vrw.rhs_wf
  have hnew := run'_renamed_rhs_refines hsub hin_wf hout_wf (vrw.refinement hpat hextract hlower₁ hbeq) hin hout hio hnorm
  have hrhs_wt := vrw.rhs_wt
  have himp := himp (ε := (vrw.ε_ext ∪ ε_global).toEnv) <| by
    grind [ExprLow.Implements, ExprLow.subset_well_typed, ExprLow.renamePorts_well_typed2,
      ExprLow.refines_renamePorts_well_formed]
  have := himp (ExprLow.refines_subset_well_formed _ hsub hwf) (ExprLow.subset_well_typed _ hsub hwt)
  grind [ExprLow.refines_subset_right, Module.refines_transitive]

theorem run'_refines {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] (env_well_formed : Env String Typ → Prop) {b} {ε_global : FinEnv String Typ}
  {g g' : ExprHigh String Typ}
  {e_g : ExprLow String Typ}
  {st _st'}
  {rw : Rewrite String Typ}
  {elems types}
  {vrw : VerifiedRewrite env_well_formed rw.pattern (rw.rewrite types st.fresh_type) ε_global}:
  rw.pattern g = .ok (elems, types) →
  g.lower = some e_g →
  e_g.well_formed ε_global.toEnv →
  e_g.well_typed ε_global.toEnv →
  Rewrite.run' g rw b st = .ok g' _st' →
  [Ge| g', (vrw.ε_ext ∪ ε_global).toEnv ] ⊑ [Ge| g, ε_global.toEnv ] := by
  intro hpat hlower hwf hwt hrun
  obtain ⟨e', hlower', -, -, h⟩ := run'_ok_implements _ vrw hpat hlower hwf hwt hrun
  rw [ExprHigh.build_module_expr, ExprHigh.build_module, ExprHigh.build_module', hlower',
    ExprHigh.build_module_expr, ExprHigh.build_module, ExprHigh.build_module', hlower]
  simpa using h

/-- info: 'Graphiti.run'_refines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms run'_refines

theorem run'_preserves_well_formed {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] (env_well_formed : Env String Typ → Prop) {b} {ε_global : FinEnv String Typ}
  {g g' : ExprHigh String Typ}
  {e_g : ExprLow String Typ}
  {st _st'}
  {rw : Rewrite String Typ}
  {elems types}
  {vrw : VerifiedRewrite env_well_formed rw.pattern (rw.rewrite types st.fresh_type) ε_global}:
  rw.pattern g = .ok (elems, types) →
  g.lower = some e_g →
  e_g.well_formed ε_global.toEnv →
  e_g.well_typed ε_global.toEnv →
  Rewrite.run' g rw b st = .ok g' _st' →
  ∃ e_g', g'.lower = some e_g' ∧ e_g'.well_formed (vrw.ε_ext ∪ ε_global).toEnv := by
  intro hpat hlower hwf hwt hrun
  grind [run'_ok_implements _ vrw hpat hlower hwf hwt hrun]

theorem run'_preserves_well_typed {Typ : Type} [Key Typ] [DecidableEq Typ] [Repr Typ] (env_well_formed : Env String Typ → Prop) {b} {ε_global : FinEnv String Typ}
  {g g' : ExprHigh String Typ}
  {e_g : ExprLow String Typ}
  {st _st'}
  {rw : Rewrite String Typ}
  {elems types}
  {vrw : VerifiedRewrite env_well_formed rw.pattern (rw.rewrite types st.fresh_type) ε_global}:
  rw.pattern g = .ok (elems, types) →
  g.lower = some e_g →
  e_g.well_formed ε_global.toEnv →
  e_g.well_typed ε_global.toEnv →
  Rewrite.run' g rw b st = .ok g' _st' →
  ∃ e_g', g'.lower = some e_g' ∧ e_g'.well_typed (vrw.ε_ext ∪ ε_global).toEnv := by
  intro hpat hlower hwf hwt hrun
  grind [run'_ok_implements _ vrw hpat hlower hwf hwt hrun]

end RefinementCalc

end Graphiti
