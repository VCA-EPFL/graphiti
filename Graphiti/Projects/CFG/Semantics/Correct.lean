/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Mathlib.SetTheory.Cardinal.Order
public import Graphiti.Projects.CFG.Semantics.Token
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriterLemmas
public import Graphiti.Core.RewriteTree

/-!
# Correctness of rewrites under a fixed semantics

The type of a node determines its meaning, so there is a single environment `sem` for all graphs.  A rewrite is
`Sound` if its right-hand side refines its left-hand side under `sem`.  `Sound.verified` turns this into a
`VerifiedRewrite`, and `exec_implements` shows that running any tree of sound rewrites refines the graph.
-/

@[expose] public section

namespace Graphiti.CFG

variable {ge : Genv}

/-! ### Finite parts of the semantics -/

/--
The keys of an environment have to be ordered.  It is not relevant how the node types are ordered, because the semantics is
never evaluated, so we can choose any order.
-/
noncomputable instance : Key DFGandCFG :=
  letI := Classical.decRel (WellOrderingRel (α := DFGandCFG))
  letI := linearOrderOfSTO (WellOrderingRel (α := DFGandCFG))
  { lawful := ⟨compare_eq_iff_eq.mp⟩ }

/-- The part of the semantics that gives a meaning to the node types `l`. -/
noncomputable def semOn (ge : Genv) (l : List DFGandCFG) : FinEnv String DFGandCFG :=
  .ofList (l.filterMap fun t => (sem ge t).map (t, ·))

theorem semOn_find (l : List DFGandCFG) (t : DFGandCFG) :
    (semOn ge l).toEnv t = if t ∈ l then sem ge t else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [semOn, FinEnv.toEnv, List.filterMap_cons] at ih ⊢
    cases h : sem ge a <;> by_cases a = t <;> simp_all <;> grind

theorem semOn_subset (l : List DFGandCFG) : (semOn ge l).toEnv.subsetOf (sem ge) := by
  intro t m h
  grind [semOn_find]

/-- The meaning of an expression only depends on the node types that occur in it. -/
theorem build_module_interface_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) : e.build_module_interface ε = e.build_module_interface ε' := by
  induction e <;> simp_all [ExprLow.build_module_interface, ExprLow.ident_list]

theorem well_formed_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) (hwf : e.well_formed ε) : e.well_formed ε' := by
  induction e <;> simp_all [ExprLow.well_formed, ExprLow.ident_list]

theorem well_typed_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) (hwt : e.well_typed ε) : e.well_typed ε' := by
  induction e <;> simp_all [ExprLow.well_typed, ExprLow.ident_list] <;> grind [build_module_interface_congr]

/-- Every node of a well-formed expression has a meaning. -/
theorem isSome_of_well_formed {ε : Env String DFGandCFG} {e : ExprLow String DFGandCFG} (h : e.well_formed ε) :
    ∀ t ∈ e.ident_list, (ε t).isSome := by
  induction e <;> simp_all [ExprLow.well_formed, ExprLow.ident_list] <;> grind

/-- Two parts of the semantics agree with each other. -/
theorem subset_union_of_subset_sem {ε₁ ε₂ : FinEnv String DFGandCFG} (h₁ : ε₁.toEnv.subsetOf (sem ge))
    (h₂ : ε₂.toEnv.subsetOf (sem ge)) : ε₂.toEnv.subsetOf (ε₂ ∪ ε₁).toEnv := by
  intro t m h
  have := h₁ t
  have := h₂ t
  rw [FinEnv.union_eq]
  simp only [Env.union]
  cases h' : ε₁.toEnv t <;> grind

theorem union_subset_sem {ε₁ ε₂ : FinEnv String DFGandCFG} (h₁ : ε₁.toEnv.subsetOf (sem ge))
    (h₂ : ε₂.toEnv.subsetOf (sem ge)) : (ε₂ ∪ ε₁).toEnv.subsetOf (sem ge) := by
  intro t m h
  have := h₁ t
  have := h₂ t
  rw [FinEnv.union_eq] at h
  simp only [Env.union] at h
  cases h' : ε₁.toEnv t <;> grind

/-! ### Matching -/

/-- The nodes found by the matcher satisfy the predicate of the rewrite. -/
theorem defaultMatcher_ok {pat g : ExprHigh String DFGandCFG} {pred cmp sub types}
    (h : defaultMatcher pat pred cmp g = .ok (sub, types)) : ∃ v, pred v ∧ types = v.map (·.type) := by
  simp only [defaultMatcher, defaultMatcher.search, ExprHigh.lookup, Elements.findSome?_ofList] at h
  split at h <;> try contradiction
  next hm =>
  split at hm <;> try contradiction
  obtain ⟨_, _, hx⟩ := List.exists_of_findSome?_eq_some hm
  grind [Option.bind_eq_some_iff, Option.filter_eq_some_iff]

/-! ### Sound rewrites -/

namespace RewriteHigh'

variable (rw : RewriteHigh String DFGandCFG)

def lhsLow (l : Vector DFGandCFG rw.params) (n : DFGandCFG) : ExprLow String DFGandCFG :=
  (rw.lhs l n).lower.getD default

def rhsLow (l : Vector DFGandCFG rw.params) (n : DFGandCFG) : ExprLow String DFGandCFG :=
  (rw.rhs l n).lower.getD default

end RewriteHigh'

open RewriteHigh'

/--
A rewrite is sound if its right-hand side refines its left-hand side, whenever the predicate of the rewrite holds and the
left-hand side has a meaning.
-/
structure Sound (ge : Genv) (rw : RewriteHigh String DFGandCFG) : Prop where
  locally_wf l n : (lhsLow rw l n).locally_wf
  sound (v : Vector (Graphiti.Node String DFGandCFG) rw.params) (n : DFGandCFG) :
    rw.predicate v →
    (lhsLow rw (v.map (·.type)) n).well_formed (sem ge) →
    (rhsLow rw (v.map (·.type)) n).well_formed (sem ge) ∧
    (rhsLow rw (v.map (·.type)) n).well_typed (sem ge) ∧
    [e| rhsLow rw (v.map (·.type)) n, sem ge ] ⊑ [e| lhsLow rw (v.map (·.type)) n, sem ge ]

/-- A sound rewrite can be applied to fewer nodes. -/
theorem Sound.restrict {rw : RewriteHigh String DFGandCFG} (h : Sound ge rw) (p) : Sound ge (rw.restrict p) where
  locally_wf := h.locally_wf
  sound v n hp := h.sound v n (Bool.and_elim_right hp)

/-- Soundness does not depend on the name of the rewrite. -/
theorem Sound.rename {rw : RewriteHigh String DFGandCFG} (h : Sound ge rw) (name) : Sound ge { rw with name := name } where
  locally_wf := h.locally_wf
  sound := h.sound

/-- The rewrite of a successful match is an instance of the rules with nodes that satisfy the predicate. -/
theorem lower_pattern {rw : RewriteHigh String DFGandCFG} {g sub types} (n : DFGandCFG)
    (h : rw.lower.pattern g = .ok (sub, types)) :
    ∃ v : Vector (Graphiti.Node String DFGandCFG) rw.params, rw.predicate v ∧
      rw.lower.rewrite types n = ⟨lhsLow rw (v.map (·.type)) n, rhsLow rw (v.map (·.type)) n⟩ := by
  obtain ⟨v, hv, rfl⟩ := defaultMatcher_ok h
  have cast {m} (h : rw.params = m) (v : Vector (Graphiti.Node String DFGandCFG) m) (hv : (h ▸ rw.predicate) v) :
      ∃ v' : Vector (Graphiti.Node String DFGandCFG) rw.params, rw.predicate v' ∧
        (h ▸ v.map (·.type) : Vector DFGandCFG rw.params) = v'.map (·.type) := by
    subst h; grind
  obtain ⟨v', hv', h'⟩ := cast rw.well_formed v hv
  refine ⟨v', hv', by simp [RewriteHigh.lower, create_rewrite, lhsLow, rhsLow, ← h']⟩

/-- A lowered rewrite is sound if every replacement that is returned for a match is sound.  The pattern can be arbitrary,
for example it can restrict the match to a region of the graph. -/
def SoundLow (ge : Genv) (rw : Rewrite String DFGandCFG) : Prop :=
  ∀ g sub types n, rw.pattern g = .ok (sub, types) →
    (rw.rewrite types n).input_expr.locally_wf ∧
    ((rw.rewrite types n).input_expr.well_formed (sem ge) →
      (rw.rewrite types n).output_expr.well_formed (sem ge) ∧
      (rw.rewrite types n).output_expr.well_typed (sem ge) ∧
      [e| (rw.rewrite types n).output_expr, sem ge ] ⊑ [e| (rw.rewrite types n).input_expr, sem ge ])

theorem Sound.low {rw : RewriteHigh String DFGandCFG} (hs : Sound ge rw) : SoundLow ge rw.lower := by
  intro g sub types n hp
  obtain ⟨v, hv, hr⟩ := lower_pattern n hp
  rw [hr]
  grind [hs.locally_wf, hs.sound]

/-- The pattern of a sound rewrite may be run on another graph. -/
theorem SoundLow.of_pattern {rw : Rewrite String DFGandCFG} (hs : SoundLow ge rw) {pattern search hs'}
    (h : ∀ g r, pattern g = .ok r → ∃ g', rw.pattern g' = .ok r) : SoundLow ge (rw.withPattern pattern search hs') := by
  intro g sub types n hp
  obtain ⟨g', hp'⟩ := h _ _ hp
  apply hs g' sub types n hp'

/-- A sound rewrite is a `VerifiedRewrite` for every environment that is part of the semantics. -/
noncomputable def SoundLow.verified {rw : Rewrite String DFGandCFG} (hs : SoundLow ge rw) {ε : FinEnv String DFGandCFG}
    (hε : ε.toEnv.subsetOf (sem ge)) {g sub types n} (hp : rw.pattern g = .ok (sub, types))
    (hwf : (rw.rewrite types n).input_expr.well_formed ε.toEnv) :
    VerifiedRewrite (Env.subsetOf · (sem ge)) rw.pattern (rw.rewrite types n) ε :=
  have h := (hs _ _ _ n hp).2 (ExprLow.refines_subset_well_formed _ hε hwf)
  have hl : ∀ t ∈ (rw.rewrite types n).output_expr.ident_list,
      sem ge t = (semOn ge (rw.rewrite types n).output_expr.ident_list).toEnv t := by grind [semOn_find]
  have hc := subset_union_of_subset_sem hε (semOn_subset (rw.rewrite types n).output_expr.ident_list)
  { ε_ext := semOn ge (rw.rewrite types n).output_expr.ident_list
    ε_ext_wf := semOn_subset _
    ε_compatible := hc
    rhs_wf := well_formed_congr hl h.1
    rhs_wt := well_typed_congr hl h.2.1
    lhs_locally_wf := ExprLow.well_formed_implies_wf_locally hwf
    refinement := fun _ _ _ _ => ExprLow.refines_subset₂ _ _ _ _ (union_subset_sem hε (semOn_subset _)) hε
      (ExprLow.refines_subset_well_formed _ hc (well_formed_congr hl h.1)) hwf h.2.2 }

/-! ### Graphs -/

/-- Every node of the graph has a meaning and the ports of its connections agree. -/
def Meaningful (ge : Genv) (g : ExprHigh String DFGandCFG) : Prop :=
  ∃ e, g.lower = some e ∧ e.well_formed (sem ge) ∧ e.well_typed (sem ge)

/-- The graph `g'` implements the graph `g`. -/
structure Implements (ge : Genv) (g' g : ExprHigh String DFGandCFG) : Prop where
  meaningful : Meaningful ge g'
  refines : [Ge| g', sem ge ] ⊑ [Ge| g, sem ge ]

theorem Implements.refl {g} (h : Meaningful ge g) : Implements ge g g := ⟨h, Module.refines_reflexive⟩

theorem Implements.trans {g₁ g₂ g₃} (h₁ : Implements ge g₁ g₂) (h₂ : Implements ge g₂ g₃) : Implements ge g₁ g₃ :=
  ⟨h₁.1, Module.refines_transitive _ h₁.2 h₂.2⟩

/-- The refinement of graphs does not depend on which part of the semantics is used. -/
theorem refines_of_subset {ε ε' : Env String DFGandCFG} {g g' : ExprHigh String DFGandCFG} {e e'}
    (hε : ε.subsetOf (sem ge)) (hε' : ε'.subsetOf (sem ge)) (hl : g.lower = some e) (hl' : g'.lower = some e')
    (hwf : e.well_formed ε) (hwf' : e'.well_formed ε') (h : [Ge| g', ε' ] ⊑ [Ge| g, ε ]) :
    [Ge| g', sem ge ] ⊑ [Ge| g, sem ge ] := by
  dsimp only [ExprHigh.build_module_expr, ExprHigh.build_module, ExprHigh.build_module'] at h ⊢
  rw [hl, hl'] at h ⊢
  apply ExprLow.refines_subset _ _ _ _ hε' hε hwf' hwf h

/-- One application of a sound rewrite. -/
theorem SoundLow.run' {rw : Rewrite String DFGandCFG} (hs : SoundLow ge rw) {g g' b st st'} (hg : Meaningful ge g)
    (hr : Rewrite.run' g rw b st = .ok g' st') : Implements ge g' g := by
  obtain ⟨e, hl, hwf, hwt⟩ := hg
  obtain ⟨⟨sub, types⟩, hp⟩ := run'_implies_pattern hr
  have hsub := semOn_subset (ge := ge) e.ident_list
  have hc : ∀ t ∈ e.ident_list, sem ge t = (semOn ge e.ident_list).toEnv t := by grind [semOn_find]
  replace hwf := well_formed_congr hc hwf
  replace hwt := well_typed_congr hc hwt
  let vrw := hs.verified hsub hp (run'_implies_wf_lhs hp hl hwf hwt hr rfl (hs _ _ _ _ hp).1)
  have hsub' := union_subset_sem hsub vrw.ε_ext_wf
  obtain ⟨e', hl', hwf'⟩ := run'_preserves_well_formed _ (vrw := vrw) hp hl hwf hwt hr
  obtain ⟨e'', hl'', hwt'⟩ := run'_preserves_well_typed _ (vrw := vrw) hp hl hwf hwt hr
  obtain rfl : e' = e'' := by grind
  exact ⟨⟨e', hl', ExprLow.refines_subset_well_formed _ hsub' hwf', ExprLow.subset_well_typed _ hsub' hwt'⟩,
    refines_of_subset hsub hsub' hl hl' hwf hwf' (run'_refines _ (vrw := vrw) hp hl hwf hwt hr)⟩

/-! ### Trees of rewrites -/

theorem all_low {r : RWTree (RewriteHigh String DFGandCFG)} (hr : r.All (Sound ge)) :
    (RewriteHigh.lower <$> r).All (SoundLow ge) := RWTree.all_map (fun _ => Sound.low) hr

/-- One application of a sound rewrite, which returns the original graph if the pattern does not match. -/
theorem SoundLow.tryRun {rw : Rewrite String DFGandCFG} (hs : SoundLow ge rw) {g : IndexedGraph DFGandCFG} {r b st st'}
    (hg : Meaningful ge g.graph) (hr : rw.tryRun g b st = .ok r st') : Implements ge (getVal r).graph g.graph := by
  cases r with
  | inl g' => apply hs.run' hg (run'_eq_ok.mpr ⟨g, g', rfl, rfl, hr⟩)
  | inr g' => rw [tryRun_inr hr]; apply Implements.refl hg

/-- Running a tree of sound rewrites preserves the graph `f g` that the state `g` stands for. -/
theorem computeUnderSum_implements {β} {r : RWTree (Rewrite String DFGandCFG)} (hr : r.All (SoundLow ge))
    (f : β → ExprHigh String DFGandCFG) {run : β → Rewrite String DFGandCFG → RewriteResult String DFGandCFG (β ⊕ β)}
    (hrun : ∀ g rw s r s', SoundLow ge rw → Meaningful ge (f g) → run g rw s = .ok r s' → Implements ge (f (getVal r)) (f g))
    {fuel g g' st st'} (hg : Meaningful ge (f g))
    (h : computeUnderSum (fun g => r.execFuel run fuel g) g st = .ok g' st') : Implements ge (f g') (f g) := by
  simp only [computeUnderSum, Functor.map, EStateM.map] at h
  split at h <;> simp only [EStateM.Result.ok.injEq, reduceCtorEq] at h
  obtain ⟨rfl, rfl⟩ := h
  rename_i h
  exact RWTree.execFuel_invariant (fun g' => Implements ge (f g') (f g))
    (fun g₁ rw s r s' hs hg₁ h => (hrun _ _ _ _ _ hs hg₁.1 h).trans hg₁) _ _ _ _ _ _ hr (.refl hg) h

/-- Running a tree of sound rewrites produces a graph that implements the original graph. -/
theorem exec_implements {r : RWTree (Rewrite String DFGandCFG)} (hr : r.All (SoundLow ge)) {g g' : IndexedGraph DFGandCFG}
    {st st'} (hg : Meaningful ge g.graph) (h : r.exec g st = .ok g' st') : Implements ge g'.graph g.graph :=
  computeUnderSum_implements hr (·.graph) (fun _ _ _ _ _ hs hg h => hs.tryRun hg h) hg h

/-- info: 'Graphiti.CFG.exec_implements' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms exec_implements

/-- `e` is well-typed and has the inputs `ins` and the outputs `outs`. -/
structure Typed (ε : Env String DFGandCFG) (e : ExprLow String DFGandCFG) (ins outs : PortMap String Type) : Prop where
  well_typed : e.well_typed ε
  interface : e.build_module_interface ε = some ⟨ins, outs⟩

/-- A connection only needs the types of its two ports, so the interface is computed once for the whole graph. -/
theorem Typed.connect {ε e ins outs ins' outs' c T} (h : Typed ε e ins outs) (hi : ins[c.input]? = some T)
    (ho : outs[c.output]? = some T) (hi' : ins.erase c.input = ins') (ho' : outs.erase c.output = outs') :
    Typed ε (.connect c e) ins' outs' where
  well_typed := ⟨h.well_typed, _, T, h.interface, hi, ho⟩
  interface := by simp [ExprLow.build_module_interface, h.interface, hi', ho']

theorem bind_ok {ε σ α β} {x : EStateM ε σ α} {f : α → EStateM ε σ β} {s s' b} :
    (x >>= f) s = .ok b s' ↔ ∃ a s₁, x s = .ok a s₁ ∧ f a s₁ = .ok b s' := by
  simp only [bind, EStateM.bind]; grind

theorem ofMatch_ok {β γ δ msg} [Key β] {x : δ ⊕ δ} {s : RewriteState β γ} {a s'} (h : ofMatch msg x s = .ok a s') : getVal x = a := by
  cases x <;> cases h; rfl

theorem foldlM_implements {α} {g g' : IndexedGraph DFGandCFG}
    {f : IndexedGraph DFGandCFG → α → RewriteResult String DFGandCFG (IndexedGraph DFGandCFG)}
    (hf : ∀ g x st g' st', Meaningful ge g.graph → f g x st = .ok g' st' → Implements ge g'.graph g.graph) {l : List α} {st st'}
    (hg : Meaningful ge g.graph) (h : l.foldlM f g st = .ok g' st') : Implements ge g'.graph g.graph := by
  induction l generalizing g st with
  | nil => simp_all [pure, EStateM.pure, Implements.refl]
  | cons x l ih =>
    simp only [List.foldlM_cons, bind_ok] at h
    obtain ⟨g₁, _, h₁, h₂⟩ := h
    have i₁ := hf _ _ _ _ _ hg h₁
    have i₂ := ih i₁.1 h₂
    grind [Implements.trans]

end Graphiti.CFG
