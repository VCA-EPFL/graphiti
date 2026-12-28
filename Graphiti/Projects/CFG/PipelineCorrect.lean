/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.LowerToDFG
public import Graphiti.Projects.CFG.CFGNodeToDFGNodeCorrect
public import Graphiti.Projects.CFG.MoveRWCorrect
public import Graphiti.Projects.CFG.NormalizeCorrect
public import Graphiti.Projects.CFG.NormalizeLoopCorrect
public import Graphiti.Projects.CFG.Semantics.Adequacy

/-!
# Correctness of the lowering of a CFG to a DFG

The generation of pure nodes asks an external oracle which rewrites to apply.  The oracle does not have to be trusted:
`mapToRewriteHigh_sound` shows that every rewrite it can return is sound, so the graph that is produced implements the
original graph for any answer of the oracle.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

variable {ge : Genv} {oracle : Oracle} {g g' : IndexedGraph DFGandCFG}

theorem ofStep_ok {β γ δ optional msg} {x : δ ⊕ δ} {s : RewriteState β γ} {a s'}
    (h : ofStep optional msg x s = .ok a s') : getVal x = a := by
  cases optional <;> cases x <;> cases h <;> rfl

attribute [local grind →] Implements.trans

/-! ### Rewrites that are applied to a region -/

theorem preprocessRewrites_sound {slice} : (preprocessRewrites slice).All (SoundLow ge) := by
  refine RWTree.all_map (p := Sound ge) (r := .seq nodesToPure forkToPure)
    (fun rw hs => hs.low.of_pattern fun g r h => ?_) ⟨nodesToPure_sound, forkToPure_pass_sound⟩
  dsimp only [matchInRegion] at h
  cases h' : g.lookup.extract ((regionToNodes g.lookup slice).getD []) <;>
    simp_all [ofOption', bind, Except.bind]
  grind

/-! ### Reducing the joins and splits -/

theorem rewriteAndUpd_implements {α} {upd : AssocList String (Option String) → α → RewriteResult String DFGandCFG α}
    {ru : IndexedGraph DFGandCFG × α} {r rw st st'} (hs : SoundLow ge rw) (hg : Meaningful ge ru.1.graph)
    (h : rewriteAndUpd upd ru rw st = .ok r st') : Implements ge (getVal r).1.graph ru.1.graph := by
  simp only [rewriteAndUpd, bind_ok] at h
  obtain ⟨x, _, hx, h⟩ := h
  have i := hs.tryRun hg hx
  cases x with
  | inl =>
    obtain ⟨_, _, _, h⟩ := bind_ok.mp h
    cases h; exact i
  | inr => cases h; exact i

theorem execUpd_implements {α} {upd : AssocList String (Option String) → α → RewriteResult String DFGandCFG α}
    {ru ru' : IndexedGraph DFGandCFG × α} {r : RWTree (Rewrite String DFGandCFG)} {st st'} (hr : r.All (SoundLow ge))
    (hg : Meaningful ge ru.1.graph) (h : r.execUpd upd ru st = .ok ru' st') : Implements ge ru'.1.graph ru.1.graph :=
  computeUnderSum_implements hr (·.1.graph) (fun _ _ _ _ _ => rewriteAndUpd_implements) hg h

/-- The equation that Lean generates for this definition times out. -/
theorem applySteps_cons {α} [Repr α] {rewrite : α → Rewrite String DFGandCFG} {optional upd norm a ls fuel} :
    applySteps rewrite optional upd norm g (a :: ls) (fuel + 1) = (do
      let r ← rewriteAndUpd upd (g, ls) (rewrite a) >>= ofStep (optional a) s!"could not apply {repr a}"
      let (g, ls) ← norm.execUpd upd r
      applySteps rewrite optional upd norm g ls fuel) := rfl

theorem applySteps_implements {α} [Repr α] {rewrite : α → Rewrite String DFGandCFG} {optional upd}
    {norm : RWTree (Rewrite String DFGandCFG)} (hr : ∀ a, SoundLow ge (rewrite a)) (hn : norm.All (SoundLow ge))
    {ls fuel st st'} (hg : Meaningful ge g.graph)
    (h : applySteps rewrite optional upd norm g ls fuel st = .ok g' st') : Implements ge g'.graph g.graph := by
  induction fuel generalizing g ls st with
  | zero => cases h
  | succ fuel ih =>
    cases ls with
    | nil => cases h; grind [Implements.refl]
    | cons a ls =>
      simp only [applySteps_cons, bind_ok] at h
      obtain ⟨ru₁, _, ⟨_, _, h₁, h₁'⟩, ⟨g₂, ls₂⟩, _, h₂, h₃⟩ := h
      have i₁ := rewriteAndUpd_implements (hr a) hg h₁
      rw [ofStep_ok h₁'] at i₁
      have i₂ := execUpd_implements hn i₁.1 h₂
      grind [Implements]

theorem reduceJoins_implements {slice fuel st st'} (hg : Meaningful ge g.graph)
    (h : reduceJoins slice fuel g st = .ok g' st') : Implements ge g'.graph g.graph := by
  induction fuel generalizing g st with
  | zero => simp_all [reduceJoins, pure, EStateM.pure, Implements.refl]
  | succ fuel ih =>
    simp only [reduceJoins] at h
    generalize List.findSome? _ _ = steps at h
    cases steps
    · simp_all [pure, EStateM.pure, Implements.refl]
    · simp only [bind_ok] at h
      obtain ⟨g₁, _, h₁, h₂⟩ := h
      have i₁ := applySteps_implements (fun s => (step_sound s).low) (all_low composePure_sound) hg h₁
      grind [Implements]

theorem joinSplitReduction_implements {slice fuel st st'} (hg : Meaningful ge g.graph)
    (h : joinSplitReduction oracle fuel g slice st = .ok g' st') : Implements ge g'.graph g.graph := by
  induction fuel generalizing g st with
  | zero => simp [joinSplitReduction] at h
  | succ fuel ih =>
    simp only [joinSplitReduction, bind_ok] at h
    obtain ⟨_, _, _, h⟩ := h
    split at h
    · simp_all [pure, EStateM.pure, Implements.refl]
    · simp only [bind_ok] at h
      obtain ⟨res, _, _, h⟩ := h
      split at h
      · simp only [bind_ok] at h
        obtain ⟨g₁, _, h₁, h₂⟩ := h
        have i₁ := applySteps_implements (fun js => (mapToRewriteHigh_sound js).low) (all_low normPure_sound) hg h₁
        grind [Implements]
      · simp_all [pure, EStateM.pure, Implements.refl]

theorem generatePure_implements {slices st st'} (hg : Meaningful ge g.graph)
    (h : generatePure oracle g slices st = .ok g' st') : Implements ge g'.graph g.graph := by
  simp only [generatePure, bind_ok] at h
  obtain ⟨g₁, _, h₁, g₂, _, h₂, g₃, _, h₃, g₄, _, h₄, h₅⟩ := h
  have i₁ := foldlM_implements (fun _ _ _ _ _ => exec_implements preprocessRewrites_sound) hg h₁
  have i₂ := exec_implements (all_low normPure_sound) i₁.1 h₂
  have i₃ := foldlM_implements (fun _ _ _ _ _ => reduceJoins_implements) i₂.1 h₃
  have i₄ := exec_implements (all_low normPure_sound) i₃.1 h₄
  have i₅ := foldlM_implements (fun _ _ _ _ _ _ h => by
    split at h
    · simp_all [pure, EStateM.pure, Implements.refl]
    · grind [joinSplitReduction_implements]) i₄.1 h₅
  grind

/-- Generating the pure nodes of a sound rewrite, and then applying it, produces a graph that implements the original
graph. -/
theorem runWithPure_implements {rw : RewriteHigh String DFGandCFG} (hs : Sound ge rw) {node insts st st'} (hg : Meaningful ge g.graph)
    (h : runWithPure (generatePure oracle) rw node insts g st = .ok g' st') : Implements ge g'.graph g.graph := by
  simp only [runWithPure, bind_ok] at h
  obtain ⟨g₁, _, h₁, h₂⟩ := h
  have i₁ := generatePure_implements hg h₁
  have i₂ := foldlM_implements (fun _ _ _ _ _ hg h => by
    obtain ⟨_, _, h, h'⟩ := bind_ok.mp h
    exact ofMatch_ok h' ▸ (hs.restrict _).low.tryRun hg h) i₁.1 h₂
  grind

/-! ### The whole lowering -/

/-- The lowering is correct for every answer of the oracle. -/
theorem lowerToDFG_correct {g g' : ExprHigh String DFGandCFG} {st st'} (hg : Meaningful ge g) (h : lowerToDFG oracle g st = .ok g' st') :
    Implements ge g' g := by
  simp only [lowerToDFG, bind_ok] at h
  obtain ⟨g₀, _, h₀, g₁, _, h₁, g₂, _, h₂, g₃, _, h₃, g₄, _, h₄, g₅, _, h₅, ⟨⟩⟩ := h
  obtain rfl := IndexedGraph.graph_of (ofOption_eq_ok h₀).1
  have i₁ := TranslateNode.translate_correct hg h₁
  have i₂ := MoveRW.move_rw_correct i₁.1 h₂
  have i₃ := runWithPure_implements MoveRW.normalize_rw_sound i₂.1 h₃
  have i₄ := runWithPure_implements MoveRW.normalize_loop_rw_sound i₃.1 h₄
  have i₅ := runWithPure_implements MoveRW.normalize_loop_rw2_sound i₄.1 h₅
  grind

/-- info: 'Graphiti.CFG.lowerToDFG_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lowerToDFG_correct

/--
The generated DFG computes the function `f`.  Its inputs are states `s` at the input `p`, whose program counter is `pc`.
Then every value that it returns is a result that the RTL semantics reaches from `(pc, s)`.
-/
theorem lowerToDFG_returns {g g' : ExprHigh String DFGandCFG} {f : Function} {L : Labels} {s : State} {p q σ v σ' st st'} (hf : L.check f g)
    (hg : Meaningful ge g) (h : lowerToDFG oracle g st = .ok g' st') (hq : L.outs q = none)
    (hr : Run [Ge| g', sem ge ] (fun p' d => p' = p ∧ d = ⟨State, s⟩) σ)
    (ho : ([Ge| g', sem ge ].outputs.getIO q).2 σ v σ') :
    ∃ r : Val × Mem, (⟨_, v⟩ : Token.Data) = ⟨Val × Mem, r⟩ ∧ f.Reaches ge (L.ins p, s) (.inr r) :=
  (lowerToDFG_correct hg h).returns hf hq hr ho

/-- info: 'Graphiti.CFG.lowerToDFG_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lowerToDFG_returns

end Graphiti.CFG
