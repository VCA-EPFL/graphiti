/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.LoopToValuesCorrect
public import Graphiti.Projects.CFG.Semantics.Adequacy

/-!
# Correctness of the lowering to values

The rewrites of `ToValues` are sound, so the dataflow graph over values implements the control-flow graph.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

variable {ge : Genv}

/-! ### Expressions -/

theorem Expr.map_eval_var {l : List Reg} {ρ : Nat → Val} : (l.map Expr.var).map (·.eval ρ) = l.map ρ := by
  simp [Expr.eval]

/-- The value of the expression for an operation refines the result of the operation. -/
theorem Expr.eval_ofOp {ge sp valid o args e v} {ρ : Nat → Val} (h : Expr.ofOp o args = some e)
    (hv : evalOperation ge sp valid o (args.map ρ) = some v) : v.Lessdef (e.eval ρ) := by
  unfold Expr.ofOp at h
  split at h
  case h_1 => cases h; cases hv; simp [Expr.eval]
  case h_2 => split at h <;> cases h <;> cases hv <;> exact .refl _
  all_goals cases h
  all_goals simpa [Expr.eval] using Operation.unit_eq hv

/-- An expression that is assigned by the second assignment is evaluated after the first one. -/
theorem assigned_assignSeq {u v : List (Reg × Expr)} {r : Reg} :
    assigned (assignSeq u v) r = (assigned v r).subst (assigned u) := by
  have hmap : ∀ v : List (Reg × Expr), (v.map fun p => (p.1, p.2.subst (assigned u))).lookup r
      = (v.lookup r).map (·.subst (assigned u)) := by
    intro v; induction v <;> grind
  have hfilter : ∀ u : List (Reg × Expr), (u.filter fun p => (v.lookup p.1).isNone).lookup r
      = if (v.lookup r).isNone then u.lookup r else none := by
    intro u; induction u <;> grind
  simp only [assigned, assignSeq, List.lookup_append, hmap, hfilter]
  cases v.lookup r <;> simp [Expr.subst, assigned]

theorem State.assign_eq {l} {s : State} : s.assign l = { s with regs := fun r => (assigned l r).eval s.regs } := rfl

theorem State.assign_assign {u v : List (Reg × Expr)} {s : State} :
    (s.assign u).assign v = s.assign (assignSeq u v) := by
  simp [State.assign_eq, assigned_assignSeq, Expr.eval_subst]

theorem State.assign_singleton {r e} {s : State} : s.assign [(r, e)] = s.set r (e.eval s.regs) := by
  simp [State.assign, State.set, funext_iff]
  grind [Expr.eval, Function.update_apply]

/-! ### The meaning of the new nodes -/

theorem sem_assignNode {l} : sem ge (assignNode l) = some ⟨_, StringModule.pure (State.assign l)⟩ := sem_assign

theorem sem_testNode {t : Condition × List Expr} :
    sem ge (testNode t) = some ⟨_, StringModule.pure fun s : State => t.1.unit (t.2.map (·.eval s.regs))⟩ := sem_test

/-- The size of the tuple is an argument, because it is often only equal to the length of the list by a theorem. -/
theorem sem_observeNode {es : List Expr} {n} (h : es.length = n) :
    sem ge (observeNode es) = some ⟨_, StringModule.pure (T := (Ty.tup n).denote × Mem) fun s : State =>
      (Tup.exprs n es s.regs, s.finalMem)⟩ := by
  subst h; exact sem_observe rfl

/-! ### The functions refine the instructions -/

namespace Instruction

/-- An operation is an assignment of its expression. -/
theorem Emits.assign {o args e d n s} (h : Expr.ofOp o args = some e) :
    Emits ge (.Iop o args d n) s (.goto 0 (s.assign [(d, e)])) := by
  cases he : evalOperation ge.toSymbols s.sp s.mem.valid o (args.map s.regs) with
  | none => exact .inr fun o' h' => by cases h'; simp_all
  | some v => exact .inl ⟨_, .op he, .goto (by grind [State.assign_singleton, Expr.eval_ofOp])⟩

/-- The value of a return and the memory without the stack frame.  Without a stack frame, the instruction is stuck. -/
theorem Emits.ret {r s v} (h : (r.elim .undef s.regs : Val).Lessdef v) :
    Emits ge (.Ireturn r) s (.ret v s.finalMem) := by
  by_cases hb : ∃ b, s.sp = .ptr b 0
  · obtain ⟨b, hb⟩ := hb
    simpa [State.finalMem, hb] using .inl ⟨_, .ret hb, .ret h⟩
  · exact .inr fun o' h' => by cases h'; simp_all

end Instruction

namespace ToValues

/-! ### Instructions -/

/-- A node with one output can be replaced by a function whose results the node may produce. -/
theorem replaceNode_sound {name lhs rhs p}
    (h : ∀ t, p t → (sem ge (lhs t)).isSome → ∃ (β : Type) (R : State → β → Prop) (f : State → β),
      sem ge (lhs t) = some ⟨_, (Token.node R).stringify⟩ ∧ sem ge (rhs t) = some ⟨_, StringModule.pure f⟩ ∧
      ∀ s, R s (f s)) : Sound ge (replaceNode name lhs rhs p) := by
  cfg_rewrite replaceNode 1
  obtain ⟨β, R, f, h₁, h₂, hR⟩ := h _ hp (isSome_of_well_formed hwf _ (by simp [ExprLow.ident_list]))
  clear hp hwf
  cfg_eval [h₁, h₂]
  simulation (fun p q => p = q)
  simp_all

theorem iop_sound : Sound ge iop :=
  replaceNode_sound fun t hp ht => by
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hp
    have hw := Instruction.wellFormed_of_isSome ht
    exact ⟨_, _, _, by simp [sem, Instruction.sem, hw]; rfl, sem_assignNode, fun _ => by simpa [he] using .assign he⟩

theorem inop_sound : Sound ge inop :=
  replaceNode_sound fun _ _ _ => ⟨_, _, _, rfl, sem_assignNode, fun _ => Instruction.Step.nop.emits⟩

theorem ireturn_sound : Sound ge ireturn :=
  replaceNode_sound fun t _ _ => ⟨_, _, _, rfl, sem_observeNode rfl, fun _ => .ret (by
    cases getIreturn t <;> simp [Tup.exprs, Tup.ofFn, Expr.eval])⟩

/-- As `TranslateNode.icond1_φ`, for a condition `p` on the whole state. -/
@[simp] def icond_φ (p : State → Bool) :
    (List State × List State) × List Bool × List State × List Bool → (Nat → List State) → Prop :=
  fun ⟨⟨fL, fR⟩, cq, vs, cs⟩ q =>
    cs ++ cq ++ fL.map p = (vs ++ fR).map p ∧ q 0 = (vs ++ fR).filter p ∧ q 1 = (vs ++ fR).filter (!p ·)

theorem icond_sound : Sound ge icond := by
  cfg_rewrite icond 1
  generalize getIcond _ = x at *
  obtain ⟨c, args, n₁, n₂⟩ := x
  have hc : args.length = c.arity := by
    simp only [ExprLow.well_formed, sem, Instruction.sem, Instruction.wellFormed] at hwf
    grind
  clear hp hwf
  cfg_eval [hc, sem_testNode, Expr.map_eval_var]
  have := fun s => Instruction.Emits.cond (ge := ge) (c := c) (args := args) (n₁ := n₁) (n₂ := n₂) (s := s)
  simulation (icond_φ fun s => c.unit (args.map s.regs))
  case hin => refine ⟨_, _, ⟨?_, this _⟩, ?_⟩ <;> split <;> simulation_simp []
  all_goals simulation_simp [branchPop_sorted]

/-! ### Sequences -/

/-- An assignment and the function that follows it are a single function. -/
theorem compose_sound {name lhs rhs}
    (h : ∀ u t, (sem ge (lhs t)).isSome → ∃ (β : Type) (f : State → β),
      sem ge (lhs t) = some ⟨_, StringModule.pure f⟩ ∧
      sem ge (rhs u t) = some ⟨_, StringModule.pure fun s : State => f (s.assign u)⟩) :
    Sound ge (compose name lhs rhs) := by
  cfg_rewrite compose 2
  have ht := isSome_of_well_formed hwf (lhs v[1].type) (by simp [ExprLow.ident_list])
  obtain ⟨β, f, h₁, h₂⟩ := h (getAssign v[0].type) _ ht
  clear hp hwf ht
  cfg_eval [sem_assignNode, h₁, h₂]
  simulation (fun p ⟨q₁, q₂⟩ => q₁ = [] ∧ q₂ = p) after (fun _ => [0])

theorem assignAssign_sound : Sound ge assignAssign :=
  compose_sound fun u t _ => ⟨_, _, sem_assignNode, by simp only [State.assign_assign, sem_assignNode]⟩

theorem assignObserve_sound : Sound ge assignObserve :=
  compose_sound fun u t _ => ⟨_, _, sem_observeNode rfl, by
    simp only [sem_observeNode (List.length_map _)]
    congr! 5
    exact Tup.ofFn_congr fun k hk => by simp [hk, Expr.eval_subst, State.assign_eq]⟩

/-! ### Loops -/

/-- A merge does not distinguish its inputs, so swapping its two inputs yields an identical module. -/
theorem swapMerge_sound : Sound ge swapMerge := by
  cfg_rewrite swapMerge 6
  clear hp hwf
  cfg_eval [sem_assignNode, sem_testNode, sem_observeNode rfl]
  apply Module.refines_reflexive

/-! ### The pass -/

theorem all_sound : all.All (Sound ge) :=
  ⟨⟨⟨⟨iop_sound, inop_sound⟩, ireturn_sound⟩, icond_sound⟩, ⟨assignAssign_sound, assignObserve_sound⟩,
    swapMerge_sound, loopToValues_sound, assignAssign_sound, assignObserve_sound⟩

end ToValues

/-- The lowering to values produces a graph that implements the control-flow graph. -/
theorem lowerToValues_correct {g g' : ExprHigh String DFGandCFG} {st st'}
    (hg : Meaningful ge g) (h : lowerToValues g st = .ok g' st') : Implements ge g' g := by
  simp only [lowerToValues, bind_ok] at h
  obtain ⟨g₀, _, h₀, g₁, _, h₁, ⟨⟩⟩ := h
  obtain rfl := IndexedGraph.graph_of (ofOption_eq_ok h₀).1
  exact exec_implements (all_low ToValues.all_sound) hg h₁

/-- info: 'Graphiti.CFG.lowerToValues_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lowerToValues_correct

/-- The generated dataflow graph over values only returns results that the RTL semantics reaches, as in
`lowerToDFG_returns`. -/
theorem lowerToValues_returns {g g' : ExprHigh String DFGandCFG} {f : Function}
    {L : Labels} {s : State} {p q σ v σ' st st'} (hf : L.check f g) (hg : Meaningful ge g)
    (h : lowerToValues g st = .ok g' st') (hq : L.outs q = none)
    (hr : Run [Ge| g', sem ge ] (fun p' d => p' = p ∧ d = ⟨State, s⟩) σ)
    (ho : ([Ge| g', sem ge ].outputs.getIO q).2 σ v σ') :
    ∃ r : Val × Mem, (⟨_, v⟩ : Token.Data) = ⟨Val × Mem, r⟩ ∧ f.Reaches ge (L.ins p, s) (.inr r) :=
  (lowerToValues_correct hg h).returns hf hq hr ho

/-- info: 'Graphiti.CFG.lowerToValues_returns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms lowerToValues_returns

end Graphiti.CFG
