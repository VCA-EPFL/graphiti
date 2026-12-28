/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.ToValues
public import Graphiti.Projects.CFG.Semantics.Refinement

/-!
# Correctness of the translation of loops over states to loops over values

The loop over states can hold many states at once, and its `merge` may continue with any of them.  The loop over values
takes a new value only after the previous one has left the loop, so its results are in the order of the inputs.  The
simulation therefore keeps all states without an output in the `merge` of the specification, and runs the whole loop for
the oldest of them when the implementation produces an output.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.ToValues

namespace LoopToValues

/-! ### Reading the live registers -/

/-- An expression over the registers `regs` can read them from the tuple of their values. -/
theorem eval_atPositions {regs : List Reg} {ρ} {e : Expr} (h : ∀ r ∈ e.vars, r ∈ regs) :
    (atPositions regs e).eval (Tup.get regs.length (Tup.exprs regs.length (regs.map .var) ρ)) = e.eval ρ := by
  rw [atPositions, Expr.eval_subst]
  refine Expr.eval_congr fun r hr => ?_
  have := List.idxOf_lt_length_of_mem (h r hr)
  simp [Expr.eval, Tup.exprs, this]

/--
The functions of the two loops.  The test, the body and the exit only depend on the live registers `rd s`, so the
functions `t`, `f` and `e` on tuples compute the same as those on states.
-/
theorem sem_loop {ge} {c : Condition × List Expr} {l es} {regs : List Reg}
    (h : (c.2 ++ es ++ regs.map (assigned l)).all (·.vars.all (· ∈ regs))) :
    ∃ (rd : State → (Ty.tup regs.length).denote) (t : _ → Bool) (f : _ → (Ty.tup regs.length).denote)
      (e : _ → (Ty.tup es.length).denote),
      sem ge (.dfg (.pure .state (.prod (.tup regs.length) .mem) (.observe (regs.map .var)))) =
        some ⟨_, StringModule.pure fun s => (rd s, s.finalMem)⟩ ∧
      sem ge (.dfg (.pure (.tup regs.length) .bool (.testN regs.length c.1 (c.2.map (atPositions regs))))) =
        some ⟨_, StringModule.pure t⟩ ∧
      sem ge (.dfg (.pure (.tup regs.length) (.tup regs.length)
        (.exprs regs.length (regs.map (atPositions regs <| assigned l ·))))) = some ⟨_, StringModule.pure f⟩ ∧
      sem ge (.dfg (.pure (.tup regs.length) (.tup es.length) (.exprs regs.length (es.map (atPositions regs))))) =
        some ⟨_, StringModule.pure e⟩ ∧
      sem ge (.dfg (.pure .state .bool (.test c.1 c.2))) = some ⟨_, StringModule.pure fun s => t (rd s)⟩ ∧
      sem ge (.dfg (.pure .state (.prod (.tup es.length) .mem) (.observe es))) =
        some ⟨_, StringModule.pure fun s => (e (rd s), s.finalMem)⟩ ∧
      ∀ s, f (rd s) = rd (s.assign l) := by
  simp only [List.all_append, List.all_map, Bool.and_eq_true, List.all_eq_true, Function.comp_apply,
    decide_eq_true_eq] at h
  obtain ⟨⟨hc, he⟩, hf⟩ := h
  refine ⟨fun s => Tup.exprs regs.length (regs.map .var) s.regs,
    fun x => c.1.unit ((c.2.map (atPositions regs)).map (·.eval (Tup.get regs.length x))), _, _,
    sem_observe (by simp), ?_, sem_exprs (by simp), sem_exprs (by simp), ?_, ?_, fun s => ?_⟩
  · simp [sem, Component.sem, Fn.denote]
  · have (s : State) := List.map_congr_left fun e h => eval_atPositions (ρ := s.regs) (hc e h)
    simp [sem, Component.sem, Fn.denote, Function.comp_def, this]
  · rw [sem_observe rfl]
    have (s : State) : Tup.exprs es.length es s.regs = Tup.exprs es.length (es.map (atPositions regs))
        (Tup.get regs.length (Tup.exprs regs.length (regs.map .var) s.regs)) :=
      Tup.ofFn_congr fun k hk => by simp [hk, eval_atPositions (he _ (List.getElem_mem hk))]
    simp only [this]
  · refine Tup.ofFn_congr fun k hk => ?_
    simpa [hk, Expr.eval, State.assign, assigned] using eval_atPositions (hf _ (List.getElem_mem hk))

/-! ### The invariant of the loop over values -/

section Loop

variable {S T V : Type} (rd : S → T) (f : S → S) (t : T → Bool)

/-- The loop over states with the body `f` reaches the second state from the first one. -/
inductive Loops (s : S) : S → Prop where
  | refl : Loops s s
  | step {x} : Loops s x → t (rd x) = true → Loops s (f x)

variable (e : T → V)

/-- The loop started in the state `s` ends with the result `v`. -/
def Done (s : S) (v : V) : Prop := ∃ x, Loops rd f t s x ∧ t (rd x) = false ∧ e (rd x) = v

variable {rd f t} in
/-- What the body does not change is also not changed by the loop. -/
theorem Loops.invariant {M} {m : S → M} {s x} (hm : ∀ s, m (f s) = m s) (h : Loops rd f t s x) : m x = m s := by
  induction h <;> simp_all

/--
The loop over values has received the states `ord`, oldest first, and their results have not left yet.  `W` are the
values that wait in front of the loop, `B` the values on their way back to the `mux`, `X` the conditions on their way to
the `mux`, and `O` the results behind the loop.  At most one value is on its way back.
-/
inductive Inv : List S → List T → List T → List Bool → List V → Prop where
  | idle {done rest O} : List.Forall₂ (Done rd f t e) done O → Inv (done ++ rest) (rest.map rd) [] [false] O
  | busy {done s x rest O} : List.Forall₂ (Done rd f t e) done O → Loops rd f t s x →
      Inv (done ++ s :: rest) (rest.map rd) [rd x] [true] O

variable {rd f t e} {f' : T → T} {ord : List S} {s : S} {w : T} {W B : List T} {X : List Bool} {v : V} {O : List V}

theorem Inv.input (h : Inv rd f t e ord W B X O) : Inv rd f t e (ord ++ [s]) (W ++ [rd s]) B X O := by
  cases h with
  | @idle _ rest _ h => simpa using Inv.idle (rest := rest ++ [s]) h
  | @busy _ _ _ rest _ h h' => simpa using Inv.busy (rest := rest ++ [s]) h h'

theorem Inv.output (h : Inv rd f t e ord W B X (v :: O)) :
    ∃ s ord', ord = s :: ord' ∧ Done rd f t e s v ∧ Inv rd f t e ord' W B X O := by
  cases h with
  | idle h => cases h; exact ⟨_, _, rfl, ‹_›, .idle ‹_›⟩
  | busy h h' => cases h; exact ⟨_, _, rfl, ‹_›, .busy ‹_› h'⟩

/-- The value of the state `x` leaves the `mux`.  It either goes through the body or leaves the loop. -/
theorem Inv.enter {done rest x} (hf : ∀ s, f' (rd s) = rd (f s)) (h : List.Forall₂ (Done rd f t e) done O)
    (h' : Loops rd f t s x) :
    Inv rd f t e (done ++ s :: rest) (rest.map rd) (if t (rd x) then [f' (rd x)] else []) [t (rd x)]
      (O ++ if t (rd x) then [] else [e (rd x)]) := by
  cases hx : t (rd x) with
  | true => simpa [hf, hx] using Inv.busy h (h'.step hx)
  | false => simpa [hx] using Inv.idle (rest := rest) (List.rel_append h (.cons ⟨x, h', hx, rfl⟩ .nil))

theorem Inv.mux_false {b} (hf : ∀ s, f' (rd s) = rd (f s)) (hb : ¬b = true)
    (h : Inv rd f t e ord (w :: W) B (b :: X) O) :
    Inv rd f t e ord W (B ++ if t w then [f' w] else []) (X ++ [t w]) (O ++ if t w then [] else [e w]) := by
  generalize hW : w :: W = W' at h
  cases h with
  | @idle _ rest _ h => cases rest <;> cases hW; apply Inv.enter hf h .refl
  | busy => simp at hb

theorem Inv.mux_true (hf : ∀ s, f' (rd s) = rd (f s)) (h : Inv rd f t e ord W (w :: B) (true :: X) O) :
    Inv rd f t e ord W (B ++ if t w then [f' w] else []) (X ++ [t w]) (O ++ if t w then [] else [e w]) := by
  cases h with
  | busy h h' => apply Inv.enter hf h h'

/-! ### Running the loop over states -/

/--
The rules can run the whole loop for the oldest state that waits.  `wait l` is the state in which `l` waits in front of
the loop, and `run x l` the one after the `merge` has returned `x`.
-/
theorem existSR_loop {St : Type} {rules : List (St → St → Prop)} (wait : List S → St) (run : S → List S → St)
    (merge : ∀ l i (h : i < l.length), existSR rules (wait l) (run l[i] (l.eraseIdx i)))
    (body : ∀ x l, t (rd x) = true → existSR rules (run x l) (wait (f x :: l))) {x l} (h : Loops rd f t s x) :
    existSR rules (wait (l ++ [s])) (run x l) := by
  induction h with
  | refl => simpa [List.eraseIdx_append_of_length_le] using merge (l ++ [s]) l.length (by simp)
  | @step x _ h ih => grind [existSR_transitive, merge (f x :: l) 0 (by simp)]

end Loop

/-! ### The simulation -/

/-- The conditions that `init` sends before those that it receives. -/
def initial : Bool → List Bool
  | false => [false]
  | true => []

/--
The queues of the implementation are joined, so that most steps do not change them.  The conditions on their way to the
`branch` belong to the values there.  If the condition of such a value is true, then the body is already applied to it,
and otherwise it is already counted as a result.
-/
@[simp] def φ {S T V M : Type} (rd : S → T) (mem : S → M) (f : S → S) (t : T → Bool) (f' : T → T) (e : T → V) :
    List (T × M) × (List T × List M) × (List Bool × Bool) × (List T × List T × List Bool) × (List T × List T) ×
      List Bool × (List Bool × List Bool) × (List T × List Bool) × List T × List V × List V × List M →
    List S × (List S × List S) × List Bool × (List S × List Bool) × List S × List (V × M) → Prop :=
  fun ⟨en, ⟨sT, sM⟩, ⟨iq, st⟩, ⟨mT, mF, mC⟩, ⟨fL, fR⟩, ts, ⟨cL, cR⟩, ⟨bD, bC⟩, bd, ex, jV, jM⟩ q =>
    ∃ ord, q = (ord.reverse, ([], []), [], ([], []), [], []) ∧
      bC ++ (cL ++ ts ++ fL.map t) = bD.map t ++ fR.map t ∧ jM ++ sM ++ en.map (·.2) = ord.map mem ∧
      Inv rd f t e ord (mF ++ sT ++ en.map (·.1))
        (mT ++ bd ++ (bD ++ fR).flatMap (fun x => if t x then [f' x] else []))
        (mC ++ initial st ++ iq ++ cR ++ ts ++ fL.map t)
        (jV ++ ex ++ (bD ++ fR).flatMap (fun x => if t x then [] else [e x]))

end LoopToValues

open LoopToValues in
set_option maxHeartbeats 1600000 in
/-- A loop over states can be replaced by a loop over the values of its live registers. -/
theorem loopToValues_sound {ge : Genv} : Sound ge loopToValues := by
  cfg_rewrite loopToValues 6
  dsimp only [testNode, assignNode, observeNode] at hp hwf ⊢
  generalize getTest _ = c at *
  generalize getAssign _ = l at *
  generalize getObserve _ = es at *
  generalize loopRegs _ _ _ = regs at *
  obtain ⟨rd, t, f', e, h₁, h₂, h₃, h₄, h₅, h₆, hf⟩ := sem_loop (ge := ge) (Bool.and_elim_right hp)
  have hm s : (State.assign l s).finalMem = s.finalMem := rfl
  clear hp hwf
  cfg_eval [h₁, h₂, h₃, h₄, h₅, h₆, List.length_map, Fn.denote, Fn.on_self, Option.bind_some]
  generalize State.assign l = f at *
  generalize (Ty.tup regs.length).denote = T at *
  generalize (Ty.tup es.length).denote = V at *
  clear h₁ h₂ h₃ h₄ h₅ h₆ v n
  refine refines_of_lazy (φ rd State.finalMem f t f' e)
    (fun q q' => ∃ s x l, Loops rd f t s x ∧ t (rd x) = false ∧ q = (l ++ [s], ([], []), [], ([], []), [], []) ∧
      q' = (l, ([], []), [], ([], []), [], [(e (rd x), x.finalMem)]))
    ?run ?init (by simulation_ports) (by simulation_ports) ?hin ?hout ?hint
  case run =>
    dsimp only [Module.liftL, Module.liftR]
    simp only [forall_true_left, cast_eq, not_true_eq_false, false_imp_iff, and_true]
    rintro _ _ ⟨s, x, l, hl, hx, rfl, rfl⟩
    refine existSR_transitive _ _ _ _ (existSR_loop (fun l => (l, ([], []), [], ([], []), [], []))
      (fun x l => (l, ([x], [x]), [], ([], []), [], [])) ?_ ?_ hl) (existSR_of_run [5, 4, 3, 0] ?_)
    · intro l i h
      refine Runs.existSR (ks := [6]) ?_
      simp [Runs]
      exact ⟨⟨i, h⟩, rfl, rfl⟩
    · intro x l h
      refine existSR_of_run [5, 4, 3, 2, 1] ?_
      simulation_run
      simp
    · simulation_run
      simp
  case init =>
    have := @Inv.idle _ _ _ rd f t e [] [] [] .nil
    simp_all [initial]
  case hin =>
    dsimp only [AssocList.toList]
    refine List.forall_mem_cons.mpr ⟨⟨_, rfl, ?_⟩, List.forall_mem_nil _⟩
    simulation_step (s q v s')
    have := Inv.input (s := v) ‹_›
    refine ⟨_ ++ [v], ?_, ‹_›, ?_, by simpa using this⟩
    · simp
    · simp_all [← List.append_assoc]
  case hout =>
    dsimp only [AssocList.toList]
    refine List.forall_mem_cons.mpr ⟨⟨_, rfl, ?_⟩, List.forall_mem_nil _⟩
    simulation_step (s q v s')
    obtain ⟨s, ord, rfl, ⟨x, hl, hx, rfl⟩, hi⟩ := Inv.output ‹_›
    have := hl.invariant hm
    refine ⟨ord, ⟨s, x, ⟨hl, hx, rfl⟩, rfl, ?_⟩, ‹_›, ?_, hi⟩ <;> simp_all
  case hint =>
    dsimp only [List.map_nil, List.append_nil]
    repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.mpr ⟨?_, ?_⟩
    all_goals
      dsimp only [Module.liftL, Module.liftR]
      simp only [forall_true_left, cast_eq, not_true_eq_false, false_imp_iff, and_true]
      intro s q s' hφ h
      casesm* _ × _
      simp [-Bool.exists_bool] at hφ h
      casesm* _ ∧ _, ∃ _, _
      try split at *
    all_goals
      try casesm* _ ∧ _
      subst_vars
      simp
      first
      | simp_all [initial]; done
      | have := branchPop_flatMap (f' := f') (e := e) ‹_› ‹_›; simp_all; done
      | have := Inv.mux_false hf ‹_› ‹_›; refine ⟨by simp_all [← List.append_assoc], by simp_all, by simpa using this⟩
      | have := Inv.mux_true hf ‹_›; refine ⟨by simp_all [← List.append_assoc], by simp_all, by simpa using this⟩

/-- info: 'Graphiti.CFG.ToValues.loopToValues_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms loopToValues_sound

end Graphiti.CFG.ToValues
