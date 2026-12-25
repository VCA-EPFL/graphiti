/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Commit

/-!
# A cycle of the processor

`Place`: the instructions in the circuit are those that the program runs next.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {x y : Item} {G G' : Groups} {Q : List Item} {ik ik' : List (Word × Word)} {W : BitVec 30}

/-- The instructions in the execute stage. -/
def executed (σ : Nat → Bool) (x y : Item) : List Item := if run0.on σ then x :: if run1.on σ then [y] else [] else []

/-- An indirect jump comes with no other jump, and nothing after it needs the unit for addresses until it is sure. -/
theorem right (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) {Y} (r : Reads σ Y x y) (legal : is isLegal x.insn)
    (hj : is isJalr x.insn ∨ x.unit = false ∧ (run1.on σ → y.unit = false)) :
    wrong.on σ = false ∧ badTarget.on σ = false ∧ wrongFirst.on σ = false := by
  obtain ⟨o₀, o₁, hb, hw, hf, -⟩ := wrongs h p r legal
  have kx := kinds (w := x.insn)
  have ux : x.unit = _ := unit_eq
  have uy : y.unit = _ := unit_eq
  have c := p.counts
  have wj := p.wrongJal
  have none : off0.on σ = false ∧ off1.on σ = false ∧ counts.on σ = false ∧ wrongJal.on σ = false := by
    rcases hj with hj | ⟨h₀, h₁⟩
    · have : x.unit := by grind
      rw [o₀, o₁, c, wj]
      grind
    · rw [o₀, o₁, c, wj]
      rw [h₀] at ux ⊢
      cases hr : run1.on σ
      · grind
      · rw [h₁ hr] at uy
        grind
  rw [hw, hf, hb]
  simp [none]

/-- The place after the pair, for the circuit. -/
def goesTo (σ σ' : Nat → Bool) (x y : Item) : BitVec 30 := if jumpReg.on σ then goalM.eval σ' else Item.end' σ x y

/-- What `onward` says. -/
def Onward (σ σ' : Nat → Bool) (x y : Item) (N : BitVec 30) : Prop :=
  (jumpReg.on σ → wrong.on σ = false) ∧ (bad.on σ' → N = goalM.eval σ') ∧ (bad.on σ' = false → goal.on σ' → N = newPc.eval σ') ∧
    (goal.on σ' = false → wrongFirst.on σ = false) ∧
    (bad.on σ' = false → goal.on σ' = false → N = if run1.on σ then y.next else x.next)

theorem onward_jump (h : Leaves σ σ' A B A' B' ik x y) (hg : goal.on σ' = wrong.on σ) (hj : jumpReg.on σ) :
    Onward σ σ' x y (goalM.eval σ') := by
  have direct := h.pair.jumpReg.symm.trans hj
  obtain ⟨w, -, wf⟩ := right h.lines h.pair h.reads h.legal (.inl direct)
  have alone : run1.on σ = false := by
    by_contra hr
    have := together_eq (h.pair.join (by simpa using hr))
    grind [last_eq (w := x.insn) (g := x.guess)]
  have u : x.unit := by simp [unit_eq, direct]
  refine ⟨fun _ => w, fun _ => rfl, fun _ hg' => by simp [hg, w] at hg', fun _ => wf, fun hb _ => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, gu, gd⟩ := h.step.comes h.goes.1
  have pg := h.pair.guess
  have pc := h.pair.guessPc
  have wr := h.step.wasReg
  simp only [u, ite_true] at pg pc
  rw [h.finish.bad, wr, gu, gd, pg, pc] at hb
  simp only [h.goes, hj, ite_true, Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at hb
  simp only [alone, Item.next, hb.1.1, Bool.false_eq_true, ite_true, ite_false, hb.1.2]

theorem onward_direct (h : Leaves σ σ' A B A' B' ik x y) (hg : goal.on σ' = wrong.on σ)
    (hn : early.on σ = false → newPc.eval σ' = elsewhere.eval σ) (he : early.on σ → wrong.on σ = false) (hj : jumpReg.on σ = false) :
    Onward σ σ' x y (Item.end' σ x y) := by
  have direct := h.pair.jumpReg.symm.trans hj
  obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := decides h.lines h.pair h.reads h.legal direct
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, gm, -⟩ := h.step.comes h.goes.1
  have wr := h.step.wasReg
  have wb := h.step.wasBad
  have ba := h.finish.bad
  have same : Item.end' σ x y = if run1.on σ ∧ wrongFirst.on σ = false then y.goes ((value opA1).eval σ) (second' σ)
      else x.goes ((value opA0).eval σ) ((value opC0).eval σ) := by simp [Item.end']
  rw [← same] at d₃ d₄
  simp only [h.goes, hj, ite_true, Bool.true_and, Bool.false_eq_true, ite_false] at wr wb gm
  simp only [wr, wb, Bool.false_and, Bool.false_or] at ba
  clear same d₂ wr wb direct h
  generalize Item.end' σ x y = N at *
  refine ⟨by simp [hj], fun hb => ?_, fun hb hg' => ?_, fun hg' => ?_, fun _ hg' => d₃ (hg.symm.trans hg')⟩
  · have : badTarget.on σ = true ∧ jumped.on σ = true := by simpa [ba] using hb
    rw [d₄ (d₅ this.1), ite_eq_left this, gm]
  · have : ¬(badTarget.on σ = true ∧ jumped.on σ = true) := by simpa [ba] using hb
    have w := hg.symm.trans hg'
    rw [d₄ w, ite_eq_right this, hn]
    by_contra e
    simp [he (by simpa using e)] at w
  · by_contra w
    simp [hg, d₁ (by simpa using w)] at hg'

/-- **Where the circuit goes when a pair leaves the execute stage.** -/
theorem onward (h : Leaves σ σ' A B A' B' ik x y) (a : Asking σ σ') (f : Finishing σ) (calm : bad.on σ = false) :
    Onward σ σ' x y (goesTo σ σ' x y) := by
  have al := (leaving h.lines).alive
  have hg : goal.on σ' = wrong.on σ := by
    have := a.turn
    grind [h.goes]
  have ba := f.bad
  have ea := f.early
  unfold goesTo
  cases hj : jumpReg.on σ
  · refine onward_direct h hg (fun he => ?_) (fun he => ?_) hj
    · have := a.newGoal (.inl (by grind [h.goes]))
      simpa [he] using this
    · have := (h.pair.stays h.stay).2.2.2.2 (by grind)
      exact (right h.lines h.pair h.reads h.legal (.inr ⟨this.1, this.2.2⟩)).1
  · exact onward_jump h hg hj

/-! ## The invariant of the circuit -/

/-- **The next instruction of the program is `W`**, and the circuit has it, or it will fetch it. -/
structure Place (σ : Nat → Bool) (A B : Bank) (G : Groups) (ik : List (Word × Word)) (W : BitVec 30) : Prop where
  goal : goal.on σ → Goal σ
  old : askOld.on σ → Dual.goal.on σ
  jump : wasReg.on σ → Dual.goal.on σ = false
  /-- The last instructions were wrong. -/
  bad : bad.on σ → W = goalM.eval σ
  goes : Dual.bad.on σ = false → Dual.goal.on σ → W = newPc.eval σ
  here : Dual.goal.on σ = false → ∃ x y, (run0.on σ → Pair σ A B x y) ∧ (Dual.bad.on σ = false → ∃ s Q, Front σ G ik s Q ∧
    Chain W (executed σ x y) s ∧ ∀ z ∈ executed σ x y, (z.pc, z.insn) ∈ ik)

/-- All the lines, for one cycle.  The memories have the values `A`, `B`, `G`. -/
structure Lines (σ σ' : Nat → Bool) (A B A' B' : Bank) (G G' : Groups) : Prop where
  lines : ∀ l ∈ Dual.lines, l.At σ σ'
  bank : BankReads σ A B
  banks : BankStep σ A B A' B'
  noted : Noted σ G G'
  group : group.eval σ = G ((unitOf .gid).eval σ)

namespace Lines

variable (l : Lines σ σ' A B A' B' G G')
include l

theorem parts : (∀ l ∈ values, l.At σ σ') ∧ (∀ l ∈ finish, l.At σ σ') ∧ (∀ l ∈ execute, l.At σ σ') ∧ (∀ l ∈ front, l.At σ σ') ∧
    (∀ l ∈ arrive, l.At σ σ') ∧ (∀ l ∈ held, l.At σ σ') ∧ (∀ l ∈ writing, l.At σ σ') ∧ (∀ l ∈ operands, l.At σ σ') ∧
    (∀ l ∈ issue, l.At σ σ') ∧ ∀ l ∈ toFinish, l.At σ σ' := by
  have h := l.lines
  simp only [Dual.lines, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, -⟩, h₂⟩, h₃⟩, -⟩, h₄⟩, h₅⟩, h₆⟩, -⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩, -⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩

theorem both : both.on σ = ((full.eval σ).getLsbD 1 && (queue 1 .joins).on σ) := by
  have := l.parts.2.2.2.2.2.1
  simp only [held, List.forall_mem_append, List.forall_mem_cons, ↓Line.at_wire_bit, Exp.on_and, Exp.on_part] at this
  exact this.1.1.1

end Lines

/-- The pair that leaves the queue. -/
theorem taken_pair (l : Lines σ σ' A B A' B' G G') (hq : Queue σ G Q) (hg : goal.on σ = false) (hb : bad.on σ = false) (hl : leave.on σ) :
    Q.take (leaves σ) = executed σ' (itemAt σ G 0) (itemAt σ G 1) := by
  have h := l.parts.2.2.2.2.2.2.2.2.1
  have two := l.both
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, ↓Line.at_reg_bit, hl, ite_true, Exp.on_mux] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, -⟩, -⟩, -⟩ := h
  simp only [go, Exp.on_and, Exp.on_not, Exp.on_part, hq.full, bar_bit hq.size (show 0 < 4 by decide), hg, hb, Bool.not_false, Bool.and_true] at r₀ r₁
  rw [hq.full, bar_bit hq.size (by decide)] at two
  have q := fun i h => (hq.items i h).1
  simp only [executed, r₀, r₁, leaves, hl, ite_true]
  match Q, q, two with
  | [], _, two => simp at two; simp [two]
  | [a], q, two => simp at two; have q₀ : a = itemAt σ G 0 := q 0 (by simp); clear q; simp_all
  | a :: b :: _, q, two => have q₀ : a = itemAt σ G 0 := q 0 (by simp); have q₁ : b = itemAt σ G 1 := q 1 (by simp); clear q; cases h : both.on σ <;> simp_all

/-- `run0` and `run1` in the next cycle. -/
theorem runs_step (l : Lines σ σ' A B A' B' G G') :
    run0.on σ' = (if leave.on σ then (full.eval σ).getLsbD 0 && !goal.on σ && !bad.on σ else run0.on σ && !(goal.on σ || moves.on σ && bad.on σ)) ∧
    (leave.on σ = false → run1.on σ' = (run1.on σ && !(goal.on σ || moves.on σ && bad.on σ))) := by
  have h := l.parts.2.2.2.2.2.2.2.2.1
  simp only [issue, List.forall_mem_append, List.forall_mem_cons, ↓Line.at_reg_bit, Exp.on_mux, go, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_part] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, -⟩, -⟩, -⟩ := h
  exact ⟨r₀, fun hl => by simpa [hl] using r₁⟩

theorem known_more : ik ⊆ answered σ ik := by
  unfold answered
  split <;> intro _ <;> simp +contextual

/-- What the lines say about the next cycle. -/
structure After (σ' σ'' : Nat → Bool) : Prop where
  values : ∀ l ∈ values, l.At σ' σ''
  finish : ∀ l ∈ finish, l.At σ' σ''
  writing : ∀ l ∈ writing, l.At σ' σ''

/-- **The pair in the queue comes to the execute stage.**  The program is at `s`. -/
theorem advance (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (m : Mirror σ) (f : Finishes σ σ' A B A' B') {s : BitVec 30}
    (i : Front σ G ik s Q) (hg : goal.on σ = false) (hb : bad.on σ = false) (old : askOld.on σ = false) (hl : leave.on σ) :
    ∃ x y, (run0.on σ' → Pair σ' A' B' x y) ∧ ∃ s' Q', Front σ' G' (answered σ ik) s' Q' ∧ Chain s (executed σ' x y) s' ∧
      ∀ z ∈ executed σ' x y, (z.pc, z.insn) ∈ answered σ ik := by
  obtain ⟨-, -, -, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := l.parts
  obtain ⟨s', c, i'⟩ := front_step h₄ h₅ h₆ l.noted i hg old
  have tk := taken_pair l i.queue hg hb hl
  rw [tk] at c
  refine ⟨itemAt σ G 0, itemAt σ G 1, fun hr => ?_, s', _, i', c, fun z hz => known_more (i.kept z ?_)⟩
  · have n := next h₉ i.queue l.both hl hr
    have k := kinds_new h₉ n hl hr
    exact ⟨k, jumps_new h₉ n l.group hl, operands_new h₉ h₈ l'.values h₇ h₁₀ m f l.bank n k hl hr⟩
  · rw [← tk] at hz
    exact List.mem_append_left _ (List.mem_of_mem_take hz)

/-- The circuit is ready for the next cycle, and the program is at `W'`. -/
structure Moves (σ σ' : Nat → Bool) (A B A' B' : Bank) (G' : Groups) (ik : List (Word × Word)) (W W' : BitVec 30) : Prop where
  place : Place σ' A' B' G' (answered σ ik) W'
  pair : leave.on σ → alive.on σ → ∃ x y, Leaves σ σ' A B A' B' (answered σ ik) x y ∧ W = x.addr ∧ W' = goesTo σ σ' x y
  none : ¬(leave.on σ ∧ alive.on σ) → W' = W

theorem place_step (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (w : Flow σ) (b : Banks σ A B) (m : Mirror σ)
    (p : Place σ A B G ik W) : ∃ W', Moves σ σ' A B A' B' G' ik W W' := by
  obtain ⟨-, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀⟩ := l.parts
  have f := finishing h₂
  have f' := finishing l'.finish
  have e := leaving h₃
  have t := flows h₁₀
  have a := asking h₄
  have regs := (reg_step h₇ l'.writing l.banks b w.dest).2
  have kinds : run0.on σ → goal.on σ = false → ∃ x y, Kinds σ x y := fun hr hg => by
    obtain ⟨x, y, h, -⟩ := p.here hg
    exact ⟨x, y, (h hr).toKinds⟩
  have fin := finishes e f f' t w h₇ l'.writing l.banks b kinds
  have moving : leave.on σ → moves.on σ := by
    have := e.leave
    grind
  by_cases go : leave.on σ ∧ alive.on σ
  · obtain ⟨hl, ha⟩ := go
    obtain ⟨⟨hr, hg⟩, hb⟩ : (run0.on σ = true ∧ goal.on σ = false) ∧ bad.on σ = false := by simpa [e.alive] using ha
    have old : askOld.on σ = false := by
      by_contra h
      simp [p.old (by simpa using h)] at hg
    obtain ⟨x, y, pr, h⟩ := p.here hg
    obtain ⟨s, Q, i, c, known⟩ := h hb
    simp only [executed, hr, ite_true, Chain] at c known
    have lv : Leaves σ σ' A B A' B' (answered σ ik) x y := {
      lines := h₃
      pair := pr hr
      flow := w
      banks := b
      goes := ⟨hl, ha⟩
      step := t
      finish := f'
      regs := fun r => by rw [regs, ite_eq_left (moving hl)]
      first := known_more (known x (by simp))
      second := fun h => by
        rw [ite_eq_left h] at c known
        exact ⟨c.2.1, known_more (known y (by simp))⟩ }
    obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := onward lv a f hb
    refine ⟨goesTo σ σ' x y, ⟨a.goals p.goal, ?_, ?_, o₂, o₃, fun hg' => ?_⟩, fun _ _ => ⟨x, y, lv, c.1.symm, rfl⟩, fun h => absurd ⟨hl, ha⟩ h⟩
    · simp [a.old, hg, old]
    · have wr := t.wasReg
      have := a.turn
      intro hw
      simp only [hl, ha, ite_true, Bool.true_and] at wr
      simp [this, hg, hb, o₁ (wr ▸ hw)]
    · obtain ⟨x', y', pr', s', Q', i', c', known'⟩ := advance l l' m (fin fun _ => ⟨hg, hb, fun _ => o₄ hg'⟩) i hg hb old hl
      refine ⟨x', y', pr', fun hb' => ⟨s', Q', i', ?_, known'⟩⟩
      have : (if run1.on σ then y.next else x.next) = s := by
        cases h : run1.on σ <;> simp [h, Chain] at c ⊢ <;> simp [c]
      rwa [o₅ hb' hg', this]
  · have ea := f.early
    have ba := f.bad
    have ba' := f'.bad
    have al := e.alive
    have mv := e.leave
    have wr : wasReg.on σ' = (wasReg.on σ && !moves.on σ) := by
      have := t.wasReg
      grind
    have wb : wasBad.on σ' = (wasBad.on σ && !moves.on σ) := by
      have := t.wasBad
      grind
    have turn : goal.on σ' = (moves.on σ && bad.on σ || goal.on σ && !sent.on σ) := by
      have := a.turn
      grind
    have same : moves.on σ = false → goalM.eval σ' = goalM.eval σ ∧ bad.on σ' = bad.on σ := by
      intro hm
      have hl : leave.on σ = false := by
        by_contra h
        simp [moving (by simpa using h)] at hm
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, gm, gu, gd⟩ := t.waits hl
      exact ⟨gm, by rw [ba', ba, wr, wb, gm, gu, gd, hm]; simp⟩
    have calm : moves.on σ → bad.on σ' = false := by
      intro hm
      simp [ba', wr, wb, hm]
    obtain ⟨r₀, r₁⟩ := runs_step l
    refine ⟨W, ⟨a.goals p.goal, ?_, ?_, fun hb' => ?_, fun hb' hg' => ?_, fun hg' => ?_⟩, fun h h' => absurd ⟨h, h'⟩ go, fun _ => rfl⟩
    · have := a.old
      have := p.old
      grind
    · have := p.jump
      grind
    · have hm : moves.on σ = false := by
        by_contra h
        simp [calm (by simpa using h)] at hb'
      rw [(same hm).1]
      exact p.bad ((same hm).2 ▸ hb')
    · cases hb : bad.on σ
      · obtain ⟨hg, hs⟩ : goal.on σ = true ∧ sent.on σ = false := by simpa [turn, hb] using hg'
        have := p.jump
        rw [p.goes hb hg, a.oldGoal hg hs (by grind)]
      · have he : early.on σ := by grind
        rw [p.bad hb, a.newGoal (.inr (.inr he)), ite_eq_left he]
    · have hb : bad.on σ' = false → bad.on σ = false := by
        have := same
        grind
      cases hg : goal.on σ
      · have old : askOld.on σ = false := by
          by_contra h
          simp [p.old (by simpa using h)] at hg
        obtain ⟨x, y, pr, h⟩ := p.here hg
        cases hl : leave.on σ
        · have quiet : (goal.on σ || moves.on σ && bad.on σ) = false := by grind
          simp only [hl, quiet, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, true_implies] at r₀ r₁
          refine ⟨x, y, fun hr => (pair_old h₉ h₈ l'.values h₇ h₁₀ m (fin (by simp [hl])) l.bank hl hr (pr (r₀ ▸ hr))).1, fun hb' => ?_⟩
          obtain ⟨s, Q, i, c, known⟩ := h (hb hb')
          obtain ⟨s', c', i'⟩ := front_step h₄ h₅ h₆ l.noted i hg old
          simp only [leaves, hl, Bool.false_eq_true, ite_false, List.take_zero, Chain] at c'
          refine ⟨s', _, i', ?_, ?_⟩ <;> simp only [executed, r₀, r₁]
          · exact c' ▸ c
          · exact fun z hz => known_more (known z hz)
        · have calm : bad.on σ = false := hb (calm (moving hl))
          have hr : run0.on σ = false := by
            by_contra hr
            exact go ⟨hl, by simpa [al, hg, calm] using hr⟩
          obtain ⟨s, Q, i, c, -⟩ := h calm
          simp only [executed, hr, Bool.false_eq_true, ite_false, Chain] at c
          obtain ⟨x', y', pr', h'⟩ := advance l l' m (fin fun _ => ⟨hg, calm, by simp [hr]⟩) i hg calm old hl
          exact ⟨x', y', pr', fun _ => c ▸ h'⟩
      · obtain ⟨hm, hs⟩ : (moves.on σ = true → bad.on σ = false) ∧ sent.on σ = true := by simpa [turn, hg] using hg'
        have hr : run0.on σ' = false := by simp [r₀, hg]
        refine ⟨itemAt σ G 0, itemAt σ G 1, by simp [hr], fun hb' => ⟨W, [], ?_, by simp [executed, hr, Chain], by simp [executed, hr]⟩⟩
        rw [p.goes (hb hb') hg]
        exact front_starts h₄ h₅ h₆ (p.goal hg) hg hs

end Graphiti.AtomicActions.Rv32.Dual
