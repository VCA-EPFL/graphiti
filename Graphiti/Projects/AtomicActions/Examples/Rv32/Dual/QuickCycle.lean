/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickLeaves
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Correct

/-!
# The 200 MHz processor: the invariant of the circuit

- `Facts`: what is always true;
- `Place'`: the instructions in the circuit are those that the program runs next.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering Module
open Graphiti.RTLIL.GeneralizedRV32ISpec

variable {σ σ' σ'' : Nat → Bool} {H L H' L' : Half} {G : Groups} {x y : Item} {Y : BitVec 5 → Word} {Q : List Item}
variable {ik : List (Word × Word)} {W : BitVec 30}

set_option maxRecDepth 100000

/-- One cycle of the circuit, with its memories. -/
structure Cycle' (σ σ' σ'' : Nat → Bool) (H L H' L' : Half) (G : Groups) : Prop where
  lines : ∀ l ∈ lines, l.At σ σ'
  lines' : ∀ l ∈ Quick.lines, l.At σ' σ''
  served : Served σ σ'
  high : HighStep σ H H'
  low : LowStep σ L L'
  reads : BankReads' σ' H' L'
  group : group.eval σ = G ((unitOf .gid).eval σ)

/-- What is always true.  `Y` are the registers before the finish stage. -/
structure Facts (σ : Nat → Bool) (Y : BitVec 5 → Word) : Prop where
  flow : Flow' σ
  idle : Idle σ
  waits : Waits σ
  store : Store σ
  sized : Sized σ
  takes : Takes σ
  fronts : asked.on σ → Fronts σ Y
  zero : Y 0#5 = 0#32
  goal : goal.on σ → Goal σ

/-- The program goes on with the instructions in the circuit: those in the execute stage, those in the queue, and those that come. -/
structure Live (σ : Nat → Bool) (Y : BitVec 5 → Word) (G : Groups) (ik : List (Word × Word)) (W : BitVec 30) (x y : Item) : Prop where
  hands : run0.on σ → Hands σ Y x y
  ahead : (full.eval σ).getLsbD 0 → Matches σ
  front : ∃ s Q, Front' σ G ik s Q ∧ Chain W (executed σ x y) s ∧ ∀ z ∈ executed σ x y, (z.pc, z.insn) ∈ ik

/-- **The next instruction of the program is `W`**, and the circuit has it, or it will fetch it. -/
structure Place' (σ : Nat → Bool) (Y : BitVec 5 → Word) (G : Groups) (ik : List (Word × Word)) (W : BitVec 30) : Prop where
  /-- The last instructions were wrong. -/
  bad : lost σ → W = goalM.eval σ
  goes : lost σ = false → goal.on σ → W = newPc.eval σ
  here : ∃ x y, (run0.on σ → Kinds' σ x y ∧ (is isLegal x.insn → Jumps' σ x y)) ∧ (goal.on σ = false → lost σ = false → Live σ Y G ik W x y)

/-- When the finish stage moves, `bad` is all that can be wrong. -/
theorem moves_calm (h : ∀ l ∈ lines, l.At σ σ') (f : Flow' σ) (hm : moves.on σ) : lost σ = bad.on σ := by
  have w := wires h
  have := f.stop
  have := f.jump
  have := f.known
  have := w.moves
  have := w.bad
  simp only [lost]
  grind

namespace Cycle'

variable (c : Cycle' σ σ' σ'' H L H' L' G)
include c

theorem regs (a : Facts σ (reg' σ H L)) : reg' σ' H' L' = regs' σ (reg' σ H L) := by
  funext r
  rw [file_step c.lines c.lines' a.store a.sized c.high c.low (fun _ => rfl) r, regs']
  split <;> rfl

/-- A pair comes to the execute stage. -/
theorem comes (a : Facts σ (reg' σ H L)) (p : Place' σ (reg' σ H L) G ik W) (hl : leave.on σ) (hr : run0.on σ') :
    Matches σ ∧ asked.on σ ∧ Next' σ σ' (itemAt σ G 0) (itemAt σ G 1) := by
  have w := wires c.lines
  have s := (steps c.lines).run0
  have hm : moves.on σ := by grind [w.moves, w.leave]
  have ok : goal.on σ = false ∧ bad.on σ = false ∧ (full.eval σ).getLsbD 0 := by grind
  obtain ⟨x, y, -, l⟩ := p.here
  have l := l ok.1 ((moves_calm c.lines a.flow hm).trans ok.2.1)
  obtain ⟨s, Q, f, -⟩ := l.front
  refine ⟨l.ahead ok.2.2, ?_, next₁ c.lines f.queue hl hr⟩
  by_contra n
  have := (f.first (by simpa using n)).1
  have := f.queue.full
  simp_all [bar]

/-- The control bits of the pair in the next cycle. -/
theorem kinds_step (a : Facts σ (reg' σ H L)) (p : Place' σ (reg' σ H L) G ik W) :
    (leave.on σ → run0.on σ' → Kinds' σ' (itemAt σ G 0) (itemAt σ G 1) ∧ (is isLegal (itemAt σ G 0).insn → Jumps' σ' (itemAt σ G 0) (itemAt σ G 1))) := by
  intro hl hr
  obtain ⟨-, -, n⟩ := c.comes a p hl hr
  refine ⟨kinds_new' c.lines n, fun legal => ?_⟩
  obtain ⟨b, g⟩ := base_group c.lines c.group (n.knows₀.unit legal)
  exact jumps_new' c.lines n legal b g

theorem facts (a : Facts σ (reg' σ H L)) (p : Place' σ (reg' σ H L) G ik W) : Facts σ' (reg' σ' H' L') := by
  have w := wires c.lines
  have kinds : run0.on σ → ∃ x y, Kinds' σ x y ∧ (is isLegal x.insn → Jumps' σ x y) := fun r => by
    obtain ⟨x, y, k, -⟩ := p.here
    exact ⟨x, y, k r⟩
  have tell : leave.on σ → alive.on σ → Tells σ := by
    intro hl ha
    have hr : run0.on σ := by grind [w.alive]
    have hs : stay.on σ = false := by grind [w.leave]
    obtain ⟨x, y, k, j⟩ := kinds hr
    have legal : is isLegal x.insn := by simpa [k.illegal] using (a.waits.free₀ hr hs).1
    exact tells c.lines k (j legal) legal
  obtain ⟨x, y, k, -⟩ := p.here
  constructor
  · exact flow_step' c.lines c.lines' c.served a.flow tell
  · exact idle_step' c.lines a.idle fun r => (k r).1
  · exact waits_step' c.lines a.waits (fun r => (k r).1) a.idle (fun hl hr => ⟨_, _, (c.comes a p hl hr).2.2⟩) fun hl hr => (c.comes a p hl hr).1
  · exact store_step c.lines c.lines' a.store
  · have f := finishes' c.lines
    have t := (steps c.lines).doneW₀
    have old := a.sized
    intro d l
    rw [f.isLoad] at l
    rw [t] at d
    rw [f.size]
    cases hl : leave.on σ
    · simp only [hl, Bool.false_eq_true, ite_false] at d l ⊢
      exact old (by grind) l
    · simp only [hl, ite_true, Bool.and_eq_true] at d l ⊢
      exact (tell hl d.1).size l
  · refine takes_step c.lines fun hl hg => ?_
    have hr : run0.on σ' := by
      have := (steps c.lines).run0
      have := (stays c.lines).mayGo
      grind
    obtain ⟨m, -, n⟩ := c.comes a p hl hr
    exact ⟨m, _, _, n.knows₀⟩
  · exact fun _ => fronts_step c.lines c.lines' a.store a.sized c.high c.low c.reads
  · rw [c.regs a, regs']
    split
    · exact after_zero' a.flow a.zero
    · exact a.zero
  · exact fun _ => (fetching c.lines).goals

/-! ## The next instructions -/

/-- The pair that leaves the queue. -/
theorem taken' {Q : List Item} (hq : Queue' σ G Q) (hg : goal.on σ = false) (hb : bad.on σ = false) (hl : leave.on σ) :
    Q.take (leaves σ) = executed σ' (itemAt σ G 0) (itemAt σ G 1) := by
  have t := steps c.lines
  have r₀ := t.run0
  have r₁ := t.run1
  have two := (moves' c.lines).both
  rw [hq.full, bar_bit hq.size (by decide)] at two
  simp only [hl, hg, hb, ite_true, hq.full, bar_bit hq.size (show 0 < 4 by decide), Bool.and_false, Bool.not_false, Bool.true_and] at r₀ r₁
  have q := fun i h => (hq.items i h).1
  simp only [executed, r₀, r₁, leaves, hl, ite_true]
  clear hq hg hb hl r₀ r₁ t c
  match Q, q, two with
  | [], _, two => simp at two; simp [two]
  | [a], q, two => simp at two; have q₀ : a = itemAt σ G 0 := q 0 (by simp); clear q; simp_all
  | a :: b :: _, q, two => have q₀ : a = itemAt σ G 0 := q 0 (by simp); have q₁ : b = itemAt σ G 1 := q 1 (by simp); clear q; cases h : both.on σ <;> simp_all

omit c in
theorem known_more' : ik ⊆ answered' σ ik := by
  unfold answered'
  split <;> intro _ <;> simp +contextual

/-- **The pair in the queue comes to the execute stage.**  The program is at `s`. -/
theorem live_new (a : Facts σ (reg' σ H L)) (p : Place' σ (reg' σ H L) G ik W) {s : BitVec 30} (f : Front' σ G ik s Q) (hg : goal.on σ = false)
    (hb : bad.on σ = false) (hl : leave.on σ) (hg' : goal.on σ' = false) (hb' : bad.on σ' = false) :
    Live σ' (reg' σ' H' L') (noted σ G) (answered' σ ik) s (itemAt σ G 0) (itemAt σ G 1) := by
  obtain ⟨x, y, k, -⟩ := p.here
  have ps := passes c.lines c.lines' a.store a.sized c.high c.low a.idle (fun r => (k r).1) hg hg' hb'
  have wb : wasBad.on σ' = false := by
    have := (wires c.lines').bad
    grind
  obtain ⟨s', ch, f'⟩ := front_step' c.lines f hg
  have tk := c.taken' f.queue hg hb hl
  rw [tk] at ch
  refine ⟨fun hr => ?_, matches_step c.lines a.idle hg' wb, s', _, f', ch, fun z hz => known_more' (f.kept z ?_)⟩
  · obtain ⟨m, as, n⟩ := c.comes a p hl hr
    exact hands_new c.lines ps (a.fronts as) n a.takes m
  · rw [← tk] at hz
    exact List.mem_append_left _ (List.mem_of_mem_take hz)

/-- The pair in the execute stage waits. -/
theorem live_old (a : Facts σ (reg' σ H L)) (k : run0.on σ → Kinds' σ x y) (l : Live σ (reg' σ H L) G ik W x y) (hg : goal.on σ = false) (hl : leave.on σ = false)
    (hb : (moves.on σ && bad.on σ) = false) (hg' : goal.on σ' = false) (hb' : bad.on σ' = false) :
    Live σ' (reg' σ' H' L') (noted σ G) (answered' σ ik) W x y := by
  have ps := passes c.lines c.lines' a.store a.sized c.high c.low a.idle k hg hg' hb'
  have wb : wasBad.on σ' = false := by
    have := (wires c.lines').bad
    grind
  have t := steps c.lines
  have r₀ := t.run0
  have r₁ := t.run1
  simp only [hl, hg, hb, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at r₀ r₁
  obtain ⟨s, Q, f, ch, known⟩ := l.front
  obtain ⟨s', ch', f'⟩ := front_step' c.lines f hg
  simp only [leaves, hl, Bool.false_eq_true, ite_false, List.take_zero, Chain] at ch'
  refine ⟨fun hr => ?_, matches_step c.lines a.idle hg' wb, s', _, f', ?_, ?_⟩
  · have r := r₀.symm.trans hr
    have as : asked.on σ := by
      by_contra n
      simp [(a.flow.begins (by simpa using n)).2] at r
    exact hands_old c.lines ps (a.fronts as) a.waits hl hr (l.hands r)
  · rw [← ch']
    simpa only [executed, r₀, r₁] using ch
  · simp only [executed, r₀, r₁]
    exact fun z hz => known_more' (known z hz)

/-- After a wrong guess, the circuit asks for the right instructions. -/
theorem live_start (a : Facts σ (reg' σ H L)) (hg : goal.on σ) (hg' : goal.on σ' = false) (hb' : bad.on σ' = false) :
    Live σ' (reg' σ' H' L') (noted σ G) (answered' σ ik) (newPc.eval σ) x y := by
  have wb : wasBad.on σ' = false := by
    have := (wires c.lines').bad
    grind
  have hr : run0.on σ' = false := by simp [(steps c.lines).run0, hg]
  exact ⟨fun r => by simp [hr] at r, matches_step c.lines a.idle hg' wb, _, [], front_starts' c.lines (a.goal hg) hg, by simp [executed, hr, Chain],
    by simp [executed, hr]⟩

/-! ## Where the circuit goes on -/

/-- The place after the pair, for the circuit. -/
def goesTo' (σ σ' : Nat → Bool) (Z : BitVec 5 → Word) (x y : Item) : BitVec 30 := if jumpReg.on σ then goalM.eval σ' else after₂ σ Z x y

/-- What `onward'` says. -/
structure Onward' (σ σ' : Nat → Bool) (x y : Item) (N : BitVec 30) : Prop where
  bad : lost σ' → N = goalM.eval σ'
  goes : lost σ' = false → goal.on σ' → N = newPc.eval σ'
  here : lost σ' = false → goal.on σ' = false → N = if run1.on σ then y.next else x.next

omit c in
/-- **Where the circuit goes when a pair leaves the execute stage.** -/
theorem onward' {Z : BitVec 5 → Word} (h : Leaves' σ σ' σ'' Z ik x y) : Onward' σ σ' x y (goesTo' σ σ' Z x y) := by
  have w := wires h.lines
  have w' := wires h.lines'
  have t := steps h.lines
  have fi := finishes' h.lines
  obtain ⟨hl, ha⟩ := h.goes
  have hg : goal.on σ = false ∧ bad.on σ = false := by grind [w.alive]
  have early : early.on σ = false := by grind [w.bad, w.early]
  have pc := (fetching h.lines).newGoal
  have gl := t.goal
  have wr := t.wasReg
  have wb := t.wasBad
  have ba := w'.bad
  have gm := fi.goal
  have gu := fi.guess
  have gd := fi.guessed
  simp only [early, hl, ha, hg, goesOn, ite_true, Bool.true_and, Bool.and_false, Bool.or_false, Bool.false_eq_true, ite_false] at pc gl wr wb gm gu gd
  unfold goesTo'
  cases hj : jumpReg.on σ
  · have direct := h.kinds.jumpReg.symm.trans hj
    have lo : lost σ' = (badTarget.on σ && !off σ) := by simp [lost, wr, hj, ba, wb, gl]
    obtain ⟨-, -, d₃, d₄, d₅⟩ := decides' h.lines h.kinds h.jump h.reads.legal direct h.reads.b₀ h.reads.b₁
    have e : (if run1.on σ ∧ wrongFirst.on σ = false then y.goes ((keep opA1).eval σ) (Z (rs2 y.insn)) else x.goes ((keep opA0).eval σ) (Z (rs2 x.insn))) =
        after₂ σ Z x y := by simp [after₂]
    rw [e] at d₃ d₄ d₅
    simp only [hj, Bool.false_eq_true, ite_false] at gm ⊢
    replace gl : goal.on σ' = off σ := gl
    constructor
    · intro b
      rw [gm]
      exact d₅ (by grind) (by grind)
    · intro b g
      rw [pc]
      exact d₄ (gl ▸ g)
    · intro b g
      exact d₃ (gl ▸ g) (by grind)
  · have jump := h.kinds.jumpReg.symm.trans hj
    obtain ⟨o, -, -, alone⟩ := right' h.lines h.kinds h.jump h.reads.legal jump
    have u : x.unit := by simp [unit_eq, jump]
    have pg := h.jump.guess
    have pp := h.jump.guessPc
    simp only [jumper, u, ite_true] at pg pp
    refine ⟨fun _ => rfl, fun _ g => ?_, fun b _ => ?_⟩
    · exact absurd (gl ▸ g) (by simpa using o)
    · simp only [ite_true, alone, Bool.false_eq_true, ite_false, Item.next]
      rw [lost, wr, hj, gu, gd, pg, pp] at b
      simp only [Bool.true_and, Bool.or_eq_false_iff, Bool.not_eq_false', Bool.and_eq_true, decide_eq_true_eq] at b
      rw [b.2.1, b.2.2]
      rfl

/-- The circuit is ready for the next cycle, and the program is at `W'`. -/
structure Moved (σ σ' σ'' : Nat → Bool) (Y Y' : BitVec 5 → Word) (G : Groups) (ik : List (Word × Word)) (W W' : BitVec 30) : Prop where
  place : Place' σ' Y' (noted σ G) (answered' σ ik) W'
  pair : leave.on σ → alive.on σ → ∃ x y, Leaves' σ σ' σ'' (after' σ Y (first' σ)) (answered' σ ik) x y ∧ W = x.addr ∧
    W' = goesTo' σ σ' (after' σ Y (first' σ)) x y
  none : ¬(leave.on σ ∧ alive.on σ) → W' = W

theorem place_step' (a : Facts σ (reg' σ H L)) (p : Place' σ (reg' σ H L) G ik W) :
    ∃ W', Moved σ σ' σ'' (reg' σ H L) (reg' σ' H' L') G ik W W' := by
  have w := wires c.lines
  have w' := wires c.lines'
  have t := steps c.lines
  have fi := finishes' c.lines
  have moving : leave.on σ → moves.on σ := by grind [w.moves, w.leave]
  have mc := moves_calm c.lines a.flow
  have fresh := c.kinds_step a p
  by_cases go : leave.on σ ∧ alive.on σ
  · obtain ⟨hl, ha⟩ := go
    obtain ⟨⟨hr, hg⟩, hb⟩ : (run0.on σ = true ∧ goal.on σ = false) ∧ bad.on σ = false := by simpa [w.alive] using ha
    have hs : stay.on σ = false := by grind [w.leave]
    obtain ⟨x, y, k, l⟩ := p.here
    have l := l hg ((mc (moving hl)).trans hb)
    obtain ⟨k₁, k₂⟩ := k hr
    have rd := reads' (l.hands hr) a.waits k₁ hr hs
    obtain ⟨s, Q, f, ch, known⟩ := l.front
    simp only [executed, hr, ite_true, Chain] at ch known
    have lv : Leaves' σ σ' σ'' (after' σ (reg' σ H L) (first' σ)) (answered' σ ik) x y := {
      lines := c.lines
      lines' := c.lines'
      kinds := k₁
      jump := k₂ rd.legal
      reads := rd
      zero := after_zero' a.flow a.zero
      goes := ⟨hl, ha⟩
      first := known_more' (known x (by simp))
      second := fun h => by
        rw [ite_eq_left h] at ch known
        exact ⟨ch.2.1, known_more' (known y (by simp))⟩ }
    obtain ⟨o₁, o₂, o₃⟩ := onward' lv
    refine ⟨_, ⟨o₁, o₂, itemAt σ G 0, itemAt σ G 1, fresh hl, fun hg' hb' => ?_⟩, fun _ _ => ⟨x, y, lv, ch.1.symm, rfl⟩, fun h => absurd ⟨hl, ha⟩ h⟩
    have : (if run1.on σ then y.next else x.next) = s := by
      cases h : run1.on σ <;> simp [h, Chain] at ch ⊢ <;> simp [ch]
    rw [o₃ hb' hg', this]
    exact c.live_new a p f hg hb hl hg' (by simp only [lost] at hb'; grind)
  · have ba := w.bad
    have ba' := w'.bad
    have ea := w.early
    have gl := t.goal
    have wb := t.wasBad
    have wr : wasReg.on σ' = (wasReg.on σ && !moves.on σ) := by
      have := t.wasReg
      grind
    have ju := a.flow.jump
    have st := a.flow.stop
    have mo := w.moves
    replace gl : goal.on σ' = (moves.on σ && bad.on σ) := by
      have : goesOn σ = false := by simp only [goesOn]; grind
      simpa [this] using gl
    have same : moves.on σ = false → goalM.eval σ' = goalM.eval σ ∧ lost σ' = lost σ := by
      intro hm
      have hl : leave.on σ = false := by grind
      have g₁ := fi.goal
      have g₂ := fi.guess
      have g₃ := fi.guessed
      simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, Bool.false_and] at g₁ g₂ g₃ wb wr gl
      refine ⟨g₁, ?_⟩
      simp only [lost, ba', g₁, g₂, g₃, wb, wr, gl]
      grind
    have still : moves.on σ → lost σ' = false := by
      intro hm
      have : wasBad.on σ' = false := by grind
      simp [lost, ba', wr, hm, this]
    obtain ⟨x, y, k, l⟩ := p.here
    have kinds : leave.on σ = false → run0.on σ' → Kinds' σ' x y ∧ (is isLegal x.insn → Jumps' σ' x y) := by
      intro hl hr
      obtain ⟨r, -, k₁, k₂⟩ := pair_old' (x := x) (y := y) c.lines hl hr
      exact ⟨k₁ (k r).1, fun e => k₂ ((k r).2 e)⟩
    have quiet : lost σ' = false → goal.on σ' = false → lost σ = false := by
      intro b g
      cases hm : moves.on σ
      · exact (same hm).2 ▸ b
      · rw [mc hm]
        grind
    refine ⟨W, ⟨fun b => ?_, fun b g => ?_, ?_⟩, fun h h' => absurd ⟨h, h'⟩ go, fun _ => rfl⟩
    · have hm : moves.on σ = false := by
        by_contra h
        simp [still (by simpa using h)] at b
      rw [(same hm).1]
      exact p.bad ((same hm).2 ▸ b)
    · have hb : moves.on σ ∧ bad.on σ := by simpa [gl] using g
      rw [p.bad ((mc hb.1).trans hb.2), (fetching c.lines).newGoal, ea, ite_eq_left (by grind)]
    · cases hl : leave.on σ
      · refine ⟨x, y, kinds hl, fun g b => ?_⟩
        have hb' : bad.on σ' = false := by simp only [lost] at b; grind
        cases hg : goal.on σ
        · exact c.live_old a (fun r => (k r).1) (l hg (quiet b g)) hg hl (gl ▸ g) g hb'
        · rw [p.goes (quiet b g) hg]
          exact c.live_start a hg g hb'
      · refine ⟨_, _, fresh hl, fun g b => ?_⟩
        have hb' : bad.on σ' = false := by simp only [lost] at b; grind
        cases hg : goal.on σ
        · have lo := quiet b g
          have hb : bad.on σ = false := (mc (moving hl)).symm.trans lo
          obtain ⟨s, Q, f, ch, -⟩ := (l hg lo).front
          have hr : run0.on σ = false := by grind [w.alive]
          simp only [executed, hr, Bool.false_eq_true, ite_false, Chain] at ch
          rw [ch]
          exact c.live_new a p f hg hb hl g hb'
        · rw [p.goes (quiet b g) hg]
          exact c.live_start a hg g hb'

end Cycle'

end Graphiti.AtomicActions.Rv32.Dual.Quick
