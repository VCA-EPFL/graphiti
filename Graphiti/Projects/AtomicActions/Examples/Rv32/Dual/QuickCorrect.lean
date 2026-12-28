/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickCycle

/-!
# The 200 MHz processor: one cycle

`cycle'`: if the memories do what `Served` says, a cycle of the circuit is a run of the generalized specification.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering Module
open Graphiti.RTLIL.GeneralizedRV32ISpec

variable {σ σ' σ'' : Nat → Bool} {H L H' L' : Half} {G : Groups} {x y : Item} {Y : BitVec 5 → Word} {cut : Word → Word}
variable {ik : List (Word × Word)} {W : BitVec 30} {c : MulticycleState} {i d : List (Option Word)} {dk : List (Word × Word)} {s : Generalized}

set_option maxRecDepth 100000

/-- **The specification is where the circuit is.** -/
def Follow' (cut : Word → Word) (σ : Nat → Bool) (Y : BitVec 5 → Word) (G : Groups) (s : Generalized) : Prop :=
  ∃ c i ik d dk, s = Dual.st c i ik d dk ∧ IBus σ i ∧ DBus σ d ∧ Flow' σ ∧ (Stuck' σ ∨ ∃ W, Core' cut σ Y ik c d W ∧ Facts σ Y ∧ Place' σ Y G ik W)

/-- **After a jump to an address that is not a multiple of 4.** -/
theorem stuck_step' (l : Cycle' σ σ' σ'' H L H' L' G) (w : Flow' σ) (b : DBus σ d) (s : Stuck' σ) : data σ = [] ∧ DBus σ' d ∧ Flow' σ' ∧ Stuck' σ' := by
  have wi := wires l.lines
  have t := steps l.lines
  obtain ⟨hh, hd, hc⟩ := s
  have hs := w.stop hh
  have hm : moves.on σ = false := by simp [wi.moves, hs]
  have hl : leave.on σ = false := by simp [wi.leave, hs]
  have an : answers σ = false := by simp [answers, wi.mrespR, hd]
  refine ⟨by simp [data, event, wi.drespR, w.ready, wi.mrespR, wi.mreqV, wi.dreqV, hs, hd, hl], ?_, flow_step' l.lines l.lines' l.served w (by simp [hl]), ?_, ?_, ?_⟩
  · simpa [DBus, t.asked, hl, hm] using b
  · simp [t.holds, hl, hh, an, hc]
  · simp [t.device, hl, hd]
  · simp [t.crooked, hl, hc]

/-- **The data memories and the instructions, in one cycle.** -/
theorem data_step' (l : Cycle' σ σ' σ'' H L H' L' G) (b : DBus σ d) (co : Core' cut σ (reg' σ H L) ik c d W) (a : Facts σ (reg' σ H L))
    (p : Place' σ (reg' σ H L) G ik W) : ∃ c' d' dk', Goes (Dual.st c i (answered' σ ik) d dk) (data σ) (Dual.st c' i (answered' σ ik) d' dk') cut ∧ DBus σ' d' ∧
      (Stuck' σ' ∨ ∃ W', Core' cut σ' (reg' σ' H' L') (answered' σ ik) c' d' W' ∧ Facts σ' (reg' σ' H' L') ∧ Place' σ' (reg' σ' H' L') (noted σ G) (answered' σ ik) W') := by
  have w := wires l.lines
  have t := steps l.lines
  have fa := l.facts a p
  have re := l.regs a
  obtain ⟨W', pl, pair, none⟩ := l.place_step' a p
  cases hm : moves.on σ
  · have hl : leave.on σ = false := by grind [w.leave, w.moves]
    simp only [regs', hm, Bool.false_eq_true, ite_false] at re
    obtain ⟨c', go, co', b'⟩ := answers_waits' (i := i) (dk := dk) l.lines l.lines' a.flow b co Cycle'.known_more' hm
    refine ⟨c', d, dk, by simpa [data, dreq, event, w.dreqV, hl] using go, b', .inr ⟨W', ?_, fa, pl⟩⟩
    rw [re, none (by simp [hl])]
    exact co'
  · obtain ⟨dk', go⟩ := answers_moves' (i := i) (dk := dk) l.lines a.flow b co Cycle'.known_more' hm
    simp only [regs', hm, ite_true] at re
    by_cases h : leave.on σ ∧ alive.on σ
    · obtain ⟨x, y, lv, e₁, e₂⟩ := pair h.1 h.2
      have : Commits' cut σ σ' (after' σ (reg' σ H L) (first' σ)) (answered' σ ik) (ready (W ++ 0#2) (regsOf' (after' σ (reg' σ H L) (first' σ)))) W' := by
        rw [e₁, e₂]
        have j := lv.kinds.jumpReg
        unfold Cycle'.goesTo'
        cases hj : jumpReg.on σ
        · by_cases mem : is isLd x.insn || is isSt x.insn
          · refine lv.uses mem ?_
            have := l.served.data.takes
            have := a.flow.data
            have := a.flow.takes
            have := a.flow.ready
            have := a.flow.stop
            grind [w.drespR, w.moves]
          · exact lv.plain (by simpa using mem) (j.symm.trans hj)
        · exact lv.jumps (j.symm.trans hj)
      obtain ⟨c', d', dk'', go', b', h⟩ := this i dk'
      exact ⟨c', d', dk'', go.andThen go', b', h.imp_right fun q => ⟨W', re ▸ q, fa, pl⟩⟩
    · have e₁ := none h
      have as : asks.on σ' = false := by grind [t.asked, w.dreqV]
      have dv : dreqV.on σ = false := by grind [w.dreqV]
      have w₀ : doneW0.on σ' = false := by grind [t.doneW₀]
      have de : device.on σ' = false := by grind [t.device]
      refine ⟨_, [], dk', by simpa [data, dreq, event, dv] using go, by simp [DBus, as], .inr ⟨W', .rest (by simp [w₀]) (by simp [de]) ?_, fa, pl⟩⟩
      rw [re, after_empty' l.lines hm fun hl => by simpa [hl] using h, e₁]

/-- **One cycle of the circuit is a run of the specification.** -/
theorem cycle' (l : Cycle' σ σ' σ'' H L H' L' G) (h : Follow' cut σ (reg' σ H L) G s) :
    ∃ s', Goes s (iresp σ ++ (data σ ++ ireq σ)) s' cut ∧ Follow' cut σ' (reg' σ' H' L') (noted σ G) s' := by
  obtain ⟨c, i, ik, d, dk, rfl, ib, db, w, h⟩ := h
  have a := fetching l.lines
  have va := a.valid
  have iv := w.insns
  have fl := w.begins
  have se := a.sends
  have q := l.served.insns.takes
  have first : Goes (Dual.st c i ik d dk) (iresp σ) (Dual.st c (if asked.on σ && !sent.on σ then i else []) (answered' σ ik) d dk) cut := by
    rw [IBus] at ib
    cases hb : asked.on σ && sent.on σ
    · have e : (if asked.on σ && !sent.on σ then i else []) = i := by grind
      rw [e]
      have : ¬(asked.on σ ∧ sent.on σ) := by simpa using hb
      simp only [answered', event, iv, va, hb, this, ite_false, Bool.false_eq_true]
      exact .refl
    · obtain ⟨h₁, h₂⟩ : asked.on σ = true ∧ sent.on σ = true := by simpa using hb
      simp only [h₁, ite_true] at ib
      simp only [answered', event, iv, va, h₁, h₂, ib, Bool.and_self, ite_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_false]
      exact ibus_resp
  have last : ∀ {c d ik dk}, ∃ i', Goes (Dual.st c (if asked.on σ && !sent.on σ then i else []) ik d dk) (ireq σ) (Dual.st c i' ik d dk) cut ∧ IBus σ' i' := by
    intro c d ik dk
    have wa := a.waits
    have li := a.line
    cases hs : sent.on σ
    · refine ⟨_, by simp only [event, va, hs]; exact .refl, ?_⟩
      have : asked.on σ := by grind
      simp only [IBus, wa, li, hs, this] at ib ⊢
      simpa using ib
    · have : ireqR.on σ := q (by simp [va, hs])
      simp only [event, va, hs, this, Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false]
      refine ⟨_, ibus_req, ?_⟩
      rw [a.addr, words.2, words.1]
      simp only [IBus, wa, li, hs, ite_true]
  by_cases st : Stuck' σ
  · obtain ⟨none, b', fl, st'⟩ := stuck_step' l w db st
    obtain ⟨i', g₃, ib'⟩ := last (c := c) (d := d) (ik := answered' σ ik) (dk := dk)
    rw [none]
    exact ⟨_, first.andThen g₃, _, _, _, _, _, rfl, ib', b', fl, .inl st'⟩
  · obtain ⟨W, co, fa, p⟩ := h.resolve_left st
    obtain ⟨c', d', dk', g₂, b', h'⟩ := data_step' (i := if asked.on σ && !sent.on σ then i else []) (dk := dk) l db co fa p
    obtain ⟨i', g₃, ib'⟩ := last (c := c') (d := d') (ik := answered' σ ik) (dk := dk')
    exact ⟨_, first.andThen (g₂.andThen g₃), _, _, _, _, _, rfl, ib', b', (l.facts fa p).flow, h'⟩

end Graphiti.AtomicActions.Rv32.Dual.Quick
