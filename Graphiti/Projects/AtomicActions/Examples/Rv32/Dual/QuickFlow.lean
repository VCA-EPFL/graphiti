/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickDecide

/-!
# The 200 MHz processor: the control bits of the finish stage

They need facts about the memories (`Served`): each memory answers in the cycle after a request, and it takes a request if the
processor takes the answer before.  The block memories of the chip do this.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering

variable {σ σ' σ'' : Nat → Bool} {x y : Item}

set_option maxRecDepth 100000

/-- **One port of a memory**: `v`, `r` for the requests, and `v'`, `r'` for the answers. -/
structure Port' (σ σ' : Nat → Bool) (v r v' r' : Exp 1) : Prop where
  takes : (v'.on σ → r'.on σ) → r.on σ
  gives : v'.on σ' = (v.on σ && r.on σ || v'.on σ && !r'.on σ)

/-- What the two memories do. -/
structure Served (σ σ' : Nat → Bool) : Prop where
  insns : Port' σ σ' ireqV ireqR irespV irespR
  data : Port' σ σ' dreqV dreqR drespV drespR

/-- The address after a jump to a register is not the one that the circuit guessed. -/
abbrev strays (σ : Nat → Bool) : Bool := !(guessedM.on σ && decide (goalM.eval σ = guessM.eval σ))

/-- What is always true about the control bits of the last stage. -/
structure Flow' (σ : Nat → Bool) : Prop where
  insns : irespV.on σ = asked.on σ
  data : drespV.on σ = asks.on σ
  begins : asked.on σ = false → here.on σ = false ∧ run0.on σ = false
  takes : takesM.on σ = (asks.on σ && !holds.on σ)
  ready : readyR.on σ = (takesM.on σ && !stop.on σ)
  stop : holds.on σ → Quick.stop.on σ
  waits : device.on σ → gotM.on σ = false → holds.on σ
  sent : gotM.on σ → sentM.on σ
  plain : device.on σ → by0.eval σ = 0#4 ∧ turn0.on σ = false ∧ wasReg.on σ = false
  reason : holds.on σ → device.on σ && !gotM.on σ || wasReg.on σ && !device.on σ
  /-- A jump to a register waits for one cycle, to compare its address. -/
  jump : wasReg.on σ → asks.on σ = false ∧ goal.on σ = false ∧ (Quick.stop.on σ → holds.on σ)
  calm : wasReg.on σ → holds.on σ → crooked.on σ = false → wasBad.on σ = false
  known : wasReg.on σ → holds.on σ = false → wasBad.on σ = strays σ
  dest : (doneW0.on σ → doneR0.eval σ ≠ 0#5) ∧ (doneW1.on σ → doneR1.eval σ ≠ 0#5)
  loaded : doneW0.on σ → loads.on σ → asks.on σ

/-- What the pair in the execute stage says, when it goes on. -/
structure Tells (σ : Nat → Bool) : Prop where
  mem : memory.on σ → jumpReg.on σ = false ∧ (ctlOf 0 .left).on σ = false
  ld : load.on σ → memory.on σ
  jump : jumpReg.on σ → off σ = false ∧ badTarget.on σ = false
  dest : (runW0.on σ → runR0.eval σ ≠ 0#5) ∧ (runW1.on σ → runR1.eval σ ≠ 0#5)
  size : load.on σ → (ctlOf 0 .f3).eval σ = 0#3 ∨ (ctlOf 0 .f3).eval σ = 1#3 ∨ (ctlOf 0 .f3).eval σ = 2#3 ∨ (ctlOf 0 .f3).eval σ = 4#3 ∨
    (ctlOf 0 .f3).eval σ = 5#3

theorem load_size {w : Word} (legal : is isLegal w) (h : is isLd w) : Datapath.funct3 w = 0#3 ∨ Datapath.funct3 w = 1#3 ∨ Datapath.funct3 w = 2#3 ∨
    Datapath.funct3 w = 4#3 ∨ Datapath.funct3 w = 5#3 := by
  flags
  simp only [Datapath.funct3] at *
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = f at *
  revert legal h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  rintro ⟨-, h⟩ rfl
  rcases Alu.f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp at h ⊢

theorem tells (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) (j : Jumps' σ x y) (legal : is isLegal x.insn) : Tells σ := by
  have k₁ := k.memory
  have k₂ := k.load
  have k₃ := k.jumpReg
  have k₄ := @memory_kind x.insn
  have k₅ := Exp.bit_inj.mp (k.ctl₀ .left)
  have k₆ := k.writes₀
  have k₇ := k.writes₁
  constructor
  · grind
  · grind
  · intro r
    have := right' h k j legal (k₃.symm.trans r)
    exact ⟨this.1, this.2.1⟩
  · rw [k.rd₀, k.rd₁]
    exact ⟨fun w => (writes_kind (k₆.symm.trans w)).2.2, fun w => (writes_kind (w := y.insn) (by grind)).2.2⟩
  · intro l
    rw [show (ctlOf 0 .f3).eval σ = Datapath.funct3 x.insn from (k.ctl₀ .f3).trans (by simp [ctl, f3, Datapath.funct3])]
    exact load_size legal (k₂.symm.trans l)

theorem flow_step' (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (m : Served σ σ') (i : Flow' σ)
    (k : leave.on σ → alive.on σ → Tells σ) : Flow' σ' := by
  have a := fetching h
  have t := steps h
  have w := wires h
  have w' := wires h'
  have f := finishes' h
  obtain ⟨p₁, p₂⟩ := m
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈, i₉, i₁₀, i₁₁, i₁₂, i₁₃, i₁₄, i₁₅⟩ := i
  have an : answers σ = (mrespV.on σ && (device.on σ && sentM.on σ && !gotM.on σ)) := by rw [answers, w.mrespR]
  -- the memories
  have q₁ := p₁.takes
  have q₂ := p₁.gives
  have q₃ := p₂.takes
  have q₄ := p₂.gives
  rw [i₁, a.valid.2.1] at q₁ q₂
  rw [a.valid.1] at q₂
  rw [i₂, w.drespR, i₅, i₄] at q₃ q₄
  have b₁ := a.sends
  have mv := w.moves
  have le := w.leave
  have al := w.alive
  have ba := w.bad
  have dr := w.dreqV
  have as := t.asked
  have ho := t.holds
  have st := t.stop
  have ta := t.takesM
  have re := t.readyR
  have insns : irespV.on σ' = asked.on σ' := by
    rw [q₂, a.waits]
    clear * - q₁ b₁ i₃
    grind
  have data : drespV.on σ' = asks.on σ' := by
    rw [q₄, as]
    clear * - q₃ i₆ mv le dr
    grind
  have begins : asked.on σ' = false → here.on σ' = false ∧ run0.on σ' = false := by simp [a.waits]
  clear q₁ q₂ q₃ q₄ b₁ p₁ p₂ a h h' i₁ i₂ i₃
  cases hl : leave.on σ
  · have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have de := t.device
    have wr := t.wasReg
    have wb := t.wasBad
    have go := t.goal
    have cr := t.crooked
    have se := t.sentM
    have gm := t.gotM
    have lo := w.loads
    have lo' := w'.loads
    have f₁ := f.rd₀
    have f₂ := f.rd₁
    have f₃ := f.by₀
    have f₄ := f.turn₀
    have f₅ := f.isLoad
    have f₆ := f.goal
    have f₇ := f.guess
    have f₈ := f.guessed
    simp only [hl, goesOn, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and, Bool.false_and, Bool.false_or, Bool.or_false] at f₁ f₂ f₃ f₄ f₅ f₆ f₇ f₈ w₀ w₁ de wr wb go se gm cr as ho st ta re
    clear f t w w' al dr
    refine ⟨insns, data, begins, ?_, by rw [re, st]; grind, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [ta, as, ho]; clear * - i₄ i₇ i₁₀ i₁₁ an mv i₆ i₉; grind
    · rw [st]; simp
    · rw [de, gm, ho]; clear * - i₇ i₈ i₉ an mv i₆; grind
    · rw [se, gm]; clear * - i₈ an; grind
    · rw [de, f₃, f₄, wr]; clear * - i₉; grind
    · rw [ho, de, gm, wr]; clear * - i₁₀ i₆ mv i₉; grind
    · rw [wr, as, go, st, ho]; clear * - i₁₁ ba mv; grind
    · rw [wr, ho, cr, wb]; clear * - i₁₁ i₁₂ i₁₀ an mv i₆; grind
    · rw [wr, ho, wb, strays, f₆, f₇, f₈]; clear * - i₁₁ i₁₂ i₁₃ i₁₀ i₆ i₉ ba mv an; grind
    · rw [w₀, w₁, f₁, f₂]; clear * - i₁₄; grind
    · rw [w₀, lo', f₅, de, as]; clear * - i₁₅ lo; grind
  · have hm : moves.on σ = true := by grind
    have nh : holds.on σ = false := by grind
    have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have de := t.device
    have wr := t.wasReg
    have wb := t.wasBad
    have go := t.goal
    have cr := t.crooked
    have se := t.sentM
    have gm := t.gotM
    have lo' := w'.loads
    have f₁ := f.rd₀
    have f₂ := f.rd₁
    have f₃ := f.by₀
    have f₄ := f.turn₀
    have f₅ := f.isLoad
    simp only [hl, hm, nh, goesOn, ite_true, Bool.not_true, Bool.true_and, Bool.false_and, Bool.or_false] at f₁ f₂ f₃ f₄ f₅ w₀ w₁ de wr wb go se gm cr as ho st ta dr
    have T := k hl
    clear f t w w' k an i₄ i₅ i₆ i₇ i₈ i₉ i₁₀ i₁₁ i₁₂ i₁₃ i₁₄ i₁₅ le mv
    cases ha : alive.on σ
    · simp only [ha, Bool.false_and] at w₀ w₁ de wr wb ho ta dr
      rw [dr] at as ta
      refine ⟨insns, data, begins, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [ta, as]
      · simp [re, ta]
      · simp [ho]
      · simp [de]
      · simp [gm]
      · simp [de]
      · simp [ho]
      · simp [wr]
      · simp [wr]
      · simp [wr]
      · simp [w₀, w₁]
      · simp [w₀]
    · have T := T ha
      have ng : bad.on σ = false := by grind
      simp only [ha, ng, Bool.true_and, Bool.or_false] at w₀ w₁ de wr wb ho ta dr go
      rw [dr] at as ta
      obtain ⟨t₁, t₂, t₃, t₄, -⟩ := T
      refine ⟨insns, data, begins, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [ta, as, ho]; clear * - t₁; grind
      · rw [re, st, hl, ta, ho]; clear * - t₁; grind
      · rw [st]; simp +contextual
      · rw [de, gm, ho]; simp +contextual
      · simp [gm]
      · rw [de, wr, f₃, f₄]
        intro d
        have m : memory.on σ = true := by grind
        simp [m, t₁ m]
      · rw [ho, de, gm, wr]; clear * - t₁; grind
      · rw [wr, as, go, st, ho]; clear * - t₁ t₃; grind
      · rw [wr, wb]; clear * - t₃; grind
      · rw [wr, ho]; clear * -; grind
      · rw [w₀, w₁, f₁, f₂]; clear * - t₄; grind
      · rw [lo', f₅, as]; clear * - t₂; grind

end Graphiti.AtomicActions.Rv32.Dual.Quick
