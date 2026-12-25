/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Issue

/-!
# The finish stage
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {x y : Item}

/-- What the lines of `finish` say. -/
structure Finishing (σ : Nat → Bool) : Prop where
  early : early.on σ = (wasReg.on σ || wasBad.on σ)
  bad : bad.on σ = (wasReg.on σ && !(guessedM.on σ && decide (goalM.eval σ = guessM.eval σ)) || wasBad.on σ)
  moves : moves.on σ = (!(asks.on σ && !drespV.on σ) && !holds.on σ)
  loads : loads.on σ = (isLoadM.on σ && !device.on σ)
  drespR : drespR.on σ = takesM.on σ
  mreqV : mreqV.on σ = (device.on σ && !sentM.on σ)
  mreqA : mreqA.eval σ = (done0.eval σ).extractLsb' 2 30 ++ 0#2
  mreqD : mreqD.eval σ = dataM.eval σ
  mreqS : mreqS.eval σ = bytesM.eval σ
  mreqW : mreqW.on σ = writeM.on σ
  mrespR : mrespR.on σ = (device.on σ && sentM.on σ && !gotM.on σ)
  end₀ : (ended end0).eval σ = lastShift (turn0.eval σ) (fill0.eval σ) (by0.eval σ) (done0.eval σ)
  end₁ : (ended end1).eval σ = lastShift (turn1.eval σ) (fill1.eval σ) (by1.eval σ) (done1.eval σ)
  got : (taken got).eval σ = (Pend.mk 0#32 0#5 (sizeM.eval σ) ((done0.eval σ).extractLsb' 0 2)).value (drespD.eval σ)
  gotDev : (taken gotDev).eval σ = (Pend.mk 0#32 0#5 (sizeM.eval σ) ((done0.eval σ).extractLsb' 0 2)).value (mrespD.eval σ)

theorem finishing (h : ∀ l ∈ finish, l.At σ σ') : Finishing σ := by
  simp only [finish, List.forall_mem_append, List.forall_mem_cons, ↓Line.at_wire_bit, Line.at_wire, Exp.on_and,
    Exp.on_or, Exp.on_not, Exp.on_eq] at h
  obtain ⟨⟨⟨⟨h, e₀⟩, e₁⟩, t₀⟩, t₁⟩ := h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, -⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, ending_eq e₀, ending_eq e₁, takes_eq t₀, takes_eq t₁⟩

/-- The memory of a device answers in this cycle. -/
def answers (σ : Nat → Bool) : Bool := mrespV.on σ && mrespR.on σ

/-- What the lines of `toFinish` say about the state. -/
structure Flows (σ σ' : Nat → Bool) : Prop where
  doneW₀ : doneW0.on σ' = if leave.on σ then alive.on σ && runW0.on σ else doneW0.on σ && !moves.on σ
  doneW₁ : doneW1.on σ' = if leave.on σ then alive.on σ && run1.on σ && runW1.on σ && !wrongFirst.on σ else doneW1.on σ && !moves.on σ
  asked : asks.on σ' = if leave.on σ then dreqV.on σ else asks.on σ && !moves.on σ
  device : device.on σ' = if leave.on σ then alive.on σ && memory.on σ && (sum0.eval σ).getLsbD 31 else device.on σ && !moves.on σ
  wasReg : wasReg.on σ' = if leave.on σ then alive.on σ && jumpReg.on σ else wasReg.on σ && !moves.on σ
  wasBad : wasBad.on σ' = if leave.on σ then alive.on σ && badTarget.on σ && jumped.on σ else wasBad.on σ && !moves.on σ
  holds : holds.on σ' = if leave.on σ then alive.on σ && (memory.on σ && (sum0.eval σ).getLsbD 31 || jumpReg.on σ && (sum0.eval σ).getLsbD 1)
    else holds.on σ && !answers σ
  takesM : takesM.on σ' = if leave.on σ then dreqV.on σ && !(alive.on σ && (sum0.eval σ).getLsbD 31)
    else !moves.on σ && (takesM.on σ || answers σ && Dual.asks.on σ)
  sentM : sentM.on σ' = (!leave.on σ && (sentM.on σ || mreqV.on σ && mreqR.on σ))
  gotM : gotM.on σ' = (!leave.on σ && (gotM.on σ || answers σ))
  done₀ : done0.eval σ' = if leave.on σ then (result alu0).eval σ else if answers σ then (taken gotDev).eval σ else done0.eval σ
  /-- The other registers change when a pair comes. -/
  comes : leave.on σ → done1.eval σ' = (result alu1).eval σ ∧ doneR0.eval σ' = runR0.eval σ ∧ doneR1.eval σ' = runR1.eval σ ∧
    by0.eval σ' = (if runLate0.on σ && !memory.on σ then ((value opB0).eval σ).extractLsb' 0 4 else 0#4) ∧
    by1.eval σ' = (if runLate1.on σ then ((value opB1).eval σ).extractLsb' 0 4 else 0#4) ∧
    turn0.eval σ' = (ctlOf 0 .left).eval σ ∧ turn1.eval σ' = (ctlOf 1 .left).eval σ ∧
    fill0.eval σ' = (Alu2.fill (ctlOf 0) (value opA0)).eval σ ∧ fill1.eval σ' = (Alu2.fill (ctlOf 1) (value opA1)).eval σ ∧
    isLoadM.on σ' = load.on σ ∧ writeM.on σ' = store.on σ ∧ sizeM.eval σ' = (ctlOf 0 .f3).eval σ ∧ dataM.eval σ' = dreqD.eval σ ∧
    bytesM.eval σ' = dreqS.eval σ ∧ goalM.eval σ' = (if jumpReg.on σ then (sum0.eval σ).extractLsb' 2 30 else (target.eval σ).extractLsb' 2 30) ∧
    guessM.eval σ' = guessPc.eval σ ∧ guessedM.on σ' = guess.on σ
  waits : leave.on σ = false → done1.eval σ' = done1.eval σ ∧ doneR0.eval σ' = doneR0.eval σ ∧ doneR1.eval σ' = doneR1.eval σ ∧
    by0.eval σ' = by0.eval σ ∧ by1.eval σ' = by1.eval σ ∧ turn0.eval σ' = turn0.eval σ ∧ turn1.eval σ' = turn1.eval σ ∧
    fill0.eval σ' = fill0.eval σ ∧ fill1.eval σ' = fill1.eval σ ∧
    isLoadM.on σ' = isLoadM.on σ ∧ writeM.on σ' = writeM.on σ ∧ sizeM.eval σ' = sizeM.eval σ ∧ dataM.eval σ' = dataM.eval σ ∧
    bytesM.eval σ' = bytesM.eval σ ∧ goalM.eval σ' = goalM.eval σ ∧ guessM.eval σ' = guessM.eval σ ∧ guessedM.on σ' = guessedM.on σ

theorem flows (h : ∀ l ∈ toFinish, l.At σ σ') : Flows σ σ' := by
  simp only [toFinish, moved, load', List.forall_mem_cons, ↓Line.at_reg_bit, ↓Line.at_load_bit, Line.at_load, Exp.on_mux, Exp.on_and, Exp.on_or,
    Exp.on_not, Exp.on_part, Exp.eval_and, Exp.eval_rep, Exp.eval_mux, Exp.eval_part] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, d₁, r₀, r₁, b₀, b₁, t₀, t₁, f₀, f₁, i, w, s, d, b, g, -, gu, gd, -⟩ := h
  refine ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, ?_, fun hl => ?_, fun hl => ?_⟩
  · rw [h₁₁]
    cases leave.on σ <;> simp [answers]
  · simp only [hl, ite_true] at *
    refine ⟨d₁, r₀, r₁, ?_, ?_, Exp.bit_inj.mpr t₀, Exp.bit_inj.mpr t₁, Exp.bit_inj.mpr f₀, Exp.bit_inj.mpr f₁, i, w, s, d, b, g, gu, gd⟩
    · rw [b₀]
      cases runLate0.on σ && !memory.on σ <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.allOnes_and, BitVec.zero_and]
    · rw [b₁]
      cases runLate1.on σ <;> simp only [Bool.false_eq_true, ite_true, ite_false, BitVec.allOnes_and, BitVec.zero_and]
  · simp only [hl, Bool.false_eq_true, ite_false] at *
    exact ⟨d₁, r₀, r₁, b₀, b₁, Exp.bit_inj.mpr t₀, Exp.bit_inj.mpr t₁, Exp.bit_inj.mpr f₀, Exp.bit_inj.mpr f₁, i, w, s, d, b, g, gu, gd⟩

/-- When the pair in the execute stage leaves, and its request to the memory. -/
structure Leaving (σ : Nat → Bool) : Prop where
  alive : alive.on σ = (run0.on σ && !goal.on σ && !bad.on σ)
  dreqV : dreqV.on σ = (memory.on σ && run0.on σ && !goal.on σ && !stay.on σ && moves.on σ && !wasBad.on σ)
  dreqA : dreqA.eval σ = (sum0.eval σ).extractLsb' 2 30 ++ 0#2
  dreqW : dreqW.on σ = (store.on σ && !(sum0.eval σ).getLsbD 31)
  dreqS : dreqS.eval σ = lanes ((ctlOf 0 .f3).eval σ) ((sum0.eval σ).extractLsb' 0 2)
  dreqD : dreqD.eval σ = (value opC0).eval σ <<< (shift ((ctlOf 0 .f3).eval σ) ((sum0.eval σ).extractLsb' 0 2)).toNat
  leave : leave.on σ = (moves.on σ && !stay.on σ && (!memory.on σ || dreqR.on σ))

theorem leaving (h : ∀ l ∈ execute, l.At σ σ') : Leaving σ := by
  simp only [execute, List.forall_mem_append, List.forall_mem_cons, ↓Line.at_wire_bit, Line.at_wire, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_part,
    places_eq, placed_eq] at h
  obtain ⟨-, -, -, -, -, -, -, h₁, h₂, h₃, h₄, h₅, h₆, h₇, -⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩

/-- What is always true about the control bits of the last two stages. -/
structure Flow (σ : Nat → Bool) : Prop where
  takes : takesM.on σ → asks.on σ ∧ holds.on σ = false
  asked : asks.on σ → holds.on σ = false → takesM.on σ
  waits : device.on σ → gotM.on σ = false → holds.on σ
  sent : gotM.on σ → sentM.on σ
  plain : device.on σ → by0.eval σ = 0#4 ∧ turn0.eval σ = 0#1
  idle : (runW0.on σ → run0.on σ) ∧ (runW1.on σ → run0.on σ ∧ run1.on σ) ∧ (memory.on σ → run0.on σ) ∧ (run1.on σ → run0.on σ)
  dest : (doneW0.on σ → doneR0.eval σ ≠ 0#5) ∧ (doneW1.on σ → doneR1.eval σ ≠ 0#5)
  loaded : doneW0.on σ → loads.on σ → asks.on σ

theorem memory_kind {w : Word} (h : is isLd w || is isSt w) : is isJalr w = false ∧ is isBr w = false ∧
    (ctl (given w) .left).on (fun _ => false) = false ∧ (is isLd w → (ctl (given w) .late).on (fun _ => false)) := by
  flags
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with h | h <;> simp [h]

theorem writes_kind {w : Word} (h : is writes w) : is isSt w = false ∧ is isBr w = false ∧ Insn.rd w ≠ 0#5 := by
  flags
  simp only [@op_bits w, Insn.rd] at *
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 7 5 = r at *
  revert h
  revert p r
  decide

theorem idle_step (h : ∀ l ∈ issue, l.At σ σ') (i : Flow σ) :
    (runW0.on σ' → run0.on σ') ∧ (runW1.on σ' → run0.on σ' ∧ run1.on σ') ∧ (memory.on σ' → run0.on σ') ∧ (run1.on σ' → run0.on σ') := by
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, ↓Line.at_reg_bit, Exp.on_mux, Exp.on_and, Exp.on_or, Exp.on_not] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, w₀, w₁, me, -⟩, -⟩, -⟩ := h
  obtain ⟨i₁, i₂, i₃, i₄⟩ := i.idle
  rw [r₀, r₁, w₀, w₁, me]
  cases leave.on σ <;> cases (goal.on σ || moves.on σ && bad.on σ) <;> simp <;> grind

theorem flow_step (e : Leaving σ) (f : Finishing σ) (f' : Finishing σ') (t : Flows σ σ') (hi : ∀ l ∈ issue, l.At σ σ') (i : Flow σ)
    (k : leave.on σ → run0.on σ → goal.on σ = false → ∃ x y, Kinds σ x y) : Flow σ' := by
  have kind : leave.on σ → alive.on σ → ∃ x y, Kinds σ x y := by
    rw [e.alive]
    grind
  have idle := idle_step hi i
  have m := f.moves
  have an : answers σ = (mrespV.on σ && (device.on σ && sentM.on σ && !gotM.on σ)) := by rw [answers, f.mrespR]
  obtain ⟨i₁, i₂, i₃, i₄, i₅, i₆, i₇, i₈⟩ := i
  cases hl : leave.on σ
  · obtain ⟨-, r₀, r₁, b₀, -, t₀, -, -, -, l, -⟩ := t.waits hl
    have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have as := t.asked
    have de := t.device
    have ho := t.holds
    have ta := t.takesM
    have se := t.sentM
    have go := t.gotM
    simp only [hl, Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and] at w₀ w₁ as de ho ta se go
    have lo : loads.on σ' = (isLoadM.on σ && !(device.on σ && !moves.on σ)) := by rw [f'.loads, l, de]
    have lo' := f.loads
    refine ⟨?_, ?_, ?_, ?_, ?_, idle, ?_, ?_⟩
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
    · grind
  · obtain ⟨-, r₀, r₁, b₀, -, t₀, -, -, -, l, -⟩ := t.comes hl
    have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have as := t.asked
    have de := t.device
    have ho := t.holds
    have ta := t.takesM
    have se := t.sentM
    have go := t.gotM
    have al := e.alive
    have dr := e.dreqV
    have le := e.leave
    simp only [hl, ite_true, Bool.not_true, Bool.false_and] at w₀ w₁ as de ho ta se go
    have lo : loads.on σ' = (load.on σ && !device.on σ') := by rw [f'.loads, l]
    have ba := f.bad
    cases ha : alive.on σ
    · simp only [ha, Bool.false_and] at w₀ w₁ de ho ta
      refine ⟨?_, ?_, ?_, ?_, ?_, idle, ?_, ?_⟩ <;> grind
    · obtain ⟨x, y, k⟩ := kind hl ha
      have k₁ := k.writes₀
      have k₂ := k.writes₁
      have k₃ := k.memory
      have k₄ := k.load
      have k₅ := k.jumpReg
      have k₆ := @memory_kind x.insn
      have k₇ := @writes_kind x.insn
      have k₈ := @writes_kind y.insn
      have k₉ := Exp.bit_inj.mp (k.ctl₀ .left)
      have k₁₀ := k.rd₀
      have k₁₁ := k.rd₁
      simp only [ha, Bool.true_and] at w₀ w₁ de ho ta
      refine ⟨?_, ?_, ?_, ?_, ?_, idle, ?_, ?_⟩
      · grind
      · grind
      · grind
      · grind
      · intro h
        rw [de] at h
        have : (ctlOf 0 .left).on σ = false := by grind
        rw [b₀, t₀, Exp.eval_bit (c := ctlOf 0 .left), this]
        grind
      · grind
      · grind

/-- An instruction that is not late does not turn its result. -/
theorem not_late {w : Word} (h : (ctl (given w) .late).on (fun _ => false) = false) : (ctl (given w) .left).on (fun _ => false) = false := by
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = f at *
  revert h
  revert p f
  decide

/-- What the next pair may assume about the finish stage. -/
theorem finishes (e : Leaving σ) (f : Finishing σ) (f' : Finishing σ') (t : Flows σ σ') (i : Flow σ)
    (hw : ∀ l ∈ writing, l.At σ σ') (hw' : ∀ l ∈ writing, l.At σ' σ'') (s : BankStep σ A B A' B') (b : Banks σ A B)
    (k : run0.on σ → goal.on σ = false → ∃ x y, Kinds σ x y)
    (fine : leave.on σ → goal.on σ = false ∧ bad.on σ = false ∧ (run0.on σ → wrongFirst.on σ = false)) : Finishes σ σ' A B A' B' := by
  have an : answers σ = (mrespV.on σ && (device.on σ && sentM.on σ && !gotM.on σ)) := by rw [answers, f.mrespR]
  have le := e.leave
  refine ⟨(reg_step hw hw' s b i.dest).2, by grind, fun hl => ?_, fun hl hm => ?_, fun hm => ?_⟩
  · obtain ⟨g₁, g₂, g₃⟩ := fine hl
    obtain ⟨d₁, r₀, r₁, b₀, b₁, t₀, t₁, -, -, l, -⟩ := t.comes hl
    have al := e.alive
    have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have dn := t.done₀
    obtain ⟨i₁, i₂, i₃, i₄⟩ := i.idle
    simp only [hl, ite_true] at w₀ w₁ dn
    refine ⟨by grind, by grind, r₀, r₁, fun late hr => ?_, fun late hr d hd => ?_⟩
    · obtain ⟨x, y, k⟩ := k (i₂ hr).1 g₁
      have h₁ := Exp.bit_inj.mp (k.ctl₁ .left)
      have h₂ := Exp.bit_inj.mp (k.ctl₁ .late)
      rw [← k.late₁, late] at h₂
      rw [not_late h₂.symm] at h₁
      rw [f'.end₁, t₁, b₁, d₁, late, Exp.eval_bit (c := ctlOf 1 .left), h₁]
      exact no_shift
    · obtain ⟨x, y, k⟩ := k (i₁ hr) g₁
      have h₁ := Exp.bit_inj.mp (k.ctl₀ .left)
      have h₂ := Exp.bit_inj.mp (k.ctl₀ .late)
      rw [← k.late₀, late] at h₂
      have h₃ := @memory_kind x.insn
      have h₄ := @writes_kind x.insn
      have k₁ := k.writes₀
      have k₂ := k.load
      have k₃ := k.memory
      have de := t.device
      have lo := f'.loads
      rw [not_late h₂.symm] at h₁
      rcases hd with h | h | h
      · grind
      · grind
      · rw [h, f'.end₀, t₀, b₀, dn, late, Exp.eval_bit (c := ctlOf 0 .left), h₁]
        exact no_shift
  · have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    simp_all
  · have hl : leave.on σ = false := by grind
    obtain ⟨d₁, r₀, r₁, b₀, b₁, t₀, t₁, f₀, f₁, l, -⟩ := t.waits hl
    have w₀ := t.doneW₀
    have w₁ := t.doneW₁
    have dn := t.done₀
    have de := t.device
    have go := t.gotM
    have lo := f.loads
    have lo' := f'.loads
    simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, Bool.true_and] at w₀ w₁ dn de go
    refine ⟨w₀, w₁, r₀, r₁, by rw [f'.end₁, f.end₁, d₁, b₁, t₁, f₁], fun d hd => ?_⟩
    rcases hd with h | h | h
    · exact .inl (by grind)
    · exact .inr (.inl (by grind))
    · by_cases ha : answers σ = true
      · exact .inr (.inl (by grind))
      · refine .inr (.inr ?_)
        rw [h, f'.end₀, f.end₀, b₀, t₀, f₀, dn, ite_eq_right ha]

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.flow_step
#print axioms Graphiti.AtomicActions.Rv32.Dual.finishes
