/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickSteps

/-!
# The 200 MHz processor: what a pair takes with it

The registers of the last two stages that change when `leave` is on.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool}

set_option maxRecDepth 100000

/-- From the execute stage to the finish stage. -/
structure Finishes' (σ σ' : Nat → Bool) : Prop where
  done₀ : done0.eval σ' = if leave.on σ then (result alu0).eval σ else if answers σ then (taken gotDev).eval σ else done0.eval σ
  done₁ : done1.eval σ' = if leave.on σ then (result alu1).eval σ else done1.eval σ
  rd₀ : doneR0.eval σ' = if leave.on σ then runR0.eval σ else doneR0.eval σ
  rd₁ : doneR1.eval σ' = if leave.on σ then runR1.eval σ else doneR1.eval σ
  by₀ : by0.eval σ' = if leave.on σ then 0#1 ++ (if runLate0.on σ && !memory.on σ then ((value opB0).eval σ).extractLsb' 0 3 else 0#3) else by0.eval σ
  by₁ : by1.eval σ' = if leave.on σ then 0#1 ++ (if runLate1.on σ then ((value opB1).eval σ).extractLsb' 0 3 else 0#3) else by1.eval σ
  turn₀ : turn0.on σ' = if leave.on σ then (ctlOf 0 .left).on σ else turn0.on σ
  turn₁ : turn1.on σ' = if leave.on σ then (ctlOf 1 .left).on σ else turn1.on σ
  fill₀ : fill0.on σ' = if leave.on σ then (Alu2.fill (ctlOf 0) (value opA0)).on σ else fill0.on σ
  fill₁ : fill1.on σ' = if leave.on σ then (Alu2.fill (ctlOf 1) (value opA1)).on σ else fill1.on σ
  isLoad : isLoadM.on σ' = if leave.on σ then load.on σ else isLoadM.on σ
  write : writeM.on σ' = if leave.on σ then store.on σ else writeM.on σ
  size : sizeM.eval σ' = if leave.on σ then (ctlOf 0 .f3).eval σ else sizeM.eval σ
  data : dataM.eval σ' = if leave.on σ then dreqD.eval σ else dataM.eval σ
  bytes : bytesM.eval σ' = if leave.on σ then dreqS.eval σ else bytesM.eval σ
  goal : goalM.eval σ' = if leave.on σ then if jumpReg.on σ then (sum0.eval σ).extractLsb' 2 30 else (target.eval σ).extractLsb' 2 30 else goalM.eval σ
  guess : guessM.eval σ' = if leave.on σ then guessPc.eval σ else guessM.eval σ
  guessed : guessedM.on σ' = if leave.on σ then Dual.guess.on σ else guessedM.on σ

theorem finishes' (h : ∀ l ∈ lines, l.At σ σ') : Finishes' σ σ' := by
  have p := parts h
  keep t : toFinish [toFinish, moved, load'] without [4000, 4001, 4090, 4135, 4136, 4094, 4095, 4076, 4080] from h
  have o := p.2.2.1
  read [others] at o
  have an : answers σ = (mrespV.on σ && mrespR.on σ) := rfl
  have e : ∀ {c : Prop} [Decidable c] {x : BitVec 3}, (if c then BitVec.allOnes 3 else 0#3) &&& x = if c then x else 0#3 := by
    intro c _ x
    split <;> simp only [BitVec.allOnes_and, BitVec.zero_and]
  constructor <;> simp only [t, o, an, Exp.eval_cat, Exp.eval_and, Exp.eval_rep, Exp.eval_num, Exp.on_and, Exp.on_not, Exp.eval_part, e]
  all_goals clear t o p h an e
  case done₀ => cases leave.on σ <;> simp

/-- From the queue to the execute stage. -/
structure Pairs' (σ σ' : Nat → Bool) : Prop where
  rd₀ : runR0.eval σ' = if leave.on σ then Insn.rd (insn0.eval σ) else runR0.eval σ
  rd₁ : runR1.eval σ' = if leave.on σ then Insn.rd (insn1.eval σ) else runR1.eval σ
  late₀ : runLate0.on σ' = if leave.on σ then (ctl insn0 .late).on σ else runLate0.on σ
  late₁ : runLate1.on σ' = if leave.on σ then (ctl insn1 .late).on σ else runLate1.on σ
  load : load.on σ' = if leave.on σ then is isLd (insn0.eval σ) else load.on σ
  store : store.on σ' = if leave.on σ then is isSt (insn0.eval σ) else store.on σ
  jumpReg : jumpReg.on σ' = if leave.on σ then is isJalr (insn0.eval σ) else jumpReg.on σ
  onSecond : onSecond.on σ' = if leave.on σ then second.on σ else onSecond.on σ
  upper : upper.on σ' = if leave.on σ then is isAuipc (unitInsn.eval σ) else upper.on σ
  guess : guess.on σ' = if leave.on σ then (unitOf .guess).on σ else guess.on σ
  guessPc : guessPc.eval σ' = if leave.on σ then (group.eval σ).extractLsb' 0 30 else guessPc.eval σ
  link4 : link4.eval σ' = if leave.on σ then base.eval σ + 4#32 else link4.eval σ
  ctl₀ : ∀ c, (ctlOf 0 c).eval σ' = if leave.on σ then (ctl insn0 c).eval σ else (ctlOf 0 c).eval σ
  ctl₁ : ∀ c, (ctlOf 1 c).eval σ' = if leave.on σ then (ctl insn1 c).eval σ else (ctlOf 1 c).eval σ

/-- The lines of `issue` that have changed. -/
def issued : List Nat :=
  [1800, 1801, 1802, 1803, 1820, 1816, 1817, 1823, 1824, 1827, 1828, 1985, 1986, 1987, 1988, 1989, 1990, 1830, 1832, 1861]

theorem ctls (h : ∀ l ∈ lines, l.At σ σ') (c : Ctl) : (Dual.load' (ctlOf 0 c) (ctl insn0 c)).At σ σ' ∧ (Dual.load' (ctlOf 1 c) (ctl insn1 c)).At σ σ' := by
  have k := kept h (g := issue) issued (by simp only [Fast.lines, List.mem_append]; grind [in_old]) (by decide +kernel)
  have all : c ∈ Ctl.all := by cases c <;> simp [Ctl.all]
  constructor <;> refine k _ (List.mem_filter.mpr ⟨?_, by cases c <;> rfl⟩) <;> simp only [issue, List.mem_append]
  · exact .inl (.inr (List.mem_map_of_mem all))
  · exact .inr (List.mem_map_of_mem all)

theorem pairs' (h : ∀ l ∈ lines, l.At σ σ') : Pairs' σ σ' := by
  have c := ctls h
  keep k : issue [issue, Dual.load', Ctl.all, List.map_cons, List.map_nil] without issued from h
  have f := @flags_on σ
  simp only [Dual.load', Line.At, Option.elim] at c
  constructor
  case ctl₀ => refine fun i => (c i).1
  case ctl₁ => refine fun i => (c i).2
  all_goals simp only [k, f, Insn.rd]
  rw [← k.1]
  rfl

end Graphiti.AtomicActions.Rv32.Dual.Quick
