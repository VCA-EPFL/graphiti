/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickLines
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Finish

/-!
# The 200 MHz processor: what its control bits do in a cycle

`Wires` is about one cycle, and `Steps` about the registers in the next one.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool}

set_option maxRecDepth 100000

/-! ## The control bits -/

/-- After the pair in the finish stage, the circuit goes on at a wrong place.  After a jump to a register, `bad` knows it a cycle
later. -/
def lost (σ : Nat → Bool) : Bool := bad.on σ || wasReg.on σ && !(guessedM.on σ && decide (goalM.eval σ = guessM.eval σ))

/-- The wires of the last two stages. -/
structure Wires (σ : Nat → Bool) : Prop where
  moves : Dual.moves.on σ = !stop.on σ
  leave : Dual.leave.on σ = (!stop.on σ && !stay.on σ)
  bad : Dual.bad.on σ = (Dual.wasBad.on σ && !Dual.goal.on σ)
  early : Dual.early.on σ = Dual.wasBad.on σ
  alive : Dual.alive.on σ = (Dual.run0.on σ && !Dual.goal.on σ && !Dual.bad.on σ)
  dreqV : Dual.dreqV.on σ = (Dual.leave.on σ && Dual.alive.on σ && Dual.memory.on σ)
  drespR : Dual.drespR.on σ = readyR.on σ
  loads : Dual.loads.on σ = (isLoadM.on σ && !Dual.device.on σ)
  mreqV : Dual.mreqV.on σ = (Dual.device.on σ && !Dual.sentM.on σ)
  mreqA : Dual.mreqA.eval σ = (done0.eval σ).extractLsb' 2 30 ++ 0#2
  mreqD : Dual.mreqD.eval σ = dataM.eval σ
  mreqS : Dual.mreqS.eval σ = bytesM.eval σ
  mreqW : Dual.mreqW.on σ = writeM.on σ
  mrespR : Dual.mrespR.on σ = (Dual.device.on σ && Dual.sentM.on σ && !Dual.gotM.on σ)
  end₀ : (ended end0).eval σ = lastShift (turn0.eval σ) (fill0.eval σ) (by0.eval σ) (done0.eval σ)
  end₁ : (ended end1).eval σ = lastShift (turn1.eval σ) (fill1.eval σ) (by1.eval σ) (done1.eval σ)
  badTarget : Dual.badTarget.on σ = (counts.on σ && guess.on σ && !decide ((target.eval σ).extractLsb' 2 30 = guessPc.eval σ) && (isB.on σ || isJ.on σ))
  wrongFirst : Dual.wrongFirst.on σ = (off0.on σ || (wrongJal.on σ || Dual.badTarget.on σ) && !onSecond.on σ)
  linkWord : Dual.linkWord.eval σ = if upper.on σ then target.eval σ else link4.eval σ
  dreqA : Dual.dreqA.eval σ = (sum0.eval σ).extractLsb' 2 30 ++ 0#2
  dreqW : Dual.dreqW.on σ = (store.on σ && !(sum0.eval σ).getLsbD 31)

/-- The pair in the execute stage goes on, and it counts. -/
abbrev goesOn (σ : Nat → Bool) : Bool := leave.on σ && alive.on σ

/-- The registers of the last two stages. -/
structure Steps (σ σ' : Nat → Bool) : Prop where
  goal : Dual.goal.on σ' = (goesOn σ && (off0.on σ || off1.on σ || wrongJal.on σ) || Dual.moves.on σ && Dual.bad.on σ)
  doneW₀ : doneW0.on σ' = if Dual.leave.on σ then Dual.alive.on σ && Dual.runW0.on σ else doneW0.on σ && !Dual.moves.on σ
  doneW₁ : doneW1.on σ' = if Dual.leave.on σ then Dual.alive.on σ && Dual.run1.on σ && Dual.runW1.on σ && !Dual.wrongFirst.on σ else doneW1.on σ && !Dual.moves.on σ
  asked : asks.on σ' = if Dual.leave.on σ then Dual.dreqV.on σ else asks.on σ && !Dual.moves.on σ
  device : Dual.device.on σ' = if Dual.leave.on σ then Dual.alive.on σ && Dual.memory.on σ && (sum0.eval σ).getLsbD 31 else Dual.device.on σ && !Dual.moves.on σ
  wasReg : Dual.wasReg.on σ' = if Dual.leave.on σ then Dual.alive.on σ && jumpReg.on σ else Dual.wasReg.on σ && !Dual.moves.on σ
  wasBad : Dual.wasBad.on σ' = if Dual.leave.on σ then Dual.alive.on σ && Dual.badTarget.on σ else Dual.bad.on σ && !Dual.moves.on σ ||
    Dual.wasReg.on σ && Dual.holds.on σ && !(guessedM.on σ && decide (goalM.eval σ = guessM.eval σ))
  holds : Dual.holds.on σ' = (goesOn σ && (Dual.memory.on σ && (sum0.eval σ).getLsbD 31 || jumpReg.on σ) ||
    !Dual.leave.on σ && Dual.holds.on σ && !answers σ && !(Dual.wasReg.on σ && !crooked.on σ))
  stop : Quick.stop.on σ' = (Dual.holds.on σ' || Dual.leave.on σ && blk'.on σ)
  crooked : Quick.crooked.on σ' = if Dual.leave.on σ then (sum0.eval σ).getLsbD 1 else Quick.crooked.on σ
  takesM : Dual.takesM.on σ' = if Dual.leave.on σ then Dual.dreqV.on σ && !(Dual.alive.on σ && (sum0.eval σ).getLsbD 31)
    else !Dual.moves.on σ && (Dual.takesM.on σ || answers σ && asks.on σ)
  readyR : Quick.readyR.on σ' = (Dual.takesM.on σ' && !(Dual.leave.on σ && blk'.on σ))
  sentM : Dual.sentM.on σ' = (!Dual.leave.on σ && (Dual.sentM.on σ || Dual.mreqV.on σ && mreqR.on σ))
  gotM : Dual.gotM.on σ' = (!Dual.leave.on σ && (Dual.gotM.on σ || answers σ))
  run0 : Dual.run0.on σ' = (!(Dual.moves.on σ && Dual.bad.on σ) && !Dual.goal.on σ && if Dual.leave.on σ then (full.eval σ).getLsbD 0 else Dual.run0.on σ)
  run1 : Dual.run1.on σ' = (!(Dual.moves.on σ && Dual.bad.on σ) && !Dual.goal.on σ && if Dual.leave.on σ then (full.eval σ).getLsbD 0 && both.on σ else Dual.run1.on σ)
  runW0 : Dual.runW0.on σ' = (!(Dual.moves.on σ && Dual.bad.on σ) && !Dual.goal.on σ && if Dual.leave.on σ then (full.eval σ).getLsbD 0 && (more 0 .wr).on σ else Dual.runW0.on σ)
  runW1 : Dual.runW1.on σ' = (!(Dual.moves.on σ && Dual.bad.on σ) && !Dual.goal.on σ && if Dual.leave.on σ then (full.eval σ).getLsbD 0 && both.on σ && (more 1 .wr).on σ else Dual.runW1.on σ)
  memory : Dual.memory.on σ' = (!(Dual.moves.on σ && Dual.bad.on σ) && !Dual.goal.on σ &&
    if Dual.leave.on σ then (full.eval σ).getLsbD 0 && ((isLd insn0).on σ || (isSt insn0).on σ) else Dual.memory.on σ)

theorem wires (h : ∀ l ∈ lines, l.At σ σ') : Wires σ := by
  have p := parts h
  have e₀ := kept h (g := ending end0 done0 by0 turn0 fill0) [] (by simp [Fast.lines, Fast.old, Line.without, finish]; grind) (by decide +kernel)
  have e₁ := kept h (g := ending end1 done1 by1 turn1 fill1) [] (by simp [Fast.lines, Fast.old, Line.without, finish]; grind) (by decide +kernel)
  have all : ∀ g : List Line, Line.without [] g = g := fun g => by simp [Line.without]
  rw [all] at e₀ e₁
  keep f : finish [finish, ending, takes] without [794, 4401, 4400, 11, 4700, 4701, 4741] from h
  keep e : execute [execute, Alu2.lines] without [2532, 2732, 2202, 2203, 177, 145, 2200] from h
  have a := p.2.2.2.2.2.2.2.2.2.2.2.1
  have r := p.2.2.2.2.2.2.2.2.1
  read [after, regFile, waits2, Exp.eval_part] at a r
  replace e₀ := ending_eq e₀
  replace e₁ := ending_eq e₁
  constructor
  all_goals simp only [e₀, e₁, f, e, a, r]
  all_goals clear p e₀ e₁ h all f e a r
  all_goals grind

theorem steps (h : ∀ l ∈ lines, l.At σ σ') : Steps σ σ' := by
  have w := wires h
  have p := parts h
  keep t : toFinish [toFinish, moved, load'] without [4000, 4001, 4090, 4135, 4136, 4094, 4095, 4076, 4080] from h
  have a := p.2.2.2.2.2.2.2.2.2.2.2.1
  have r := p.2.2.2.2.2.2.2.2.1
  have c := p.2.2.2.2.2.2.2.2.2.2.1
  read [after, regFile, waits2, control, Fast.life, waiting, Exp.eval_part] at a r c
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆, w₇, -, -, -, -, -, -, w₈, -, -, w₉, w₁₀, -, -⟩ := w
  have t₂ : (guessPc.eval σ = (target.eval σ).extractLsb' 2 30) = ((target.eval σ).extractLsb' 2 30 = guessPc.eval σ) := propext eq_comm
  have g₂ : (guessM.eval σ = goalM.eval σ) = (goalM.eval σ = guessM.eval σ) := propext eq_comm
  have an : answers σ = (mrespV.on σ && mrespR.on σ) := rfl
  clear p h
  constructor
  all_goals simp only [goesOn, t, a, r, c, w₁, w₂, w₃, w₄, w₅, w₆, w₇, w₈, w₉, w₁₀, an, t₂, g₂]
  all_goals clear t a r c w₁ w₂ w₃ w₄ w₅ w₆ w₇ w₈ w₉ w₁₀ an t₂ g₂
  case doneW₁ | wasBad =>
    by_cases q₁ : (target.eval σ).extractLsb' 2 30 = guessPc.eval σ <;> by_cases q₂ : goalM.eval σ = guessM.eval σ <;>
      cases stop.on σ <;> cases stay.on σ <;> cases Dual.goal.on σ <;> cases Dual.wasBad.on σ <;> simp [q₁, q₂] <;> clear q₁ q₂ <;> grind
  all_goals cases stop.on σ <;> cases stay.on σ <;> cases Dual.goal.on σ <;> cases Dual.wasBad.on σ <;> simp <;> grind

end Graphiti.AtomicActions.Rv32.Dual.Quick
