/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickKnown

/-!
# The 200 MHz processor: the operands of the pair in the execute stage

An operand is in its register `keep`, or it waits for a result: of a shift (`wait`), of a load (`slow`), or of a load that has just
come and is still in the register behind the memory (`take`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)
open Fast (isS)

variable {σ σ' σ'' : Nat → Bool} {Y Y' : BitVec 5 → Word}

set_option maxRecDepth 100000

/-- The finish stage writes the register `r`: its second instruction, or only the first one. -/
def writes₁ (σ : Nat → Bool) (r : BitVec 5) : Bool := doneW1.on σ && decide (doneR1.eval σ = r)
def writes₀ (σ : Nat → Bool) (r : BitVec 5) : Bool := doneW0.on σ && decide (doneR0.eval σ = r) && !writes₁ σ r

/-- **An operand**: the register `r`, if there are the registers `Y` before the finish stage. -/
structure Operand' (σ : Nat → Bool) (Y : BitVec 5 → Word) (n : Nat) (r : BitVec 5) : Prop where
  wait : (wait n).on σ → (slow n).on σ = false ∧ (take n).on σ = false ∧
    if (whom n).on σ then writes₁ σ r = true else writes₀ σ r = true ∧ isLoadM.on σ = false
  slow : (slow n).on σ → (take n).on σ = false ∧ writes₀ σ r ∧ isLoadM.on σ
  take : (take n).on σ → late' σ = Y r ∧ writes₁ σ r = false ∧ writes₀ σ r = false
  now : (Dual.wait n).on σ = false → (Quick.slow n).on σ = false → (Quick.take n).on σ = false →
    (keep n).eval σ = after' σ Y (first' σ) r ∧ (writes₀ σ r → isLoadM.on σ = false)

/-- What an instruction of the execute stage gives, if it is not a shift. -/
def quick (σ : Nat → Bool) (a : Nat) (sum : Exp 1) (low : Exp 1) : Word :=
  (if sum.on σ then ((Alu2.sum a).eval σ).extractLsb' 1 31 else ((other a).eval σ).extractLsb' 1 31) ++ low.eval σ

/-- What happens to the finish stage in a cycle, for the registers. -/
structure Passes (σ σ' : Nat → Bool) (Y Y' : BitVec 5 → Word) : Prop where
  regs : ∀ r, Y' r = if moves.on σ then after' σ Y (first' σ) r else Y r
  goes : leave.on σ → moves.on σ
  /-- The pair in the execute stage comes here. -/
  new : leave.on σ → doneW0.on σ' = runW0.on σ ∧ doneW1.on σ' = runW1.on σ ∧ doneR0.eval σ' = runR0.eval σ ∧ doneR1.eval σ' = runR1.eval σ ∧
    isLoadM.on σ' = load.on σ ∧
    (runLate1.on σ = false → runW1.on σ → (ended end1).eval σ' = quick σ alu1 (ctlOf 1 .sum) low1) ∧
    (runLate0.on σ = false → load.on σ = false → runW0.on σ → first' σ' = quick σ alu0 (ctlOf 0 .sum) low0)
  late : moves.on σ → doneW0.on σ → loads.on σ → late' σ' = first' σ
  first : loads.on σ = false → first' σ = (ended end0).eval σ
  /-- It is empty. -/
  empty : leave.on σ = false → moves.on σ → doneW0.on σ' = false ∧ doneW1.on σ' = false
  /-- It waits. -/
  old : moves.on σ = false → doneW0.on σ' = doneW0.on σ ∧ doneW1.on σ' = doneW1.on σ ∧ doneR0.eval σ' = doneR0.eval σ ∧
    doneR1.eval σ' = doneR1.eval σ ∧ (ended end1).eval σ' = (ended end1).eval σ ∧ isLoadM.on σ' = isLoadM.on σ ∧
    (doneW0.on σ → isLoadM.on σ = false → first' σ' = first' σ)
  loads : loads.on σ = (isLoadM.on σ && !device.on σ)

/-- **An operand in a cycle.** -/
structure Operates (σ σ' : Nat → Bool) (n i : Nat) : Prop where
  wait : (wait n).on σ' = if leave.on σ then if (mr1 n).on σ then runLate1.on σ else (mr0 n).on σ && runLate0.on σ && !load.on σ
    else (Dual.wait n).on σ && !moves.on σ
  whom : (Dual.wait n).on σ' → (whom n).on σ' = if leave.on σ then (mr1 n).on σ else (Dual.whom n).on σ
  slow : (slow n).on σ' = if leave.on σ then !(mr1 n).on σ && (mr0 n).on σ && load.on σ else (Quick.slow n).on σ && !moves.on σ
  take : (take n).on σ' = if leave.on σ then !(mr1 n).on σ && !(mr0 n).on σ && !(md1 n).on σ && (md0 n).on σ && loads.on σ &&
      (mayGo.on σ && (i = 0 || both.on σ))
    else (Quick.slow n).on σ && moves.on σ && loads.on σ && isS.on σ && !bad.on σ
  keep : (keep n).eval σ' = if leave.on σ then if (mr1 n).on σ then quick σ alu1 (ctlOf 1 .sum) low1 else if (mr0 n).on σ then quick σ alu0 (ctlOf 0 .sum) low0
      else if (md1 n).on σ then (ended end1).eval σ else if (md0 n).on σ then (ended end0).eval σ else (fronts n).eval σ
    else if (Dual.wait n).on σ || (Quick.slow n).on σ && device.on σ then
      if (Dual.whom n).on σ && !((Quick.slow n).on σ && device.on σ) && !(Quick.take n).on σ then (ended end1).eval σ else (ended end0).eval σ
    else if (Quick.take n).on σ then (fronts n).eval σ else (Dual.keep n).eval σ

theorem operates {n i a p : Nat} {minus : Exp 1} {inv : Bool} {x : Exp 32} (h : ∀ l ∈ operand n i a minus inv p x, l.At σ σ') :
    Operates σ σ' n i := by
  simp only [operand, List.forall_mem_append] at h
  replace h := h.2.1
  read [Exp.eval_mux, Exp.mux8, Exp.mux4, Exp.eval_cat, Exp.eval_part] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, -, -, -, -, -, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅⟩ := h
  have pick : ∀ {c : Prop} [Decidable c] {x y : Exp 1}, (if c then x else y).on σ = if c then x.on σ else y.on σ := by
    intro c _ x y
    split <;> rfl
  simp only [pick, Exp.on_and] at h₁
  constructor
  all_goals simp only [h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, quick]
  all_goals clear h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ pick
  all_goals cases leave.on σ <;> simp
  case whom.false | whom.true | take.true => grind
  case keep.false => cases (Dual.wait n).on σ <;> cases (Quick.slow n).on σ <;> cases (Quick.take n).on σ <;> cases device.on σ <;> simp
  case keep.true => cases (mr1 n).on σ <;> cases (mr0 n).on σ <;> cases (md1 n).on σ <;> cases (md0 n).on σ <;> cases (ctlOf 0 .sum).on σ <;>
    cases (ctlOf 1 .sum).on σ <;> simp

/-- **The operand in the next cycle**: the one of the next pair, or the one that stays. -/
theorem operand_step' {n i : Nat} {r r' : BitVec 5} (o : Operates σ σ' n i) (f : Passes σ σ' Y Y')
    (old : leave.on σ = false → Operand' σ Y n r ∧ r' = r)
    (go : leave.on σ = false → (Quick.slow n).on σ → moves.on σ → isS.on σ ∧ bad.on σ = false)
    (new : leave.on σ → (Quick.take n).on σ = false ∧ (fronts n).eval σ = Y r' ∧ (mayGo.on σ ∧ (i = 0 ∨ both.on σ)) ∧
      (mr1 n).on σ = (runW1.on σ && decide (runR1.eval σ = r')) ∧ (mr0 n).on σ = (runW0.on σ && decide (runR0.eval σ = r')) ∧
      (md1 n).on σ = (doneW1.on σ && decide (doneR1.eval σ = r')) ∧ (md0 n).on σ = (doneW0.on σ && decide (doneR0.eval σ = r')))
    (taken : (Quick.take n).on σ → (fronts n).eval σ = late' σ) :
    Operand' σ' Y' n r' := by
  obtain ⟨regs, goes, new', late, first, empty, same, lo⟩ := f
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := o
  have file := regs r'
  by_cases l : leave.on σ = true
  · obtain ⟨n₀, n₁, ⟨g, g'⟩, m₁, m₀, d₁, d₀⟩ := new l
    obtain ⟨w₀, w₁, r₀, r₁, ld, e₁, e₀⟩ := new' l
    have m := goes l
    clear new new' same old go regs empty taken
    simp only [l, m, ite_true, after', true_implies] at o₁ o₂ o₃ o₄ o₅ file late
    constructor
    all_goals simp only [writes₀, writes₁, after', w₀, w₁, r₀, r₁, ld]
    all_goals grind
  · obtain ⟨⟨w, s, t, k⟩, rfl⟩ := old (by simpa using l)
    clear new new' old goes
    simp only [l, Bool.false_eq_true, ite_false] at o₁ o₂ o₃ o₄ o₅
    by_cases m : moves.on σ = true
    · obtain ⟨w₀, w₁⟩ := empty (by simpa using l) m
      clear empty same
      simp only [m, ite_true, after', true_implies] at file late go o₁ o₃ o₄
      simp only [writes₀, writes₁, after'] at w s t k
      constructor
      all_goals simp only [writes₀, writes₁, after', w₀, w₁]
      all_goals grind
    · obtain ⟨w₀, w₁, r₀, r₁, e₁, ld, e₀⟩ := same (by simpa using m)
      clear empty same
      simp only [m, Bool.false_eq_true, ite_false] at file late go o₁ o₃ o₄
      simp only [writes₀, writes₁, after'] at w s t k
      constructor
      all_goals simp only [writes₀, writes₁, after', w₀, w₁, r₀, r₁, e₁, ld]
      all_goals grind

end Graphiti.AtomicActions.Rv32.Dual.Quick
