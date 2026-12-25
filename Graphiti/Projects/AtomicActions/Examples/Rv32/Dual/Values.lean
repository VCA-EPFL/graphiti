/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Netlist
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Compute

/-!
# Registers and operands

A register has its value in two banks, in the results on their way to the banks, and in those of the
finish stage.  An operand is the newest one, or it waits for it.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- A memory of 32 words. -/
abbrev Bank := BitVec 5 → Word

section

variable (σ : Nat → Bool) (A B : Bank)

/-- The registers, without the instructions in the finish stage. -/
def reg (r : BitVec 5) : Word :=
  if putW1.on σ ∧ putR1.eval σ = r then putD1.eval σ else if putW0.on σ ∧ putR0.eval σ = r then put0.eval σ else A r ^^^ B r

/-- The registers after the finish stage, if its first instruction gives `d`. -/
def after (d : Word) (r : BitVec 5) : Word :=
  if doneW1.on σ ∧ doneR1.eval σ = r then (ended end1).eval σ else if doneW0.on σ ∧ doneR0.eval σ = r then d else reg σ A B r

/-- What the first instruction gives at the end of this cycle. -/
def first : Word := if loads.on σ then (taken got).eval σ else (ended end0).eval σ

/-- What the first instruction can still give: anything, if it waits for a memory. -/
def Gives (d : Word) : Prop := loads.on σ ∨ (device.on σ ∧ gotM.on σ = false) ∨ d = (ended end0).eval σ

theorem gives_first : Gives σ (first σ) := by
  unfold Gives first
  grind

/-- The banks. -/
structure Banks : Prop where
  zero : A 0#5 ^^^ B 0#5 = 0#32
  not₀ : putW0.on σ → putR0.eval σ ≠ 0#5
  not₁ : putW1.on σ → putR1.eval σ ≠ 0#5
  same : putW0.on σ → putSame.on σ = (putW1.on σ && decide (putR0.eval σ = putR1.eval σ))

/-- What the lines with a memory say about a cycle. -/
structure BankStep (A' B' : Bank) : Prop where
  nextA : A' = fun i => if (putW0.on σ ∧ putSame.on σ = false) ∧ i = putR0.eval σ then putA.eval σ else A i
  nextB : B' = fun i => if putW1.on σ ∧ i = putR1.eval σ then putB.eval σ else B i
  crossA : crossA.eval σ = A (putR1.eval σ)
  crossB : crossB.eval σ = B (putR0.eval σ)

end

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank}

theorem reg_step (h : ∀ l ∈ writing, l.At σ σ') (h' : ∀ l ∈ writing, l.At σ' σ'') (s : BankStep σ A B A' B') (i : Banks σ A B)
    (hd : (doneW0.on σ → doneR0.eval σ ≠ 0#5) ∧ (doneW1.on σ → doneR1.eval σ ≠ 0#5)) :
    Banks σ' A' B' ∧ ∀ r, reg σ' A' B' r = if moves.on σ then after σ A B (first σ) r else reg σ A B r := by
  obtain ⟨hA, hB, cA, cB⟩ := s
  obtain ⟨z, n₀, n₁, same⟩ := i
  simp only [writing, List.forall_mem_cons, ↓Line.at_reg_bit, ↓Line.at_load_bit, Line.at_load, Line.at_wire, Exp.eval_mux, Exp.eval_xor,
    Exp.on_and, Exp.on_eq] at h h'
  replace h' := h'.1
  obtain ⟨p₀, -, -, pA, pB, w₀, w₁, sa, r₀, r₁, d₀, d₁, l, il, -⟩ := h
  have old : ∀ r, A' r ^^^ B' r = reg σ A B r := by
    intro r
    have x₀ : ∀ a b : Word, a ^^^ b ^^^ b = a := fun a b => by simp [BitVec.xor_assoc]
    have x₁ : ∀ a b : Word, a ^^^ (b ^^^ a) = b := fun a b => by rw [BitVec.xor_comm b, ← BitVec.xor_assoc]; simp
    simp only [hA, hB, reg, pA, pB, cA, cB]
    grind
  constructor
  · constructor
    · rw [old]
      grind [reg]
    all_goals grind
  · intro r
    rw [reg, old]
    simp only [h', w₀, w₁, r₀, r₁, d₀, d₁, l, il]
    cases hm : moves.on σ
    · simp
    · simp [after, first]

/-! ## Operands -/

/-- An operand comes inverted for a subtraction. -/
def inv (m : Bool) (w : Word) : Word := if m then ~~~w else w

/-- The operand `n` is the register `r`, or the number `x`. -/
structure Operand (σ : Nat → Bool) (A B : Bank) (n : Nat) (r : BitVec 5) (use : Bool) (x : Word) (minus : Bool) : Prop where
  now : (wait n).on σ = false → ∀ d, Gives σ d → (value n).eval σ = inv minus (if use then after σ A B d r else x)
  later : (wait n).on σ → use ∧ (flip n).eval σ = (if minus then 15#4 else 0#4) ∧
    if (whom n).on σ then doneW1.on σ ∧ doneR1.eval σ = r else doneW0.on σ ∧ doneR0.eval σ = r ∧ ¬(doneW1.on σ ∧ doneR1.eval σ = r)

theorem value_eq' {n : Nat} (h : (value n ::= flipped n).At σ σ') {l m : Bool} (hl : (isLoad n).eval σ = if l then 15#4 else 0#4)
    (hm : (flip n).eval σ = if m then 15#4 else 0#4) :
    (value n).eval σ = inv m (if l then putLoad.eval σ else (keep n).eval σ) := by
  simp only [Line.at_wire, flipped, Exp.eval_cat, Exp.eval_xor, Exp.eval_mux, Exp.eval_rep, Exp.on_part, Exp.eval_part, hl, hm] at h
  rw [h]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have ones : ∀ {b : Bool} {i : Nat}, i < 4 → (if b then 15#4 else 0#4).getLsbD i = b := by
    intro b i hi
    interval_cases i <;> cases b <;> rfl
  simp only [ones (show 3 < 4 by decide), ones (show 2 < 4 by decide), ones (show 1 < 4 by decide), ones (show 0 < 4 by decide),
    BitVec.getLsbD_append, BitVec.getLsbD_xor, bit_ite, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_zero, inv]
  clear h hl hm ones
  have e₁ : 8 ≤ k → 8 + (k - 8) = k := by omega
  have e₂ : 16 ≤ k → 16 + (k - 16) = k := by omega
  have e₃ : 24 ≤ k → 24 + (k - 24) = k := by omega
  have h : k < 8 ∧ k < 16 ∧ k < 24 ∨ ¬k < 8 ∧ k < 16 ∧ k < 24 ∧ 8 ≤ k ∧ k - 8 < 8 ∨ ¬k < 8 ∧ ¬k < 16 ∧ k < 24 ∧ 16 ≤ k ∧ k - 16 < 8 ∨
    ¬k < 8 ∧ ¬k < 16 ∧ ¬k < 24 ∧ 24 ≤ k ∧ k - 24 < 8 := by omega
  rcases h with h | h | h | h <;> cases l <;> cases m <;> simp [h, hk, e₁, e₂, e₃]

/-- What happens to the finish stage in a cycle, for the registers: the instructions in the execute stage write `runR0`, `runR1`. -/
structure Finishes (σ σ' : Nat → Bool) (A B A' B' : Bank) : Prop where
  regs : ∀ r, reg σ' A' B' r = if moves.on σ then after σ A B (first σ) r else reg σ A B r
  goes : leave.on σ → moves.on σ
  /-- The pair in the execute stage comes here. -/
  new : leave.on σ → doneW0.on σ' = runW0.on σ ∧ doneW1.on σ' = runW1.on σ ∧ doneR0.eval σ' = runR0.eval σ ∧ doneR1.eval σ' = runR1.eval σ ∧
    (runLate1.on σ = false → runW1.on σ → (ended end1).eval σ' = (result alu1).eval σ) ∧
    (runLate0.on σ = false → runW0.on σ → ∀ d, Gives σ' d → d = (result alu0).eval σ)
  /-- It is empty. -/
  empty : leave.on σ = false → moves.on σ → doneW0.on σ' = false ∧ doneW1.on σ' = false
  /-- It waits. -/
  old : moves.on σ = false → doneW0.on σ' = doneW0.on σ ∧ doneW1.on σ' = doneW1.on σ ∧ doneR0.eval σ' = doneR0.eval σ ∧
    doneR1.eval σ' = doneR1.eval σ ∧ (ended end1).eval σ' = (ended end1).eval σ ∧ ∀ d, Gives σ' d → Gives σ d

theorem both' {b : Bool} {r s : BitVec 5} : (b = true ∧ r = s) = ((b && decide (r = s)) = true) := by simp

/-- Both cases: the operand for the next pair, and the one that stays. -/
theorem operand_step {n : Nat} {r r' : BitVec 5} {use use' : Bool} {x x' : Word} {minus minus' : Bool}
    {er : Exp 5} {eu em : Exp 1} {ex : Exp 32} (h : ∀ l ∈ operand n er eu ex em, l.At σ σ')
    (hv : (value n ::= flipped n).At σ' σ'') (f : Finishes σ σ' A B A' B')
    (put : ∀ l ∈ writing, l.At σ σ') (bank : (bankA n).eval σ = A (er.eval σ) ∧ (bankB n).eval σ = B (er.eval σ))
    (i : leave.on σ = false → Operand σ A B n r use x minus)
    (stays : leave.on σ = false → r' = r ∧ use' = use ∧ x' = x ∧ minus' = minus)
    (new : leave.on σ → r' = er.eval σ ∧ use' = eu.on σ ∧ x' = ex.eval σ ∧ minus' = em.on σ) :
    Operand σ' A' B' n r' use' x' minus' := by
  simp only [writing, List.forall_mem_cons, Line.at_load] at put
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, pl, -⟩ := put
  simp only [operand, List.forall_mem_cons, ↓Line.at_wire_bit, ↓Line.at_reg_bit, Line.at_reg, Line.at_wire, Exp.mux8, Exp.mux4, Exp.eval_mux, Exp.on_mux,
    Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_eq, Exp.on_num, Exp.eval_rep, Exp.on_part, Exp.eval_xor] at h
  obtain ⟨la, s₂, s₁, s₀, wa, wh, fl, fp, fi, ke, wa', wh', il, fl', -⟩ := h
  have load : (isLoad n).eval σ' = if (fromLoad n).on σ then 15#4 else 0#4 := il
  have flips : (flip n).eval σ' = if (flip' n).on σ then 15#4 else 0#4 := fl'
  have v := value_eq' hv load flips
  have file : (file n).eval σ = reg σ A B (er.eval σ) := by
    rw [fi, bank.1, bank.2, reg]
    grind
  by_cases hl : leave.on σ = true
  · have hm := f.goes hl
    obtain ⟨w₀, w₁, r₀, r₁, e₁, e₀⟩ := f.new hl
    obtain ⟨rfl, rfl, rfl, rfl⟩ := new hl
    simp only [hl, ite_true] at la s₂ s₁ s₀ wa wh fl fp
    constructor
    · intro hw d hd
      have e₁ : runLate1.on σ = false → (runW1.on σ && decide (runR1.eval σ = er.eval σ)) = true → (ended end1).eval σ' = (result alu1).eval σ :=
        fun h h' => e₁ h (by simp_all)
      have d₀ : runLate0.on σ = false → (runW0.on σ && decide (runR0.eval σ = er.eval σ)) = true → d = (result alu0).eval σ :=
        fun h h' => e₀ h (by simp_all) d hd
      rw [wa', wa, la] at hw
      have e : (if (fromLoad n).on σ then putLoad.eval σ' else (keep n).eval σ') =
          if eu.on σ then after σ' A' B' d (er.eval σ) else ex.eval σ := by
        rw [pl, hm, ke, file]
        simp only [after, w₀, w₁, r₀, r₁, f.regs, hm, ite_true, s₂, s₁, s₀, fl, first]
        clear v fi ke load flips il fl' bank wh wh' wa wa' hv la s₂ s₁ s₀ fl file e₀
        generalize (ended end1).eval σ' = E₁ at *
        generalize (result alu1).eval σ = R₁ at *
        generalize (result alu0).eval σ = R₀ at *
        generalize (ended end1).eval σ = F₁, (ended end0).eval σ = F₀, reg σ A B (er.eval σ) = X, (value n).eval σ = V, (taken got).eval σ = L at *
        clear pl hd stays new fp i f w₀ w₁ r₀ r₁
        simp only [both']
        generalize (runW1.on σ && decide (runR1.eval σ = er.eval σ)) = p₁, (runW0.on σ && decide (runR0.eval σ = er.eval σ)) = p₀,
          (doneW1.on σ && decide (doneR1.eval σ = er.eval σ)) = q₁, (doneW0.on σ && decide (doneR0.eval σ = er.eval σ)) = q₀,
          eu.on σ = u, loads.on σ = l at *
        cases p₁ <;> cases p₀ <;> cases q₁ <;> cases q₀ <;> cases u <;> cases l <;> simp at hw d₀ e₁ ⊢ <;> simp_all
      rw [v, fp, e]
    · intro hw
      rw [wa', wa] at hw
      rw [flips, fp, wh', wh, w₀, w₁, r₀, r₁]
      grind
  · obtain ⟨now, later⟩ := i (by simpa using hl)
    obtain ⟨rfl, rfl, rfl, rfl⟩ := stays (by simpa using hl)
    simp only [hl, Bool.false_eq_true, ite_false] at la s₂ s₁ s₀ wa wh fl fp
    cases hm : moves.on σ
    · -- nothing moves
      obtain ⟨w₀, w₁, r₀, r₁, e₁, e₀⟩ := f.old hm
      simp only [hm, Bool.and_false, Bool.false_and, Bool.not_false, Bool.and_true, ite_true, Bool.false_eq_true, ite_false] at s₁ s₀ wa fl
      constructor
      · intro hw d hd
        have hw : (wait n).on σ = false := by rw [← hw, wa', wa]
        have := now hw d (e₀ d hd)
        rw [v, fp, fl, ke, s₂, s₁, s₀, this]
        simp [hw, inv, after, w₀, w₁, r₀, r₁, e₁, f.regs, hm]
      · intro hw
        rw [wa', wa] at hw
        have := later hw
        rw [flips, fp, wh', wh, w₀, w₁, r₀, r₁]
        cases minus' <;> simp_all
    · -- the finish stage gives its results
      obtain ⟨w₀, w₁⟩ := f.empty (by simpa using hl) hm
      simp only [hm, Bool.and_true, Bool.not_true, Bool.and_false] at s₁ s₀ wa fl
      constructor
      · intro _ d hd
        have reg' : ∀ r, after σ' A' B' d r = after σ A B (first σ) r := by simp [after, w₀, w₁, f.regs, hm]
        cases hw : (wait n).on σ
        · have := now hw _ (gives_first σ)
          rw [v, fp, fl, ke, s₂, s₁, s₀, reg', hw, this]
          simp [inv]
        · obtain ⟨rfl, h₂, h₃⟩ := later hw
          rw [v, fp, fl, ke, s₂, s₁, s₀, reg', hw, pl, hm, h₂]
          cases hw : (whom n).on σ <;> cases minus' <;> simp [hw] at h₃ ⊢ <;> simp [after, first, h₃] <;> grind
      · intro hw
        simp [wa', wa] at hw

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.operand_step
