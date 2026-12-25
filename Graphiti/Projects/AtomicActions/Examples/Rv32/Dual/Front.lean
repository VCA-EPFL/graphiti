/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Netlist
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Compute

/-!
# The first half: fetch and the queue

The instructions from the queue to the last request make a chain: each one is where the circuit
guesses that the one before it goes.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

variable {σ σ' : Nat → Bool}

/-! ## The queue -/

/-- `n` places are full. -/
def bar (n : Nat) : BitVec 4 := BitVec.ofNat 4 (2 ^ n - 1)

/-- How many instructions leave the queue. -/
def leaves (σ : Nat → Bool) : Nat := if leave.on σ then if both.on σ then 2 else 1 else 0
/-- How many instructions enter it. -/
def enters (σ : Nat → Bool) : Nat := if enter.on σ then (if hereK0.on σ then 1 else 0) + (if hereK1.on σ then 1 else 0) else 0

theorem queue_moves (h : ∀ l ∈ held, l.At σ σ') {n : Nat} (hn : n ≤ 4) (hf : full.eval σ = bar n)
    (hr : enter.on σ → n ≤ 2) (hk : enter.on σ → hereK0.on σ ∨ hereK1.on σ) :
    full.eval σ' = (if goal.on σ then 0#4 else bar (n - leaves σ + enters σ)) ∧
    ∀ i < 4, ∀ f, (queue i f).eval σ' = if i < n - leaves σ then (queue (i + leaves σ) f).eval σ
      else if i = n - leaves σ ∧ hereK0.on σ then (entry0 f).eval σ else (entry1 f).eval σ := by
  simp only [held, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap] at h
  obtain ⟨⟨⟨hb, -⟩, slot⟩, h₁, h₂, -⟩ := h
  simp only [Line.at_wire_bit, Exp.on_and, Exp.on_part, hf] at hb
  constructor
  · rw [Line.at_wire] at h₁
    rw [Line.at_reg] at h₂
    rw [h₂, h₁]
    simp only [leaves, enters, Exp.eval_and, Exp.eval_rep, Exp.on_not, Exp.eval_mux, more, firstFree, Exp.eval_or, Exp.eval_cat,
      Exp.eval_part, Exp.eval_not, Exp.eval_num, Exp.on_and, rest, hf]
    clear h₁ h₂ slot
    generalize goal.on σ = g, leave.on σ = l, both.on σ = b, enter.on σ = e, hereK0.on σ = k₀, hereK1.on σ = k₁,
      (queue 1 .joins).on σ = u at *
    revert g l b e k₀ k₁ u
    interval_cases n <;> decide
  · intro i hi f
    have hs := slot i (by simpa) f (by cases f <;> simp [Fld.all])
    simp only [slotLines, List.forall_mem_cons, Line.at_wire, Line.at_reg] at hs
    rw [hs.2.1, hs.1]
    clear hs slot h₁ h₂
    simp only [leaves, Exp.mux8, Exp.mux4, apply_ite (Exp.eval σ), Exp.eval_mux, Exp.on_and, Exp.on_not, Exp.on_mux, Exp.on_part, rest,
      firstFree, Exp.eval_and, Exp.eval_cat, Exp.eval_part, Exp.eval_not, Exp.eval_num, hf]
    by_cases l : leave.on σ = true <;> by_cases b : both.on σ = true <;> by_cases k : hereK0.on σ = true <;>
      interval_cases i <;> interval_cases n <;> simp [b, bar] at hb <;> simp [l, b, k, bar]

/-! ## May two instructions run together? -/

/-- A condition, as an expression. -/
abbrev bit (b : Bool) : Exp 1 := .lit 1 b.toNat

@[simp] theorem on_bit {b : Bool} : (bit b).on σ = b := by cases b <;> simp

/-- With a guess, as functions of the word. -/
def withGuess (f : Exp 32 → Exp 1 → Exp 1) (w : Word) (g : Bool) : Bool := (f (given w) (bit g)).on fun _ => false

theorem usesUnit_on {i : Exp 32} {g : Exp 1} : (usesUnit i g).on σ = withGuess usesUnit (i.eval σ) (g.on σ) := by
  simp only [withGuess, usesUnit, isBr, isJal, isJalr, isAuipc, isOp, Exp.on_or, Exp.on_eq, Exp.eval_part, Exp.eval_lit, on_bit,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem isLast_on {i : Exp 32} {g : Exp 1} : (isLast i g).on σ = withGuess isLast (i.eval σ) (g.on σ) := by
  simp only [withGuess, isLast, isBr, isJal, isJalr, isOp, Exp.on_or, Exp.on_and, Exp.on_not, Exp.on_eq, Exp.eval_part,
    Exp.eval_lit, on_bit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

theorem writes_on {i : Exp 32} : (writes i).on σ = is writes (i.eval σ) := by
  simp only [is, writes, Exp.on_and, Exp.on_not, Exp.on_part, Exp.on_any, Exp.eval_part, eval_given]
  rfl

/-- `w` with the guess `g` may run together with the instruction before it, about which `r`, `x`, `u` and `l` are known. -/
def joinsOn (r : BitVec 5) (x u l : Bool) (w : Word) (g : Bool) : Bool :=
  (pairs (.lit 5 r.toNat) (bit x) (bit u) (bit l) (given w) (bit g)).on fun _ => false

theorem pairs_on {r : Exp 5} {x u l g : Exp 1} {i : Exp 32} : (pairs r x u l i g).on σ =
    joinsOn (r.eval σ) (x.on σ) (u.on σ) (l.on σ) (i.eval σ) (g.on σ) := by
  simp only [joinsOn, pairs, isLegal, uses₁, uses₂, usesUnit, isFirst, isLast, isBr, isJal, isJalr, isLd, isSt, isLui, isAuipc, isOp, f3,
    Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_eq, Exp.on_mux, Exp.on_part, Exp.eval_cat, Exp.eval_part, Exp.eval_lit, on_bit,
    BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- `w₁` may run together with `w₀`. -/
def together (w₀ : Word) (g₀ : Bool) (w₁ : Word) (g₁ : Bool) : Bool :=
  joinsOn (Insn.rd w₀) (is writes w₀) (withGuess usesUnit w₀ g₀) (withGuess isLast w₀ g₀) w₁ g₁

theorem step₀ {L : BitVec 29} : L ++ 0#1 + 1#30 = L ++ 1#1 := by
  apply BitVec.eq_of_toNat_eq
  have := L.isLt
  simp only [BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ← Nat.two_pow_add_eq_or_of_lt, Nat.mul_comm _ (2 ^ 1),
    show 0 % 2 ^ 1 < 2 ^ 1 by decide, show 1 % 2 ^ 1 < 2 ^ 1 by decide]
  omega

theorem step₁ {L : BitVec 29} : L ++ 1#1 + 1#30 = (L + 1#29) ++ 0#1 := by
  apply BitVec.eq_of_toNat_eq
  have := L.isLt
  simp only [BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, ← Nat.two_pow_add_eq_or_of_lt, Nat.mul_comm _ (2 ^ 1),
    show 0 % 2 ^ 1 < 2 ^ 1 by decide, show 1 % 2 ^ 1 < 2 ^ 1 by decide]
  omega

end Graphiti.AtomicActions.Rv32.Dual
