/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickHands

/-!
# The 200 MHz processor: does the program go where the circuit guessed?

`off` says that the pair goes on at a wrong place, and then `elsewhere` is right.  A wrong address for a jump is `badTarget`: the right
one is used a cycle later.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {x y : Item}

set_option maxRecDepth 100000

/-- Another place than the circuit guessed. -/
abbrev off (σ : Nat → Bool) : Bool := off0.on σ || off1.on σ || wrongJal.on σ

/-- The two tests of a branch. -/
theorem offs (h : ∀ l ∈ lines, l.At σ σ') : off0.on σ = (!onSecond.on σ && if (Alu2.isLess alu0).on σ then testL0.on σ else if (Alu2.isMore alu0).on σ then testN0.on σ else testE0.on σ) ∧
    off1.on σ = (onSecond.on σ && if (Alu2.isLess alu1).on σ then testL0.on σ else if (Alu2.isMore alu1).on σ then testN0.on σ else testE0.on σ) := by
  have t := (parts h).2.1
  read [told] at t
  simp only [t, and_self]

theorem wrongs' (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) (j : Jumps' σ x y) (legal : is isLegal x.insn) {b₀ b₁ : Word}
    (e₀ : (keep opB0).eval σ = Insn.arg x.insn b₀) (e₁ : run1.on σ → (keep opB1).eval σ = Insn.arg y.insn b₁) :
    off0.on σ = (x.unit && is isBr x.insn && (x.takes ((keep opA0).eval σ) b₀ ^^ x.guess)) ∧
    off1.on σ = (!x.unit && run1.on σ && is isBr y.insn && (y.takes ((keep opA1).eval σ) b₁ ^^ y.guess)) := by
  obtain ⟨c₀, c₁⟩ := computed h k e₀ e₁ 0#32
  obtain ⟨o₀, o₁⟩ := offs h
  have t₀ := c₀.test legal
  have t₁ := fun r => (c₁ r).test (together_eq (k.join r legal)).1
  rw [o₀, o₁, j.second, j.testL, j.testE, j.testN]
  simp only [Item.takes]
  clear c₀ c₁ o₀ o₁ e₀ e₁ j k h
  generalize (Alu2.isLess alu0).on σ = l₀, (Alu2.isMore alu0).on σ = m₀, (Alu2.isLess alu1).on σ = l₁, (Alu2.isMore alu1).on σ = m₁ at *
  constructor
  · cases x.unit <;> cases b : is isBr x.insn <;> simp only [b, Bool.false_eq_true, false_implies, true_implies] at t₀ ⊢ <;> try simp
    rw [← t₀]
    cases l₀ <;> cases m₀ <;> simp
  · cases x.unit <;> cases r : run1.on σ <;> cases b : is isBr y.insn <;> simp only [r, b, Bool.false_eq_true, false_implies, true_implies] at t₁ ⊢ <;> try simp
    rw [← t₁]
    cases l₁ <;> cases m₁ <;> simp

/-- **The end of the pair**, if the first instruction is not a jump to a register.  `N` is where the program is after the instructions
that count. -/
theorem decides' (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) (p : Jumps' σ x y) (legal : is isLegal x.insn) (direct : is isJalr x.insn = false) {b b' : Word}
    (e₀ : (keep opB0).eval σ = Insn.arg x.insn b) (e₁ : run1.on σ → (keep opB1).eval σ = Insn.arg y.insn b') :
    let a := (keep opA0).eval σ; let a' := (keep opA1).eval σ
    let N := if run1.on σ ∧ wrongFirst.on σ = false then y.goes a' b' else x.goes a b
    (wrongFirst.on σ → off σ ∨ badTarget.on σ) ∧ (wrongFirst.on σ = false → x.goes a b = x.next) ∧
    (off σ = false → badTarget.on σ = false → N = if run1.on σ then y.next else x.next) ∧
    (off σ → N = elsewhere.eval σ) ∧ (off σ = false → badTarget.on σ → N = (target.eval σ).extractLsb' 2 30) := by
  intro a a' N
  obtain ⟨o₀, o₁⟩ := wrongs' h k p legal e₀ e₁
  have w := wires h
  have hb := w.badTarget
  have hf := w.wrongFirst
  have hu' := p.jumps
  have ht : (target.eval σ).extractLsb' 2 30 = (jumper x y).addr + (Dual.of offset (jumper x y).insn).extractLsb' 2 30 := by
    rw [p.target]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.zero_mod, Nat.or_zero]
    omega
  rw [ht] at hb ⊢
  have kx := Dual.kinds (w := x.insn)
  have ky := Dual.kinds (w := y.insn)
  have ux := unit_eq (w := x.insn) (g := x.guess)
  have uy := unit_eq (w := y.insn) (g := y.guess)
  have t₀ : execBranch (branchOp (funct3 x.insn)) a b = x.takes a b := rfl
  have t₁ : execBranch (branchOp (funct3 y.insn)) a' b' = y.takes a' b' := rfl
  have joins := fun hr => together_eq (k.join hr legal)
  have c := p.counts
  have wj := p.wrongJal
  have el := p.elsewhere
  simp only [p.guess, p.guessPc, p.second] at hb hf
  simp only [N, off, Item.goes, Item.next, direct, t₀, t₁, el, jumper] at *
  clear p k h w N el ht legal t₀ t₁ e₀ e₁
  have joins := fun hr => (⟨(joins hr).2.2.1, (joins hr).2.2.2.2.2.2.2⟩ : _ ∧ _)
  cases hu : x.unit <;>
    simp only [hu, Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true, Bool.true_or, Bool.false_or, true_implies,
      Bool.and_false, Bool.or_false, false_and, true_and, not_false_iff] at hb hf hu' o₁ o₀ c wj ux joins ⊢ <;>
    clear hu direct
  · -- only the second one uses the unit
    obtain ⟨⟨⟨h₁, h₂⟩, -⟩, h₃⟩ : ((is isBr x.insn = false ∧ is isJal x.insn = false) ∧ is isAuipc x.insn = false) ∧ x.guess = false := by
      simpa using ux.symm
    simp only [h₁, h₂, h₃, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false] at *
    clear h₁ h₂ h₃ kx ux uy
    cases r : run1.on σ
    · simp only [r, Bool.false_and, Bool.false_eq_true, false_implies, ite_false] at *
      simp [hf, o₀, o₁, hb, c, wj]
    · simp only [r, true_implies, Bool.true_and, ite_true] at *
      rw [hu'.1, hu'.2] at hb
      clear hu'
      generalize y.takes _ _ = t, is isBr y.insn = b, is isJal y.insn = j, y.guess = g, (Dual.of offset y.insn).extractLsb' 2 30 = o at *
      generalize y.addr = p, y.after = f at *
      simp only [hf, o₀, o₁, hb, c, wj]
      clear hf o₀ o₁ hb c wj r
      cases b <;> cases j <;> cases g <;> cases t <;> simp at ky joins ⊢
  · have : run1.on σ → is isBr y.insn = false ∧ is isJal y.insn = false ∧ y.guess = false := by grind
    rw [hu'.1, hu'.2] at hb
    clear joins ky uy ux hu'
    generalize x.takes _ _ = t, is isBr x.insn = b, is isJal x.insn = j, x.guess = g, (Dual.of offset x.insn).extractLsb' 2 30 = o, run1.on σ = r at *
    generalize x.addr = p, x.after = f at *
    simp only [hf, o₀, o₁, hb, c, wj]
    clear hf o₀ o₁ hb c wj
    cases b <;> cases j <;> cases g <;> cases r <;> cases t <;> simp at kx this ⊢ <;> grind

/-- After a jump to a register, the pair counts and nothing is wrong yet. -/
theorem right' (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) (p : Jumps' σ x y) (legal : is isLegal x.insn) (jump : is isJalr x.insn) :
    off σ = false ∧ badTarget.on σ = false ∧ wrongFirst.on σ = false ∧ run1.on σ = false := by
  have u : x.unit := by simp [unit_eq, jump]
  have kx := (Dual.kinds (w := x.insn)).1
  obtain ⟨o₀, o₁⟩ := offs h
  have w := wires h
  have alone : run1.on σ = false := by
    by_contra hr
    have := together_eq (k.join (by simpa using hr) legal)
    grind [last_eq (w := x.insn) (g := x.guess)]
  have hb := w.badTarget
  have hf := w.wrongFirst
  have : is isBr x.insn = false := by grind
  have t₁ := p.testL
  have t₂ := p.testE
  have t₃ := p.testN
  have c := p.counts
  have wj := p.wrongJal
  have s := p.second
  simp only [u, jump, this, ite_true, Bool.false_and, Bool.not_true] at t₁ t₂ t₃ c wj s
  simp only [t₁, t₂, t₃, s, c, Bool.false_and, ite_self, Bool.and_false] at o₀ o₁ hb
  simp [off, hf, o₀, o₁, hb, wj, alone]

end Graphiti.AtomicActions.Rv32.Dual.Quick
