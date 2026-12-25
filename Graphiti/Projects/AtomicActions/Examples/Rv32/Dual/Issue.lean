/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Execute

/-!
# From the queue to the execute stage
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {G : Groups} {Q : List Item} {x y : Item}

/-- What the memories give to the operands. -/
def BankReads (σ : Nat → Bool) (A B : Bank) : Prop :=
  ∀ p ∈ [(insn0.part 15 5, opA0), (insn0.part 20 5, opB0), (insn0.part 20 5, opC0), (insn1.part 15 5, opA1), (insn1.part 20 5, opB1)],
    (bankA p.2).eval σ = A (p.1.eval σ) ∧ (bankB p.2).eval σ = B (p.1.eval σ)

/-- A copy of the register numbers of the first two instructions of the queue. -/
def Mirror (σ : Nat → Bool) : Prop :=
  regsOf.eval σ = (insn1.eval σ).extractLsb' 15 10 ++ (insn0.eval σ).extractLsb' 15 10

theorem mirror_step (h : ∀ l ∈ held, l.At σ σ') : Mirror σ' := by
  simp only [held, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap] at h
  obtain ⟨⟨-, slot⟩, -, -, -, h, -⟩ := h
  have s : ∀ i < 4, (queue i .insn).eval σ' = (queue' i .insn).eval σ := by
    intro i hi
    have := slot i (by simpa) .insn (by simp [Fld.all])
    simp only [slotLines, List.forall_mem_cons, Line.at_reg] at this
    exact this.2.1
  rw [Line.at_reg] at h
  simp only [Mirror, h, s _ (show 1 < 4 by decide), s _ (show 0 < 4 by decide)]
  rfl

theorem mirrored (m : Mirror σ) : (regsOf.eval σ).extractLsb' 0 5 = rs1 (insn0.eval σ) ∧ (regsOf.eval σ).extractLsb' 5 5 = rs2 (insn0.eval σ) ∧
    (regsOf.eval σ).extractLsb' 10 5 = rs1 (insn1.eval σ) ∧ (regsOf.eval σ).extractLsb' 15 5 = rs2 (insn1.eval σ) := by
  rw [m]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [rs1, rs2] <;> by_bits

/-- When an operand waits. -/
theorem waits_step {n : Nat} {er : Exp 5} {eu em : Exp 1} {ex : Exp 32} (h : ∀ l ∈ operand n er eu ex em, l.At σ σ') :
    (wait n).on σ' = if leave.on σ then eu.on σ && (late n).on σ else (wait n).on σ && !moves.on σ := by
  simp only [operand, List.forall_mem_cons, ↓Line.at_wire_bit, ↓Line.at_reg_bit, Exp.on_mux, Exp.on_and, Exp.on_not] at h
  obtain ⟨-, -, -, -, wa, -, -, -, -, -, wa', -⟩ := h
  rw [wa', wa]

theorem late_eq {n : Nat} {er : Exp 5} {eu em : Exp 1} {ex : Exp 32} (h : ∀ l ∈ operand n er eu ex em, l.At σ σ') :
    (late n).on σ = if runW1.on σ && decide (runR1.eval σ = er.eval σ) then runLate1.on σ
      else runW0.on σ && decide (runR0.eval σ = er.eval σ) && runLate0.on σ := by
  simp only [operand, List.forall_mem_cons, ↓Line.at_wire_bit, Exp.on_mux, Exp.on_and, Exp.on_eq] at h
  exact h.1

/-- The flags of an instruction on nets are those of its word. -/
theorem flags_on (i : Exp 32) : (isBr i).on σ = is isBr (i.eval σ) ∧ (isJal i).on σ = is isJal (i.eval σ) ∧ (isJalr i).on σ = is isJalr (i.eval σ) ∧
    (isLd i).on σ = is isLd (i.eval σ) ∧ (isSt i).on σ = is isSt (i.eval σ) ∧ (isAuipc i).on σ = is isAuipc (i.eval σ) ∧
    (isLegal i).on σ = is isLegal (i.eval σ) ∧ (uses₁ i).on σ = is uses₁ (i.eval σ) ∧ (uses₂ i).on σ = is uses₂ (i.eval σ) ∧
    (imm i).eval σ = of imm (i.eval σ) ∧ (offset i).eval σ = of offset (i.eval σ) := by
  flags
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> trivial

theorem ctl_on (i : Exp 32) (c : Ctl) : (ctl i c).eval σ = (ctl (given (i.eval σ)) c).eval fun _ => false := by
  cases c <;> simp only [ctl, isBr, isAr, isLui, isAuipc, isLd, isOp, f3, Exp.eval_or, Exp.eval_and, Exp.eval_not, Exp.eval_mux, Exp.eval_part, Exp.on_or,
    Exp.on_eq, Exp.eval_bit (c := Exp.eq _ _), Exp.eval_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq] <;> rfl

theorem bar_bit {n i : Nat} (hn : n ≤ 4) (hi : i < 4) : (bar n).getLsbD i = decide (i < n) := by
  interval_cases n <;> interval_cases i <;> rfl

theorem high {p : BitVec 30} : (p ++ 0#2).extractLsb' 2 30 = p := by by_bits

/-- What the queue gives to the execute stage. -/
structure Next (σ σ' : Nat → Bool) (x y : Item) : Prop where
  one : run1.on σ' = both.on σ
  goes : goal.on σ = false ∧ bad.on σ = false
  first : insn0.eval σ = x.insn ∧ (queue 0 .unit).on σ = x.unit ∧ (queue 0 .guess).on σ = x.guess
  second : insn1.eval σ = y.insn ∧ (both.on σ → (queue 1 .unit).on σ = y.unit) ∧ (queue 1 .guess).on σ = y.guess
  join : both.on σ → together x.insn x.guess y.insn y.guess

theorem next (h : ∀ l ∈ issue, l.At σ σ') (hq : Queue σ G Q) (hb : both.on σ = ((full.eval σ).getLsbD 1 && (queue 1 .joins).on σ))
    (hl : leave.on σ) (hr : run0.on σ') : Next σ σ' (itemAt σ G 0) (itemAt σ G 1) := by
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, ↓Line.at_reg_bit, hl, ite_true, Exp.on_mux] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, -⟩, -⟩, -⟩ := h
  simp only [go, Exp.on_and, Exp.on_not, Exp.on_part, hq.full, bar_bit hq.size (show 0 < 4 by decide)] at r₀ r₁
  rw [hr] at r₀
  have g := r₀.symm
  simp only [g, Bool.true_and] at r₁
  simp only [Bool.and_eq_true, decide_eq_true_eq] at g
  have two : both.on σ → 1 < Q.length := by
    rw [hb, hq.full, bar_bit hq.size (by decide)]
    grind
  have q₀ := hq.items 0 g.1.1
  have q₁ := fun h => hq.items 1 (two h)
  refine ⟨r₁, by grind, ⟨rfl, by rw [q₀.2, q₀.1], rfl⟩, ⟨rfl, fun h => by rw [(q₁ h).2, (q₁ h).1], rfl⟩, fun h => ?_⟩
  have := hq.joins 0 (two h) (by grind)
  rwa [q₀.1, (q₁ h).1] at this

theorem kinds_new (h : ∀ l ∈ issue, l.At σ σ') (n : Next σ σ' x y) (hl : leave.on σ) (hr : run0.on σ') : Kinds σ' x y := by
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, ↓Line.at_reg_bit, ↓Line.at_load_bit, Line.at_load, hl,
    ite_true, Exp.on_mux, go, Exp.on_and, Exp.on_not] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, w₀, w₁, me, -, il, d₀, d₁, l₀, l₁, ld, sr, jr, -⟩, c₀⟩, c₁⟩ := h
  obtain ⟨-, ⟨g₁, g₂⟩, ⟨i₀, -⟩, ⟨i₁, -⟩, join⟩ := n
  have F₀ := flags_on (σ := σ) insn0
  have W₀ := writes_on (σ := σ) (i := insn0)
  have W₁ := writes_on (σ := σ) (i := insn1)
  rw [i₀] at F₀ W₀
  rw [i₁] at W₁
  rw [hr] at r₀
  simp only [g₁, g₂, Bool.not_false, Bool.and_true] at r₀ r₁ w₀ w₁ me
  simp only [← r₀, Bool.true_and] at r₁ w₀ w₁ me
  have all : ∀ c, c ∈ Ctl.all := by
    intro c
    cases c <;> simp [Ctl.all]
  exact {
    ctl₀ := fun k => by rw [c₀ k (all k), ctl_on, i₀]
    ctl₁ := fun k => by rw [c₁ k (all k), ctl_on, i₁]
    rd₀ := by rw [d₀, Exp.eval_part, i₀]
    rd₁ := by rw [d₁, Exp.eval_part, i₁]
    late₀ := by rw [l₀, Exp.bit_inj.mp (c₀ .late (all _))]
    late₁ := by rw [l₁, Exp.bit_inj.mp (c₁ .late (all _))]
    writes₀ := by rw [w₀, W₀]
    writes₁ := by rw [w₁, W₁, r₁]
    memory := by rw [me, Exp.on_or, F₀.2.2.2.1, F₀.2.2.2.2.1]
    load := by rw [ld, F₀.2.2.2.1]
    store := by rw [sr, F₀.2.2.2.2.1]
    jumpReg := by rw [jr, F₀.2.2.1]
    illegal := by rw [il, F₀.2.2.2.2.2.2.1]
    join := by rw [r₁]; exact join }

theorem jumps_new (h : ∀ l ∈ issue, l.At σ σ') (n : Next σ σ' (itemAt σ G 0) (itemAt σ G 1)) (hG : group.eval σ = G ((unitOf .gid).eval σ))
    (hl : leave.on σ) : Jumps σ' (itemAt σ G 0) (itemAt σ G 1) := by
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, ↓Line.at_load_bit, Line.at_load, hl, ite_true, Exp.on_mux] at h
  obtain ⟨⟨⟨h₁, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, os, br, jl, up, gu, -, co, wj, tl₀, te₀, tn₀, tl₁, te₁, tn₁, ew, -, ta, l4,
    gp, -⟩, -⟩, -⟩ := h
  obtain ⟨one, -, ⟨-, u₀, -⟩, -, -⟩ := n
  have F₀ := flags_on (σ := σ) insn0
  have F₁ := flags_on (σ := σ) insn1
  have FU := flags_on (σ := σ) unitInsn
  have second_on : second.on σ = !(itemAt σ G 0).unit := by rw [second, Exp.on_not, u₀]
  have ui : unitInsn.eval σ = (if (itemAt σ G 0).unit then itemAt σ G 0 else itemAt σ G 1).insn := by
    simp only [unitInsn, Exp.eval_mux, second_on]
    cases (itemAt σ G 0).unit <;> rfl
  have ug : (unitOf .guess).on σ = (if (itemAt σ G 0).unit then itemAt σ G 0 else itemAt σ G 1).guess := by
    simp only [unitOf, Exp.on_mux, second_on]
    cases (itemAt σ G 0).unit <;> rfl
  have ub : base.eval σ = (if (itemAt σ G 0).unit then itemAt σ G 0 else itemAt σ G 1).pc := by
    have : base.eval σ = (group.eval σ).extractLsb' 30 29 ++ ((unitOf .slot).eval σ ++ 0#2) := h₁
    rw [this, hG]
    simp only [unitOf, Exp.eval_mux, second_on]
    cases (itemAt σ G 0).unit <;> simp only [itemAt, Item.pc, Groups.base, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true] <;>
      by_bits
  constructor
  · rw [os, second_on]
  · rw [br, FU.1, ui]
  · rw [jl, FU.2.1, ui]
  · rw [up, FU.2.2.2.2.2.1, ui]
  · rw [gu, ug]
  · rw [co, second_on, one]
    simp only [Exp.on_and, Exp.on_or, Exp.on_not, F₀, F₁, ug]
    cases (itemAt σ G 0).unit <;> rfl
  · rw [wj, second_on, one]
    simp only [Exp.on_and, Exp.on_not, Exp.on_mux, F₀, F₁, ug]
    cases (itemAt σ G 0).unit <;> rfl
  · simp only [tl₀, Exp.on_and, Exp.on_not, Exp.on_part, second_on, F₀, Bool.not_not]
    rfl
  · simp only [te₀, Exp.on_and, Exp.on_not, Exp.on_part, second_on, F₀, Bool.not_not]
    rfl
  · simp only [tn₀, Exp.on_and, Exp.on_not, Exp.on_xor, Exp.on_part, second_on, F₀, Bool.not_not]
    rfl
  · simp only [tl₁, Exp.on_and, Exp.on_part, second_on, F₁, one]
    rfl
  · simp only [te₁, Exp.on_and, Exp.on_not, Exp.on_part, second_on, F₁, one]
    rfl
  · simp only [tn₁, Exp.on_and, Exp.on_xor, Exp.on_part, second_on, F₁, one]
    rfl
  · rw [ta, Exp.eval_add, FU.2.2.2.2.2.2.2.2.2.2, ui, ub]
  · rw [l4, Exp.eval_add, ub]
    rfl
  · rw [ew, Exp.eval_add, Exp.eval_mux, ug, Exp.eval_part, Exp.eval_part, FU.2.2.2.2.2.2.2.2.2.2, ui, ub, high]
    rfl
  · rw [gp, Exp.eval_part, hG]
    simp only [unitOf, Exp.eval_mux, second_on]
    cases (itemAt σ G 0).unit <;> rfl

/-- The five operands of `operands`. -/
theorem operands_split (h : ∀ l ∈ operands, l.At σ σ') :
    (∀ l ∈ operand opA0 (regsOf.part 0 5) 1 0 0, l.At σ σ') ∧
    (∀ l ∈ operand opB0 (regsOf.part 5 5) (uses₂ insn0 &&& ~~~isSt insn0) (imm insn0) (ctl insn0 .minus), l.At σ σ') ∧
    (∀ l ∈ operand opC0 (regsOf.part 5 5) 1 0 0, l.At σ σ') ∧ (∀ l ∈ operand opA1 (regsOf.part 10 5) 1 0 0, l.At σ σ') ∧
    ∀ l ∈ operand opB1 (regsOf.part 15 5) (uses₂ insn1) (imm insn1) (ctl insn1 .minus), l.At σ σ' := by
  simp only [operands, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  exact ⟨h₁, h₂, h₃, h₄, h₅⟩

theorem values_split (h : ∀ l ∈ values, l.At σ σ') : ∀ n ∈ [opA0, opB0, opC0, opA1, opB1], (value n ::= flipped n).At σ σ' := by
  simpa only [values, List.forall_mem_map] using h

theorem operands_new (h : ∀ l ∈ issue, l.At σ σ') (ho : ∀ l ∈ operands, l.At σ σ') (hv : ∀ l ∈ values, l.At σ' σ'') (hw : ∀ l ∈ writing, l.At σ σ')
    (hf : ∀ l ∈ toFinish, l.At σ σ') (m : Mirror σ) (f : Finishes σ σ' A B A' B') (bank : BankReads σ A B) (n : Next σ σ' x y) (k : Kinds σ' x y)
    (hl : leave.on σ) (hr : run0.on σ') : Operands σ' A' B' x y := by
  obtain ⟨m₁, m₂, m₃, m₄⟩ := mirrored m
  obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := operands_split ho
  have hv := values_split hv
  have F₀ := flags_on (σ := σ) insn0
  have F₁ := flags_on (σ := σ) insn1
  obtain ⟨one, goes, ⟨i₀, u₀, -⟩, ⟨i₁, u₁, -⟩, -⟩ := n
  simp only [i₀, i₁] at m₁ m₂ m₃ m₄ F₀ F₁
  simp only [BankReads, List.forall_mem_cons, Exp.eval_part, i₀, i₁] at bank
  obtain ⟨b₁, b₂, b₃, b₄, b₅, -⟩ := bank
  have c₀ := Exp.bit_inj.mp (k.ctl₀ .minus)
  have c₁ := Exp.bit_inj.mp (k.ctl₁ .minus)
  have d₀ := Exp.bit_inj.mp (ctl_on (σ := σ) insn0 .minus)
  have d₁ := Exp.bit_inj.mp (ctl_on (σ := σ) insn1 .minus)
  rw [i₀] at d₀
  rw [i₁] at d₁
  have no : ∀ {P : Prop}, leave.on σ = false → P := fun h => by simp [hl] at h
  constructor
  · exact operand_step (r := 0) (use := true) (x := 0) (minus := false) o₁ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₁]; exact b₁) no no
      fun _ => by simp [m₁]
  · refine operand_step (r := 0) (use := true) (x := 0) (minus := false) o₂ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₂]; exact b₂) no no
      fun _ => ⟨by simp [m₂], by simp [F₀], by simp [F₀], by rw [c₀, d₀]⟩
  · exact operand_step (r := 0) (use := true) (x := 0) (minus := false) o₃ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₂]; exact b₃) no no
      fun _ => by simp [m₂]
  · exact operand_step (r := 0) (use := true) (x := 0) (minus := false) o₄ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₃]; exact b₄) no no
      fun _ => by simp [m₃]
  · exact operand_step (r := 0) (use := true) (x := 0) (minus := false) o₅ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₄]; exact b₅) no no
      fun _ => ⟨by simp [m₄], by simp [F₁], by simp [F₁], by rw [c₁, d₁]⟩
  · simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, ↓Line.at_reg_bit, ↓Line.at_wire_bit, hl, ite_true, Exp.on_mux] at h
    obtain ⟨⟨⟨-, wa, r₀, -, -, -, -, st, -⟩, -⟩, -⟩ := h
    simp only [toFinish, moved, List.forall_mem_cons, ↓Line.at_reg_bit, Exp.on_mux, hl, ite_true, Exp.on_and] at hf
    obtain ⟨-, -, -, -, wr, -⟩ := hf
    have same : (late opB0).on σ = (late opC0).on σ := by rw [late_eq o₂, late_eq o₃]
    intro hs
    rw [hr] at r₀
    rw [st, Exp.on_and, ← r₀] at hs
    simp only [Exp.on_or, Exp.on_and, Exp.on_not, Bool.and_true, F₀, F₁] at hs wa
    have w₁ := waits_step o₁
    have w₂ := waits_step o₂
    have w₃ := waits_step o₃
    have w₄ := waits_step o₄
    have w₅ := waits_step o₅
    simp only [hl, ite_true, Exp.on_and, Exp.on_not, F₀, F₁, Exp.on_num, same] at w₁ w₂ w₃ w₄ w₅
    rw [w₁, w₂, w₃, w₄, w₅, wr, one]
    rw [wa, u₀] at hs
    cases hb : both.on σ <;> simp_all

/-- **The pair stays.** -/
theorem pair_old (h : ∀ l ∈ issue, l.At σ σ') (ho : ∀ l ∈ operands, l.At σ σ') (hv : ∀ l ∈ values, l.At σ' σ'') (hw : ∀ l ∈ writing, l.At σ σ')
    (hf : ∀ l ∈ toFinish, l.At σ σ') (m : Mirror σ) (f : Finishes σ σ' A B A' B') (bank : BankReads σ A B)
    (hl : leave.on σ = false) (hr : run0.on σ') (p : Pair σ A B x y) : Pair σ' A' B' x y ∧ run1.on σ' = run1.on σ := by
  simp only [issue, load', List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map, ↓Line.at_wire_bit, Line.at_wire, ↓Line.at_reg_bit,
    ↓Line.at_load_bit, Line.at_load, hl, Bool.false_eq_true, ite_false, Exp.on_mux, Exp.on_and, Exp.on_or, Exp.on_not] at h
  obtain ⟨⟨⟨-, -, r₀, r₁, w₀, w₁, me, st, il, d₀, d₁, l₀, l₁, ld, sr, jr, os, br, jl, up, gu, -, co, wj, tl₀, te₀, tn₀, tl₁, te₁, tn₁, ew, -, ta, l4,
    gp, -⟩, c₀⟩, c₁⟩ := h
  rw [hr] at r₀
  have g : run0.on σ = true ∧ (goal.on σ || moves.on σ && bad.on σ) = false := by
    simpa only [Bool.and_eq_true, Bool.not_eq_true'] using r₀.symm
  simp only [g, Bool.not_false, Bool.and_true] at r₁ w₀ w₁ me
  have all : ∀ c, c ∈ Ctl.all := by
    intro c
    cases c <;> simp [Ctl.all]
  have cc₀ := fun k => c₀ k (all k)
  have cc₁ := fun k => c₁ k (all k)
  obtain ⟨k, j, o⟩ := p
  refine ⟨{ toKinds := ?_, toJumps := ?_, toOperands := ?_ }, r₁⟩
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, k₁₄⟩ := k
    refine ⟨fun k => (cc₀ k).trans (k₁ k), fun k => (cc₁ k).trans (k₂ k), d₀.trans k₃, d₁.trans k₄, ?_, ?_, w₀.trans k₇, ?_, me.trans k₉, ld.trans k₁₀,
      sr.trans k₁₁, jr.trans k₁₂, il.trans k₁₃, ?_⟩
    · rw [l₀, k₅, Exp.bit_inj.mp (cc₀ .late)]
    · rw [l₁, k₆, Exp.bit_inj.mp (cc₁ .late)]
    · rw [w₁, k₈, r₁]
    · rwa [r₁]
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, k₁₄, k₁₅, k₁₆, k₁₇⟩ := j
    exact ⟨os.trans k₁, br.trans k₂, jl.trans k₃, up.trans k₄, gu.trans k₅, by rw [r₁]; exact co.trans k₆, by rw [r₁]; exact wj.trans k₇,
      tl₀.trans k₈, te₀.trans k₉, tn₀.trans k₁₀, by rw [r₁]; exact tl₁.trans k₁₁, by rw [r₁]; exact te₁.trans k₁₂,
      by rw [r₁]; exact tn₁.trans k₁₃, ta.trans k₁₄, l4.trans k₁₅, ew.trans k₁₆, gp.trans k₁₇⟩
  · obtain ⟨o₁, o₂, o₃, o₄, o₅⟩ := operands_split ho
    have hv := values_split hv
    obtain ⟨m₁, m₂, m₃, m₄⟩ := mirrored m
    simp only [BankReads, List.forall_mem_cons, Exp.eval_part] at bank
    obtain ⟨b₁, b₂, b₃, b₄, b₅, -⟩ := bank
    have no : ∀ {P : Prop}, leave.on σ → P := fun h => by simp [hl] at h
    obtain ⟨p₁, p₂, p₃, p₄, p₅, stays⟩ := o
    constructor
    · exact operand_step o₁ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₁]; exact b₁) (fun _ => p₁) (fun _ => by simp) no
    · exact operand_step o₂ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₂]; exact b₂) (fun _ => p₂)
        (fun _ => by simp [Exp.bit_inj.mp (cc₀ .minus)]) no
    · exact operand_step o₃ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₂]; exact b₃) (fun _ => p₃) (fun _ => by simp) no
    · exact operand_step o₄ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₃]; exact b₄) (fun _ => p₄) (fun _ => by simp) no
    · exact operand_step o₅ (hv _ (by simp)) f hw (by rw [Exp.eval_part, m₄]; exact b₅) (fun _ => p₅)
        (fun _ => by simp [Exp.bit_inj.mp (cc₁ .minus)]) no
    · intro hs
      have w₁ := waits_step o₁
      have w₂ := waits_step o₂
      have w₃ := waits_step o₃
      have w₄ := waits_step o₄
      have w₅ := waits_step o₅
      simp only [toFinish, moved, List.forall_mem_cons, ↓Line.at_reg_bit, Exp.on_mux, hl, Bool.false_eq_true, ite_false, Exp.on_and, Exp.on_not] at hf
      obtain ⟨-, -, -, -, wr, -⟩ := hf
      have ill := k.illegal
      simp only [hl, Bool.false_eq_true, ite_false] at w₁ w₂ w₃ w₄ w₅
      rw [w₁, w₂, w₃, w₄, w₅, wr, r₁]
      rw [st] at hs
      cases hm : moves.on σ
      · simp only [hm, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false] at hs ⊢
        exact stays hs
      · have hs : illegal.on σ = false := by
          rw [hm, g.1] at hs
          have := g.2
          grind
        rw [ill] at hs
        simp only [hm, Bool.not_true, Bool.and_false, implies_true, true_and, Bool.false_eq_true, false_implies, and_true, and_self]
        simpa using hs

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.operands_new
#print axioms Graphiti.AtomicActions.Rv32.Dual.pair_old
