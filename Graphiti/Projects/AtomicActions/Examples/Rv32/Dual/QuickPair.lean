/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickExecute
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickKnown
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickFront
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Issue

/-!
# The 200 MHz processor: the pair in the execute stage

As in `Execute.lean`.  Some of the bits are only right for a legal instruction.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {x y : Item} {G : Groups} {Q : List Item}

set_option maxRecDepth 100000

/-- The control bits of the pair `x`, `y` in the execute stage. -/
structure Kinds' (σ : Nat → Bool) (x y : Item) : Prop where
  ctl₀ : Controls σ (ctlOf 0) x.insn
  ctl₁ : Controls σ (ctlOf 1) y.insn
  rd₀ : runR0.eval σ = Insn.rd x.insn
  rd₁ : runR1.eval σ = Insn.rd y.insn
  late₀ : runLate0.on σ = bitOf' x.insn .late
  late₁ : runLate1.on σ = bitOf' y.insn .late
  writes₀ : runW0.on σ = is writes x.insn
  writes₁ : runW1.on σ = (run1.on σ && is writes y.insn)
  memory : memory.on σ = (is isLd x.insn || is isSt x.insn)
  load : load.on σ = is isLd x.insn
  store : store.on σ = is isSt x.insn
  jumpReg : jumpReg.on σ = is isJalr x.insn
  illegal : illegal.on σ = !is isLegal x.insn
  join : run1.on σ → Joins x y
  copy₀ : Copied σ x.insn shifts0 side0 none0 fn0
  copy₁ : Copied σ y.insn shifts1 side1 none1 fn1
  flip₀ : (flip opB0).eval σ = if bitOf' x.insn .minus then 15#4 else 0#4
  flip₁ : (flip opB1).eval σ = if bitOf' y.insn .minus then 15#4 else 0#4

/-- The one of the two instructions that uses the unit for addresses. -/
abbrev jumper (x y : Item) : Item := if x.unit then x else y

/-- What is known about the jumps, if `x` is legal. -/
structure Jumps' (σ : Nat → Bool) (x y : Item) : Prop where
  second : onSecond.on σ = !x.unit
  jumps : (x.unit || run1.on σ) → isB.on σ = is isBr (jumper x y).insn ∧ isJ.on σ = is isJal (jumper x y).insn
  upper : upper.on σ = is isAuipc (jumper x y).insn
  guess : guess.on σ = (jumper x y).guess
  counts : counts.on σ = if x.unit then !is isJalr x.insn && (is isBr x.insn || is isJal x.insn || x.guess)
    else run1.on σ && (is isBr y.insn || is isJal y.insn)
  wrongJal : wrongJal.on σ = if x.unit then !is isJalr x.insn && if is isJal x.insn then !x.guess else x.guess && !is isBr x.insn
    else run1.on σ && is isJal y.insn && !y.guess
  testL : testL0.on σ = if x.unit then is isBr x.insn && (x.insn.getLsbD 14 ^^ x.insn.getLsbD 12 ^^ x.guess)
    else run1.on σ && is isBr y.insn && (y.insn.getLsbD 14 ^^ y.insn.getLsbD 12 ^^ y.guess)
  testE : testE0.on σ = if x.unit then is isBr x.insn && !(x.insn.getLsbD 14 ^^ x.insn.getLsbD 12 ^^ x.guess)
    else run1.on σ && is isBr y.insn && !(y.insn.getLsbD 14 ^^ y.insn.getLsbD 12 ^^ y.guess)
  testN : testN0.on σ = if x.unit then is isBr x.insn && (x.insn.getLsbD 12 ^^ x.guess)
    else run1.on σ && is isBr y.insn && (y.insn.getLsbD 12 ^^ y.guess)
  target : target.eval σ = (jumper x y).pc + Dual.of offset (jumper x y).insn
  link4 : link4.eval σ = (jumper x y).pc + 4#32
  elsewhere : elsewhere.eval σ = (jumper x y).addr + if (jumper x y).guess then 1#30 else (Dual.of offset (jumper x y).insn).extractLsb' 2 30
  guessPc : guessPc.eval σ = (jumper x y).after

/-! ## They are loaded from the queue -/

/-- The copies of the control bits. -/
theorem copied (h : ∀ l ∈ lines, l.At σ σ') :
    (leave.on σ → Copied σ' (insn0.eval σ) shifts0 side0 none0 fn0 ∧ Copied σ' (insn1.eval σ) shifts1 side1 none1 fn1) ∧
    (leave.on σ = false → ∀ {w₀ w₁}, Copied σ w₀ shifts0 side0 none0 fn0 → Copied σ w₁ shifts1 side1 none1 fn1 →
      Copied σ' w₀ shifts0 side0 none0 fn0 ∧ Copied σ' w₁ shifts1 side1 none1 fn1) := by
  have c := (parts h).2.2.2.2.2.2.2.1
  read [copies, Exp.eval_part] at c
  obtain ⟨-, -, a₁, b₁, a₂, a₃, a₄, b₂, b₃, b₄, -⟩ := c
  have k₀ := controls (fun c => ctl_on (σ := σ) insn0 c)
  have k₁ := controls (fun c => ctl_on (σ := σ) insn1 c)
  have two : ∀ {a b : Exp 1}, ((a ++ b : Exp 2).eval σ).getLsbD 1 = a.on σ ∧ ((a ++ b : Exp 2).eval σ).getLsbD 0 = b.on σ := by
    intro a b
    rw [Exp.eval_cat, Exp.eval_bit, Exp.eval_bit (c := b)]
    cases a.on σ <;> cases b.on σ <;> decide
  have e : ∀ i : Exp 32, (isLui i).on σ = (ctl i .lui).on σ ∧ ((f3 i).is 7).on σ = (ctl i .both).on σ ∧ ((f3 i).is 6).on σ = (ctl i .either).on σ :=
    fun i => ⟨rfl, rfl, rfl⟩
  constructor <;> intro l
  · simp only [l, ite_true] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp only [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, two, Exp.on_or, Exp.on_and, Exp.on_not, e, k₀, k₁]
  · simp only [l, ite_false, Bool.false_eq_true] at a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄
    intro w₀ w₁ p q
    obtain ⟨p₁, p₂, p₃, p₄, p₅⟩ := p
    obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := q
    refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄] <;> assumption

/-- The five operands. -/
theorem fives (h : ∀ l ∈ lines, l.At σ σ') : (∀ l ∈ Quick.operand opA0 0 0 0 false opA0 putD1, l.At σ σ') ∧
    (∀ l ∈ Quick.operand opB0 0 2 (ctl insn0 .minus) true opB0 (number 0), l.At σ σ') ∧ (∀ l ∈ Quick.operand opC0 0 1 0 false opB0 putD1, l.At σ σ') ∧
    (∀ l ∈ Quick.operand opA1 1 0 0 false opA1 putD1, l.At σ σ') ∧ (∀ l ∈ Quick.operand opB1 1 2 (ctl insn1 .minus) true opB1 (number 1), l.At σ σ') ∧
    sameR.on σ = (doneW1.on σ && sameQ.on σ) ∧ sameQ.on σ' = if leave.on σ then decide (runR0.eval σ = runR1.eval σ) else sameQ.on σ := by
  have o := (parts h).2.2.2.2.2.2.1
  simp only [Quick.operands, List.forall_mem_append] at o
  obtain ⟨⟨⟨⟨⟨-, a₀⟩, b₀⟩, c₀⟩, a₁⟩, b₁⟩ := o.1
  have r := o.2
  read [List.forall_mem_cons] at r
  refine ⟨a₀, b₀, c₀, a₁, b₁, r⟩

/-- The two operands that may be inverted. -/
theorem flips (h : ∀ l ∈ lines, l.At σ σ') : (flip opB0).eval σ' = (if leave.on σ then if bitOf' (insn0.eval σ) .minus then 15#4 else 0#4 else (flip opB0).eval σ) ∧
    (flip opB1).eval σ' = (if leave.on σ then if bitOf' (insn1.eval σ) .minus then 15#4 else 0#4 else (flip opB1).eval σ) := by
  obtain ⟨-, b₀, -, -, b₁, -⟩ := fives h
  simp only [Quick.operand, List.forall_mem_append] at b₀ b₁
  replace b₀ := b₀.2.2
  replace b₁ := b₁.2.2
  simp only [ite_true, List.forall_mem_cons, Line.at_load, Line.at_wire] at b₀ b₁
  have k₀ := (controls (fun c => ctl_on (σ := σ) insn0 c)).1
  have k₁ := (controls (fun c => ctl_on (σ := σ) insn1 c)).1
  obtain ⟨f₀, g₀, -⟩ := b₀
  obtain ⟨f₁, g₁, -⟩ := b₁
  rw [Exp.bit_inj] at f₀ f₁
  simp only [g₀, g₁, Exp.eval_rep, f₀, f₁, k₀, k₁]
  refine ⟨rfl, rfl⟩

/-- What the queue gives to the execute stage. -/
structure Next' (σ σ' : Nat → Bool) (x y : Item) : Prop where
  leave : leave.on σ
  one : run1.on σ' = both.on σ
  goes : goal.on σ = false ∧ (full.eval σ).getLsbD 0 = true ∧ bad.on σ = false
  first : insn0.eval σ = x.insn ∧ (queue 0 .guess).on σ = x.guess
  second : insn1.eval σ = y.insn ∧ (queue 1 .guess).on σ = y.guess
  knows₀ : Knows (fun f => (more 0 f).on σ) ((queue 0 .unit).on σ) x.insn x.guess
  knows₁ : both.on σ → Knows (fun f => (more 1 f).on σ) ((queue 1 .unit).on σ) y.insn y.guess
  join : both.on σ → Joins x y

theorem next₁ (h : ∀ l ∈ lines, l.At σ σ') (hq : Queue' σ G Q) (hl : leave.on σ) (hr : run0.on σ') : Next' σ σ' (itemAt σ G 0) (itemAt σ G 1) := by
  have m := moves' h
  have s := steps h
  have w := wires h
  have r₀ := s.run0
  have r₁ := s.run1
  have hm : moves.on σ := by rw [w.leave] at hl; rw [w.moves]; grind
  simp only [hr, hl, hm, ite_true, Bool.true_and] at r₀ r₁
  have g : bad.on σ = false ∧ goal.on σ = false ∧ (full.eval σ).getLsbD 0 = true := by grind
  have two : both.on σ → 1 < Q.length := by
    rw [m.both, hq.full, bar_bit hq.size (by decide)]
    grind
  have one : 0 < Q.length := by
    have := g.2.2
    rw [hq.full, bar_bit hq.size (by decide)] at this
    simpa using this
  have q₀ := hq.items 0 one
  have q₁ := fun h => hq.items 1 (two h)
  refine ⟨hl, by simp [r₁, g], ⟨g.2.1, g.2.2, g.1⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, by rw [← q₀.1]; exact q₀.2, fun b => by rw [← (q₁ b).1]; exact (q₁ b).2, fun b => ?_⟩
  have b' := b
  rw [m.both] at b'
  have := hq.joins 0 (two b) (by grind) (by grind)
  rwa [q₀.1, (q₁ b).1] at this

theorem kinds_new' (h : ∀ l ∈ lines, l.At σ σ') (n : Next' σ σ' x y) : Kinds' σ' x y := by
  have p := pairs' h
  have s := steps h
  have c := (copied h).1 n.leave
  have f := flips h
  obtain ⟨hl, one, ⟨g₁, g₂, g₃⟩, ⟨i₀, -⟩, ⟨i₁, -⟩, k₀, k₁, join⟩ := n
  have ill := (parts h).2.2.2.2.2.2.2.2.2.2.1
  read [control] at ill
  have F₀ := flags_on (σ := σ) insn0
  have F₁ := flags_on (σ := σ) insn1
  have t₀ := controls (fun c => ctl_on (σ := σ) insn0 c)
  have t₁ := controls (fun c => ctl_on (σ := σ) insn1 c)
  have w₀ := s.runW0
  have w₁ := s.runW1
  have me := s.memory
  have i := k₀.bad
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, -, -, -, -, -, c₀, c₁⟩ := p
  simp only [hl, g₁, g₂, g₃, i₀, i₁, ite_true, Bool.and_false, Bool.not_false, Bool.true_and, F₀, k₀.wr] at p₁ p₂ p₃ p₄ p₅ p₆ p₇ c f F₀ F₁ t₀ t₁ w₀ w₁ me ill c₀ c₁
  constructor
  case ctl₀ => exact fun k => by rw [c₀ k, ctl_on, i₀]
  case ctl₁ => exact fun k => by rw [c₁ k, ctl_on, i₁]
  case join => rwa [one]
  case copy₀ => exact c.1
  case copy₁ => exact c.2
  case writes₁ =>
    rw [w₁, one]
    cases b : both.on σ
    · simp
    · simp [(k₁ b).wr]
  case illegal => grind
  all_goals simp only [p₁, p₂, p₃, p₄, p₅, p₆, p₇, f, t₀, t₁, w₀, me]

/-- The lines of `Fast` that stay. -/
theorem kept_fast (h : ∀ l ∈ lines, l.At σ σ') {g : List Line} (hg : ∀ l ∈ g, l ∈ Fast.lines)
    (k : g.all (fun l => !(mask replaced).testBit l.key && !isTable l) = true) : ∀ l ∈ g, l.At σ σ' := by
  intro l hl
  simp only [List.all_eq_true] at k
  have := k l hl
  have := @mask_mem replaced l.key
  have s : l ∈ Line.without replaced (Fast.lines.filter fun l => !isTable l) := by
    simp only [Line.without, List.mem_filter]
    grind
  refine h l ?_
  simp only [lines, List.mem_append]
  exact .inl (.inl (.inl (.inr s)))

/-- Where the pair may go. -/
structure Goals (σ σ' : Nat → Bool) : Prop where
  base : base.eval σ = (group.eval σ).extractLsb' 30 29 ++ ((unitOf .slot).eval σ ++ 0#2)
  target : target.eval σ' = if leave.on σ then Dual.base.eval σ + Dual.of offset (unitInsn.eval σ) else target.eval σ
  elsewhere : elsewhere.eval σ' = if leave.on σ then (Dual.base.eval σ).extractLsb' 2 30 + (if (unitOf .guess).on σ then 1#30 else (Dual.of offset (unitInsn.eval σ)).extractLsb' 2 30)
    else elsewhere.eval σ

theorem goals (h : ∀ l ∈ lines, l.At σ σ') : Goals σ σ' := by
  have g := kept_fast h (g := Fast.targets) (by simp only [Fast.lines, List.mem_append]; grind) (by decide +kernel)
  have p := Fast.plus_same g
  have e := Fast.plusE_same g
  keep k : issue [issue, Dual.load', Ctl.all, List.map_cons, List.map_nil] without issued from h
  have t₁ := g (Dual.load' target (base + Fast.plus)) (by simp [Fast.targets])
  have t₂ := g (Dual.load' elsewhere (base.part 2 30 + Fast.plusE)) (by simp [Fast.targets])
  have F := flags_on (σ := σ) unitInsn
  simp only [Dual.load', Line.at_load, Exp.eval_add, p, e, Exp.eval_mux, Exp.eval_part, Exp.eval_num, F] at t₁ t₂
  exact ⟨k.1, t₁, t₂⟩

/-- The bits of a legal instruction that say how it jumps. -/
theorem jump_bits {w : Word} (h : is isLegal w) : (w.getLsbD 6 && !w.getLsbD 2) = is isBr w ∧ w.getLsbD 3 = is isJal w ∧
    (w.getLsbD 6 = (is isBr w || is isJal w || is isJalr w)) ∧ (w.getLsbD 2 && !w.getLsbD 3 && w.getLsbD 6) = is isJalr w := by
  flags
  simp only [@op_bits w, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at *
  obtain ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ := h <;> simp [h]

/-- Where the pair in front is. -/
theorem base_group (h : ∀ l ∈ lines, l.At σ σ') (hG : group.eval σ = G ((unitOf .gid).eval σ)) (u₀ : (queue 0 .unit).on σ = (itemAt σ G 0).unit) :
    base.eval σ = (jumper (itemAt σ G 0) (itemAt σ G 1)).pc ∧ (group.eval σ).extractLsb' 0 30 = (jumper (itemAt σ G 0) (itemAt σ G 1)).after := by
  rw [(goals h).base, hG]
  simp only [unitOf, Exp.eval_mux, second, Exp.on_not, u₀, jumper]
  cases (itemAt σ G 0).unit <;> simp only [itemAt, Item.pc, Groups.base, Groups.after, Bool.not_true, Bool.not_false, ite_true, ite_false, Bool.false_eq_true]
  · refine ⟨by by_bits, trivial⟩
  · refine ⟨by by_bits, trivial⟩

/-- The bits about jumps are right for two instructions that may run together. -/
theorem told_bits {v w : Word} {g k b : Bool} (legal : is isLegal v) (j : b → together v g w k) (u : Bool) :
    ((u || b) → (if u then v.getLsbD 6 && !v.getLsbD 2 else w.getLsbD 6 && !w.getLsbD 2) = (if u then is isBr v else is isBr w) ∧
      (if u then v.getLsbD 3 else w.getLsbD 3) = (if u then is isJal v else is isJal w)) ∧
    (if u then if v.getLsbD 6 then !(v.getLsbD 2 && !v.getLsbD 3) else g else b && w.getLsbD 6) =
      (if u then !is isJalr v && (is isBr v || is isJal v || g) else b && (is isBr w || is isJal w)) ∧
    (if u then if v.getLsbD 6 then v.getLsbD 3 && !g else g else b && w.getLsbD 3 && !k) =
      (if u then !is isJalr v && (if is isJal v then !g else g && !is isBr v) else b && is isJal w && !k) ∧
    (∀ c d : Bool, (if u then v.getLsbD 6 && !v.getLsbD 2 && c else b && (w.getLsbD 6 && !w.getLsbD 2) && d) =
      if u then is isBr v && c else b && is isBr w && d) := by
  have b₀ := jump_bits legal
  have b₁ := fun b => jump_bits (together_eq (j b)).1
  have cj := fun b => (together_eq (j b)).2.2.2.2.2.2.1
  have kx := Dual.kinds (w := v)
  clear legal j
  generalize v.getLsbD 6 = v₆, v.getLsbD 2 = v₂, v.getLsbD 3 = v₃, w.getLsbD 6 = w₆, w.getLsbD 2 = w₂, w.getLsbD 3 = w₃ at *
  cases u <;> cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false, false_implies, true_implies, Bool.or_false, Bool.or_true, Bool.true_and, Bool.false_and] at b₁ cj ⊢ <;>
    grind

theorem jumps_new' (h : ∀ l ∈ lines, l.At σ σ') (n : Next' σ σ' x y) (legal : is isLegal x.insn)
    (ub : base.eval σ = (jumper x y).pc) (gp : (group.eval σ).extractLsb' 0 30 = (jumper x y).after) : Jumps' σ' x y := by
  have t := (parts h).2.1
  read [told] at t
  have g := goals h
  have p := pairs' h
  obtain ⟨hl, one, -, ⟨i₀, j₀⟩, ⟨i₁, j₁⟩, k₀, k₁, join⟩ := n
  have u₀ := k₀.unit legal
  have second_on : second.on σ = !x.unit := by rw [second, Exp.on_not, u₀]
  have ui : unitInsn.eval σ = (jumper x y).insn := by
    simp only [unitInsn, Exp.eval_mux, second_on, i₀, i₁, jumper]
    cases x.unit <;> simp
  have ug : (unitOf .guess).on σ = (jumper x y).guess := by
    simp only [unitOf, Exp.on_mux, second_on, j₀, j₁, jumper]
    cases x.unit <;> simp
  have T := told_bits legal (fun b => join b legal) x.unit
  obtain ⟨-, g₂, g₃⟩ := g
  obtain ⟨-, -, -, -, -, -, -, p₁, p₂, p₃, p₄, p₅, -, -⟩ := p
  simp only [hl, ite_true, u₀, i₀, i₁, j₀, j₁, second_on, ui, ug, ub, gp] at t g₂ g₃ p₁ p₂ p₃ p₄ p₅
  constructor
  case second => rw [p₁]
  case upper => rw [p₂]
  case guess => rw [p₃]
  case target => rw [g₂]
  case link4 => rw [p₅]
  case elsewhere => rw [g₃, Item.pc, high]
  case guessPc => rw [p₄]
  all_goals rw [one]
  case jumps =>
    have e : ∀ p : Word → Bool, p (jumper x y).insn = if x.unit then p x.insn else p y.insn := fun p => by simp only [jumper]; split <;> rfl
    exact fun u => ⟨by rw [t.2.2.1, e (is isBr)]; exact (T.1 u).1, by rw [t.2.2.2.1, e (is isJal)]; exact (T.1 u).2⟩
  case counts => rw [t.1]; exact T.2.1
  case wrongJal => rw [t.2.1]; exact T.2.2.1
  case testL => rw [t.2.2.2.2.1]; exact T.2.2.2 _ _
  case testE => rw [t.2.2.2.2.2.1]; exact T.2.2.2 _ _
  case testN => rw [t.2.2.2.2.2.2.1]; exact T.2.2.2 _ _

/-! ## The pair stays -/

theorem pair_old' (h : ∀ l ∈ lines, l.At σ σ') (hl : leave.on σ = false) (hr : run0.on σ') : run0.on σ ∧ run1.on σ' = run1.on σ ∧
    (Kinds' σ x y → Kinds' σ' x y) ∧ (Jumps' σ x y → Jumps' σ' x y) := by
  have s := steps h
  have c := fun {w₀ w₁} => (copied h).2 hl (w₀ := w₀) (w₁ := w₁)
  have f := flips h
  have p := pairs' h
  have g := goals h
  have t := (parts h).2.1
  read [told] at t
  have ill := (parts h).2.2.2.2.2.2.2.2.2.2.1
  read [control] at ill
  have r₀ := s.run0
  have r₁ := s.run1
  have w₀ := s.runW0
  have w₁ := s.runW1
  have me := s.memory
  have i : illegal.on σ' = illegal.on σ := by grind
  clear ill s
  obtain ⟨-, g₂, g₃⟩ := g
  simp only [hl, hr, Bool.false_eq_true, ite_false] at r₀ r₁ w₀ w₁ me t g₂ g₃ f
  have q : run0.on σ = true ∧ goal.on σ = false ∧ (moves.on σ && bad.on σ) = false := by grind
  simp only [q, Bool.not_false, Bool.true_and] at r₁ w₀ w₁ me
  obtain ⟨p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, p₁₀, p₁₁, p₁₂, c₀, c₁⟩ := p
  simp only [hl, Bool.false_eq_true, ite_false] at p₁ p₂ p₃ p₄ p₅ p₆ p₇ p₈ p₉ p₁₀ p₁₁ p₁₂ c₀ c₁
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, -⟩ := t
  refine ⟨q.1, r₁, fun k => ?_, fun j => ?_⟩
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃, k₁₄, k₁₅, k₁₆, k₁₇, k₁₈⟩ := k
    have cc := c k₁₅ k₁₆
    refine ⟨fun k => (c₀ k).trans (k₁ k), fun k => (c₁ k).trans (k₂ k), p₁.trans k₃, p₂.trans k₄, p₃.trans k₅, p₄.trans k₆, w₀.trans k₇, ?_, me.trans k₉,
      p₅.trans k₁₀, p₆.trans k₁₁, p₇.trans k₁₂, i.trans k₁₃, ?_, cc.1, cc.2, f.1.trans k₁₇, f.2.trans k₁₈⟩
    · rw [w₁, k₈, r₁]
    · rwa [r₁]
  · obtain ⟨k₁, k₂, k₃, k₄, k₅, k₆, k₇, k₈, k₉, k₁₀, k₁₁, k₁₂, k₁₃⟩ := j
    refine ⟨p₈.trans k₁, ?_, p₉.trans k₃, p₁₀.trans k₄, ?_, ?_, ?_, ?_, ?_, g₂.trans k₁₀, p₁₂.trans k₁₁, g₃.trans k₁₂, p₁₁.trans k₁₃⟩ <;>
      rw [r₁]
    · exact fun u => ⟨t₃.trans (k₂ u).1, t₄.trans (k₂ u).2⟩
    · exact t₁.trans k₅
    · exact t₂.trans k₆
    · exact t₅.trans k₇
    · exact t₆.trans k₈
    · exact t₇.trans k₉

/-! ## What the pair computes -/

/-- **What the two units compute**, with `a` and `b` as the operands. -/
structure Computed (σ : Nat → Bool) (n : Nat) (c : (c : Ctl) → Exp c.w) (low : Exp 1) (w pc a b : Word) : Prop where
  address : is isLd w || is isSt w || is isJalr w → (Alu2.sum n).eval σ = a + Dual.of imm w
  same : is isLd w || is isSt w → (result n).eval σ = (Alu2.sum n).eval σ
  test : is isLegal w → is isBr w → (((Alu2.isLess n).on σ && w.getLsbD 14 || !(Alu2.isLess n).on σ && !(Alu2.isMore n).on σ && !w.getLsbD 14)
      ^^ w.getLsbD 12) = execBranch (branchOp (funct3 w)) a b
  value : is isLegal w → is isLd w = false ∧ is isSt w = false ∧ is isBr w = false →
      (bitOf' w .link → linkWord.eval σ = if is isAuipc w then pc + Dual.of offset w else pc + 4#32) →
    lastShift ((c .left).eval σ) ((Alu2.fill c (given a)).eval σ) (0#1 ++ if (c .late).on σ then (Insn.arg w b).extractLsb' 0 3 else 0#3) ((result n).eval σ) = Insn.value w pc a b ∧
    ((c .late).on σ = false → quick σ n (c .sum) low = Insn.value w pc a b)

/-- An operand that may be inverted. -/
theorem flipped_eq {n : Nat} {m : Bool} (hm : (flip n).eval σ = if m then 15#4 else 0#4) : (Quick.flipped n).eval σ = if m then ~~~(keep n).eval σ else (keep n).eval σ := by
  simp only [Quick.flipped, Exp.eval_cat, Exp.eval_xor, Exp.eval_rep, Exp.eval_part, Exp.on_part, hm]
  generalize (keep n).eval σ = w
  cases m
  · simp only [Bool.false_eq_true, ite_false, show ∀ i, (0#4).getLsbD i = false by simp, BitVec.xor_zero]
    by_bits
  · simp only [ite_true, show (15#4).getLsbD 0 = true by rfl, show (15#4).getLsbD 1 = true by rfl, show (15#4).getLsbD 2 = true by rfl,
      show (15#4).getLsbD 3 = true by rfl, BitVec.xor_allOnes]
    by_bits

theorem computed (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) {b₀ b₁ : Word} (e₀ : (keep opB0).eval σ = Insn.arg x.insn b₀)
    (e₁ : run1.on σ → (keep opB1).eval σ = Insn.arg y.insn b₁) (pc : Word) :
    Computed σ alu0 (ctlOf 0) low0 x.insn pc ((keep opA0).eval σ) b₀ ∧ (run1.on σ → Computed σ alu1 (ctlOf 1) low1 y.insn pc ((keep opA1).eval σ) b₁) := by
  have v := (parts h).1
  read [Quick.values] at v
  have g := kept h (g := execute) [2532, 2732, 2202, 2203, 177, 145, 2200] (by simp only [Fast.lines, List.mem_append]; grind [in_old]) (by decide +kernel)
  have u := units₂ (parts h).2.2.1
  have fill : ∀ {c : (c : Ctl) → Exp c.w} {a : Exp 32}, (Alu2.fill c (given (a.eval σ))).eval σ = (Alu2.fill c a).eval σ := by
    intro c a
    simp only [Alu2.fill, Exp.eval_and, Exp.eval_part, eval_given]
  have m₀ := (controls k.ctl₀).1
  have m₁ := (controls k.ctl₁).1
  have f₀ : (value opB0).eval σ = _ := v.2.2.2.1.trans (flipped_eq k.flip₀)
  have f₁ : (value opB1).eval σ = _ := v.2.2.2.2.trans (flipped_eq k.flip₁)
  rw [← m₀] at f₀
  rw [← m₁] at f₁
  have g₀ : ∀ l ∈ Alu2.lines alu0 (ctlOf 0) (value opA0) (value opB0) linkWord, l.key = alu0 ∨ l.key = alu0 + 35 → l.At σ σ' := by
    intro l hl hk
    refine g l (List.mem_filter.mpr ⟨by simp only [execute, List.mem_append]; grind, ?_⟩)
    rcases hk with hk | hk <;> rw [hk] <;> decide
  have g₁ : ∀ l ∈ Alu2.lines alu1 (ctlOf 1) (value opA1) (value opB1) linkWord, l.key = alu1 ∨ l.key = alu1 + 35 → l.At σ σ' := by
    intro l hl hk
    refine g l (List.mem_filter.mpr ⟨by simp only [execute, List.mem_append]; grind, ?_⟩)
    rcases hk with hk | hk <;> rw [hk] <;> decide
  refine ⟨?_, fun r => ?_⟩
  · rw [e₀] at f₀
    have s := sum_quick k.ctl₀ v.1 g₀ f₀
    exact ⟨s.1, fun g => place_quick u.1 k.copy₀ k.ctl₀ g e₀ v.1 g₀ f₀, s.2, fun legal mem hl => by simp only [fill]; exact value_quick u.1 k.copy₀ k.ctl₀ legal mem rfl e₀ v.1 g₀ f₀ hl⟩
  · rw [e₁ r] at f₁
    have s := sum_quick k.ctl₁ v.2.2.1 g₁ f₁
    exact ⟨s.1, fun g => place_quick u.2 k.copy₁ k.ctl₁ g (e₁ r) v.2.2.1 g₁ f₁, s.2, fun legal mem hl => by simp only [fill]; exact value_quick u.2 k.copy₁ k.ctl₁ legal mem rfl (e₁ r) v.2.2.1 g₁ f₁ hl⟩

end Graphiti.AtomicActions.Rv32.Dual.Quick
