/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickPair
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickOperand

/-!
# The 200 MHz processor: the operands of the pair, cycle by cycle

- `Idle`: the bits of an empty execute stage;
- `Matches`: which results the pair in front needs;
- `Waits`: a pair with an operand that is not there stays.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)
open Fast (isS)

variable {σ σ' σ'' : Nat → Bool} {x y : Item} {H L H' L' : Half} {Y : BitVec 5 → Word}

set_option maxRecDepth 100000

/-- Nothing writes or uses the memory without an instruction. -/
structure Idle (σ : Nat → Bool) : Prop where
  run₁ : run1.on σ → run0.on σ
  writes₀ : runW0.on σ → run0.on σ
  writes₁ : runW1.on σ → run1.on σ
  memory : memory.on σ → run0.on σ
  /-- A device answers an instruction that writes only if that is a load. -/
  device : device.on σ → doneW0.on σ → isLoadM.on σ

theorem idle_step' (h : ∀ l ∈ lines, l.At σ σ') (i : Idle σ) (k : run0.on σ → Kinds' σ x y) : Idle σ' := by
  have s := steps h
  have f := finishes' h
  obtain ⟨i₁, i₂, i₃, i₄, i₅⟩ := i
  have a := (wires h).alive
  constructor
  · rw [s.run0, s.run1]
    grind
  · rw [s.run0, s.runW0]
    grind
  · rw [s.runW1, s.run1]
    grind
  · rw [s.memory, s.run0]
    grind
  · rw [s.device, s.doneW₀, f.isLoad]
    by_cases l : leave.on σ = true
    · simp only [l, a, ite_true]
      intro p q
      have k := k (by grind)
      have := @writes_kind x.insn
      grind [k.memory, k.writes₀, k.load]
    · grind

/-- A result is ready at the end of the execute stage: then there is no shift. -/
theorem early_kind {w : Word} (h : bitOf' w .late = false) : bitOf' w .left = false ∧ bitOf' w .right = false := by
  have on : ∀ e : Exp 1, (e.eval fun _ => false).getLsbD 0 = e.on fun _ => false := fun _ => rfl
  simp only [bitOf', on] at *
  clear on
  flags
  rcases Alu.f3_cases (w.extractLsb' 12 3) with f | f | f | f | f | f | f | f <;> simp only [@op_bits w, f] at * <;> simp_all

/-- Without a shift, the word stays. -/
theorem ends {e : Bool} {f : BitVec 1} {v : Word} (he : e = false) : lastShift (.ofBool e) f (0#1 ++ 0#3) v = v := by
  rw [he, show (0#1 ++ 0#3 : BitVec 4) = 0#4 by decide]
  exact no_shift

/-- **The finish stage in a cycle after which the program still goes on.** -/
theorem passes (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) (z : Sized σ) (hi : HighStep σ H H') (lo : LowStep σ L L')
    (i : Idle σ) (k : run0.on σ → Kinds' σ x y) (live : goal.on σ = false) (g : goal.on σ' = false) (b : bad.on σ' = false) :
    Passes σ σ' (reg' σ H L) (reg' σ' H' L') := by
  have w := wires h
  have w' := wires h'
  have t := steps h
  have f := finishes' h
  have u := units₂ (parts h).2.2.1
  have wb := t.wasBad
  have gg := t.goal
  have le : leave.on σ → moves.on σ := by grind [w.moves, w.leave]
  have a := w.alive
  rw [w'.bad, g] at b
  -- nothing was wrong
  have fine : leave.on σ → bad.on σ = false ∧ (alive.on σ → wrongFirst.on σ = false) := by
    intro l
    have := w.wrongFirst
    grind
  constructor
  · exact file_step h h' s z hi lo fun _ => rfl
  · exact le
  · intro l
    obtain ⟨b₀, wf⟩ := fine l
    have d₀ := t.doneW₀
    have d₁ := t.doneW₁
    simp only [l, ite_true] at d₀ d₁
    refine ⟨by grind [i.writes₀], by grind [i.writes₁, i.run₁], by simp [f.rd₀, l], by simp [f.rd₁, l], by simp [f.isLoad, l], fun e r => ?_, fun e n r => ?_⟩
    · have r₀ := i.run₁ (i.writes₁ r)
      have k := k r₀
      have q := early_kind (k.late₁ ▸ e)
      have left := (controls k.ctl₁).2.2.2.2.2.2.2.2.1
      rw [w'.end₁, f.by₁, f.done₁, Exp.eval_bit (c := turn1), f.turn₁]
      simp only [l, ite_true, e, Bool.false_eq_true, ite_false]
      rw [ends (left.trans q.1), u.2.result, u.2.far, k.copy₁.shifts, q.1, q.2]
      simp
    · have r₀ := i.writes₀ r
      have k := k r₀
      have q := early_kind (k.late₀ ▸ e)
      have left := (controls k.ctl₀).2.2.2.2.2.2.2.2.1
      have ld := w'.loads
      rw [f.isLoad, l, ite_eq_left rfl, n, Bool.false_and] at ld
      rw [first', ld, ite_eq_right (by simp), w'.end₀, f.by₀, f.done₀, Exp.eval_bit (c := turn0), f.turn₀]
      simp only [l, ite_true, e, Bool.false_and, Bool.false_eq_true, ite_false]
      rw [ends (left.trans q.1), u.1.result, u.1.far, k.copy₀.shifts, q.1, q.2]
      simp
  · exact late_first h h' s z
  · intro l
    simp [first', l]
  · intro l m
    simp [t.doneW₀, t.doneW₁, l, m]
  · intro m
    have l : leave.on σ = false := by grind
    have e₁ : (ended end1).eval σ' = (ended end1).eval σ := by
      rw [w'.end₁, w.end₁, f.by₁, f.done₁, Exp.eval_bit (c := turn1), Exp.eval_bit (c := fill1), f.turn₁, f.fill₁]
      simp only [l, Bool.false_eq_true, ite_false, ← Exp.eval_bit]
    refine ⟨by simp [t.doneW₀, l, m], by simp [t.doneW₁, l, m], by simp [f.rd₀, l], by simp [f.rd₁, l], e₁, by simp [f.isLoad, l], fun d n => ?_⟩
    have an : answers σ = false := by
      have := i.device
      have := w.mrespR
      simp only [answers]
      grind
    have ld := w'.loads
    have ld' := w.loads
    rw [f.isLoad, l, ite_eq_right (by simp), n, Bool.false_and] at ld
    rw [n, Bool.false_and] at ld'
    rw [first', ld, ite_eq_right (by simp), first', ld', ite_eq_right (by simp), w'.end₀, w.end₀, f.by₀, f.done₀, Exp.eval_bit (c := turn0), Exp.eval_bit (c := fill0), f.turn₀, f.fill₀]
    simp only [l, an, Bool.false_eq_true, ite_false, ← Exp.eval_bit]
  · exact w.loads

/-! ## Which results the pair in front needs -/

/-- The four bits of the operand `n`: the register `a` of the instruction `w`, if `b`. -/
def Match (σ : Nat → Bool) (n a : Nat) (w : Word) (b : Bool) : Prop :=
  (mr1 n).on σ = near σ 2 a w b ∧ (mr0 n).on σ = near σ 3 a w b ∧ (md1 n).on σ = near σ 4 a w b ∧ (md0 n).on σ = near σ 5 a w b

structure Matches (σ : Nat → Bool) : Prop where
  a₀ : Match σ opA0 0 (insn0.eval σ) ((more 0 .u1).on σ)
  b₀ : Match σ opB0 2 (insn0.eval σ) ((more 0 .uB).on σ)
  c₀ : Match σ opC0 1 (insn0.eval σ) ((more 0 .u2).on σ)
  a₁ : Match σ opA1 0 (insn1.eval σ) ((more 1 .u1).on σ)
  b₁ : Match σ opB1 2 (insn1.eval σ) ((more 1 .uB).on σ)

theorem matches_step (h : ∀ l ∈ lines, l.At σ σ') (i : Idle σ) (g : goal.on σ' = false) (b : wasBad.on σ' = false) (f : (full.eval σ').getLsbD 0) : Matches σ' := by
  have w := wires h
  have t := steps h
  have p := pairs' h
  have fi := finishes' h
  have m := moves' h
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h
  have live : goal.on σ = false := by
    by_contra hg
    have := m.full
    simp_all
  have fine : (moves.on σ && bad.on σ) = false ∧ (leave.on σ → alive.on σ → wrongFirst.on σ = false) := by
    have := w.wrongFirst
    have := t.wasBad
    have := t.goal
    grind
  have two : Fast.two.on σ = both.on σ := by
    have a := (parts h).2.2.2.1
    read [arrive'] at a
    grind
  have le : leave.on σ → moves.on σ := by grind [w.moves, w.leave]
  have key : ∀ {n k a : Nat}, k < 2 → a < 3 → (∀ l ∈ knowns n k a, l.At σ σ') →
      Match σ' n a ((queue k .insn).eval σ') ((more k (useBit a)).on σ') := by
    intro n k a hk ha kn
    obtain ⟨e₁, e₂, e₃, e₄⟩ := knowns_eq h hk ha kn rfl rfl
    have w₀ := t.runW0
    have w₁ := t.runW1
    have d₀ := t.doneW₀
    have d₁ := t.doneW₁
    obtain ⟨i₁, i₂, i₃, -⟩ := i
    have al := w.alive
    simp only [Match, e₁, e₂, e₃, e₄, near, result', w₀, w₁, d₀, d₁, p.rd₀, p.rd₁, fi.rd₀, fi.rd₁, two, live, fine.1]
    cases l : leave.on σ
    · simp
      cases moves.on σ <;> simp
    · have fine := fine.2 l
      simp only [ite_true, Exp.eval_part, Insn.rd, Exp.on_and, Exp.on_part]
      grind
  exact {
    a₀ := key (by decide) (by decide) (List.forall_mem_append.mp o₁).1
    b₀ := key (by decide) (by decide) (List.forall_mem_append.mp o₂).1
    c₀ := key (by decide) (by decide) (List.forall_mem_append.mp o₃).1
    a₁ := key (by decide) (by decide) (List.forall_mem_append.mp o₄).1
    b₁ := key (by decide) (by decide) (List.forall_mem_append.mp o₅).1 }

/-! ## Which pairs stay -/

/-- The operand is there. -/
structure Free (σ : Nat → Bool) (n : Nat) : Prop where
  wait : (Dual.wait n).on σ = false
  slow : (Quick.slow n).on σ = false
  take : (Quick.take n).on σ = false

/-- A pair without all its operands stays. -/
structure Waits (σ : Nat → Bool) : Prop where
  free₀ : run0.on σ → stay.on σ = false → illegal.on σ = false ∧ Free σ opA0 ∧ Free σ opB0 ∧ Free σ opC0
  free₁ : run1.on σ → stay.on σ = false → Free σ opA1 ∧ Free σ opB1
  slow₀ : run0.on σ → (Quick.slow opA0).on σ || (Quick.slow opB0).on σ || (Quick.slow opC0).on σ → illegal.on σ || long.on σ
  slow₁ : run1.on σ → (Quick.slow opA1).on σ || (Quick.slow opB1).on σ → illegal.on σ || long.on σ

/-- The operand `n` of the pair in front is not there in the next cycle. -/
def lateBit (σ : Nat → Bool) (n : Nat) : Bool := (mr1 n).on σ && runLate1.on σ || (mr0 n).on σ && runLate0.on σ || (md0 n).on σ && isLoadM.on σ

/-- The registers that hold a pair. -/
structure Stays (σ σ' : Nat → Bool) : Prop where
  long : long.on σ' = if leave.on σ then mayGo.on σ && load.on σ && ((mr0 opA0).on σ || (mr0 opC0).on σ || both.on σ && ((mr0 opA1).on σ || (mr0 opB1).on σ))
    else long.on σ && !moves.on σ
  illegal : illegal.on σ' = if leave.on σ then (more 0 .illA).on σ || (more 0 .illB).on σ else illegal.on σ
  late : stay.on σ' = if leave.on σ then mayGo.on σ && ((more 0 .illA).on σ || (more 0 .illB).on σ || (lateBit σ opA0 || lateBit σ opC0) || both.on σ && (lateBit σ opA1 || lateBit σ opB1))
      else if moves.on σ then isS.on σ && !bad.on σ else stay.on σ
  mayGo : mayGo.on σ = ((full.eval σ).getLsbD 0 && !goal.on σ && !bad.on σ)
  isS : isS.on σ = ((Dual.illegal.on σ || Quick.long.on σ) && run0.on σ && !goal.on σ)

theorem stays (h : ∀ l ∈ lines, l.At σ σ') : Stays σ σ' := by
  have c := (parts h).2.2.2.2.2.2.2.2.2.2.1
  read [control, waiting, lateIn, OfNat.ofNat_ne_zero, show ¬(3 = 1) by decide, one_ne_zero, ite_true, ite_false] at c
  constructor
  all_goals simp only [show w01 = .net 12270 1 from rfl, show w02 = .net (12270 + 1) 1 from rfl, show w03 = .net (12270 + 2) 1 from rfl,
    show w11 = .net 12273 1 from rfl, show w12 = .net (12273 + 1) 1 from rfl, show w13 = .net (12273 + 2) 1 from rfl] at c
  all_goals simp only [c, lateBit]
  clear c h
  cases leave.on σ <;> grind

/-- A load is complete one cycle later. -/
theorem late_load {w : Word} (h : is isLd w) : bitOf' w .late := by
  simp only [bitOf']
  simp only [ctl, is] at *
  exact Exp.on_or.trans (by rw [h, Bool.true_or])

/-- The second register, for the unit and for a store. -/
theorem match_back {b c : Nat} {w : Word} {u v : Bool} (mb : Match σ b 2 w u) (mc : Match σ c 1 w v) (uv : u → v) :
    ((mr0 b).on σ → (mr0 c).on σ) ∧ (lateBit σ c = false → lateBit σ b = false) := by
  obtain ⟨b₁, b₂, -, b₃⟩ := mb
  obtain ⟨c₁, c₂, -, c₃⟩ := mc
  simp only [lateBit, b₁, b₂, b₃, c₁, c₂, c₃, near, regAt]
  clear b₁ b₂ b₃ c₁ c₂ c₃
  cases u <;> cases v <;> simp_all

theorem free_new {n i : Nat} (o : Operates σ σ' n i) (l : leave.on σ) (e : lateBit σ n = false) (ld : (mr0 n).on σ → load.on σ → runLate0.on σ)
    (lo : loads.on σ → isLoadM.on σ) : Free σ' n ∧ ((mr0 n).on σ = false → (Quick.slow n).on σ' = false) := by
  obtain ⟨o₁, -, o₂, o₃, -⟩ := o
  simp only [l, ite_true] at o₁ o₂ o₃
  simp only [lateBit] at e
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩ <;> grind

theorem waits_step' (h : ∀ l ∈ lines, l.At σ σ') (w : Waits σ) (k : run0.on σ → Kinds' σ x y) (i : Idle σ)
    (n : leave.on σ → run0.on σ' → ∃ x y, Next' σ σ' x y) (m : leave.on σ → run0.on σ' → Matches σ) : Waits σ' := by
  have s := stays h
  have t := steps h
  have wi := wires h
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h
  have p₁ := operates o₁
  have p₂ := operates o₂
  have p₃ := operates o₃
  have p₄ := operates o₄
  have p₅ := operates o₅
  have r₀ := t.run0
  have r₁ := t.run1
  have le : leave.on σ → moves.on σ := by grind [wi.moves, wi.leave]
  have ld : load.on σ → run0.on σ → runLate0.on σ := by
    intro l r
    have k := k r
    rw [k.late₀]
    exact late_load (k.load ▸ l)
  have lo : loads.on σ → isLoadM.on σ := by grind [wi.loads]
  have wr := i.writes₀
  have st := s.late
  by_cases l : leave.on σ = true
  · simp only [l, le l, ite_true] at r₀ r₁ st
    by_cases r : run0.on σ' = true
    swap
    · have : run1.on σ' = false := by grind
      constructor <;> grind
    obtain ⟨x', y', n⟩ := n l r
    have m := m l r
    have go : mayGo.on σ = true := by grind [s.mayGo]
    have ill : illegal.on σ' = !is isLegal x'.insn := by
      rw [s.illegal, l, ite_eq_left rfl]
      exact n.knows₀.bad
    have il := s.illegal
    have lg := s.long
    simp only [l, go, ite_true, Bool.true_and] at il lg st
    have q : ∀ {n a w b}, Match σ n a w b → (mr0 n).on σ → load.on σ → runLate0.on σ := by
      intro n a w b q e
      refine fun z => ld z (wr ?_)
      rw [q.2.1] at e
      simp only [near, result', Bool.and_eq_true] at e
      exact e.1
    have F : ∀ {n i}, Operates σ σ' n i → ((mr0 n).on σ → load.on σ → runLate0.on σ) → _ := fun o q => (fun e => free_new o l e q lo)
    have Q₁ := F p₁ (q m.a₀)
    have Q₂ := F p₂ (q m.b₀)
    have Q₃ := F p₃ (q m.c₀)
    have Q₄ := F p₄ (q m.a₁)
    have Q₅ := F p₅ (q m.b₁)
    have back : is isLegal x'.insn → _ := fun g => match_back m.b₀ m.c₀ (by have a := n.knows₀.uB g; have b := n.knows₀.u2; grind)
    clear q F n m k i s t wi
    constructor
    · intro _ e
      rw [st] at e
      have g : is isLegal x'.insn := by grind
      simp only [Bool.or_eq_false_iff] at e
      refine ⟨by simp [ill, g], (Q₁ e.1.2.1).1, (Q₂ ((back g).2 e.1.2.2)).1, (Q₃ e.1.2.2).1⟩
    · intro z e
      rw [st] at e
      have b : both.on σ = true := by grind
      simp only [Bool.or_eq_false_iff, b, Bool.true_and] at e
      exact ⟨(Q₄ e.2.1).1, (Q₅ e.2.2).1⟩
    · intro _ e
      rw [ill, lg]
      have a := p₁.slow
      have b := p₂.slow
      have c := p₃.slow
      simp only [l, ite_true] at a b c
      cases g : is isLegal x'.insn
      · simp
      · have := (back g).1
        grind
    · intro z e
      rw [lg]
      have a := p₄.slow
      have b := p₅.slow
      simp only [l, ite_true] at a b
      grind
  · have l : leave.on σ = false := by simpa using l
    have ill := s.illegal
    have lg := s.long
    have ss := s.isS
    simp only [l, Bool.false_eq_true, ite_false] at r₀ r₁ st ill lg
    have old : ∀ {n i}, Operates σ σ' n i → (stay.on σ = false → Free σ n) → ((Quick.slow n).on σ' = ((Quick.slow n).on σ && !moves.on σ)) ∧
        (stay.on σ' = false → Free σ' n) := by
      rintro n i ⟨o₁, -, o₂, o₃, -⟩ f
      simp only [l, Bool.false_eq_true, ite_false] at o₁ o₂ o₃
      refine ⟨o₂, fun e => ?_⟩
      cases m : moves.on σ
      · obtain ⟨f₁, f₂, f₃⟩ := f (by grind)
        constructor <;> simp [o₁, o₂, o₃, f₁, f₂, m]
      · constructor <;> grind
    by_cases r : run0.on σ' = true
    swap
    · have : run1.on σ' = false := by grind [i.run₁]
      constructor <;> grind
    have r' : run0.on σ = true := by grind
    have F := w.free₀ r'
    have F' := fun r => w.free₁ r
    have R : run1.on σ' = run1.on σ := by grind
    have G₁ := old p₁ fun e => (F e).2.1
    have G₂ := old p₂ fun e => (F e).2.2.1
    have G₃ := old p₃ fun e => (F e).2.2.2
    have S := w.slow₀ r'
    have S' := w.slow₁
    constructor
    · intro _ e
      refine ⟨?_, G₁.2 e, G₂.2 e, G₃.2 e⟩
      cases m : moves.on σ
      · rw [ill]
        exact (F (by grind)).1
      · grind
    · intro z e
      rw [R] at z
      exact ⟨(old p₄ fun e => (F' z e).1).2 e, (old p₅ fun e => (F' z e).2).2 e⟩
    · grind
    · intro z
      rw [R] at z
      have a := (old p₄ fun e => (F' z e).1).1
      have b := (old p₅ fun e => (F' z e).2).1
      have := S' z
      grind

end Graphiti.AtomicActions.Rv32.Dual.Quick
