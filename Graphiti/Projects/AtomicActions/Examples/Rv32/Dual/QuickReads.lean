/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickFile
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickFront

/-!
# The 200 MHz processor: reading the registers

A cycle before an instruction is in front, the circuit finds out where each of its registers will be: in a bank, or in one of the
registers with a result.  It makes a code of 4 bits from that.  The value that this code chooses is the register (`picked_reg`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' σ'' : Nat → Bool} {H L H' L' : Half} {Y : BitVec 5 → Word} {r : BitVec 5}

set_option maxRecDepth 100000

/-- The code for the register `r`, and for the number of the instruction if the register is not an operand. -/
def codeOf (σ : Nat → Bool) (r : BitVec 5) (use : Bool) : BitVec 4 :=
  let a := use && (doneW1.on σ && decide (doneR1.eval σ = r))
  let b := use && (doneW0.on σ && decide (doneR0.eval σ = r))
  let f := use && (lp.on σ && decide (lateW.eval σ = r))
  if moves.on σ then if a then 6#4 else if b then if loads.on σ then 13#4 else 4#4 else if f then 7#4 else if side r then 2#4 else 0#4
  else if f then 7#4 else if side r then 2#4 else 0#4

theorem ahead_code {k : Nat} {e : Exp 5} {u o : Exp 1} {i : Bool} (h : ∀ l ∈ ahead k e u o i, l.At σ σ') :
    (if moves.on σ then (mv k).eval σ else (st k).eval σ) = codeOf σ (e.eval σ) (u.on σ) ∧
    (i → (if moves.on σ then (mvI k).eval σ else (stI k).eval σ) = if o.on σ then codeOf σ (e.eval σ) (u.on σ) else 3#4) := by
  simp only [ahead, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩ := h
  read [parity_on, Exp.eval_part] at h₁ h₂ h₃ h₄
  have s₁ := split5 (doneR1.eval σ) (e.eval σ)
  have s₂ := split5 (doneR0.eval σ) (e.eval σ)
  have s₃ := split5 (lateW.eval σ) (e.eval σ)
  have c₁ : (cE1 k).on σ = (u.on σ && (doneW1.on σ && decide (doneR1.eval σ = e.eval σ))) := by grind
  have c₂ : (cE0 k).on σ = (u.on σ && (doneW0.on σ && decide (doneR0.eval σ = e.eval σ))) := by grind
  have c₃ : (cF k).on σ = (u.on σ && (lp.on σ && decide (lateW.eval σ = e.eval σ))) := by grind
  have pa : (par k).on σ = side (e.eval σ) := by simp only [h₄]
  simp only [codeOf, ← c₁, ← c₂, ← c₃, ← pa]
  constructor
  · rw [h₄.2.2.2.2.1, h₄.2.2.2.2.2]
    simp only [Exp.eval_cat, Exp.eval_bit, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_mux, Exp.on_num]
    generalize moves.on σ = m, (cE1 k).on σ = a, (cE0 k).on σ = b, (cF k).on σ = f, (par k).on σ = p, loads.on σ = l
    decide +revert
  · rintro rfl
    simp only [ite_true] at h₅
    read [Exp.eval_part] at h₅
    have i₁ : (cI1 k).on σ = ((cE1 k).on σ && o.on σ) := by grind
    have i₂ : (cI0 k).on σ = ((cE0 k).on σ && o.on σ) := by grind
    have i₃ : (cIF k).on σ = ((cF k).on σ && o.on σ) := by grind
    rw [h₅.2.2.2.2.1, h₅.2.2.2.2.2]
    simp only [Exp.eval_cat, Exp.eval_bit, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_mux, Exp.on_num, i₁, i₂, i₃, h₅.1]
    generalize moves.on σ = m, (cE1 k).on σ = a, (cE0 k).on σ = b, (cF k).on σ = f, (par k).on σ = p, loads.on σ = l, o.on σ = o
    decide +revert

/-- The code of an operand of the instruction in front: `yL` if the pair before it has left, `yS` if not. -/
def picks (σ : Nat → Bool) (n : Nat) : BitVec 4 := if left.on σ then (yL n).eval σ else (yS n).eval σ

theorem next_map {α β : Type} (f : α → β) {i : Nat} {v : Nat → α} {e₀ e₁ : α} : next' σ i (fun k => f (v k)) (f e₀) (f e₁) = f (next' σ i v e₀ e₁) := by
  simp only [next', apply_ite f]

theorem chosen_eq {n i s : Nat} {r g f : Exp 1} {mv st : Nat → Exp 4} {c : Nat → BitVec 4} (h : ∀ l ∈ chosen n i s r g f mv st, l.At σ σ')
    (hi : i = 0 ∧ r = Fast.rest0 ∧ g = Fast.first0 ∧ f = Fast.firstF0 ∨ i = 1 ∧ r = Fast.rest1 ∧ g = Fast.first1 ∧ f = Fast.firstF1)
    (hl : left.on σ' = leave.on σ) (le : leave.on σ → moves.on σ)
    (hc : ∀ k < 6, (if moves.on σ then (mv (Cd k s)).eval σ else (st (Cd k s)).eval σ) = c k) : picks σ' n = next' σ i c (c 4) (c 5) := by
  read [chosen, Exp.eval_mux, Exp.mux4] at h
  simp only [picks, hl, h, next']
  rcases hi with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  all_goals
    have := hc 0 (by decide)
    have := hc 1 (by decide)
    have := hc 2 (by decide)
    have := hc 3 (by decide)
    have := hc 4 (by decide)
    have := hc 5 (by decide)
    cases l : leave.on σ
    · cases m : moves.on σ <;> simp_all
    · have m := le l
      simp only [m, ite_true] at *
      split <;> simp_all

/-- The instructions that can be in front next: which registers are operands is known for all of them. -/
theorem used_eq (h : ∀ l ∈ lines, l.At σ σ') {k : Nat} (hk : k < 6) : (used' k 0).on σ = (candM k .u1).on σ ∧ (used' k 1).on σ = (candM k .u2).on σ ∧
    (used' k 2).on σ = (candM k .uB).on σ := by
  have a := (parts h).2.2.2.1
  simp only [arrive', List.forall_mem_append] at a
  have a₀ := a.1.1.1.1
  have a₁ := a.1.1.1.2
  read [about, uses₁, uses₂] at a₀ a₁
  interval_cases k <;> simp [used', raw, candM, of, cand, a₀, a₁]

theorem codes (h : ∀ l ∈ lines, l.At σ σ') {k : Nat} (hk : k < 6) :
    (if moves.on σ then (mv (Cd k 0)).eval σ else (st (Cd k 0)).eval σ) = codeOf σ (rs1 ((cand k).eval σ)) ((candM k .u1).on σ) ∧
    (if moves.on σ then (mv (Cd k 1)).eval σ else (st (Cd k 1)).eval σ) = codeOf σ (rs2 ((cand k).eval σ)) ((candM k .u2).on σ) ∧
    (if moves.on σ then (mvI (Cd k 1)).eval σ else (stI (Cd k 1)).eval σ) = if (candM k .uB).on σ then codeOf σ (rs2 ((cand k).eval σ)) ((candM k .u2).on σ) else 3#4 := by
  have p := (parts h).2.2.2.2.2.2.2.2.1
  have ah : (∀ l ∈ ahead (Cd k 0) ((cand k).part 15 5) (used' k 0) 1 false, l.At σ σ') ∧ ∀ l ∈ ahead (Cd k 1) ((cand k).part 20 5) (used' k 1) (used' k 2) true, l.At σ σ' := by
    simp only [regFile, List.forall_mem_append, aheads, List.forall_mem_flatMap, List.mem_range] at p
    obtain ⟨⟨-, ⟨q, r⟩, s⟩, -⟩ := p
    by_cases f : k < 4
    · simpa [cand, used', f] using q k f
    · obtain rfl | rfl : k = 4 ∨ k = 5 := by omega
      · refine r
      · refine s
  obtain ⟨u₁, u₂, u₃⟩ := used_eq h hk
  have a := (ahead_code ah.1).1
  have b := ahead_code ah.2
  simp only [u₁, u₂, u₃, Exp.eval_part] at a b
  refine ⟨a, b.1, b.2 trivial⟩

/-- What is computed of all instructions that can be in front next, and then chosen like the instructions, is computed of the instruction in front. -/
theorem in_front {α : Type} (m : Moves' σ σ') {i : Nat} (hi : i < 2) (F : Word → Bool → Bool → α) (f g : More) :
    next' σ i (fun k => F ((cand k).eval σ) ((candM k f).on σ) ((candM k g).on σ)) (F ((cand 4).eval σ) ((candM 4 f).on σ) ((candM 4 g).on σ))
      (F ((cand 5).eval σ) ((candM 5 f).on σ) ((candM 5 g).on σ)) = F ((queue i .insn).eval σ') ((more i f).on σ') ((more i g).on σ') := by
  have q := m.fields i (by omega) .insn (by simp)
  have b₁ := m.bits i (by omega) f
  have b₂ := m.bits i (by omega) g
  have on : ∀ {τ : Nat → Bool} {e : Exp 1}, e.on τ = (e.eval τ).getLsbD 0 := fun {τ e} => rfl
  simp only [on, q, b₁, b₂]
  clear q b₁ b₂ m
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  all_goals simp only [next', Nat.lt_add_one, Nat.zero_lt_succ, ite_true, Nat.one_ne_zero, ite_false]
  all_goals split
  all_goals repeat' split
  all_goals rfl

/-- **What each operand of the pair in front will take** was found out a cycle before. -/
structure Picks (σ σ' : Nat → Bool) : Prop where
  a₀ : picks σ' opA0 = codeOf σ (rs1 (insn0.eval σ')) ((more 0 .u1).on σ')
  b₀ : picks σ' opB0 = if (more 0 .uB).on σ' then codeOf σ (rs2 (insn0.eval σ')) ((more 0 .u2).on σ') else 3#4
  c₀ : picks σ' opC0 = codeOf σ (rs2 (insn0.eval σ')) ((more 0 .u2).on σ')
  a₁ : picks σ' opA1 = codeOf σ (rs1 (insn1.eval σ')) ((more 1 .u1).on σ')
  b₁ : picks σ' opB1 = if (more 1 .uB).on σ' then codeOf σ (rs2 (insn1.eval σ')) ((more 1 .u2).on σ') else 3#4

theorem picks_step (h : ∀ l ∈ lines, l.At σ σ') : Picks σ σ' := by
  have p := (parts h).2.2.2.2.2.2.2.2.1
  have m := moves' h
  have w := wires h
  have le : leave.on σ → moves.on σ := by grind [w.moves, w.leave]
  simp only [regFile, List.forall_mem_append] at p
  have ch := p.2
  simp only [choices, List.forall_mem_append, List.forall_mem_cons, Line.at_reg_bit] at ch
  obtain ⟨⟨⟨⟨⟨c₁, c₂⟩, c₃⟩, c₄⟩, c₅⟩, hl, -⟩ := ch
  have q₁ := chosen_eq c₁ (by simp) hl le (fun k hk => (codes h hk).1)
  have q₂ := chosen_eq c₂ (by simp) hl le (fun k hk => (codes h hk).2.2)
  have q₃ := chosen_eq c₃ (by simp) hl le (fun k hk => (codes h hk).2.1)
  have q₄ := chosen_eq c₄ (by simp) hl le (fun k hk => (codes h hk).1)
  have q₅ := chosen_eq c₅ (by simp) hl le (fun k hk => (codes h hk).2.2)
  constructor
  · rw [q₁]
    refine in_front m (i := 0) (by decide) (fun w u _ => codeOf σ (rs1 w) u) .u1 .u1
  · rw [q₂]
    refine in_front m (i := 0) (by decide) (fun w u v => if v then codeOf σ (rs2 w) u else 3#4) .u2 .uB
  · rw [q₃]
    refine in_front m (i := 0) (by decide) (fun w u _ => codeOf σ (rs2 w) u) .u2 .u2
  · rw [q₄]
    refine in_front m (i := 1) (by decide) (fun w u _ => codeOf σ (rs1 w) u) .u1 .u1
  · rw [q₅]
    refine in_front m (i := 1) (by decide) (fun w u v => if v then codeOf σ (rs2 w) u else 3#4) .u2 .uB

/-! ## The value -/

/-- What the banks give to an operand with the register `r`, on the port `p`. -/
def Port (σ : Nat → Bool) (H L : Half) (p : Nat) (r : BitVec 5) : Prop :=
  (b0h p).eval σ = H false (r.extractLsb' 1 4) ∧ (b1h p).eval σ = H true (r.extractLsb' 1 4) ∧
  (b0l p).eval σ = L false (~~~r.extractLsb' 1 4) ∧ (b1l p).eval σ = L true (~~~r.extractLsb' 1 4)

/-- The loaded word in the register behind the memory, with its low half in place and its sign. -/
def late' (σ : Nat → Bool) : Word :=
  (if kg2.on σ then (if signOf.on σ then BitVec.allOnes 16 else 0#16) else (putLoad.eval σ).extractLsb' 16 16) ++
    ((if kg1.on σ then (if signOf.on σ then BitVec.allOnes 8 else 0#8) else (al.eval σ).extractLsb' 8 8) ++ (al.eval σ).extractLsb' 0 8)

/-- The value that a code chooses. -/
def look (σ : Nat → Bool) (H L : Half) (r : BitVec 5) (x : Word) (c : BitVec 4) : Word :=
  if c = 6#4 then putD1.eval σ else if c = 13#4 then late' σ else if c = 4#4 then putD0.eval σ else if c = 7#4 then pd.eval σ
  else if c = 3#4 then x else H (c.getLsbD 1) (r.extractLsb' 1 4) ++ L (c.getLsbD 1) (~~~r.extractLsb' 1 4)

theorem fronts_eq {n i a p : Nat} {minus : Exp 1} {inv : Bool} {x : Exp 32} (h : ∀ l ∈ operand n i a minus inv p x, l.At σ σ') (o : Port σ H L p r) {c : BitVec 4}
    (hc : picks σ n = c) (ok : c = 0#4 ∨ c = 2#4 ∨ c = 3#4 ∨ c = 4#4 ∨ c = 6#4 ∨ c = 7#4 ∨ c = 13#4) :
    (fronts n).eval σ = if (Quick.take n).on σ then late' σ else look σ H L r (x.eval σ) c := by
  simp only [operand, List.forall_mem_append, List.forall_mem_cons] at h
  obtain ⟨-, ⟨-, -, -, -, -, -, -, -, -, y₁, y₂, y₃, y₄, f, -⟩, -⟩ := h
  read [Exp.eval_part, Exp.eval_mux, Exp.mux4, Exp.mux8, Exp.eval_cat] at y₁ y₂ y₃ y₄ f
  simp only [Exp.eval_bit, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_mux, Exp.on_part] at y₂
  have pick : ∀ k, (if left.on σ then ((yL n).eval σ).getLsbD k else ((yS n).eval σ).getLsbD k) = c.getLsbD k := by
    intro k
    rw [← hc, picks]
    split <;> rfl
  have by₃ : (y2a n).on σ = if (Quick.take n).on σ then !kg1.on σ else c.getLsbD 2 && !(c.getLsbD 3 && kg1.on σ) := by
    simp only [y₃, ← pick]
    split <;> rfl
  have by₄ : (y2b n).on σ = if (Quick.take n).on σ then !kg2.on σ else c.getLsbD 2 && !(c.getLsbD 3 && kg2.on σ) := by
    simp only [y₄, ← pick]
    split <;> rfl
  rw [pick] at y₁
  simp only [pick] at y₂
  have e : ∀ v : Word, v.extractLsb' 16 16 ++ (v.extractLsb' 8 8 ++ v.extractLsb' 0 8) = v := by
    intro v
    simp only [(@glued v).2.2.1, (@glued v).2.2.2.2.2.2]
  have e' : ∀ v : BitVec 16, v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v := by
    intro v
    by_bits
  rw [f, y₁, y₂, by₃, by₄]
  obtain ⟨o₁, o₂, o₃, o₄⟩ := o
  clear f y₁ y₂ y₃ y₄ by₃ by₄ pick hc
  simp only [o₁, o₂, o₃, o₄, Exp.eval_rep, late', look]
  cases (Quick.take n).on σ
  · rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [e, e']
    cases kg1.on σ <;> cases kg2.on σ <;> simp
  · cases kg1.on σ <;> cases kg2.on σ <;> simp

/-- The loaded word, a cycle after it comes. -/
theorem late_first (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) (z : Sized σ) (m : moves.on σ) (d : doneW0.on σ) (l : loads.on σ) :
    late' σ' = first' σ := by
  have ld := (wires h).loads
  have sub := (blocks h).sub
  rw [first', ite_eq_left l]
  refine loaded_eq h h' m l (z d (by grind)) ?_
  have := s.short d
  grind

/-- **The code finds the register.** -/
theorem look_reg (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) (z : Sized σ) (hi : HighStep σ H H') (lo : LowStep σ L L') {x : Word} :
    look σ' H' L' r x (codeOf σ r true) = reg' σ' H' L' r := by
  have w := written h
  rw [file_step h h' s z hi lo (fun r => rfl), look, after', reg_bank]
  have b := bank_step s hi lo (side r) (r.extractLsb' 1 4)
  have l := late_first h h' s z
  simp only [codeOf, Bool.true_and]
  by_cases m : moves.on σ = true
  swap
  · by_cases f : lp.on σ = true ∧ lateW.eval σ = r
    · simp [m, f, w.waits]
    · rw [← b]
      cases side r <;> simp [m, f]
  · simp only [m, true_implies, ite_true] at l ⊢
    by_cases a : doneW1.on σ = true ∧ doneR1.eval σ = r
    · simp [a, w.d₁ m]
    by_cases d : doneW0.on σ = true ∧ doneR0.eval σ = r
    · cases ld : loads.on σ
      · simp [a, d, ld, w.d₀ m, first']
      · simp [a, d, l d.1 ld]
    by_cases f : lp.on σ = true ∧ lateW.eval σ = r
    · simp [a, d, f, w.waits]
    · rw [← b]
      cases side r <;> simp [a, d, f]

theorem code_cases (σ : Nat → Bool) (r : BitVec 5) (u : Bool) : codeOf σ r u = 0#4 ∨ codeOf σ r u = 2#4 ∨ codeOf σ r u = 3#4 ∨ codeOf σ r u = 4#4 ∨
    codeOf σ r u = 6#4 ∨ codeOf σ r u = 7#4 ∨ codeOf σ r u = 13#4 := by
  simp only [codeOf]
  repeat' split
  all_goals simp

/-! ## The addresses -/

/-- The copies of the register numbers in front: each half of the banks has its own. -/
structure Mirror' (σ : Nat → Bool) : Prop where
  high : Mirror σ
  low₀ : nr0.eval σ = ~~~(insn0.eval σ).extractLsb' 15 10
  low₁ : nr1.eval σ = ~~~(insn1.eval σ).extractLsb' 15 10

theorem mirror' (h : ∀ l ∈ lines, l.At σ σ') : Mirror' σ' := by
  keep s : held [held, slotLines, Fld.all, show List.range 4 = [0, 1, 2, 3] from rfl] without ([1709, 1704, 1341] ++ (held.map Line.key).filter fun k => 1500 ≤ k && k < 1700) from h
  have c := (parts h).2.2.2.2.2.2.2.1
  read [copies, Exp.eval_part] at c
  constructor
  · simp only [Mirror, s]
  · simp only [c, s, Exp.eval_not, Exp.eval_part]
  · simp only [c, s, Exp.eval_not, Exp.eval_part]

/-- What the banks give, with the addresses of the circuit. -/
def BankReads' (σ : Nat → Bool) (H L : Half) : Prop :=
  ∀ q ∈ [(regsOf.part 1 4, (nr0 : Exp 10).part 1 4, opA0), (regsOf.part 6 4, (nr0 : Exp 10).part 6 4, opB0),
      (regsOf.part 11 4, (nr1 : Exp 10).part 1 4, opA1), (regsOf.part 16 4, (nr1 : Exp 10).part 6 4, opB1)],
    (b0h q.2.2).eval σ = H false (q.1.eval σ) ∧ (b1h q.2.2).eval σ = H true (q.1.eval σ) ∧
      (b0l q.2.2).eval σ = L false (q.2.1.eval σ) ∧ (b1l q.2.2).eval σ = L true (q.2.1.eval σ)

theorem ports (m : Mirror' σ) (b : BankReads' σ H L) : Port σ H L opA0 (rs1 (insn0.eval σ)) ∧ Port σ H L opB0 (rs2 (insn0.eval σ)) ∧
    Port σ H L opA1 (rs1 (insn1.eval σ)) ∧ Port σ H L opB1 (rs2 (insn1.eval σ)) := by
  have e : ∀ x y : BitVec 10, (y ++ x).extractLsb' 1 4 = (x.extractLsb' 0 5).extractLsb' 1 4 ∧ (y ++ x).extractLsb' 6 4 = (x.extractLsb' 5 5).extractLsb' 1 4 ∧
      (y ++ x).extractLsb' 11 4 = (y.extractLsb' 0 5).extractLsb' 1 4 ∧ (y ++ x).extractLsb' 16 4 = (y.extractLsb' 5 5).extractLsb' 1 4 := by
    intro x y
    refine ⟨?_, ?_, ?_, ?_⟩ <;> by_bits
  have n : ∀ {i : Exp 10} {x : BitVec 10}, i.eval σ = ~~~x → (i.eval σ).extractLsb' 1 4 = ~~~(x.extractLsb' 0 5).extractLsb' 1 4 ∧
      (i.eval σ).extractLsb' 6 4 = ~~~(x.extractLsb' 5 5).extractLsb' 1 4 := by
    intro i x hx
    rw [hx]
    constructor <;> by_bits
  have q : ∀ w : Word, (w.extractLsb' 15 10).extractLsb' 0 5 = rs1 w ∧ (w.extractLsb' 15 10).extractLsb' 5 5 = rs2 w := by
    intro w
    constructor <;> simp only [rs1, rs2] <;> by_bits
  have r : regsOf.eval σ = _ := m.high
  simp only [BankReads', List.forall_mem_cons, Exp.eval_part, r, n m.low₀, n m.low₁, e, q] at b
  simpa [Port] using b

end Graphiti.AtomicActions.Rv32.Dual.Quick

#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.look_reg
