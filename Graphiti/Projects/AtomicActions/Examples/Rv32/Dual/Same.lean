/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Fast
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Compute

/-!
# The new equations imply the old ones

`implies_old`: in every cycle, the lines of `Fast.lean` imply those of `Netlist.lean`.  Only the lines that changed need a proof, and
each one is a small fact about one cycle.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Fast

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool}

set_option maxRecDepth 100000

open Lean.Parser.Tactic in
/-- Finds the lines that stay (`kept`) or that changed (`changed`), and leaves the others out. -/
macro "sift" "[" ls:simpLemma,* "]" loc:(location)? : tactic => `(tactic|
  simp +decide only [$ls,*, old, Line.without, List.filter_append, List.filter_cons, List.filter_nil, ite_true, ite_false, List.append_nil, List.nil_append,
    List.cons_append, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true] $[$loc]?)

open Lean.Parser.Tactic in
/-- What the lines say about their nets. -/
macro "read" "[" ls:simpLemma,* "]" loc:(location)? : tactic => `(tactic|
  simp only [$ls,*, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
    ↓Line.at_wire_bit, ↓Line.at_reg_bit, ↓Line.at_load_bit, Line.at_wire, Line.at_reg, Line.at_load,
    Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_xor, Exp.on_mux, Exp.on_part, Exp.on_eq, Exp.on_all, Exp.on_any, Exp.on_num, Exp.on_lit] $[$loc]?)

/-! ## Fetch -/

theorem tag_split : ∀ x : BitVec 6, x = BitVec.allOnes 6 ↔ x.extractLsb' 0 4 = BitVec.allOnes 4 ∧ x.extractLsb' 4 2 = BitVec.allOnes 2 := by decide

theorem front_same (h : ∀ l ∈ old front, l.At σ σ') (e : ∀ l ∈ execute, l.At σ σ') (c : ∀ l ∈ control, l.At σ σ') (a : ∀ l ∈ after, l.At σ σ')
    (r : ∀ l ∈ request, l.At σ σ') (n : ∀ l ∈ next, l.At σ σ') : ∀ l ∈ front, l.At σ σ' := by
  have w := h
  sift [front, Predict.look] at w
  refine Line.of_without h ?_
  sift [front, Predict.look]
  read [execute] at e
  read [control, life] at c
  read [after] at a
  read [request] at r
  read [next] at n
  read [load'] at w
  read [load']
  replace e := e.2
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · clear e c a n; grind
  · clear e c a n; grind
  · clear e c a n; grind
  · obtain ⟨-, -, -, -, -, -, h₀, h₁, j₀, j₁, -, -, -, -, -, t, -⟩ := w
    simp only [n, t, h₀, h₁, j₀, j₁, isAt, mux8, mux4, Exp.on_all, tag_split, Exp.eval_mux, Exp.on_and, Exp.on_not, Exp.eval_xor, Exp.eval_part]
    clear e c a h r n t h₀ h₁ j₀ j₁
    cases goal.on σ <;> simp
    grind
  · simp only [a, c, e.2.2.2.1]; clear a c e w r n h; grind

/-! ## The queue -/

/-- The old equations for the places of the queue. -/
theorem places_same (b : both.on σ = ((full.eval σ).getLsbD 1 && (queue 1 .joins).on σ)) (s : ∀ l ∈ shape, l.At σ σ')
    (p : ∀ l ∈ places, l.At σ σ') : ∀ i < 4, ∀ f, ∀ l ∈ (slotLines i f).take 1, l.At σ σ' := by
  have all : ∀ f, f ∈ Fld.all := fun f => by cases f <;> simp [Fld.all]
  read [shape] at s
  simp only [places, List.forall_mem_append, List.forall_mem_map, all, true_implies] at p
  intro i hi f
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  all_goals
    simp only [slotLines, List.take_succ_cons, List.take_zero, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    simp only [Line.At, lowPlace, highPlace] at p ⊢
    simp +decide only [p, ite_true, ite_false]
    simp only [mux8, mux4, rest, firstFree, Exp.eval_mux, s, b, Exp.on_and, Exp.on_not, Exp.on_mux, Exp.on_part, Exp.eval_and, Exp.eval_not, Exp.eval_cat, Exp.eval_part, Exp.eval_num]
    clear p s b all
    generalize (queue 1 .joins).on σ = j, full.eval σ = v
    grind

theorem held_same (h : ∀ l ∈ old held, l.At σ σ') (s : ∀ l ∈ shape, l.At σ σ') (p : ∀ l ∈ places, l.At σ σ') : ∀ l ∈ held, l.At σ σ' := by
  have b := Line.stays (l := both ::= full.bit 1 &&& queue 1 .joins) h (by simp [held]) (by decide +kernel)
  read [and_self] at b
  have q : ∀ l ∈ [0, 1, 2, 3].flatMap fun i => Fld.all.flatMap fun f => (slotLines i f).take 1, l.At σ σ' := by
    have := places_same b s p
    simp only [List.mem_flatMap]
    grind
  refine Line.of_without h ?_
  sift [held, slotLines, Fld.all, List.take_succ_cons, List.take_zero, show List.range 4 = [0, 1, 2, 3] from rfl] at q ⊢
  assumption

/-! ## Operands -/

theorem compare_same {z : Nat} {v : Exp 1} {a b : Exp 5} (h : ∀ l ∈ compare z v a b, l.At σ σ') :
    (same z).on σ = (v.on σ && decide (a.eval σ = b.eval σ)) := by
  have s : ∀ x y : BitVec 5, x = y ↔ x.extractLsb' 3 2 = y.extractLsb' 3 2 ∧ x.extractLsb' 1 2 = y.extractLsb' 1 2 ∧ x.getLsbD 0 = y.getLsbD 0 := by decide
  read [compare, Exp.bit_inj] at h
  simp [h, s]
  grind
/-- The old equation for `file`. -/
def given (n : Nat) (r : Exp 5) : Exp 32 :=
  let put₁ := putW1 &&& putR1.eq r
  mux4 (put₁ ||| putW0 &&& putR0.eq r) put₁ (bankA n ^^^ bankB n) (bankA n ^^^ bankB n) put0 putD1

/-- The old equations for the choice of an operand. -/
theorem operand_same {n : Nat} {r : Exp 5} {use minus : Exp 1} {x : Exp 32} {f : Exp 32} (h : ∀ l ∈ operand n r use minus f, l.At σ σ')
    
    (hf : f.eval σ = (read n).eval σ ∨ f.eval σ = (given n r).eval σ) : ∀ l ∈ (Dual.operand n r use x minus).take 9, l.At σ σ' := by
  simp only [operand, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨a, b⟩, c⟩, d⟩, p⟩, q⟩, h⟩ := h
  replace a := compare_same a
  replace b := compare_same b
  replace c := compare_same c
  replace d := compare_same d
  replace p := compare_same p
  replace q := compare_same q
  simp only [Dual.operand, List.take_succ_cons, List.take_zero]
  read [Exp.bit_inj] at h ⊢
  replace hf : f.eval σ = (given n r).eval σ := by
    refine hf.elim (fun e => e.trans ?_) id
    simp only [read, given, put₁, put₀, mux4, Exp.eval_mux, Exp.on_or, Exp.on_and, Exp.on_eq, p, q]
    grind
  simp only [h, hf, given, run₁, run₀, done₁, done₀, a, b, c, d, and_true]
  clear h hf a b c d p q
  grind

theorem operands_same (h : ∀ l ∈ operands, l.At σ σ') (o : ∀ l ∈ old Dual.operands, l.At σ σ') (w : ∀ l ∈ writing, l.At σ σ') :
    ∀ l ∈ Dual.operands, l.At σ σ' := by
  refine Line.of_without o ?_
  simp only [operands, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨a, b⟩, c⟩, d⟩, e⟩ := h
  read [writing] at w
  replace a := operand_same (x := 0) a (.inl rfl)
  replace b := operand_same (x := imm insn0) b (.inl rfl)
  have f := b (file opB0 ::= given opB0 (regsOf.part 5 5)) (by simp [Dual.operand, given])
  replace c := operand_same (x := 0) c (.inr (by
    simp only [Line.at_wire] at f
    simp only [f, given, mux4, w, Exp.eval_mux, Exp.eval_xor]))
  replace d := operand_same (x := 0) d (.inl rfl)
  replace e := operand_same (x := imm insn1) e (.inl rfl)
  simp only [Dual.operand, List.take_succ_cons, List.take_zero, List.forall_mem_cons] at a b c d e
  sift [Dual.operands, Dual.operand]
  simp only [a, b, c, d, e, and_self]

/-! ## From the queue to the execute stage -/

/-- The number to add to the program counter. -/
theorem plus_same (t : ∀ l ∈ targets, l.At σ σ') : plus.eval σ = (offset unitInsn).eval σ := by
  read [targets, load'] at t
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, u₁, u₂, u₃, u₄, u₅, u₆, u₇, -⟩ := t
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  simp only [u₆, offset, Exp.eval_cat, Exp.eval_mux, Exp.eval_rep, Exp.eval_and, Exp.eval_or, Exp.eval_part, Exp.eval_num,
    t₁, t₂, t₃, t₄, t₅, t₆, u₄, u₅, Exp.on_part, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and,
    bit_ite, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  clear t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇
  generalize unitInsn.eval σ = x, (unitOf .guess).on σ = g at *
  cases x.getLsbD 4 <;> cases x.getLsbD 3 <;> cases g <;> simp <;> interval_cases k <;> simp

/-- The number to add if the guess was wrong. -/
theorem plusE_same (t : ∀ l ∈ targets, l.At σ σ') : plusE.eval σ = (mux (unitOf .guess) 1 ((offset unitInsn).part 2 30)).eval σ := by
  read [targets, load'] at t
  obtain ⟨t₁, t₂, t₃, t₄, t₅, t₆, t₇, t₈, t₉, u₁, u₂, u₃, u₄, u₅, u₆, u₇, -⟩ := t
  refine BitVec.eq_of_getLsbD_eq fun k hk => ?_
  simp only [u₇, offset, Exp.eval_cat, Exp.eval_mux, Exp.eval_rep, Exp.eval_and, Exp.eval_or, Exp.eval_part, Exp.eval_num, Exp.eval_bit (c := unitOf .guess),
    t₇, t₈, t₉, u₁, u₂, u₃, u₄, u₅, Exp.on_part, Fld.w, BitVec.getLsbD_append, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_ofBool,
    bit_ite, BitVec.getLsbD_extractLsb', BitVec.getLsbD_allOnes, BitVec.getLsbD_zero]
  clear t₁ t₂ t₃ t₄ t₅ t₆ t₇ t₈ t₉ u₁ u₂ u₃ u₄ u₅ u₆ u₇
  generalize unitInsn.eval σ = x, (unitOf .guess).on σ = g at *
  cases x.getLsbD 4 <;> cases x.getLsbD 3 <;> cases g <;> simp <;> grind

theorem issue_same (h : ∀ l ∈ old issue, l.At σ σ') (c : ∀ l ∈ control, l.At σ σ') (m : leave.on σ → moves.on σ)
    (t : ∀ l ∈ targets, l.At σ σ') : ∀ l ∈ issue, l.At σ σ' := by
  have p := plus_same t
  have e := plusE_same t
  have t₁ := t (load' target (base + plus)) (by simp [targets])
  have t₂ := t (load' elsewhere (base.part 2 30 + plusE)) (by simp [targets])
  have w := h
  sift [issue, Ctl.all] at w
  replace w := w.2.1
  refine Line.of_without h ?_
  sift [issue, Ctl.all, load']
  read [control, life] at c
  simp only [load'] at t₁ t₂
  read [go, Exp.eval_add] at w t₁ t₂ ⊢
  simp only [c, w, t₁, t₂, p, e, and_true]
  clear c w t₁ t₂ p e h t
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> cases h : leave.on σ <;> cases b : bad.on σ <;> simp_all <;> grind

/-! ## From the execute stage to the finish stage -/

/-- The bytes of a load. -/
theorem finish_same (h : ∀ l ∈ old finish, l.At σ σ') (l : ∀ l ∈ [loaded got drespD sizeM (done0.part 0 2), loaded gotDev mrespD sizeM (done0.part 0 2)], l.At σ σ') :
    ∀ l ∈ finish, l.At σ σ' := by
  refine Line.of_without h ?_
  sift [finish, ending, takes]
  have r : ∀ (k : Nat) (a b : Exp 1), (rep k a &&& rep k b).eval σ = (rep k (a &&& b)).eval σ := fun k a b => by
    simp only [Exp.eval_and, Exp.eval_rep, Exp.on_and]
    cases a.on σ <;> cases b.on σ <;> simp
  simpa only [loaded, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, Line.At, Exp.eval_cat, Exp.eval_mux, r] using l

theorem toFinish_same (h : ∀ l ∈ old toFinish, l.At σ σ') (e : ∀ l ∈ execute, l.At σ σ') (c : ∀ l ∈ control, l.At σ σ') (a : ∀ l ∈ after, l.At σ σ')
    (m : leave.on σ → moves.on σ) : ∀ l ∈ toFinish, l.At σ σ' := by
  refine Line.of_without h ?_
  sift [toFinish, moved]
  read [execute] at e
  read [control, life] at c
  read [after] at a
  replace e := e.2
  read [load']
  have b := e.2.2.1
  simp only [a, c, e.2.2.2.2.1, e.2.2.2.2.2.1, e.2.2.2.2.2.2.1]
  clear a c e h
  grind

theorem learn_same (h : ∀ l ∈ old learn, l.At σ σ')  (a : ∀ l ∈ after, l.At σ σ') (e : ∀ l ∈ execute, l.At σ σ') :
    ∀ l ∈ learn, l.At σ σ' := by
  refine Line.of_without h ?_
  sift [learn]
  read [after] at a
  read [execute] at e
  read [load']
  simp only [a, e.2, Bool.or_assoc]

/-! ## All lines -/

/-- **The new equations imply the old ones.** -/
theorem implies_old (h : ∀ l ∈ lines, l.At σ σ') : ∀ l ∈ Dual.lines, l.At σ σ' := by
  simp only [lines, List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨va, le⟩, fi⟩, lo⟩, ex⟩, -⟩, ne⟩, re⟩, fr⟩, ar⟩, sh⟩, pl⟩, he⟩, gr⟩, wr⟩, op⟩, oo⟩, is⟩, ta⟩, co⟩, af⟩, tf⟩, ln⟩ := h
  have ex : ∀ l ∈ execute, l.At σ σ' := Line.of_without ex (by sift [execute, Alu2.lines])
  have m : leave.on σ → moves.on σ := by
    have := ex (leave ::= moves &&& ~~~stay &&& (~~~memory ||| dreqR)) (by simp [execute])
    read [and_self] at this
    grind
  have w : ∀ l ∈ Dual.writing, l.At σ σ' := by
    simp only [writing, List.forall_mem_append, List.forall_mem_cons] at wr
    simpa only [Dual.writing, List.drop_succ_cons, List.drop_zero, List.forall_mem_cons, Line.At, true_and] using And.intro wr.1.1 wr.2
  have t : ∀ l ∈ Predict.tables, l.At σ σ' := by simp [Predict.tables, Line.At]
  simp only [Dual.lines, List.forall_mem_append]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨va, le⟩, finish_same fi lo⟩, ex⟩, t⟩, front_same fr ex co af re ne⟩, ar⟩, held_same he sh pl⟩, gr⟩, w⟩,
    operands_same op oo wr⟩, issue_same is co m ta⟩, toFinish_same tf ex co af m⟩, learn_same ln af ex⟩

end Graphiti.AtomicActions.Rv32.Dual.Fast

#print axioms Graphiti.AtomicActions.Rv32.Dual.Fast.implies_old
