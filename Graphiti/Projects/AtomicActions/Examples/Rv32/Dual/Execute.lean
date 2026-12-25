/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chain
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Values

/-!
# The pair of instructions that is executed

What the nets of the execute stage say about its two instructions, and where the program goes after them.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (funct3)

/-- The address of an instruction. -/
abbrev Item.pc (x : Item) : Word := x.addr ++ 0#2

/-- It uses the unit for addresses. -/
abbrev Item.unit (x : Item) : Bool := withGuess usesUnit x.insn x.guess

/-- The control bits of the pair `x`, `y` in the execute stage. -/
structure Kinds (σ : Nat → Bool) (x y : Item) : Prop where
  ctl₀ : Controls σ (ctlOf 0) x.insn
  ctl₁ : Controls σ (ctlOf 1) y.insn
  rd₀ : runR0.eval σ = Insn.rd x.insn
  rd₁ : runR1.eval σ = Insn.rd y.insn
  late₀ : runLate0.on σ = (ctlOf 0 .late).on σ
  late₁ : runLate1.on σ = (ctlOf 1 .late).on σ
  writes₀ : runW0.on σ = is writes x.insn
  writes₁ : runW1.on σ = (run1.on σ && is writes y.insn)
  memory : memory.on σ = (is isLd x.insn || is isSt x.insn)
  load : load.on σ = is isLd x.insn
  store : store.on σ = is isSt x.insn
  jumpReg : jumpReg.on σ = is isJalr x.insn
  illegal : illegal.on σ = !is isLegal x.insn
  join : run1.on σ → together x.insn x.guess y.insn y.guess

/-- What is known about the jumps.  Only one of the two instructions can jump: the one that uses the unit for addresses. -/
structure Jumps (σ : Nat → Bool) (x y : Item) : Prop where
  second : onSecond.on σ = !x.unit
  isB : isB.on σ = is isBr (if x.unit then x else y).insn
  isJ : isJ.on σ = is isJal (if x.unit then x else y).insn
  upper : upper.on σ = is isAuipc (if x.unit then x else y).insn
  guess : guess.on σ = (if x.unit then x else y).guess
  counts : counts.on σ = if x.unit then !is isJalr x.insn && (is isBr x.insn || is isJal x.insn || x.guess)
    else run1.on σ && (is isBr y.insn || is isJal y.insn)
  wrongJal : wrongJal.on σ = if x.unit then !is isJalr x.insn && if is isJal x.insn then !x.guess else x.guess && !is isBr x.insn
    else run1.on σ && is isJal y.insn && !y.guess
  testL₀ : testL0.on σ = (x.unit && is isBr x.insn && x.insn.getLsbD 14)
  testE₀ : testE0.on σ = (x.unit && is isBr x.insn && !x.insn.getLsbD 14)
  testN₀ : testN0.on σ = (x.unit && is isBr x.insn && (x.insn.getLsbD 12 ^^ x.guess))
  testL₁ : testL1.on σ = (!x.unit && run1.on σ && is isBr y.insn && y.insn.getLsbD 14)
  testE₁ : testE1.on σ = (!x.unit && run1.on σ && is isBr y.insn && !y.insn.getLsbD 14)
  testN₁ : testN1.on σ = (!x.unit && run1.on σ && is isBr y.insn && (y.insn.getLsbD 12 ^^ y.guess))
  target : target.eval σ = (if x.unit then x else y).pc + of offset (if x.unit then x else y).insn
  link4 : link4.eval σ = (if x.unit then x else y).pc + 4#32
  elsewhere : elsewhere.eval σ = (if x.unit then x else y).addr + if (if x.unit then x else y).guess then 1#30
    else (of offset (if x.unit then x else y).insn).extractLsb' 2 30
  guessPc : guessPc.eval σ = (if x.unit then x else y).after

/-- The operands: if the pair does not stay, they are all there. -/
structure Operands (σ : Nat → Bool) (A B : Bank) (x y : Item) : Prop where
  a₀ : Operand σ A B opA0 (rs1 x.insn) true 0#32 false
  b₀ : Operand σ A B opB0 (rs2 x.insn) (is uses₂ x.insn && !is isSt x.insn) (of imm x.insn) ((ctlOf 0 .minus).on σ)
  c₀ : Operand σ A B opC0 (rs2 x.insn) true 0#32 false
  a₁ : Operand σ A B opA1 (rs1 y.insn) true 0#32 false
  b₁ : Operand σ A B opB1 (rs2 y.insn) (is uses₂ y.insn) (of imm y.insn) ((ctlOf 1 .minus).on σ)
  stays : stay.on σ = false → is isLegal x.insn ∧ (is uses₁ x.insn → (wait opA0).on σ = false) ∧
    (is uses₂ x.insn → (wait opB0).on σ = false ∧ (wait opC0).on σ = false) ∧
    (run1.on σ → (is uses₁ y.insn → (wait opA1).on σ = false) ∧ (is uses₂ y.insn → (wait opB1).on σ = false)) ∧
    (wasReg.on σ → x.unit = false ∧ is isSt x.insn = false ∧ (run1.on σ → y.unit = false))

/-- `x` is in the execute stage, and `y` if there is a second instruction. -/
structure Pair (σ : Nat → Bool) (A B : Bank) (x y : Item) : Prop extends Kinds σ x y, Jumps σ x y, Operands σ A B x y

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {G : Groups} {Q : List Item} {x y : Item}

/-! ## What may run together -/

/-- What the flag means. -/
theorem unit_eq {w : Word} {g : Bool} : withGuess usesUnit w g = (is isBr w || is isJal w || is isJalr w || is isAuipc w || g) := by
  simp only [withGuess, usesUnit, is, Exp.on_or, on_bit]

theorem last_eq {w : Word} {g : Bool} : withGuess isLast w g = (is isJalr w || g && !is isBr w && !is isJal w) := by
  simp only [withGuess, isLast, is, Exp.on_or, Exp.on_and, Exp.on_not, on_bit]

/-- The second instruction does not need the first one, and at most one of them uses the unit for addresses. -/
theorem together_eq {w₀ w₁ : Word} {g₀ g₁ : Bool} (h : together w₀ g₀ w₁ g₁) : is isLegal w₁ ∧
    (is writes w₀ → (is uses₁ w₁ → Insn.rd w₀ ≠ rs1 w₁) ∧ (is uses₂ w₁ → Insn.rd w₀ ≠ rs2 w₁)) ∧
    ¬(withGuess usesUnit w₀ g₀ ∧ withGuess usesUnit w₁ g₁) ∧ withGuess isLast w₀ g₀ = false ∧
    is isLd w₁ = false ∧ is isSt w₁ = false ∧ is isJalr w₁ = false ∧ (g₁ → is isBr w₁ ∨ is isJal w₁) := by
  have e : together w₀ g₀ w₁ g₁ = (is isLegal w₁ && !(is writes w₀ && (is uses₁ w₁ && decide (Insn.rd w₀ = rs1 w₁) ||
      is uses₂ w₁ && decide (Insn.rd w₀ = rs2 w₁))) && !(withGuess usesUnit w₀ g₀ && withGuess usesUnit w₁ g₁) &&
      !withGuess isLast w₀ g₀ && !(!w₁.getLsbD 6 && !w₁.getLsbD 4 || withGuess isLast w₁ g₁)) := by
    simp only [together, joinsOn, pairs, isFirst, is, withGuess, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_eq, on_bit, Exp.on_part, Exp.eval_part,
      Exp.eval_lit, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  rw [e] at h
  simp only [unit_eq, last_eq] at *
  have : (w₁.getLsbD 6 || w₁.getLsbD 4) → is isLd w₁ = false ∧ is isSt w₁ = false := by
    flags
    simp only [@op_bits w₁]
    generalize w₁.extractLsb' 2 5 = p
    revert p
    decide
  grind

/-- An instruction is of one kind. -/
theorem kinds {w : Word} : (is isBr w → is isJal w = false ∧ is isJalr w = false ∧ is isLd w = false ∧ is isSt w = false ∧ is isAuipc w = false) ∧
    (is isJal w → is isJalr w = false ∧ is isLd w = false ∧ is isSt w = false ∧ is isAuipc w = false) ∧
    (is isJalr w → is isLd w = false ∧ is isSt w = false ∧ is isAuipc w = false) := by
  flags
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> simp at h <;> simp [h]

/-! ## Where the program goes -/

theorem add_words {p q : BitVec 30} : (p ++ 0#2) + (q ++ 0#2) = (p + q) ++ 0#2 := by
  apply BitVec.eq_of_toNat_eq
  have := p.isLt
  have := q.isLt
  simp only [BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
  omega

theorem low {w : Word} : (immJ w).getLsbD 0 = false ∧ (immJ w).getLsbD 1 = w.getLsbD 21 ∧ (immB w).getLsbD 0 = false ∧
    (immB w).getLsbD 1 = w.getLsbD 8 := by
  simp only [immJ, immB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_zero]
  simp

/-- A legal jump goes to a multiple of 4. -/
theorem offset_even {w : Word} (legal : is isLegal w) (h : is isJal w ∨ is isBr w) :
    of offset w = (of offset w).extractLsb' 2 30 ++ 0#2 := by
  have : (of offset w).getLsbD 0 = false ∧ (of offset w).getLsbD 1 = false := by
    rw [offset_eq]
    have : is isJal w ∧ w.getLsbD 21 = false ∨ is isBr w ∧ w.getLsbD 8 = false := by
      flags
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at legal h
      rcases h with h | h <;> simp [h] at legal ⊢ <;> simp [legal]
    flags
    simp only [@op_bits w] at *
    simp only [decide_eq_true_eq] at this
    rcases this with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp [h, low, h', -BitVec.getLsbD_eq_getElem]
  generalize of offset w = x at *
  by_bits

/-- Where the program goes after `x`. -/
def Item.goes (x : Item) (a b : Word) : BitVec 30 :=
  x.addr + if is isJal x.insn || is isBr x.insn && execBranch (branchOp (funct3 x.insn)) a b then (of offset x.insn).extractLsb' 2 30
    else 1#30

theorem goes_eq {a b : Word} (legal : is isLegal x.insn) (h : is isJalr x.insn = false) : Insn.next x.insn x.pc a b = x.goes a b ++ 0#2 := by
  simp only [Insn.next, Item.goes, h]
  split
  · rename_i h
    rw [offset_even legal (by grind), add_words]
    congr 2
    by_bits
  · exact add_words (q := 1#30)

/-! ## What the pair reads -/

/-- The second operand of `y`, not inverted. -/
def second' (σ : Nat → Bool) : Word := inv ((ctlOf 1 .minus).on σ) ((value opB1).eval σ)

theorem inv_inv {m : Bool} {w : Word} : inv m (inv m w) = w := by cases m <;> simp [inv]

/-- The operands are the registers after the finish stage. -/
structure Reads (σ : Nat → Bool) (Y : BitVec 5 → Word) (x y : Item) : Prop where
  a₀ : is uses₁ x.insn → (value opA0).eval σ = Y (rs1 x.insn)
  b₀ : is uses₂ x.insn → (value opC0).eval σ = Y (rs2 x.insn)
  arg₀ : (value opB0).eval σ = inv ((ctlOf 0 .minus).on σ) (Insn.arg x.insn ((value opC0).eval σ))
  a₁ : run1.on σ → is uses₁ y.insn → (value opA1).eval σ = Y (rs1 y.insn)
  b₁ : run1.on σ → is uses₂ y.insn → second' σ = Y (rs2 y.insn)
  arg₁ : run1.on σ → (value opB1).eval σ = inv ((ctlOf 1 .minus).on σ) (Insn.arg y.insn (second' σ))

theorem reads (p : Pair σ A B x y) (h : stay.on σ = false) {d : Word} (hd : Gives σ d) : Reads σ (after σ A B d) x y := by
  obtain ⟨legal, s₁, s₂, s₃, -⟩ := p.stays h
  have none : ∀ {n r u v m}, Operand σ A B n r u v m → u = false → (wait n).on σ = false := by
    intro n r u v m o hu
    by_contra hw
    have := (o.later (by simpa using hw)).1
    simp [hu] at this
  constructor
  · exact fun hu => by simpa [inv] using p.a₀.now (s₁ hu) d hd
  · exact fun hu => by simpa [inv] using p.c₀.now (s₂ hu).2 d hd
  · by_cases hu : is uses₂ x.insn && !is isSt x.insn
    · have := p.b₀.now (s₂ (by grind)).1 d hd
      have hc := p.c₀.now (s₂ (by grind)).2 d hd
      simp_all [inv, Insn.arg]
    · rw [Bool.not_eq_true] at hu
      have := p.b₀.now (none p.b₀ hu) d hd
      simp only [this, Insn.arg, hu, Bool.false_eq_true, ite_false]
  · exact fun hr hu => by simpa [inv] using p.a₁.now ((s₃ hr).1 hu) d hd
  · exact fun hr hu => by rw [second', p.b₁.now ((s₃ hr).2 hu) d hd, inv_inv, hu]; rfl
  · intro hr
    obtain ⟨-, -, -, -, -, st, -⟩ := together_eq (p.join hr)
    rw [second']
    by_cases hu : is uses₂ y.insn
    · simp [Insn.arg, hu, st, inv_inv]
    · have := p.b₁.now (none p.b₁ (by simpa using hu)) d hd
      simp_all [Insn.arg]

/-- The units compute from these operands. -/
theorem units (h : ∀ l ∈ execute, l.At σ σ') {Y} (r : Reads σ Y x y) :
    Unit' σ alu0 (ctlOf 0) ((value opA0).eval σ) (Insn.arg x.insn ((value opC0).eval σ)) (linkWord.eval σ) ∧
    (run1.on σ → Unit' σ alu1 (ctlOf 1) ((value opA1).eval σ) (Insn.arg y.insn (second' σ)) (linkWord.eval σ)) ∧
    linkWord.eval σ = if upper.on σ then target.eval σ else link4.eval σ := by
  simp only [execute, List.forall_mem_append, List.forall_mem_cons, Line.at_wire] at h
  obtain ⟨⟨⟨hl, -⟩, h₀⟩, h₁⟩ := h.1
  exact ⟨unit h₀ r.arg₀, fun hr => unit h₁ (r.arg₁ hr), hl⟩

/-! ## Does the program go where the circuit guessed? -/

/-- `x` jumps, if it is a branch. -/
def Item.takes (x : Item) (a b : Word) : Bool := execBranch (branchOp (funct3 x.insn)) a b

/-- The nets that say what was wrong. -/
theorem wrongs (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) {Y} (r : Reads σ Y x y) (legal : is isLegal x.insn) :
    off0.on σ = (is isBr x.insn && (x.takes ((value opA0).eval σ) ((value opC0).eval σ) ^^ x.guess)) ∧
    off1.on σ = (!x.unit && run1.on σ && is isBr y.insn && (y.takes ((value opA1).eval σ) (second' σ) ^^ y.guess)) ∧
    badTarget.on σ = (counts.on σ && guess.on σ && !decide ((target.eval σ).extractLsb' 2 30 = guessPc.eval σ) && (isB.on σ || isJ.on σ)) ∧
    wrong.on σ = (off0.on σ || off1.on σ || wrongJal.on σ || badTarget.on σ) ∧
    wrongFirst.on σ = (off0.on σ || (wrongJal.on σ || badTarget.on σ) && !onSecond.on σ) ∧
    jumped.on σ = (isJ.on σ || isB.on σ && (off0.on σ ^^ off1.on σ ^^ guess.on σ)) := by
  obtain ⟨u₀, u₁, -⟩ := units h r
  simp only [execute, List.forall_mem_append, List.forall_mem_cons, Line.at_wire_bit, Exp.on_or, Exp.on_and, Exp.on_not, Exp.on_xor, Exp.on_eq,
    Exp.eval_part] at h
  obtain ⟨-, o₀, o₁, hb, hw, hf, hj, -⟩ := h
  refine ⟨?_, ?_, hb, hw, hf, hj⟩
  · rw [o₀, p.testL₀, p.testE₀, p.testN₀]
    by_cases br : is isBr x.insn
    · have := branch u₀ p.ctl₀ legal br
      simp only [Item.takes, br, unit_eq, ← this]
      grind
    · simp [br]
  · rw [o₁, p.testL₁, p.testE₁, p.testN₁]
    by_cases hr : run1.on σ
    · by_cases br : is isBr y.insn
      · have := branch (u₁ hr) p.ctl₁ (together_eq (p.join hr)).1 br
        simp only [Item.takes, br, hr, ← this]
        grind
      · simp [br]
    · simp [hr]

/-- **The end of the pair**, if the first instruction is not an indirect jump.  `N` is where the program is after the instructions
that count. -/
theorem decides (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) {Y} (r : Reads σ Y x y) (legal : is isLegal x.insn)
    (direct : is isJalr x.insn = false) :
    let a := (value opA0).eval σ; let b := (value opC0).eval σ; let a' := (value opA1).eval σ; let b' := second' σ
    let N := if run1.on σ ∧ wrongFirst.on σ = false then y.goes a' b' else x.goes a b
    (wrongFirst.on σ → wrong.on σ) ∧ (wrongFirst.on σ = false → x.goes a b = x.next) ∧
    (wrong.on σ = false → N = if run1.on σ then y.next else x.next) ∧
    (wrong.on σ → N = if badTarget.on σ ∧ jumped.on σ then (target.eval σ).extractLsb' 2 30 else elsewhere.eval σ) ∧
    (badTarget.on σ → wrong.on σ) := by
  intro a b a' b' N
  obtain ⟨o₀, o₁, hb, hw, hf, hj⟩ := wrongs h p r legal
  have ht : (target.eval σ).extractLsb' 2 30 = (if x.unit then x else y).addr + (of offset (if x.unit then x else y).insn).extractLsb' 2 30 := by
    rw [p.target]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.zero_mod, Nat.or_zero]
    omega
  rw [ht] at hb ⊢
  have kx := kinds (w := x.insn)
  have ky := kinds (w := y.insn)
  have ux := unit_eq (w := x.insn) (g := x.guess)
  have uy := unit_eq (w := y.insn) (g := y.guess)
  have t₀ : execBranch (branchOp (funct3 x.insn)) a b = x.takes a b := rfl
  have t₁ : execBranch (branchOp (funct3 y.insn)) a' b' = y.takes a' b' := rfl
  have joins := fun hr => together_eq (p.join hr)
  have c := p.counts
  have wj := p.wrongJal
  have el := p.elsewhere
  simp only [p.guess, p.guessPc, p.isB, p.isJ, p.second] at hb hf hj
  simp only [N, Item.goes, Item.next, direct, t₀, t₁, el] at *
  clear p r h N el ht legal t₀ t₁
  have joins := fun hr => (⟨(joins hr).2.2.1, (joins hr).2.2.2.2.2.2.2⟩ : _ ∧ _)
  cases hu : x.unit <;>
    simp only [hu, Bool.false_eq_true, ite_true, ite_false, Bool.not_false, Bool.not_true, Bool.true_and, Bool.false_and, Bool.and_true,
      Bool.and_false, Bool.or_false, false_and, true_and, not_false_iff] at hw hb hf hj o₁ o₀ c wj ux joins ⊢ <;>
    clear hu direct
  · -- only the second one uses the unit
    obtain ⟨⟨⟨h₁, h₂⟩, -⟩, h₃⟩ : ((is isBr x.insn = false ∧ is isJal x.insn = false) ∧ is isAuipc x.insn = false) ∧ x.guess = false := by
      simpa using ux.symm
    simp only [h₁, h₂, h₃, Bool.false_and, Bool.false_or, Bool.or_false, Bool.false_eq_true, ite_false] at *
    clear h₁ h₂ h₃ kx ux uy
    generalize y.takes _ _ = t, is isBr y.insn = b, is isJal y.insn = j, y.guess = g, (of offset y.insn).extractLsb' 2 30 = o, run1.on σ = r at *
    generalize y.addr = p, y.after = f at *
    simp only [hw, hf, hj, o₀, o₁, hb, c, wj]
    clear hw hf hj o₀ o₁ hb c wj
    cases b <;> cases j <;> cases g <;> cases r <;> cases t <;> simp at ky joins ⊢ <;> grind
  · have : run1.on σ → is isBr y.insn = false ∧ is isJal y.insn = false ∧ y.guess = false := by grind
    clear joins ky uy ux
    generalize x.takes _ _ = t, is isBr x.insn = b, is isJal x.insn = j, x.guess = g, (of offset x.insn).extractLsb' 2 30 = o, run1.on σ = r at *
    generalize x.addr = p, x.after = f at *
    simp only [hw, hf, hj, o₀, o₁, hb, c, wj]
    clear hw hf hj o₀ o₁ hb c wj
    cases b <;> cases j <;> cases g <;> cases r <;> cases t <;> simp at kx this ⊢ <;> grind

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.decides
