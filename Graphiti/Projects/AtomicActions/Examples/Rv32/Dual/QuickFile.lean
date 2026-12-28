/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMoves
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Commit

/-!
# The 200 MHz processor: its registers

Two banks, each in two halves; the parity of the low bits of a number chooses.  A bank takes one word in a cycle, so one of two
results can have to wait for a cycle.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' σ'' : Nat → Bool}

set_option maxRecDepth 100000

theorem is_part {w k n m : Nat} {a : Exp w} : ((a.part k n).is m).on σ = decide ((a.eval σ).extractLsb' k n = BitVec.ofNat n m) := by
  simp only [Exp.is, Exp.on_eq, Exp.eval_part, Exp.eval_lit]
  congr

/-- One half of the two banks. -/
abbrev Half := Bool → BitVec 4 → BitVec 16

/-- The bank of a register. -/
def side (r : BitVec 5) : Bool := r.getLsbD 0 ^^ r.getLsbD 1 ^^ r.getLsbD 2 ^^ r.getLsbD 3

theorem parity_on {r : Exp 5} : (parity r).on σ = side (r.eval σ) := by simp [parity, side]

theorem same_reg : ∀ r s : BitVec 5, r = s ↔ side r = side s ∧ r.extractLsb' 1 4 = s.extractLsb' 1 4 := by decide

/-- What the first instruction of the finish stage gives at the end of this cycle. -/
def first' (σ : Nat → Bool) : Word := if loads.on σ then answer' σ (drespD.eval σ) else (ended end0).eval σ

/-- The registers after the finish stage, if there were `Y` before it and its first instruction gives `d`. -/
def after' (σ : Nat → Bool) (Y : BitVec 5 → Word) (d : Word) (r : BitVec 5) : Word :=
  if doneW1.on σ ∧ doneR1.eval σ = r then (ended end1).eval σ else if doneW0.on σ ∧ doneR0.eval σ = r then d else Y r

/-- **The register `r`**, with the halves `H` and `L` of the banks: it may wait, or it is just being written. -/
def reg' (σ : Nat → Bool) (H L : Half) (r : BitVec 5) : Word :=
  if lp.on σ ∧ lateW.eval σ = r then pn.eval σ
  else if (we (Bk (side r).toNat)).on σ ∧ (wa (Bk (side r).toNat)).eval σ = r.extractLsb' 1 4 then (wd (Bk (side r).toNat)).eval σ
  else H (side r) (r.extractLsb' 1 4) ++ L (side r) (~~~r.extractLsb' 1 4)

/-- What the banks hold in the next cycle. -/
def HighStep (σ : Nat → Bool) (H H' : Half) : Prop := ∀ b a, H' b a =
  if (we (Bk b.toNat)).on σ ∧ a = (wa (Bk b.toNat)).eval σ then ((wd (Bk b.toNat)).eval σ).extractLsb' 16 16 else H b a
def LowStep (σ : Nat → Bool) (L L' : Half) : Prop := ∀ b a, L' b a =
  if (we (Bk b.toNat)).on σ ∧ a = (waN (Bk b.toNat)).eval σ then ((wd (Bk b.toNat)).eval σ).extractLsb' 0 16 else L b a

/-- The control bits of the banks. -/
structure Store (σ : Nat → Bool) : Prop where
  low : ∀ b : Bool, (we (Bk b.toNat)).on σ → (waN (Bk b.toNat)).eval σ = ~~~(wa (Bk b.toNat)).eval σ ∧ (vsN (Bk b.toNat)).eval σ = ~~~(vs (Bk b.toNat)).eval σ
  late : lp.on σ → pb.on σ = side (lateW.eval σ)
  side₀ : doneW0.on σ → bD0.on σ = side (doneR0.eval σ)
  side₁ : doneW1.on σ → bD1.on σ = side (doneR1.eval σ)
  short : doneW0.on σ → shortM.on σ = (isLoadM.on σ && !(sizeM.eval σ).getLsbD 1)
  same : doneW0.on σ → doneW1.on σ → (sameQ.on σ ↔ doneR0.eval σ = doneR1.eval σ)
  /-- Only one result can wait. -/
  one : moves.on σ → l0'.on σ → l1'.on σ = false
  /-- The same for the pair in the execute stage. -/
  sideR₀ : runW0.on σ → bR0.on σ = side (runR0.eval σ)
  sideR₁ : runW1.on σ → bR1.on σ = side (runR1.eval σ)
  pair : runW0.on σ → runW1.on σ → pairR.on σ = (subR.on σ || !(side (runR0.eval σ) ^^ side (runR1.eval σ)))

/-- What is written. -/
structure Written (σ σ' : Nat → Bool) : Prop where
  d₀ : moves.on σ → putD0.eval σ' = (ended end0).eval σ
  d₁ : moves.on σ → putD1.eval σ' = (ended end1).eval σ
  load : moves.on σ → putLoad.eval σ' = drespD.eval σ
  waits : pd.eval σ' = pn.eval σ
  signs : kg1.on σ' = (loads.on σ && decide ((sizeM.eval σ).extractLsb' 0 2 = 0#2)) ∧ kg2.on σ' = subD.on σ ∧
    signedR.on σ' = (loads.on σ && !(sizeM.eval σ).getLsbD 2 && !((sizeM.eval σ).getLsbD 0 && decide ((done0.eval σ).extractLsb' 0 2 = 3#2)))

theorem written (h : ∀ l ∈ lines, l.At σ σ') : Written σ σ' := by
  have p := parts h
  have a := p.2.2.2.2.2.2.2.2.1
  have b := p.2.2.2.2.2.2.2.2.2.1
  keep w : Fast.writing [Fast.writing, Dual.writing, List.drop] without [4910, 0, 5006, 5038, 4876, 4908] from h
  read [regFile, waits2, Exp.eval_part, ↓is_part] at a
  read [Quick.loads', Exp.eval_part] at b
  constructor <;> simp +contextual [a, b, w]

theorem sign₈ {s : Bool} {y : BitVec 8} : (y.cons s).signExtend 32 = (if s then 65535#16 else 0#16) ++ ((if s then 255#8 else 0#8) ++ y) := by
  revert s y
  decide +kernel

theorem sign₁₆ {s : Bool} {y : BitVec 16} : (y.cons s).signExtend 32 = (if s then 65535#16 else 0#16) ++ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_signExtend, BitVec.getLsbD_cons, BitVec.msb_cons]
  cases s <;> interval_cases i <;> simp

theorem lanes₂ {a b : BitVec 8} : (a ++ b).extractLsb' 0 8 = b ∧ (a ++ b).extractLsb' 8 8 = a := ⟨by by_bits, by by_bits⟩

theorem taken_bits {x : Word} {k n : Nat} : (x >>> k).setWidth n = x.extractLsb' k n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb']

theorem glued {x : Word} : x.setWidth 8 = x.extractLsb' 0 8 ∧ x.setWidth 16 = x.extractLsb' 0 16 ∧
    x.extractLsb' 8 8 ++ x.extractLsb' 0 8 = x.extractLsb' 0 16 ∧ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 = x.extractLsb' 8 16 ∧
    x.extractLsb' 24 8 ++ x.extractLsb' 16 8 = x.extractLsb' 16 16 ∧ 0#8 ++ x.extractLsb' 24 8 = x.extractLsb' 24 16 ∧
    x.extractLsb' 16 16 ++ x.extractLsb' 0 16 = x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_zero] <;> grind

theorem nested {x : Word} {k : Nat} : (x.extractLsb' k 16).extractLsb' 0 8 = x.extractLsb' k 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb']
  grind

theorem halves {x : Word} {k : Nat} : (x.extractLsb' k 16).extractLsb' 8 8 ++ x.extractLsb' k 8 = x.extractLsb' k 16 := by
  rw [← nested]
  generalize x.extractLsb' k 16 = y
  by_bits

/-- **The loaded word, one cycle later**: raw, but for the sign and the place of its low half. -/
theorem loaded_eq (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (hm : moves.on σ) (hl : loads.on σ)
    (size : sizeM.eval σ = 0#3 ∨ sizeM.eval σ = 1#3 ∨ sizeM.eval σ = 2#3 ∨ sizeM.eval σ = 4#3 ∨ sizeM.eval σ = 5#3)
    (short : subD.on σ = !(sizeM.eval σ).getLsbD 1) :
    (if kg2.on σ' then (if signOf.on σ' then BitVec.allOnes 16 else 0#16) else (putLoad.eval σ').extractLsb' 16 16) ++
      ((if kg1.on σ' then (if signOf.on σ' then BitVec.allOnes 8 else 0#8) else (al.eval σ').extractLsb' 8 8) ++ (al.eval σ').extractLsb' 0 8) =
      answer' σ (drespD.eval σ) := by
  have w := written h
  have b := (parts h).2.2.2.2.2.2.2.2.2.1
  have b' := (parts h').2.2.2.2.2.2.2.2.2.1
  read [Quick.loads', Exp.mux4] at b b'
  simp only [Exp.eval_part, Exp.eval_mux, Exp.eval_cat, Exp.eval_num, Exp.eval_bit, Exp.on_part, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_xor] at b b'
  obtain ⟨-, b₁, b₂, b₃, -, -⟩ := b
  obtain ⟨-, -, -, -, b₄, b₅⟩ := b'
  obtain ⟨s₁, s₂, a₁⟩ := w.signs
  rw [s₁, s₂, b₄, b₅, a₁, b₁, b₂, b₃, short]
  simp only [answer', Pend.value, hl, hm, ite_true, Bool.true_and]
  clear * - size
  generalize sizeM.eval σ = f, (done0.eval σ).extractLsb' 0 2 = o, drespD.eval σ = x at *
  have ho : o = 0#2 ∨ o = 1#2 ∨ o = 2#2 ∨ o = 3#2 := by revert o; decide
  rcases size with rfl | rfl | rfl | rfl | rfl <;> rcases ho with rfl | rfl | rfl | rfl <;> simp [shift, sign₈, sign₁₆, taken_bits, glued, nested, halves]

/-! ## The file in a cycle -/

/-- Which result waits, and what each bank writes next. -/
structure Turns (σ σ' : Nat → Bool) : Prop where
  first : l0'.on σ = (doneW0.on σ && (subD.on σ || lp.on σ && !(bD0.on σ ^^ pb.on σ)) && !sameR.on σ)
  second : l1'.on σ = (doneW1.on σ && lp.on σ && !(bD1.on σ ^^ pb.on σ) || doneW1.on σ && doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ bD1.on σ) && !sameR.on σ)
  same : sameR.on σ = (doneW1.on σ && sameQ.on σ)
  waits : lp.on σ' = (moves.on σ && (l0'.on σ || l1'.on σ))
  number : lateW.eval σ' = if l0'.on σ then doneR0.eval σ else doneR1.eval σ
  bank : pb.on σ' = if l0'.on σ then bD0.on σ else bD1.on σ
  /-- A result that waited goes first, then the first result, then the second. -/
  we : ∀ b : Bool, (we (Bk b.toNat)).on σ' = (lp.on σ && !(pb.on σ ^^ b) ||
    moves.on σ && (doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ b) || doneW1.on σ && !(bD1.on σ ^^ b)))
  wa : ∀ b : Bool, (wa (Bk b.toNat)).eval σ' = if lp.on σ && !(pb.on σ ^^ b) then (lateW.eval σ).extractLsb' 1 4
    else if doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ b) then (doneR0.eval σ).extractLsb' 1 4 else (doneR1.eval σ).extractLsb' 1 4
  vs : ∀ b : Bool, (vs (Bk b.toNat)).eval σ' = if lp.on σ && !(pb.on σ ^^ b) then 3#2
    else if doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ b) && !sameR.on σ then 0#1 ++ loads.eval σ else 2#2
  low : ∀ b : Bool, (waN (Bk b.toNat)).eval σ' = ~~~(Quick.wa (Bk b.toNat)).eval σ' ∧
    (vsN (Bk b.toNat)).eval σ' = ~~~(Quick.vs (Bk b.toNat)).eval σ'

theorem turns (h : ∀ l ∈ lines, l.At σ σ') : Turns σ σ' := by
  have p := (parts h).2.2.2.2.2.2.2.2.1
  have o := (parts h).2.2.2.2.2.2.1
  have b₀ : ∀ b : Bool, ∀ l ∈ bankLines b.toNat, l.At σ σ' := by
    intro b l hl
    refine p l ?_
    cases b <;> simp [regFile] <;> grind
  have sm : sameR.on σ = (doneW1.on σ && sameQ.on σ) := by
    simp only [operands, List.forall_mem_append, List.forall_mem_cons, Line.at_wire_bit, Exp.on_and] at o
    exact o.2.1
  read [regFile, waits2, Exp.eval_part, Exp.eval_mux] at p
  read [bankLines, Exp.eval_part, Exp.eval_mux, Exp.mux4, Exp.eval_not, Exp.eval_cat, Exp.eval_num] at b₀
  clear h o
  have k : ∀ (b : Bool) (e : Exp 1), (bankOf b.toNat e).on σ = !(e.on σ ^^ b) := by
    intro b e
    cases b <;> simp [bankOf]
  constructor
  case low => simp only [b₀, implies_true, and_self]
  case same => simp only [sm]
  all_goals simp only [p, b₀, k, implies_true]
  all_goals clear p b₀ k
  all_goals grind

/-- Both halves of a bank together, with what is just being written. -/
def bank' (σ : Nat → Bool) (H L : Half) (b : Bool) (a : BitVec 4) : Word :=
  if (we (Bk b.toNat)).on σ ∧ (wa (Bk b.toNat)).eval σ = a then (wd (Bk b.toNat)).eval σ else H b a ++ L b (~~~a)

theorem reg_bank {H L : Half} {r : BitVec 5} : reg' σ H L r =
    if lp.on σ ∧ lateW.eval σ = r then pn.eval σ else bank' σ H L (side r) (r.extractLsb' 1 4) := rfl

theorem bank_step {H L H' L' : Half} (s : Store σ) (hi : HighStep σ H H') (lo : LowStep σ L L') (b : Bool) (a : BitVec 4) :
    H' b a ++ L' b (~~~a) = bank' σ H L b a := by
  rw [hi, lo, bank']
  by_cases w : (we (Bk b.toNat)).on σ = true
  · have e : ∀ x y : BitVec 4, (~~~x = ~~~y) = (y = x) := by decide
    simp only [w, (s.low b w).1, e, true_and, eq_comm (a := a)]
    split
    · by_bits
    · rfl
  · simp [w]

/-- **What a bank writes next.** -/
theorem wd_step (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (t : Turns σ σ') (b : Bool)
    (on : (we (Bk b.toNat)).on σ') (word : doneW0.on σ → loads.on σ → subD.on σ = false → drespD.eval σ = answer' σ (drespD.eval σ)) :
    (wd (Bk b.toNat)).eval σ' = if lp.on σ && !(pb.on σ ^^ b) then pn.eval σ
      else if doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ b) && !sameR.on σ then first' σ else (ended end1).eval σ := by
  have w := written h
  have p := (parts h').2.2.2.2.2.2.2.2.1
  have b₀ : ∀ l ∈ bankLines b.toNat, l.At σ' σ'' := by
    intro l hl
    refine p l ?_
    cases b <;> simp [regFile] <;> grind
  read [bankLines, Exp.mux4] at b₀
  simp only [Exp.eval_cat, Exp.eval_mux, Exp.on_part, Exp.eval_part, (t.low b).2, t.vs] at b₀
  have e : ∀ x : Word, x.extractLsb' 16 16 ++ x.extractLsb' 0 16 = x := fun x => (@glued x).2.2.2.2.2.2
  have on := t.we b ▸ on
  simp only [b₀, w.waits]
  by_cases c : lp.on σ && !(pb.on σ ^^ b)
  · simp [c, e]
  · have m : moves.on σ = true := by grind
    simp only [c, w.d₀ m, w.d₁ m, w.load m]
    by_cases c' : doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ b) && !sameR.on σ
    · cases l : loads.on σ
      · simp [c', l, Exp.eval_bit, e, first']
      · have := word (by grind) l (by grind)
        simp [c', l, Exp.eval_bit, e, first', ← this]
    · simp [c', e]

/-- **The result that waited.** -/
theorem pn_step (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (hm : moves.on σ)
    (ok : l0'.on σ → loads.on σ → (sizeM.eval σ = 0#3 ∨ sizeM.eval σ = 1#3 ∨ sizeM.eval σ = 2#3 ∨ sizeM.eval σ = 4#3 ∨ sizeM.eval σ = 5#3) ∧
      subD.on σ = !(sizeM.eval σ).getLsbD 1) (no : l0'.on σ → loads.on σ = false → subD.on σ = false) :
    pn.eval σ' = if l0'.on σ then first' σ else (ended end1).eval σ := by
  have w := written h
  have a := (parts h).2.2.2.2.2.2.2.2.1
  have a' := (parts h').2.2.2.2.2.2.2.2.1
  read [regFile, waits2] at a a'
  have c₀ : cw0.eval σ' = (if l0'.on σ then if loads.on σ then 2#2 else 1#2 else 3#2) ∧
      cw1.eval σ' = (if l0'.on σ then if loads.on σ && decide ((sizeM.eval σ).extractLsb' 0 2 = 0#2) then 0#2 else if loads.on σ then 2#2 else 1#2 else 3#2) ∧
      cw2.eval σ' = (if l0'.on σ then if subD.on σ then 0#2 else if loads.on σ then 2#2 else 1#2 else 3#2) := by
    simp only [a, Exp.eval_mux, Exp.eval_num, Exp.on_and, ↓is_part, Exp.on_num]
    simp
  have q : pn.eval σ' = (if (cw2.eval σ').getLsbD 1 then if (cw2.eval σ').getLsbD 0 then (putD1.eval σ').extractLsb' 16 16 else (putLoad.eval σ').extractLsb' 16 16
      else if (cw2.eval σ').getLsbD 0 then (putD0.eval σ').extractLsb' 16 16 else if signOf.on σ' then BitVec.allOnes 16 else 0#16) ++
      ((if (cw1.eval σ').getLsbD 1 then if (cw1.eval σ').getLsbD 0 then (putD1.eval σ').extractLsb' 8 8 else (al.eval σ').extractLsb' 8 8
      else if (cw1.eval σ').getLsbD 0 then (putD0.eval σ').extractLsb' 8 8 else if signOf.on σ' then BitVec.allOnes 8 else 0#8) ++
      (if (cw0.eval σ').getLsbD 1 then if (cw0.eval σ').getLsbD 0 then (putD1.eval σ').extractLsb' 0 8 else (al.eval σ').extractLsb' 0 8
      else if (cw0.eval σ').getLsbD 0 then (putD0.eval σ').extractLsb' 0 8 else if signOf.on σ' then BitVec.allOnes 8 else 0#8)) := by
    simp only [a', Exp.mux4, Exp.eval_cat, Exp.eval_mux, Exp.eval_rep, Exp.eval_part, Exp.on_part]
  clear a a'
  rw [q]
  simp only [c₀, w.d₀ hm, w.d₁ hm]
  have e : ∀ x : Word, x.extractLsb' 16 16 ++ (x.extractLsb' 8 8 ++ x.extractLsb' 0 8) = x := by
    intro x
    simp only [(@glued x).2.2.1, (@glued x).2.2.2.2.2.2]
  cases f : l0'.on σ
  · simp [e]
  cases l : loads.on σ
  · simp [no f l, e, first', l]
  · obtain ⟨size, short⟩ := ok f l
    have := loaded_eq h h' hm l size short
    obtain ⟨s₁, s₂, -⟩ := w.signs
    simp only [s₁, s₂, l, Bool.true_and] at this
    simp only [first', l, ite_true, ← this]
    by_cases z : (sizeM.eval σ).extractLsb' 0 2 = 0#2 <;> cases subD.on σ <;> simp [z]

/-- A load has one of the sizes of the instruction set. -/
def Sized (σ : Nat → Bool) : Prop := doneW0.on σ → isLoadM.on σ →
  sizeM.eval σ = 0#3 ∨ sizeM.eval σ = 1#3 ∨ sizeM.eval σ = 2#3 ∨ sizeM.eval σ = 4#3 ∨ sizeM.eval σ = 5#3

/-- **The registers in the next cycle.** -/
theorem file_step {H L H' L' : Half} {Y : BitVec 5 → Word} (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) (z : Sized σ)
    (hi : HighStep σ H H') (lo : LowStep σ L L') (file : ∀ r, reg' σ H L r = Y r) (r : BitVec 5) :
    reg' σ' H' L' r = if moves.on σ then after' σ Y (first' σ) r else Y r := by
  have t := turns h
  have ld := (wires h).loads
  have sub : subD.on σ = (shortM.on σ && !device.on σ) := by
    have a := (parts h).2.2.2.2.2.2.2.2.1
    simp only [regFile, waits2, List.forall_mem_append, List.forall_mem_cons, Line.at_wire_bit, Exp.on_and, Exp.on_not] at a
    exact a.1.1.2.1
  have word : doneW0.on σ → loads.on σ → subD.on σ = false → drespD.eval σ = answer' σ (drespD.eval σ) := by
    intro d l n
    have := s.short d
    have two : (sizeM.eval σ).getLsbD 1 = true := by grind
    simp [answer', Pend.value, two]
  have pn' := fun m => pn_step h h' m (by grind [Sized, s.short, t.first]) (by grind [s.short, t.first])
  have wd' := fun on => wd_step h h' t (side r) on word
  rw [t.we] at wd'
  simp only [after', ← file, reg_bank (σ := σ)]
  rw [reg_bank, bank', bank_step s hi lo, t.we, t.wa, t.waits, t.number]
  have f := t.first
  have g := t.second
  have sm := t.same
  obtain ⟨-, p₀, p₁, p₂, -, q, one, -, -, -⟩ := s
  have e := fun x : BitVec 5 => same_reg x r
  have e' := same_reg (doneR0.eval σ) (doneR1.eval σ)
  rw [e'] at q
  simp only [e, apply_ite side, apply_ite (BitVec.extractLsb' 1 4)]
  clear word sub ld z t h h' hi lo file e e'
  generalize bank' σ H L (side r) (r.extractLsb' 1 4) = M, (wd (Bk (side r).toNat)).eval σ' = D, pn.eval σ' = P', pn.eval σ = P, first' σ = F,
    (ended end1).eval σ = E at *
  cases hm : moves.on σ
  · simp only [hm, Bool.false_and, Bool.or_false, Bool.false_eq_true, false_and, ite_false] at wd' ⊢
    clear f g sm q one pn' p₁ p₂
    generalize side (lateW.eval σ) = b₂, side r = b, pb.on σ = pb, lp.on σ = lp at *
    cases lp <;> cases b₂ <;> cases b <;> cases pb <;> simp at p₀ wd' ⊢ <;> simp [wd']
  · simp only [hm, true_implies] at pn' one
    simp only [hm, Bool.true_and, ite_true] at wd' ⊢
    rw [pn']
    clear pn' hm
    generalize side (doneR0.eval σ) = b₀, side (doneR1.eval σ) = b₁, side (lateW.eval σ) = b₂, side r = b, (doneR0.eval σ).extractLsb' 1 4 = n₀,
      (doneR1.eval σ).extractLsb' 1 4 = n₁, (lateW.eval σ).extractLsb' 1 4 = n₂, r.extractLsb' 1 4 = n at *
    simp only [f, g, sm] at *
    clear f g sm
    generalize l0'.on σ = l₀, l1'.on σ = l₁, doneW0.on σ = w₀, doneW1.on σ = w₁, lp.on σ = lp, sameQ.on σ = sq, subD.on σ = sub, bD0.on σ = d₀,
      bD1.on σ = d₁, pb.on σ = pb at *
    cases w₀ <;> cases w₁ <;> cases lp <;> cases sub <;> simp at * <;> grind

/-- What decides whether the next pair has to wait for the banks. -/
structure Blocks (σ σ' : Nat → Bool) : Prop where
  sub : subD.on σ = (shortM.on σ && !device.on σ)
  subR : Quick.subR.on σ = (load.on σ && !((ctlOf 0 .f3).eval σ).getLsbD 1)
  /-- A pair that would need a bank twice in a row, while a result waits for it. -/
  blk : blk'.on σ = (runW0.on σ && runW1.on σ && pairR.on σ && (doneW0.on σ && (subD.on σ || lp.on σ && !(bD0.on σ ^^ pb.on σ)) && !(bD0.on σ ^^ bR1.on σ) ||
    (doneW1.on σ && lp.on σ && !(bD1.on σ ^^ pb.on σ) || doneW1.on σ && doneW0.on σ && !subD.on σ && !(bD0.on σ ^^ bD1.on σ)) && !(bD1.on σ ^^ bR1.on σ)))
  short : shortM.on σ' = if leave.on σ then Quick.subR.on σ else shortM.on σ
  side₀ : bD0.on σ' = if leave.on σ then bR0.on σ else bD0.on σ
  side₁ : bD1.on σ' = if leave.on σ then bR1.on σ else bD1.on σ
  sideR₀ : bR0.on σ' = if leave.on σ then side (Insn.rd (insn0.eval σ)) else bR0.on σ
  sideR₁ : bR1.on σ' = if leave.on σ then side (Insn.rd (insn1.eval σ)) else bR1.on σ
  pair : pairR.on σ' = if leave.on σ then is isLd (insn0.eval σ) && !(insn0.eval σ).getLsbD 13 || !(side (Insn.rd (insn0.eval σ)) ^^ side (Insn.rd (insn1.eval σ)))
    else pairR.on σ
  same : sameQ.on σ' = if leave.on σ then decide (runR0.eval σ = runR1.eval σ) else sameQ.on σ

theorem blocks (h : ∀ l ∈ lines, l.At σ σ') : Blocks σ σ' := by
  have p := (parts h).2.2.2.2.2.2.2.2.1
  have o := (parts h).2.2.2.2.2.2.1
  have f := @flags_on σ
  have sq : sameQ.on σ' = if leave.on σ then decide (runR0.eval σ = runR1.eval σ) else sameQ.on σ := by
    simp only [operands, List.forall_mem_append, List.forall_mem_cons, Line.at_load_bit, Exp.on_eq] at o
    exact o.2.2.1
  simp only [regFile, waits2, List.forall_mem_append, List.forall_mem_cons, ↓Line.at_wire_bit, ↓Line.at_load_bit, Exp.on_and, Exp.on_or, Exp.on_not,
    Exp.on_xor, Exp.on_mux, Exp.on_part, bankOf, ite_true, Nat.one_ne_zero, ite_false, parity_on, Exp.eval_part, f] at p
  clear h o f
  constructor <;> simp only [p, sq, Insn.rd]
  all_goals clear p sq
  cases runW0.on σ <;> cases runW1.on σ <;> cases pairR.on σ <;> cases bR1.on σ <;> cases bD1.on σ <;> cases bD0.on σ <;> simp

/-- **The control bits of the banks in the next cycle**, if the pair in the execute stage has waited when it had to. -/
theorem store_step (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) : Store σ' := by
  have t := turns h
  have t' := turns h'
  have b := blocks h
  have b' := blocks h'
  have f := finishes' h
  have p := pairs' h
  have e := steps h
  have w := wires h
  have w' := wires h'
  have fun3 : ((ctl insn0 .f3).eval σ).getLsbD 1 = (insn0.eval σ).getLsbD 13 := by
    have : (ctl insn0 .f3).eval σ = (insn0.eval σ).extractLsb' 12 3 := rfl
    simp [this]
  have fun3' : ((ctlOf 0 .f3).eval σ').getLsbD 1 = if leave.on σ then (insn0.eval σ).getLsbD 13 else ((ctlOf 0 .f3).eval σ).getLsbD 1 := by
    rw [p.ctl₀]
    split
    · rw [fun3]
    · rfl
  have st := e.stop
  have ru₀ := e.runW0
  have ru₁ := e.runW1
  have d₀ := e.doneW₀
  have d₁ := e.doneW₁
  have al := w.alive
  have mv := w.moves
  have le := w.leave
  obtain ⟨low, late, s₀, s₁, sh, sa, one, r₀, r₁, pr⟩ := s
  constructor
  case low => simp only [t.low, and_self, implies_true]
  case late => 
    rw [t.waits, t.bank, t.number, t.first, t.second]
    grind
  case side₀ => rw [d₀, b.side₀, f.rd₀]; grind
  case side₁ => rw [d₁, b.side₁, f.rd₁]; grind
  case short => rw [d₀, b.short, f.isLoad, f.size, b.subR]; grind
  case same => rw [d₀, d₁, b.same, f.rd₀, f.rd₁]; grind
  case sideR₀ => rw [ru₀, b.sideR₀, p.rd₀]; grind
  case sideR₁ => rw [ru₁, b.sideR₁, p.rd₁]; grind
  case pair => rw [ru₀, ru₁, b.pair, b'.subR, fun3', p.load, p.rd₀, p.rd₁]; grind [b.subR]
  case one =>
    intro mv'
    have go : leave.on σ → blk'.on σ = false := by
      rw [w'.moves, st] at mv'
      grind
    rw [b.blk] at go
    rw [t'.first, t'.second, b'.sub, b.short, b.side₀, b.side₁, t.waits, t.bank, d₀, d₁, t.first, t.second]
    cases l : leave.on σ
    · simp only [Bool.false_eq_true, ite_false]
      cases moves.on σ <;> simp
      grind
    · simp only [l, ite_true, true_implies] at go ⊢
      have m : moves.on σ = true := by grind
      simp only [m, Bool.true_and]
      clear low late s₀ s₁ sh sa one st mv mv' le al ru₀ ru₁ d₀ d₁ w w' e fun3 fun3' p f b b' t t' h h'
      by_cases w : runW0.on σ = true ∧ runW1.on σ = true
      swap
      · grind
      obtain ⟨w₀, w₁⟩ := w
      have k : pairR.on σ = (subR.on σ || !(bR0.on σ ^^ bR1.on σ)) := by rw [pr w₀ w₁, r₀ w₀, r₁ w₁]
      simp only [w₀, w₁, Bool.true_and, Bool.and_true] at go ⊢
      rw [k] at go
      clear k w₀ w₁ r₀ r₁ pr
      generalize subR.on σ = v₀, bR0.on σ = v₁, bR1.on σ = v₂, bD0.on σ = v₃, bD1.on σ = v₄, pb.on σ = v₅, lp.on σ = v₆, subD.on σ = v₇, doneW0.on σ = v₈,
        doneW1.on σ = v₉, sameR.on σ = v₁₀ at *
      cases v₀ <;> cases v₁ <;> cases v₂ <;> cases v₃ <;> cases v₄ <;> cases v₅ <;> simp at go ⊢ <;> grind

end Graphiti.AtomicActions.Rv32.Dual.Quick

#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.file_step
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.store_step
