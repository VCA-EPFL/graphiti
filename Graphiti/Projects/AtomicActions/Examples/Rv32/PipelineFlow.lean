/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline

/-!
# The instructions in flight

An instruction of the pipeline runs before the older ones have written, so its result must
not depend on what they write.  This is said directly.  `Flow x pc es want` starts with the
registers `x` at address `pc`, and follows the entries `es`.  After each of them the
register that it writes can have **any** value, and the next entry is still what the
instruction at this address leaves to do.  `Ready` is the same for the instructions that
have read their registers, but did not run yet.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

namespace Pipeline

/-! ## One instruction -/

/-- `i` at `pc`, with the registers `x`. -/
abbrev token (x : Regs) (pc i : Word) : Token := ((pc, i), readReg x (rs1 i), readReg x (rs2 i))

theorem rd_eq {i : Word} : rd i =
    if (i.extractLsb' 0 7).extractLsb' 0 6 = 0x23#6 then 0#5 else i.extractLsb' 7 5 := by
  have : (i.extractLsb' 0 7).extractLsb' 0 6 = i.extractLsb' 0 6 := by
    ext
    simp
  rw [this, rd]

theorem Steps.dst {t : Token} {y a} (h : Steps t y a) : a.dst = rd t.1.2 := by
  obtain ⟨⟨pc, i⟩, v₁, v₂⟩ := t
  obtain ⟨dec, hd, -, h⟩ := h
  revert hd
  rw [rd_eq]
  fun_cases decodeRV32I i <;> cases a <;> rintro ⟨⟩ <;>
    simp_all +zetaDelta [act, Act.Leaves, Todo.dst, -BitVec.extractLsb'_extractLsb'_of_le]

theorem Steps.write {x : Regs} {pc i next r v} (h : Steps (token x pc i) (pc, next) (.write r v)) :
    multicycleExecNonMem ⟨⟨pc, x⟩, .exec i⟩ ⟨⟨next, writeReg x r v⟩, .fetch⟩ := by
  obtain ⟨dec, hd, hy, h⟩ := h
  have := execNonMem_eq (st := ⟨pc, x⟩) hd
  refine ⟨i, dec, _, rfl, hd, this.trans ?_, rfl⟩
  grind [Act.Leaves, Act.next, writeReg]

theorem Steps.mem {x : Regs} {pc i next q r} (h : Steps (token x pc i) (pc, next) (.mem q r)) :
    ∃ s, multicycleDbusReq ⟨⟨pc, x⟩, .exec i⟩ q s ∧
      ∀ w, multicycleDbusResp s w ⟨⟨next, writeReg x r.rd (r.value w)⟩, .fetch⟩ := by
  obtain ⟨dec, hd, hy, h⟩ := h
  cases ha : act pc (readReg x (rs1 i)) (readReg x (rs2 i)) dec with
  | write => simp [ha, Act.Leaves] at h
  | mem q' p =>
    obtain ⟨rfl, rfl⟩ : q = q' ∧ _ := by simpa [ha, Act.Leaves] using h
    obtain rfl : next = p.next := by simpa [ha, Act.next] using hy
    exact mem_spec hd ha

theorem Steps.store {t : Token} {y q r} (h : Steps t y (.mem q r)) (hq : q.we = true) :
    r.rd = 0#5 := by
  obtain ⟨dec, hd, -, h⟩ := h
  cases dec <;> simp_all [act, Act.Leaves, memReq]

/-! ## The instructions in flight -/

/-- `x'` is `x`, but for the registers in `m`. -/
def Upto (m : List (BitVec 5)) (x x' : Regs) : Prop := ∀ r, r ∉ m → readReg x' r = readReg x r

theorem Upto.write {m : List (BitVec 5)} {x x' : Regs} {r r' : BitVec 5} {v}
    (h : Upto m (writeReg x r v) x') (hr : r = 0#5 ∨ r = r') : Upto (r' :: m) x x' := by
  intro a ha
  rw [h a (by simp_all)]
  grind [readReg_writeReg_ne, writeReg_zero]

/-- With the registers `x`, the entry `t` leads from `pc` to `next`: it is what the
instruction at `pc` leaves to do, or a dropped instruction. -/
def Leads (kept : List (Word × Word)) (x : Regs) (pc : Word) (t : Todo) (next : Word) : Prop :=
  (next = pc ∧ ∃ v, t = .write 0#5 v) ∨ ∃ i, (pc, i) ∈ kept ∧ Steps (token x pc i) (pc, next) t

def Flow (kept : List (Word × Word)) (x : Regs) (pc : Word) : List Todo → Word → Prop
  | [], want => pc = want
  | t :: es, want => ∃ next, Leads kept x pc t next ∧
      ∀ v, Flow kept (writeReg x t.dst v) next es want

/-- The instructions `d` have read their registers, and what the older ones write, `m`, does
not change that. -/
def Ready (kept : List (Word × Word)) (x : Regs) : List (BitVec 5) → List Token → Prop
  | _, [] => True
  | m, t :: d => t.1 ∈ kept ∧ (∀ x', Upto m x x' → t = token x' t.1.1 t.1.2) ∧
      Ready kept x (m ++ [rd t.1.2]) d

section

variable {kept kept' : List (Word × Word)} {x : Regs} {pc want next : Word} {es : List Todo} {t : Todo}
  {m m' : List (BitVec 5)} {d : List Token} {f : Token}

theorem Leads.mono (h : Leads kept x pc t next) (hk : ∀ y ∈ kept, y ∈ kept') :
    Leads kept' x pc t next := by
  grind [Leads]

theorem Flow.mono (h : Flow kept x pc es want) (hk : ∀ y ∈ kept, y ∈ kept') :
    Flow kept' x pc es want := by
  induction es generalizing x pc with
  | nil => exact h
  | cons t es ih =>
    obtain ⟨next, h₁, h₂⟩ := h
    exact ⟨next, h₁.mono hk, fun v => ih (h₂ v)⟩

/-- One more entry. -/
theorem Flow.push (h : Flow kept x pc es want)
    (ht : ∀ x', Upto (es.map Todo.dst) x x' → Leads kept x' want t next) :
    Flow kept x pc (es ++ [t]) next := by
  induction es generalizing x pc with
  | nil => exact ⟨next, h ▸ ht x fun _ _ => rfl, fun _ => rfl⟩
  | cons s es ih =>
    obtain ⟨next', h₁, h₂⟩ := h
    exact ⟨next', h₁, fun v => ih (h₂ v) fun x' hx => ht x' (hx.write (.inr rfl))⟩

theorem Ready.mono (h : Ready kept x m d) (hk : ∀ y ∈ kept, y ∈ kept') : Ready kept' x m d := by
  induction d generalizing m with
  | nil => trivial
  | cons t d ih => exact ⟨hk _ h.1, h.2.1, ih h.2.2⟩

/-- Fewer registers to wait for, or other values in the registers. -/
theorem Ready.weaken {x' : Regs} (h : Ready kept x m d) (hm : ∀ y, Upto m' x' y → Upto m x y) :
    Ready kept x' m' d := by
  induction d generalizing m m' with
  | nil => trivial
  | cons t d ih =>
    refine ⟨h.1, fun y hy => h.2.1 y (hm y hy), ih h.2.2 fun y hy r hr => ?_⟩
    have := hm (writeReg y (rd t.1.2) (readReg x' (rd t.1.2))) fun a ha => by
      by_cases ha' : a = rd t.1.2 <;> by_cases h0 : rd t.1.2 = 0#5 <;>
        grind [readReg_writeReg_eq, readReg_writeReg_ne, writeReg_zero, readReg_zero, Upto]
    grind [readReg_writeReg_ne, Upto]

theorem Ready.push (h : Ready kept x m d) (hf : f.1 ∈ kept)
    (ht : ∀ x', Upto (m ++ d.map (rd ·.1.2)) x x' → f = token x' f.1.1 f.1.2) :
    Ready kept x m (d ++ [f]) := by
  induction d generalizing m with
  | nil => exact ⟨hf, by simpa using ht, trivial⟩
  | cons t d ih => exact ⟨h.1, h.2.1, ih h.2.2 (by simpa using ht)⟩

end

end Pipeline

end Graphiti.AtomicActions.Rv32
