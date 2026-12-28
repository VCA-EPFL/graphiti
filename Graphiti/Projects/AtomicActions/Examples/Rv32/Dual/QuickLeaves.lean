/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickProgram

/-!
# The 200 MHz processor: a pair leaves the execute stage

As in `Commit.lean`: `Leaves'` is what is known then, and the specification does the same (`plain`, `jumps`, `uses`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering Module
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {x y : Item} {Z : BitVec 5 → Word} {cut : Word → Word}
variable {ik ik' : List (Word × Word)} {c : MulticycleState} {i d : List (Option Word)} {dk : List (Word × Word)} {W : BitVec 30}

set_option maxRecDepth 100000

/-- The operands. -/
abbrev a₀ (σ : Nat → Bool) : Word := (keep opA0).eval σ
abbrev a₁ (σ : Nat → Bool) : Word := (keep opA1).eval σ

/-- The place after the pair. -/
def after₂ (σ : Nat → Bool) (Z : BitVec 5 → Word) (x y : Item) : BitVec 30 :=
  if run1.on σ && !wrongFirst.on σ then y.goes (a₁ σ) (Z (rs2 y.insn)) else x.goes (a₀ σ) (Z (rs2 x.insn))

/-- What `commits` says: the specification is at `c'`, before the instruction `W`. -/
def Commits' (cut : Word → Word) (σ σ' : Nat → Bool) (Z : BitVec 5 → Word) (ik : List (Word × Word)) (c : MulticycleState) (W : BitVec 30) : Prop :=
  ∀ i dk, ∃ c' d' dk', Goes (Dual.st c i ik [] dk) (dreq σ) (Dual.st c' i ik d' dk') cut ∧ DBus σ' d' ∧ (Stuck' σ' ∨ Core' cut σ' Z ik c' d' W)

/-- What is true for the pair `x`, `y` when it leaves the execute stage.  `Z` are the registers after the finish stage. -/
structure Leaves' (σ σ' σ'' : Nat → Bool) (Z : BitVec 5 → Word) (ik : List (Word × Word)) (x y : Item) : Prop where
  lines : ∀ l ∈ lines, l.At σ σ'
  lines' : ∀ l ∈ Quick.lines, l.At σ' σ''
  kinds : Kinds' σ x y
  jump : Jumps' σ x y
  reads : Reads' σ Z x y
  zero : Z 0#5 = 0#32
  goes : leave.on σ ∧ alive.on σ
  first : (x.pc, x.insn) ∈ ik
  second : run1.on σ → y.addr = x.next ∧ (y.pc, y.insn) ∈ ik

/-- The two low bits of a sum. -/
theorem low_two : low2.eval σ = ((keep opA0).eval σ + (keep opB0).eval σ).extractLsb' 0 2 := by
  have : low2.eval σ = ((keep opA0).eval σ).extractLsb' 0 2 + ((keep opB0).eval σ).extractLsb' 0 2 := by
    simp only [low2, Exp.eval_cat, Exp.eval_xor, Exp.eval_and, Exp.eval_bit (c := Exp.bit _ _), Exp.on_part]
    have low : ∀ (w : Word), w.extractLsb' 0 2 = BitVec.ofBool (w.getLsbD 1) ++ BitVec.ofBool (w.getLsbD 0) := by intro w; by_bits
    rw [low, low]
    generalize ((keep opA0).eval σ).getLsbD 0 = p, ((keep opA0).eval σ).getLsbD 1 = q, ((keep opB0).eval σ).getLsbD 0 = r, ((keep opB0).eval σ).getLsbD 1 = s
    decide +revert
  rw [this]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add]
  omega

theorem plain_arg {w b : Word} (m : is isLd w || is isSt w) : Insn.arg w b = Dual.of imm w ∧ (is isSt w → is uses₂ w) := by
  simp only [Insn.arg]
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p at *
  simp only [Bool.or_eq_true, decide_eq_true_eq] at m
  rcases m with rfl | rfl <;> simp

namespace Leaves'

variable (h : Leaves' σ σ' σ'' Z ik x y)
include h

theorem units (pc : Word) : Computed σ alu0 (ctlOf 0) low0 x.insn pc (a₀ σ) (Z (rs2 x.insn)) ∧
    (run1.on σ → Computed σ alu1 (ctlOf 1) low1 y.insn pc (a₁ σ) (Z (rs2 y.insn))) := computed h.lines h.kinds h.reads.b₀ h.reads.b₁ pc

omit h in
/-- The low bits of the second operand, for the end of a shift. -/
theorem low_part {n : Nat} {w v : Word} (e : (keep n).eval σ = v) (g : (value n).eval σ = (Quick.flipped n).eval σ)
    (hm : (flip n).eval σ = if bitOf' w .minus then 15#4 else 0#4) (mem : is isLd w = false) (l : bitOf' w .late) : (value n).eval σ = v := by
  have : bitOf' w .minus = false := kind_late l mem
  rw [g, flipped_eq hm, this, e]
  simp

/-- The link is the one of the instruction that uses the unit. -/
theorem link : linkWord.eval σ = if is isAuipc (jumper x y).insn then (jumper x y).pc + Dual.of offset (jumper x y).insn else (jumper x y).pc + 4#32 := by
  rw [(wires h.lines).linkWord, h.jump.upper, h.jump.target, h.jump.link4]

omit h in
theorem links {w : Word} {g : Bool} (legal : is isLegal w) (br : is isBr w = false) (l : bitOf' w .link) : withGuess usesUnit w g := by
  have := (kind_link legal).symm.trans l
  rw [unit_eq]
  grind

omit h in
theorem fill_eq {c : (c : Ctl) → Exp c.w} {n : Nat} (e : (value n).eval σ = (keep n).eval σ) :
    (Alu2.fill c (given ((keep n).eval σ))).eval σ = (Alu2.fill c (value n)).eval σ := by
  simp only [Alu2.fill, Exp.eval_and, Exp.eval_part, eval_given, e]

/-- **What the first instruction writes.** -/
theorem value₀ (mem : is isLd x.insn = false ∧ is isSt x.insn = false ∧ is isBr x.insn = false) :
    (ended end0).eval σ' = Insn.value x.insn x.pc (a₀ σ) (Z (rs2 x.insn)) := by
  have f := finishes' h.lines
  have v := (parts h.lines).1
  read [Quick.values] at v
  have w := (h.units x.pc).1.value h.reads.legal mem fun l => by
    have u : x.unit := links (g := x.guess) h.reads.legal mem.2.2 l
    rw [h.link, jumper, u]
    rfl
  have lo := low_part (n := opB0) h.reads.b₀ v.2.2.2.1 h.kinds.flip₀ mem.1
  have l₀ := h.kinds.late₀
  have m := h.kinds.memory
  have c := (controls h.kinds.ctl₀).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨d₀, -, -, -, b₀, -, t₀, -, f₀, -⟩ := f
  simp only [h.goes.1, ite_true] at d₀ b₀ t₀ f₀
  rw [(wires h.lines').end₀, Exp.bit_inj.mpr t₀, Exp.bit_inj.mpr f₀, b₀, d₀, ← w.1, fill_eq v.1, c, l₀, m, mem.1, mem.2.1]
  cases g : bitOf' x.insn .late
  · simp
  · simp [lo g]

/-- **What the second instruction writes.** -/
theorem value₁ (r : run1.on σ) (br : is isBr y.insn = false) : (ended end1).eval σ' = Insn.value y.insn y.pc (a₁ σ) (Z (rs2 y.insn)) := by
  have f := finishes' h.lines
  have v := (parts h.lines).1
  read [Quick.values] at v
  obtain ⟨legal, -, one, -, ld, sr, -, -⟩ := together_eq (h.kinds.join r h.reads.legal)
  have w := ((h.units y.pc).2 r).value legal ⟨ld, sr, br⟩ fun l => by
    have u : y.unit := by
      have := links (g := y.guess) legal br l
      grind
    have : x.unit = false := by grind
    rw [h.link, jumper, this]
    rfl
  have lo := low_part (n := opB1) (h.reads.b₁ r) v.2.2.2.2 h.kinds.flip₁ ld
  have l₁ := h.kinds.late₁
  have c := (controls h.kinds.ctl₁).2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, d₁, -, -, -, b₁, -, t₁, -, f₁, -⟩ := f
  simp only [h.goes.1, ite_true] at d₁ b₁ t₁ f₁
  rw [(wires h.lines').end₁, Exp.bit_inj.mpr t₁, Exp.bit_inj.mpr f₁, b₁, d₁, ← w.1, fill_eq v.2.2.1, c, l₁]
  cases g : bitOf' y.insn .late
  · simp
  · simp [lo g]

theorem args : Args (regsOf' Z) x.insn (a₀ σ) (Z (rs2 x.insn)) := by
  constructor <;> intro u <;> rw [readReg_regs h.zero]
  exact h.reads.a₀ u

/-- **The second instruction runs**, after the first one has given `d`. -/
theorem ends (direct : is isJalr x.insn = false) (d : Word) :
    Ends' cut ik (ready (x.goes (a₀ σ) (Z (rs2 x.insn)) ++ 0#2) (regsOf' (write Z x.insn d))) (after₂ σ Z x y) (after' σ' Z d) := by
  intro i ik' d' dk s
  rw [after_pair' h.lines h.kinds h.goes.1 h.goes.2]
  unfold after₂
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hr, hw⟩ := hc
    obtain ⟨ly, apart, -, -, ld, sr, jr, -⟩ := together_eq (h.kinds.join hr h.reads.legal)
    have := (decides' h.lines h.kinds h.jump h.reads.legal direct h.reads.b₀ h.reads.b₁).2.1 hw
    rw [this, ← (h.second hr).1, ← goes_eq ly jr]
    have z : write Z x.insn d 0#5 = 0#32 := by
      have := @writes_kind x.insn
      have := h.zero
      simp only [write]
      grind
    have args : Args (regsOf' (write Z x.insn d)) y.insn (a₁ σ) (Z (rs2 y.insn)) := by
      have a₁ := h.reads.a₁ hr
      constructor <;> intro u <;> rw [readReg_regs z, write] <;> grind
    have := runs (i := i) (d := d') (dk := dk) (s (h.second hr).2) ly ⟨ld, sr⟩ args cut
    rw [put_regs] at this
    rwa [write_congr (v := (ended end1).eval σ') fun br _ => h.value₁ hr br]
  · exact .refl

/-! ## The request to the memory -/

/-- The address that the first unit computes. -/
theorem sum : is isLd x.insn || is isSt x.insn || is isJalr x.insn → sum0.eval σ = place' x.insn (a₀ σ) := (h.units 0#32).1.address

/-- The low bits of the address, and what they choose. -/
theorem request (m : is isLd x.insn || is isSt x.insn) : dreqA.eval σ = wordAlign (place' x.insn (a₀ σ)) ∧
    dreqS.eval σ = lanes (funct3 x.insn) ((place' x.insn (a₀ σ)).extractLsb' 0 2) ∧ dreqW.on σ = (is isSt x.insn && !(place' x.insn (a₀ σ)).getLsbD 31) ∧
    (is isSt x.insn → dreqD.eval σ = Z (rs2 x.insn) <<< (shift (funct3 x.insn) ((place' x.insn (a₀ σ)).extractLsb' 0 2)).toNat) ∧
    (ctlOf 0 .f3).eval σ = funct3 x.insn := by
  have w := wires h.lines
  have s := h.sum (by simp [m])
  have f : (ctlOf 0 .f3).eval σ = funct3 x.insn := (h.kinds.ctl₀ .f3).trans (by simp [ctl, f3, funct3])
  have c := (parts h.lines).2.2.2.2.2.2.2.1
  simp only [copies, List.forall_mem_cons] at c
  obtain ⟨-, -, -, -, -, -, -, -, -, -, b, d, e, -⟩ := c
  have low : low2.eval σ = (place' x.insn (a₀ σ)).extractLsb' 0 2 := by
    have e : (keep opB0).eval σ = Dual.of imm x.insn := by rw [h.reads.b₀, (plain_arg m).1]
    rw [place', ← e]
    exact low_two
  rw [Line.at_wire] at b d e
  have data : dreqD.eval σ = (placed (keep opC0) (ctlOf 0 .f3) low2).eval σ := by
    rw [d]
    simp only [placed, Exp.mux4, Exp.eval_mux, Exp.on_part, b]
  rw [placed_eq, low, f] at data
  refine ⟨by rw [w.dreqA, s, Micro.align], by rw [e, places_eq, low, f], by rw [w.dreqW, s, h.kinds.store], fun st => ?_, f⟩
  have : is uses₂ x.insn := (plain_arg (b := 0#32) m).2 st
  rw [data, h.reads.c₀ this]

/-- The same request, for a device. -/
theorem keeps (m : is isLd x.insn || is isSt x.insn) : Asks x.insn (a₀ σ) (Z (rs2 x.insn)) (toDevice σ') ∧
    ∀ y, answer' σ' y = loaded x.insn (a₀ σ) y := by
  have w' := wires h.lines'
  have f := finishes' h.lines
  obtain ⟨r₁, r₂, r₃, r₄, r₅⟩ := h.request m
  have dn := f.done₀
  have wr := f.write
  have sz := f.size
  have da := f.data
  have by' := f.bytes
  simp only [h.goes.1, ite_true] at dn wr sz da by'
  rw [(h.units 0#32).1.same m, h.sum (by simp [m])] at dn
  constructor
  · constructor
    · simp only [toDevice, w'.mreqA, dn, Micro.align]
    · simp only [toDevice, w'.mreqS, by', r₂]
    · simp only [toDevice, w'.mreqW, wr, h.kinds.store]
    · intro st
      simp only [toDevice, w'.mreqD, da, r₄ st]
  · simp only [answer', sz, dn, r₅, loaded, implies_true]

/-! ## What the specification does -/

/-- What the pair does to the last stage. -/
theorem next : asks.on σ' = (is isLd x.insn || is isSt x.insn) ∧
    device.on σ' = ((is isLd x.insn || is isSt x.insn) && (sum0.eval σ).getLsbD 31) ∧ loads.on σ' = (is isLd x.insn && !device.on σ') ∧
    dreqV.on σ = (is isLd x.insn || is isSt x.insn) ∧ sentM.on σ' = false ∧
    holds.on σ' = ((is isLd x.insn || is isSt x.insn) && (sum0.eval σ).getLsbD 31 || is isJalr x.insn) ∧ crooked.on σ' = (sum0.eval σ).getLsbD 1 := by
  have t := steps h.lines
  have w := wires h.lines
  have f := (finishes' h.lines).isLoad
  obtain ⟨g₁, g₂⟩ := h.goes
  simp only [t.asked, t.device, (wires h.lines').loads, f, w.dreqV, t.sentM, t.holds, t.crooked, goesOn, g₁, g₂, h.kinds.memory, h.kinds.load, h.kinds.jumpReg, ite_true,
    Bool.true_and, Bool.not_true, Bool.false_and, Bool.or_false, and_self]

/-- **It does not use the memory.** -/
theorem plain (mem : is isLd x.insn = false ∧ is isSt x.insn = false) (direct : is isJalr x.insn = false) :
    Commits' cut σ σ' Z ik (ready x.pc (regsOf' Z)) (after₂ σ Z x y) := by
  intro i dk
  obtain ⟨as, de, lo, v, -⟩ := h.next
  simp only [mem, Bool.or_self, Bool.false_and] at as de lo v
  refine ⟨_, [], dk, ?_, by simp [DBus, as], .inr (.rest (fun _ => lo) (by simp [de]) rfl)⟩
  have := runs (i := i) (d := []) (dk := dk) h.first h.reads.legal mem h.args cut
  rw [put_regs, goes_eq h.reads.legal direct] at this
  rw [dreq, event, v, Bool.false_and]
  refine this.andThen ?_
  rw [write_congr (v' := (ended end0).eval σ') fun br _ => (h.value₀ ⟨mem.1, mem.2, br⟩).symm]
  exact h.ends direct _ (List.Subset.refl _)

/-- **A jump to a register.**  There is no second instruction. -/
theorem jumps (jump : is isJalr x.insn) : Commits' cut σ σ' Z ik (ready x.pc (regsOf' Z)) (goalM.eval σ') := by
  intro i dk
  have kind := (Dual.kinds (w := x.insn)).2.2 jump
  have not : is isBr x.insn = false := by
    have := (Dual.kinds (w := x.insn)).1
    grind
  obtain ⟨-, -, wf, alone⟩ := right' h.lines h.kinds h.jump h.reads.legal jump
  obtain ⟨as, de, lo, v, -, ho, cr⟩ := h.next
  have g := (finishes' h.lines).goal
  simp only [h.goes.1, h.kinds.jumpReg, jump, kind, ite_true, Bool.or_self, Bool.false_and, Bool.or_true] at as de lo v g ho
  have := runs (i := i) (d := []) (dk := dk) h.first h.reads.legal ⟨kind.1, kind.2.1⟩ h.args cut
  rw [put_regs] at this
  rw [dreq, event, v, Bool.false_and]
  refine ⟨_, [], dk, this, by simp [DBus, as], ?_⟩
  have s := h.sum (by simp [jump])
  cases b : (sum0.eval σ).getLsbD 1
  · refine .inr (.rest (fun _ => lo) (by simp [de]) ?_)
    rw [after_pair' h.lines h.kinds h.goes.1 h.goes.2, alone, h.value₀ ⟨kind.1, kind.2.1, not⟩, g]
    have : Insn.next x.insn x.pc (a₀ σ) (Z (rs2 x.insn)) = (sum0.eval σ).extractLsb' 2 30 ++ 0#2 := by
      rw [s] at b ⊢
      exact jump_goal jump b
    rw [this]
    rfl
  · exact .inl ⟨ho, de, cr.trans b⟩

/-- **A load or a store.** -/
theorem uses (m : is isLd x.insn || is isSt x.insn) (sends : dreqR.on σ) : Commits' cut σ σ' Z ik (ready x.pc (regsOf' Z)) (after₂ σ Z x y) := by
  intro i dk
  have direct : is isJalr x.insn = false ∧ is isJal x.insn = false ∧ is isBr x.insn = false ∧ (is isLd x.insn = true → is isSt x.insn = false) := by
    have := Dual.kinds (w := x.insn)
    have := @load_store x.insn
    grind
  obtain ⟨as, de, lo, v, se, -⟩ := h.next
  have on : dreq σ = [.output ↑"dbus_req" ⟨DMemReq, toMemory σ⟩] := by simp [event, sends, v, m]
  obtain ⟨r₁, r₂, r₃, r₄, -⟩ := h.request m
  have far : (sum0.eval σ).getLsbD 31 = (place' x.insn (a₀ σ)).getLsbD 31 := by rw [h.sum (by simp [m])]
  have next : x.pc + 4#32 = x.goes (a₀ σ) (Z (rs2 x.insn)) ++ 0#2 := by
    rw [← goes_eq h.reads.legal direct.1]
    simp [Insn.next, direct]
  simp only [m, Bool.true_and] at as de
  rw [on]
  cases near : (place' x.insn (a₀ σ)).getLsbD 31
  · rw [far, near] at de
    rw [near, Bool.not_false, Bool.and_true] at r₃
    have q : Asks x.insn (a₀ σ) (Z (rs2 x.insn)) (toMemory σ) := ⟨r₁, r₂, r₃, r₄⟩
    rw [de] at lo
    cases store : is isSt x.insn
    · -- a load
      have load : is isLd x.insn := by simpa [store] using m
      refine ⟨_, _, dk, dbus_load (r₃.trans store), by simp [DBus, as], .inr (.load _ (by simp [lo, load]) as rfl fun y i ik' d dk s hy => ?_)⟩
      have := loads_kept (i := i) (d := d) (s h.first) h.reads.legal load h.args near (q.addr ▸ hy) cut
      rw [put_regs, next, ← (h.keeps m).2] at this
      exact this.andThen (h.ends direct.1 _ s)
    · -- a store
      obtain ⟨dk', go⟩ := stores (cut := cut) (i := i) (dk := dk) h.first h.reads.legal store h.args near q
      rw [put_regs, next, write_congr (v' := (ended end0).eval σ') (by simp [store])] at go
      have load : is isLd x.insn = false := by grind
      exact ⟨_, _, dk', go.andThen (h.ends direct.1 _ (List.Subset.refl _)), by simp [DBus, as], .inr (.rest (by simp [lo, load]) (by simp [de]) rfl)⟩
  · rw [far, near] at de
    rw [near, Bool.not_true, Bool.and_false] at r₃
    obtain ⟨q, an⟩ := h.keeps m
    obtain ⟨c, hc, hy⟩ := device_req (cut := cut) (pc := x.pc) h.reads.legal m h.args near q
    refine ⟨_, _, dk, dbus_load r₃, by simp [DBus, as], .inr (.sends de se c (fun i ik' d dk s => hc (s h.first)) fun y => ⟨_, hy y, ?_⟩)⟩
    rw [put_regs, next, an]
    exact h.ends direct.1 _

end Leaves'

end Graphiti.AtomicActions.Rv32.Dual.Quick
