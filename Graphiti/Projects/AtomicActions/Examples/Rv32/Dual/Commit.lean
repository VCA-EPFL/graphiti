/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Program

/-!
# The specification runs the pair

When the pair leaves the execute stage, the specification runs its instructions, one after the other.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module
open Datapath (funct3)

variable {σ σ' : Nat → Bool} {A B A' B' : Bank} {x y : Item} {Y : BitVec 5 → Word}
variable {ik : List (Word × Word)} {i : List (Option Word)} {dk : List (Word × Word)}

/-- Register 0 is always 0. -/
theorem after_zero (b : Banks σ A B) (l : Flow σ) {d : Word} : after σ A B d 0#5 = 0#32 := by
  obtain ⟨h, h₀, h₁, -⟩ := b
  obtain ⟨h₂, h₃⟩ := l.dest
  simp only [after, reg, h]
  rw [ite_eq_right (fun h => h₃ h.1 h.2), ite_eq_right (fun h => h₂ h.1 h.2), ite_eq_right (fun h => h₁ h.1 h.2), ite_eq_right (fun h => h₀ h.1 h.2)]

/-- Only the value of an instruction that writes counts. -/
theorem write_congr {w v v' : Word} (h : is isBr w = false → is isSt w = false → v = v') : write Y w v = write Y w v' := by
  have := @writes_kind w
  funext r
  simp only [write]
  grind

/-- **What the first instruction writes.** -/
theorem value_first (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) (r : Reads σ Y x y) (legal : is isLegal x.insn)
    (mem : is isLd x.insn = false ∧ is isSt x.insn = false ∧ is isBr x.insn = false) (hl : leave.on σ) (t : Flows σ σ') (f' : Finishing σ') :
    (ended end0).eval σ' = Insn.value x.insn x.pc ((value opA0).eval σ) ((value opC0).eval σ) := by
  obtain ⟨u, -, link⟩ := units h r
  obtain ⟨-, -, -, b₀, -, t₀, -, f₀, -⟩ := t.comes hl
  have dn := t.done₀
  rw [ite_eq_left hl] at dn
  rw [f'.end₀, t₀, f₀, b₀, dn, ← result_eq u p.ctl₀ legal mem fun j => ?_]
  · simp [p.memory, mem, p.late₀, r.arg₀, Alu2.fill, bit_at]
  · have : x.unit := by grind [unit_eq (w := x.insn) (g := x.guess)]
    rw [link, p.upper, p.target, p.link4]
    simp only [this, ite_true]

/-- **What the second instruction writes.** -/
theorem value_second (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) (r : Reads σ Y x y) (hr : run1.on σ)
    (br : is isBr y.insn = false) (hl : leave.on σ) (t : Flows σ σ') (f' : Finishing σ') :
    (ended end1).eval σ' = Insn.value y.insn y.pc ((value opA1).eval σ) (second' σ) := by
  obtain ⟨-, u, link⟩ := units h r
  obtain ⟨d₁, -, -, -, b₁, -, t₁, -, f₁, -⟩ := t.comes hl
  obtain ⟨legal, -, one, -, ld, sr, -, -⟩ := together_eq (p.join hr)
  rw [f'.end₁, t₁, f₁, b₁, d₁, ← result_eq (u hr) p.ctl₁ legal ⟨ld, sr, br⟩ fun j => ?_]
  · simp [p.late₁, r.arg₁ hr, Alu2.fill, bit_at]
  · have : x.unit = false := by grind [unit_eq (w := y.insn) (g := y.guess)]
    rw [link, p.upper, p.target, p.link4]
    simp only [this, Bool.false_eq_true, ite_false]

/-- The place after the pair. -/
def Item.end' (σ : Nat → Bool) (x y : Item) : BitVec 30 :=
  if run1.on σ && !wrongFirst.on σ then y.goes ((value opA1).eval σ) (second' σ) else x.goes ((value opA0).eval σ) ((value opC0).eval σ)

/-- The registers after the pair, if `x` gives `d`. -/
def written (σ σ' : Nat → Bool) (Y : BitVec 5 → Word) (x y : Item) (d : Word) : BitVec 5 → Word :=
  if run1.on σ && !wrongFirst.on σ then write (write Y x.insn d) y.insn ((ended end1).eval σ') else write Y x.insn d

/-- **The second instruction runs**, after the first one has given `d`. -/
theorem second_runs (h : ∀ l ∈ execute, l.At σ σ') (p : Pair σ A B x y) (r : Reads σ Y x y) (zero : Y 0#5 = 0#32) (legal : is isLegal x.insn)
    (direct : is isJalr x.insn = false) (hl : leave.on σ) (t : Flows σ σ') (f' : Finishing σ')
    (next : run1.on σ → y.addr = x.next ∧ (y.pc, y.insn) ∈ ik) (d : Word) :
    Ends ik (ready (x.goes ((value opA0).eval σ) ((value opC0).eval σ) ++ 0#2) (regsOf' (write Y x.insn d))) (Item.end' σ x y) (written σ σ' Y x y d) := by
  intro i ik' d' dk s
  unfold Item.end' written
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    obtain ⟨hr, hw⟩ := hc
    obtain ⟨ly, apart, -, -, ld, sr, jr, -⟩ := together_eq (p.join hr)
    have := (decides h p r legal direct).2.1 hw
    rw [this, ← (next hr).1, ← goes_eq ly jr]
    have z : write Y x.insn d 0#5 = 0#32 := by
      have := @writes_kind x.insn
      simp only [write]
      grind
    have args : Args (regsOf' (write Y x.insn d)) y.insn ((value opA1).eval σ) (second' σ) := by
      have a₁ := r.a₁ hr
      have b₁ := r.b₁ hr
      constructor <;> intro u <;> rw [readReg_regs z, write] <;> grind
    have := runs (i := i) (d := d') (dk := dk) (s (next hr).2) ly ⟨ld, sr⟩ args
    rw [put_regs] at this
    rwa [write_congr (v := (ended end1).eval σ') fun br _ => value_second h p r hr br hl t f']
  · exact .refl

/-- An indirect jump to a multiple of 4. -/
theorem jump_goal {w pc a b : Word} (h : is isJalr w) (even : (place' w a).getLsbD 1 = false) :
    Insn.next w pc a b = (place' w a).extractLsb' 2 30 ++ 0#2 := by
  have k₁ := (kinds (w := w)).1
  have k₂ := (kinds (w := w)).2.1
  have direct : (is isJal w || is isBr w && execBranch (branchOp (funct3 w)) a b) = false := by grind
  simp only [Insn.next, direct, h, Bool.false_eq_true, ite_true, ite_false]
  clear h k₁ k₂ direct
  simp only [place'] at even ⊢
  generalize a + of imm w = s at *
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [BitVec.getLsbD_append]
  interval_cases k <;> simp_all

theorem load_store {w : Word} (h : is isLd w) : is isSt w = false := by
  flags
  simp at h
  simp [h]

/-! ## The pair leaves the execute stage -/

/-- The request to the data memory. -/
def toMemory (σ : Nat → Bool) : DMemReq := ⟨dreqA.eval σ, dreqD.eval σ, dreqS.eval σ, dreqW.on σ⟩

abbrev dreq (σ : Nat → Bool) : Trace String := event dreqV dreqR σ (.output ↑"dbus_req" ⟨DMemReq, toMemory σ⟩)

/-- The program jumped to an address that is not a multiple of 4: nothing happens any more. -/
def Stuck (σ : Nat → Bool) : Prop := holds.on σ ∧ device.on σ = false

/-- What `commits` says: the specification is at `c'`, before the instruction `W`. -/
def Commits (σ σ' : Nat → Bool) (A' B' : Bank) (ik : List (Word × Word)) (c : MulticycleState) (W : BitVec 30) : Prop :=
  ∀ i dk, ∃ c' d' dk', Goes (st c i ik [] dk) (dreq σ) (st c' i ik d' dk') ∧ DBus σ' d' ∧ (Stuck σ' ∨ Core σ' A' B' ik c' d' W)

/-- What is true for the pair `x`, `y` when it leaves the execute stage. -/
structure Leaves (σ σ' : Nat → Bool) (A B A' B' : Bank) (ik : List (Word × Word)) (x y : Item) : Prop where
  lines : ∀ l ∈ execute, l.At σ σ'
  pair : Pair σ A B x y
  flow : Flow σ
  banks : Banks σ A B
  goes : leave.on σ ∧ alive.on σ
  step : Flows σ σ'
  finish : Finishing σ'
  regs : ∀ r, reg σ' A' B' r = after σ A B (first σ) r
  first : (x.pc, x.insn) ∈ ik
  second : run1.on σ → y.addr = x.next ∧ (y.pc, y.insn) ∈ ik

namespace Leaves

variable (h : Leaves σ σ' A B A' B' ik x y)
include h

/-- The registers that the pair reads. -/
abbrev old (_ : Leaves σ σ' A B A' B' ik x y) : BitVec 5 → Word := after σ A B (Dual.first σ)

theorem stay : stay.on σ = false := by
  have := (leaving h.lines).leave
  grind [h.goes]

theorem legal : is isLegal x.insn := (h.pair.stays h.stay).1

theorem reads : Reads σ h.old x y := Dual.reads h.pair h.stay (gives_first _)

theorem args : Args (regsOf' h.old) x.insn ((value opA0).eval σ) ((value opC0).eval σ) := by
  constructor <;> intro u <;> rw [readReg_regs (after_zero h.banks h.flow)]
  · exact h.reads.a₀ u
  · exact h.reads.b₀ u

theorem ends (direct : is isJalr x.insn = false) (d : Word) :
    Ends ik (ready (x.goes ((value opA0).eval σ) ((value opC0).eval σ) ++ 0#2) (regsOf' (write h.old x.insn d))) (Item.end' σ x y)
      (after σ' A' B' d) := by
  have := second_runs h.lines h.pair h.reads (after_zero h.banks h.flow) h.legal direct h.goes.1 h.step h.finish h.second d
  rwa [written, ← after_pair h.step h.pair.toKinds h.goes.1 h.goes.2 h.regs] at this

/-- **It does not use the memory.** -/
theorem plain (mem : is isLd x.insn = false ∧ is isSt x.insn = false) (direct : is isJalr x.insn = false) :
    Commits σ σ' A' B' ik (ready x.pc (regsOf' h.old)) (Item.end' σ x y) := by
  intro i dk
  have v := (leaving h.lines).dreqV
  have k := h.pair.memory
  have j := h.pair.jumpReg
  have as := h.step.asked
  have de := h.step.device
  have ho := h.step.holds
  have w₀ := h.step.doneW₀
  have lo := h.finish.loads
  have ld := ((h.step.comes h.goes.1).2.2.2.2.2.2.2.2.2.1).trans h.pair.load
  simp only [h.goes, k, j, mem, direct, ite_true, Bool.false_and, Bool.and_false, Bool.or_false] at v as de ho w₀ ld
  rw [ld, Bool.false_and] at lo
  refine ⟨_, [], dk, ?_, by simp [DBus, as, v], .inr (.rest (fun _ => lo) (by simp [de]) ho rfl)⟩
  have := runs (i := i) (d := []) (dk := dk) h.first h.legal mem h.args
  rw [put_regs, goes_eq h.legal direct] at this
  rw [dreq, event, v, Bool.false_and]
  refine this.andThen ?_
  rw [write_congr (v' := (ended end0).eval σ') fun br _ =>
    (value_first h.lines h.pair h.reads h.legal ⟨mem.1, mem.2, br⟩ h.goes.1 h.step h.finish).symm]
  exact h.ends direct _ (List.Subset.refl _)

/-- The address that the first unit computes. -/
theorem sum (m : is isLd x.insn || is isSt x.insn || is isJalr x.insn) : sum0.eval σ = place' x.insn ((value opA0).eval σ) ∧
    (is isJalr x.insn = false → (result alu0).eval σ = sum0.eval σ) := by
  have := address (units h.lines h.reads).1 h.pair.ctl₀ m
  exact ⟨this.1, fun j => (this.2 j).trans this.1.symm⟩

/-- **An indirect jump.**  There is no second instruction. -/
theorem jumps (jump : is isJalr x.insn) : Commits σ σ' A' B' ik (ready x.pc (regsOf' h.old)) (goalM.eval σ') := by
  intro i dk
  have kind := (kinds (w := x.insn)).2.2 jump
  have not : is isBr x.insn = false := by
    have := (kinds (w := x.insn)).1
    grind
  have alone : run1.on σ = false := by
    by_contra hr
    have := together_eq (h.pair.join (by simpa using hr))
    grind [last_eq (w := x.insn) (g := x.guess)]
  have v := (leaving h.lines).dreqV
  have k := h.pair.memory
  have j := h.pair.jumpReg
  have as := h.step.asked
  have de := h.step.device
  have ho := h.step.holds
  have lo := h.finish.loads
  obtain ⟨-, -, -, -, -, -, -, -, -, ld, -, -, -, -, g, -⟩ := h.step.comes h.goes.1
  have ld := ld.trans h.pair.load
  simp only [h.goes, k, j, jump, kind, ite_true, Bool.false_and, Bool.and_false, Bool.or_false, Bool.false_or, Bool.true_and] at v as de ho ld g
  rw [ld, Bool.false_and] at lo
  have := runs (i := i) (d := []) (dk := dk) h.first h.legal ⟨kind.1, kind.2.1⟩ h.args
  rw [put_regs] at this
  rw [dreq, event, v, Bool.false_and]
  refine ⟨_, [], dk, this, by simp [DBus, as, v], ?_⟩
  cases b : (sum0.eval σ).getLsbD 1
  · refine .inr (.rest (fun _ => lo) (by simp [de]) (ho.trans b) ?_)
    rw [after_pair h.step h.pair.toKinds h.goes.1 h.goes.2 h.regs, alone,
      value_first h.lines h.pair h.reads h.legal ⟨kind.1, kind.2.1, not⟩ h.goes.1 h.step h.finish, g]
    have : Insn.next x.insn x.pc ((value opA0).eval σ) ((value opC0).eval σ) = (sum0.eval σ).extractLsb' 2 30 ++ 0#2 := by
      rw [(h.sum (by simp [jump])).1] at b ⊢
      exact jump_goal jump b
    rw [this]
    rfl
  · exact .inl ⟨ho.trans b, de⟩

/-- The request that the instruction makes. -/
theorem asks (m : is isLd x.insn || is isSt x.insn) (we : dreqW.on σ = is isSt x.insn) :
    Asks x.insn ((value opA0).eval σ) ((value opC0).eval σ) (toMemory σ) := by
  have e := leaving h.lines
  have f : (ctlOf 0 .f3).eval σ = funct3 x.insn := (h.pair.ctl₀ .f3).trans (by simp [ctl, f3, funct3])
  obtain ⟨s, -⟩ := h.sum (by simp [m])
  exact ⟨by rw [← s, ← Micro.align]; exact e.dreqA, by rw [← s, ← f]; exact e.dreqS, we, fun _ => by rw [← s, ← f]; exact e.dreqD⟩

/-- The same request, for a device. -/
theorem asks' (m : is isLd x.insn || is isSt x.insn) : Asks x.insn ((value opA0).eval σ) ((value opC0).eval σ) (toDevice σ') ∧
    ∀ y, answer' σ' y = loaded x.insn ((value opA0).eval σ) y := by
  have e := leaving h.lines
  have f' := h.finish
  have f : (ctlOf 0 .f3).eval σ = funct3 x.insn := (h.pair.ctl₀ .f3).trans (by simp [ctl, f3, funct3])
  obtain ⟨s, s'⟩ := h.sum (by simp [m])
  have direct : is isJalr x.insn = false := by
    have := (kinds (w := x.insn)).2.2
    grind
  have dn := h.step.done₀
  rw [ite_eq_left h.goes.1, s' direct, s] at dn
  obtain ⟨-, -, -, -, -, -, -, -, -, -, wr, sz, da, by', -⟩ := h.step.comes h.goes.1
  constructor
  · constructor
    · simp only [toDevice, f'.mreqA, dn, Micro.align]
    · simp only [toDevice, f'.mreqS, by', e.dreqS, f, s]
    · simp only [toDevice, f'.mreqW, wr, h.pair.store]
    · simp only [toDevice, f'.mreqD, da, e.dreqD, f, s, implies_true]
  · simp only [answer', sz, dn, f, loaded, implies_true]

/-- **A load or a store.** -/
theorem uses (m : is isLd x.insn || is isSt x.insn) (calm : wasBad.on σ = false) :
    Commits σ σ' A' B' ik (ready x.pc (regsOf' h.old)) (Item.end' σ x y) := by
  intro i dk
  have direct : is isJalr x.insn = false ∧ is isJal x.insn = false ∧ is isBr x.insn = false ∧ (is isLd x.insn = true → is isSt x.insn = false) := by
    have := kinds (w := x.insn)
    have := @load_store x.insn
    grind
  have e := leaving h.lines
  have k := h.pair.memory
  have j := h.pair.jumpReg
  have as := h.step.asked
  have de := h.step.device
  have ho := h.step.holds
  have se := h.step.sentM
  have lo := h.finish.loads
  have ld := ((h.step.comes h.goes.1).2.2.2.2.2.2.2.2.2.1).trans h.pair.load
  have sends : dreqV.on σ ∧ dreqR.on σ := by
    have := e.dreqV
    have := e.leave
    have := e.alive
    have := h.stay
    grind [h.goes]
  have on : dreq σ = [.output ↑"dbus_req" ⟨DMemReq, toMemory σ⟩] := by simp [event, sends]
  have we := e.dreqW
  have far : (sum0.eval σ).getLsbD 31 = (place' x.insn ((value opA0).eval σ)).getLsbD 31 := by rw [(h.sum (by simp [m])).1]
  have next : x.pc + 4#32 = x.goes ((value opA0).eval σ) ((value opC0).eval σ) ++ 0#2 := by
    rw [← goes_eq h.legal direct.1]
    simp [Insn.next, direct]
  simp only [h.goes, sends, k, j, direct, m, ite_true, Bool.false_and, Bool.or_false, Bool.true_and, Bool.not_true, h.pair.store] at as de ho se we
  rw [on]
  cases near : (sum0.eval σ).getLsbD 31
  · simp only [near, Bool.not_false, Bool.and_true] at we de ho
    rw [near] at far
    rw [ld, de] at lo
    cases store : is isSt x.insn
    · -- a load
      have load : is isLd x.insn := by simpa [store] using m
      refine ⟨_, _, dk, dbus_load (we.trans store), by simp [DBus, as], .inr (.load _ (by simp [lo, load]) as rfl fun y i ik' d dk s hy => ?_)⟩
      have q := h.asks m we
      have := loads_kept (i := i) (d := d) (s h.first) h.legal load h.args far.symm (q.addr ▸ hy)
      rw [put_regs, next, ← (h.asks' m).2] at this
      exact this.andThen (h.ends direct.1 _ s)
    · -- a store
      obtain ⟨dk', go⟩ := stores (i := i) (dk := dk) h.first h.legal store h.args far.symm (h.asks m we)
      rw [put_regs, next, write_congr (v' := (ended end0).eval σ') (by simp [store])] at go
      have load : is isLd x.insn = false := by grind
      exact ⟨_, _, dk', go.andThen (h.ends direct.1 _ (List.Subset.refl _)), by simp [DBus, as], .inr (.rest (by simp [lo, load]) (by simp [de]) ho rfl)⟩
  · simp only [near, Bool.not_true, Bool.and_false] at we de ho
    rw [near] at far
    obtain ⟨q, an⟩ := h.asks' m
    obtain ⟨c, hc, hy⟩ := device_req (pc := x.pc) h.legal m h.args far.symm q
    refine ⟨_, _, dk, dbus_load we, by simp [DBus, as], .inr (.sends de (by simpa using se) c (fun i ik' d dk s => hc (s h.first)) fun y => ⟨_, hy y, ?_⟩)⟩
    rw [put_regs, next, an]
    exact h.ends direct.1 _

end Leaves

end Graphiti.AtomicActions.Rv32.Dual
