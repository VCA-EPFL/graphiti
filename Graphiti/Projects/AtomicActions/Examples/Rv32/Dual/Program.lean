/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Finish
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Run

/-!
# Where the program is

The specification runs the instructions when they leave the execute stage.  Only an instruction that
waits for a memory, and the one after it, run later.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {x y : Item}

/-! ## Registers -/

/-- The registers of the specification. -/
def regsOf' (Y : BitVec 5 → Word) : Regs := fun i => Y (BitVec.ofFin i)

theorem readReg_regs {Y : BitVec 5 → Word} (h : Y 0#5 = 0#32) {r : BitVec 5} : readReg (regsOf' Y) r = Y r := by
  simp only [readReg, regsOf']
  by_cases hr : r = 0#5
  · simp [hr, h]
  · simp only [beq_iff_eq, hr, ite_false]
    rfl

/-- One more register is written. -/
def write (Y : BitVec 5 → Word) (w v : Word) : BitVec 5 → Word := fun r => if is writes w ∧ Insn.rd w = r then v else Y r

theorem put_regs {Y : BitVec 5 → Word} {w v : Word} : put (regsOf' Y) w v = regsOf' (write Y w v) := by
  have k := @writes_kind w
  funext i
  have e : (i.val = (Insn.rd w).toNat) ↔ Insn.rd w = BitVec.ofFin i := by
    rw [← BitVec.toNat_inj]
    exact eq_comm
  simp only [put, writeReg, write, regsOf']
  by_cases h : is writes w
  · simp only [h, beq_eq_false_iff_ne.mpr (k h).2.2, beq_iff_eq, e, Bool.false_eq_true, ite_true, ite_false, true_and]
  · simp only [h, Bool.false_eq_true, ite_false, false_and, regsOf']

/-! ## Results -/

theorem kind_link {w : Word} (legal : is isLegal w) :
    (ctl (given w) .link).on (fun _ => false) = (is isBr w || is isJal w || is isJalr w || is isAuipc w) := by
  flags
  simp only [@op_bits w] at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at legal
  obtain ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ := legal <;> simp [h]

theorem kind_late {w : Word} (h : (ctl (given w) .late).on (fun _ => false)) (mem : is isLd w = false) :
    (ctl (given w) .minus).on (fun _ => false) = false := by
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p, w.extractLsb' 12 3 = f, w.getLsbD 30 = b at *
  revert h mem
  revert p f b
  decide

/-- **What an instruction writes**: the result of its unit, after the finish stage. -/
theorem result_eq {n : Nat} {c : (c : Ctl) → Exp c.w} {a b link w pc : Word} (u : Unit' σ n c a (Insn.arg w b) link) (hc : Controls σ c w)
    (legal : is isLegal w) (mem : is isLd w = false ∧ is isSt w = false ∧ is isBr w = false)
    (hl : (is isJal w || is isJalr w || is isAuipc w) → link = if is isAuipc w then pc + of offset w else pc + 4#32) :
    lastShift ((c .left).eval σ) ((c .alt).eval σ &&& ((c .right).eval σ &&& .ofBool a[31]))
      (if (c .late).on σ then (inv ((c .minus).on σ) (Insn.arg w b)).extractLsb' 0 4 else 0#4) ((result n).eval σ) = Insn.value w pc a b := by
  have relink : Unit' σ n c a (Insn.arg w b) (if is isAuipc w then pc + of offset w else pc + 4#32) := by
    by_cases h : (is isJal w || is isJalr w || is isAuipc w)
    · rwa [← hl h]
    · obtain ⟨u₁, u₂, u₃, u₄, u₅⟩ := u
      have : (c .link).on σ = false := by
        have := Exp.bit_inj.mp (hc .link)
        have := kind_link legal
        grind
      refine ⟨u₁, u₂, u₃, u₄, ?_⟩
      simpa [this] using u₅
  rw [← value_unit relink hc legal mem rfl]
  congr 1
  split
  · rename_i h
    rw [Exp.bit_inj.mp (hc .minus), kind_late ((Exp.bit_inj.mp (hc .late)).symm.trans h) mem.1]
    rfl
  · rfl

/-! ## The registers after the finish stage -/

/-- The finish stage waits. -/
theorem after_waits (t : Flows σ σ') (hl : leave.on σ = false) (hm : moves.on σ = false) (hr : ∀ r, reg σ' A' B' r = reg σ A B r)
    (e : (ended end1).eval σ' = (ended end1).eval σ) (d : Word) : after σ' A' B' d = after σ A B d := by
  obtain ⟨-, r₀, r₁, -⟩ := t.waits hl
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true] at w₀ w₁
  funext r
  simp only [after, w₀, w₁, r₀, r₁, hr, e]

/-- It is empty in the next cycle. -/
theorem after_empty (t : Flows σ σ') (hm : moves.on σ) (h : leave.on σ → alive.on σ = false)
    (hr : ∀ r, reg σ' A' B' r = after σ A B (first σ) r) (d : Word) : after σ' A' B' d = after σ A B (first σ) := by
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  have e : doneW0.on σ' = false ∧ doneW1.on σ' = false := by grind
  funext r
  simp [after, e, hr]

/-- The pair comes to the finish stage. -/
theorem after_pair (t : Flows σ σ') (k : Kinds σ x y) (hl : leave.on σ) (ha : alive.on σ)
    (hr : ∀ r, reg σ' A' B' r = after σ A B (first σ) r) (d : Word) : after σ' A' B' d =
      if run1.on σ && !wrongFirst.on σ then write (write (after σ A B (first σ)) x.insn d) y.insn ((ended end1).eval σ')
      else write (after σ A B (first σ)) x.insn d := by
  obtain ⟨-, r₀, r₁, -⟩ := t.comes hl
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  simp only [hl, ha, ite_true, Bool.true_and, k.writes₀, k.writes₁] at w₀ w₁
  funext r
  rw [after, hr, w₀, w₁, r₀, r₁, k.rd₀, k.rd₁]
  generalize after σ A B (first σ) = Y
  cases run1.on σ <;> cases wrongFirst.on σ <;> simp [write]

/-! ## The state of the specification -/

/-- With more known words, the program goes from `c` to `W` without a use of a port. -/
def Ends (ik : List (Word × Word)) (c : MulticycleState) (W : BitVec 30) (Y : BitVec 5 → Word) : Prop :=
  ∀ ⦃i ik' d dk⦄, ik ⊆ ik' → Goes (st c i ik' d dk) [] (st (ready (W ++ 0#2) (regsOf' Y)) i ik' d dk)

/-- What the instruction in the finish stage gets from the answer `y`. -/
def answer' (σ : Nat → Bool) (y : Word) : Word := (Pend.mk 0#32 0#5 (sizeM.eval σ) ((done0.eval σ).extractLsb' 0 2)).value y

/-- The request to a device. -/
def toDevice (σ : Nat → Bool) : DMemReq := ⟨mreqA.eval σ, mreqD.eval σ, mreqS.eval σ, mreqW.on σ⟩

/-- The program waits for a device. -/
def Waits (σ : Nat → Bool) (A B : Bank) (ik : List (Word × Word)) (W : BitVec 30) (c : MulticycleState) : Prop :=
  ∀ y, ∃ c', multicycleDbusResp c y c' ∧ Ends ik c' W (after σ A B (answer' σ y))

/-- **Where the specification is**: `W` is the next instruction after those in the finish stage. -/
inductive Core (σ : Nat → Bool) (A B : Bank) (ik : List (Word × Word)) (c : MulticycleState) (d : List (Option Word)) (W : BitVec 30) : Prop where
  /-- It has done them all. -/
  | rest (h : doneW0.on σ → loads.on σ = false) (h' : device.on σ → gotM.on σ) (free : holds.on σ = false)
    (e : c = ready (W ++ 0#2) (regsOf' (after σ A B ((ended end0).eval σ))))
  /-- It will do them when the load has its answer. -/
  | load (a : Word) (h : loads.on σ) (h' : asks.on σ) (hd : d = [some a])
    (e : ∀ ⦃y i ik' d dk⦄, ik ⊆ ik' → (a, y) ∈ dk →
      Goes (st c i ik' d dk) [] (st (ready (W ++ 0#2) (regsOf' (after σ A B (answer' σ y)))) i ik' d dk))
  /-- A device has not got the request yet. -/
  | sends (h : device.on σ) (h' : sentM.on σ = false) (c' : MulticycleState)
    (e : ∀ ⦃i ik' d dk⦄, ik ⊆ ik' → Goes (st c i ik' d dk) [.output ↑"mmio_req" ⟨_, toDevice σ⟩] (st c' i ik' d dk))
    (w : Waits σ A B ik W c')
  /-- A device has not answered yet. -/
  | waits (h : device.on σ) (h' : sentM.on σ) (h'' : gotM.on σ = false) (w : Waits σ A B ik W c)

/-- The answers of the data memory that are still to come. -/
def DBus (σ : Nat → Bool) (d : List (Option Word)) : Prop := if asks.on σ then ∃ o, d = [o] else d = []

/-- An event, if there is a handshake. -/
def event (v r : Exp 1) (σ : Nat → Bool) (e : IOEvent String) : Trace String := if v.on σ && r.on σ then [e] else []

abbrev dresp (σ : Nat → Bool) : Trace String := event drespV drespR σ (.input ↑"dbus_resp" ⟨Word, drespD.eval σ⟩)
abbrev mresp (σ : Nat → Bool) : Trace String := event mrespV mrespR σ (.input ↑"mmio_resp" ⟨Word, mrespD.eval σ⟩)
abbrev mreq (σ : Nat → Bool) : Trace String := event mreqV mreqR σ (.output ↑"mmio_req" ⟨DMemReq, toDevice σ⟩)

theorem Ends.mono {ik ik' : List (Word × Word)} {c W Y} (h : Ends ik c W Y) (s : ik ⊆ ik') : Ends ik' c W Y :=
  fun _ _ _ _ s' => h (List.Subset.trans s s')

theorem Waits.mono {ik ik' : List (Word × Word)} {c W} (h : Waits σ A B ik W c) (s : ik ⊆ ik') : Waits σ A B ik' W c :=
  fun y => (h y).imp fun _ h => ⟨h.1, h.2.mono s⟩

variable {ik ik' : List (Word × Word)} {c : MulticycleState} {i d : List (Option Word)} {dk : List (Word × Word)} {W : BitVec 30}

/-- **The answers of the memories, when the finish stage moves on.** -/
theorem answers_moves (f : Finishing σ) (l : Flow σ) (b : DBus σ d) (s : Core σ A B ik c d W) (more : ik ⊆ ik') (hm : moves.on σ) :
    ∃ dk', Goes (st c i ik' d dk) (dresp σ ++ (mresp σ ++ mreq σ)) (st (ready (W ++ 0#2) (regsOf' (after σ A B (first σ)))) i ik' [] dk') := by
  have m := f.moves
  have r := f.drespR
  have none : mresp σ = [] ∧ mreq σ = [] := by
    have := f.mrespR
    have := f.mreqV
    have := l.waits
    have := l.sent
    simp only [event]
    grind
  have asked : dresp σ = if asks.on σ then [.input ↑"dbus_resp" ⟨Word, drespD.eval σ⟩] else [] := by
    have := l.takes
    have := l.asked
    simp only [event]
    grind
  rw [none.1, none.2, asked]
  unfold DBus at b
  cases s with
  | rest h h' _ e =>
    have : after σ A B ((ended end0).eval σ) = after σ A B (first σ) := by
      funext r
      simp only [after, first]
      grind
    rw [e, this]
    split
    · obtain ⟨o, rfl⟩ := by simpa [*] using b
      exact ⟨_, dbus_resp⟩
    · obtain rfl : d = [] := by simpa [*] using b
      exact ⟨_, .refl⟩
  | load a h h' hd e =>
    subst hd
    rw [ite_eq_left h', first, ite_eq_left h, f.got]
    exact ⟨_, dbus_resp.andThen (e more (by simp))⟩
  | sends h h' => grind [l.waits, l.sent]
  | waits h h' h'' => grind [l.waits]

/-- **The answers of the memories, when the finish stage waits.** -/
theorem answers_waits (f : Finishing σ) (f' : Finishing σ') (l : Flow σ) (b : DBus σ d) (s : Core σ A B ik c d W) (more : ik ⊆ ik')
    (hm : moves.on σ = false) (hl : leave.on σ = false) (t : Flows σ σ') (hr : ∀ r, reg σ' A' B' r = reg σ A B r)
    (free : holds.on σ → device.on σ) :
    ∃ c', Goes (st c i ik' d dk) (dresp σ ++ (mresp σ ++ mreq σ)) (st c' i ik' d dk) ∧ Core σ' A' B' ik' c' d W ∧ DBus σ' d := by
  have m := f.moves
  have none : dresp σ = [] := by
    have := f.drespR
    have := l.takes
    simp only [event]
    grind
  have an : answers σ = (mrespV.on σ && (device.on σ && sentM.on σ && !gotM.on σ)) := by rw [answers, f.mrespR]
  have me : mresp σ = if answers σ then [.input ↑"mmio_resp" ⟨Word, mrespD.eval σ⟩] else [] := rfl
  have mq : mreq σ = if device.on σ && !sentM.on σ && mreqR.on σ then [.output ↑"mmio_req" ⟨DMemReq, toDevice σ⟩] else [] := by
    simp only [event, f.mreqV]
  obtain ⟨-, -, -, b₀, -, t₀, -, f₀, -, lo, wr, sz, da, by', -⟩ := t.waits hl
  have w₀ := t.doneW₀
  have as := t.asked
  have de := t.device
  have ho := t.holds
  have se := t.sentM
  have go := t.gotM
  have dn := t.done₀
  have e₁ : (ended end1).eval σ' = (ended end1).eval σ := by
    obtain ⟨d₁, -, -, -, b₁, -, t₁, -, f₁, -⟩ := t.waits hl
    rw [f'.end₁, f.end₁, d₁, b₁, t₁, f₁]
  have af := after_waits (A' := A') (B' := B') t hl hm hr e₁
  simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, Bool.true_and] at w₀ as de ho se go dn
  have lds : loads.on σ' = loads.on σ := by rw [f'.loads, f.loads, lo, de]
  have bus : DBus σ' d := by simpa only [DBus, as] using b
  have same (h : answers σ = false) : (∀ y, answer' σ' y = answer' σ y) ∧ toDevice σ' = toDevice σ := by
    rw [h] at dn
    simp only [answer', toDevice, f.mreqA, f'.mreqA, f.mreqD, f'.mreqD, f.mreqS, f'.mreqS, f.mreqW, f'.mreqW, sz, dn, da, by', wr,
      Bool.false_eq_true, ite_false, implies_true, and_self]
  rw [none, me, mq]
  cases s with
  | rest h h' fr e =>
    have ha : answers σ = false := by grind
    have q : (device.on σ && !sentM.on σ) = false := by grind [l.sent]
    simp only [ha, q, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    refine ⟨c, .refl, .rest (by grind) (by grind) (by grind) ?_, bus⟩
    simp only [ha, Bool.false_eq_true, ite_false] at dn
    rw [e, af, f'.end₀, f.end₀, b₀, t₀, f₀, dn]
  | load a h h' hd e =>
    have nd : device.on σ = false := by
      have := f.loads
      simp_all
    have ha : answers σ = false := by simp [an, nd]
    simp only [ha, nd, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    refine ⟨c, .refl, .load a (lds.trans h) (as.trans h') hd fun y i ik' d dk s k => ?_, bus⟩
    rw [af, (same ha).1]
    exact e (List.Subset.trans more s) k
  | sends h h' c' e w =>
    have ha : answers σ = false := by grind
    simp only [ha, h, h', Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, List.nil_append]
    have w' : Waits σ' A' B' ik' W c' := by simpa only [Waits, af, (same ha).1] using w.mono more
    split
    · exact ⟨c', e more, .waits (by grind) (by grind [f.mreqV]) (by grind [l.sent]) w', bus⟩
    · refine ⟨c, .refl, .sends (by grind) (by grind [f.mreqV]) c' (fun i ik' d dk s => ?_) w', bus⟩
      rw [(same ha).2]
      exact e (List.Subset.trans more s)
  | waits h h' h'' w =>
    simp only [h, h', Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append]
    cases ha : answers σ
    · refine ⟨c, .refl, .waits (by grind) (by grind) (by grind) ?_, bus⟩
      simpa only [Waits, af, (same ha).1] using w.mono more
    · obtain ⟨c', hc, e⟩ := w (mrespD.eval σ)
      refine ⟨_, (device_resp hc).andThen (e more), .rest (by grind [f'.loads]) (by grind) (by grind) ?_, bus⟩
      obtain ⟨b, t⟩ := l.plain h
      simp only [ha, ite_true] at dn
      rw [af, f'.end₀, b₀, t₀, b, t, no_shift, dn, f.gotDev]
      rfl

end Graphiti.AtomicActions.Rv32.Dual
