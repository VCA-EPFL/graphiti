/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickFlow

/-!
# The 200 MHz processor: the finish stage and the specification

`Core'` says where the specification is, as in `Program.lean`, but the registers `Y` before the finish stage come from outside,
and data addresses with the same `cut` are one place of the memory.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering Module
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)
open Exp (rep)

variable {σ σ' σ'' : Nat → Bool} {x y : Item} {Y : BitVec 5 → Word} {cut : Word → Word}
variable {ik ik' : List (Word × Word)} {c : MulticycleState} {i d : List (Option Word)} {dk : List (Word × Word)} {W : BitVec 30}

set_option maxRecDepth 100000

/-! ## The registers after the finish stage -/

/-- The registers in the next cycle. -/
abbrev regs' (σ : Nat → Bool) (Y : BitVec 5 → Word) : BitVec 5 → Word := if moves.on σ then after' σ Y (first' σ) else Y

theorem after_zero' (l : Flow' σ) (h : Y 0#5 = 0#32) {d : Word} : after' σ Y d 0#5 = 0#32 := by
  obtain ⟨h₀, h₁⟩ := l.dest
  simp only [after']
  rw [ite_eq_right (fun h => h₁ h.1 h.2), ite_eq_right (fun h => h₀ h.1 h.2), h]

/-- The finish stage waits. -/
theorem waits_same (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (hm : moves.on σ = false) :
    leave.on σ = false ∧ (∀ d, after' σ' Y d = after' σ Y d) ∧ ((answers σ) = false → (ended end0).eval σ' = (ended end0).eval σ) := by
  have t := steps h
  have w := wires h
  have w' := wires h'
  have f := finishes' h
  have hl : leave.on σ = false := by grind [w.moves, w.leave]
  obtain ⟨d₀, d₁, r₀, r₁, b₀, b₁, t₀, t₁, f₀, f₁, -⟩ := f
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true] at w₀ w₁ d₀ d₁ r₀ r₁ b₀ b₁ t₀ t₁ f₀ f₁
  refine ⟨hl, fun d => ?_, fun a => ?_⟩
  · funext r
    simp only [after', w₀, w₁, r₀, r₁, w'.end₁, w.end₁, d₁, b₁, Exp.bit_inj.mpr t₁, Exp.bit_inj.mpr f₁]
  · simp only [w'.end₀, w.end₀, d₀, b₀, Exp.bit_inj.mpr t₀, Exp.bit_inj.mpr f₀, a, Bool.false_eq_true, ite_false]

/-- It is empty in the next cycle. -/
theorem after_empty' (h : ∀ l ∈ lines, l.At σ σ') (hm : moves.on σ) (e : leave.on σ → alive.on σ = false) (d : Word) : after' σ' Y d = Y := by
  have t := steps h
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  have e : doneW0.on σ' = false ∧ doneW1.on σ' = false := by grind
  funext r
  simp [after', e]

/-- The pair comes to the finish stage. -/
theorem after_pair' (h : ∀ l ∈ lines, l.At σ σ') (k : Kinds' σ x y) (hl : leave.on σ) (ha : alive.on σ) (d : Word) : after' σ' Y d =
    if run1.on σ && !wrongFirst.on σ then write (write Y x.insn d) y.insn ((ended end1).eval σ') else write Y x.insn d := by
  have t := steps h
  have f := finishes' h
  have r₀ := f.rd₀
  have r₁ := f.rd₁
  have w₀ := t.doneW₀
  have w₁ := t.doneW₁
  simp only [hl, ha, ite_true, Bool.true_and, k.writes₀, k.writes₁] at w₀ w₁ r₀ r₁
  funext r
  rw [after', w₀, w₁, r₀, r₁, k.rd₀, k.rd₁]
  cases run1.on σ <;> cases wrongFirst.on σ <;> simp [write]

/-! ## The state of the specification -/

/-- With more known words, the program goes from `c` to `W` without a use of a port. -/
def Ends' (cut : Word → Word) (ik : List (Word × Word)) (c : MulticycleState) (W : BitVec 30) (Z : BitVec 5 → Word) : Prop :=
  ∀ ⦃i ik' d dk⦄, ik ⊆ ik' → Goes (Dual.st c i ik' d dk) [] (Dual.st (ready (W ++ 0#2) (regsOf' Z)) i ik' d dk) cut

/-- The program waits for a device. -/
def Later (cut : Word → Word) (σ : Nat → Bool) (Y : BitVec 5 → Word) (ik : List (Word × Word)) (W : BitVec 30) (c : MulticycleState) : Prop :=
  ∀ y, ∃ c', multicycleDbusResp c y c' ∧ Ends' cut ik c' W (after' σ Y (answer' σ y))

/-- **Where the specification is**: `W` is the next instruction after those in the finish stage. -/
inductive Core' (cut : Word → Word) (σ : Nat → Bool) (Y : BitVec 5 → Word) (ik : List (Word × Word)) (c : MulticycleState) (d : List (Option Word)) (W : BitVec 30) :
    Prop where
  /-- It has done them all. -/
  | rest (h : doneW0.on σ → loads.on σ = false) (h' : device.on σ → gotM.on σ)
    (e : c = ready (W ++ 0#2) (regsOf' (after' σ Y ((ended end0).eval σ))))
  /-- It will do them when the load has its answer. -/
  | load (a : Word) (h : loads.on σ) (h' : asks.on σ) (hd : d = [some a])
    (e : ∀ ⦃y i ik' d dk⦄, ik ⊆ ik' → (a, y) ∈ dk →
      Goes (Dual.st c i ik' d dk) [] (Dual.st (ready (W ++ 0#2) (regsOf' (after' σ Y (answer' σ y)))) i ik' d dk) cut)
  /-- A device has not got the request yet. -/
  | sends (h : device.on σ) (h' : sentM.on σ = false) (c' : MulticycleState)
    (e : ∀ ⦃i ik' d dk⦄, ik ⊆ ik' → Goes (Dual.st c i ik' d dk) [.output ↑"mmio_req" ⟨_, toDevice σ⟩] (Dual.st c' i ik' d dk) cut)
    (w : Later cut σ Y ik W c')
  /-- A device has not answered yet. -/
  | waits (h : device.on σ) (h' : sentM.on σ) (h'' : gotM.on σ = false) (w : Later cut σ Y ik W c)

theorem Ends'.mono {c W} {Z : BitVec 5 → Word} (h : Ends' cut ik c W Z) (s : ik ⊆ ik') : Ends' cut ik' c W Z :=
  fun _ _ _ _ s' => h (List.Subset.trans s s')

theorem Later.mono {c W} (h : Later cut σ Y ik W c) (s : ik ⊆ ik') : Later cut σ Y ik' W c :=
  fun y => (h y).imp fun _ h => ⟨h.1, h.2.mono s⟩

/-- The program jumped to an address that is not a multiple of 4: nothing happens any more. -/
def Stuck' (σ : Nat → Bool) : Prop := holds.on σ ∧ device.on σ = false ∧ crooked.on σ

/-- The word of a device. -/
theorem device_word (h : ∀ l ∈ lines, l.At σ σ') : (taken gotDev).eval σ = answer' σ (mrespD.eval σ) := by
  have p := (parts h).2.2.2.2.2.2.2.2.2.1
  have g := kept h (g := finish) [794, 4401, 4400, 11, 4700, 4701, 4741] (by simp only [Fast.lines, List.mem_append]; grind [in_old]) (by decide +kernel)
  simp only [loads', List.forall_mem_cons] at p
  have l := p.1
  sift [finish, ending, takes] at g
  have r : ∀ (k : Nat) (a b : Exp 1), (rep k a &&& rep k b).eval σ = (rep k (a &&& b)).eval σ := fun k a b => by
    simp only [Exp.eval_and, Exp.eval_rep, Exp.on_and]
    cases a.on σ <;> cases b.on σ <;> simp
  refine (takes_eq (σ' := σ') (d := mrespD) (f := sizeM) (o := done0.part 0 2) (a := 0#32) (r := 0#5) ?_).trans (by simp only [answer', Exp.eval_part])
  simp only [takes, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, g⟩ := g
  refine ⟨g, ?_⟩
  simpa only [Fast.loaded, Line.At, Exp.eval_cat, Exp.eval_mux, r] using l

/-- **The answers of the memories, when the finish stage moves on.** -/
theorem answers_moves' (h : ∀ l ∈ lines, l.At σ σ') (l : Flow' σ) (b : DBus σ d) (s : Core' cut σ Y ik c d W) (more : ik ⊆ ik') (hm : moves.on σ) :
    ∃ dk', Goes (Dual.st c i ik' d dk) (dresp σ ++ (mresp σ ++ mreq σ)) (Dual.st (ready (W ++ 0#2) (regsOf' (after' σ Y (first' σ)))) i ik' [] dk') cut := by
  have w := wires h
  have ld := l.data
  have m := w.moves
  have nh : holds.on σ = false := by grind [l.stop]
  have none : mresp σ = [] ∧ mreq σ = [] := by
    have := w.mrespR
    have := w.mreqV
    have := l.waits
    have := l.sent
    simp only [event]
    grind
  have asked : dresp σ = if asks.on σ then [.input ↑"dbus_resp" ⟨Word, drespD.eval σ⟩] else [] := by
    have := l.takes
    have := l.ready
    have := w.drespR
    simp only [event]
    grind
  have got : answer' σ (drespD.eval σ) = first' σ ∨ loads.on σ = false := by
    simp only [first']
    grind
  rw [none.1, none.2, asked]
  unfold DBus at b
  cases s with
  | rest h h' e =>
    have : after' σ Y ((ended end0).eval σ) = after' σ Y (first' σ) := by
      funext r
      simp only [after', first']
      grind
    rw [e, this]
    split
    · obtain ⟨o, rfl⟩ := by simpa [*] using b
      exact ⟨_, dbus_resp⟩
    · obtain rfl : d = [] := by simpa [*] using b
      exact ⟨_, .refl⟩
  | load a h h' hd e =>
    subst hd
    rw [ite_eq_left h', ← got.resolve_right (by simp [h])]
    exact ⟨_, dbus_resp.andThen (e more (by simp))⟩
  | sends h h' => grind [l.waits, l.sent]
  | waits h h' h'' => grind [l.waits]

/-- **The answers of the memories, when the finish stage waits.** -/
theorem answers_waits' (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (l : Flow' σ) (b : DBus σ d) (s : Core' cut σ Y ik c d W) (more : ik ⊆ ik')
    (hm : moves.on σ = false) : ∃ c', Goes (Dual.st c i ik' d dk) (dresp σ ++ (mresp σ ++ mreq σ)) (Dual.st c' i ik' d dk) cut ∧ Core' cut σ' Y ik' c' d W ∧ DBus σ' d := by
  have t := steps h
  have w := wires h
  have w' := wires h'
  have f := finishes' h
  obtain ⟨hl, af, ed⟩ := waits_same (Y := Y) h h' hm
  have none : dresp σ = [] := by
    have := w.drespR
    have := l.ready
    have := w.moves
    simp only [event]
    grind
  have an : answers σ = (mrespV.on σ && (device.on σ && sentM.on σ && !gotM.on σ)) := by rw [answers, w.mrespR]
  have me : mresp σ = if answers σ then [.input ↑"mmio_resp" ⟨Word, mrespD.eval σ⟩] else [] := rfl
  have mq : mreq σ = if device.on σ && !sentM.on σ && mreqR.on σ then [.output ↑"mmio_req" ⟨DMemReq, toDevice σ⟩] else [] := by
    simp only [event, w.mreqV]
  have b₀ := f.by₀
  have t₀ := f.turn₀
  have lo := f.isLoad
  have wr := f.write
  have sz := f.size
  have da := f.data
  have by' := f.bytes
  have dn := f.done₀
  have w₀ := t.doneW₀
  have as := t.asked
  have de := t.device
  have se := t.sentM
  have go := t.gotM
  simp only [hl, hm, Bool.false_eq_true, ite_false, Bool.not_false, Bool.and_true, Bool.true_and] at b₀ t₀ lo wr sz da by' dn w₀ as de se go
  have lds : loads.on σ' = loads.on σ := by rw [w'.loads, w.loads, lo, de]
  have bus : DBus σ' d := by simpa only [DBus, as] using b
  have same (h : answers σ = false) : (∀ y, answer' σ' y = answer' σ y) ∧ toDevice σ' = toDevice σ := by
    rw [h] at dn
    simp only [answer', toDevice, w.mreqA, w'.mreqA, w.mreqD, w'.mreqD, w.mreqS, w'.mreqS, w.mreqW, w'.mreqW, sz, dn, da, by', wr,
      Bool.false_eq_true, ite_false, implies_true, and_self]
  have mv := w.mreqV
  have sent := l.sent
  have ld := w.loads
  have dw := device_word h
  rw [none, me, mq]
  cases s with
  | rest h h' e =>
    have ha : answers σ = false := by grind
    have q : (device.on σ && !sentM.on σ) = false := by grind
    simp only [ha, q, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    exact ⟨c, .refl, .rest (by grind) (by grind) (by rw [e, af, ed ha]), bus⟩
  | load a h h' hd e =>
    have nd : device.on σ = false := by simp_all
    have ha : answers σ = false := by simp [an, nd]
    simp only [ha, nd, Bool.false_and, Bool.false_eq_true, ite_false, List.nil_append]
    refine ⟨c, .refl, .load a (lds.trans h) (as.trans h') hd fun y i ik' d dk s k => ?_, bus⟩
    rw [af, (same ha).1]
    exact e (List.Subset.trans more s) k
  | sends h h' c' e w =>
    have ha : answers σ = false := by grind
    simp only [ha, h, h', Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false, List.nil_append]
    have w' : Later cut σ' Y ik' W c' := by simpa only [Later, af, (same ha).1] using w.mono more
    split
    · exact ⟨c', e more, .waits (by grind) (by grind) (by grind) w', bus⟩
    · refine ⟨c, .refl, .sends (by grind) (by grind) c' (fun i ik' d dk s => ?_) w', bus⟩
      rw [(same ha).2]
      exact e (List.Subset.trans more s)
  | waits h h' h'' wt =>
    simp only [h, h', Bool.not_true, Bool.true_and, Bool.false_and, Bool.false_eq_true, ite_false, List.append_nil, List.nil_append]
    cases ha : answers σ
    · refine ⟨c, .refl, .waits (by grind) (by grind) (by grind) ?_, bus⟩
      simpa only [Later, af, (same ha).1] using wt.mono more
    · obtain ⟨c', hc, e⟩ := wt (mrespD.eval σ)
      refine ⟨_, (device_resp hc).andThen (e more), .rest (by grind [w'.loads]) (by grind) ?_, bus⟩
      obtain ⟨b, t, -⟩ := l.plain h
      simp only [ha, ite_true] at dn
      rw [af, w'.end₀, b₀, Exp.eval_bit (c := turn0), t₀, b, t, show BitVec.ofBool false = 0#1 from rfl, no_shift, dn, dw]

end Graphiti.AtomicActions.Rv32.Dual.Quick
