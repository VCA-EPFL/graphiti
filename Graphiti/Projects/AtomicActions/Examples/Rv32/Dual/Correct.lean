/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Cycle
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Rules

/-!
# Two instructions per cycle: the processor is correct

`Follow` relates the nets of a cycle to a state of the specification, and `cycle` is one step.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module

variable {σ σ' σ'' : Nat → Bool} {A B A' B' : Bank} {G G' : Groups} {ik : List (Word × Word)} {W : BitVec 30}
variable {c : MulticycleState} {i d : List (Option Word)} {dk : List (Word × Word)} {s : Generalized}

/-! ## One cycle -/

/-- The answer of the instruction memory that is still to come. -/
def IBus (σ : Nat → Bool) (i : List (Option Word)) : Prop :=
  i = if asked.on σ then [some ((askL.eval σ ++ 0#1) ++ 0#2), some ((askL.eval σ ++ 1#1) ++ 0#2)] else []

/-- **The specification is where the circuit is.** -/
def Follow (σ : Nat → Bool) (A B : Bank) (G : Groups) (s : Generalized) : Prop :=
  ∃ c i ik d dk, s = st c i ik d dk ∧ IBus σ i ∧ DBus σ d ∧ Flow σ ∧
    (Stuck σ ∨ ∃ W, Core σ A B ik c d W ∧ Place σ A B G ik W ∧ Banks σ A B ∧ Mirror σ)

abbrev iresp (σ : Nat → Bool) : Trace String :=
  event irespV irespR σ (.input ↑"ibus_resp" ⟨Word × Word, ((irespD.eval σ).extractLsb' 0 32, (irespD.eval σ).extractLsb' 32 32)⟩)
abbrev ireq (σ : Nat → Bool) : Trace String := event ireqV ireqR σ (.output ↑"ibus_req" ⟨Word, ireqA.eval σ⟩)

/-- Between the answer of the instruction memory and the next request. -/
abbrev data (σ : Nat → Bool) : Trace String := dresp σ ++ (mresp σ ++ mreq σ) ++ dreq σ

/-- **After an indirect jump to an address that is not a multiple of 4.** -/
theorem stuck_step (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (w : Flow σ) (b : DBus σ d) (s : Stuck σ) :
    data σ = [] ∧ DBus σ' d ∧ Flow σ' ∧ Stuck σ' := by
  obtain ⟨-, h₂, h₃, -, -, -, -, -, h₉, h₁₀⟩ := l.parts
  have f := finishing h₂
  have e := leaving h₃
  have t := flows h₁₀
  obtain ⟨hh, hd⟩ := s
  have hm : moves.on σ = false := by simp [f.moves, hh]
  have hl : leave.on σ = false := by simp [e.leave, hm]
  have ht : takesM.on σ = false := by
    by_contra h
    simp [(w.takes (by simpa using h)).2] at hh
  have an : answers σ = false := by simp [answers, f.mrespR, hd]
  refine ⟨by simp [data, event, f.drespR, f.mrespR, f.mreqV, e.dreqV, ht, hd, hm], ?_, flow_step e f (finishing l'.finish) t h₉ w (by simp [hl]), ?_, ?_⟩
  · simpa [DBus, t.asked, hl, hm] using b
  · simp [t.holds, hl, hh, an]
  · simp [t.device, hl, hd]

/-- **Nothing that counts leaves the execute stage.**  There can still be a load that nobody needs. -/
theorem commits_none (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (w : Flow σ) (b : Banks σ A B) (p : Place σ A B G ik W)
    (hm : moves.on σ) (no : ¬(leave.on σ ∧ alive.on σ)) {ik' : List (Word × Word)} :
    ∃ d' dk', Goes (st (ready (W ++ 0#2) (regsOf' (after σ A B (first σ)))) i ik' [] dk) (dreq σ)
      (st (ready (W ++ 0#2) (regsOf' (after σ A B (first σ)))) i ik' d' dk') ∧ DBus σ' d' ∧
      Core σ' A' B' ik' (ready (W ++ 0#2) (regsOf' (after σ A B (first σ)))) d' W := by
  obtain ⟨-, h₂, h₃, -, -, -, h₇, -, h₉, h₁₀⟩ := l.parts
  have f := finishing h₂
  have f' := finishing l'.finish
  have e := leaving h₃
  have t := flows h₁₀
  have regs := (reg_step h₇ l'.writing l.banks b w.dest).2
  simp only [hm, ite_true] at regs
  have af := after_empty (A' := A') (B' := B') t hm (fun h => by simpa [h] using no) regs
  have w₀ : doneW0.on σ' = false := by
    have := t.doneW₀
    grind
  have de : device.on σ' = false := by
    have := t.device
    grind
  have ho : holds.on σ' = false := by
    have := t.holds
    have := f.moves
    grind
  have as := t.asked
  have al := e.alive
  have lv := e.leave
  have dv := e.dreqV
  have quiet : (dreqV.on σ && dreqR.on σ) = false → asks.on σ' = false := by grind
  have loads : (dreqV.on σ && dreqR.on σ) = true → asks.on σ' ∧ dreqW.on σ = false := by
    intro hv
    have := f.bad
    have hg : goal.on σ = false := by grind
    obtain ⟨x, y, pr, -⟩ := p.here hg
    have pr := pr (by grind)
    have := (pr.stays (by grind)).2.2.2.2 (by grind)
    exact ⟨by grind, by simp [e.dreqW, pr.store, this.2.1]⟩
  have core : ∀ d', Core σ' A' B' ik' (ready (W ++ 0#2) (regsOf' (after σ A B (first σ)))) d' W :=
    fun d' => .rest (by simp [w₀]) (by simp [de]) ho (by rw [af])
  cases hv : dreqV.on σ && dreqR.on σ
  · exact ⟨[], dk, by simp only [event, hv]; exact .refl, by simp [DBus, quiet hv], core _⟩
  · simp only [event, hv, ite_true]
    exact ⟨_, _, dbus_load (loads hv).2, by simp [DBus, loads hv], core _⟩

/-- **The data memories and the instructions, in one cycle.** -/
theorem data_step (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (w : Flow σ) (b : DBus σ d) (co : Core σ A B ik c d W)
    (p : Place σ A B G ik W) (bk : Banks σ A B) (m : Mirror σ) (live : ¬Stuck σ) :
    ∃ c' d' dk', Goes (st c i (answered σ ik) d dk) (data σ) (st c' i (answered σ ik) d' dk') ∧ DBus σ' d' ∧ Flow σ' ∧
      (Stuck σ' ∨ ∃ W', Core σ' A' B' (answered σ ik) c' d' W' ∧ Place σ' A' B' G' (answered σ ik) W' ∧ Banks σ' A' B' ∧ Mirror σ') := by
  obtain ⟨-, h₂, h₃, -, -, h₆, h₇, -, h₉, h₁₀⟩ := l.parts
  have f := finishing h₂
  have f' := finishing l'.finish
  have e := leaving h₃
  have t := flows h₁₀
  obtain ⟨bk', regs⟩ := reg_step h₇ l'.writing l.banks bk w.dest
  obtain ⟨W', pl, pair, none⟩ := place_step l l' w bk m p
  have fl : Flow σ' := flow_step e f f' t h₉ w fun _ hr hg => by
    obtain ⟨x, y, h, -⟩ := p.here hg
    exact ⟨x, y, (h hr).toKinds⟩
  have rest : ∀ {c' d'}, Core σ' A' B' (answered σ ik) c' d' W' → ∃ W', Core σ' A' B' (answered σ ik) c' d' W' ∧
      Place σ' A' B' G' (answered σ ik) W' ∧ Banks σ' A' B' ∧ Mirror σ' := fun h => ⟨W', h, pl, bk', mirror_step h₆⟩
  cases hm : moves.on σ
  · have hl : leave.on σ = false := by simp [e.leave, hm]
    have e₁ := none (by simp [hl])
    obtain ⟨c', go, co', b'⟩ := answers_waits (i := i) (dk := dk) f f' w b co known_more hm hl t (fun r => by simpa [hm] using regs r)
      fun h => by simpa [Stuck, h] using live
    refine ⟨c', d, dk, ?_, b', fl, .inr (rest (e₁ ▸ co'))⟩
    simpa [data, dreq, event, e.dreqV, hm] using go
  · obtain ⟨dk', go⟩ := answers_moves (i := i) (dk := dk) f w b co known_more hm
    by_cases h : leave.on σ ∧ alive.on σ
    · obtain ⟨x, y, lv, e₁, e₂⟩ := pair h.1 h.2
      have : Commits σ σ' A' B' (answered σ ik) (ready (W ++ 0#2) (regsOf' lv.old)) W' := by
        rw [e₁, e₂]
        have j := lv.pair.jumpReg
        unfold goesTo
        cases hj : jumpReg.on σ
        · by_cases mem : is isLd x.insn || is isSt x.insn
          · refine lv.uses mem ?_
            have := f.bad
            have := e.alive
            grind
          · exact lv.plain (by simpa using mem) (j.symm.trans hj)
        · exact lv.jumps (j.symm.trans hj)
      obtain ⟨c', d', dk'', go', b', h⟩ := this i dk'
      exact ⟨c', d', dk'', go.andThen go', b', fl, h.imp_right rest⟩
    · have e₁ := none h
      obtain ⟨d', dk'', go', b', co'⟩ := commits_none (i := i) (dk := dk') (ik' := answered σ ik) l l' w bk p hm h
      exact ⟨_, d', dk'', go.andThen go', b', fl, .inr (rest (e₁ ▸ co'))⟩

/-- The two words of a request. -/
theorem words {p : BitVec 29} : p ++ 0#3 = p ++ 0#1 ++ 0#2 ∧ p ++ 0#3 + 4#32 = p ++ 1#1 ++ 0#2 := by
  have := p.isLt
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp only [BitVec.toNat_append, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
  · omega
  · have : p.toNat * 2 ^ 1 ||| 1 = p.toNat * 2 ^ 1 + 1 := by grind [Nat.shiftLeft_add_eq_or_of_lt (show 1 < 2 ^ 1 by decide) p.toNat, Nat.shiftLeft_eq]
    simp only [Nat.reduceMod, Nat.reducePow] at this ⊢
    omega

/-- **One cycle of the circuit is a run of the specification.** -/
theorem cycle (l : Lines σ σ' A B A' B' G G') (l' : After σ' σ'') (h : Follow σ A B G s) :
    ∃ s', Goes s (iresp σ ++ (data σ ++ ireq σ)) s' ∧ Follow σ' A' B' G' s' := by
  obtain ⟨c, i, ik, d, dk, rfl, ib, db, w, h⟩ := h
  have a := asking l.parts.2.2.2.1
  have first : ∃ i', Goes (st c i ik d dk) (iresp σ) (st c i' (answered σ ik) d dk) ∧
      i' = if asked.on σ && !back.on σ then i else [] := by
    have an := a.answer
    have tk := a.takes
    rw [IBus] at ib
    cases hb : back.on σ
    · refine ⟨i, ?_, by grind⟩
      simp only [answered, event, ← an, hb]
      exact .refl
    · have : asked.on σ := by grind
      simp only [this, ite_true] at ib
      simp only [answered, event, ← an, hb, ite_true, ib]
      exact ⟨[], ibus_resp, by simp⟩
  have last : ∀ {c d ik dk}, ∃ i', Goes (st c (if asked.on σ && !back.on σ then i else []) ik d dk) (ireq σ) (st c i' ik d dk) ∧ IBus σ' i' := by
    intro c d ik dk
    have va := a.valid
    have se := a.sends
    have wa := a.waits
    have li := a.line
    cases hs : sent.on σ
    · refine ⟨_, by simp only [event, ← se, hs]; exact .refl, ?_⟩
      simp only [IBus, wa, li, hs] at ib ⊢
      grind
    · have : (asked.on σ && !back.on σ) = false := by grind
      simp only [event, ← se, hs, this, ite_true]
      refine ⟨_, ibus_req, ?_⟩
      rw [a.addr, words.2, words.1]
      simp only [IBus, wa, li, hs, Bool.true_or, ite_true]
  obtain ⟨_, g₁, rfl⟩ := first
  by_cases st : Stuck σ
  · obtain ⟨none, b', fl, st'⟩ := stuck_step l l' w db st
    obtain ⟨i', g₃, ib'⟩ := last (c := c) (d := d) (ik := answered σ ik) (dk := dk)
    rw [none]
    exact ⟨_, g₁.andThen g₃, _, _, _, _, _, rfl, ib', b', fl, .inl st'⟩
  · obtain ⟨W, co, p, bk, m⟩ := h.resolve_left st
    obtain ⟨c', d', dk', g₂, b', fl, h'⟩ := data_step (i := if asked.on σ && !back.on σ then i else []) (dk := dk) l l' w db co p bk m st
    obtain ⟨i', g₃, ib'⟩ := last (c := c') (d := d') (ik := answered σ ik) (dk := dk')
    exact ⟨_, g₁.andThen (g₂.andThen g₃), _, _, _, _, _, rfl, ib', b', fl, h'⟩

/-! ## The pinout -/

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Pipeline (memPorts readReq)

structure Wires where
  (ireqValid : BitVec 1) (ireqReady : BitVec 1) (ireqAddr : Word)
  (irespValid : BitVec 1) (irespReady : BitVec 1) (irespData : BitVec 64)
  (dreqValid : BitVec 1) (dreqReady : BitVec 1) (dreq : DMemReq)
  (drespValid : BitVec 1) (drespReady : BitVec 1) (drespData : Word)
  (mreqValid : BitVec 1) (mreqReady : BitVec 1) (mreq : DMemReq)
  (mrespValid : BitVec 1) (mrespReady : BitVec 1) (mrespData : Word)

/-- One request to the instruction memory asks for two words: the one at `ibus_req_addr` is in the low half of the answer. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("ibus_req_valid", .output, 1), ("ibus_req_ready", .input, 1),
    ("ibus_req_addr", .output, 32), ("ibus_resp_valid", .input, 1), ("ibus_resp_ready", .output, 1),
    ("ibus_resp_data", .input, 64)] ++ memPorts "dbus" ++ memPorts "mmio"
  clock := "clk"
  read r := ⟨r "ibus_req_valid" 1, r "ibus_req_ready" 1, r "ibus_req_addr" 32,
    r "ibus_resp_valid" 1, r "ibus_resp_ready" 1, r "ibus_resp_data" 64,
    r "dbus_req_valid" 1, r "dbus_req_ready" 1, readReq r "dbus",
    r "dbus_resp_valid" 1, r "dbus_resp_ready" 1, r "dbus_resp_data" 32,
    r "mmio_req_valid" 1, r "mmio_req_ready" 1, readReq r "mmio",
    r "mmio_resp_valid" 1, r "mmio_resp_ready" 1, r "mmio_resp_data" 32⟩
  ins := [⟨↑"ibus_resp", Word × Word, Wires.irespValid, Wires.irespReady,
      fun v => (v.irespData.extractLsb' 0 32, v.irespData.extractLsb' 32 32)⟩,
    ⟨↑"dbus_resp", Word, Wires.drespValid, Wires.drespReady, Wires.drespData⟩,
    ⟨↑"mmio_resp", Word, Wires.mrespValid, Wires.mrespReady, Wires.mrespData⟩]
  outs := [⟨↑"ibus_req", Word, Wires.ireqValid, Wires.ireqReady, Wires.ireqAddr⟩,
    ⟨↑"dbus_req", DMemReq, Wires.dreqValid, Wires.dreqReady, Wires.dreq⟩,
    ⟨↑"mmio_req", DMemReq, Wires.mreqValid, Wires.mreqReady, Wires.mreq⟩]

theorem pins_fit : pins.Fits spec := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-- The order of the methods in a cycle. -/
def order : List (PortRef String) :=
  [.inp ↑"ibus_resp", .inp ↑"dbus_resp", .inp ↑"mmio_resp", .out ↑"mmio_req", .out ↑"dbus_req", .out ↑"ibus_req"]

/-- The handshakes in this order. -/
def offers (v : Wires) : List Offer :=
  [⟨v.irespReady, v.irespValid, .inp ↑"ibus_resp" ⟨Word × Word, (v.irespData.extractLsb' 0 32, v.irespData.extractLsb' 32 32)⟩⟩,
    ⟨v.drespReady, v.drespValid, .inp ↑"dbus_resp" ⟨Word, v.drespData⟩⟩, ⟨v.mrespReady, v.mrespValid, .inp ↑"mmio_resp" ⟨Word, v.mrespData⟩⟩,
    ⟨v.mreqValid, v.mreqReady, .out ↑"mmio_req" ⟨DMemReq, v.mreq⟩⟩, ⟨v.dreqValid, v.dreqReady, .out ↑"dbus_req" ⟨DMemReq, v.dreq⟩⟩,
    ⟨v.ireqValid, v.ireqReady, .out ↑"ibus_req" ⟨Word, v.ireqAddr⟩⟩]

/-- The wires, from the nets. -/
def wires (σ : Nat → Bool) : Wires where
  ireqValid := ireqV.eval σ
  ireqReady := ireqR.eval σ
  ireqAddr := ireqA.eval σ
  irespValid := irespV.eval σ
  irespReady := irespR.eval σ
  irespData := irespD.eval σ
  dreqValid := dreqV.eval σ
  dreqReady := dreqR.eval σ
  dreq := toMemory σ
  drespValid := drespV.eval σ
  drespReady := drespR.eval σ
  drespData := drespD.eval σ
  mreqValid := mreqV.eval σ
  mreqReady := mreqR.eval σ
  mreq := toDevice σ
  mrespValid := mrespV.eval σ
  mrespReady := mrespR.eval σ
  mrespData := mrespD.eval σ

theorem shown_event {v r : Exp 1} {e : Ev String} :
    ((Offer.mk (v.eval σ) (r.eval σ) e).shown).map Ev.toIO = event v r σ e.toIO := by
  have on : ∀ x : Exp 1, x.eval σ = 1#1 ↔ x.on σ = true := fun x => by rw [Exp.eval_bit]; cases x.on σ <;> simp
  simp only [Offer.shown, on, event, Bool.and_eq_true]
  split <;> rfl

theorem event_comm {v r : Exp 1} {e : IOEvent String} : event r v σ e = event v r σ e := by simp only [event, Bool.and_comm]

theorem offers_events : ((offers (wires σ)).flatMap Offer.shown).map Ev.toIO = iresp σ ++ (data σ ++ ireq σ) := by
  simp only [offers, List.flatMap_cons, List.flatMap_nil, List.map_append, wires, shown_event, List.append_nil, List.append_assoc]
  rw [event_comm (v := irespV), event_comm (v := drespV), event_comm (v := mrespV)]
  rfl

end Graphiti.AtomicActions.Rv32.Dual
