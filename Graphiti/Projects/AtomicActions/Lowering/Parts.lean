/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Instance
import Graphiti.Projects.AtomicActions.Primitives.Client
import Graphiti.Projects.AtomicActions.Primitives.Fifo
import Graphiti.Projects.AtomicActions.Lowering.Gates

/-!
# Circuits for common parts

- `Queue.rtl w`: a queue of one place, for values of `w` bits; `Queue.rtl w (some x)` starts
  with the value `x`.
- `Client.rtl q t a`: one transaction with the outside, with a question of `q` bits, a note
  of `t` bits and an answer of `a` bits.

Each is proved once, for every width and every type that the bits stand for (`dec`).

## The queue

Its matrix is `CM.outputsFirst`: a full queue takes a new value in the cycle that empties
it, so `deq` comes before `enq`.
-/

namespace Graphiti.AtomicActions.Lowering

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

namespace Queue

structure Wires (w : Nat) where
  (enqValid : BitVec 1) (enqReady : BitVec 1) (enqData : BitVec w)
  (deqValid : BitVec 1) (deqReady : BitVec 1) (deqData : BitVec w)

variable {T : Type} {n : String} {w : Nat} {dec : BitVec w → T}

def pins (n : String) (dec : BitVec w → T) : Pinout (Wires w) where
  ports := [("clk", .input, 1), ("enq_valid", .input, 1), ("enq_ready", .output, 1),
    ("enq_data", .input, w), ("deq_valid", .output, 1), ("deq_ready", .input, 1),
    ("deq_data", .output, w)]
  clock := "clk"
  read r := ⟨r "enq_valid" 1, r "enq_ready" 1, r "enq_data" w, r "deq_valid" 1, r "deq_ready" 1,
    r "deq_data" w⟩
  ins := [⟨port n "enq", T, Wires.enqValid, Wires.enqReady, fun v => dec v.enqData⟩]
  outs := [⟨port n "deq", T, Wires.deqValid, Wires.deqReady, fun v => dec v.deqData⟩]

theorem pins_fit : (pins n dec).Fits (fifo T n) := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-- A "full" bit and a register. -/
def machine (w : Nat) (x : Option (BitVec w) := none) : Machine (Wires w) (BitVec 1 × BitVec w) where
  start r := held r.1 r.2 = x.toList
  wires r v := v.enqReady = ~~~r.1 ||| v.deqReady ∧ v.deqValid = r.1 ∧ v.deqData = r.2
  next r v := (if v.enqReady = 1#1 then v.enqValid else r.1,
    if v.enqReady = 1#1 then v.enqData else r.2)

theorem machine_obeys {x : Option (BitVec w)} : (machine w x).Obeys
    (fifoFrom (x.toList.map dec) n) .outputsFirst (pins n dec) fun r q => q = held r.1 (dec r.2) :=
  .of_one (pins n dec).handshakes (fun r (hr : held r.1 r.2 = x.toList) =>
      ⟨_, rfl, by rw [← hr]; unfold held; split <;> rfl⟩)
    (fun _ => .refl _)
    (fun v => by
      simp only [CM.Admissible, Pinout.handshakes, pins, List.filter_cons, List.filter_nil]
      split <;> split <;> simp [Ev.ref, CM.outputsFirst])
    (by simp [pins, Pinout.refs, CM.outputsFirst]) (by simp [pins, Pinout.refs]) (by
      rintro ⟨f, x⟩ ⟨ev, er, ed, dv, dr, dd⟩ _ ⟨h₁, h₂, h₃⟩ rfl
      dsimp only at h₁ h₂ h₃
      subst h₁ h₂ h₃
      rcases bit_cases dv with rfl | rfl <;> rcases bit_cases dr with rfl | rfl <;>
        rcases bit_cases ev with rfl | rfl <;>
        simp [machine, Pinout.handshakes, pins, held])

def rtl (w : Nat) (x : Option (BitVec w) := none) : YosysModule where
  name := "queue"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"enq_valid", .input, [.net 3]⟩,
    ⟨"enq_ready", .output, [.net 4]⟩, ⟨"enq_data", .input, bus w 8⟩,
    ⟨"deq_valid", .output, [.net 5]⟩, ⟨"deq_ready", .input, [.net 6]⟩,
    ⟨"deq_data", .output, bus w (8 + w)⟩]
  cells := [
    ⟨"empty", .unary .not false 1 1 [.net 5] [.net 7]⟩,
    ⟨"ready", .binary .or false false 1 1 1 [.net 7] [.net 6] [.net 4]⟩,
    ⟨"full_reg", .dffe 1 true true [.net 2] [.net 3] [.net 4] [.net 5]⟩,
    ⟨"data_reg", .dffe w true true [.net 2] (bus w 8) [.net 4] (bus w (8 + w))⟩]
  inits := match x with
    | none => [(5, false)]
    | some x => (5, true) :: (List.range w).map fun k => (8 + w + k, x.getLsbD k)
  netnames := []

theorem rtl_starts {env} {x : Option (BitVec w)} (hv : (rtl w x).valid env) :
    held (evalBitsW env 0 1 [.net 5]) (evalBitsW env 0 w (bus w (8 + w))) = x.toList := by
  have h := hv.1
  cases x with
  | none =>
    simp only [rtl, List.forall_mem_singleton] at h
    simp [held, evalBitsW_singleton, h]
  | some x =>
    simp only [rtl, List.forall_mem_cons, List.forall_mem_map, List.mem_range] at h
    have : evalBitsW env 0 w (bus w (8 + w)) = x := by
      apply BitVec.eq_of_getLsbD_eq
      intro k hk
      rw [evalBitsW_getLsbD]
      simp [bus, hk, h.2 k hk]
    simp [held, evalBitsW_singleton, h.1, this]

theorem rtl_computes {x : Option (BitVec w)} :
    Computes (rtl w x) (pins n dec) (machine w x) := by
  intro env hv
  refine ⟨fun t => ((rtl w x).portSig env "deq_valid" 1 t, (rtl w x).portSig env "deq_data" w t),
    rtl_starts hv, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, machine, Pinout.view, pins]
  simp only [h]
  trivial

/-- The circuit follows the queue. -/
theorem rtl_tracks_from {env} {x : Option (BitVec w)} (hv : (rtl w x).valid env) :
    ∃ Inv, Tracks (fifoFrom (x.toList.map dec) n) .outputsFirst
      (fun t => (pins n dec).handshakes ((pins n dec).view (rtl w x) env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

theorem rtl_tracks {env} (hv : (rtl w).valid env) : ∃ Inv, Tracks (fifo T n) .outputsFirst
    (fun t => (pins n dec).handshakes ((pins n dec).view (rtl w) env t)) Inv :=
  rtl_tracks_from hv

end Queue

/-! ## The client -/

namespace Client

structure Wires (q t a : Nat) where
  (sendValid : BitVec 1) (sendReady : BitVec 1) (sendAsk : BitVec q) (sendNote : BitVec t)
  (reqValid : BitVec 1) (reqReady : BitVec 1) (reqAsk : BitVec q)
  (respValid : BitVec 1) (respReady : BitVec 1) (respData : BitVec a)
  (recvValid : BitVec 1) (recvReady : BitVec 1) (recvNote : BitVec t) (recvData : BitVec a)

variable {Q T A : Type} {n : String} {q t a : Nat} {dq : BitVec q → Q} {dt : BitVec t → T}
  {da : BitVec a → A}

def pins (n : String) (dq : BitVec q → Q) (dt : BitVec t → T) (da : BitVec a → A) :
    Pinout (Wires q t a) where
  ports := [("clk", .input, 1), ("send_valid", .input, 1), ("send_ready", .output, 1),
    ("send_ask", .input, q), ("send_note", .input, t), ("req_valid", .output, 1),
    ("req_ready", .input, 1), ("req_ask", .output, q), ("resp_valid", .input, 1),
    ("resp_ready", .output, 1), ("resp_data", .input, a), ("recv_valid", .output, 1),
    ("recv_ready", .input, 1), ("recv_note", .output, t), ("recv_data", .output, a)]
  clock := "clk"
  read r := ⟨r "send_valid" 1, r "send_ready" 1, r "send_ask" q, r "send_note" t, r "req_valid" 1,
    r "req_ready" 1, r "req_ask" q, r "resp_valid" 1, r "resp_ready" 1, r "resp_data" a,
    r "recv_valid" 1, r "recv_ready" 1, r "recv_note" t, r "recv_data" a⟩
  ins := [⟨port n "send", Q × T, Wires.sendValid, Wires.sendReady,
      fun v => (dq v.sendAsk, dt v.sendNote)⟩,
    ⟨port n "resp", A, Wires.respValid, Wires.respReady, fun v => da v.respData⟩]
  outs := [⟨port n "req", Q, Wires.reqValid, Wires.reqReady, fun v => dq v.reqAsk⟩,
    ⟨port n "recv", T × A, Wires.recvValid, Wires.recvReady,
      fun v => (dt v.recvNote, da v.recvData)⟩]

theorem pins_fit : (pins n dq dt da).Fits (client Q T A n) :=
  ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-- One bit for each state but `idle`, and three registers. -/
structure Regs (q t a : Nat) where
  (asked : BitVec 1) (waiting : BitVec 1) (answered : BitVec 1)
  (ask : BitVec q) (note : BitVec t) (data : BitVec a)

def machine (q t a : Nat) : Machine (Wires q t a) (Regs q t a) where
  start r := r.asked = 0#1 ∧ r.waiting = 0#1 ∧ r.answered = 0#1
  wires r v := v.sendReady = ~~~(r.asked ||| r.waiting ||| r.answered) ∧ v.reqValid = r.asked ∧
    v.respReady = r.waiting ∧ v.recvValid = r.answered ∧ v.reqAsk = r.ask ∧ v.recvNote = r.note ∧
    v.recvData = r.data
  next r v := {
    asked := if r.asked = 1#1 then ~~~v.reqReady else v.sendValid &&& v.sendReady
    waiting := if r.waiting = 1#1 then ~~~v.respValid else r.asked &&& v.reqReady
    answered := if r.answered = 1#1 then ~~~v.recvReady else r.waiting &&& v.respValid
    ask := if v.sendReady = 1#1 then v.sendAsk else r.ask
    note := if v.sendReady = 1#1 then v.sendNote else r.note
    data := if r.waiting = 1#1 then v.respData else r.data }

def Rel (dq : BitVec q → Q) (dt : BitVec t → T) (da : BitVec a → A) (r : Regs q t a) :
    Client Q T A → Prop
  | .idle => r.asked = 0#1 ∧ r.waiting = 0#1 ∧ r.answered = 0#1
  | .asked x y => r.asked = 1#1 ∧ r.waiting = 0#1 ∧ r.answered = 0#1 ∧ x = dq r.ask ∧ y = dt r.note
  | .waiting y => r.asked = 0#1 ∧ r.waiting = 1#1 ∧ r.answered = 0#1 ∧ y = dt r.note
  | .answered y z => r.asked = 0#1 ∧ r.waiting = 0#1 ∧ r.answered = 1#1 ∧ y = dt r.note ∧
      z = da r.data

/-- At most one method is used in a cycle, so there is no order to choose. -/
theorem machine_obeys : (machine q t a).Obeys (client Q T A n) .top (pins n dq dt da)
    (Rel dq dt da) where
  start _ hr := ⟨.idle, rfl, hr⟩
  ordered _ := ⟨_, .refl _, List.pairwise_of_forall fun _ _ => trivial⟩
  cycle := by
    rintro ⟨f, g, h, x, y, z⟩ ⟨sv, sr, sa, sn, rv, rr, ra, pv, pr, pd, cv, cr, cn, cd⟩ s tr hw hr hp -
    simp only [machine] at hw
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hw
    cases s <;> simp only [Rel] at hr
    · obtain ⟨rfl, rfl, rfl⟩ := hr
      rcases bit_cases sv with rfl | rfl <;>
        simp [Pinout.handshakes, pins] at hp <;> subst hp
      · exact ⟨_, .refl, by simp [Rel, machine]⟩
      · exact ⟨.asked (dq sa) (dt sn), .batch (b := [_]) (by simp), by simp [Rel, machine]⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
      rcases bit_cases rr with rfl | rfl <;>
        simp [Pinout.handshakes, pins] at hp <;> subst hp
      · exact ⟨_, .refl, by simp [Rel, machine]⟩
      · exact ⟨.waiting _, .batch (b := [_]) (by simp; rfl), by simp [Rel, machine]⟩
    · obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
      rcases bit_cases pv with rfl | rfl <;>
        simp [Pinout.handshakes, pins] at hp <;> subst hp
      · exact ⟨_, .refl, by simp [Rel, machine]⟩
      · exact ⟨.answered _ (da pd), .batch (b := [_]) (by simp; rfl), by simp [Rel, machine]⟩
    · obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hr
      rcases bit_cases cr with rfl | rfl <;>
        simp [Pinout.handshakes, pins] at hp <;> subst hp
      · exact ⟨_, .refl, by simp [Rel, machine]⟩
      · exact ⟨.idle, .batch (b := [_]) (by simp), by simp [Rel, machine]⟩

def rtl (q t a : Nat) : YosysModule where
  name := "client"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"send_valid", .input, [.net 3]⟩,
    ⟨"send_ready", .output, [.net 4]⟩, ⟨"send_ask", .input, bus q 30⟩,
    ⟨"send_note", .input, bus t (30 + q)⟩, ⟨"req_valid", .output, [.net 5]⟩,
    ⟨"req_ready", .input, [.net 6]⟩, ⟨"req_ask", .output, bus q (30 + q + t)⟩,
    ⟨"resp_valid", .input, [.net 7]⟩, ⟨"resp_ready", .output, [.net 8]⟩,
    ⟨"resp_data", .input, bus a (30 + q + t + q + t)⟩, ⟨"recv_valid", .output, [.net 9]⟩,
    ⟨"recv_ready", .input, [.net 10]⟩, ⟨"recv_note", .output, bus t (30 + q + t + q)⟩,
    ⟨"recv_data", .output, bus a (30 + q + t + q + t + a)⟩]
  cells := [
    ⟨"early", .binary .or false false 1 1 1 [.net 5] [.net 8] [.net 20]⟩,
    ⟨"busy", .binary .or false false 1 1 1 [.net 20] [.net 9] [.net 21]⟩,
    ⟨"idle", .unary .not false 1 1 [.net 21] [.net 4]⟩,
    ⟨"send", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 11]⟩,
    ⟨"req", .binary .and false false 1 1 1 [.net 5] [.net 6] [.net 12]⟩,
    ⟨"resp", .binary .and false false 1 1 1 [.net 8] [.net 7] [.net 13]⟩,
    ⟨"no_req", .unary .not false 1 1 [.net 6] [.net 14]⟩,
    ⟨"no_resp", .unary .not false 1 1 [.net 7] [.net 15]⟩,
    ⟨"no_recv", .unary .not false 1 1 [.net 10] [.net 16]⟩,
    ⟨"asked_next", .mux 1 [.net 11] [.net 14] [.net 5] [.net 17]⟩,
    ⟨"waiting_next", .mux 1 [.net 12] [.net 15] [.net 8] [.net 18]⟩,
    ⟨"answered_next", .mux 1 [.net 13] [.net 16] [.net 9] [.net 19]⟩,
    ⟨"asked_reg", .dff 1 true [.net 2] [.net 17] [.net 5]⟩,
    ⟨"waiting_reg", .dff 1 true [.net 2] [.net 18] [.net 8]⟩,
    ⟨"answered_reg", .dff 1 true [.net 2] [.net 19] [.net 9]⟩,
    ⟨"ask_reg", .dffe q true true [.net 2] (bus q 30) [.net 4] (bus q (30 + q + t))⟩,
    ⟨"note_reg", .dffe t true true [.net 2] (bus t (30 + q)) [.net 4] (bus t (30 + q + t + q))⟩,
    ⟨"data_reg", .dffe a true true [.net 2] (bus a (30 + q + t + q + t)) [.net 8]
      (bus a (30 + q + t + q + t + a))⟩]
  inits := [(5, false), (8, false), (9, false)]
  netnames := []

theorem rtl_computes : Computes (rtl q t a) (pins n dq dt da) (machine q t a) := by
  intro env hv
  let sig := (rtl q t a).portSig env
  refine ⟨fun k => ⟨sig "req_valid" 1 k, sig "resp_ready" 1 k, sig "recv_valid" 1 k,
    sig "req_ask" q k, sig "recv_note" t k, sig "recv_data" a k⟩,
    ⟨evalBitsW_zero_of_inits ((rtl q t a).portBits "req_valid") 0#1 hv,
      evalBitsW_zero_of_inits ((rtl q t a).portBits "resp_ready") 0#1 hv,
      evalBitsW_zero_of_inits ((rtl q t a).portBits "recv_valid") 0#1 hv⟩, fun k => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, sig, machine, Pinout.view, pins]
  simp only [h, gate_mux]
  trivial

/-- The circuit follows the client. -/
theorem rtl_tracks {env} (hv : (rtl q t a).valid env) : ∃ Inv, Tracks (client Q T A n) .top
    (fun k => (pins n dq dt da).handshakes ((pins n dq dt da).view (rtl q t a) env k)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Client

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Queue.rtl_tracks
#print axioms Graphiti.AtomicActions.Lowering.Client.rtl_tracks
