/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Instance
import Graphiti.Projects.AtomicActions.Primitives.Fifo

/-!
# Circuits for common parts

`queueRtl w`: a queue of one place, for values of `w` bits.  It is proved once, for every
width and every type that the bits stand for (`dec`).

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

/-- The calls that the wires show. -/
theorem handshakes_eq {v} :
    (pins n dec).handshakes v =
      (if v.deqValid = 1#1 ∧ v.deqReady = 1#1 then [.out (port n "deq") ⟨T, dec v.deqData⟩] else []) ++
        if v.enqValid = 1#1 ∧ v.enqReady = 1#1 then [.inp (port n "enq") ⟨T, dec v.enqData⟩] else [] := by
  simp only [Pinout.handshakes, pins, List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split <;> split <;> rfl

/-- A "full" bit and a register. -/
def machine (w : Nat) : Machine (Wires w) (BitVec 1 × BitVec w) where
  start r := r.1 = 0#1
  wires r v := v.enqReady = ~~~r.1 ||| v.deqReady ∧ v.deqValid = r.1 ∧ v.deqData = r.2
  next r v := (if v.enqReady = 1#1 then v.enqValid else r.1,
    if v.enqReady = 1#1 then v.enqData else r.2)

theorem machine_obeys : (machine w).Obeys (fifo T n) .outputsFirst (pins n dec)
    fun r q => q = held r.1 (dec r.2) :=
  .of_one (pins n dec).handshakes (fun r hr => ⟨[], rfl, by simp_all [machine, held]⟩)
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

def rtl (w : Nat) : YosysModule where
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
  inits := [(5, false)]
  netnames := []

theorem rtl_computes : Computes (rtl w) (pins n dec) (machine w) := by
  intro env hv
  refine ⟨fun t => ((rtl w).portSig env "deq_valid" 1 t, (rtl w).portSig env "deq_data" w t),
    evalBitsW_zero_of_inits ((rtl w).portBits "deq_valid") 0#1 hv, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, machine, Pinout.view, pins]
  simp only [h]
  trivial

/-- The circuit follows the queue. -/
theorem rtl_tracks {env} (hv : (rtl w).valid env) : ∃ Inv, Tracks (fifo T n) .outputsFirst
    (fun t => (pins n dec).handshakes ((pins n dec).view (rtl w) env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Queue

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Queue.rtl_tracks
