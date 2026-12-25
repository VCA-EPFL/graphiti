/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Parts

/-!
# A queue between two stages of a pipeline

Like `Queue.rtl`: one place, and its matrix is `CM.outputsFirst`.  But its oldest value leaves
for one of two reasons, on two wires: `run`, or `drop` if it is on the wrong path.  A new value
can only follow in the same cycle after `run`.  So the many registers of the next stage do not
wait to know if the value is dropped.
-/

namespace Graphiti.AtomicActions.Lowering.Stage

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

structure Wires (w : Nat) where
  (enqValid : BitVec 1) (enqReady : BitVec 1) (enqData : BitVec w)
  (deqValid : BitVec 1) (run : BitVec 1) (drop : BitVec 1) (deqData : BitVec w)

variable {T : Type} {n : String} {w : Nat} {dec : BitVec w → T}

def pins (n : String) (dec : BitVec w → T) : Pinout (Wires w) where
  ports := [("clk", .input, 1), ("enq_valid", .input, 1), ("enq_ready", .output, 1),
    ("enq_data", .input, w), ("deq_valid", .output, 1), ("run", .input, 1), ("drop", .input, 1),
    ("deq_data", .output, w)]
  clock := "clk"
  read r := ⟨r "enq_valid" 1, r "enq_ready" 1, r "enq_data" w, r "deq_valid" 1, r "run" 1,
    r "drop" 1, r "deq_data" w⟩
  ins := [⟨port n "enq", T, Wires.enqValid, Wires.enqReady, fun v => dec v.enqData⟩]
  outs := [⟨port n "deq", T, Wires.deqValid, fun v => v.run ||| v.drop, fun v => dec v.deqData⟩]

theorem pins_fit : (pins n dec).Fits (fifo T n) := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-- A "full" bit and a register. -/
def machine (w : Nat) : Machine (Wires w) (BitVec 1 × BitVec w) where
  start r := r.1 = 0#1
  wires r v := v.enqReady = ~~~r.1 ||| v.run ∧ v.deqValid = r.1 ∧ v.deqData = r.2
  next r v := (if v.enqReady = 1#1 then v.enqValid else if v.drop = 1#1 then 0#1 else r.1,
    if v.enqReady = 1#1 then v.enqData else r.2)

theorem machine_obeys : (machine w).Obeys (fifo T n) .outputsFirst (pins n dec)
    fun r q => q = held r.1 (dec r.2) :=
  .of_one (pins n dec).handshakes (fun r (hr : r.1 = 0#1) => ⟨_, rfl, by simp [held, hr]⟩)
    (fun _ => .refl _)
    (fun v => by
      simp only [CM.Admissible, Pinout.handshakes, pins, List.filter_cons, List.filter_nil]
      split <;> split <;> simp [Ev.ref, CM.outputsFirst])
    (by simp [pins, Pinout.refs, CM.outputsFirst]) (by simp [pins, Pinout.refs]) (by
      rintro ⟨f, x⟩ ⟨ev, er, ed, dv, dr, dd, dw⟩ _ ⟨h₁, h₂, h₃⟩ rfl
      dsimp only at h₁ h₂ h₃
      subst h₁ h₂ h₃
      rcases bit_cases dv with rfl | rfl <;> rcases bit_cases dr with rfl | rfl <;>
        rcases bit_cases ev with rfl | rfl <;> rcases bit_cases dd with rfl | rfl <;>
        simp [machine, Pinout.handshakes, pins, held])

def rtl (w : Nat) : YosysModule where
  name := "stage"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"enq_valid", .input, [.net 3]⟩,
    ⟨"enq_ready", .output, [.net 4]⟩, ⟨"enq_data", .input, bus w 20⟩,
    ⟨"deq_valid", .output, [.net 5]⟩, ⟨"run", .input, [.net 6]⟩, ⟨"drop", .input, [.net 7]⟩,
    ⟨"deq_data", .output, bus w (20 + w)⟩]
  cells := [
    ⟨"empty", .unary .not false 1 1 [.net 5] [.net 8]⟩,
    ⟨"ready", .binary .or false false 1 1 1 [.net 8] [.net 6] [.net 4]⟩,
    ⟨"stays", .mux 1 [.net 5] [.zero] [.net 7] [.net 9]⟩,
    ⟨"full_next", .mux 1 [.net 9] [.net 3] [.net 4] [.net 10]⟩,
    ⟨"full_reg", .dff 1 true [.net 2] [.net 10] [.net 5]⟩,
    ⟨"data_reg", .dffe w true true [.net 2] (bus w 20) [.net 4] (bus w (20 + w))⟩]
  inits := [(5, false)]
  netnames := []

theorem rtl_computes : Computes (rtl w) (pins n dec) (machine w) := by
  intro env hv
  refine ⟨fun t => ((rtl w).portSig env "deq_valid" 1 t, (rtl w).portSig env "deq_data" w t),
    evalBitsW_zero_of_inits ((rtl w).portBits "deq_valid") 0#1 hv, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, machine, Pinout.view, pins]
  simp only [h, gate_mux]
  trivial

/-- The circuit follows the queue. -/
theorem rtl_tracks {env} (hv : (rtl w).valid env) : ∃ Inv, Tracks (fifo T n) .outputsFirst
    (fun t => (pins n dec).handshakes ((pins n dec).view (rtl w) env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

/-- What holds for all values that come holds for the one in the queue. -/
theorem kept {P : BitVec w → Prop} {r : Nat → BitVec 1 × BitVec w} {v : Nat → Wires w}
    (hs : (machine w).start (r 0)) (hr : (machine w).Run r v) (h : ∀ t, P (v t).enqData) (t : Nat) :
    (v t).deqValid = 1#1 → P (v t).deqData := by
  rw [(hr t).1.2.1, (hr t).1.2.2]
  induction t with
  | zero => simp_all [machine]
  | succ t ih =>
    rw [(hr t).2]
    simp only [machine]
    grind

end Graphiti.AtomicActions.Lowering.Stage

#print axioms Graphiti.AtomicActions.Lowering.Stage.rtl_tracks
#print axioms Graphiti.AtomicActions.Lowering.Stage.kept
