/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine
import Graphiti.Projects.AtomicActions.Lowering.Steady
import Graphiti.Projects.AtomicActions.Examples.RunningTotalByte

/-!
# Example: the running total, down to a netlist

An RTLIL netlist for the design of `RunningTotalByte.lean`, and the proof that it
implements the design and its spec.
Everything is a Lean value; no external tool is involved.

1. **The pinout**: which wires form which port.
2. **One clock cycle**, as a function on registers (`Regs.next`), and the proof
   that it is a sequence of rules and port calls (`machine_implements`).
3. **The netlist**, and the proof that it computes this function (`rtl_computes`).
4. **The result**: `rtl_lowers` and `rtl_correct`.
-/

namespace Graphiti.AtomicActions.RunningTotalRTL

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering

/-! ## 1. The pinout -/

/-- The wires of the netlist in one cycle, except the clock. -/
structure Wires where
  (inValid : BitVec 1) (inReady : BitVec 1) (inData : Byte)
  (outValid : BitVec 1) (outReady : BitVec 1) (outData : Byte)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("in_valid", .input, 1), ("in_ready", .output, 1),
    ("in_data", .input, 8), ("out_valid", .output, 1), ("out_ready", .input, 1),
    ("out_data", .output, 8)]
  clock := "clk"
  read w := ⟨w "in_valid" 1, w "in_ready" 1, w "in_data" 8,
    w "out_valid" 1, w "out_ready" 1, w "out_data" 8⟩
  ins := [⟨port "total" "in", Byte, Wires.inValid, Wires.inReady, Wires.inData⟩]
  outs := [⟨port "total" "out", Byte, Wires.outValid, Wires.outReady, Wires.outData⟩]

theorem pins_fit : pins.Fits total.toModule := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## 2. One clock cycle

One register for each queue, with a bit that says whether it is full.  In a
cycle, `out` and `in` happen if both sides want to, in either order, and then `step` if
it can fire.  The queues of the design have no limit, so `in` may come before the
`step` that makes room for it in the register. -/

structure Regs where
  (iFull : BitVec 1) (i : Byte) (r : Byte) (oFull : BitVec 1) (o : Byte)

namespace Regs

/-- The output register is free, or freed in this cycle. -/
def room (s : Regs) (v : Wires) : BitVec 1 := ~~~s.oFull ||| v.outReady

def steps (s : Regs) (v : Wires) : BitVec 1 := s.iFull &&& s.room v

def ready (s : Regs) (v : Wires) : BitVec 1 := ~~~s.iFull ||| s.steps v

def next (s : Regs) (v : Wires) : Regs where
  iFull := if s.ready v = 1#1 then v.inValid else s.iFull
  i := if s.ready v = 1#1 then v.inData else s.i
  r := if s.steps v = 1#1 then s.i + s.r else s.r
  oFull := if s.room v = 1#1 then s.iFull else s.oFull
  o := if s.steps v = 1#1 then s.i + s.r else s.o

end Regs

def machine : Machine Wires Regs where
  start s := s.iFull = 0#1 ∧ s.r = 0#8 ∧ s.oFull = 0#1
  wires s v := v.inReady = s.ready v ∧ v.outValid = s.oFull ∧ v.outData = s.o
  next := Regs.next

/-- The registers as a state of the design. -/
def Regs.toState (s : Regs) : State := st (held s.iFull s.i) s.r (held s.oFull s.o)

theorem does_in {i r o} (x : Byte) : Does total.toModule (st i r o)
    [.input (port "total" "in") ⟨_, x⟩] (st (i ++ [x]) r o) :=
  .inp (in_does.mpr ⟨rfl, x, rfl, rfl⟩)

theorem does_out {i r o} (y : Byte) : Does total.toModule (st i r (y :: o))
    [.output (port "total" "out") ⟨_, y⟩] (st i r o) :=
  .out (out_does.mpr ⟨rfl, y, o, rfl, rfl, rfl⟩)

theorem does_step {x i r o} :
    Does total.toModule (st (x :: i) r o) [] (st i (x + r) (o ++ [x + r])) :=
  .rule (by simp [total_internals]) (step_does.mpr ⟨x, i, rfl, rfl⟩)

instance : DecidableRel total.matrix := inferInstanceAs (DecidableRel (CM.derived parts.cm _ _))

/-- `in` and `out` can be used in any order: one adds at the end of a queue, the
other takes from the front of another. -/
theorem ports_commute :
    PortsCommute total.toModule pins.refs fun d => ∃ i r o, d = st i r o where
  stays := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) - _ _ ⟨i, r, o, rfl⟩ h
    · obtain ⟨-, x, -, rfl⟩ := in_does.mp h
      exact ⟨_, _, _, rfl⟩
    · obtain ⟨-, y, o', -, -, rfl⟩ := out_does.mp h
      exact ⟨_, _, _, rfl⟩
  swap := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) (⟨q, w⟩ | ⟨q, w⟩) he hf hn _ s' ⟨i, r, o, rfl⟩ <;>
      simp [pins, Pinout.refs, Ev.ref] at he hf hn <;> subst he hf <;>
      simp [evFires_cons, in_does, out_does] <;> grind [in_does, out_does]

/-- The handshakes of the cycle, then `step` if it can fire. -/
theorem cycle (s : Regs) (v : Wires) (h : machine.wires s v) :
    ∃ d, total.toModule.evFires (pins.handshakes v) s.toState d ∧
      Does total.toModule d [] (s.next v).toState := by
  obtain ⟨iFull, i, r, oFull, o⟩ := s
  obtain ⟨inValid, inReady, inData, outValid, outReady, outData⟩ := v
  obtain ⟨h₁, rfl, rfl⟩ := h
  rcases bit_cases iFull with rfl | rfl <;> rcases bit_cases outValid with rfl | rfl <;>
    rcases bit_cases inValid with rfl | rfl <;> rcases bit_cases outReady with rfl | rfl <;>
    simp [Regs.ready, Regs.steps, Regs.room] at h₁ <;> subst h₁ <;>
    simp [Pinout.handshakes, pins, Regs.toState, held, Regs.next, Regs.ready, Regs.steps,
      Regs.room, in_does, out_does]
  all_goals first
    | exact .refl
    | exact does_step

/-- With empty registers there is nothing to output. -/
theorem empty_silent {c : Chan Wires} {r} : ¬ CanOutput total.toModule c (st [] r []) := by
  intro h
  rcases h.now with ⟨v, s', h⟩ | ⟨a, ha, s', h⟩
  · simpa using out_does.mp h
  · simp only [total_internals, List.mem_singleton] at ha
    subst ha
    simpa using step_does.mp h

theorem machine_implements :
    machine.Implements total.toModule total.matrix pins fun s d => d = s.toState where
  start := by
    rintro s ⟨h₁, h₂, h₃⟩
    refine ⟨_, ?_, rfl⟩
    simp only [Regs.toState, held, h₁, h₂, h₃]
    exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩
  ordered := Pinout.ordered (by check_order)
  cycle := by
    rintro s v _ tr hw rfl hp -
    obtain ⟨d, hf, hr⟩ := cycle s v hw
    exact ⟨_, ports_commute.cycle (fun _ => Pinout.mem_refs)
      ((Pinout.handshakes_refs v).nodup (by simp [pins, Pinout.refs])) ⟨_, _, _, rfl⟩ hf hr hp, rfl⟩
  outputs := by
    rintro s v _ hrun rfl c hc hcan -
    obtain rfl := List.mem_singleton.mp hc
    have h₀ := hrun 0
    have h₁ := hrun 1
    rcases bit_cases (s 0).oFull with ho | ho
    · rcases bit_cases (s 0).iFull with hi | hi
      · simp only [Regs.toState, held, hi, ho] at hcan
        exact (empty_silent hcan).elim
      · refine ⟨1, h₁.1.2.1.trans ?_⟩
        simp [h₀.2, machine, Regs.next, Regs.room, hi, ho]
    · exact ⟨0, h₀.1.2.1.trans ho⟩
  inputs := by
    rintro s v _ hrun rfl c hc - htake -
    obtain rfl := List.mem_singleton.mp hc
    have ht : (v 0).outReady = 1#1 := htake 0 _ (List.mem_singleton.mpr rfl)
    refine ⟨0, (hrun 0).1.1.trans ?_⟩
    rcases bit_cases (s 0).iFull with hi | hi <;> simp [Regs.ready, Regs.steps, Regs.room, hi, ht]

/-! ## 3. The netlist -/

/-- Gates come in dependency order, as `wellFormed` asks. -/
def rtl : YosysModule := yosys_eval% {
  name := "running_total"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"in_valid", .input, [.net 3]⟩, ⟨"in_ready", .output, [.net 4]⟩, ⟨"in_data", .input, bus 8 5⟩,
    ⟨"out_valid", .output, [.net 13]⟩, ⟨"out_ready", .input, [.net 14]⟩,
    ⟨"out_data", .output, bus 8 15⟩]
  cells := [
    ⟨"sum", .binary .add false false 8 8 8 (bus 8 24) (bus 8 32) (bus 8 40)⟩,
    ⟨"o_free", .unary .not false 1 1 [.net 13] [.net 48]⟩,
    ⟨"room", .binary .or false false 1 1 1 [.net 48] [.net 14] [.net 49]⟩,
    ⟨"steps", .binary .and false false 1 1 1 [.net 23] [.net 49] [.net 50]⟩,
    ⟨"i_free", .unary .not false 1 1 [.net 23] [.net 51]⟩,
    ⟨"ready", .binary .or false false 1 1 1 [.net 51] [.net 50] [.net 4]⟩,
    ⟨"iFull_reg", .dffe 1 true true [.net 2] [.net 3] [.net 4] [.net 23]⟩,
    ⟨"i_reg", .dffe 8 true true [.net 2] (bus 8 5) [.net 4] (bus 8 24)⟩,
    ⟨"r_reg", .dffe 8 true true [.net 2] (bus 8 40) [.net 50] (bus 8 32)⟩,
    ⟨"oFull_reg", .dffe 1 true true [.net 2] [.net 23] [.net 49] [.net 13]⟩,
    ⟨"o_reg", .dffe 8 true true [.net 2] (bus 8 40) [.net 50] (bus 8 15)⟩]
  inits := (13, false) :: (23, false) :: (List.range 8).map (fun k => (32 + k, false))
  netnames := [("iFull", [.net 23]), ("i", bus 8 24), ("r", bus 8 32)] }

def regs (env : NetEnv) (t : Nat) : Regs :=
  ⟨rtl.netSig env "iFull" 1 t, rtl.netSig env "i" 8 t, rtl.netSig env "r" 8 t,
    rtl.portSig env "out_valid" 1 t, rtl.portSig env "out_data" 8 t⟩

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  refine ⟨regs env, ⟨evalBitsW_zero_of_inits (rtl.netBits "iFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "r") 0#8 hv,
    evalBitsW_zero_of_inits (rtl.portBits "out_valid") 0#1 hv⟩, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, regs, machine, Pinout.view, pins, Regs.next, Regs.ready, Regs.steps,
    Regs.room]
  simp only [h]
  trivial

/-! ## 4. The result -/

/-- The netlist implements the design: it runs, follows the rules, and makes
progress. -/
theorem rtl_lowers : Lowers total.toModule total.matrix rtl pins :=
  Machine.lowers rfl (by decide +kernel) (by decide +kernel) rtl_computes machine_implements

/-- So it implements the spec. -/
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV spec :=
  rtl_lowers.refines pins_fit total_correct

/-- An offer stays until it is taken, and `in_ready` until something comes. -/
theorem rtl_steady : Steady rtl pins := Machine.steady rtl_computes fun r v v' h h' => by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  simp only [pins, List.mem_singleton, forall_eq, h₁, h₂, h₃, h₁', h₂', h₃']
  refine ⟨fun hv hr => ?_, fun hr hv => ?_⟩
  · simp [machine, Regs.next, Regs.room, Regs.steps, hv, hr]
  · have : (r.next v).iFull = 0#1 := by simp [Regs.next, hr, hv]
    simp [machine, Regs.ready, this]

end Graphiti.AtomicActions.RunningTotalRTL

#print axioms Graphiti.AtomicActions.RunningTotalRTL.rtl_lowers
#print axioms Graphiti.AtomicActions.RunningTotalRTL.rtl_correct
#print axioms Graphiti.AtomicActions.RunningTotalRTL.rtl_steady
