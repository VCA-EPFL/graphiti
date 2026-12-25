/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Wide
import Graphiti.Projects.AtomicActions.Examples.RunningTotalByte

/-!
# Example: a rule that fires twice in one cycle

The design is the running total of `RunningTotalByte.lean`, unchanged: rule `step` takes one
number and adds it to the total.  `RunningTotalRTL.lean` lowers it to a circuit that does one
`step` per cycle.  This circuit does two:

```
cycle       0         1         2
in        3, 4      1, 1
steps               3, 7      8, 9
out                           3, 7
```

There is no new rule "add two numbers".  In the proof, a cycle is `step` and then `step` again
(`steps`), so what was proved about the design holds for this circuit too (`rtl_correct`).

The circuit takes two numbers in one handshake.  This is the design's port `in`, called twice
in one step: `wide` (`Lowering/Wide.lean`).
-/

namespace Graphiti.AtomicActions.TwoPerCycle

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering
open RunningTotalRTL (Byte State total st in_does out_does step_does total_internals total_correct)

/-- Two numbers in, two totals out, the first one first. -/
abbrev twice {S : Type} (m : StringModule S) : StringModule (WideState S Byte Byte) :=
  wide m Byte (fun x y (p : Byte × Byte) => p = (x, y)) (port "total" "in") (port "total" "out") [] []

/-! ## 1. The pinout -/

structure Wires where
  (inValid : BitVec 1) (inReady : BitVec 1) (in0 : Byte) (in1 : Byte)
  (outValid : BitVec 1) (outReady : BitVec 1) (out0 : Byte) (out1 : Byte)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("in_valid", .input, 1), ("in_ready", .output, 1),
    ("in0", .input, 8), ("in1", .input, 8), ("out_valid", .output, 1), ("out_ready", .input, 1),
    ("out0", .output, 8), ("out1", .output, 8)]
  clock := "clk"
  read w := ⟨w "in_valid" 1, w "in_ready" 1, w "in0" 8, w "in1" 8,
    w "out_valid" 1, w "out_ready" 1, w "out0" 8, w "out1" 8⟩
  ins := [⟨port "total" "in", Byte × Byte, Wires.inValid, Wires.inReady, fun v => (v.in0, v.in1)⟩]
  outs := [⟨port "total" "out", Byte × Byte, Wires.outValid, Wires.outReady, fun v => (v.out0, v.out1)⟩]

theorem pins_fit : pins.Fits (twice total.toModule) := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## 2. One clock cycle -/

/-- Two numbers that came in, the total, and two totals that go out. -/
structure Regs where
  (iFull : BitVec 1) (i0 : Byte) (i1 : Byte) (r : Byte) (oFull : BitVec 1) (o0 : Byte) (o1 : Byte)

namespace Regs

def room (s : Regs) (v : Wires) : BitVec 1 := ~~~s.oFull ||| v.outReady
/-- Rule `step` fires twice. -/
def steps (s : Regs) (v : Wires) : BitVec 1 := s.iFull &&& s.room v
def ready (s : Regs) (v : Wires) : BitVec 1 := ~~~s.iFull ||| s.steps v

def next (s : Regs) (v : Wires) : Regs where
  iFull := if s.ready v = 1#1 then v.inValid else s.iFull
  i0 := if s.ready v = 1#1 then v.in0 else s.i0
  i1 := if s.ready v = 1#1 then v.in1 else s.i1
  r := if s.steps v = 1#1 then s.i1 + (s.i0 + s.r) else s.r
  oFull := if s.room v = 1#1 then s.iFull else s.oFull
  o0 := if s.steps v = 1#1 then s.i0 + s.r else s.o0
  o1 := if s.steps v = 1#1 then s.i1 + (s.i0 + s.r) else s.o1

/-- The queues of the design. -/
def toState (s : Regs) : State :=
  st (if s.iFull = 1#1 then [s.i0, s.i1] else []) s.r (if s.oFull = 1#1 then [s.o0, s.o1] else [])

end Regs

def machine : Machine Wires Regs where
  start s := s.iFull = 0#1 ∧ s.r = 0#8 ∧ s.oFull = 0#1
  wires s v := v.inReady = s.ready v ∧ v.outValid = s.oFull ∧ v.out0 = s.o0 ∧ v.out1 = s.o1
  next := Regs.next

theorem step {x i r o} : Does total.toModule (st (x :: i) r o) [] (st i (x + r) (o ++ [x + r])) :=
  .rule (by simp [total_internals]) (step_does.mpr ⟨x, i, rfl, rfl⟩)

/-- **Two steps of the design in one cycle.** -/
theorem steps {x y i r o} : Does (twice total.toModule) (wst Byte (st (x :: y :: i) r o)) []
    (wst Byte (st i (y + (x + r)) (o ++ [x + r, y + (x + r)]))) :=
  wide_does (by simpa using step.trans step)

theorem does_in {i r o x y} : Does (twice total.toModule) (wst Byte (st i r o))
    [.input (port "total" "in") ⟨_, (x, y)⟩] (wst Byte (st (i ++ [x, y]) r o)) :=
  .inp ((wide_inp (by simp [Apart])).mpr ⟨x, y, _, _, rfl, by simp [in_does]; rfl, by simp [in_does], rfl⟩)

theorem does_out {i r o x y} : Does (twice total.toModule) (wst Byte (st i r (x :: y :: o)))
    [.output (port "total" "out") ⟨_, (x, y)⟩] (wst Byte (st i r o)) :=
  .out ((wide_out (by simp [Apart])).mpr ⟨x, y, _, _, _, rfl, rfl, by simp [out_does]; rfl,
    by simp [out_does], rfl⟩)

/-- `out`, `in`, and then the two steps. -/
theorem cycle (s : Regs) (v : Wires) (h : machine.wires s v) : Does (twice total.toModule)
    (wst Byte s.toState) ((pins.handshakes v).map Ev.toIO) (wst Byte (s.next v).toState) := by
  obtain ⟨iFull, i0, i1, r, oFull, o0, o1⟩ := s
  obtain ⟨inValid, inReady, in0, in1, outValid, outReady, out0, out1⟩ := v
  obtain ⟨h₁, rfl, rfl, rfl⟩ := h
  rcases bit_cases iFull with rfl | rfl <;> rcases bit_cases outValid with rfl | rfl <;>
    rcases bit_cases inValid with rfl | rfl <;> rcases bit_cases outReady with rfl | rfl <;>
    simp [Regs.ready, Regs.steps, Regs.room] at h₁ <;> subst h₁ <;>
    simp [Pinout.handshakes, pins, Regs.toState, Regs.next, Regs.ready, Regs.steps, Regs.room, Ev.toIO]
  all_goals first
    | exact .refl
    | exact does_in
    | exact does_out
    | exact steps
    | exact does_out.trans does_in
    | exact does_in.trans steps
    | exact does_out.trans steps
    | exact (does_out.trans does_in).trans steps

theorem machine_obeys : machine.Obeys (twice total.toModule) .outputsFirst pins
    fun s d => d = wst Byte s.toState :=
  .of_run pins.handshakes
    (fun s hs => ⟨_, wide_init (by simp [Regs.toState, hs.1, hs.2.1, hs.2.2]; exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩), rfl⟩)
    (fun _ => .refl _)
    (fun v => by
      simp only [CM.Admissible, Pinout.handshakes, pins, List.filter_cons, List.filter_nil]
      split <;> split <;> simp [Ev.ref, CM.outputsFirst])
    (by simp [pins, Pinout.refs, CM.outputsFirst]) (by simp [pins, Pinout.refs])
    fun s v _ hw hs => ⟨_, hs ▸ cycle s v hw, rfl⟩

/-! ## 3. The netlist -/

/-- Two adders, one after the other. -/
def rtl : YosysModule := yosys_eval% {
  name := "running_total_twice"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"in_valid", .input, [.net 3]⟩, ⟨"in_ready", .output, [.net 4]⟩, ⟨"in0", .input, bus 8 10⟩,
    ⟨"in1", .input, bus 8 20⟩, ⟨"out_valid", .output, [.net 5]⟩, ⟨"out_ready", .input, [.net 6]⟩,
    ⟨"out0", .output, bus 8 30⟩, ⟨"out1", .output, bus 8 40⟩]
  cells := [
    ⟨"step0", .binary .add false false 8 8 8 (bus 8 50) (bus 8 70) (bus 8 80)⟩,
    ⟨"step1", .binary .add false false 8 8 8 (bus 8 60) (bus 8 80) (bus 8 90)⟩,
    ⟨"o_free", .unary .not false 1 1 [.net 5] [.net 100]⟩,
    ⟨"room", .binary .or false false 1 1 1 [.net 100] [.net 6] [.net 101]⟩,
    ⟨"steps", .binary .and false false 1 1 1 [.net 7] [.net 101] [.net 102]⟩,
    ⟨"i_free", .unary .not false 1 1 [.net 7] [.net 103]⟩,
    ⟨"ready", .binary .or false false 1 1 1 [.net 103] [.net 102] [.net 4]⟩,
    ⟨"iFull_reg", .dffe 1 true true [.net 2] [.net 3] [.net 4] [.net 7]⟩,
    ⟨"i0_reg", .dffe 8 true true [.net 2] (bus 8 10) [.net 4] (bus 8 50)⟩,
    ⟨"i1_reg", .dffe 8 true true [.net 2] (bus 8 20) [.net 4] (bus 8 60)⟩,
    ⟨"r_reg", .dffe 8 true true [.net 2] (bus 8 90) [.net 102] (bus 8 70)⟩,
    ⟨"oFull_reg", .dffe 1 true true [.net 2] [.net 7] [.net 101] [.net 5]⟩,
    ⟨"o0_reg", .dffe 8 true true [.net 2] (bus 8 80) [.net 102] (bus 8 30)⟩,
    ⟨"o1_reg", .dffe 8 true true [.net 2] (bus 8 90) [.net 102] (bus 8 40)⟩]
  inits := (5, false) :: (7, false) :: (List.range 8).map (fun k => (70 + k, false))
  netnames := [("iFull", [.net 7]), ("i0", bus 8 50), ("i1", bus 8 60), ("r", bus 8 70)] }

def regs (env : NetEnv) (t : Nat) : Regs :=
  ⟨rtl.netSig env "iFull" 1 t, rtl.netSig env "i0" 8 t, rtl.netSig env "i1" 8 t, rtl.netSig env "r" 8 t,
    rtl.portSig env "out_valid" 1 t, rtl.portSig env "out0" 8 t, rtl.portSig env "out1" 8 t⟩

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  refine ⟨regs env, ⟨evalBitsW_zero_of_inits (rtl.netBits "iFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "r") 0#8 hv,
    evalBitsW_zero_of_inits (rtl.portBits "out_valid") 0#1 hv⟩, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, regs, machine, Pinout.view, pins, Regs.next, Regs.ready, Regs.steps, Regs.room]
  simp only [h]
  trivial

/-! ## 4. The result -/

/-- The netlist follows the rules of the design. -/
theorem rtl_sound : Sound (twice total.toModule) .outputsFirst rtl pins := by
  refine ⟨⟨rfl, by decide +kernel, receptive_of_wellFormed (by decide +kernel)⟩, fun env hv => ?_⟩
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

/-- **So it implements the spec of the design**, two numbers at a time. -/
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV (twice RunningTotalRTL.spec) :=
  (rtl_sound.spec (wide_refines RunningTotalRTL.total_correct_cm)).refines_downlift
    ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

end Graphiti.AtomicActions.TwoPerCycle

#print axioms Graphiti.AtomicActions.TwoPerCycle.steps
#print axioms Graphiti.AtomicActions.TwoPerCycle.rtl_sound
#print axioms Graphiti.AtomicActions.TwoPerCycle.rtl_correct
