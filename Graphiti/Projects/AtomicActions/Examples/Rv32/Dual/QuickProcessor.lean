/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickOnChip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickRuns

/-!
# `quick` with the memories of the chip runs one instruction at a time

`OnMemories` says with gates and block memories what `Quick.withQuick` says with the module `memory` (`OnMemories.quick`), so the theorem about `quick` holds
for the chip (`on_memories_correct`).  The program and the data memory repeat every 4 KB.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module Ecp5
open Pipeline (readReq)
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Json hiding Cell
open Graphiti.RTLIL.GeneralizedRV32ISpec

/-- The devices see the same of `board` and of all the pins. -/
theorem board_devices {m : YosysModule} {ok : NetEnv → Prop} : { circuit m board with init_state := ok } = { circuit m pins.devices with init_state := ok } := rfl

theorem first_wire {env : NetEnv} {t : Nat} {l : List Bit} : evalBitsW env t 1 [l.getD 0 .zero] = evalBitsW env t 1 l := by
  have a := wire_on (env := env) (t := t) (l := l)
  have b := wire_on (env := env) (t := t) (l := [l.getD 0 .zero])
  rcases bit_cases (evalBitsW env t 1 l) with e | e <;> rcases bit_cases (evalBitsW env t 1 [l.getD 0 .zero]) with f | f <;> simp_all

/-- **The memories of the chip are quick, and they do what memories do.** -/
theorem OnMemories.quick {rom : Nat → Word} {data : Mem} {env : NetEnv} (m : OnMemories rom data env) :
    (Quick.withQuick Dual.quick (repeated rom) data (fun _ => true) around).init_state env := by
  have imem : Serves (repeated rom) (fun t => (traffic (pins.view Dual.quick env t)).fetches) fun t => (traffic (pins.view Dual.quick env t)).insns := by
    simp only [traffic, Pinout.view, pins, YosysModule.portSig, moves_bits, apply_ite (List.flatMap _), List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append]
    exact program_serves m.fetches m.program (Quick.aligned' Quick.quick_has m.logic)
  have dmem : Serves data (fun t => (traffic (pins.view Dual.quick env t)).asks) (fun t => (traffic (pins.view Dual.quick env t)).words) (cut := around) := by
    simp only [traffic, Pinout.view, pins, YosysModule.portSig, moves_bits, readReq, String.reduceAppend, wire_on, Bool.decide_eq_true]
    exact dataMemory_repeats m.loads m.memory
  have a := Handshake.prompt m.fetches
  have b := Handshake.prompt m.loads
  simp only [fetchShake, loadShake, quickWire, first_wire] at a b
  exact ⟨⟨m.logic, imem, dmem⟩, a, b⟩

/-- **`quick` with the memories of the chip, seen from the devices, runs one instruction at a time.** -/
theorem on_memories_correct (rom : Nat → Word) (data : Mem) : { circuit Dual.quick board with init_state := OnMemories rom data } ⊑_sync
    downliftRV (system (simple dev) (repeated rom) data (fun _ => true) around).toModule := by
  rw [board_devices]
  exact syncRefines_trans (circuit_refines fun env m => ⟨env, m.quick, rfl⟩) (Quick.quick_repeats Quick.quick_has rom data)

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.OnMemories.quick
#print axioms Graphiti.AtomicActions.Rv32.Dual.on_memories_correct
