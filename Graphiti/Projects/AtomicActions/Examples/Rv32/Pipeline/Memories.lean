/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Closed
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.RTL

/-!
# Example: the pipelined RV32I netlist with its memories

`rtl_with_memories`: every execution of the *netlist*, connected to an instruction memory and a data memory, is one of a
processor that runs one instruction at a time, as far as the devices can see.  A memory is anything that shows a run of
`memory` on its wires (`Serves`): it may refuse requests, and answer after any number of cycles, but not in the same cycle.

`rtl_memories_exist`: there are such executions, whenever the memories accept and answer, and whatever the devices do.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.GeneralizedRV32ISpec

/-- What the wires show in a cycle. -/
def traffic (v : Wires) : Traffic where
  fetches := moves v.ireqValid v.ireqReady v.ireqAddr
  insns := moves v.irespValid v.irespReady v.irespData
  asks := moves v.dreqValid v.dreqReady v.dreq
  words := moves v.drespValid v.drespReady v.drespData
  devices := (moves v.mrespValid v.mrespReady v.mrespData).map (.inp ↑"mmio_resp" ⟨Word, ·⟩) ++
    (moves v.mreqValid v.mreqReady v.mreq).map (.out ↑"mmio_req" ⟨DMemReq, ·⟩)

/-- The same events, in an order that the matrix of the netlist allows. -/
def events (v : Wires) : List (Ev String) :=
  (moves v.drespValid v.drespReady v.drespData).map (.inp ↑"dbus_resp" ⟨Word, ·⟩) ++
    ((moves v.irespValid v.irespReady v.irespData).map (.inp ↑"ibus_resp" ⟨Word, ·⟩) ++ ((traffic v).devices ++
      ((moves v.dreqValid v.dreqReady v.dreq).map (.out ↑"dbus_req" ⟨DMemReq, ·⟩) ++
        (moves v.ireqValid v.ireqReady v.ireqAddr).map (.out ↑"ibus_req" ⟨Word, ·⟩))))

theorem events_perm (v : Wires) : (events v).Perm (pins.handshakes v) := by
  classical
  simp only [List.perm_iff_count, events, traffic, moves, Pinout.handshakes, pins, List.filter_cons, List.filter_nil, Chan.fires,
    decide_eq_true_eq]
  intro e
  repeat' split
  all_goals
    simp [List.count_cons]
    try omega

theorem events_order (v : Wires) : matrix.Admissible (events v) := by
  have h : [PortRef.inp ↑"dbus_resp", .inp ↑"ibus_resp", .inp ↑"mmio_resp", .out ↑"mmio_req", .out ↑"dbus_req",
    .out ↑"ibus_req"].Pairwise matrix := by check_order
  refine List.pairwise_map.mp (h.sublist ?_)
  simp only [events, traffic, moves]
  repeat' split
  all_goals
    simp only [List.map_cons, List.map_nil, List.nil_append, List.cons_append, Ev.ref]
    decide

theorem events_traffic (v : Wires) : (traffic v).Is (events v) := by
  constructor <;> simp only [events, traffic, moves, exchange] <;> repeat' split
  all_goals simp [toImem, toDmem]

/-- Any netlist that follows the generalized specification can be connected to the memories. -/
theorem sound_with_memories {m : YosysModule} (h : Sound (generalized mmio) matrix m pins) (prog data : Mem) :
    withMemories m pins traffic prog data ⊑_sync downliftRV (system (simple mmio) prog data).toModule := by
  refine withMemories_correct events_traffic ⟨rfl, rfl, by simp [pins, Pinout.devices], by simp [pins, Pinout.devices]⟩
    (fun v => ?_) fun env hv => ?_
  · simp only [traffic, moves, Pinout.handshakes, Pinout.devices, pins]
    split <;> split <;> simp [*, Chan.fires, List.Perm.swap]
  · obtain ⟨Inv, h⟩ := h.cycles env hv
    exact h.run_in (fun t => events_perm _) fun t => events_order _

/-- **The netlist with its memories runs one instruction at a time**, as far as the devices can see. -/
theorem rtl_with_memories (prog data : Mem) :
    withMemories rtl pins traffic prog data ⊑_sync downliftRV (system (simple mmio) prog data).toModule :=
  sound_with_memories (rtl_sound.spec (pipeline_refines (cm := .top))) prog data

/-- **Such executions exist**, for every timing of the memories and for all devices. -/
theorem memories_exist_of {m : YosysModule} (react : Reactive m)
    (ports : m.ports.map (fun p => (p.name, p.direction, p.bits.length)) = pins.ports) (c : Timing) (prog data : Mem) :
    ∃ (env : NetEnv) (x y : Nat → Mem × List Word), m.valid env ∧
      ServesBy x prog (fun t => (traffic (pins.view m env t)).fetches) (fun t => (traffic (pins.view m env t)).insns) ∧
      ServesBy y data (fun t => (traffic (pins.view m env t)).asks) (fun t => (traffic (pins.view m env t)).words) ∧
      ∀ t, ∀ p ∈ pins.ports, p.2.1 = .input → m.portSig env p.1 p.2.2 t = c.inputs 1 (x t) (y t) t p.1 p.2.2 := by
  refine memories_exist react traffic prog data ports (by simp [pins, memPorts]) (c.inputs 1) fun x y t r h => ?_
  simp [pins, memPorts, Timing.inputs] at h
  simp only [traffic, pins, h, low_word]
  exact ⟨moves_one, moves_one⟩

theorem rtl_memories_exist (c : Timing) (prog data : Mem) :
    ∃ env x y, rtl.valid env ∧
      ServesBy x prog (fun t => (traffic (pins.view rtl env t)).fetches) (fun t => (traffic (pins.view rtl env t)).insns) ∧
      ServesBy y data (fun t => (traffic (pins.view rtl env t)).asks) (fun t => (traffic (pins.view rtl env t)).words) ∧
      ∀ t, ∀ p ∈ pins.ports, p.2.1 = .input → rtl.portSig env p.1 p.2.2 t = c.inputs 1 (x t) (y t) t p.1 p.2.2 :=
  memories_exist_of (reactive_of_wellFormed rtl_wf) rtl_ports c prog data

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.rtl_with_memories
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.rtl_memories_exist
