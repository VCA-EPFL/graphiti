/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Closed
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.FastRTL

/-!
# Two instructions per cycle: the netlist with its memories

`fast_with_memories`: every execution of the netlist, connected to an instruction memory and a data memory, is one of a
processor that runs one instruction at a time, as far as the devices can see.

The memory is the same as for the other processor (`Serves`).  The port to the instruction memory has two words, so one
request asks the memory for two words, at `a` and `a + 4`, and one answer takes two words from it (`narrow`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.GeneralizedRV32ISpec

/-- What the wires show in a cycle. -/
def traffic (v : Wires) : Traffic where
  fetches := (Rv32.moves v.ireqValid v.ireqReady v.ireqAddr).flatMap fun a => [a, a + 4#32]
  insns := (Rv32.moves v.irespValid v.irespReady (v.irespData.extractLsb' 0 32, v.irespData.extractLsb' 32 32)).flatMap fun x => [x.1, x.2]
  asks := Rv32.moves v.dreqValid v.dreqReady v.dreq
  words := Rv32.moves v.drespValid v.drespReady v.drespData
  devices := (Rv32.moves v.mrespValid v.mrespReady v.mrespData).map (.inp ↑"mmio_resp" ⟨Word, ·⟩) ++
    (Rv32.moves v.mreqValid v.mreqReady v.mreq).map (.out ↑"mmio_req" ⟨DMemReq, ·⟩)

open Classical in
/-- The calls to `generalized` of one event of the port. -/
noncomputable def narrow : Ev String → List (Ev String)
  | .inp p v => if h : p = ↑"ibus_resp" ∧ v.1 = (Word × Word) then
      let x := cast h.2 v.2
      [.inp ↑"ibus_resp" ⟨Word, x.1⟩, .inp ↑"ibus_resp" ⟨Word, x.2⟩] else [.inp p v]
  | .out p v => if h : p = ↑"ibus_req" ∧ v.1 = Word then
      let a := cast h.2 v.2
      [.out ↑"ibus_req" ⟨Word, a⟩, .out ↑"ibus_req" ⟨Word, a + 4#32⟩] else [.out p v]

theorem narrow_step (e : Ev String) (s : Generalized) (s') (h : spec.evStep e (wst Word s) s') :
    ∃ t, s' = wst Word t ∧ Does (generalized dev) s ((narrow e).map Ev.toIO) t := by
  match e with
  | .inp p v =>
    by_cases h₁ : p = ↑"ibus_resp"
    · subst h₁
      obtain ⟨x, y, t, t', rfl, g, g', rfl⟩ := (wide_inp apart).mp h
      exact ⟨t', rfl, by simpa [narrow] using Does.batch (b := [_, _]) ⟨_, g, _, g', rfl⟩⟩
    · by_cases h₂ : p ∈ [↑"dbus_resp", ↑"mmio_resp"]
      · obtain ⟨t, g, rfl⟩ := (wide_inp_other h₂ h₁ (by rcases h₂ with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp)).mp h
        exact ⟨t, rfl, by simpa [narrow, h₁] using Does.batch (b := [_]) ⟨_, g, rfl⟩⟩
      · exact absurd h (evStep_withPorts_inp_none (by simp_all [lookup_cons_ite]))
  | .out p v =>
    by_cases h₁ : p = ↑"ibus_req"
    · subst h₁
      obtain ⟨x, y, z, t, t', rfl, ⟨rfl, rfl⟩, g, g', rfl⟩ := (wide_out apart).mp h
      exact ⟨t', rfl, by simpa [narrow] using Does.batch (b := [_, _]) ⟨_, g, _, g', rfl⟩⟩
    · by_cases h₂ : p ∈ [↑"dbus_req", ↑"mmio_req"]
      · obtain ⟨t, g, rfl⟩ := (wide_out_other h₂ h₁ (by rcases h₂ with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp)).mp h
        exact ⟨t, rfl, by simpa [narrow, h₁] using Does.batch (b := [_]) ⟨_, g, rfl⟩⟩
      · exact absurd h (evStep_withPorts_out_none (by simp_all [lookup_cons_ite]))

/-- The order of the matrix. -/
def events (v : Wires) : List (Ev String) := (offers v).flatMap Offer.shown

theorem events_traffic (v : Wires) : (traffic v).Is ((events v).flatMap narrow) := by
  constructor <;> simp only [events, traffic, Rv32.moves, exchange, offers, Offer.shown, List.flatMap_cons, List.flatMap_nil, and_comm] <;> repeat' split
  all_goals simp [toImem, toDmem, narrow]

/-- Any netlist that follows the specification gives a run of `generalized`. -/
theorem cpu_runs {m : YosysModule} (h : Sound spec (.line order) m pins) {env : NetEnv} (hv : m.valid env) :
    ∃ s : Nat → Generalized, (generalized dev).init_state (s 0) ∧
      ∀ t, Does (generalized dev) (s t) (((events (pins.view m env t)).flatMap narrow).map Ev.toIO) (s (t + 1)) := by
  obtain ⟨Inv, h⟩ := h.cycles env hv
  obtain ⟨s, ⟨start, h₁, h₂⟩, step⟩ := h.run_in (b := fun t => events (pins.view m env t))
    (fun t => Pinout.offers_shown ▸ List.Perm.flatMap_right _ shuffle)
    fun t => line_admissible offers (fun _ => rfl) (by decide) _
  have : ∀ t, ∃ g, s t = wst Word g := fun t => by
    induction t with
    | zero => exact ⟨_, Prod.ext rfl (Prod.ext h₁ h₂)⟩
    | succ t ih =>
      obtain ⟨g, hg⟩ := ih
      exact (wide_run narrow_step (hg ▸ step t)).imp fun _ h => h.1
  choose g hg using this
  refine ⟨g, by rw [hg] at start; exact start, fun t => ?_⟩
  obtain ⟨g', h', d⟩ := wide_run narrow_step (hg t ▸ step t)
  rwa [show g (t + 1) = g' from congrArg Prod.fst ((hg (t + 1)).symm.trans h')]

/-- Any netlist that follows the specification can be connected to the memories. -/
theorem sound_with_memories {m : YosysModule} (h : Sound spec (.line order) m pins) (prog data : Mem) :
    withMemories m pins traffic prog data ⊑_sync downliftRV (system (simple dev) prog data).toModule := by
  refine withMemories_correct events_traffic ⟨rfl, rfl, by simp [pins, Pinout.devices], by simp [pins, Pinout.devices]⟩
    (fun v => ?_) fun env => cpu_runs h
  simp only [traffic, Rv32.moves, Pinout.handshakes, Pinout.devices, pins]
  split <;> split <;> simp [*, Chan.fires, List.Perm.swap]

/-- **The netlist with its memories runs one instruction at a time**, as far as the devices can see. -/
theorem fast_with_memories (prog data : Mem) :
    withMemories fast pins traffic prog data ⊑_sync downliftRV (system (simple dev) prog data).toModule :=
  sound_with_memories fast_sound prog data

theorem two_words {a b : Word} : (a ++ b).extractLsb' 0 32 = b ∧ (a ++ b).extractLsb' 32 32 = a := by
  constructor <;> apply BitVec.eq_of_getLsbD_eq <;> grind

/-- **Such executions exist**, for every timing of the memories and for all devices. -/
theorem memories_exist_of {m : YosysModule} (react : Reactive m)
    (ports : m.ports.map (fun p => (p.name, p.direction, p.bits.length)) = pins.ports) (c : Timing) (prog data : Mem) :
    ∃ (env : NetEnv) (x y : Nat → Mem × List Word), m.valid env ∧
      ServesBy x prog (fun t => (traffic (pins.view m env t)).fetches) (fun t => (traffic (pins.view m env t)).insns) ∧
      ServesBy y data (fun t => (traffic (pins.view m env t)).asks) (fun t => (traffic (pins.view m env t)).words) ∧
      ∀ t, ∀ p ∈ pins.ports, p.2.1 = .input → m.portSig env p.1 p.2.2 t = c.inputs 2 (x t) (y t) t p.1 p.2.2 := by
  refine memories_exist react traffic prog data ports (by simp [pins, Pipeline.memPorts]) (c.inputs 2) fun x y t r h => ?_
  simp [pins, Pipeline.memPorts, Timing.inputs] at h
  simp only [traffic, pins, h, two_words]
  exact ⟨moves_two, moves_one⟩

theorem fast_memories_exist (c : Timing) (prog data : Mem) :
    ∃ env x y, fast.valid env ∧
      ServesBy x prog (fun t => (traffic (pins.view fast env t)).fetches) (fun t => (traffic (pins.view fast env t)).insns) ∧
      ServesBy y data (fun t => (traffic (pins.view fast env t)).asks) (fun t => (traffic (pins.view fast env t)).words) ∧
      ∀ t, ∀ p ∈ pins.ports, p.2.1 = .input → fast.portSig env p.1 p.2.2 t = c.inputs 2 (x t) (y t) t p.1 p.2.2 :=
  memories_exist_of (reactive_of_wellFormed fast_wf) rtl_ports c prog data

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.fast_with_memories
#print axioms Graphiti.AtomicActions.Rv32.Dual.fast_memories_exist
