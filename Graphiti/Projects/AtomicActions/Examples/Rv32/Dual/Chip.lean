/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.OnChip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Memories

/-!
# The whole processor on an ECP5

`chip` is made of parts of the FPGA only: the mapped core, and its two memories in block memories, with the gates between them.  Its pins are the clock and
the two channels of the devices (`board`).

`chip_correct`: **what happens at the pins is what a processor does that runs one instruction at a time**, with the program and the data that the chip is
configured with.  The core can be any mapped netlist that has the values of the proved one at its ports (`Realizes`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module Ecp5
open Pipeline (memPorts readReq)
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Json hiding Cell
open Graphiti.RTLIL.GeneralizedRV32ISpec

/-! ## The pins -/

structure Board where
  (reqValid : BitVec 1) (reqReady : BitVec 1) (req : DMemReq)
  (respValid : BitVec 1) (respReady : BitVec 1) (resp : Word)

/-- The clock, and a request and an answer for the devices, each with `valid` and `ready`. -/
def board : Pinout Board where
  ports := ("clk", .input, 1) :: memPorts "mmio"
  clock := "clk"
  read r := ⟨r "mmio_req_valid" 1, r "mmio_req_ready" 1, readReq r "mmio", r "mmio_resp_valid" 1, r "mmio_resp_ready" 1, r "mmio_resp_data" 32⟩
  ins := [⟨↑"mmio_resp", Word, Board.respValid, Board.respReady, Board.resp⟩]
  outs := [⟨↑"mmio_req", DMemReq, Board.reqValid, Board.reqReady, Board.req⟩]

/-! ## The chip -/

/-- `core` with its memories.  The program is `rom`, 1024 instructions, and the data memory starts with `data`.  `n` is the first wire that is free. -/
def chip (core : Netlist) (rom : Nat → Word) (data : Mem) (n : Nat) : Chip :=
  let p := core.shell.portBits
  let w := fun s => (p s).getD 0 .zero
  let fetch : Handshake := ⟨w "ibus_req_valid", w "ibus_req_ready", w "ibus_resp_valid", w "ibus_resp_ready"⟩
  let load : Handshake := ⟨w "dbus_req_valid", w "dbus_req_ready", w "dbus_resp_valid", w "dbus_resp_ready"⟩
  { logic :=
      { name := "rv32i_chip"
        ports := core.ports.filter fun p => p.name ∈ board.ports.map Prod.fst
        cells := core.cells ++ (fetch.cells (w "clk") n ++ load.cells (w "clk") (n + 2) ++ writeGate (p "dbus_req_addr") (w "dbus_req_we") (n + 4)) }
    blocks := program rom fetch (w "clk") (p "ibus_req_addr") (p "ibus_resp_data") n ++
      dataMemory data (w "clk") (p "dbus_req_addr") (p "dbus_req_data") (p "dbus_req_sel") (p "dbus_resp_data") (.net (n + 2)) (.net (n + 10)) (n + 12) }

/-- The mapped netlist has the values of `m` at its ports. -/
def Realizes (core : Netlist) (m : YosysModule) : Prop := ∀ env, core.valid env →
  ∃ env', m.valid env' ∧ ∀ t w n, evalBitsW env' t w (m.portBits n) = evalBitsW env t w (core.shell.portBits n)

theorem wire_on {env : NetEnv} {t : Nat} {l : List Bit} : evalBitsW env t 1 l = 1#1 ↔ evalBit env t (l.getD 0 .zero) = true := by
  rw [← word_bit (w := 1) (by omega)]
  rcases bit_cases (evalBitsW env t 1 l) with h | h <;> simp [h]

theorem moves_bits {env : NetEnv} {t : Nat} {T : Type} {v r : List Bit} {x : T} : Rv32.moves (evalBitsW env t 1 v) (evalBitsW env t 1 r) x =
    if evalBit env t (v.getD 0 .zero) && evalBit env t (r.getD 0 .zero) then [x] else [] := by
  simp only [Rv32.moves, wire_on, Bool.and_eq_true]

/-- The core fetches two words at a multiple of 8. -/
theorem aligned {env : NetEnv} (hv : fast.valid env) (t : Nat) : (evalBitsW env t 32 (fast.portBits "ibus_req_addr")).toNat % 8 = 0 := by
  obtain ⟨A, B, G, m⟩ := fast_memories hv
  have h := (asking (m.lines t).parts.2.2.2.1).addr
  rw [show evalBitsW env t 32 (fast.portBits "ibus_req_addr") = ireqA.eval (env t) from evalBitsW_eq_eval, h]
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
  omega

theorem board_ports {l : List Port} {s : String} (h : s ∈ board.ports.map Prod.fst) :
    (l.filter fun p => p.name ∈ board.ports.map Prod.fst).find? (·.name == s) = l.find? (·.name == s) := by
  rw [List.find?_filter]
  congr 1
  funext p
  by_cases e : p.name = s <;> simp_all

def Wires.board (v : Wires) : Board := ⟨v.mreqValid, v.mreqReady, v.mreq, v.mrespValid, v.mrespReady, v.mrespData⟩

theorem board_view {m m' : YosysModule} {env env' : NetEnv} {t : Nat}
    (h : ∀ s ∈ board.ports.map Prod.fst, ∀ w, m.portSig env s w t = m'.portSig env' s w t) : board.view m env t = (pins.view m' env' t).board := by
  simp only [board, memPorts, List.map_cons, List.map_nil, List.forall_mem_cons, String.reduceAppend] at h
  simp only [Pinout.view, Wires.board, board, pins, readReq, String.reduceAppend, h]

/-- **The processor on the FPGA, seen from its pins, runs one instruction at a time.**  The program repeats every 4 KB.  The data memory has the addresses
`inside`: at other addresses below `0x80000000`, a load gives any word and a store does nothing.  From there on are the devices. -/
theorem chip_correct {core : Netlist} (h : Realizes core fast) (rom : Nat → Word) (data : Mem) (n : Nat) :
    { circuit (chip core rom data n).logic.shell board with init_state := (chip core rom data n).valid } ⊑_sync
      downliftRV (system (simple dev) (repeated rom) data inside).toModule := by
  refine refines_downlift_of_runs ⟨rfl, rfl, by simp [board], by simp [board]⟩ fun env ⟨hl, hb⟩ => ?_
  simp only [chip, Netlist.valid, List.forall_mem_append] at hl hb
  obtain ⟨cc, ⟨cf, cl⟩, cg⟩ := hl
  obtain ⟨env', hv, same⟩ := h env cc
  have al := aligned hv
  simp only [same] at al
  have imem : Serves (repeated rom) (fun t => (traffic (pins.view fast env' t)).fetches) fun t => (traffic (pins.view fast env' t)).insns := by
    simpa only [traffic, Pinout.view, pins, YosysModule.portSig, same, moves_bits, apply_ite (List.flatMap _), List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append] using program_serves cf hb.1 al
  have dmem : Serves data (fun t => (traffic (pins.view fast env' t)).asks) (fun t => (traffic (pins.view fast env' t)).words) inside := by
    simpa only [traffic, Pinout.view, pins, YosysModule.portSig, same, moves_bits, readReq, String.reduceAppend, wire_on, Bool.decide_eq_true] using dataMemory_serves cl cg hb.2
  have seen : ∀ t, ∀ e ∈ (traffic (pins.view fast env' t)).devices, Visible e := fun t e he => by
    simp only [traffic, List.mem_append, List.mem_map] at he
    rcases he with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp [Visible, Ev.ref]
  obtain ⟨s, start, step⟩ := with_memories (fun _ => events_traffic _) seen (cpu_runs fast_sound hv) imem dmem
  refine ⟨s, start, fun t => ⟨_, ?_, step t⟩⟩
  have view : ∀ s ∈ board.ports.map Prod.fst, ∀ w, (chip core rom data n).logic.shell.portSig env s w t = fast.portSig env' s w t := fun s hs w => by
    rw [YosysModule.portSig, YosysModule.portSig, same]
    simp only [YosysModule.portBits, YosysModule.findPort?, Netlist.shell, chip, board_ports hs]
  rw [board_view view]
  generalize pins.view fast env' t = v
  simp only [Wires.board, traffic, Rv32.moves, Pinout.handshakes, board]
  split <;> split <;> simp [*, Chan.fires, List.Perm.swap]

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.chip_correct
