/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Placed.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Placed.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Placed.Part3
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Placed.Part4

/-!
# The placed and routed processor runs one instruction at a time

`onFpga` is the circuit that the file of nextpnr describes: slices, block memories, clock network, pads, and about 65000 connections.  So nothing before this file has to be trusted, neither
the mapper nor place and route.

- `placed_correct`: for each program and all data, what happens at its pads is what a processor does that runs one instruction at a time.
- `placed_clocked`: all its registers and memories have the clock of the pad `clk`.
- `placed_drives`: the pads of the outputs are switched on.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

kernel_all tiles 9
kernel_all clocks 9
kernel_all cells 16

theorem routed_checked (rom : Nat → Word) (data : Mem) : routed.Checked (processor rom data) := by
  have s := single
  simp only [Placement.startFits.raw_eq, Placement.kindsFit.raw_eq, Placement.extraFits.raw_eq, Placement.memoryClocksFit.raw_eq, Placement.blocksFit.raw_eq,
    Placement.portsFit.raw_eq, Bool.and_eq_true] at s
  have t := tiles.all
  have k := clocks.all
  have c := cells.all
  simp only [tiles, clocks, cells, Placement.gatherFits.raw_eq, Placement.clocksFit.raw_eq, Placement.cellsFit.raw_eq] at t k c
  refine ⟨s.1.1.1.1.1, sizes.1 ▸ t, s.1.1.1.1.2, s.1.1.1.2, fun x hx => ?_, s.1.2, sizes.1 ▸ k, s.1.1.2, s.2⟩
  obtain ⟨i, hi, m⟩ := Graphiti.Ecp5.cut_all sizes.2 (show x ∈ blank.logic.cells from hx)
  exact List.all_eq_true.mp (c i hi) x m

/-! ## The theorems -/

/-- **The circuit that the text of the routed chip describes.** -/
noncomputable def onFpga : Graphiti.Ecp5.Circuit := (routed_checked (fun _ => 0) (fun _ => 0)).circuit

theorem placed_read : Graphiti.Ecp5.lfe5u85.read routed.text = some onFpga := (routed_checked _ _).read_circuit

/-- What its block memories hold at first, for a program and data. -/
noncomputable def firstContents (rom : Nat → Word) (data : Mem) : Graphiti.Ecp5.Contents := contentsOf routed.numbers (processor rom data).blocks

/-- **The placed and routed chip, seen from its pads, runs one instruction at a time**, for each program and data. -/
theorem placed_correct (rom : Nat → Word) (data : Mem) :
    { circuit routed.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync downliftRV (system (simple dev) (repeated rom) data inside).toModule :=
  syncRefines_trans ((routed_checked rom data).refines board) (processor_correct rom data)

theorem placed_clocked {contents : Graphiti.Ecp5.Contents} : ∀ d ∈ onFpga.parts contents, ∀ k ∈ d.spec.clockDomains, ∃ w, k = ([.net w], true) ∧
    ∀ env, onFpga.Wired env → ∀ t, env t w = env t routed.clock := (routed_checked _ _).clocked

theorem placed_drives {env : NetEnv} (w : onFpga.Wired env) : ∀ a ∈ routed.pads, a.2.1 = .output → ∀ x ∈ a.2.2, ∀ t, env t (x + 4) = false :=
  (routed_checked _ _).drives w

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.placed_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.placed_clocked
#print axioms Graphiti.AtomicActions.Rv32.Dual.placed_drives
