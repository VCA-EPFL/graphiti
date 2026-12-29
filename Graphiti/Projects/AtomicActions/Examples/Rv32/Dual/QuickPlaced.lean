/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickOnChip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickPlaced.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickPlaced.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickPlaced.Part3
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickPlaced.Part4

/-!
# The placed and routed chip does what `quick` does with its memories

`onFpga` is the circuit that the file of nextpnr describes: slices, block memories with their output registers, clock network, pads and connections.  So
neither the drawing of the netlist nor place and route has to be trusted.

- `quick_placed`: for each program and all data, what happens at the pads of the chip happens at the ports of `quick` with its memories (`OnMemories`).
- `quick_placed_clocked`: all its registers and memories have the clock of the pad `clk`.
- `quick_placed_drives`: the pads of the outputs are switched on.

This says nothing about RV32I: `QuickRouted.lean` puts it together with the theorem about `quick`.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.QuickPlaced

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

/-- **The logic of the chip has the values of `quick`** at its ports, when the memories always answer. -/
theorem quick_logic : Logic alone shared insides quickCore := .of quickCore.checked onePass insides_ports (by decide +kernel) (by decide +kernel) (by decide +kernel)

kernel_all tiles 9
kernel_all clocks 9
kernel_all cells 20

theorem routed_checked (rom : Nat → Word) (data : Mem) : quickRouted.Checked (quickChip quickCore rom data idleWires) := by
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

theorem placed_read : Graphiti.Ecp5.lfe5u85.read quickRouted.text = some onFpga := (routed_checked _ _).read_circuit

/-- What its block memories hold at first, for a program and data. -/
noncomputable def firstContents (rom : Nat → Word) (data : Mem) : Graphiti.Ecp5.Contents :=
  contentsOf quickRouted.numbers (quickChip quickCore rom data idleWires).blocks

/-- **The placed and routed chip, seen from its pads, is `quick` with its memories**, for each program and data. -/
theorem quick_placed (rom : Nat → Word) (data : Mem) :
    { circuit quickRouted.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync
      { circuit quick board with init_state := OnMemories rom data } :=
  syncRefines_trans ((routed_checked rom data).refines board) (quick_logic.chip_refines rom data idleWires)

theorem quick_placed_clocked {contents : Graphiti.Ecp5.Contents} : ∀ d ∈ onFpga.parts contents, ∀ k ∈ d.spec.clockDomains, ∃ w, k = ([.net w], true) ∧
    ∀ env, onFpga.Wired env → ∀ t, env t w = env t quickRouted.clock := (routed_checked _ _).clocked

theorem quick_placed_drives {env : NetEnv} (w : onFpga.Wired env) : ∀ a ∈ quickRouted.pads, a.2.1 = .output → ∀ x ∈ a.2.2, ∀ t, env t (x + 4) = false :=
  (routed_checked _ _).drives w

end Graphiti.AtomicActions.Rv32.Dual.QuickPlaced

#print axioms Graphiti.AtomicActions.Rv32.Dual.QuickPlaced.quick_logic
#print axioms Graphiti.AtomicActions.Rv32.Dual.QuickPlaced.quick_placed
#print axioms Graphiti.AtomicActions.Rv32.Dual.QuickPlaced.quick_placed_clocked
#print axioms Graphiti.AtomicActions.Rv32.Dual.QuickPlaced.quick_placed_drives
