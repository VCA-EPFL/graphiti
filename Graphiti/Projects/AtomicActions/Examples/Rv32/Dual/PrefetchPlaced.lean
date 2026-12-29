/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchOnChip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced.Part3
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced.Part4

/-!
# The placed and routed chip does what `prefetch` does with its memories

`onFpga` is the circuit that the file of nextpnr describes: slices, block memories with their output registers, clock network, pads and connections.  So
neither the drawing of the netlist nor place and route has to be trusted.

The large table of `prefetch` is a block memory that is written with words of 36 bits.  Lean has no model of this form, so its outputs may have any value here.

- `prefetch_placed`: for each program and all data, what happens at the pads of the chip happens at the ports of `prefetch` with its memories (`OnMemories`).
- `prefetch_placed_clocked`: all its registers and memories, except this table, have the clock of the pad `clk`.
- `prefetch_placed_drives`: the pads of the outputs are switched on.

This says nothing about RV32I: `PrefetchRouted.lean` puts it together with the theorem about `prefetch`.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

/-- **The logic of the chip has the values of `prefetch`** at its ports, when the memories always answer. -/
theorem prefetch_logic : Logic Prefetch.alone Prefetch.shared Prefetch.insides Prefetch.mappedCore :=
  .of Prefetch.mappedCore.checked Prefetch.onePass Prefetch.insides_ports (by decide +kernel) (by decide +kernel) (by decide +kernel)

kernel_all tiles 10
kernel_all clocks 10
kernel_all cells 21

theorem routed_checked (rom : Nat → Word) (data : Mem) : prefetchRouted.Checked (Prefetch.bigChip Prefetch.mappedCore rom data) := by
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

theorem placed_read : Graphiti.Ecp5.lfe5u85.read prefetchRouted.text = some onFpga := (routed_checked _ _).read_circuit

/-- What its block memories hold at first, for a program and data. -/
noncomputable def firstContents (rom : Nat → Word) (data : Mem) : Graphiti.Ecp5.Contents :=
  contentsOf prefetchRouted.numbers (Prefetch.bigChip Prefetch.mappedCore rom data).blocks

/-- **The placed and routed chip, seen from its pads, is `prefetch` with its memories**, for each program and data. -/
theorem prefetch_placed (rom : Nat → Word) (data : Mem) :
    { circuit prefetchRouted.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync
      { circuit prefetch board with init_state := Prefetch.OnMemories rom data } :=
  syncRefines_trans ((routed_checked rom data).refines board) (Prefetch.chip_refines prefetch_logic rom data)

theorem prefetch_placed_clocked {contents : Graphiti.Ecp5.Contents} : ∀ d ∈ onFpga.parts contents, ∀ k ∈ d.spec.clockDomains, ∃ w, k = ([.net w], true) ∧
    ∀ env, onFpga.Wired env → ∀ t, env t w = env t prefetchRouted.clock := (routed_checked _ _).clocked

theorem prefetch_placed_drives {env : NetEnv} (w : onFpga.Wired env) : ∀ a ∈ prefetchRouted.pads, a.2.1 = .output → ∀ x ∈ a.2.2, ∀ t, env t (x + 4) = false :=
  (routed_checked _ _).drives w

end Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_logic
#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_placed
#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_placed_clocked
#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_placed_drives
