/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedLoad
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Data
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchChip

/-!
# The placed and routed chip of `prefetch`: its text, and what the kernel has to compute

`../../mapped/prefetch.config` is the text of the chip, and `prefetch.wires` says where the wires of the netlist are, as a proposal.  The checks are in the files
`Part*.lean`, so that they run at the same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

ecp5_placement prefetchRouted on Graphiti.Ecp5.lfe5u85 from "../../mapped/prefetch.config" with "../../mapped/prefetch.wires"

/-! ## What the kernel computes -/

/-- The chip with empty memories: the checks do not look at what is in them. -/
noncomputable def blank : Chip := Prefetch.bigChip Prefetch.mappedCore (fun _ => 0) (fun _ => 0)

kernel_copy Placement.startFits
kernel_copy Placement.gatherFits
kernel_copy Placement.kindsFit
kernel_copy Placement.extraFits
kernel_copy Placement.cellsFit
kernel_copy Placement.blocksFit
kernel_copy Placement.clocksFit
kernel_copy Placement.memoryClocksFit
kernel_copy Placement.portsFit

noncomputable def tiles (i : Nat) : Bool := Placement.gatherFits.raw prefetchRouted i
noncomputable def clocks (i : Nat) : Bool := Placement.clocksFit.raw prefetchRouted i
noncomputable def cells (i : Nat) : Bool := Placement.cellsFit.raw prefetchRouted (cut 500 i blank.logic.cells)

theorem single : (Placement.startFits.raw prefetchRouted && Placement.kindsFit.raw prefetchRouted && Placement.extraFits.raw prefetchRouted && Placement.memoryClocksFit.raw prefetchRouted &&
  Placement.blocksFit.raw prefetchRouted blank.blocks && Placement.portsFit.raw prefetchRouted blank.logic.ports) = true := by decide +kernel

theorem sizes : prefetchRouted.parts = 10 ∧ blank.logic.cells.length ≤ 500 * 21 := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced
