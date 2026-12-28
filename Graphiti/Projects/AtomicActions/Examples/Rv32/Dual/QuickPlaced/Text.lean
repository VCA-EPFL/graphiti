/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedLoad
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Data
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickChip

/-!
# The placed and routed chip of `quick`: its text, and what the kernel has to compute

`../../mapped/quick.config` is the text of the chip, and `quick.wires` says where the wires of the netlist are, as a proposal.  The checks are in the files
`Part*.lean`, so that they run at the same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.QuickPlaced

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

ecp5_placement quickRouted on Graphiti.Ecp5.lfe5u85 from "../../mapped/quick.config" with "../../mapped/quick.wires"

/-! ## What the kernel computes -/

/-- The chip with empty memories: the checks do not look at what is in them. -/
noncomputable def blank : Chip := quickChip quickCore (fun _ => 0) (fun _ => 0) idleWires

kernel_copy Placement.startFits
kernel_copy Placement.gatherFits
kernel_copy Placement.kindsFit
kernel_copy Placement.extraFits
kernel_copy Placement.cellsFit
kernel_copy Placement.blocksFit
kernel_copy Placement.clocksFit
kernel_copy Placement.memoryClocksFit
kernel_copy Placement.portsFit

noncomputable def tiles (i : Nat) : Bool := Placement.gatherFits.raw quickRouted i
noncomputable def clocks (i : Nat) : Bool := Placement.clocksFit.raw quickRouted i
noncomputable def cells (i : Nat) : Bool := Placement.cellsFit.raw quickRouted (cut 500 i blank.logic.cells)

theorem single : (Placement.startFits.raw quickRouted && Placement.kindsFit.raw quickRouted && Placement.extraFits.raw quickRouted && Placement.memoryClocksFit.raw quickRouted &&
  Placement.blocksFit.raw quickRouted blank.blocks && Placement.portsFit.raw quickRouted blank.logic.ports) = true := by decide +kernel

theorem sizes : quickRouted.parts = 9 ∧ blank.logic.cells.length ≤ 500 * 20 := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual.QuickPlaced
