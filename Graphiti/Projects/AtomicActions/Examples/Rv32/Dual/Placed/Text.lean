/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedLoad
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.OnFpga

/-!
# The placed and routed processor: its text, and what the kernel has to compute

`../../mapped/chip.config` is the text of the chip, placed and routed with the skill `ecp5-place-route`.  `chip.wires` says where the wires of the netlist are, as a proposal.  The checks are in the files `Part*.lean`,
so that they run at the same time: about 2 minutes each.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.Ecp5 (contentsOf cut Placement)
open Graphiti.RTLIL.Json hiding Cell

ecp5_placement routed on Graphiti.Ecp5.lfe5u85 from "../../mapped/chip.config" with "../../mapped/chip.wires"

/-! ## What the kernel computes -/

/-- The chip with empty memories: the checks do not look at what is in them. -/
noncomputable def blank : Chip := processor (fun _ => 0) (fun _ => 0)

kernel_copy Placement.startFits
kernel_copy Placement.gatherFits
kernel_copy Placement.kindsFit
kernel_copy Placement.extraFits
kernel_copy Placement.cellsFit
kernel_copy Placement.blocksFit
kernel_copy Placement.clocksFit
kernel_copy Placement.memoryClocksFit
kernel_copy Placement.portsFit

noncomputable def tiles (i : Nat) : Bool := Placement.gatherFits.raw routed i
noncomputable def clocks (i : Nat) : Bool := Placement.clocksFit.raw routed i
noncomputable def cells (i : Nat) : Bool := Placement.cellsFit.raw routed (cut 500 i blank.logic.cells)

theorem single : (Placement.startFits.raw routed && Placement.kindsFit.raw routed && Placement.extraFits.raw routed && Placement.memoryClocksFit.raw routed &&
  Placement.blocksFit.raw routed blank.blocks && Placement.portsFit.raw routed blank.logic.ports) = true := by decide +kernel

theorem sizes : routed.parts = 8 ∧ blank.logic.cells.length ≤ 500 * 16 := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual
