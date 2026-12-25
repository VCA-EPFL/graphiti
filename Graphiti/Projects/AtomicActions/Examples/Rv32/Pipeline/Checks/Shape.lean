/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist
import Graphiti.Projects.AtomicActions.Lowering.OnePass

/-! The netlist of the pipeline has no loop of gates, no net driven twice, and one clock. -/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Lowering

theorem rtl_glue : PartOf glue rtl .net [] = true := by decide +kernel

theorem rtl_wf : rtl.wellFormed = true := wellFormed_of_onePass (by decide +kernel)

theorem rtl_clocked : ClockedBy rtl pins.clock = true := by decide +kernel

-- Each cell has its own name: a file with the netlist would keep only one cell for each name.
#guard (rtl.cells.map (·.name)).Nodup

theorem rtl_ports :
    rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = pins.ports := by
  decide +kernel

end Graphiti.AtomicActions.Rv32.Pipeline
