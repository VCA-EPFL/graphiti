/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Netlist
import Graphiti.Projects.AtomicActions.Lowering.OnePass

/-!
# The netlist of the RV32I processor is well formed

Checks that compute: no loop of gates, nothing driven twice, one clock, and the netlist
contains the four parts.
-/

namespace Graphiti.AtomicActions.Rv32.Core

open Lowering

theorem glue_control : control.gates ⊆ glue.cells := fun c hc => by simp [glue, hc]

theorem glue_datapath : Datapath.cells ⊆ glue.cells := fun c hc => by simp [glue, hc]

theorem rtl_glue : PartOf glue rtl .net [] = true := by decide +kernel

theorem rtl_wf : rtl.wellFormed = true := wellFormed_of_onePass (by decide +kernel)

theorem rtl_clocked : ClockedBy rtl pins.clock = true := by decide +kernel

theorem fits_p : counter.fits rtl = true := by decide +kernel
theorem fits_x : registers.fits rtl = true := by decide +kernel
theorem fits_ib : ibus.fits rtl = true := by decide +kernel
theorem fits_db : dbus.fits rtl = true := by decide +kernel

-- Each cell has its own name: a file with the netlist would keep only one cell for each name.
#guard (rtl.cells.map (·.name)).Nodup

theorem rtl_ports :
    rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = pins.ports := by
  decide +kernel

end Graphiti.AtomicActions.Rv32.Core
