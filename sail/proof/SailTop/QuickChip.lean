/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Cycles
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickRouted

/-!
# The placed and routed 200 MHz chip, and the official model
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.GeneralizedRV32ISpec Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Dual Dual.QuickPlaced

/-- **The placed and routed chip, seen from its pads, implements the official model**, for each program and data.  Its memories repeat every 4 KB, so this
is the model with memory at each address below the devices, where addresses with the same `around` are one place. -/
theorem quick_chip_sail (rom : Nat → Word) (data : Mem) :
    { circuit quickRouted.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync
      downliftRV (sailMachine false around (repeated rom) data) :=
  clocked_sail (by simp) (quick_placed_correct rom data)

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.quick_chip_sail
