/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Cycles
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Placed

/-!
# The placed and routed chip, and the official model
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.GeneralizedRV32ISpec Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Dual

/-- **The placed and routed chip, seen from its pads, implements the official model**, for each program and data.
With `clocked_traces`: the requests and answers at its pads are a trace of the model. -/
theorem chip_sail (rom : Nat → Word) (data : Mem) :
    { circuit routed.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync downliftRV (sailMachine true id (repeated rom) data) :=
  clocked_sail (fun _ => inside_align) (placed_correct rom data)

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.chip_sail
