/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Netlist
import Graphiti.Projects.AtomicActions.Lowering.OnePass

/-!
# The shape of the netlist

No net has two drivers, there is no loop, and there is one clock.  The kernel computes this, which takes a few minutes.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Graphiti.RTLIL.Json (YosysModule)

theorem rtl_wf : rtl.wellFormed = true := wellFormed_of_onePass (by decide +kernel)

theorem rtl_clocked : ClockedBy rtl "clk" = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.rtl_wf
#print axioms Graphiti.AtomicActions.Rv32.Dual.rtl_clocked
