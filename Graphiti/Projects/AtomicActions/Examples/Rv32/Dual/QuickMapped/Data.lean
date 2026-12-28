/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickAlone

/-!
# The logic of the chip of `quick`

`quickCore` is the netlist of the chip without its block memories: tables, carry chains, registers and small memories.  It was drawn by
programs that are not trusted.  The kernel compares it with `alone` (`QuickMapped.lean`).  The checks are in the files `Part*.lean`, so that they run at the
same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Ecp5

ecp5_realized quickCore from "../../mapped/quick" of alone

end Graphiti.AtomicActions.Rv32.Dual
