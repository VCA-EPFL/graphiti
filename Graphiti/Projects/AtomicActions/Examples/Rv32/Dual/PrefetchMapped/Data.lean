/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchAlone

/-!
# The logic of the chip of `prefetch`

`mappedCore` is the netlist of the chip without its block memories, as `quickCore` (`QuickMapped/Data.lean`).  The kernel compares it with `alone`.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Ecp5

ecp5_realized mappedCore from "../../mapped/prefetch" of alone

end Graphiti.AtomicActions.Rv32.Dual.Prefetch
