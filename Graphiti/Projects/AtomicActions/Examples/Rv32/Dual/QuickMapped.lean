/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part3
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part4
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part5
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part6
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part7
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part8
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part9
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part10
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickMapped.Part11

/-!
# The logic of the chip of `quick` does what `alone` does

`quickCore.checked`: for each execution of `quickCore` there is one of `alone` with the same values at the ports (`realized`).  The checks are in the files
`QuickMapped/Part*.lean`.  They take a minute each, and up to 17 GB: do not run all of them at the same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Ecp5

ecp5_checked quickCore

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.quickCore.checked
