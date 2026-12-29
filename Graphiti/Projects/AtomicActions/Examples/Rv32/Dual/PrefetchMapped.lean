/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part3
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part4
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part5
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part6
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part7
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part8
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part9
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part10
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchMapped.Part11

/-!
# The logic of the chip of `prefetch` does what `alone` does

`mappedCore.checked`: for each execution of `mappedCore` there is one of `alone` with the same values at the ports (`realized`).  The checks are in the files
`PrefetchMapped/Part*.lean`.  They take a minute each, and up to 17 GB: do not run all of them at the same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Ecp5

ecp5_checked mappedCore

end Graphiti.AtomicActions.Rv32.Dual.Prefetch

#print axioms Graphiti.AtomicActions.Rv32.Dual.Prefetch.mappedCore.checked
