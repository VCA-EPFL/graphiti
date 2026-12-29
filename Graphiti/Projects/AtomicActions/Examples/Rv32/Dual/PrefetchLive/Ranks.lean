/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedRunsLoad
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced.Text

/-!
# The placed and routed chip of `prefetch` has no loop of gates, and drives no wire twice

`ranks` has a number for each wire of the chip, as a proposal.  The checks are in the files `Part*.lean`, so that they run at the same time.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

open Graphiti.Ecp5 (Placement)

ecp5_ranks ranks on Graphiti.Ecp5.lfe5u85 from "../../mapped/prefetch.config"

kernel_copy Placement.startLive
kernel_copy Placement.tilesLive
kernel_copy Placement.booksLive
kernel_copy Placement.memoriesLive

noncomputable def live (i : Nat) : Bool := Placement.tilesLive.raw prefetchRouted ranks i

theorem liveOnce : (Placement.startLive.raw prefetchRouted ranks && Placement.booksLive.raw prefetchRouted && Placement.memoriesLive.raw prefetchRouted ranks) = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced
