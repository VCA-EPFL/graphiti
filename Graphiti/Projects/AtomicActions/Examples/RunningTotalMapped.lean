/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.RunningTotalRTL
import Graphiti.Projects.AtomicActions.Ecp5.Runs

/-!
# The running total, in the parts of an ECP5

`mapped` is the netlist that Yosys made from `rtl`, with 3 tables, 4 pieces of a carry chain and 26 registers.  Yosys is not trusted:
`mapped.checked` compares the two netlists, and `mapped_correct` says that the parts implement the spec.
-/

namespace Graphiti.AtomicActions.RunningTotalRTL

open Ecp5 Lowering
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV

ecp5_netlist mapped from "mapped/total" of rtl

theorem mapped_clocked : mapped.clockedBy (.net 3) = true := by decide +kernel

/-- For all inputs, also when they depend on earlier outputs, there is an execution. -/
theorem mapped_reactive : Reactive mapped.rtlil ∧ ∀ env, mapped.rtlil.valid env → mapped.valid env :=
  Netlist.reactive (by decide +kernel)

theorem mapped_correct : mapped.within (circuit mapped.shell pins) ⊑_sync downliftRV spec :=
  syncRefines_trans (mapped.checked.refines (by decide +kernel) pins) rtl_correct

end Graphiti.AtomicActions.RunningTotalRTL

#print axioms Graphiti.AtomicActions.RunningTotalRTL.mapped_correct
#print axioms Graphiti.AtomicActions.RunningTotalRTL.mapped_reactive
