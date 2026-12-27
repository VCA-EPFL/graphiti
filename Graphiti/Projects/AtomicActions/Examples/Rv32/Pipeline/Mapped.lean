/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Checks.Shape

/-!
# The processor with a pipeline, in the parts of an ECP5

`mapped` is the netlist that Yosys made from `rtl`.  Yosys is not trusted: the kernel compares the two netlists (`mapped.checked`).
This takes a few minutes and 7 GB.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Json

ecp5_netlist mapped from "../mapped/pipeline" of rtl

/-- **The parts do what the proved netlist does**, as far as the ports can see. -/
theorem mapped_realizes (env : NetEnv) (h : mapped.valid env) :
    ∃ env', rtl.valid env' ∧ ∀ t w n, evalBitsW env' t w (rtl.portBits n) = evalBitsW env t w (mapped.shell.portBits n) :=
  equivalent mapped.checked rtl_wf h

theorem mapped_clocked : mapped.clockedBy (.net 429) = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.mapped_realizes
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.mapped_clocked
