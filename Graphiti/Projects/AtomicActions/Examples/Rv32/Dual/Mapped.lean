/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.FastShape

/-!
# The processor with two instructions per cycle, in the parts of an ECP5

`mapped` is the netlist that Yosys made from `fast`.  Yosys is not trusted: the kernel compares the two netlists (`mapped.checked`).
This takes a few minutes and 7 GB.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Json

ecp5_netlist mapped from "../mapped/fast" of fast

/-- **The parts do what the proved netlist does**, as far as the ports can see. -/
theorem mapped_realizes (env : NetEnv) (h : mapped.valid env) :
    ∃ env', fast.valid env' ∧ ∀ t w n, evalBitsW env' t w (fast.portBits n) = evalBitsW env t w (mapped.shell.portBits n) :=
  equivalent mapped.checked fast_wf h

theorem mapped_clocked : mapped.clockedBy (.net 362) = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.mapped_realizes
#print axioms Graphiti.AtomicActions.Rv32.Dual.mapped_clocked
