/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist

/-! The netlist of the pipeline contains the port to the instructions. -/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Lowering

theorem fits_ib : uIb.fits rtl = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Pipeline
