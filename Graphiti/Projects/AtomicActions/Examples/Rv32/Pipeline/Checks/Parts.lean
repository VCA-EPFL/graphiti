/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist

/-! The netlist of the pipeline contains its small parts. -/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Lowering

theorem fits_x : uX.fits rtl = true := by decide +kernel
theorem fits_p : uP.fits rtl = true := by decide +kernel
theorem fits_mm : uMm.fits rtl = true := by decide +kernel
theorem fits_d : uD.fits rtl = true := by decide +kernel
theorem fits_e : uE.fits rtl = true := by decide +kernel

end Graphiti.AtomicActions.Rv32.Pipeline
