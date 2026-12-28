/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Quick

/-! # The cells of `quick`, computed -/

namespace Graphiti.AtomicActions.Rv32.Dual

set_option maxRecDepth 100000 in
yosys_literal quickNet of quick

attribute [implemented_by quick] quickNet

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.quickNet.same
