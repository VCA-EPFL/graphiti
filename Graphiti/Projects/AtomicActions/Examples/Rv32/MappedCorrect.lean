/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Mapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Mapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Memories
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Mapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Memories

/-!
# The mapped processors run one instruction at a time

The parts of an ECP5, with memories at their ports, implement the simple processor with the same memories, as far as the devices can see.
-/

namespace Graphiti.AtomicActions.Rv32

open Lowering
open Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV

theorem Pipeline.mapped_with_memories (prog data : Mem) :
    mapped.within (withMemories mapped.shell pins traffic prog data) ⊑_sync downliftRV (system (simple mmio) prog data).toModule :=
  syncRefines_trans (withMemories_mapped mapped.checked rtl_wf pins traffic prog data) (rtl_with_memories prog data)

theorem Dual.mapped_with_memories (prog data : Mem) :
    mapped.within (withMemories mapped.shell pins traffic prog data) ⊑_sync downliftRV (system (simple dev) prog data).toModule :=
  syncRefines_trans (withMemories_mapped mapped.checked fast_wf pins traffic prog data) (fast_with_memories prog data)

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.mapped_with_memories
#print axioms Graphiti.AtomicActions.Rv32.Dual.mapped_with_memories
