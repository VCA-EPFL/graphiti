/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Memories
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Memories
import Graphiti.Projects.AtomicActions.Lowering.Print

/-!
# The files that Yosys reads

`rtl.file` and `fast.file` are texts, and `measure/export.lean` writes them.  Each one means a netlist (`YosysModule.read?`), and
this netlist, connected to its memories, runs one instruction at a time, as far as the devices can see.
-/

namespace Graphiti.AtomicActions.Rv32

open Lowering Lowering.Text Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV

theorem Pipeline.file_correct (prog data : Mem) : ∃ m, YosysModule.read? rtl.file = some m ∧
    withMemories m pins traffic prog data ⊑_sync downliftRV (system (simple mmio) prog data).toModule :=
  ⟨_, read_file (by decide +kernel), sound_with_memories (rtl_sound.spec (pipeline_refines (cm := .top))).numbered prog data⟩

theorem Dual.file_correct (prog data : Mem) : ∃ m, YosysModule.read? fast.file = some m ∧
    withMemories m pins traffic prog data ⊑_sync downliftRV (system (simple dev) prog data).toModule :=
  ⟨_, read_file (by decide +kernel), sound_with_memories fast_sound.numbered prog data⟩

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.file_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.file_correct
