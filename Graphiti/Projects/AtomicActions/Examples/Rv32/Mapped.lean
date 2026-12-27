/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Equivalent
import Graphiti.Projects.AtomicActions.Examples.Rv32.Closed

/-!
# A mapped processor with its memories

`withMemories_mapped`: also when memories answer the requests, the netlist of ECP5 parts can take the place of the proved one.
The memories are still those of `Closed.lean`, outside the netlist.
-/

namespace Graphiti.AtomicActions.Rv32

open Ecp5 Lowering
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

theorem withMemories_mapped {gold : YosysModule} {m : Netlist} {more PG PM A G Q R₀ R links rams}
    (c : Checked gold m more PG PM A G Q R₀ R links rams) (wf : gold.wellFormed = true) {V : Type} (i : Pinout V) (traffic : V → Traffic)
    (prog data : Mem) : m.within (withMemories m.shell i traffic prog data) ⊑_sync withMemories gold i traffic prog data :=
  circuit_refines (i := i.devices) fun env ⟨h, _, x, y⟩ => by
    obtain ⟨env', valid, same⟩ := equivalent c wf h
    have view : ∀ {V} (i : Pinout V), i.view m.shell env = i.view gold env' := fun i =>
      funext fun t => congrArg i.read (funext fun n => funext fun w => (same t w n).symm)
    exact ⟨env', ⟨valid, view i ▸ x, view i ▸ y⟩, view _⟩

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.withMemories_mapped
