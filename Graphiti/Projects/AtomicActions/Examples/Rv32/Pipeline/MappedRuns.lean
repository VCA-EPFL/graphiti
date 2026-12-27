/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Runs
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Mapped
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Memories

/-!
# The mapped processor has executions with its memories
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Ecp5 Lowering
open Graphiti.RTLIL Graphiti.RTLIL.Json

theorem mapped_runs : mapped.runs = true := by decide +kernel

/-- **Such executions exist**, for every timing of the memories and for all devices. -/
theorem mapped_memories_exist (c : Timing) (prog data : Mem) :
    ∃ env x y, mapped.valid env ∧
      ServesBy x prog (fun t => (traffic (pins.view mapped.shell env t)).fetches) (fun t => (traffic (pins.view mapped.shell env t)).insns) ∧
      ServesBy y data (fun t => (traffic (pins.view mapped.shell env t)).asks) (fun t => (traffic (pins.view mapped.shell env t)).words) ∧
      ∀ t, ∀ p ∈ pins.ports, p.2.1 = .input → mapped.shell.portSig env p.1 p.2.2 t = c.inputs 1 (x t) (y t) t p.1 p.2.2 :=
  have ⟨react, valid⟩ := Netlist.reactive mapped_runs
  have ⟨env, x, y, h, rest⟩ := memories_exist_of react (by decide +kernel) c prog data
  ⟨env, x, y, valid env h, rest⟩

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.mapped_memories_exist
