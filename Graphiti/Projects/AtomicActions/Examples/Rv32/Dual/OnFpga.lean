/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.ChipRuns
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Mapped

/-!
# The processor on the ECP5

`processor rom data` is the whole chip: 4-input tables, carry chains, registers, small memories and block memories.

- `processor_correct`: what happens at its pins is what a processor does that runs one instruction at a time.
- `processor_runs`: it does run, whatever is connected to the pins.
- `processor_clocked`: all its registers and memories have the clock of the pin `clk`.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Json hiding Cell

/-- The mapped core has no wire from here on. -/
def glueWires : Nat := 9000

noncomputable def processor (rom : Nat → Word) (data : Mem) : Chip := chip mapped rom data glueWires

/-- **The processor on the FPGA, seen from its pins, runs one instruction at a time.** -/
theorem processor_correct (rom : Nat → Word) (data : Mem) :
    { circuit (processor rom data).logic.shell board with init_state := (processor rom data).valid } ⊑_sync
      downliftRV (system (simple dev) (repeated rom) data inside).toModule :=
  chip_correct mapped_realizes rom data glueWires

/-- The parts of a chip in dependency order: the gates of the memories are in the middle of the core. -/
def inOrder (core : Netlist) (rom : Nat → Word) (data : Mem) (n : Nat) : List Cell :=
  putIn (mark 0 (core.shell.portBits "ibus_req_ready" ++ core.shell.portBits "dbus_req_ready"))
    ((chip core rom data n).logic.cells.drop core.cells.length) core.cells

theorem same_parts {core : Netlist} {rom : Nat → Word} {data : Mem} {n : Nat} : ∀ x ∈ (chip core rom data n).logic.cells, x ∈ inOrder core rom data n := by
  simp [inOrder, mem_putIn, chip]

/-- The checks do not look at what is in the memories. -/
theorem same_runs {core : Netlist} {rom rom' : Nat → Word} {data data' : Mem} {n : Nat} :
    ((chip core rom data n).inOrder (inOrder core rom data n)).runs = ((chip core rom' data' n).inOrder (inOrder core rom' data' n)).runs := rfl

theorem same_clocks {core : Netlist} {rom rom' : Nat → Word} {data data' : Mem} {n : Nat} {b : Bit} :
    (chip core rom data n).clockedBy b = (chip core rom' data' n).clockedBy b := rfl

theorem blank_runs : ((chip mapped (fun _ => 0) (fun _ => 0) glueWires).inOrder (inOrder mapped (fun _ => 0) (fun _ => 0) glueWires)).runs = true := by decide +kernel

theorem blank_clocked : (chip mapped (fun _ => 0) (fun _ => 0) glueWires).clockedBy (.net 362) = true := by decide +kernel

theorem processor_clocked (rom : Nat → Word) (data : Mem) : (processor rom data).clockedBy (.net 362) = true :=
  same_clocks.trans blank_clocked

/-- **The chip has executions**, for all that is around it: `e` is its state, `out e` are the inputs that it gives in a cycle. -/
theorem processor_runs (rom : Nat → Word) (data : Mem) {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E) :
    ∃ (env : NetEnv) (e : Nat → E), (processor rom data).valid env ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ p ∈ (processor rom data).logic.ports, p.direction = .input → ∀ t, evalBitsW env t p.bits.length p.bits = out (e t) p.name p.bits.length :=
  Chip.reactive same_parts (same_runs.trans blank_runs) e₀ out next

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.processor_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.processor_clocked
#print axioms Graphiti.AtomicActions.Rv32.Dual.processor_runs
