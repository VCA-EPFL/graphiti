/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.OnChip

/-!
# The chip of `quick`

The registers that take the words of the memories (`loads`) are in the block memories: these have output registers.  The mapped logic is `core`; what is
in its place for a memory has the ports of `alone` (`QuickAlone.lean`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Ecp5
open Graphiti.RTLIL.Json hiding Cell

/-- The pins of the chip. -/
def pads : List String :=
  ["clk", "mmio_req_ready", "mmio_resp_valid", "mmio_resp_data", "mmio_req_valid", "mmio_req_addr", "mmio_req_data", "mmio_req_sel", "mmio_req_we", "mmio_resp_ready"]

/-- `core` with its memories.  The program is `rom`, 1024 instructions, and the data memory starts with `data`.  `idle` are the outputs of the data memory
that nothing reads. -/
def quickChip (core : Netlist) (rom : Nat → Word) (data : Mem) (idle : List Bit) : Chip :=
  let p := core.shell.portBits
  let w := fun s => (p s).getD 0 .zero
  { logic := { name := "rv32i_chip", ports := core.ports.filter fun p => p.name ∈ pads, cells := core.cells }
    blocks :=
      ([0, 1].map fun i => .rom (fun a k => (rom (2 * a + i)).getLsbD k) (w "clk") (w "rom_enable") (p "rom_address")
        ((List.range 32).map fun k => (p "words").getD (32 * i + k) .zero) (some (w "rom_load"))) ++
      [0, 1].map fun h => .ram (halfword data h) (w "clk") (w "ram_enable") (w "ram_write") ((List.range 2).map fun j => (p "ram_lanes").getD (2 * h + j) .zero)
        (p "ram_address") ((List.range 18).map fun k => if k % 9 < 8 then (p "ram_data").getD (16 * h + 8 * (k / 9) + k % 9) .zero else .zero)
        ((List.range 18).map fun k => if k % 9 < 8 then (p "loaded").getD (16 * h + 8 * (k / 9) + k % 9) .zero else idle.getD (2 * h + k / 9) .zero)
        (some (w "ram_load")) }

/-- For a placed netlist with these numbers of wires. -/
def idleWires : List Bit := [.net 377, .net 376, .net 379, .net 378]

end Graphiti.AtomicActions.Rv32.Dual
