/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickChip

/-!
# The chip of `prefetch`, with 16 KB for the program and 16 KB for the data

Each memory is eight block memories, and each of these has some bits of all words (`programBits`, `dataBits`).  Which bits are together was chosen for short
wires.  The large table of `prefetch` is not here: its outputs are wires that nothing drives, so they have any value.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Lowering Ecp5
open Graphiti.RTLIL.Json hiding Cell

/-- The bits of two instructions in each block memory. -/
def programBits : List (List Nat) :=
  [[39, 7, 15, 8, 47, 14, 3, 13], [0, 12, 40, 1, 41, 9, 4, 35], [42, 6, 10, 38, 16, 36, 48, 2], [5, 17, 49, 50, 18, 34, 37, 46],
    [44, 51, 19, 45, 11, 43, 25, 26], [32, 33, 57, 58, 52, 20, 21, 53], [30, 27, 28, 54, 31, 63, 22, 59], [60, 56, 55, 24, 23, 62, 29, 61]]

/-- The bits of a data word in each block memory: they are in the same byte. -/
def dataBits : List (List Nat) :=
  [[8, 9, 10, 11], [12, 13, 14, 15], [0, 1, 2, 3], [4, 5, 6, 7], [28, 29, 30, 31], [24, 25, 26, 27], [20, 21, 22, 23], [16, 17, 18, 19]]

/-- `core` with its memories.  The program is `rom`, 4096 instructions, and the data memory starts with `data`. -/
def bigChip (core : Netlist) (rom : Nat → Word) (data : Mem) : Chip :=
  let p := core.shell.portBits
  let w := fun s => (p s).getD 0 .zero
  { logic := { name := "rv32i_chip", ports := core.ports.filter fun p => p.name ∈ pads, cells := core.cells }
    blocks :=
      (programBits.map fun l => .rom (fun a i => (rom (2 * a + l.getD i 0 / 32)).getLsbD (l.getD i 0 % 32)) (w "clk") (w "rom_enable") (p "rom_address")
        (l.map fun k => (p "words").getD k .zero) (some (w "rom_load"))) ++
      dataBits.map fun l => .nibble (fun a i => (data (.ofNat 32 (4 * a))).getLsbD (l.getD i 0)) (w "clk") (w "ram_enable") ((p "ram_writes").getD (l.getD 0 0 / 8) .zero)
        (w "ram_off") (p "ram_address") (l.map fun k => (p "ram_data").getD k .zero) (l.map fun k => (p "loaded").getD k .zero) (some (w "ram_load")) }

end Graphiti.AtomicActions.Rv32.Dual.Prefetch
