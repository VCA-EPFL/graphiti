/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Ecp5.Print

/-! `lake env lean --run mapped.lean CELLS OUT.json` writes the netlist of parts in the file `CELLS`, which `ecp5_netlist` reads too, for Yosys and nextpnr. -/

open Graphiti.AtomicActions.Ecp5

def main : List String → IO UInt32
  | [cells, out] => do
    IO.FS.writeFile out (← IO.ofExcept (readNetlist "top" (← IO.FS.readFile cells))).file
    return 0
  | _ => return 1
