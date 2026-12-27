/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Ecp5.ChipPrint
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip

/-! `lake env lean --run chip.lean CELLS PROGRAM.bin OUT.json` writes `processor` (`../Dual/OnFpga.lean`), with this program in its two memories. -/

open Graphiti.AtomicActions

def main : List String → IO UInt32
  | [cells, program, out] => do
    let core ← IO.ofExcept (Ecp5.readNetlist "top" (← IO.FS.readFile cells))
    let bytes ← IO.FS.readBinFile program
    let word (a : Nat) : BitVec 32 := .ofNat 32 ((List.range 4).foldr (fun k v => 256 * v + (bytes.data.getD (4 * a + k) 0).toNat) 0)
    IO.FS.writeFile out (Rv32.Dual.chip core word (fun a => word (a.toNat / 4)) 9000).file
    return 0
  | _ => return 1
