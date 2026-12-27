import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Lowering.Print
import Graphiti.Projects.AtomicActions.Examples.RunningTotalRTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Fast
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist

/-!
`lake env lean --run question.lean DESIGN CELLS` prints what `find.py` has to find out about the mapped netlist in the file `CELLS`.
Without `CELLS` it prints the proved netlist for Yosys.  `DESIGN` is `total` (the running total), `pipeline` or `fast`.
-/

open Graphiti.RTLIL.Json Graphiti.AtomicActions Lowering

def design : String → Option YosysModule
  | "total" => some RunningTotalRTL.rtl
  | "pipeline" => some Rv32.Pipeline.rtl
  | "fast" => some Rv32.Dual.fast
  | _ => none

def main : List String → IO UInt32
  | [d] => do
    let some m := design d | return 1
    IO.println m.file
    return 0
  | [d, cells] => do
    let some m := design d | return 1
    IO.println (Ecp5.question m (← IO.ofExcept (Ecp5.readNetlist d (← IO.FS.readFile cells))))
    return 0
  | _ => return 1
