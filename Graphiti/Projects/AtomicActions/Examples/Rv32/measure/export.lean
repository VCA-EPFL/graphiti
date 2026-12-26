import Graphiti.Projects.AtomicActions.Lowering.Print
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Fast
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Netlist

/-!
`lake env lean --run export.lean DESIGN DIR` writes two files: `netlist.json`, for Yosys, and `hints.json`, for the other scripts.
`DESIGN` is `pipeline` (one instruction per cycle), `dual` (two) or `fast` (two, with a faster clock).

`netlist.json` is `rtl.file`, about which there is a theorem: it means the netlist that was proved (`Files.lean`).  As a second
check, the other reader of this repository, which uses the JSON parser of Lean, has to agree.
The hints are names for words, and bits that should be one table.  Nothing has to be proved about them.
-/

open Graphiti.RTLIL.Json
open Graphiti.AtomicActions.Rv32 Graphiti.AtomicActions.Lowering

/-- The nets that a line drives: the first one and how many. -/
def drives : Line → List (Nat × Nat)
  | .wire (w := w) (.net n _) _ | .reg (w := w) (.net n _) .. => [(n, w)]
  | _ => []

/-- The first net of each register, and its width. -/
def registers (m : YosysModule) : List (Nat × Nat) :=
  m.cells.flatMap fun c => match c.spec with
    | .dff _ _ _ _ q | .dffe _ _ _ _ _ _ q => q.filterMap fun b => match b with | .net n => some (n, 1) | _ => none
    | _ => []

def hints (words : List (Nat × Nat)) (tables late : List Nat) : String :=
  s!"\{\"words\":{words.map fun w => [w.1, w.2]},\"tables\":{tables},\"late\":{late}}"

namespace Graphiti.AtomicActions.Rv32.Dual
open Exp (mux)

def netOf : Exp w → Nat
  | .net n _ => n
  | _ => 0

/-- Each bit of these lines is one table of at most six inputs: the new equations, except the words that the mapper does better. -/
def tables : List Nat :=
  let mapper := [Fast.loaded got drespD sizeM 0, Fast.loaded gotDev mrespD sizeM 0].map Line.key ++ Fast.places.map Line.key ++
    [netOf nextPc, netOf target, netOf elsewhere, netOf (file opC0), 1666 + 4480, 6384 + 48]
  ((Fast.request ++ Fast.next ++ Fast.shape ++ Fast.operands ++ Fast.targets ++ Fast.control ++ Fast.after).filter fun l =>
    !mapper.contains l.key).flatMap (fun l => (drives l).flatMap fun (n, w) => (List.range w).map (n + ·)) ++
    [back, ireqV, off0, off1, badTarget, wrong, wrongFirst, jumped].map netOf

end Graphiti.AtomicActions.Rv32.Dual

/-- In the order of the other reader. -/
def sorted (m : YosysModule) : YosysModule :=
  { m with ports := m.ports.mergeSort (·.name ≤ ·.name), cells := m.cells.mergeSort (·.name ≤ ·.name), inits := m.inits.mergeSort (·.1 ≤ ·.1), netnames := [] }

def write (m : YosysModule) (hints dir : String) : IO UInt32 := do
  match parseYosysModule m.file m.name with
  | .ok m' => if sorted m' != sorted m.numbered then throw (.userError "the two readers do not agree")
  | .error e => throw (.userError e)
  IO.FS.writeFile (dir ++ "/netlist.json") m.file
  IO.FS.writeFile (dir ++ "/hints.json") hints
  return 0

def main : List String → IO UInt32
  | ["pipeline", dir] => write Pipeline.rtl (hints (registers Pipeline.rtl) [] []) dir
  | ["dual", dir] => write Dual.rtl (hints (Dual.lines.flatMap drives) [] []) dir
  | ["fast", dir] => write Dual.fast (hints (Dual.Fast.lines.flatMap drives) Dual.tables [1709]) dir
  | _ => do IO.eprintln "export.lean DESIGN DIR"; return 1
