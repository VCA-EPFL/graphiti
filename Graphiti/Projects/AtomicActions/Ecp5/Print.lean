/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Cells
import Graphiti.Projects.AtomicActions.Lowering.Print

/-!
# A file with the mapped netlist

`m.file` is the netlist in the JSON format of Yosys, which the place and route tool reads, too.  The names of the parts and of their
parameters are those of Yosys.  Nothing is proved about this printer.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Lowering.Text

/-- The lowest `n` bits, the first one last. -/
def binary (n x : Nat) : J := .str (.ofList ((List.range n).map fun i => bitChar (x.testBit i)).reverse)

/-- The type, the parameters, the inputs, the outputs. -/
def Cell.parts : Cell → String × List (String × J) × List (String × List Bit) × List (String × List Bit)
  | .lut4 init a b c d z => ("LUT4", [("INIT", binary 16 init)], [("A", [a]), ("B", [b]), ("C", [c]), ("D", [d])], [("Z", [z])])
  | .pfumx blut alut c0 z => ("PFUMX", [], [("BLUT", [blut]), ("ALUT", [alut]), ("C0", [c0])], [("Z", [z])])
  | .l6mux21 d0 d1 sd z => ("L6MUX21", [], [("D0", [d0]), ("D1", [d1]), ("SD", [sd])], [("Z", [z])])
  | .ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout =>
    ("CCU2C", [("INIT0", binary 16 init0), ("INIT1", binary 16 init1), ("INJECT1_0", .str "NO"), ("INJECT1_1", .str "NO")],
      [("CIN", [cin]), ("A0", [a0]), ("B0", [b0]), ("C0", [c0]), ("D0", [d0]), ("A1", [a1]), ("B1", [b1]), ("C1", [c1]), ("D1", [d1])],
      [("S0", [s0]), ("S1", [s1]), ("COUT", [cout])])
  | .ff set ce clk lsr di q =>
    let (mux, ce) := match ce with | .always => ("1 ", []) | .high b => ("CE", [("CE", [b])]) | .low b => ("INV", [("CE", [b])])
    ("TRELLIS_FF", [("GSR", .str "DISABLED"), ("CEMUX", .str mux), ("CLKMUX", .str "CLK"), ("LSRMUX", .str "LSR"), ("SRMODE", .str "LSR_OVER_CE"),
      ("REGSET", .str (if set then "SET" else "RESET"))], [("CLK", [clk]), ("LSR", [lsr]), ("DI", [di])] ++ ce, [("Q", [q])])
  | .dpr16x4 init wck wre wad di rad out =>
    ("TRELLIS_DPR16X4", [("WCKMUX", .str "WCK"), ("WREMUX", .str "WRE"), ("INITVAL", binary 64 init)],
      [("WCK", [wck]), ("WRE", [wre]), ("WAD", wad), ("DI", di), ("RAD", rad)], [("DO", out)])

def Cell.json (c : Cell) (i : Nat) : String × J :=
  let (ty, ps, is, os) := c.parts
  (s!"part{i}", .obj [("hide_name", .num 1), ("type", .str ty), ("parameters", .obj ps), ("attributes", .obj []),
    ("port_directions", .obj (is.map (fun p => (p.1, .str "input")) ++ os.map fun p => (p.1, .str "output"))),
    ("connections", .obj ((is ++ os).map fun p => (p.1, ofBits p.2)))])

/-- The file. -/
def Netlist.file (m : Netlist) : String := .ofList <| J.print <| .obj [("modules", .obj [(m.name, .obj [("attributes", .obj [("top", .num 1)]),
  ("ports", .obj (m.ports.map ofPort)), ("cells", .obj (m.cells.zipIdx.map fun (c, i) => c.json i)), ("netnames", .obj [])])])]

end Graphiti.AtomicActions.Ecp5
