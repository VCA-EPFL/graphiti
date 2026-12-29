/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Blocks
import Graphiti.Projects.AtomicActions.Ecp5.Print

/-!
# A file with a whole chip

`c.file` is the chip in the JSON format of Yosys, with its block memories as `DP16KD`.  Nothing is proved about this printer.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Lowering.Text

/-- The first contents: 64 lines of 16 words of 18 bits, each with 2 bits that are not used. -/
def initLines (f : Nat → Nat → Bool) : List (String × J) := (List.range 64).map fun l =>
  let hex := (Nat.toDigits 16 l).map Char.toUpper
  ("INITVAL_" ++ (if l < 16 then "0" else "") ++ .ofList hex,
    .str (.ofList ((List.range 320).map fun i => bitChar (decide (i % 20 < 18) && f (16 * l + i / 20) (i % 20))).reverse))

def BlockRam.parts : BlockRam → List (String × J) × List (String × List Bit) × List (String × List Bit)
  | .ram init clk ce we lanes addr di out load =>
    let at' := fun (l : List Bit) k => [l.getD k .zero]
    (width 18 18 load ++ initLines init,
      side "A" clk ce we load ++ side "B" .zero .zero .zero none ++
        (List.range 14).map (fun k => (s!"ADA{k}", if k < 2 then at' lanes k else if k < 4 then [.zero] else at' addr (k - 4))) ++
        (List.range 18).map (fun k => (s!"DIA{k}", at' di k)),
      (List.range 18).map fun k => (s!"DOA{k}", at' out k))
  | .nibble init clk ce we off addr di out load =>
    let at' := fun (l : List Bit) k => [l.getD k .zero]
    (width 4 4 load ++ initLines (fun a k => k % 9 < 8 && init (4 * a + 2 * (k / 9) + k % 9 / 4) (k % 9 % 4)),
      (side "A" clk ce we load).map (fun p => if p.1 = "CSA0" then (p.1, [off]) else p) ++ side "B" .zero .zero .zero none ++
        (List.range 12).map (fun k => (s!"ADA{k + 2}", at' addr k)) ++ (List.range 4).map (fun k => (s!"DIA{k}", at' di k)),
      (List.range 4).map fun k => (s!"DOA{k}", at' out k))
  | .rom init clk ce addr out load => if addr.length = 11 then
    (width 9 9 load ++ initLines fun a k => init (2 * a + k / 9) (k % 9),
      side "A" .zero .zero .zero none ++ side "B" clk ce .zero load ++ (List.range 11).map (fun k => (s!"ADB{k + 3}", [addr.getD k .zero])),
      (List.range out.length).map fun k => (s!"DOB{k}", [out.getD k .zero]))
  else
    (width 36 36 load ++ initLines fun a k => init (a / 2) (18 * (a % 2) + k),
      side "A" (load.elim .zero fun _ => clk) .zero .zero load ++ side "B" clk ce .zero load ++
        (List.range 14).map (fun k => (s!"ADB{k}", if k < 5 then [.zero] else [addr.getD (k - 5) .zero])),
      (List.range out.length).map fun k => (if k < 18 then s!"DOA{k}" else s!"DOB{k - 18}", [out.getD k .zero]))
where
  width a b load := let mode := J.str (if load.isSome then "OUTREG" else "NOREG")
    [("DATA_WIDTH_A", binary 32 a), ("DATA_WIDTH_B", binary 32 b), ("REGMODE_A", mode), ("REGMODE_B", mode),
    ("RESETMODE", .str "SYNC"), ("ASYNC_RESET_RELEASE", .str "SYNC"), ("CSDECODE_A", .str "0b000"), ("CSDECODE_B", .str "0b000"),
    ("CLKAMUX", .str "CLKA"), ("CLKBMUX", .str "CLKB"), ("WRITEMODE_A", .str "READBEFOREWRITE"), ("WRITEMODE_B", .str "READBEFOREWRITE"),
    ("GSR", .str "DISABLED")]
  side s clk ce we load := [("CLK" ++ s, [clk]), ("CE" ++ s, [ce]), ("WE" ++ s, [we]), ("OCE" ++ s, [load.getD .one]), ("RST" ++ s, [.zero]),
    ("CS" ++ s ++ "0", [.zero]), ("CS" ++ s ++ "1", [.zero]), ("CS" ++ s ++ "2", [.zero])]

def BlockRam.json (b : BlockRam) (i : Nat) : String × J :=
  let (ps, is, os) := b.parts
  (s!"block{i}", .obj [("hide_name", .num 1), ("type", .str "DP16KD"), ("parameters", .obj ps), ("attributes", .obj []),
    ("port_directions", .obj (is.map (fun p => (p.1, .str "input")) ++ os.map fun p => (p.1, .str "output"))),
    ("connections", .obj ((is ++ os).map fun p => (p.1, ofBits p.2)))])

/-- The file. -/
def Chip.file (c : Chip) : String := .ofList <| J.print <| .obj [("modules", .obj [(c.logic.name, .obj [("attributes", .obj [("top", .num 1)]),
  ("ports", .obj (c.logic.ports.map ofPort)),
  ("cells", .obj (c.logic.cells.zipIdx.map (fun (x, i) => x.json i) ++ c.blocks.zipIdx.map fun (x, i) => x.json i)), ("netnames", .obj [])])])]

end Graphiti.AtomicActions.Ecp5
