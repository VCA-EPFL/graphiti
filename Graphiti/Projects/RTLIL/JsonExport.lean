/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport

/-!
# Yosys RTLIL JSON Exporter (`read_json` Compatible)

Serializes `YosysModule` and `YosysDesign` back into Yosys `write_json` / `read_json`
JSON format so circuits constructed, rewritten, or verified in Lean can be reinjected
directly into Yosys:

```sh
yosys -p "read_json out.json; check; show"
```

Provides:
- `YosysModule.toJson`, `YosysDesign.toJson` (`Lean.Json`)
- `YosysModule.toJsonString`, `YosysDesign.toJsonString` (`String`, pretty or compact)
- `YosysModule.writeJsonFile`, `YosysDesign.writeJsonFile` (`IO Unit`)
- Wire-allocation helpers `YosysModule.nextFreeBitId` and `freshNetBits` for
  constructing or transforming `YosysModule` netlists before exporting.
-/

namespace Graphiti.RTLIL.Json

/-! ## Binary Parameter Formatting Helpers -/

/-- Format `n` as a `w`-bit MSB-first Yosys binary parameter string. -/
def formatBinNat (w n : Nat) : String :=
  String.ofList ((List.range w).reverse.map fun i => if n.testBit i then '1' else '0')

/-- Format `n` as a standard 32-bit MSB-first Yosys integer parameter string. -/
def formatBin32 (n : Nat) : String :=
  formatBinNat 32 n

/-- Format a boolean flag as a 32-bit MSB-first Yosys parameter string. -/
def formatBinBool32 (b : Bool) : String :=
  formatBin32 (if b then 1 else 0)

/-- Format a 1-bit polarity/flag as `"1"` or `"0"`. -/
def formatBin1 (b : Bool) : String :=
  if b then "1" else "0"

/-- Format an LSB-first `List Bool` into an MSB-first Yosys binary parameter string. -/
def formatBoolBitsMsb (lsbBits : List Bool) : String :=
  String.ofList (lsbBits.reverse.map fun b => if b then '1' else '0')

/-- Format an LSB-first `List (Option Bool)` into an MSB-first Yosys bitstring (`none` → `'x'`). -/
def formatOptBitsMsb (lsbBits : List (Option Bool)) : String :=
  String.ofList (lsbBits.reverse.map fun
    | some true  => '1'
    | some false => '0'
    | none       => 'x')

/-! ## Bit, Direction, Port, and Cell JSON Serialization -/

def Bit.toJson : Bit → Lean.Json
  | .zero    => .str "0"
  | .one     => .str "1"
  | .x       => .str "x"
  | .z       => .str "z"
  | .net id  => .num id

def bitsToJson (bs : List Bit) : Lean.Json :=
  .arr (bs.map Bit.toJson).toArray

def Direction.toJson : Direction → Lean.Json
  | .input  => .str "input"
  | .output => .str "output"
  | .inout  => .str "inout"

def Port.toJson (p : Port) : Lean.Json :=
  Lean.Json.mkObj [
    ("direction", p.direction.toJson),
    ("bits",      bitsToJson p.bits)
  ]

def UnaryOp.yosysType : UnaryOp → String
  | .not       => "$not"
  | .pos       => "$pos"
  | .neg       => "$neg"
  | .reduceAnd => "$reduce_and"
  | .reduceOr  => "$reduce_or"
  | .logicNot  => "$logic_not"

def BinaryOp.yosysType : BinaryOp → String
  | .and  => "$and"
  | .or   => "$or"
  | .xor  => "$xor"
  | .xnor => "$xnor"
  | .add  => "$add"
  | .sub  => "$sub"
  | .mul  => "$mul"
  | .shl  => "$shl"
  | .shr  => "$shr"
  | .sshr => "$sshr"
  | .eq   => "$eq"
  | .ne   => "$ne"
  | .lt   => "$lt"
  | .le   => "$le"
  | .gt       => "$gt"
  | .ge       => "$ge"
  | .logicAnd => "$logic_and"
  | .logicOr  => "$logic_or"

private def mkCellJson (name cellType : String)
    (params : List (String × String))
    (dirs   : List (String × String))
    (conns  : List (String × List Bit)) : Lean.Json :=
  Lean.Json.mkObj [
    ("hide_name",       .num (if name.startsWith "$" then 1 else 0)),
    ("type",            .str cellType),
    ("parameters",      Lean.Json.mkObj (params.map fun (k, v) => (k, .str v))),
    ("attributes",      Lean.Json.mkObj []),
    ("port_directions", Lean.Json.mkObj (dirs.map fun (k, d) => (k, .str d))),
    ("connections",     Lean.Json.mkObj (conns.map fun (k, bs) => (k, bitsToJson bs)))
  ]

private def normSingleBit (bs : List Bit) (fallback : Bit) : List Bit :=
  if bs.isEmpty then [fallback] else bs.take 1

def Cell.toJson (c : Cell) : Lean.Json :=
  match c.spec with
  | .unary op aS wA wY a y =>
    mkCellJson c.name op.yosysType
      [("A_SIGNED", formatBinBool32 aS),
       ("A_WIDTH",  formatBin32 wA),
       ("Y_WIDTH",  formatBin32 wY)]
      [("A", "input"), ("Y", "output")]
      [("A", a), ("Y", y)]
  | .binary op aS bS wA wB wY a b y =>
    mkCellJson c.name op.yosysType
      [("A_SIGNED", formatBinBool32 aS),
       ("B_SIGNED", formatBinBool32 bS),
       ("A_WIDTH",  formatBin32 wA),
       ("B_WIDTH",  formatBin32 wB),
       ("Y_WIDTH",  formatBin32 wY)]
      [("A", "input"), ("B", "input"), ("Y", "output")]
      [("A", a), ("B", b), ("Y", y)]
  | .mux w a b s y =>
    mkCellJson c.name "$mux"
      [("WIDTH", formatBin32 w)]
      [("A", "input"), ("B", "input"), ("S", "input"), ("Y", "output")]
      [("A", a), ("B", b), ("S", s), ("Y", y)]
  | .pmux w sw a b s y =>
    mkCellJson c.name "$pmux"
      [("WIDTH",   formatBin32 w),
       ("S_WIDTH", formatBin32 sw)]
      [("A", "input"), ("B", "input"), ("S", "input"), ("Y", "output")]
      [("A", a), ("B", b), ("S", s), ("Y", y)]
  | .lut w lutMask a y =>
    mkCellJson c.name "$lut"
      [("LUT",   formatBinNat (2 ^ w) lutMask),
       ("WIDTH", formatBin32 w)]
      [("A", "input"), ("Y", "output")]
      [("A", a), ("Y", y)]
  | .ff w d q =>
    mkCellJson c.name "$ff"
      [("WIDTH", formatBin32 w)]
      [("D", "input"), ("Q", "output")]
      [("D", d), ("Q", q)]
  | .dff w clkPol clk d q =>
    mkCellJson c.name "$dff"
      [("CLK_POLARITY", formatBin1 clkPol),
       ("WIDTH",        formatBin32 w)]
      [("CLK", "input"), ("D", "input"), ("Q", "output")]
      [("CLK", clk), ("D", d), ("Q", q)]
  | .dffe w clkPol enPol clk d en q =>
    mkCellJson c.name "$dffe"
      [("CLK_POLARITY", formatBin1 clkPol),
       ("EN_POLARITY",  formatBin1 enPol),
       ("WIDTH",        formatBin32 w)]
      [("CLK", "input"), ("D", "input"), ("EN", "input"), ("Q", "output")]
      [("CLK", clk), ("D", d), ("EN", en), ("Q", q)]
  | .sdff w clkPol srstPol srstVal clk d srst q =>
    mkCellJson c.name "$sdff"
      [("CLK_POLARITY",  formatBin1 clkPol),
       ("SRST_POLARITY", formatBin1 srstPol),
       ("SRST_VALUE",    formatBinNat w srstVal),
       ("WIDTH",         formatBin32 w)]
      [("CLK", "input"), ("D", "input"), ("SRST", "input"), ("Q", "output")]
      [("CLK", clk), ("D", d), ("SRST", srst), ("Q", q)]
  | .sdffe w clkPol srstPol enPol srstVal clk d en srst q =>
    mkCellJson c.name "$sdffe"
      [("CLK_POLARITY",  formatBin1 clkPol),
       ("EN_POLARITY",   formatBin1 enPol),
       ("SRST_POLARITY", formatBin1 srstPol),
       ("SRST_VALUE",    formatBinNat w srstVal),
       ("WIDTH",         formatBin32 w)]
      [("CLK", "input"), ("D", "input"), ("EN", "input"), ("SRST", "input"), ("Q", "output")]
      [("CLK", clk), ("D", d), ("EN", en), ("SRST", srst), ("Q", q)]
  | .sdffce w clkPol srstPol enPol srstVal clk d en srst q =>
    mkCellJson c.name "$sdffce"
      [("CLK_POLARITY",  formatBin1 clkPol),
       ("EN_POLARITY",   formatBin1 enPol),
       ("SRST_POLARITY", formatBin1 srstPol),
       ("SRST_VALUE",    formatBinNat w srstVal),
       ("WIDTH",         formatBin32 w)]
      [("CLK", "input"), ("D", "input"), ("EN", "input"), ("SRST", "input"), ("Q", "output")]
      [("CLK", clk), ("D", d), ("EN", en), ("SRST", srst), ("Q", q)]
  | .mem width size offset abits initBits wrPorts rdPorts =>
    let nw := wrPorts.length
    let nr := rdPorts.length
    let initStr :=
      if initBits.isEmpty then "x"
      else
        formatOptBitsMsb <|
          (List.range size).flatMap fun addr =>
            (List.range width).map fun b =>
              (initBits.find? fun t => t.1 == addr && t.2.1 == b).map fun t => t.2.2
    let wrPrioStr :=
      formatBoolBitsMsb <|
        (List.range nw).flatMap fun j =>
          match wrPorts[j]? with
          | some wp =>
            if wp.prioMask.length == nw then wp.prioMask
            else (List.range nw).map fun i => decide (i < j)
          | none => (List.range nw).map fun i => decide (i < j)
    let rdTranspStr :=
      formatBoolBitsMsb <|
        rdPorts.flatMap fun rp =>
          if rp.transpMask.length == nw then rp.transpMask
          else List.replicate nw false
    let rdSrstStr :=
      formatBoolBitsMsb <|
        rdPorts.flatMap fun rp =>
          (List.range width).map fun b => rp.srstVal.testBit b
    let rdInitStr :=
      formatOptBitsMsb <|
        rdPorts.flatMap fun rp =>
          (List.range width).map fun b =>
            (rp.initBits.find? fun kv => kv.1 == b).map Prod.snd
    mkCellJson c.name "$mem_v2"
      [("ABITS",                formatBin32 abits),
       ("INIT",                 initStr),
       ("MEMID",                if c.name.startsWith "$" || c.name.startsWith "\\" then c.name else s!"\\{c.name}"),
       ("OFFSET",               formatBin32 offset),
       ("RD_ARST_VALUE",        formatOptBitsMsb (List.replicate (nr * width) none)),
       ("RD_CE_OVER_SRST",      formatBoolBitsMsb (rdPorts.map (·.ceOverSrst))),
       ("RD_CLK_ENABLE",        formatBoolBitsMsb (rdPorts.map (·.clkEnable))),
       ("RD_CLK_POLARITY",      formatBoolBitsMsb (rdPorts.map (·.clkPol))),
       ("RD_COLLISION_X_MASK",  formatBoolBitsMsb (List.replicate (nr * nw) false)),
       ("RD_INIT_VALUE",        rdInitStr),
       ("RD_PORTS",             formatBin32 nr),
       ("RD_SRST_VALUE",        rdSrstStr),
       ("RD_TRANSPARENCY_MASK", rdTranspStr),
       ("RD_WIDE_CONTINUATION", formatBoolBitsMsb (List.replicate nr false)),
       ("SIZE",                 formatBin32 size),
       ("WIDTH",                formatBin32 width),
       ("WR_CLK_ENABLE",        formatBoolBitsMsb (wrPorts.map (·.clkEnable))),
       ("WR_CLK_POLARITY",      formatBoolBitsMsb (wrPorts.map (·.clkPol))),
       ("WR_PORTS",             formatBin32 nw),
       ("WR_PRIORITY_MASK",     wrPrioStr),
       ("WR_WIDE_CONTINUATION", formatBoolBitsMsb (List.replicate nw false))]
      [("RD_ADDR", "input"), ("RD_ARST", "input"), ("RD_CLK", "input"),
       ("RD_DATA", "output"), ("RD_EN", "input"), ("RD_SRST", "input"),
       ("WR_ADDR", "input"), ("WR_CLK", "input"), ("WR_DATA", "input"), ("WR_EN", "input")]
      [("RD_ADDR", rdPorts.flatMap (·.addrBits)),
       ("RD_ARST", List.replicate nr .zero),
       ("RD_CLK",  rdPorts.flatMap fun rp => normSingleBit rp.clkBits .x),
       ("RD_DATA", rdPorts.flatMap (·.dataBits)),
       ("RD_EN",   rdPorts.flatMap fun rp => normSingleBit rp.enBits .one),
       ("RD_SRST", rdPorts.flatMap fun rp => normSingleBit rp.srstBits .zero),
       ("WR_ADDR", wrPorts.flatMap (·.addrBits)),
       ("WR_CLK",  wrPorts.flatMap fun wp => normSingleBit wp.clkBits .x),
       ("WR_DATA", wrPorts.flatMap (·.dataBits)),
       ("WR_EN",   wrPorts.flatMap (·.enBits))]
  | .unknown ty =>
    mkCellJson c.name ty [] [] []

/-! ## Module & Design JSON Export -/

private def emitNamedNet (inits : List (Nat × Bool)) (emittedInits : List Nat)
    (name : String) (bits : List Bit) (hide : Nat) :
    (String × Lean.Json) × List Nat :=
  let (optInits, emitted') := bits.foldl
    (fun (acc : List (Option Bool) × List Nat) b =>
      match b with
      | .net nid =>
        if acc.2.contains nid then (acc.1 ++ [none], acc.2)
        else
          match inits.find? fun kv => kv.1 == nid with
          | some (_, v) => (acc.1 ++ [some v], nid :: acc.2)
          | none        => (acc.1 ++ [none], acc.2)
      | _ => (acc.1 ++ [none], acc.2))
    ([], emittedInits)
  let attrs :=
    if optInits.any Option.isSome then
      Lean.Json.mkObj [("init", .str (formatOptBitsMsb optInits))]
    else
      Lean.Json.mkObj []
  let entry := (name, Lean.Json.mkObj [
    ("hide_name",  .num hide),
    ("bits",       bitsToJson bits),
    ("attributes", attrs)
  ])
  (entry, emitted')

private def netnamesToJson (m : YosysModule) : Lean.Json :=
  let (portEntries, emitted1) := m.ports.foldl
    (fun (acc : List (String × Lean.Json) × List Nat) p =>
      let (entry, emitted') := emitNamedNet m.inits acc.2 p.name p.bits 0
      (acc.1 ++ [entry], emitted'))
    ([], [])
  let (namedEntries, emitted2) := m.netnames.foldl
    (fun (acc : List (String × Lean.Json) × List Nat) kv =>
      let (entry, emitted') := emitNamedNet m.inits acc.2 kv.1 kv.2 0
      (acc.1 ++ [entry], emitted'))
    ([], emitted1)
  let extraInits := m.inits.filter fun kv => !emitted2.contains kv.1
  let extraEntries := extraInits.map fun (nid, b) =>
    (s!"_graphiti_init_{nid}", Lean.Json.mkObj [
      ("hide_name",  .num 1),
      ("bits",       bitsToJson [.net nid]),
      ("attributes", Lean.Json.mkObj [("init", .str (formatBin1 b))])
    ])
  Lean.Json.mkObj (portEntries ++ namedEntries ++ extraEntries)

/-- Serialize the inner module body (without the top-level `"creator"` / `"modules"` wrapper). -/
def YosysModule.toModuleJson (m : YosysModule) : Lean.Json :=
  Lean.Json.mkObj [
    ("attributes", Lean.Json.mkObj []),
    ("ports",      Lean.Json.mkObj (m.ports.map fun p => (p.name, p.toJson))),
    ("cells",      Lean.Json.mkObj (m.cells.map fun c => (c.name, c.toJson))),
    ("netnames",   netnamesToJson m)
  ]

/-- Serialize a multi-module `YosysDesign` into full Yosys `read_json` JSON. -/
def YosysDesign.toJson (d : YosysDesign) (creator : String := "Graphiti RTLIL") : Lean.Json :=
  Lean.Json.mkObj [
    ("creator", .str creator),
    ("modules", Lean.Json.mkObj (d.modules.map fun (k, m) => (k, m.toModuleJson)))
  ]

/-- Serialize a single `YosysModule` into a standalone Yosys `read_json` JSON document. -/
def YosysModule.toJson (m : YosysModule) (creator : String := "Graphiti RTLIL") : Lean.Json :=
  YosysDesign.toJson { modules := [(m.name, m)] } creator

/-- Render a `YosysDesign` to a JSON string (pretty-printed by default). -/
def YosysDesign.toJsonString (d : YosysDesign) (pretty : Bool := true)
    (creator : String := "Graphiti RTLIL") : String :=
  let j := d.toJson creator
  if pretty then j.pretty else j.compress

/-- Render a `YosysModule` to a JSON string (pretty-printed by default). -/
def YosysModule.toJsonString (m : YosysModule) (pretty : Bool := true)
    (creator : String := "Graphiti RTLIL") : String :=
  let j := m.toJson creator
  if pretty then j.pretty else j.compress

/-- Write a `YosysDesign` directly to a `.json` file ready for `yosys -p "read_json <path>"`. -/
def YosysDesign.writeJsonFile (d : YosysDesign) (path : System.FilePath)
    (pretty : Bool := true) (creator : String := "Graphiti RTLIL") : IO Unit :=
  IO.FS.writeFile path (d.toJsonString pretty creator ++ "\n")

/-- Write a `YosysModule` directly to a `.json` file ready for `yosys -p "read_json <path>"`. -/
def YosysModule.writeJsonFile (m : YosysModule) (path : System.FilePath)
    (pretty : Bool := true) (creator : String := "Graphiti RTLIL") : IO Unit :=
  IO.FS.writeFile path (m.toJsonString pretty creator ++ "\n")

/-! ## Wire-Allocation Helpers (for Rewriting / Synthesizing `YosysModule`s) -/

private def maxBitIdInList (bs : List Bit) : Nat :=
  bs.foldl (fun acc b => match b with | .net id => max acc id | _ => acc) 0

private def maxBitIdInSpec : CellSpec → Nat
  | .unary _ _ _ _ a y => max (maxBitIdInList a) (maxBitIdInList y)
  | .binary _ _ _ _ _ _ a b y =>
    max (maxBitIdInList a) (max (maxBitIdInList b) (maxBitIdInList y))
  | .mux _ a b s y | .pmux _ _ a b s y =>
    max (max (maxBitIdInList a) (maxBitIdInList b)) (max (maxBitIdInList s) (maxBitIdInList y))
  | .lut _ _ a y => max (maxBitIdInList a) (maxBitIdInList y)
  | .ff _ d q => max (maxBitIdInList d) (maxBitIdInList q)
  | .dff _ _ clk d q => max (maxBitIdInList clk) (max (maxBitIdInList d) (maxBitIdInList q))
  | .dffe _ _ _ clk d en q =>
    max (max (maxBitIdInList clk) (maxBitIdInList d)) (max (maxBitIdInList en) (maxBitIdInList q))
  | .sdff _ _ _ _ clk d srst q =>
    max (max (maxBitIdInList clk) (maxBitIdInList d)) (max (maxBitIdInList srst) (maxBitIdInList q))
  | .sdffe _ _ _ _ _ clk d en srst q | .sdffce _ _ _ _ _ clk d en srst q =>
    max (max (maxBitIdInList clk) (maxBitIdInList d))
        (max (maxBitIdInList en) (max (maxBitIdInList srst) (maxBitIdInList q)))
  | .mem _ _ _ _ _ wrPorts rdPorts =>
    let mw := wrPorts.foldl (fun acc wp =>
      max acc (max (maxBitIdInList wp.clkBits)
        (max (maxBitIdInList wp.addrBits) (max (maxBitIdInList wp.dataBits) (maxBitIdInList wp.enBits))))) 0
    let mr := rdPorts.foldl (fun acc rp =>
      max acc (max (maxBitIdInList rp.clkBits)
        (max (maxBitIdInList rp.addrBits)
          (max (maxBitIdInList rp.dataBits) (max (maxBitIdInList rp.enBits) (maxBitIdInList rp.srstBits)))))) 0
    max mw mr
  | .unknown _ => 0

/-- Next unused Yosys net-bit ID in `m` (always `≥ 2`, since Yosys reserves `0` and `1`). -/
def YosysModule.nextFreeBitId (m : YosysModule) : Nat :=
  let mp := m.ports.foldl (fun acc p => max acc (maxBitIdInList p.bits)) 0
  let mc := m.cells.foldl (fun acc c => max acc (maxBitIdInSpec c.spec)) 0
  let mi := m.inits.foldl (fun acc kv => max acc kv.1) 0
  let mn := m.netnames.foldl (fun acc kv => max acc (maxBitIdInList kv.2)) 0
  max 2 (max (max mp mc) (max mi mn) + 1)

/-- Allocate `width` fresh consecutive net bits starting at `startId` (LSB-first). -/
def freshNetBits (startId width : Nat) : List Bit :=
  (List.range width).map fun i => .net (startId + i)

end Graphiti.RTLIL.Json
