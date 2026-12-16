/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean

/-!
# Yosys RTLIL JSON Importer

Small, self-contained AST and parser for Yosys `write_json` output
(e.g., `yosys -p "read_verilog foo.v; proc; opt; memory_collect; write_json foo.json"`).

All Yosys JSON encodings (32-bit MSB-first binary parameter strings, `-compat-int`
integers, `$mem_v2` packed port/transparency/init bitstrings, and
`netnames.*.attributes.init`) are decoded at parse time into a typed `CellSpec`
AST with zero string parsing left for the Lean kernel.

Provides:
- Runtime parsers: `parseYosysDesign`, `parseYosysModule`, `parseYosysModuleAuto`.
- Elaboration-time helpers:
  - `yosys_module% "mod_name" "<json>"`
  - `yosys_json_file% "path/to/design.json" "mod_name"`
  so parsed circuits become plain kernel-reducible `YosysModule` literals inside proofs.
-/

namespace Graphiti.RTLIL.Json

/-! ## Compact Decoded Yosys RTLIL AST -/

/-- A single bit in a Yosys JSON `bits` array (arrays are LSB-first). -/
inductive Bit where
  | zero
  | one
  | x
  | z
  | net (id : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Port direction in a Yosys JSON module. -/
inductive Direction where
  | input
  | output
  | inout
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- A module port with its LSB-first list of bits. -/
structure Port where
  name      : String
  direction : Direction
  bits      : List Bit
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Supported unary combinational Yosys cell kinds. -/
inductive UnaryOp where
  | not | pos | neg | reduceAnd | reduceOr | logicNot
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Supported binary combinational Yosys cell kinds. -/
inductive BinaryOp where
  | and | or | xor | xnor | add | sub | mul | shl | shr | sshr
  | eq | ne | lt | le | gt | ge | logicAnd | logicOr
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Decoded write port of a Yosys `$mem_v2` cell (LSB-first bit lists). -/
structure MemWrPort where
  clkEnable : Bool := true
  clkPol    : Bool := true
  clkBits   : List Bit := []
  prioMask  : List Bool := []
  addrBits  : List Bit
  dataBits  : List Bit
  enBits    : List Bit
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Decoded read port of a Yosys `$mem_v2` cell (async or sync with optional
    enable, sync reset, per-write-port transparency mask, and output init bits). -/
structure MemRdPort where
  clkEnable  : Bool
  clkPol     : Bool := true
  clkBits    : List Bit := [.x]
  transpMask : List Bool
  ceOverSrst : Bool
  srstVal    : Nat
  initBits   : List (Nat × Bool)
  addrBits   : List Bit
  dataBits   : List Bit
  enBits     : List Bit
  srstBits   : List Bit
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Decoded operational specification of a single-clock-domain Yosys RTLIL cell. -/
inductive CellSpec where
  | unary  (op : UnaryOp) (aSigned : Bool) (wA wY : Nat) (a y : List Bit)
  | binary (op : BinaryOp) (aSigned bSigned : Bool) (wA wB wY : Nat) (a b y : List Bit)
  | mux    (w : Nat) (a b s y : List Bit)
  | pmux   (w sw : Nat) (a b s y : List Bit)
  | lut    (w : Nat) (lutMask : Nat) (a y : List Bit)
  | ff     (w : Nat) (d q : List Bit)
  | dff    (w : Nat) (clkPol : Bool) (clk d q : List Bit)
  | dffe   (w : Nat) (clkPol enPol : Bool) (clk d en q : List Bit)
  | sdff   (w : Nat) (clkPol srstPol : Bool) (srstVal : Nat) (clk d srst q : List Bit)
  | sdffe  (w : Nat) (clkPol srstPol enPol : Bool) (srstVal : Nat) (clk d en srst q : List Bit)
  | sdffce (w : Nat) (clkPol srstPol enPol : Bool) (srstVal : Nat) (clk d en srst q : List Bit)
  | mem    (width size offset abits : Nat)
           (initBits : List (Nat × Nat × Bool))
           (wrPorts : List MemWrPort)
           (rdPorts : List MemRdPort)
  | unknown (cellType : String)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- A named cell inside a Yosys JSON module. -/
structure Cell where
  name : String
  spec : CellSpec
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- A parsed Yosys JSON module, including initial net-bit values extracted from
    `netnames.*.attributes.init` and preserved non-port internal `netnames`. -/
structure YosysModule where
  name     : String
  ports    : List Port
  cells    : List Cell
  inits    : List (Nat × Bool) := []
  netnames : List (String × List Bit) := []
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- A parsed Yosys JSON design (top-level `modules` map). -/
structure YosysDesign where
  modules : List (String × YosysModule)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-! ## Module Lookup Helpers -/

@[simp] def YosysModule.inputPorts (m : YosysModule) : List Port :=
  m.ports.filter (fun p => match p.direction with | .input => true | _ => false)

@[simp] def YosysModule.outputPorts (m : YosysModule) : List Port :=
  m.ports.filter (fun p => match p.direction with | .output => true | _ => false)

@[simp] def YosysModule.findPort? (m : YosysModule) (name : String) : Option Port :=
  m.ports.find? (fun p => p.name == name)

@[simp] def YosysModule.portBits (m : YosysModule) (name : String) : List Bit :=
  ((m.findPort? name).map Port.bits).getD []

@[simp] def YosysModule.findCell? (m : YosysModule) (name : String) : Option Cell :=
  m.cells.find? (fun c => c.name == name)

/-- Look up the bit vector of any named port or internal net in `m`. -/
@[simp] def YosysModule.findNet? (m : YosysModule) (name : String) : Option (List Bit) :=
  match m.findPort? name with
  | some p => some p.bits
  | none   => (m.netnames.find? (fun kv => kv.1 == name)).map Prod.snd

@[simp] def YosysModule.netBits (m : YosysModule) (name : String) : List Bit :=
  (m.findNet? name).getD []

/-- Collect every `(clkBits, clkPol)` pair from clocked cells/memories in `m`. -/
def CellSpec.clockDomains : CellSpec → List (List Bit × Bool)
  | .dff _ pol clk _ _            => [(clk, pol)]
  | .dffe _ pol _ clk _ _ _       => [(clk, pol)]
  | .sdff _ pol _ _ clk _ _ _     => [(clk, pol)]
  | .sdffe _ pol _ _ _ clk _ _ _ _ => [(clk, pol)]
  | .sdffce _ pol _ _ _ clk _ _ _ _ => [(clk, pol)]
  | .mem _ _ _ _ _ wps rps =>
    (wps.filterMap fun wp => if wp.clkEnable then some (wp.clkBits, wp.clkPol) else none) ++
    (rps.filterMap fun rp => if rp.clkEnable then some (rp.clkBits, rp.clkPol) else none)
  | _ => []

/-- Decidable check that `m` belongs to a single positive-edge clock domain (all clocked
    FFs and memory ports share one single-bit `.net` clock with `clkPol = true`, all memory
    write ports are synchronous, and all net IDs are `≥ 2`). -/
def YosysModule.isSingleClockDomain (m : YosysModule) : Bool :=
  let doms := m.cells.flatMap (fun c => c.spec.clockDomains)
  let syncWrOk := m.cells.all fun c =>
    match c.spec with
    | .mem _ _ _ _ _ wps _ => wps.all (·.clkEnable)
    | _ => true
  let domsOk := match doms with
    | [] => true
    | (clk0, pol0) :: rest =>
      pol0 && (match clk0 with | [.net id] => id ≥ 2 | _ => false) &&
      rest.all fun (clk, pol) => clk == clk0 && pol == pol0
  let initsOk := m.inits.all fun kv => kv.1 ≥ 2
  syncWrOk && domsOk && initsOk

/-- Port signature `(name, width)` for all inputs and outputs; useful for `decide` interface checks. -/
@[simp] def YosysModule.sameInterface (m₁ m₂ : YosysModule) : Bool :=
  (m₁.inputPorts.map fun p => (p.name, p.bits.length)) ==
    (m₂.inputPorts.map fun p => (p.name, p.bits.length)) &&
  (m₁.outputPorts.map fun p => (p.name, p.bits.length)) ==
    (m₂.outputPorts.map fun p => (p.name, p.bits.length))

/-! ## Parse-Time Yosys Parameter & Bit-Bus Decoding -/

private inductive ParamVal where
  | bits (s : String)
  | nat  (n : Nat)

private def parseBinNat (s : String) : Nat :=
  s.toList.foldl (fun acc c => acc * 2 + if c == '1' then 1 else 0) 0

private def parseBinBit? (s : String) (lsbIdx : Nat) : Option Bool :=
  match s.toList.reverse[lsbIdx]? with
  | some '0' => some false
  | some '1' => some true
  | _        => none

private def ParamVal.toNat : ParamVal → Nat
  | .bits s => parseBinNat s
  | .nat n  => n

private def ParamVal.toBool (p : ParamVal) : Bool :=
  p.toNat != 0

private def ParamVal.bit? (lsbIdx : Nat) : ParamVal → Option Bool
  | .bits s => parseBinBit? s lsbIdx
  | .nat n  => some (n.testBit lsbIdx)

private def paramSliceNat (pv : Option ParamVal) (start : Nat) : Nat → Nat
  | 0     => 0
  | k + 1 =>
    let b := ((pv.bind (ParamVal.bit? (start + k))).getD false)
    (if b then 2 ^ k else 0) + paramSliceNat pv start k

private def sliceBits (bits : List Bit) (start len : Nat) : List Bit :=
  (bits.drop start).take len

/-! ## `Lean.Json` Parser for Yosys `write_json` -/

private def getObjEntries (j : Lean.Json) : Except String (List (String × Lean.Json)) :=
  match j with
  | .obj kvs => pure kvs.toList
  | _ => throw s!"expected JSON object, got: {j.compress}"

private def parseBit (j : Lean.Json) : Except String Bit :=
  match j with
  | .str "0" => pure .zero
  | .str "1" => pure .one
  | .str "x" => pure .x
  | .str "z" => pure .z
  | .num _   => .net <$> j.getNat?
  | _ => throw s!"invalid Yosys bit: {j.compress}"

private def parseBits (j : Lean.Json) : Except String (List Bit) := do
  let arr ← j.getArr?
  arr.toList.mapM parseBit

private def parseDirection (j : Lean.Json) : Except String Direction := do
  match ← j.getStr? with
  | "input"  => pure .input
  | "output" => pure .output
  | "inout"  => pure .inout
  | s => throw s!"invalid port direction: {s}"

private def parseParamVal (j : Lean.Json) : Except String ParamVal :=
  match j with
  | .str s => pure (.bits s)
  | .num _ => .nat <$> j.getNat?
  | _ => throw s!"invalid Yosys parameter value: {j.compress}"

private def parsePort (name : String) (j : Lean.Json) : Except String Port := do
  let dir ← j.getObjVal? "direction" >>= parseDirection
  let bits ← j.getObjVal? "bits" >>= parseBits
  pure { name, direction := dir, bits }

private def decodeCellSpec (ty : String)
    (params : List (String × ParamVal)) (conns : List (String × List Bit)) : CellSpec :=
  let param? (k : String) : Option ParamVal :=
    (params.find? (fun kv => kv.1 == k)).map Prod.snd
  let paramNat (k : String) (d : Nat := 0) : Nat :=
    ((param? k).map ParamVal.toNat).getD d
  let paramBool (k : String) (d : Bool := false) : Bool :=
    ((param? k).map ParamVal.toBool).getD d
  let paramBit (k : String) (lsbIdx : Nat) (d : Bool := false) : Bool :=
    ((param? k).bind (ParamVal.bit? lsbIdx)).getD d
  let conn (k : String) : List Bit :=
    ((conns.find? (fun kv => kv.1 == k)).map Prod.snd).getD []
  let wA := paramNat "A_WIDTH" (conn "A").length
  let wB := paramNat "B_WIDTH" (conn "B").length
  let wY := paramNat "Y_WIDTH" (conn "Y").length
  let aS := paramBool "A_SIGNED" false
  let bS := paramBool "B_SIGNED" false
  match ty with
  -- Unary combinational cells
  | "$not"         => .unary .not       aS wA wY (conn "A") (conn "Y")
  | "$pos"         => .unary .pos       aS wA wY (conn "A") (conn "Y")
  | "$neg"         => .unary .neg       aS wA wY (conn "A") (conn "Y")
  | "$reduce_and"  => .unary .reduceAnd aS wA wY (conn "A") (conn "Y")
  | "$reduce_or"   => .unary .reduceOr  aS wA wY (conn "A") (conn "Y")
  | "$reduce_bool" => .unary .reduceOr  aS wA wY (conn "A") (conn "Y")
  | "$logic_not"   => .unary .logicNot  aS wA wY (conn "A") (conn "Y")
  -- Binary combinational cells
  | "$and"  => .binary .and  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$or"   => .binary .or   aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$xor"  => .binary .xor  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$xnor" => .binary .xnor aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$add"  => .binary .add  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$sub"  => .binary .sub  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$mul"  => .binary .mul  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$shl"  => .binary .shl  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$shr"  => .binary .shr  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$sshr" => .binary .sshr aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$eq"   => .binary .eq   aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$ne"   => .binary .ne   aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$lt"   => .binary .lt   aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$le"   => .binary .le   aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$gt"        => .binary .gt       aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$ge"        => .binary .ge       aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$logic_and" => .binary .logicAnd aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  | "$logic_or"  => .binary .logicOr  aS bS wA wB wY (conn "A") (conn "B") (conn "Y")
  -- Multiplexers
  | "$mux" =>
    let w := paramNat "WIDTH" (conn "Y").length
    .mux w (conn "A") (conn "B") (conn "S") (conn "Y")
  | "$pmux" =>
    let w := paramNat "WIDTH" (conn "Y").length
    let sw := paramNat "S_WIDTH" (conn "S").length
    .pmux w sw (conn "A") (conn "B") (conn "S") (conn "Y")
  | "$lut" =>
    let w := paramNat "WIDTH" (conn "A").length
    let lutMask := paramNat "LUT" 0
    .lut w lutMask (conn "A") (conn "Y")
  -- Synchronous flip-flops
  | "$ff" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .ff w (conn "D") (conn "Q")
  | "$dff" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .dff w (paramBool "CLK_POLARITY" true) (conn "CLK") (conn "D") (conn "Q")
  | "$dffe" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .dffe w (paramBool "CLK_POLARITY" true) (paramBool "EN_POLARITY" true)
      (conn "CLK") (conn "D") (conn "EN") (conn "Q")
  | "$sdff" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .sdff w (paramBool "CLK_POLARITY" true) (paramBool "SRST_POLARITY" true)
      (paramNat "SRST_VALUE" 0) (conn "CLK") (conn "D") (conn "SRST") (conn "Q")
  | "$sdffe" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .sdffe w (paramBool "CLK_POLARITY" true) (paramBool "SRST_POLARITY" true)
      (paramBool "EN_POLARITY" true) (paramNat "SRST_VALUE" 0)
      (conn "CLK") (conn "D") (conn "EN") (conn "SRST") (conn "Q")
  | "$sdffce" =>
    let w := paramNat "WIDTH" (conn "Q").length
    .sdffce w (paramBool "CLK_POLARITY" true) (paramBool "SRST_POLARITY" true)
      (paramBool "EN_POLARITY" true) (paramNat "SRST_VALUE" 0)
      (conn "CLK") (conn "D") (conn "EN") (conn "SRST") (conn "Q")
  -- Synchronous memories (`$mem_v2`)
  | "$mem_v2" =>
    let width  := paramNat "WIDTH"
    let size   := paramNat "SIZE"
    let offset := paramNat "OFFSET" 0
    let abits  := paramNat "ABITS"
    let nr     := paramNat "RD_PORTS"
    let nw     := paramNat "WR_PORTS"
    let initBits : List (Nat × Nat × Bool) :=
      match param? "INIT" with
      | none => []
      | some pv =>
        (List.range size).flatMap fun addr =>
          (List.range width).filterMap fun b =>
            (pv.bit? (addr * width + b)).map fun v => (addr, b, v)
    let rawWrClk := conn "WR_CLK"
    let wrPorts : List MemWrPort :=
      (List.range nw).map fun w =>
        let prioMask : List Bool :=
          (List.range nw).map fun i =>
            match param? "WR_PRIORITY_MASK" with
            | some pv => (pv.bit? (w * nw + i)).getD (decide (i < w))
            | none    => decide (i < w)
        { clkEnable := paramBit "WR_CLK_ENABLE" w true
          clkPol    := paramBit "WR_CLK_POLARITY" w true
          clkBits   := if rawWrClk.isEmpty then [.x] else sliceBits rawWrClk w 1
          prioMask  := prioMask
          addrBits  := sliceBits (conn "WR_ADDR") (w * abits) abits
          dataBits  := sliceBits (conn "WR_DATA") (w * width) width
          enBits    := sliceBits (conn "WR_EN")   (w * width) width }
    let rawRdClk  := conn "RD_CLK"
    let rawRdEn   := conn "RD_EN"
    let rawRdSrst := conn "RD_SRST"
    let rdPorts : List MemRdPort :=
      (List.range nr).map fun r =>
        let rdInitBits : List (Nat × Bool) :=
          match param? "RD_INIT_VALUE" with
          | none => []
          | some pv =>
            (List.range width).filterMap fun b =>
              (pv.bit? (r * width + b)).map fun v => (b, v)
        let enSlice := sliceBits rawRdEn r 1
        let srstSlice := sliceBits rawRdSrst r 1
        { clkEnable  := paramBit "RD_CLK_ENABLE" r false
          clkPol     := paramBit "RD_CLK_POLARITY" r true
          clkBits    := if rawRdClk.isEmpty then [.x] else sliceBits rawRdClk r 1
          transpMask := (List.range nw).map fun w =>
                          paramBit "RD_TRANSPARENCY_MASK" (r * nw + w) false
          ceOverSrst := paramBit "RD_CE_OVER_SRST" r false
          srstVal    := paramSliceNat (param? "RD_SRST_VALUE") (r * width) width
          initBits   := rdInitBits
          addrBits   := sliceBits (conn "RD_ADDR") (r * abits) abits
          dataBits   := sliceBits (conn "RD_DATA") (r * width) width
          enBits     := if enSlice.isEmpty then [.one] else enSlice
          srstBits   := if srstSlice.isEmpty then [.zero] else srstSlice }
    .mem width size offset abits initBits wrPorts rdPorts
  | other => .unknown other

private def parseCell (name : String) (j : Lean.Json) : Except String Cell := do
  let ty ← j.getObjVal? "type" >>= Lean.Json.getStr?
  let params ← match j.getObjVal? "parameters" with
    | .ok pj =>
      let entries ← getObjEntries pj
      entries.mapM fun (k, v) => do pure (k, ← parseParamVal v)
    | .error _ => pure []
  let conns ← match j.getObjVal? "connections" with
    | .ok cj =>
      let entries ← getObjEntries cj
      entries.mapM fun (k, v) => do pure (k, ← parseBits v)
    | .error _ => pure []
  let spec := decodeCellSpec ty params conns
  match spec with
  | .unknown other => throw s!"unsupported Yosys cell type '{other}' in cell '{name}'"
  | _ => pure { name, spec }

private def extractNetInits (bits : List Bit) (initVal : ParamVal) : List (Nat × Bool) :=
  (List.range bits.length).filterMap fun i =>
    match bits[i]?, initVal.bit? i with
    | some (Bit.net id), some b => some (id, b)
    | _, _ => none

private def dedupNetInits (xs : List (Nat × Bool)) : Except String (List (Nat × Bool)) := do
  let sorted := xs.mergeSort fun a b => a.1 ≤ b.1
  let mut out : List (Nat × Bool) := []
  for (nid, b) in sorted do
    match out.getLast? with
    | some (nid', b') =>
      if nid' == nid then
        if b' != b then
          throw s!"conflicting init attributes on Yosys net bit {nid}"
      else
        out := out ++ [(nid, b)]
    | none =>
      out := [(nid, b)]
  pure out

private def parseNetInitsAndNames (portNames : List String) (j : Lean.Json) :
    Except String (List (Nat × Bool) × List (String × List Bit)) := do
  match j.getObjVal? "netnames" with
  | .error _ => pure ([], [])
  | .ok nj =>
    let entries ← getObjEntries nj
    let mut initsAcc : List (Nat × Bool) := []
    let mut namesAcc : List (String × List Bit) := []
    for (nName, netJson) in entries do
      let bits ← netJson.getObjVal? "bits" >>= parseBits
      if !portNames.contains nName && !nName.startsWith "_graphiti_init_" then
        namesAcc := namesAcc ++ [(nName, bits)]
      match netJson.getObjVal? "attributes" >>= (·.getObjVal? "init") with
      | .error _ => pure ()
      | .ok initJson =>
        let initVal ← parseParamVal initJson
        initsAcc := initsAcc ++ extractNetInits bits initVal
    let inits ← dedupNetInits initsAcc
    let netnames := namesAcc.mergeSort fun a b => a.1 ≤ b.1
    pure (inits, netnames)

private def parseYosysModuleJson (name : String) (j : Lean.Json) : Except String YosysModule := do
  let ports ← match j.getObjVal? "ports" with
    | .ok pj => (← getObjEntries pj).mapM fun (k, v) => parsePort k v
    | .error _ => pure []
  let cells ← match j.getObjVal? "cells" with
    | .ok cj => (← getObjEntries cj).mapM fun (k, v) => parseCell k v
    | .error _ => pure []
  let (inits, netnames) ← parseNetInitsAndNames (ports.map Port.name) j
  pure { name, ports, cells, inits, netnames }

/-- Parse a full Yosys `write_json` string into a `YosysDesign`. -/
def parseYosysDesign (src : String) : Except String YosysDesign := do
  let root ← Lean.Json.parse src
  let modsJson ← root.getObjVal? "modules"
  let entries ← getObjEntries modsJson
  let mods ← entries.mapM fun (k, v) => do pure (k, ← parseYosysModuleJson k v)
  pure { modules := mods }

/-- Parse a specific named module from a Yosys `write_json` string. -/
def parseYosysModule (src : String) (modName : String) : Except String YosysModule := do
  let design ← parseYosysDesign src
  match design.modules.find? (fun kv => kv.1 == modName) with
  | some (_, m) => pure m
  | none =>
    let avail := ", ".intercalate (design.modules.map Prod.fst)
    throw s!"module '{modName}' not found in Yosys JSON (available: {avail})"

/-- Parse the sole module (or `"top"`) from a Yosys `write_json` string. -/
def parseYosysModuleAuto (src : String) : Except String YosysModule := do
  let design ← parseYosysDesign src
  match design.modules with
  | [(_, m)] => pure m
  | mods =>
    match mods.find? (fun kv => kv.1 == "top") with
    | some (_, m) => pure m
    | none => throw "ambiguous Yosys JSON: multiple modules and none named 'top'"

/-! ## Elaboration-Time Macros (`yosys_module%`, `yosys_json_file%`) -/

/-- Parse an inline Yosys `write_json` string at elaboration time into a kernel-reducible
    `YosysModule` literal: `yosys_module% "counter" "{ ... }"`. -/
scoped syntax (name := yosysModuleTerm) "yosys_module% " str str : term

/-- Load and parse a Yosys `write_json` file at elaboration time into a kernel-reducible
    `YosysModule` literal: `yosys_json_file% "path/to/design.json" "counter"`. -/
scoped syntax (name := yosysJsonFileTerm) "yosys_json_file% " str str : term

/-- Evaluate a closed Lean `YosysModule` expression (e.g., an optimization pass
    `myPass mod`) at elaboration time into a plain kernel-reducible `YosysModule` literal. -/
scoped syntax (name := yosysEvalTerm) "yosys_eval% " term : term

open Lean Elab Term in
@[term_elab yosysModuleTerm]
def elabYosysModule : TermElab
  | `(yosys_module% $modName:str $jsonSrc:str), _ => do
    match parseYosysModule jsonSrc.getString modName.getString with
    | .ok m    => return toExpr m
    | .error e => throwError "yosys_module% failed: {e}"
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term in
@[term_elab yosysJsonFileTerm]
def elabYosysJsonFile : TermElab
  | `(yosys_json_file% $filePath:str $modName:str), _ => do
    let contents ← IO.FS.readFile filePath.getString
    match parseYosysModule contents modName.getString with
    | .ok m    => return toExpr m
    | .error e => throwError "yosys_json_file% failed: {e}"
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab yosysEvalTerm]
def elabYosysEval : TermElab
  | `(yosys_eval% $t:term), _ => do
    let e ← elabTerm t (some (mkConst ``YosysModule))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let m ← unsafe evalExpr YosysModule (mkConst ``YosysModule) e
    return toExpr m
  | _, _ => throwUnsupportedSyntax

end Graphiti.RTLIL.Json
