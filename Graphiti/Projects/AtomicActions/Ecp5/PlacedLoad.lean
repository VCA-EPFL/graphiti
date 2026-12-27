/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedChip
import Graphiti.Projects.Ecp5.File

/-!
# Placements from files

`ecp5_placement p on dev from "f.config" with "f.wires"` defines `p : Placement`.  The first file is the text that nextpnr writes, and `p.layout` is what it says.
All the rest is only a proposal, which `Placement.Checked` checks.

A line of the second file is `W net wire` (the place of a wire of the netlist), `D wire n` (a wire that place and route added, and the value that it has:
`Table.meaning`), `B wire` (an output of the next block memory of the netlist),
or `I name wires` and `O name wires` (the pads of a port).
-/

namespace Graphiti.Ecp5

open Lean Elab Command
open Graphiti.RTLIL.Json (Direction)

deriving instance ToExpr for Direction

structure Proposal where
  wires : Array (Nat × Nat) := #[]
  extra : Array (Wire × Nat) := #[]
  blocks : Array Wire := #[]
  pads : Array (String × Direction × List Wire) := #[]

def readProposal (file : String) : Except String Proposal := do
  let mut p : Proposal := {}
  for l in file.splitOn "\n" do
    if let k :: name :: ws := l.splitOn " " then
      if k = "I" || k = "O" then
        p := { p with pads := p.pads.push (name, if k = "I" then .input else .output, ws.filterMap String.toNat?) }
        continue
    match (l.splitOn " ").map String.toNat?, (l.splitOn " ").head? with
    | [_, some a, some b], some "W" => p := { p with wires := p.wires.push (a, b) }
    | [_, some a, some b], some "D" => p := { p with extra := p.extra.push (a, b) }
    | [_, some a], some "B" => p := { p with blocks := p.blocks.push a }
    | [none], _ => pure ()
    | _, _ => throw s!"this line is not known: {l}"
  return p

/-- An empty table with these pages. -/
def blankTable (pages : Array Nat) : Table := shelf (pages.map (·, 0)) 0 pages.size

/-- The tables of `Placement`, for parts of `size` tiles. -/
def tablesOf (dev : Device) (l : List Block) (size : Nat) : Array Table := Id.run do
  let entries := (l.map fun b => ((b.read dev).map Circuit.entries).getD []).toArray
  let buffers := ({ arcs := dev.buffers } : Circuit).entries
  let mut pages : Std.HashSet Nat := {}
  for e in entries.push buffers do for (w, _) in e do pages := pages.insert (w / 512)
  let mut T := blankTable (pages.toArray.qsort (· < ·))
  let mut out := #[T]
  T := T.add 200 buffers id
  out := out.push T
  for i in [0:entries.size] do
    T := T.add 200 entries[i]! id
    if (i + 1) % size = 0 || i + 1 = entries.size then out := out.push T
  return out

/-- The number of tiles that the kernel reads in one step. -/
def partSize : Nat := 300

elab "ecp5_placement " c:ident " on " d:ident " from " f:str " with " g:str : command => do
  let conf ← ofExcept (readChecked (← fileHere f.getString))
  let prop ← ofExcept (readProposal (← fileHere g.getString))
  let name := (← getCurrNamespace) ++ c.getId
  let devName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let some dev := [(``lfe5u25, lfe5u25), (``lfe5u85, lfe5u85)].lookup devName | throwError "this device is not known"
  let l := conf.layout
  let ties := find (tiesOf dev l.others [])
  let mems := l.memories.flatMap fun b => (b.memory ties).getD []
  let numbers ← prop.blocks.toList.mapM fun w => match mems.find? fun m => (m.a.out ++ m.b.out).contains w with
    | some m => pure m.number
    | none => throwError "no block memory has the output {w}"
  let tables := tablesOf dev (l.others ++ l.logic.toList) partSize
  let mut table := tables.back!
  for (w, n) in prop.extra do table := table.add 1 [(w, n)] id
  let most := prop.wires.foldl (fun n a => max n (a.1 / 512)) 0
  let mut wires := blankTable (Array.range (most + 1))
  for (n, w) in prop.wires do wires := wires.add 1 [(n, w + 3)] id
  let some clock := prop.wires[0]? | throwError "no wires"
  let T := mkConst ``Table
  let constant (n : Lean.Name) (type value : Expr) : CommandElabM Expr := do
    define (name ++ n) type value
    return mkConst (name ++ n)
  let logic ← constant `logic (toTypeExpr (Book Block)) (raw (toExpr l.logic))
  let layout ← constant `text (mkConst ``Layout) (mkApp3 (mkConst ``Layout.mk) logic (longList l.others) (longList l.memories))
  let mut steps : Array Expr := #[]
  for i in [0:tables.size] do steps := steps.push (← constant (.mkSimple s!"table{i}") T (raw (toExpr tables[i]!)))
  let list := steps.foldr (init := mkApp (mkConst ``List.nil [0]) T) fun t l => mkApp3 (mkConst ``List.cons [0]) T t l
  define name (mkConst ``Placement) <| mkAppN (mkConst ``Placement.mk) #[mkConst devName, layout, list, mkConst ``partSize, raw (toExpr prop.extra.toList),
    ← constant `full T (raw (toExpr table)), ← constant `wires T (raw (toExpr wires)), raw (toExpr numbers), raw (toExpr clock.2), raw (toExpr prop.pads.toList)]
  define (name ++ `contents) (toTypeExpr (List (Nat × Nat))) (raw (toExpr conf.contents.toList))

end Graphiti.Ecp5
