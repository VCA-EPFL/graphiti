/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Load
import Graphiti.Projects.AtomicActions.Ecp5.PlacedReport
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip

/-! `lake env lean --run check.lean CELLS CHIP.config CHIP.wires [NAMES.json]`: is the routed chip the netlist?  The checks are those of `../Dual/Placed.lean`, but compiled,
and each wrong one says where.  `NAMES.json` comes from `signals.py`. -/

open Graphiti.AtomicActions Graphiti.Ecp5

def main (a : List String) : IO UInt32 := do
  let cells :: config :: wires :: rest := a | return 2
  let core ← IO.ofExcept (Graphiti.AtomicActions.Ecp5.readNetlist "top" (← IO.FS.readFile cells))
  let p ← IO.ofExcept (placementOf lfe5u85 (← IO.ofExcept (readConfiguration (← IO.FS.readFile config))) (← IO.ofExcept (readProposal (← IO.FS.readFile wires))))
  let names ← match rest with
    | f :: _ => IO.ofExcept (Lean.Json.parse (← IO.FS.readFile f))
    | [] => pure .null
  let name (n : Nat) : String := match names.getObjVal? (toString n) with
    | .ok (.arr #[.str w, .num b]) => s!"{w}[{b}]"
    | _ => s!"net {n}"
  let l := p.faults (Rv32.Dual.chip core (fun _ => 0) (fun _ => 0) 9000) name
  for x in l do IO.println x
  IO.println (if l.isEmpty then s!"right: the chip is the netlist ({p.parts} parts for the kernel)" else "WRONG")
  return if l.isEmpty then 0 else 1
