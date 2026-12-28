/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedLoad
import Graphiti.Projects.AtomicActions.Ecp5.PlacedRuns

/-!
# Ranks for the wires of a chip

`ecp5_ranks r on dev from "f.config"` defines the table `r` that `Placement.Live` needs.  It is a proposal: the kernel checks it.
-/

namespace Graphiti.Ecp5

open Lean Elab Command
open Graphiti.RTLIL.Json (CellSpec Bit Cell)

/-- What a gate drives, and what it reads. -/
def gateOf (c : Cell) : Option (Wire × List Wire) :=
  let nets := fun l : List Bit => l.filterMap fun | .net n => some n | _ => none
  match c.spec with
  | .lut _ _ a [.net y] => some (y, nets a)
  | .mem _ _ _ _ _ _ [rp] => match rp.clkEnable, rp.dataBits with
    | false, [.net y] => some (y, nets rp.addrBits)
    | _, _ => none
  | _ => none

/-- The length of the longest path of gates to each wire. -/
def ranksOf (cells : List Cell) : Except String (Array (Wire × Nat)) := do
  let mut drivers : Std.HashMap Wire (List Wire) := {}
  for c in cells do if let some (y, a) := gateOf c then drivers := drivers.insert y a
  let mut ranks : Std.HashMap Wire Nat := {}
  let mut left := drivers.toList
  while !left.isEmpty do
    let mut later := []
    for (y, a) in left do
      if a.all fun w => !drivers.contains w || ranks.contains w then ranks := ranks.insert y (1 + a.foldl (fun n w => max n (ranks.getD w 0)) 0)
      else later := (y, a) :: later
    if later.length = left.length then throw s!"these wires are in a loop of gates, or behind one: {(left.take 20).map (·.1)}"
    left := later
  return ranks.toArray.qsort fun a b => a.1 < b.1

elab "ecp5_ranks " c:ident " on " d:ident " from " f:str : command => do
  let conf ← ofExcept (readChecked (← fileHere f.getString))
  let devName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo d
  let some dev := [(``lfe5u25, lfe5u25), (``lfe5u85, lfe5u85)].lookup devName | throwError "this device is not known"
  let some circuit := dev.read conf.layout | throwError "the text cannot be read"
  let ranks ← ofExcept (ranksOf (circuit.cells fun _ _ _ => false))
  let mut T := blankTable (ranks.map fun a => a.1 / 512).toList.eraseReps.toArray
  for (w, r) in ranks do T := T.add 1 [(w, r)] id
  define ((← getCurrNamespace) ++ c.getId) (mkConst ``Table) (raw (toExpr T))

end Graphiti.Ecp5
