/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Build

/-!
# From JSON to a CFG

`Function.toCFG` only returns graphs that satisfy the assumptions of `lowerToDFG_returns`.
-/

@[expose] public section

namespace Graphiti.CFG

/--
Read a function from a program in JSON, which has the format that is derived for `Program`.  The name is optional if there
is only one function.  The other functions may have instructions that `Instruction` does not cover.
-/
def Function.parse (s : String) (name : Option String := none) : Except String Function := do
  let p ← (← Lean.Json.parse s).getObj?
  let names := ", ".intercalate p.keys
  let f ← match name, p.toList with
    | some n, _ => (p.get? n).toExcept s!"no function '{n}' in the program, which has: {names}"
    | none, [(_, f)] => pure f
    | none, [] => throw "the program has no functions"
    | none, _ => throw s!"the program has more than one function, select one of: {names}"
  for (n, i) in (← (← f.getObjVal? "code").getObj?).toList do
    if let .error e := Lean.fromJson? (α := Instruction) i then throw s!"node {n}: {e}: {i.compress}"
  Lean.fromJson? f

/-- The nodes that are reachable from the nodes in the list. -/
def Function.reachable (f : Function) : Nat → List Node → List Node → List Node
  | 0, seen, _ | _, seen, [] => seen
  | fuel + 1, seen, n :: ns =>
    if n ∈ seen then f.reachable fuel seen ns
    else f.reachable fuel (n :: seen) (((f.instr n).elim [] Instruction.successors) ++ ns)

/-- Translate the reachable code of a function to a CFG. -/
def Function.toCFG (f : Function) : Except String (ExprHigh String DFGandCFG) := do
  -- Every instruction adds its successors at most once.
  let size := (Std.TreeMap.values f.code).foldl (fun n i => n + i.successors.length + 1) 1
  let code ← (f.reachable size [] [f.entrypoint]).mapM fun n => do
    let i ← (f.instr n).toExcept s!"node {n} does not exist"
    unless i.supported do throw s!"node {n}: loads, stores, calls and jump tables are not supported: {repr i}"
    unless i.wellFormed do throw s!"node {n}: wrong number of registers: {i}"
    if f.entrypoint ∈ i.successors then throw s!"node {n} jumps to the entry point {f.entrypoint}, so the graph has no input"
    return (toString n, i)
  let g ← codeToCCCFG (Std.TreeMap.ofList code compare)
  let g ← g.standardiseNames.toExcept "the CFG is not a valid graph"
  unless check g do throw "the CFG is not well-typed"
  unless (Labels.ofGraph g f.entrypoint).check f g do throw "the CFG does not follow the code of the function"
  return g

end Graphiti.CFG
