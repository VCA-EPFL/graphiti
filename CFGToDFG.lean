/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

import Graphiti.Projects.CFG.Frontend

/-!
# Command-line front-end for CompCert RTL

Reads a CompCert RTL program in JSON, and prints the control-flow graph of one of its functions.
-/

open Graphiti Graphiti.CFG

structure CmdArgs where
  inputFile : Option System.FilePath := none
  outputFile : Option System.FilePath := none
  function : Option String := none
  cfgOnly : Bool := false
  help : Bool := false

def parseArgs (c : CmdArgs := {}) : List String → Except String CmdArgs
  | "-h" :: _ | "--help" :: _ => pure { c with help := true }
  | "-o" :: fp :: rst | "--output" :: fp :: rst => parseArgs { c with outputFile := some fp } rst
  | "-f" :: n :: rst | "--function" :: n :: rst => parseArgs { c with function := some n } rst
  | "--cfg-only" :: rst => parseArgs { c with cfgOnly := true } rst
  | "--" :: rst => positional c rst
  | arg :: rst => do
    if arg.startsWith "-" && arg != "-" then throw s!"argument '{arg}' not recognised or incomplete"
    parseArgs (← positional c [arg]) rst
  | [] => do
    if c.inputFile.isNone then throw "no input file passed"
    unless c.cfgOnly do throw "the control-flow graph can only be printed so far, pass --cfg-only"
    return c
where
  positional (c : CmdArgs) : List String → Except String CmdArgs
    | [fp] => do
      if c.inputFile.isSome then throw "more than one input file passed"
      return { c with inputFile := some fp }
    | [] => throw "no input file passed"
    | _ => throw "more than one input file passed"

def helpText : String :=
  "graphiti-cfg -- v0.1.0

Read a function of a CompCert RTL program, and print its control-flow graph as a
DOT graph.

FORMAT
  graphiti-cfg [OPTIONS...] FILE

FILE is an RTL program in JSON, as printed by `ccomp -drtl`, or - for STDIN.

OPTIONS
  -h, --help           print this help text
  -f, --function NAME  function to translate
                       (default: the only function of the program)
  -o, --output FILE    set output file (default: STDOUT)
  --cfg-only           print the control-flow graph
"

def fail {α} (msg : String) : IO α := do
  IO.eprintln s!"error: {msg}"
  IO.Process.exit 1

def orFail {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => fail e

/-- Print a graph. -/
def printDot (g : ExprHigh String DFGandCFG) : Option String :=
  { g with modules := g.modules.mapVal fun _ (ports, t) => (ports, toString t) : ExprHigh String String }.asDot

public def main (args : List String) : IO Unit := do
  let args ← match parseArgs {} args with
    | .ok args => pure args
    | .error e => do
      IO.eprintln s!"error: {e}\n\n{helpText}"
      IO.Process.exit 1
  if args.help then
    IO.print helpText
    return
  let some file := args.inputFile | fail "no input file passed"
  let input ← if file == "-" then (← IO.getStdin).readToEnd else IO.FS.readFile file
  let f ← orFail (Function.parse input args.function)
  let g ← orFail f.toCFG
  let dot ← orFail <| (printDot g).toExcept "could not print the graph"
  match args.outputFile with
  | some fp => IO.FS.writeFile fp (dot ++ "\n")
  | none => IO.println dot
