/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

import Graphiti.Projects.CFG.Circuit
import Graphiti.Projects.CFG.Frontend
import Graphiti.Projects.CFG.LowerToDFG

/-!
# Command-line front-end of the CFG to DFG translation

Reads a CompCert RTL program in JSON, lowers one of its functions with `lowerToDFG`, and prints the graph.
With `--values` or `--graphiti`, `lowerToValues` is used instead, and `--graphiti` prints a circuit of Dynamatic components.
-/

open Graphiti Graphiti.CFG

structure CmdArgs where
  inputFile : Option System.FilePath := none
  outputFile : Option System.FilePath := none
  logFile : Option System.FilePath := none
  function : Option String := none
  oracle : Option String := none
  cfgOnly : Bool := false
  values : Bool := false
  graphiti : Bool := false
  short : Bool := false
  help : Bool := false

def parseArgs (c : CmdArgs := {}) : List String → Except String CmdArgs
  | "-h" :: _ | "--help" :: _ => pure { c with help := true }
  | "-o" :: fp :: rst | "--output" :: fp :: rst => parseArgs { c with outputFile := some fp } rst
  | "-l" :: fp :: rst | "--log" :: fp :: rst => parseArgs { c with logFile := some fp } rst
  | "-f" :: n :: rst | "--function" :: n :: rst => parseArgs { c with function := some n } rst
  | "--oracle" :: fp :: rst => parseArgs { c with oracle := some fp } rst
  | "--cfg-only" :: rst => parseArgs { c with cfgOnly := true } rst
  | "--values" :: rst => parseArgs { c with values := true } rst
  | "--graphiti" :: rst => parseArgs { c with graphiti := true } rst
  | "--short" :: rst => parseArgs { c with short := true } rst
  | "--" :: rst => positional c rst
  | arg :: rst => do
    if arg.startsWith "-" && arg != "-" then throw s!"argument '{arg}' not recognised or incomplete"
    parseArgs (← positional c [arg]) rst
  | [] => do
    if c.inputFile.isNone then throw "no input file passed"
    if [c.cfgOnly, c.values, c.graphiti].count true > 1 then throw "--cfg-only, --values and --graphiti exclude each other"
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

Translate the control-flow graph of a CompCert RTL function to a dataflow
circuit, and print the circuit as a DOT graph.

FORMAT
  graphiti-cfg [OPTIONS...] FILE

FILE is an RTL program in JSON, as printed by `ccomp -drtl`, or - for STDIN.

OPTIONS
  -h, --help           print this help text
  -f, --function NAME  function to translate
                       (default: the only function of the program)
  -o, --output FILE    set output file (default: STDOUT)
  -l, --log FILE       set JSON log output
  --cfg-only           print the control-flow graph without translating it
  --values             translate to a graph over tuples of values instead of
                       program states, which starts its loops with a mux
  --graphiti           as --values, but print a circuit of Dynamatic components,
                       which is an input for the graphiti executable
  --short              leave the functions out of the labels of pure nodes
  --oracle PATH        path to the oracle executable, which is only needed if
                       joins or splits are left between pure nodes
                       (default: $GRAPHITI_REPO/bin/graphiti_oracle)
"

def fail {α} (msg : String) : IO α := do
  IO.eprintln s!"error: {msg}"
  IO.Process.exit 1

def orFail {α} : Except String α → IO α
  | .ok a => pure a
  | .error e => fail e

/-- The instructions that are left in a graph, except for returns, which the lowering keeps. -/
def untranslated (g : ExprHigh String DFGandCFG) : List Instruction :=
  g.modules.toList.filterMap fun
    | (_, _, .cfg (.Ireturn _)) => none
    | (_, _, .cfg i) => some i
    | _ => none

/-- Run a translation.  Returns the graph and the rewrites. -/
def translate (args : CmdArgs) (lowering : RewriteResult' String DFGandCFG ExprHigh) :
    IO (ExprHigh String DFGandCFG × RuntimeTrace String DFGandCFG) := do
  let init := { (default : RewriteState String DFGandCFG) with log_graphs := args.logFile.isSome }
  let (res, st) := match lowering.run init with
    | .ok g st => (Except.ok g, st)
    | .error .done st => (.error "a rewrite does not match", st)
    | .error (.error e) st => (.error e, st)
  if let some fp := args.logFile then IO.FS.writeFile fp (toString (Lean.toJson st.runtime_trace))
  match res with
  | .error e => fail s!"the translation failed after {st.runtime_trace.size} rewrites: {e}"
  | .ok g => return (g, st.runtime_trace)

/-- Invoke an external egg oracle executable for `lowerToDFG`.  Kept in the CLI so `IO` stays out of verified code. -/
def eggOracle (oraclePath : String) : Oracle := fun js =>
  match unsafe unsafeIO (runCommandWithStdin oraclePath #[] (toString js.toSExpr)) with
  | .error e => .error (toString e)
  | .ok out =>
    if out.exitCode != 0 then .error s!"oracle exited with code {out.exitCode}: {out.stderr}"
    else parseRewrites out.stdout

def lower (args : CmdArgs) (g : ExprHigh String DFGandCFG) : IO (ExprHigh String DFGandCFG) := do
  let oracle := args.oracle.getD s!"{(← IO.getEnv "GRAPHITI_REPO").getD "."}/bin/graphiti_oracle"
  let (g, trace) ← translate args (lowerToDFG (eggOracle oracle) g)
  let branches := g.modules.toList.countP fun (_, _, t) => t matches .dfg (.branch _)
  let normalised := trace.countP (·.name == some MoveRW.normalize_loop_rw.name)
  if normalised < branches then IO.eprintln s!"note: {branches - normalised} of {branches} branches are not in normal form"
  for i in untranslated g do IO.eprintln s!"warning: not translated: {i}"
  return g

/-- Print a graph.  The label of a pure node is its whole function, unless `short` is set. -/
def printDot (short : Bool) (g : ExprHigh String DFGandCFG) : Option String :=
  { g with modules := g.modules.mapVal fun _ (ports, t) => (ports, label t) : ExprHigh String String }.asDot
where
  label : DFGandCFG → String
    | t@(.dfg (.pure ..)) => if short then "pure" else toString t
    | t => toString t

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
  let g ←
    if args.cfgOnly then pure g
    else if args.values || args.graphiti then Prod.fst <$> translate args (lowerToValues g)
    else lower args g
  let dot ← orFail <|
    if args.graphiti then Circuit.toDot <$> toCircuit f g
    else (printDot args.short g).toExcept "could not print the graph"
  match args.outputFile with
  | some fp => IO.FS.writeFile fp (dot ++ "\n")
  | none => IO.println dot
