/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.ToValues

/-!
# From a dataflow graph over values to a circuit

`toCircuit` turns the result of `lowerToValues` into a circuit of Dynamatic components, and `Circuit.toDot` prints it.

- A wire with a tuple of `n` values has `32 * n` bits.  It also carries a control token without any bits, which triggers
  the constants.  The two are separated by a split with outputs of width `32 * n` and `0`.
- A `pure` node becomes one operator for every different subexpression, and the other nodes are translated one to one.
- The memory is dropped, because the instructions that are supported do not access it.  A `pure` node that only passes on its
  values is dropped as well.
-/

@[expose] public section

namespace Graphiti.CFG

/-! ### Circuits -/

/-- A component with the ports `in1`, `in2`, … and `out1`, `out2`, …, which have a mark and a width in bits. -/
structure CircuitNode where
  name : String
  type : String
  inputs : List (String × Nat)
  outputs : List (String × Nat) := []
  attrs : List (String × String) := []
deriving Repr, Inhabited

structure Circuit where
  nodes : Array CircuitNode := #[]
  edges : Array (Connection String) := #[]
deriving Repr, Inhabited

/-- The ports of a node and their widths, where `label` is `in` or `out`. -/
def CircuitNode.ports (n : CircuitNode) (label : String) (l : List (String × Nat)) : List (Port × Nat) :=
  l.mapIdx fun i (_, w) => (⟨.internal n.name, s!"{label}{i + 1}"⟩, w)

/--
The names of the nodes are unique, every port has exactly one edge, and an edge connects ports of the same width.  Only
the inputs of `Entry` and the outputs of `Exit` are not connected.
-/
def Circuit.wellFormed (c : Circuit) : Bool :=
  let nodes := c.nodes.toList
  let ins := nodes.flatMap fun n => if n.type = "Entry" then [] else n.ports "in" n.inputs
  let outs := nodes.flatMap fun n => if n.type = "Exit" then [] else n.ports "out" n.outputs
  (nodes.map (·.name)).Nodup && (c.edges.toList.map (·.input)).isPerm (ins.map (·.1)) &&
    (c.edges.toList.map (·.output)).isPerm (outs.map (·.1)) &&
    c.edges.all fun e => ins.lookup e.input = outs.lookup e.output

def Circuit.toDot (c : Circuit) : String :=
  let ports (label : String) (l : List (String × Nat)) :=
    if l.isEmpty then "" else
      s!", {label}=\"{" ".intercalate <| l.mapIdx fun i (mark, w) => s!"{label}{i + 1}{mark}:{w}"}\""
  let nodes := c.nodes.map fun n =>
    s!"  \"{n.name}\" [type=\"{n.type}\"{ports "in" n.inputs}{ports "out" n.outputs}" ++
      String.join (n.attrs.map fun (k, v) => s!", {k}={v}") ++ "];\n"
  let edges := c.edges.map fun e =>
    s!"  \"{e.output.inst}\" -> \"{e.input.inst}\" [from = \"{e.output.name}\", to = \"{e.input.name}\"];\n"
  "digraph {\n" ++ String.join nodes.toList ++ "\n" ++ String.join edges.toList ++ "}"

/-! ### Operators -/

/-- The operation on two registers that `o` applies to a register and an immediate. -/
def Operation.immediate : Operation → Option (Operation × Int)
  | .Oaddimm n => some (.Oadd, n)
  | .Oandimm n => some (.Oand, n)
  | .Oorimm n => some (.Oor, n)
  | .Oxorimm n => some (.Oxor, n)
  | .Oshlimm n => some (.Oshl, n)
  | .Oshrimm n => some (.Oshr, n)
  | .Oshruimm n => some (.Oshru, n)
  | _ => none

/-- The operator for an operation on two 32-bit integers, with its delay and latency. -/
def Operation.operator : Operation → Option (String × String × Nat)
  | .Oadd => some ("add", "1.693", 0)
  | .Osub => some ("sub", "1.693", 0)
  | .Omul => some ("mul", "0.000", 4)
  | .Odiv => some ("sdiv", "0.000", 35)
  | .Odivu => some ("udiv", "0.000", 35)
  | .Omod => some ("srem", "0.000", 35)
  | .Omodu => some ("urem", "0.000", 35)
  | .Oand => some ("and", "0.000", 0)
  | .Oor => some ("or", "0.000", 0)
  | .Oxor => some ("xor", "0.000", 0)
  | .Oshl => some ("shl", "0.000", 0)
  | .Oshr => some ("ashr", "0.000", 0)
  | .Oshru => some ("lshr", "0.000", 0)
  | _ => none

/-- The operator for a comparison of 32-bit integers, and its second operand if it is an immediate. -/
def Condition.operator : Condition → Option (String × Option Int)
  | .Ccomp c => some (name "s" c, none)
  | .Ccompu c => some (name "u" c, none)
  | .Ccompimm c n => some (name "s" c, some n)
  | .Ccompuimm c n => some (name "u" c, some n)
  | _ => none
where
  name (sign : String) : Comparison → String
    | .Ceq => "icmp_eq"
    | .Cne => "icmp_ne"
    | .Clt => s!"icmp_{sign}lt"
    | .Cle => s!"icmp_{sign}le"
    | .Cgt => s!"icmp_{sign}gt"
    | .Cge => s!"icmp_{sign}ge"

namespace Expr

/-- Replace immediates by constants, so that every operator has two operands. -/
def expandImmediates : Expr → Except String Expr
  | .unary o a => do
    let some (o, n) := o.immediate | throw s!"there is no operator for {o}"
    return .binary o (← a.expandImmediates) (.const (.Ointconst n))
  | .binary o a b => return .binary o (← a.expandImmediates) (← b.expandImmediates)
  | e => return e

/-- The expression and all of its subexpressions, starting with the smallest ones. -/
def subterms : Expr → List Expr
  | .unary o a => a.subterms ++ [.unary o a]
  | .binary o a b => a.subterms ++ b.subterms ++ [.binary o a b]
  | e => [e]

end Expr

namespace Circuit

/-! ### Expanding a node -/

abbrev BuildM := StateT Circuit (Except String)

def connect (output input : Port) : BuildM Unit :=
  modify fun c => { c with edges := c.edges.push ⟨output, input⟩ }

/-- Add a node.  The result maps the name of a port to the port. -/
def addNode (n : CircuitNode) : BuildM (String → Port) := do
  modify fun c => { c with nodes := c.nodes.push n }
  return fun port => ⟨.internal n.name, port⟩

/-- Add one of the nodes that `node` is expanded to.  They are numbered for every `kind`. -/
def addPart (node kind type : String) (inputs outputs : List Nat) (attrs : List (String × String) := []) :
    BuildM (String → Port) := do
  let k := (← get).nodes.countP (·.name.startsWith s!"{node}_{kind}_")
  addNode { name := s!"{node}_{kind}_{k + 1}", type, inputs := inputs.map ("", ·), outputs := outputs.map ("", ·), attrs }

def addOperator (node op : String) (width : Nat) (delay : String) (latency : Nat) : BuildM (String → Port) :=
  addPart node op "Operator" [32, 32] [width]
    [("op", s!"\"{op}_op\""), ("delay", delay), ("latency", toString latency), ("II", "1")]

/-- Connect an output to all of its uses with a chain of forks, or to a sink if there are none. -/
def fanOut (node : String) (width : Nat) (output : Port) : List Port → BuildM Unit
  | [] => do connect output ((← addPart node "sink" "Sink" [width] []) "in1")
  | [use] => connect output use
  | use :: uses => do
    let fork ← addPart node "fork" "Fork" [width] [width, width]
    connect output (fork "in1")
    connect (fork "out1") use
    fanOut node width (fork "out2") uses

/-- The outputs with the components of a tuple of `n` values. -/
def splitTuple (node : String) (tuple : Port) : Nat → BuildM (List Port)
  | 0 => return []
  | 1 => return [tuple]
  | n + 2 => do
    let split ← addPart node "split" "Split" [32 * (n + 2)] [32 * (n + 1), 32]
    connect tuple (split "in1")
    return (← splitTuple node (split "out1") (n + 1)) ++ [split "out2"]

/-- The inputs for the components of a tuple of `n` values. -/
def joinTuple (node : String) (tuple : Port) : Nat → BuildM (List Port)
  | 0 => return []
  | 1 => return [tuple]
  | n + 2 => do
    let join ← addPart node "concat" "Concat" [32 * (n + 1), 32] [32 * (n + 2)]
    connect (join "out1") tuple
    return (← joinTuple node (join "in1") (n + 1)) ++ [join "in2"]

/--
Add the operators for some expressions.  `vars` are the outputs with the values of the variables, `ctrl` is the output with
the control token, and `uses` are the inputs that need the value of an expression, or the control token for `none`.
-/
def compute (node : String) (vars : List (Nat × Port)) (ctrl : Port) (uses : List (Option Expr × Port)) : BuildM Unit := do
  let mut uses ← uses.mapM fun (e, use) => return (← e.mapM (Expr.expandImmediates ·), use)
  let mut outputs := (none, ctrl) :: vars.map fun (i, output) => (some (.var i), output)
  for e in ((uses.filterMap (·.1)).flatMap Expr.subterms).eraseDups do
    match e with
    | .const (.Ointconst n) =>
      let const ← addPart node "const" "Constant" [0] [32] [("value", s!"\"0x{(BitVec.ofInt 32 n).toHex}\"")]
      uses := uses ++ [(none, const "in1")]
      outputs := outputs ++ [(some e, const "out1")]
    | .binary o a b =>
      let some (op, delay, latency) := o.operator | throw s!"there is no operator for {o}"
      let op ← addOperator node op 32 delay latency
      uses := uses ++ [(some a, op "in1"), (some b, op "in2")]
      outputs := outputs ++ [(some e, op "out1")]
    | .var _ => pure ()
    | e => throw s!"there is no operator for {e}"
  for (e, output) in outputs do
    fanOut node (if e.isNone then 0 else 32) output ((uses.filter (·.1 = e)).map (·.2))

/-- Take a tuple of `n` values apart.  Returns the input for the tuple, the variables and the control token. -/
def enter (node : String) (n : Nat) : BuildM (Port × List (Nat × Port) × Port) := do
  let split ← addPart node "split" "Split" [32 * n] [32 * n, 0]
  return (split "in1", (← splitTuple node (split "out1") n).mapIdx (·, ·), split "out2")

/-- Build a tuple of expressions.  Returns the inputs that need them and the control token, and the output of the tuple. -/
def leave (node : String) (es : List Expr) : BuildM (List (Option Expr × Port) × Port) := do
  let join ← addPart node "concat" "Concat" [32 * es.length, 0] [32 * es.length]
  let inputs ← joinTuple node (join "in1") es.length
  return ((es.map some).zip inputs ++ [(none, join "in2")], join "out1")

def handlesStates : String :=
  "it handles program states, which are left for an if, a loop in a loop, and a loop that starts with its body"

/-- The width of a wire. -/
def width : Ty → Except String Nat
  | .bool => return 1
  | .val => return 32
  | .prod a .val => return (← width a) + 32
  | _ => throw handlesStates

/--
Add the components for a node of the dataflow graph.  The result maps the names of its ports to ports of the circuit.
`observe` reads its registers from the parameters of the function, so its input is not part of the circuit.
-/
def expand (params : List Reg) (name : String) : DFGandCFG → BuildM (String → Port)
  | .dfg (.mux t) => do
    let w ← width t
    addNode {
      name, type := "Mux", inputs := [("?", 1), ("", w), ("", w)], outputs := [("", w)], attrs := [("delay", "0.366")] }
  | .dfg .init => addNode { name, type := "Init", inputs := [("", 1)], outputs := [("", 1)] }
  | .dfg (.fork t) => do
    let w ← width t
    addNode { name, type := "Fork", inputs := [("", w)], outputs := [("", w), ("", w)] }
  | .dfg (.branch t) => do
    let w ← width t
    addNode { name, type := "Branch", inputs := [("", w), ("?", 1)], outputs := [("+", w), ("-", w)] }
  | .dfg (.pure _ _ (.exprs n es)) => do
    let (input, vars, ctrl) ← enter name n
    let (uses, output) ← leave name es
    compute name vars ctrl uses
    return fun port => if port = "in1" then input else output
  | .dfg (.pure _ _ (.testN n c args)) => do
    let (input, vars, ctrl) ← enter name n
    let some (op, imm) := c.operator | throw s!"there is no operator for {c}"
    let op ← addOperator name op 1 "1.530" 0
    let args := args ++ imm.toList.map fun n => .const (.Ointconst n)
    compute name vars ctrl ((args.map some).zip [op "in1", op "in2"])
    return fun port => if port = "in1" then input else op "out1"
  | .dfg (.pure _ _ (.observe es)) => do
    let regs := es.flatMap Expr.vars
    if let some r := regs.find? (· ∉ params) then throw s!"x{r} is not a parameter, so its value is not defined"
    let vars ← (params.filter (· ∈ regs)).mapM fun r => do
      let entry ← addNode { name := s!"x{r}", type := "Entry", inputs := [("", 32)], outputs := [("", 32)] }
      return (r, entry "out1")
    let start ← addNode {
      name := "start", type := "Entry", inputs := [("", 0)], outputs := [("", 0)], attrs := [("control", "\"true\"")] }
    let (uses, output) ← leave name es
    compute name vars (start "out1") uses
    return fun _ => output
  | _ => throw handlesStates

/-! ### Expanding a graph -/

/-- Remove a node, and connect the source of its first input to its first output. -/
def bypass (g : ExprHigh String DFGandCFG) (n : String) : ExprHigh String DFGandCFG where
  modules := g.modules.filter (·.1 ≠ n)
  connections := (g.connections.filter (·.input.inst ≠ .internal n)).filterMap fun c =>
    if c.output.inst ≠ .internal n then some c
    else if c.output.name = "out1" then (isInputConnected? g ⟨.internal n, "in1"⟩).map (⟨·, c.input⟩)
    else none

/-- Remove the nodes that only pass on their values, which includes those that add the memory or take it away. -/
def dropWires (g : ExprHigh String DFGandCFG) : ExprHigh String DFGandCFG :=
  g.modules.foldl (init := g) fun g' (n, _, t) =>
    match t with
    | .dfg (.split _ .mem) | .dfg (.join _ .mem) => bypass g' n
    | .dfg (.pure _ _ (.exprs k es)) => if es = (List.range k).map .var then bypass g' n else g'
    | _ => g'

/-- The outputs that are not connected. -/
def openOutputs (g : ExprHigh String DFGandCFG) : List Port :=
  (g.modules.flatMap fun (n, ports, _) => ports.output.keys.map fun p => ⟨.internal n, p.name⟩).filter
    fun p => !g.connections.any (·.output = p)

/--
The nodes in depth-first order, and the number of loops that have been entered on the way to them.  The loops do not
contain each other, so this is the order in which they run.
-/
def visit (g : ExprHigh String DFGandCFG) : Nat → List (String × Nat) → List (String × Nat) → List (String × Nat)
  | 0, seen, _ | _, seen, [] => seen.reverse
  | fuel + 1, seen, (n, loops) :: todo =>
    if seen.any (·.1 = n) then visit g fuel seen todo else
      let loops := if (g.modules.lookup n).any (·.2 matches .dfg (.mux _)) then loops + 1 else loops
      let next := g.connections.filterMap fun c =>
        match c.output.inst, c.input.inst with
        | .internal n', .internal m => if n = n' then some (m, loops) else none
        | _, _ => none
      visit g fuel ((n, loops) :: seen) (next ++ todo)

/-- The name of a node in the circuit, after `loops` loops have been entered. -/
def nodeName (g : ExprHigh String DFGandCFG) (n : String) (loops : Nat) (t : DFGandCFG) : String :=
  let name := match t with
    | .dfg (.pure _ _ (.observe _)) => "entry"
    | .dfg (.pure _ _ (.testN ..)) => "test"
    | .dfg (.pure _ _ (.exprs ..)) => if (isInputConnected? g ⟨.internal n, "in1"⟩).any (·.name = "out2") then "exit" else "body"
    | .dfg (.fork .bool) => "cond_fork"
    | t => toString t
  if loops = 0 then name else s!"loop{loops - 1}_{name}"

end Circuit

open Circuit in
/-- Turn the graph for the function `f` into a circuit. -/
def toCircuit (f : Function) (g : ExprHigh String DFGandCFG) : Except String Circuit := do
  let g ← dropWires <$> g.normaliseNames_fast.toExcept "the graph is not valid"
  let roots := g.inputNodes ++ (g.modules.map (·.1))
  let build : BuildM Unit := do
    let mut ports : List (String × (String → Port)) := []
    for (n, loops) in visit g (roots.length + g.connections.length + 1) [] (roots.map (·, 0)) do
      let some (_, t) := g.modules.lookup n | throw s!"node {n} does not exist"
      let expanded ← try expand f.params (nodeName g n loops t) t catch e => throw s!"node {n}, {t}: {e}"
      ports := (n, expanded) :: ports
    let circuitPort (p : Port) : BuildM Port := do
      let some port := ports.lookup (toString p.inst) | throw s!"port {p} does not exist"
      return port p.name
    for c in g.connections do connect (← circuitPort c.output) (← circuitPort c.input)
    let [output] := openOutputs g | throw "the graph does not have exactly one output"
    let split ← addPart "end" "split" "Split" [32] [32, 0]
    let exit ← addNode { name := "end", type := "Exit", inputs := [("", 32)], outputs := [("", 32)] }
    connect (← circuitPort output) (split "in1")
    connect (split "out1") (exit "in1")
    fanOut "end" 0 (split "out2") []
  let ((), c) ← build.run {}
  unless c.wellFormed do throw "the circuit is not well-formed"
  return c

end Graphiti.CFG
