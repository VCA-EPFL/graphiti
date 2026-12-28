/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.InferTypes
public import Graphiti.Core.Dataflow.DotParser
public import Graphiti.Core.Dataflow.BufferPlacement

/-!
# Bluespec packages

Prints a graph as a complete Bluespec package that instantiates the components of bsv-elastic-circuits.

1. `Component.ofNode` describes the component that implements a node: its module, its interface and its ports.
2. `Netlist.ofGraph` connects the components and checks that nothing is left open.
3. `Netlist.initLoopHeads` replaces the merges that select the initial value of a loop.
4. `Netlist.placeBuffers` adds buffers, and `Netlist.assignNames` chooses identifiers.
5. `Netlist.toBluespec` prints the netlist.
-/

public section

open Batteries (AssocList)

namespace Graphiti
namespace Bluespec

/-! ## Identifiers and literals -/

/-- The words that `bsc` does not accept as the name of a variable. -/
def keywords : List String :=
  "action actionvalue alias always always_comb always_ff always_latch and assert assert_strobe assign assume automatic before
  begin bind bins binsof bit break buf bufif0 bufif1 byte case casex casez cell chandle class clocked_by clocking cmos config
  const constraint context continue cover covergroup coverpoint cross deassign default defparam deriving design disable dist do
  edge else end endaction endactionvalue endcase endclass endclocking endconfig endfunction endgenerate endgroup endinstance
  endinterface endmethod endmodule endpackage endpar endprimitive endprogram endproperty endrule endrules endseq endsequence
  endspecify endtable endtask endtypeclass enum event expect export extends extern final first_match for force foreach forever
  fork forkjoin function generate genvar highz0 highz1 if iff ifnone ignore_bins illegal_bins import incdir include initial
  inout input inside instance int integer interface intersect join join_any join_none large let liblist library local
  localparam logic longint macromodule match matches medium method modport module nand negedge new nmos nor noshowcancelled not
  notif0 notif1 null or output package packed par parameter pmos posedge powered_by primitive priority program property
  protected provisos pull0 pull1 pulldown pullup pulsestyle_ondetect pulsestyle_onevent pure rand randc randcase randsequence
  rcmos real realtime ref reg release repeat reset_by return rnmos rpmos rtran rtranif0 rtranif1 rule rules scalared seq
  sequence shortint shortreal showcancelled signed small solve specify specparam static string strong0 strong1 struct super
  supply0 supply1 table tagged task this throughout time timeprecision timeunit tran tranif0 tranif1 tri tri0 tri1 triand trior
  trireg type typeclass typedef union unique unsigned use valueOf valueof var vectored virtual void wait wait_order wand weak0
  weak1 while wildcard wire with within wor xnor xor".splitToList (·.isWhitespace) |>.filter (· != "")

def isIdentChar (c : Char) : Bool := c.isAlphanum && c.val < 128 || c == '_'

/--
An identifier that starts with a lower-case letter.  Nodes that were added by a rewrite are named after a hash, so their name can
start with a digit.  Names that start with `mk` are left to modules.
-/
def toIdent (name : String) : String :=
  let chars := name.toList.map fun c => if isIdentChar c then c else '_'
  let s := String.ofList <| (chars.takeWhile (·.isUpper)).map (·.toLower) ++ chars.dropWhile (·.isUpper)
  if s ∈ keywords then s ++ "_"
  else if s.toList.head?.any (·.isLower) && !s.startsWith "mk" then s
  else "n_" ++ s

/-- The identifiers that are taken. -/
abbrev Names := StateT (Std.HashSet String) Id

/-- Reserve `base`, or a numbered variant of it when it is already taken. -/
def freshName (base : String) : Names String := do
  let used ← get
  let numbered := (List.range (used.size + 1)).map fun n => s!"{base}_{n + 1}"
  let name := (base :: numbered).find? (!used.contains ·) |>.getD base
  set <| used.insert name
  return name

/-- A literal for a value that is given in hexadecimal. -/
def literal (type : TypeExpr) (value : String) : Except String String := do
  let .ok v := (Parser.hexParser <* Std.Internal.Parsec.eof).run value
    | throw s!"the value '{value}' is not a hexadecimal number"
  match type with
  | .bool => return if v % 2 == 1 then "True" else "False"
  | .nat =>
    let digits := String.ofList <| Nat.toDigits 16 v |>.map (·.toUpper)
    if digits.length > 8 then throw s!"the value '{value}' does not fit into 32 bits"
    return s!"32'h{"".pushn '0' (8 - digits.length)}{digits}"
  | _ => throw s!"a constant cannot have type {type.toBlueSpec}"

/-! ## Components -/

/-- A port of a component. -/
structure Port where
  /-- Name in the graph, such as `in1`. -/
  name : String
  type : TypeExpr
  /-- The method that implements it. -/
  method : String
  /-- Tokens only travel between the ports of the same part of a component. -/
  part : Nat := 0
  sync : Sync := .all
deriving Repr, Inhabited

/-- An instance of a module in the component library. -/
structure Component where
  /-- The packages that have to be imported. -/
  packages : List String
  interface : String
  module : String
  /-- Arguments of the module. -/
  args : List String := []
  inputs : List Port := []
  outputs : List Port := []
  /-- Latency of each part. -/
  latency : List Nat := [0]
deriving Repr, Inhabited

/-- What a port of a memory controller is used for. -/
inductive Role where
| control (n : Nat)
| loadAddress (n : Nat)
| loadData (n : Nat)
| storeAddress (n : Nat)
| storeData (n : Nat)
| done
deriving Repr, DecidableEq

def Role.parse (s : String) : Option Role :=
  match s.toList with
  | ['e'] => some .done
  | 'c' :: n => .control <$> number n
  | 'l' :: n => port n .loadAddress .loadData
  | 's' :: n => port n .storeAddress .storeData
  | _ => none
where
  number (n : List Char) : Option Nat := (String.ofList n).toNat?
  port (n : List Char) (address data : Nat → Role) : Option Role :=
    match n.getLast? with
    | some 'a' => address <$> number n.dropLast
    | some 'd' => data <$> number n.dropLast
    | _ => none

def typeOfWidth : String → Except String TypeExpr
| "0" => return .unit
| "1" => return .bool
| "32" => return .nat
| w => throw s!"there is no type with {w} bits"

/-- Reads the ports of a memory controller from its attribute `in` or `out`, for example `in1:32*c0 in2:32*s0a in3:32*s0d`. -/
def parseRoles (s : String) : Except String (List (String × TypeExpr × Role)) :=
  s.splitToList (·.isWhitespace) |>.filter (· != "") |>.mapM fun entry => do
    let [port, rest] := entry.splitOn ":" | throw s!"could not parse the port '{entry}'"
    let [width, role] := rest.splitOn "*" | throw s!"the port '{entry}' has no role"
    let some role := Role.parse role | throw s!"the port '{entry}' has an unknown role"
    return (port, ← typeOfWidth width, role)

/-- An operator of the component library. -/
structure Operator where
  package : String
  interface : String
  module : String
  /-- The constant that selects the operator. -/
  op : String
  latency : Nat := 0

/-- The operators, for each type of node and value of the attribute `op`. -/
def operators : List (String × String × Operator) :=
  let unary := fun op => Operator.mk "operator1" "Operator1_ifc#(Bit#(32), Bit#(32))" "mkoperator1" op 0
  let integer := Operator.mk "arithmetici" "Arithmetici_ifc#(Bit#(32))" "mkarithmetici"
  let float := Operator.mk "arithmeticf" "Arithmeticf_ifc" "mkarithmeticf"
  let ternary := fun op => Operator.mk "operator3" "Operator3_ifc#(Bit#(32))" "mkoperator3" op 0
  [ ("operator1", "ret_op", unary "RET"), ("operator1", "zext_op", unary "ZEXT")
  , ("operator2", "add_op", integer "ADD" 0), ("operator2", "sub_op", integer "SUB" 0)
  , ("operator2", "shl_op", integer "SHL" 0), ("operator2", "mul_op", integer "MUL" 4)
  , ("operator2", "srem_op", integer "SREM" 10)
  , ("operator2", "fadd_op", float "FADD" 10), ("operator2", "fsub_op", float "FSUB" 10)
  , ("operator2", "fmul_op", float "FMUL" 6)
  , ("operator3", "getelementptr_op", ternary "PTR") ]
  ++ [("eq", "EQ"), ("ne", "NEQ"), ("ult", "LT"), ("ule", "LE"), ("ugt", "GT"), ("uge", "GE"), ("slt", "SLT"), ("sle", "SLE"),
      ("sgt", "SGT"), ("sge", "SGE")].map (fun (op, constant) =>
    ("cond_operator2", s!"icmp_{op}_op", .mk "compi" "Compi_ifc#(Bit#(32))" "mkcompi" constant 0))
  ++ ["oeq", "ogt", "oge", "olt", "ole", "one", "ord", "ueq", "ugt", "uge", "ult", "ule", "une", "uno"].map (fun op =>
    ("cond_operator2", s!"fcmp_{op}_op", .mk "compf" "Compf_ifc" "mkcompf" s!"F{op.toUpper}" 2))

/-- Number of cycles between the address and the data of a load. -/
def loadLatency : Nat := 2

namespace Component

def input (n : Nat) (type : TypeExpr) (part : Nat := 0) (sync : Sync := .all) : Port :=
  { name := s!"in{n}", type, method := s!"get_ip{n}", part, sync }

def output (n : Nat) (type : TypeExpr) (part : Nat := 0) : Port :=
  { name := s!"out{n}", type, method := s!"set_op{n}", part }

/-- A FIFO on the boundary of the circuit, which separates its schedule from the one of the environment. -/
def boundary (type : TypeExpr) : Component :=
  { packages := ["buf_sizedfifo"], interface := s!"Buffer_ifc#({type.toBlueSpec})", module := "mkbuffer", args := ["2"] }

/-- Outputs `value` once, and then passes on its input. -/
def init (value : String) : Component :=
  { packages := ["init"], interface := "Init_ifc#(Bool)", module := "mkinit", args := [value]
    inputs := [input 1 .bool (sync := .init)], outputs := [output 1 .bool] }

def sink (type : TypeExpr) : Component :=
  { packages := ["sink"], interface := s!"Sink_ifc#({type.toBlueSpec})", module := "mksink", inputs := [input 1 type] }

/-- The memory controller with the given roles of its ports.  Every port of a load has its own part of the controller. -/
def controller (memory : String) (memSize : Nat) (ins outs : List (String × TypeExpr × Role)) : Except String Component := do
  let count (role : Nat → Role) (ports : List (String × TypeExpr × Role)) : Except String Nat := do
    let numbers := (List.range ports.length).filter fun i => ports.any (·.2.2 == role i)
    if numbers != List.range numbers.length then throw "the ports with the same role are not numbered from 0"
    return numbers.length
  let loads ← count .loadAddress ins
  let stores ← count .storeAddress ins
  let controls ← count .control ins
  unless loads == (← count .loadData outs) && stores == (← count .storeData ins) do throw "every address needs a data port"
  let inputs ← ins.mapM fun (name, type, role) => match role with
    | .loadAddress i => pure { name, type, method := s!"ldaddrinputs[{i}].put", part := i }
    | .storeAddress i => pure { name, type, method := s!"staddrinputs[{i}].put", part := loads + i }
    | .storeData i => pure { name, type, method := s!"stdatainputs[{i}].put", part := loads + i }
    | .control i => pure { name, type, method := s!"ctrlinputs[{i}].put", part := loads + stores + i }
    | _ => throw s!"the role of {name} is only possible for an output"
  let outputs ← outs.filter (·.2.2 != .done) |>.mapM fun (name, type, role) => match role with
    | .loadData i => pure { name, type, method := s!"lddataoutputs[{i}].get", part := i }
    | _ => throw s!"the role of {name} is only possible for an input"
  return {
    packages := ["mc"]
    interface := s!"MC_ifc#({loads}, {stores}, {controls}, Bit#(32), Bit#(32))"
    module := "mkmc", args := [s!"\"{memory}.hex\"", toString memSize]
    inputs, outputs
    latency := .replicate loads loadLatency ++ .replicate (stores + controls) 0 }

/--
The component of a node of type `type`.  The functions look up an attribute of the node and the type of one of its connected
ports.
-/
def ofNode (type : String) (tags : Nat) (attr : String → Except String String)
    (inType outType : Nat → Except String TypeExpr) : Except String Component := do
  match type with
  | "join" =>
    let a ← inType 1; let b ← inType 2
    return { packages := ["combine"], interface := s!"Combine_ifc#({a.toBlueSpec}, {b.toBlueSpec})", module := "mkcombine"
             inputs := [input 1 a, input 2 b], outputs := [output 1 (.pair a b)] }
  | "split" =>
    let a ← outType 1; let b ← outType 2
    return { packages := ["split"], interface := s!"Split_ifc#({a.toBlueSpec}, {b.toBlueSpec})", module := "mksplit"
             inputs := [input 1 (.pair a b)], outputs := [output 1 a, output 2 b] }
  | "branch" =>
    let t ← inType 1
    return { packages := ["branch"], interface := s!"Branch_ifc#({t.toBlueSpec})", module := "mkbranch"
             inputs := [input 1 t, input 2 .bool], outputs := [output 1 t, output 2 t] }
  | "mux" =>
    let t ← outType 1
    return { packages := ["mux"], interface := s!"Mux_ifc#({t.toBlueSpec})", module := "mkmux"
             inputs := [input 1 .bool, input 2 t (sync := .select), input 3 t (sync := .select)], outputs := [output 1 t] }
  | "initBool" => return init "False"
  | "sink" => return sink (← inType 1)
  | "constantNat" | "constantBool" =>
    let t := if type == "constantNat" then .nat else .bool
    return { packages := ["constant"], interface := s!"Constant_ifc#({t.toBlueSpec})"
             module := "mkconstant", args := [← literal t (← attr "value")]
             inputs := [input 1 .unit], outputs := [output 1 t] }
  | "tag_untagger_val" =>
    if tags == 0 then throw "a tagger needs the number of tags, which is set with --tag-nums"
    let a ← inType 2; let b ← outType 2
    return { packages := ["tagger"], interface := s!"Tagger_ifc#({tags}, {a.toBlueSpec}, {b.toBlueSpec})", module := "mktagger"
             inputs := [input 1 (.pair .tag b) (part := 1) (sync := .any), input 2 a]
             outputs := [output 1 (.pair .tag a), output 2 b (part := 1)], latency := [0, 0] }
  | "load" =>
    let (package, interface) ← match ← attr "op" with
      | "mc_load_op" => pure ("load", "Load_ifc")
      | "mc_store_op" => pure ("store", "Store_ifc")
      | op => throw s!"unknown operation '{op}'"
    let d ← inType 1; let a ← inType 2
    return { packages := [package], interface := s!"{interface}#({d.toBlueSpec}, {a.toBlueSpec})", module := s!"mk{package}"
             inputs := [input 1 d, input 2 a (part := 1)], outputs := [output 1 d, output 2 a (part := 1)], latency := [0, 0] }
  | _ =>
    if let some n := (type.dropPrefix? "fork").bind (·.toNat?) then
      let t ← inType 1
      return { packages := ["eager_fork"], interface := s!"Eagerfork_ifc#({n}, {t.toBlueSpec})", module := "mkeagerfork"
               inputs := [input 1 t]
               outputs := (List.range n).map fun i => { output (i + 1) t with method := s!"outputs[{i}].get" } }
    if let some n := (type.dropPrefix? "merge").bind (·.toNat?) then
      let t ← outType 1
      return { packages := ["merge"], interface := s!"Merge_ifc#({n}, {t.toBlueSpec})", module := "mkmerge"
               inputs := (List.range n).map fun i => { input (i + 1) t (sync := .any) with method := s!"inputs[{i}].put" }
               outputs := [output 1 t] }
    if type.startsWith "operator" || type.startsWith "cond_operator" then
      let op ← attr "op"
      let some (_, _, o) := operators.find? fun (t, name, _) => t == type && name == op
        | throw s!"unknown operation '{op}'"
      let arity := (type.toList.getLast?.map fun c => c.toNat - '0'.toNat).getD 0
      return { packages := [o.package], interface := o.interface, module := o.module, args := [o.op]
               inputs := (List.range arity).map (input <| · + 1) |>.map (· .nat)
               outputs := [output 1 (if type.startsWith "cond_" then .bool else .nat)], latency := [o.latency] }
    throw "there is no component for this type of node"

end Component

/-! ## Netlist -/

structure Instance where
  /-- Name of the node in the graph. -/
  node : String
  /-- The identifier, which is chosen by `Netlist.assignNames`. -/
  name : String := ""
  component : Component
  /-- An explanation that is printed next to the instance. -/
  comment : Option String := none
deriving Repr, Inhabited

/-- A connection from a port of one instance to a port of another instance.  Instances are given by their index. -/
structure Edge where
  /-- The identifier, which is chosen by `Netlist.assignNames`. -/
  name : String := ""
  src : Nat
  srcPort : Port
  dst : Nat
  dstPort : Port
  buffer : Option Buffer := none
deriving Repr, Inhabited

structure Netlist where
  /-- Number of tags of each tagger. -/
  tags : Nat
  instances : Array Instance
  edges : List Edge
  /-- The name of the interface of each input, and the instance that receives its tokens. -/
  inputs : List (String × Nat)
  /-- The instance that holds the result. -/
  exit : Nat
  /-- The memory controllers that have to be finished before the result is returned. -/
  finished : List Nat
  /-- The name of the interface of each memory that is written, and its controller. -/
  memories : List (String × Nat)
deriving Repr, Inhabited

/-- Options that are not part of the graph. -/
structure Options where
  /-- Name of the package. -/
  name : String
  tags : Nat := 0
  /-- Number of words of each memory. -/
  memSize : Nat := 1024

def isInput (type : String) : Bool := type ∈ ["input", "inputNat", "inputBool"]
def isExit (type : String) : Bool := type.startsWith "output" || type == graphitiPrefix ++ "Exit"
def isController (type : String) : Bool := type == "mc" || type == graphitiPrefix ++ "MC"

def containsTag : TypeExpr → Bool
| .tag => true
| .pair a b => containsTag a || containsTag b
| _ => false

/-- A port of a node in the graph. -/
abbrev NodePort := String × String

/-- A graph with everything that is looked up while it is turned into a netlist. -/
structure Source where
  /-- The nodes and their types. -/
  nodes : List (String × String × Nat)
  /-- The connections that carry tokens. -/
  connections : List (NodePort × NodePort) := []
  /-- The connections that carry the end signal of a memory controller. -/
  done : List (NodePort × NodePort) := []
  types : TypeUF
  /-- The attributes of the nodes that were already part of the input. -/
  attributes : AssocList String (AssocList String String)

namespace Source

def typeOf (s : Source) (node : String) : String := (s.nodes.lookup node).elim "" (·.1)

/-- Add the name of the node to an error. -/
def within {α} (s : Source) (node : String) (r : Except String α) : Except String α :=
  r.mapError (s!"{node} ({s.typeOf node}): " ++ ·)

def attr (s : Source) (node key : String) : Except String String :=
  ((s.attributes.find? node).bind (·.find? key)).toExcept s!"the attribute '{key}' is missing"

def roles (s : Source) (node key : String) : Except String (List (String × TypeExpr × Role)) := s.attr node key >>= parseRoles

/-- The type of a connected port.  The types of memory controllers are not inferred, but are given by the width of the port. -/
def portType (s : Source) : NodePort → Except String TypeExpr | (node, port) => do
  let some type := s.nodes.lookup node | throw s!"the node {node} does not exist"
  unless s.connections.any fun (src, dst) => src == (node, port) || dst == (node, port) do
    throw s!"the port {port} is not connected"
  if isController type.1 then
    let port? := ((← s.roles node "in") ++ (← s.roles node "out")).find? (·.1 == port)
    (·.2.1) <$> port?.toExcept s!"the port {port} is missing in the attributes"
  else
    let key : InternalPort String := ⟨.top, port⟩
    (·.2) <$> (← s.types.inferTypeInPortMap (.cons key key .nil) type).toList.head?.toExcept s!"the type of {port} is missing"

def component (s : Source) (opts : Options) (node : String) : Except String Component := do
  let type := s.typeOf node
  if isController type then
    Component.controller (← s.attr node "memory") opts.memSize (← s.roles node "in") (← s.roles node "out")
  else if isInput type then
    let t ← s.portType (node, "out1")
    return { Component.boundary t with outputs := [Component.output 1 t] }
  else if isExit type then
    let [(src, (_, port))] := s.connections.filter (·.2.1 == node) | throw "there has to be exactly one value to return"
    return { Component.boundary (← s.portType src) with inputs := [{ Component.input 1 (← s.portType src) with name := port }] }
  else
    Component.ofNode type opts.tags (s.attr node) (fun i => s.portType (node, s!"in{i}"))
      (fun i => s.portType (node, s!"out{i}"))

def ofGraph (g : ExprHigh String (String × Nat)) (types : TypeUF) (attributes : AssocList String (AssocList String String))
    : Except String Source := do
  let some g := g.normaliseNames_fast | throw "could not normalise the names of the ports"
  let s : Source := { nodes := (g.modules.toList.map fun (node, _, type) => (node, type)).mergeSort (·.1 ≤ ·.1), types, attributes }
  let connections ← g.connections.mapM fun c => match c.output, c.input with
    | ⟨.internal a, p⟩, ⟨.internal b, q⟩ => pure ((a, p), (b, q))
    | _, _ => throw s!"the connection {c.output.asDot} -> {c.input.asDot} is not between two nodes"
  -- The end signal of a memory controller is not a token, but a part of the condition for returning the result.
  let isDone := fun ((node, port) : NodePort) => s.within node do
    if !isController (s.typeOf node) then return false
    return (← s.roles node "out").any fun (p, _, role) => p == port && role == .done
  let sorted := connections.mergeSort fun ((a, p), _) ((b, q), _) => a < b || a == b && p ≤ q
  let (done, connections) ← sorted.partitionM (isDone ·.1)
  return { s with done, connections }

end Source

namespace Netlist

/--
Turn a graph into a netlist.  `types` are the inferred types, and `attributes` contains the attributes of the nodes that were
already part of the input.  The names of inputs and memories are not identifiers yet.
-/
def ofGraph (g : ExprHigh String (String × Nat)) (types : TypeUF) (attributes : AssocList String (AssocList String String))
    (opts : Options) : Except String Netlist := do
  let s ← Source.ofGraph g types attributes
  let instances ← s.nodes.mapM fun (node, _) => return { node, component := ← s.within node <| s.component opts node : Instance }
  let indexed := instances.zipIdx
  let index := Std.HashMap.ofList <| indexed.map fun (i, n) => (i.node, n)
  let ofType := fun (p : String → Bool) => indexed.filter (p <| s.typeOf ·.1.node)

  -- Every port of a component needs one connection, and every connection needs two ports.
  for i in instances do
    let check := fun (kind : NodePort × NodePort → NodePort) (p : Port) =>
      match s.connections.countP (kind · == (i.node, p.name)) with
      | 1 => pure ()
      | n => s.within i.node <| throw s!"the port {p.name} is {if n == 0 then "not connected" else "connected more than once"}"
    i.component.inputs.forM (check (·.2))
    i.component.outputs.forM (check (·.1))
  let port := fun (ports : Component → List Port) ((node, name) : NodePort) => s.within node do
    let p? := (instances.find? (·.node == node)).bind fun i => (ports i.component).find? (·.name == name)
    p?.toExcept s!"the component has no port {name}"
  let edges ← s.connections.mapM fun (src, dst) => do
    let srcPort ← port (·.outputs) src
    let dstPort ← port (·.inputs) dst
    if srcPort.type != dstPort.type then
      throw s!"{src.1}.{src.2} has type {srcPort.type.toBlueSpec}, but {dst.1}.{dst.2} has type {dstPort.type.toBlueSpec}"
    return { src := index[src.1]!, srcPort, dst := index[dst.1]!, dstPort : Edge }

  let [(_, exit)] := ofType isExit | throw "the graph needs exactly one Exit node"
  let finished ← s.done.mapM fun ((node, port), (dst, _)) => s.within node do
    if !isExit (s.typeOf dst) then throw s!"the end signal {port} has to be connected to the Exit node"
    return index[node]!
  let written := (ofType isController).filter fun (i, _) => i.component.inputs.any (·.method.startsWith "staddr")
  let memories ← written.mapM fun (i, n) => s.within i.node do
    let memory ← s.attr i.node "memory"
    for (other, m) in ofType isController do
      if m != n && (s.attr other.node "memory").toOption == some memory then
        throw s!"the memory '{memory}' is written, but {other.node} has a copy of it"
    return (memory, n)
  return {
    tags := opts.tags, instances := instances.toArray, edges, exit, finished, memories
    inputs := (ofType isInput).map fun (i, n) => (i.node, n) }

/-- How tokens flow through the netlist, with a vertex for each part of an instance. -/
def flow (n : Netlist) : Flow :=
  let offsets := n.instances.foldl (fun offsets i => offsets.push (offsets.back! + i.component.latency.length)) #[0]
  { latency := n.instances.flatMap (·.component.latency.toArray)
    edges := n.edges.toArray.map fun e =>
      { src := offsets[e.src]! + e.srcPort.part, dst := offsets[e.dst]! + e.dstPort.part, sync := e.dstPort.sync
        tagged := containsTag e.srcPort.type }
    taggers := (n.instances.toList.zip offsets.toList).filterMap fun (i, offset) =>
      if i.component.module == "mktagger" then some (offset, offset + 1) else none
    tags := n.tags }

/-- The constant that produces the tokens of an edge, directly or through forks. -/
def constantSource (n : Netlist) (e : Edge) : Option Instance := go n.instances.size e
where
  go : Nat → Edge → Option Instance
  | 0, _ => none
  | fuel + 1, e =>
    let src := n.instances[e.src]!
    if src.component.module == "mkconstant" then some src
    else if src.component.module == "mkeagerfork" then n.edges.find? (·.dst == e.src) >>= go fuel
    else none

/-- Whether the tokens of an instance only select an input of muxes, directly or through forks. -/
def onlySelects (n : Netlist) (i : Nat) : Bool := go n.instances.size i
where
  go : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, i => (n.edges.filter (·.src == i)).all fun e =>
    match n.instances[e.dst]!.component.module with
    | "mkmux" => e.dstPort.name == "in1"
    | "mkeagerfork" => go fuel e.dst
    | _ => false

/--
Replace the merges at the head of a loop that select between the initial value and the value of the previous iteration.

Such a merge receives a constant whenever the loop is entered, and the condition of the loop.  When the loop is entered again,
there are two tokens that select the initial value: the constant, and the condition that ended the previous run.  One of
them is too many, and the muxes would wait for a second initial value.  An init node only uses the constant for the first run.

A merge is only at the head of a loop if the edge of the condition closes the loop.  A merge inside of the body of a loop, for
example of a condition with `&&`, also depends on its own output, but it is a real merge.
-/
def initLoopHeads (n : Netlist) : Netlist :=
  let closing := (n.edges.zip n.flow.cutLoops.toList).filterMap fun (e, buffer) => buffer.map fun _ => e
  closing.foldl (init := n) fun n condition => Option.getD (dflt := n) do
    let i := condition.dst
    let merge := n.instances[i]!
    guard <| merge.component.module == "mkmerge" && condition.dstPort.type == .bool && n.onlySelects i
    let [initial] := n.edges.filter fun e => e.dst == i && e.dstPort.name != condition.dstPort.name | none
    guard <| (n.constantSource condition).isNone
    let constant ← n.constantSource initial
    let init := Component.init constant.component.args.head!
    let edges := n.edges.map fun e =>
      if e.src == i then { e with srcPort := init.outputs.head! }
      else if e.dst != i then e
      else if e.dstPort.name == condition.dstPort.name then { e with dstPort := init.inputs.head! }
      else { e with dst := n.instances.size, dstPort := (Component.sink .bool).inputs.head! }
    let comment := s!"{merge.node} was a merge of {constant.node} and the condition of a loop"
    return { n with
      edges
      instances := (n.instances.set! i { merge with component := init, comment }).push
        { node := s!"sink_{merge.node}", component := .sink .bool } }

def placeBuffers (n : Netlist) : Netlist :=
  { n with edges := n.edges.zipWith (fun e buffer => { e with buffer }) n.flow.placeBuffers.toList }

/-- Choose a different identifier for everything that is declared in the package. -/
def assignNames (n : Netlist) : Netlist := StateT.run' (m := Id) (s := .ofList ["result", "tok"]) do
  -- The names that a test bench uses come first, so that they do not depend on the other nodes.
  let inputs ← n.inputs.mapM fun (node, i) => return (← freshName <| toIdent node, i)
  let memories ← n.memories.mapM fun (memory, i) => return (← freshName <| toIdent s!"mem_{memory}", i)
  let instances ← n.instances.mapIdxM fun i inst => do
    -- `bsc` does not allow an instance to have the same name as an interface.
    let suffix := if n.inputs.any (·.2 == i) then "_in" else ""
    return { inst with name := ← freshName <| toIdent inst.node ++ suffix }
  let edges ← n.edges.mapM fun e => do
    let name := s!"{instances[e.src]!.name}_{e.srcPort.name}_to_{instances[e.dst]!.name}_{e.dstPort.name}"
    return { e with name := ← freshName name }
  return { n with inputs, memories, instances, edges }

/-! ## Printer -/

/-- The packages of the component library that the netlist uses. -/
def packages (n : Netlist) : List String :=
  let buffers := n.edges.filterMap (·.buffer)
  let fifo := if buffers.isEmpty then [] else ["buf_sizedfifo"]
  let transparent := if buffers.any (·.transparent) then ["buf_transparent"] else []
  (n.instances.toList.flatMap (·.component.packages) ++ fifo ++ transparent).eraseDups.mergeSort (· ≤ ·)

/-- The rules of an edge.  Each of them moves a token as soon as there is one and it has somewhere to go. -/
def printEdge (n : Netlist) (e : Edge) : String :=
  let rule := fun name src dst =>
    s!"  (* fire_when_enabled *)\n  rule {name};\n    let tok <- {src}();\n    {dst}(tok);\n  endrule\n"
  let src := s!"{n.instances[e.src]!.name}.{e.srcPort.method}"
  let dst := s!"{n.instances[e.dst]!.name}.{e.dstPort.method}"
  match e.buffer with
  | none => rule e.name src dst
  | some b =>
    let kind := if b.transparent then "mktransparentbuffer" else "mkbuffer"
    s!"  Buffer_ifc#({e.srcPort.type.toBlueSpec}) buf_{e.name} <- {kind}({b.slots});\n"
      ++ rule s!"{e.name}_enter" src s!"buf_{e.name}.get_ip1" ++ rule s!"{e.name}_leave" s!"buf_{e.name}.set_op1" dst

/-- Print the netlist as a package with one synthesised module. -/
def toBluespec (n : Netlist) (name : String) : String :=
  let imports := "GetPut" :: n.packages |>.map (s!"import {·}::*;\n")
  let instanceName := fun (i : Nat) => n.instances[i]!.name
  let printInstance := fun (i : Instance) =>
    let args := if i.component.args.isEmpty then "" else s!"({", ".intercalate i.component.args})"
    let comment := (i.comment.map (s!"  // {·}\n")).getD ""
    s!"{comment}  {i.component.interface} {i.name} <- {i.component.module}{args};\n"
  let token := if n.instances.any (·.component.module == "mktagger") then s!"\ntypedef TagToken#({n.tags}) Token;\n" else ""
  let inputs := n.inputs.map fun (name, i) => (name, i, (n.instances[i]!.component.outputs.head!.type).toBlueSpec)
  let result := s!"method ActionValue#({n.instances[n.exit]!.component.inputs.head!.type.toBlueSpec}) result()"
  let finished := if n.finished.isEmpty then "" else
    s!" if ({" && ".intercalate <| n.finished.map (s!"{instanceName ·}.finished")})"
  let interface := s!"{name.capitalize}_ifc"
  let lines := fun (l : List String) => String.join l
  s!"// Printed by Graphiti.
package {name};

{lines imports}{token}
interface {interface};
{lines <| inputs.map fun (name, _, type) => s!"  interface Put#({type}) {name};\n"
}  {result};
{lines <| n.memories.map fun (name, _) => s!"  interface MCHost_ifc#(Bit#(32), Bit#(32)) {name};\n"
}endinterface

(* synthesize *)
module mk{name}({interface});

{lines <| n.instances.toList.map printInstance}
{"\n".intercalate <| n.edges.map n.printEdge}
{lines <| inputs.map fun (name, i, type) =>
  s!"  interface Put {name};\n    method Action put({type} tok);\n      {instanceName i}.get_ip1(tok);\n"
    ++ "    endmethod\n  endinterface\n\n"
}  {result}{finished};
    let tok <- {instanceName n.exit}.set_op1();
    return tok;
  endmethod
{lines <| n.memories.map fun (name, i) => s!"\n  interface {name} = {instanceName i}.host;\n"}
endmodule

endpackage
"

end Netlist
end Bluespec

/--
Print a complete Bluespec package for the graph.  `t` are the inferred types, and `m` contains the attributes of the nodes in the
input graph.
-/
def ExprHigh.toBluespecPackage (g : ExprHigh String (String × Nat)) (t : TypeUF) (m : AssocList String (AssocList String String))
    (opts : Bluespec.Options) : Except String String := do
  unless opts.name.toList.head?.any (·.isAlpha) && opts.name.toList.all Bluespec.isIdentChar && opts.name ∉ Bluespec.keywords do
    throw s!"'{opts.name}' is not a valid name for a package: the output file has to be named after an identifier"
  let netlist := (← Bluespec.Netlist.ofGraph g t m opts).initLoopHeads.placeBuffers.assignNames
  if opts.name ∈ netlist.packages then throw s!"the name '{opts.name}' is already used by a package of the component library"
  return netlist.toBluespec opts.name

end Graphiti
