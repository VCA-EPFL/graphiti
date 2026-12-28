/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Std.Data.HashMap
public import Std.Data.HashSet
public import Lean
public import Graphiti.Core.Graph.ExprLow
public import Graphiti.Core.Types

@[expose] public section

namespace Graphiti

/--
Graph description of a cicruit.  Note that currently one cannot describe an
input that connects directly to the output.  Instead, these always have to pass
by an internal module.
-/
structure ExprHigh (Ident : Type _) [Key Ident] (Typ : Type _) where
  /-- The nodes with their names.  This is a list instead of a map, because `lower` turns it into a product of nodes in the
  same order, and rewrites rely on that order to compare a subgraph to a pattern. -/
  modules     : List (Ident × PortMapping Ident × Typ)
  connections : List (Connection Ident)
deriving Repr, DecidableEq, Inhabited

structure NextNode (Ident : Type _) [Key Ident] (Typ : Type _) where
  inst : Ident
  incomingPort : Ident
  outgoingPort : Ident
  portMap : PortMapping Ident
  typ : Typ
  connection : Connection Ident
deriving Repr, Inhabited

@[deprecated NextNode.incomingPort (since := "2025-07-23")]
abbrev NextNode.inputPort {Ident} [Key Ident] := @NextNode.incomingPort Ident _

@[deprecated NextNode.outgoingPort (since := "2025-07-23")]
abbrev NextNode.outputPort {Ident} [Key Ident] := @NextNode.outgoingPort Ident _

namespace ExprHigh

universe i t
variable {Ident : Type i}
variable {Typ : Type t}
variable [Key Ident] [DecidableEq Ident]
variable [DecidableEq Typ]

/-- The first node with the input `p`, and the name of the port that is connected to `p`. -/
def findInputPort' (p : InternalPort Ident) (i : List (Ident × PortMapping Ident × Typ)) : Option (Ident × Ident) :=
  i.findSome? fun (k, ports, _) => ports.input.toList.find? (fun x => p = x.2) |>.map fun x => (k, x.1.name)

/-- The first node with the output `p`, and the name of the port that is connected to `p`. -/
def findOutputPort' (p : InternalPort Ident) (i : List (Ident × PortMapping Ident × Typ)) : Option (Ident × Ident) :=
  i.findSome? fun (k, ports, _) => ports.output.toList.find? (fun x => p = x.2) |>.map fun x => (k, x.1.name)

def portIsIO {α β} [Key α] [DecidableEq α] (port : InternalPort α) (g : ExprHigh α β) : Bool :=
  not <| g.connections.any (fun ⟨o, i⟩ => port == o || port == i)

def inputNodes (g : ExprHigh Ident Typ) : List Ident :=
  g.modules.filter (fun x => x.2.1.input.values.any g.portIsIO) |>.map (·.1) |>.reverse

def inputPorts (g : ExprHigh Ident Typ) : List Ident :=
  g.modules.flatMap fun x => x.2.1.input.values.filter g.portIsIO |>.map (·.name)

def outputPorts (g : ExprHigh Ident Typ) : List Ident :=
  g.modules.flatMap fun x => x.2.1.output.values.filter g.portIsIO |>.map (·.name)

def outputNodes (g : ExprHigh Ident Typ) : List Ident :=
  g.modules.filter (fun x => x.2.1.output.values.any g.portIsIO) |>.map (·.1) |>.reverse

def getPortMaps (g : ExprHigh String String) : List (PortMapping String) :=
  g.modules.map (·.2.1)

def invert (g : ExprHigh Ident Typ) : ExprHigh Ident Typ where
  modules := g.modules.map fun (k, ports, typ) => (k, ⟨ports.output, ports.input⟩, typ)
  connections := g.connections.map (λ a => ⟨a.input, a.output⟩)

@[inline] def uncurry {α β γ} (f : α → β → γ) (v : α × β): γ :=
  f v.fst v.snd

@[inline] def generate_product := (fun (val : Ident × PortMapping Ident × Typ) expr =>
  match expr with
  | none => some (ExprHigh.uncurry ExprLow.base val.2)
  | some expr' => some ((ExprHigh.uncurry ExprLow.base val.2).product expr'))

@[drunfold] def lower' (el : ExprLow Ident Typ) (e : ExprHigh Ident Typ) : ExprLow Ident Typ :=
  let prod_expr :=
    match e.modules.foldr generate_product none with
    | none => el
    | some el' => el.product el'
  e.connections.foldr (λ conn expr => .connect conn expr) prod_expr

/--
Tail-recursive version of the product construction in `lower'`.  Folding left over the reversed list keeps the bases
in the same order as `lower'`, which the runtime relies on (e.g. `reverse_rewrite'` zips nodes with `getPortMaps`).
-/
def lower'_prod_TR (e : List (Ident × PortMapping Ident × Typ)) (el : ExprLow Ident Typ) : ExprLow Ident Typ :=
  match e.reverse.foldl (λ expr val => generate_product val expr) none with
  | none => el
  | some el' => el.product el'

/--
Tail-recursive version of the connection construction in `lower'`, keeping the connections in the same order.
-/
def lower'_conn_TR (e : List (Connection Ident)) (el : ExprLow Ident Typ) : ExprLow Ident Typ :=
  e.reverse.foldl (λ expr conn => .connect conn expr) el

@[drunfold] def lower (e : ExprHigh Ident Typ) : Option (ExprLow Ident Typ) :=
  match e.modules with
  | x :: xs => some <| {e with modules := xs}.lower' (uncurry .base x.snd)
  | _ => none

def lower_TR (e : ExprHigh Ident Typ) : Option (ExprLow Ident Typ) :=
  match e.modules with
  | x :: xs => some <| lower'_conn_TR e.connections <| lower'_prod_TR xs (uncurry .base x.snd)
  | _ => none

theorem lower_TR_eq_lower (e : ExprHigh Ident Typ) : e.lower_TR = e.lower := by
  unfold lower_TR lower lower' lower'_prod_TR lower'_conn_TR
  split <;> simp_all [List.foldl_reverse] <;> split <;> simp_all

def map {Typ'} (f : Typ → Typ') (e : ExprHigh Ident Typ) : ExprHigh Ident Typ' :=
  {modules := e.modules.map (λ x => (x.1, x.2.1, f x.2.2)), connections := e.connections}

end ExprHigh

class FreshIdent (Ident : Type _) where
  next : Nat → Ident

instance : FreshIdent String where
  next n := "type" ++ toString n

instance : FreshIdent Nat where
  next := id

namespace ExprLow

variable {Ident Typ : Type _}
variable [Key Ident] [DecidableEq Ident]
variable [DecidableEq Typ]
variable [Inhabited Ident]
variable [Inhabited Typ]

/-- The first internal instance that a port is connected to, or else the first top-level port. -/
def _root_.Graphiti.PortMap.getInstanceName (a : PortMap Ident (InternalPort Ident)) : Option Ident :=
  a.values.findSome? (fun | ⟨.internal i, _⟩ => some i | _ => none) <|> a.values.head?.map (·.name)

def _root_.Graphiti.PortMapping.getInstanceName (a : PortMapping Ident) : Option Ident :=
  let ports := a.output.values ++ a.input.values
  ports.findSome? (fun | ⟨.internal i, _⟩ => some i | _ => none) <|> a.input.getInstanceName <|> a.output.getInstanceName

def _root_.Graphiti.InternalPort.toName : InternalPort String → String
| ⟨.top, a⟩ => a
| ⟨.internal a, b⟩ => s!"{a}.{b}"

def _root_.Graphiti.PortMap.toName (p : PortMap String (InternalPort String)) : String :=
  ":".intercalate <| p.values.map (·.toName)

/--
Translates a PortMapping into a String, so that it can represent a key in the ExprHigh representation.  Ideally, this
would be a hashing algorithm.
-/
def _root_.Graphiti.PortMapping.toName (p : PortMapping String) : String :=
  s!"i={p.input.toName}|o={p.output.toName}"

section LowerToHigher

variable (compute_hash : PortMapping Ident → Ident)

def higher_correct_products : ExprLow Ident Typ → Option (List (Ident × PortMapping Ident × Typ))
| product (base inst typ) e => do
  let e' ← e.higher_correct_products
  return (compute_hash inst, inst, typ) :: e'
| base inst typ => do
  return [(compute_hash inst, inst, typ)]
| _ => failure

def higher_correct_connections : ExprLow Ident Typ → Option (ExprHigh Ident Typ)
| connect c e => do
  let e' ← e.higher_correct_connections
  return { e' with connections := e'.connections.cons c }
| e => do
  let e' ← e.higher_correct_products compute_hash
  return { modules := e', connections := [] }

def get_all_products : ExprLow Ident Typ → List (PortMapping Ident × Typ)
| base inst typ => [(inst, typ)]
| connect c e => get_all_products e
| product e₁ e₂ => get_all_products e₁ ++ get_all_products e₂

def higher_correct (e : ExprLow Ident Typ) : Option (ExprHigh Ident Typ) :=
  higher_correct_connections compute_hash (comm_bases (get_all_products e) e)

end LowerToHigher

def higher {α} [DecidableEq α] (e : ExprLow String α) : Option (ExprHigh String α) :=
  e.higher_correct PortMapping.hashPortMapping

end ExprLow

namespace ExprHigh

variable {Ident Typ : Type _}
variable [Key Ident] [DecidableEq Ident]
variable [DecidableEq Typ]
variable [Inhabited Ident]
variable [Inhabited Typ]

@[drunfold] def reorder (g : ExprHigh Ident Typ) (sub : List Ident) : ExprHigh Ident Typ :=
  let m1 := g.modules.filter (·.1 ∈ sub)
  let m2 := g.modules.filter (·.1 ∉ sub)
  {g with modules := m1 ++ m2}

@[drunfold, drunfold_defs] def extract (g : ExprHigh Ident Typ) (sub : List Ident)
    : Option (ExprHigh Ident Typ × ExprHigh Ident Typ) := do
  let modules ← sub.mapM fun name => g.modules.find? (·.1 == name)
  let outputs := modules.flatMap (·.2.1.output.values)
  let inputs := modules.flatMap (·.2.1.input.values)
  let connections := g.connections.partition fun c => c.output ∈ outputs && c.input ∈ inputs
  return (⟨ modules, connections.fst ⟩, ⟨ g.modules.filter (·.1 ∉ sub), connections.snd ⟩)

def renamePorts f (g : ExprHigh Ident Typ) (p : PortMapping Ident) := do
  let g_lower ← g.lower
  g_lower.renamePorts p >>= ExprLow.higher_correct f

/--
Renames all the internal ports to match the name of the module.  This is really only useful for pretty printing as a dot
graph.
-/
def normaliseNames {α} [DecidableEq α] (e : ExprHigh String α) : Option (ExprHigh String α) :=
  let rename (x : String) (ports : PortMap String (InternalPort String)) : PortMap String (InternalPort String) :=
    .ofList <| ports.toList.map fun (key, body) => (if e.portIsIO body then body else ⟨.internal x, key.name⟩, body)
  let renameMap := PortMapping.combinePortMapping <| e.modules.map fun (x, inst, _) => ⟨rename x inst.input, rename x inst.output⟩
  e.renamePorts (λ x => PortMapping.getInstanceName x |>.getD default) renameMap

/--
A renaming of ports that is built up from renamings of single modules.  Both directions are stored, because a renaming
of a module swaps names, which can also move the ports of other modules.
-/
structure PortRenaming where
  current : Std.HashMap (InternalPort String) (InternalPort String) := ∅
  original : Std.HashMap (InternalPort String) (InternalPort String) := ∅

/-- Rename the current names of the ports with `l`, just like `bijectivePortRenaming`. -/
def PortRenaming.rename (r : PortRenaming) (l : PortMap String (InternalPort String)) : Option PortRenaming :=
  if l.invertible then
    let swaps := l.swaps.toList.map fun (a, b) => (r.original.getD a a, b)
    some <| swaps.foldl (fun r (a, b) => ⟨r.current.insert a b, r.original.insert b a⟩) r
  else none

/--
The new names of the connected ports of the module `x`.  This is a separate function that is not inlined, because both maps
have to be computed before the renamings are updated.  Otherwise the renamings are shared, and an update copies them.
-/
@[noinline] def PortRenaming.moduleNames (connected : InternalPort String → Bool) (rin rout : PortRenaming) (x : String)
    (inst : PortMapping String) : PortMapping String :=
  let names (r : PortRenaming) (ports : PortMap String (InternalPort String)) : PortMap String (InternalPort String) :=
    ports.foldl (fun st key port =>
      let port := r.current.getD port port
      if connected port then st.insert port ⟨.internal x, key.name⟩ else st) ∅
  ⟨names rin inst.input, names rout inst.output⟩

/--
Renames all the internal ports to match the name of the module.  This is really only useful for pretty printing as a dot
graph.
-/
def normaliseNames_fast {α} (e : ExprHigh String α) : Option (ExprHigh String α) := do
  let inputs := Std.HashSet.ofList (e.connections.map (·.input))
  let outputs := Std.HashSet.ofList (e.connections.map (·.output))
  let (rin, rout) ← e.modules.foldlM (fun (rin, rout) (x, inst, _) => do
      let names := PortRenaming.moduleNames
        (fun p => inputs.contains (rin.original.getD p p) || outputs.contains (rout.original.getD p p)) rin rout x inst
      return (← rin.rename names.input, ← rout.rename names.output)
    ) (({}, {}) : PortRenaming × PortRenaming)
  return {
    modules := e.modules.map fun (x, inst, typ) =>
      (x, ⟨inst.input.map fun _ p => rin.current.getD p p, inst.output.map fun _ p => rout.current.getD p p⟩, typ)
    connections := e.connections.map fun c =>
      ⟨rout.current.getD c.output c.output, rin.current.getD c.input c.input⟩ }

/--
Rename all the modules using a renaming map and then normalise internal connections.
-/
def renameModules {α} [DecidableEq α] (e : ExprHigh String α) (map : Std.HashMap String String) :=
  let newModules := e.modules.map fun (k, v) => (map.getD k k, v)
  {e with modules := newModules}

def asDot {α} [ToString α] (a : ExprHigh String α) : Option String := do
  let a ← a.normaliseNames_fast
  let connected := Std.HashSet.ofList (a.connections.flatMap fun c => [c.output, c.input])
  let (io_decl, io_conn) := a.modules.foldl (λ (sdecl, sio) (inst, pmap, typ) =>
    let sdecl := (pmap.input.values ++ pmap.output.values).foldl (λ sdecl v =>
      if !connected.contains v
      then sdecl ++ s!"\n  \"{v.asDot}\" [type = \"io\", label = \"{v.asDot}: io\"];"
      else sdecl) sdecl
    let sio := pmap.input.foldl (λ io_conn k v =>
      if !connected.contains v
      then io_conn ++ s!"\n  \"{v.asDot}\" -> \"{inst}\" [to = \"{k.name}\", headlabel = \"{k.name}\"];"
      else io_conn) sio
    let sio := pmap.output.foldl (λ io_conn k v =>
      if !connected.contains v
      then io_conn ++ s!"\n \"{inst}\" -> \"{v.asDot}\" [from = \"{k.name}\", taillabel = \"{k.name}\"];"
      else io_conn) sio
    (sdecl, sio)
  ) ("", "")
  let modules :=
    a.modules.foldl
      (λ s (k, v) =>
        let typ := toString v.snd
        s ++ s!"  \"{k}\" [type = \"{typ}\", label = \"{k}: {typ}\"];\n"
        ) ""
  let connections :=
    a.connections.foldl
      (λ s => λ | ⟨ oport, iport ⟩ =>
                  s ++ s!"\n  \"{oport.inst}\" -> \"{iport.inst}\" "
                    ++ s!"[from = \"{oport.name}\","
                    ++ s!" to = \"{iport.name}\","
                    ++ s!" taillabel = \"{oport.name}\","
                    ++ s!" headlabel = \"{iport.name}\","
                    ++ "];") ""
  s!"digraph \{
{io_decl}
{modules}
{io_conn}
{connections}
}"

instance {α} [ToString α] [Repr α] : ToString (ExprHigh String α) where
  toString a :=
    match a.asDot with
    | some a => a
    | none => s!"ERROR: {repr a}"

/--
Standardise the names of the nodes in the graph so that they match with what the rewriting algorithm is doing.
-/
def standardiseNames {α} [DecidableEq α] (grph : ExprHigh String α) :=
  grph.lower >>= ExprLow.higher

/--
Take the first word in the type string as being the new type.
-/
def take_first_word_in_type {α} [Key α] (s : ExprHigh α String) : Except String (ExprHigh α String) := do
  let mods ← s.modules.mapM (fun (k, v) => do
    let typ ← v.2.splitOn.head?.toExcept s!"could not find type: {v.2}"
    return (k, v.1, typ))
  return {s with modules := mods}

/--
Turns a graph without abstract type identifiers into one with initial and unique type identifiers.
-/
def to_typed_exprhigh {α β} [Key α] (s : ExprHigh α β) : ExprHigh α (β × Nat) × Nat :=
  let (modules, n) := s.modules.foldr (fun (k, ports, typ) (modules, n) => ((k, ports, typ, n) :: modules, n + 1)) ([], 0)
  ({s with modules}, n)

structure WithId (α : Type _) where
  name : String
  attr : α

/-- Name the nodes after their ports, and map the new names to the old names. -/
def hash_portmappings {β} (e : ExprHigh String β) : ExprHigh String β × Std.HashMap String String :=
  ( {e with modules := e.modules.map fun (_, v) => (v.1.hashPortMapping, v)}
  , e.modules.foldl (fun m (k, v) => m.insertIfNew v.1.hashPortMapping k) ∅ )

end ExprHigh

def updatePortMappingInput {α} [Inhabited α] (s : Std.HashMap String (PortMapping String × α))
  (inCluster : Bool)
  (inPort : InternalPort String)
  : Bool → InternalPort String → Std.HashMap String (PortMapping String × α)
| _, co@⟨.top, n⟩ =>
  match (inCluster, inPort) with
  | (true, ci@⟨.internal x, y⟩) =>
    let (a, b) := s[x]!
    s.insert x ({a with output := a.output.insert ci co}, b)
  | (false, ⟨.internal x, y⟩) =>
    let (a, b) := s[x]!
    s.insert x ({a with output := a.output.insert ⟨.top, y⟩ co}, b)
  | _ => s
| false, c@⟨.internal i, x⟩ =>
  let (a, b) := s[i]!
  s.insert i ({a with input := a.input.insert ⟨.top, x⟩ c}, b)
| true, ⟨.internal _, _⟩ => s

def updatePortMappingOutput {α} [Inhabited α] (s : Std.HashMap String (PortMapping String × α))
  (inCluster : Bool)
  (inPort : InternalPort String)
  : Bool → InternalPort String → Std.HashMap String (PortMapping String × α)
| _, co@⟨.top, n⟩ =>
  match (inCluster, inPort) with
  | (true, ci@⟨.internal x, y⟩) =>
    let (a, b) := s[x]!
    s.insert x ({a with input := a.input.insert ci co}, b)
  | (false, ⟨.internal x, y⟩) =>
    let (a, b) := s[x]!
    s.insert x ({a with input := a.input.insert ⟨.top, y⟩ co}, b)
  | _ => s
| false, c@⟨.internal i, x⟩ =>
  let (a, b) := s[i]!
  s.insert i ({a with output := a.output.insert ⟨.top, x⟩ c}, b)
| true, ⟨.internal _, _⟩ => s

def parseInternalPort (s : String) : Option (InternalPort String) :=
  match s.splitOn "." with
  | [single] => some ⟨.top, single⟩
  | [first, second] => some ⟨.internal first, second⟩
  | _ => none

structure InstMaps (α) where
  instMap : Std.HashMap String (InstIdent String × Bool)
  instTypeMap : Std.HashMap String (PortMapping String × α)

def updateNodeMaps {α} (maps : InstMaps α) (inst : String) (typ : α) (isIO : Bool) (cluster : Bool := false) : Except String (InstMaps α) := do
  let mut instMap := maps.instMap
  let mut instTypeMap := maps.instTypeMap
  let mut modInst : InstIdent String := .top
  unless isIO do modInst := .internal inst
  let (b, map') := instMap.containsThenInsertIfNew inst (modInst, cluster)
  if !b then
    instMap := map'
    -- IO "modules" are not added to the instTypeMap.
    unless isIO do instTypeMap := instTypeMap.insert inst (∅, typ)
  else
    throw s!"Multiple references to {inst} found"
  return ⟨instMap, instTypeMap⟩

inductive ConnError where
| outInstError (s : String)
| inInstError (s : String)
| portError (s : String)

def ConnError.toString : ConnError → String
| .outInstError s => s
| .inInstError s => s
| .portError s => s

instance : ToString ConnError where
  toString c := c.toString

def updateConnMaps {α} [Inhabited α] (maps : InstMaps α) (conns : List (Connection String))
    (outInst inInst : String) (outP inP : Option String)
    : Except ConnError (InstMaps α × List (Connection String)) := do
  let mut out := outP
  let mut inp := inP
  let some aInst := maps.instMap[outInst]? | throw (.outInstError s!"Instance has not been declared: {outInst}")
  let some bInst := maps.instMap[inInst]? | throw (.inInstError s!"Instance has not been declared: {inInst}")
  if aInst.fst = .top && bInst.fst = .top then
    throw <| .outInstError s!"Both the output \"{outInst}\" and input \"{inInst}\" are IO ports"
  -- If no port name is provided and the port is a top-level port, then use
  -- the instance name as the port name.
  if out.isNone && aInst.fst.isTop then out := some outInst
  if inp.isNone && bInst.fst.isTop then inp := some inInst
  let some out' := out | throw <| .portError s!"No output found for: {aInst}"
  let some inp' := inp | throw <| .portError s!"No input found for: {bInst}"
  let some outPort := parseInternalPort out'
    | throw <| .portError s!"Output port format incorrect: {out'}"
  let some inPort := parseInternalPort inp'
    | throw <| .portError s!"Input port format incorrect: {inp'}"
  -- If the instance is a cluster do not modify the name, otherwise as the
  -- instance as a prefix.
  let outPort' := if aInst.snd then outPort else ⟨aInst.fst, outPort.name⟩
  let inPort' := if bInst.snd then inPort else ⟨bInst.fst, inPort.name⟩
  -- If one of the end points is an external port then do not add a
  -- connection into the graph.
  let mut conns := conns
  let mut instTypeMap := maps.instTypeMap
  unless aInst.fst = .top || bInst.fst = .top do
    conns := ⟨ outPort', inPort' ⟩ :: conns
    instTypeMap := updatePortMappingOutput instTypeMap bInst.snd inPort' aInst.snd outPort'
    instTypeMap := updatePortMappingInput instTypeMap aInst.snd outPort' bInst.snd inPort'
  if aInst.fst = .top then
    instTypeMap := updatePortMappingOutput instTypeMap bInst.snd inPort' aInst.snd outPort'
  if bInst.fst = .top then
    instTypeMap := updatePortMappingInput instTypeMap aInst.snd outPort' bInst.snd inPort'
  return (⟨maps.instMap, instTypeMap⟩, conns)

def isInputConnected? {β} (graph : ExprHigh String β) (inp : InternalPort String) : Option (InternalPort String) :=
  graph.connections.find? (·.input == inp) |>.map (·.output)

def PortMap.generate (name label : String) (n : Nat) : PortMap String (InternalPort String) :=
  .ofList <| List.range n |>.map (fun i => (⟨.top, label ++ toString (i+1)⟩, ⟨.internal name, label ++ toString (i+1)⟩))

def PortMapping.generate (name : String) (inp out : Nat) : PortMapping String :=
  ⟨PortMap.generate name "in" inp, PortMap.generate name "out" out⟩

def PortMap.generateTop (name label : String) (n : Nat) : PortMap String (InternalPort String) :=
  .ofList <| List.range n |>.map (fun i => (⟨.top, label ++ toString (i+1)⟩, ⟨.top, name ++ toString (i+1)⟩))

def PortMapping.generateTop (inp out : Nat) : PortMapping String :=
  ⟨PortMap.generateTop "i" "in" inp, PortMap.generateTop "o" "out" out⟩

end Graphiti
