/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Types

/-!
# Structural pattern matcher and high-level rewrites

Compiles and matches graph patterns against `GraphLookup` (`defaultMatcher`), and provides `RewriteHigh` +
`create_rewrite` for defining rewrites from two `ExprHigh` templates and a predicate.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

/-- Every port of a node has a port with the same name in the other node, and the other way around. -/
def PortMapping.sameNames (a b : PortMapping String) : Bool :=
  same a.input b.input && same a.output b.output
where
  /-- The names of the ports of a node are unique.  Usually, they are in the same order. -/
  same (a b : PortMap String (InternalPort String)) : Bool := sameKeys a b || (a.length == b.length && subset a b)
  sameKeys : (a b : PortMap String (InternalPort String)) → Bool
    | .nil, .nil => true
    | .cons k _ a, .cons k' _ b => k == k' && sameKeys a b
    | _, _ => false
  subset : (a b : PortMap String (InternalPort String)) → Bool
    | .nil, _ => true
    | .cons k _ a, b => b.contains k && subset a b

namespace defaultMatcher

/-- A node of a pattern, with its ports that are connected to other nodes and the names of these nodes. -/
structure PatternNode (α : Type _) where
  ports : PortMapping String
  typ : α
  previous : List (InternalPort String × String)
  next : List (InternalPort String × String)

/-- Look up all connections of a pattern once, because a pattern is matched many times. -/
def compile {α} (pat : ExprHigh String α) : Option (AssocList String (PatternNode α)) := do
  let l := pat.lookup
  let connected (ports : PortMap String (InternalPort String)) (find : InternalPort String → Option String) :=
    ports.toList.filter (!l.portIsIO ·.2) |>.mapM fun p => return (p.1, ← find p.1)
  let nodes ← pat.modules.toList.mapM fun (name, ports, typ) => do
    return (name, ⟨ports, typ, ← connected ports.input (l.previous ports), ← connected ports.output (l.next ports)⟩)
  return nodes.toAssocList

/--
Add the neighbours of a node in the pattern to the worklist, together with the neighbours of the node in the graph that it
is paired with, which has the ports `ports`.
-/
def follow {α} (g : GraphLookup String α) (visited : List (String × String)) (p : PatternNode α) (ports : PortMapping String)
    (worklist : List (String × String)) : Option (List (String × String)) := do
  let add (find : InternalPort String → Option String) (worklist : List (String × String)) (port : InternalPort String × String) := do
    let pair := (port.2, ← find port.1)
    let isPair (x : String × String) := x.1 == pair.1 && x.2 == pair.2
    return if visited.any isPair || worklist.any isPair then worklist else pair :: worklist
  p.next.foldlM (add (g.next ports)) (← p.previous.foldlM (add (g.previous ports)) worklist)

/--
Extend the match, a list of pairs of nodes in the pattern and in the graph, along the connections of the pattern.  The
first node may turn out to be paired with another node than the one that the match started from, so that there can be more
pairs than nodes in the pattern.
-/
def extend {α} (cmp : α → α → Bool) (pat : AssocList String (PatternNode α)) (g : GraphLookup String α)
    (visited : List (String × String)) : Nat → List (String × String) → Option (List (String × String))
  | _, [] => some visited
  | 0, _ => none
  | fuel+1, (n, m) :: worklist => do
    let visited := (n, m) :: visited
    let p ← pat.find? n
    let (_, ports, typ) ← g.node m
    unless cmp p.typ typ && p.ports.sameNames ports do .none
    extend cmp pat g visited fuel (← follow g visited p ports worklist)

/--
Match the pattern when its first node `root` is the node `m`, whose ports are `ports`, and return the matched nodes in the
order of the pattern.
-/
def inside {α} (cmp : α → α → Bool) (pat : AssocList String (PatternNode α)) (g : GraphLookup String α) (fuel : Nat)
    (root : String) (node : PatternNode α) (m : String) (ports : PortMapping String) : Option (List (ExprHigh.Entry String α)) := do
  let visited := [(root, m)]
  let visited ← extend cmp pat g visited fuel (← follow g visited node ports [])
  pat.toList.mapM fun a => do g.node (← visited.lookup a.1)

/-- Version of `defaultMatcher` for a compiled pattern with `n` nodes. -/
def search {α n} (pat : Option (AssocList String (PatternNode α))) (pred : Vector (Node String α) n → Bool)
    (cmp : α → α → Bool) (l : GraphLookup String α) : RewriteResultSL (List String × Vector α n) :=
  let result : Option (Vector (Node String α) n) := match pat with
    | some pat@(.cons root node _) => l.nodes.findSome? (fun (_, ports, typ) => cmp node.typ typ && node.ports.sameNames ports)
      fun (m, ports, _) => (inside cmp pat l l.size root node m ports).bind fun v =>
        (v.map Node.ofTuple |>.toVec n).filter pred
    | _ => none
  match result with
  | some v => .ok (v.toList.map (·.name), v.map (·.type))
  | none => .error .done

end defaultMatcher

/--
Find the first subgraph with the structure of `pat` that satisfies the predicate.  The types of the nodes in the pattern
are compared to the types of the nodes in the graph with `cmp`.
-/
def defaultMatcher {α}
      (pat : ExprHigh String α) (pred : Vector (Node String α) pat.modules.length → Bool := fun _ => true) (cmp : α → α → Bool := by exact fun a b => a == b)
    : Pattern String α pat.modules.length := fun g =>
  defaultMatcher.search (defaultMatcher.compile pat) pred cmp g.lookup

def rewrites_to_map {α β} (l : List (Rewrite α β)) : AssocList String (Rewrite α β) :=
  l.flatMap (λ x => match x.name with | .some n => [(n, x)] | _ => []) |>.toAssocList

def getStructure {α β} [Inhabited α] {n} (lhs : Vector α n → α → ExprHigh β α) : ExprHigh β α :=
  lhs (Vector.ofFn (fun _ => default)) default

def create_rewrite {α} [Inhabited α] {n} (name : String) (lhs rhs : Vector α n → α → ExprHigh String α)
    (pred : Vector (Node String α) n → Bool := fun _ => true)
    (cmp : α → α → Bool := by exact fun a b => a == b)
    (h : n = (getStructure lhs).modules.length := by rfl) : Rewrite String α :=
  let lhsStruct := getStructure lhs
  let rhsStruct := getStructure rhs
  let pat := defaultMatcher.compile lhsStruct
  { params := _
    pattern := defaultMatcher lhsStruct (h ▸ pred) cmp
    search := defaultMatcher.search pat (h ▸ pred) cmp
    search_eq := fun l g h => by simp [defaultMatcher, h.eq_lookup, pat]
    rewrite := λ l n =>
      ⟨lhs (h ▸ l) n |>.lower |>.getD default, rhs (h ▸ l) n |>.lower |>.getD default⟩
    name := name
    transformedNodes :=
      lhsStruct.modules.toList.map
        (λ x => rhsStruct.modules.find? x.1 |>.map Prod.fst)
    addedNodes :=
      rhsStruct.modules.toList
      |>.filter (λ x => x.1 ∉ lhsStruct.modules.keysList)
      |>.map (λ x => x.2.1) }

class FuzzyCompare (α : Type _) where
  cmp : α → α → Bool

structure RewriteHigh (Ident Typ : Type _) where
  params : Nat
  lhs : Vector Typ params → Typ → ExprHigh Ident Typ
  rhs : Vector Typ params → Typ → ExprHigh Ident Typ
  well_formed : ∀ [Inhabited Typ], params = (getStructure lhs).modules.length := by intros; rfl
  predicate : Vector (Node Ident Typ) params → Bool := fun _ => True
  name : String := by exact (toString decl_name%)

def RewriteHigh.lower {Typ} [Inhabited Typ] [FuzzyCompare Typ] (rw : RewriteHigh String Typ) : Rewrite String Typ :=
  create_rewrite rw.name rw.lhs rw.rhs rw.predicate FuzzyCompare.cmp rw.well_formed

/-- Only apply a rewrite to nodes that also satisfy `p`. -/
def RewriteHigh.restrict {Ident Typ} (rw : RewriteHigh Ident Typ)
    (p : Vector (Node Ident Typ) rw.params → Bool) : RewriteHigh Ident Typ :=
  { rw with predicate := fun v => p v && rw.predicate v }

end Graphiti
