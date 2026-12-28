/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Std.Data.HashMap
public import Std.Data.HashSet

public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Graph.KeyedList

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

/-! # Looking up nodes, ports and connections of a graph in constant time -/

/-- Hash map from the keys to the elements of a list.  The first element with a key is kept. -/
def _root_.List.indexBy {α κ} [BEq κ] [Hashable κ] (key : α → κ) (l : List α) : Std.HashMap κ α :=
  l.foldr (fun x m => m.insert (key x) x) ∅

@[simp] theorem _root_.List.getElem?_indexBy {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] {key : α → κ} {l : List α} {k} :
    (l.indexBy key)[k]? = l.find? (key · == k) := by
  induction l <;> grind [List.indexBy]

theorem _root_.List.mem_indexBy {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] {key : α → κ} {l : List α} {k} :
    k ∈ l.indexBy key ↔ k ∈ l.map key := by
  induction l <;> grind [List.indexBy]

theorem _root_.List.nodup_of_size_indexBy {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] {key : α → κ} {l : List α}
    (h : (l.indexBy key).size = l.length) : (l.map key).Nodup := by
  have hs : ∀ l : List α, (l.indexBy key).size ≤ l.length := by
    intro l; induction l <;> grind [List.indexBy]
  induction l with
  | nil => simp
  | cons x l ih => grind [List.indexBy, List.mem_indexBy]

theorem _root_.List.size_indexBy {α κ} [BEq κ] [Hashable κ] [LawfulBEq κ] {key : α → κ} {l : List α}
    (h : (l.map key).Nodup) : (l.indexBy key).size = l.length := by
  induction l with
  | nil => simp [List.indexBy]
  | cons x l ih => grind [List.indexBy, List.mem_indexBy]

namespace ExprHigh

abbrev Entry (Ident Typ) := Ident × PortMapping Ident × Typ

end ExprHigh

/-- A port, the node that it belongs to, and the name of the port. -/
abbrev PortOwner (Ident) := InternalPort Ident × Ident × Ident

variable {Ident Typ : Type _}

/-- The owners of the ports of the nodes, either of the inputs or of the outputs. -/
def portOwners (ports : PortMapping Ident → PortMap Ident (InternalPort Ident)) (l : List (ExprHigh.Entry Ident Typ)) :
    List (PortOwner Ident) :=
  l.flatMap fun x => (ports x.2.1).toList.map fun p => (p.2, x.1, p.1.name)

/--
Functions to look up nodes by their name, connections by their endpoints, and the nodes that own a port.  Patterns should
use `nodes`, which are in the order of the graph, because `graph` may have to walk over the whole graph.
-/
structure GraphLookup (Ident Typ : Type _) where
  size : Nat
  nodes : Elements (ExprHigh.Entry Ident Typ)
  graph : Unit → ExprHigh Ident Typ
  node : Ident → Option (ExprHigh.Entry Ident Typ)
  fromOutput : InternalPort Ident → Option (Connection Ident)
  fromInput : InternalPort Ident → Option (Connection Ident)
  inputOwner : InternalPort Ident → Option (PortOwner Ident)
  outputOwner : InternalPort Ident → Option (PortOwner Ident)

namespace GraphLookup

def portIsIO (l : GraphLookup Ident Typ) (p : InternalPort Ident) : Bool :=
  (l.fromOutput p).isNone && (l.fromInput p).isNone

/-- Follow an output to the next node. -/
def followOutput [DecidableEq Ident] (l : GraphLookup Ident Typ) (inst : Ident) (output : InternalPort Ident) : Option (NextNode Ident Typ) := do
  let (_, ports, _) ← l.node inst
  let c ← l.fromOutput (← ports.output.find? output)
  let (_, next, port) ← l.inputOwner c.input
  let (_, ports, typ) ← l.node next
  return ⟨next, port, output.name, ports, typ, c⟩

/-- Follow an input to the previous node. -/
def followInput [DecidableEq Ident] (l : GraphLookup Ident Typ) (inst : Ident) (input : InternalPort Ident) : Option (NextNode Ident Typ) := do
  let (_, ports, _) ← l.node inst
  let c ← l.fromInput (← ports.input.find? input)
  let (_, next, port) ← l.outputOwner c.output
  let (_, ports, typ) ← l.node next
  return ⟨next, port, input.name, ports, typ, c⟩

/-- The node after an output of a node with these ports. -/
def next [DecidableEq Ident] (l : GraphLookup Ident Typ) (ports : PortMapping Ident) (output : InternalPort Ident) : Option Ident := do
  let c ← l.fromOutput (← ports.output.find? output)
  return (← l.inputOwner c.input).2.1

/-- The node before an input of a node with these ports. -/
def previous [DecidableEq Ident] (l : GraphLookup Ident Typ) (ports : PortMapping Ident) (input : InternalPort Ident) : Option Ident := do
  let c ← l.fromInput (← ports.input.find? input)
  return (← l.outputOwner c.output).2.1

/-- The nodes after `inst`, and whether one of the outputs of `inst` is an output of the graph. -/
def nextNodes (l : GraphLookup String Typ) (inst : String) : Option (List String × Bool) := do
  let (_, ports, _) ← l.node inst
  let (io, inner) := ports.output.toList.partition (l.portIsIO ·.2)
  return (← inner.mapM fun p => (·.inst) <$> l.followOutput inst p.1, !io.isEmpty)

/-- The nodes before `inst`, and whether one of the inputs of `inst` is an input of the graph. -/
def previousNodes (l : GraphLookup String Typ) (inst : String) : Option (List String × Bool) := do
  let (_, ports, _) ← l.node inst
  let (io, inner) := ports.input.toList.partition (l.portIsIO ·.2)
  return (← inner.mapM fun p => (·.inst) <$> l.followInput inst p.1, !io.isEmpty)

/--
Find the nodes that can be reached from `startN` without passing `endN`.  There is no result if `endN` cannot be
reached, or if one reaches `startN` again or an IO port.
-/
def reachable (next : String → Option (List String × Bool)) (fuel : Nat) (startN endN : String) : Option (List String) :=
  go fuel [] {startN} [startN]
  where
    /-- The set `seen` consists of the visited nodes and the nodes in the worklist. -/
    go (fuel : Nat) (visited : List String) (seen : Std.HashSet String) : List String → Option (List String)
    | [] => if seen.contains endN then some visited else none
    | x :: worklist =>
      match fuel with
      | 0 => none
      | fuel+1 =>
        if x = endN then go fuel (x :: visited) seen worklist
        else do
          let (nodes, io) ← next x
          if io || nodes.contains startN then none
          let (worklist, seen) := nodes.foldr (fun n (l, s) => if s.contains n then (l, s) else (n :: l, s.insert n)) (worklist, seen)
          go fuel (x :: visited) seen worklist

/--
Find all nodes in between two nodes by performing a DFS that checks that one has never reached an output node.  Only the
nodes that the DFS reaches are looked at.
-/
def findClosedRegion (l : GraphLookup String Typ) (startN endN : String) : Option (List String) := do
  let forwards ← reachable l.nextNodes (l.size + 1) startN endN
  let backwards ← reachable l.previousNodes (l.size + 1) endN startN
  let seen := Std.HashSet.ofList backwards
  return forwards.filter (!seen.contains ·) ++ backwards

/-- The functions find exactly the nodes, connections and ports of the graph. -/
structure For (l : GraphLookup Ident Typ) (g : ExprHigh Ident Typ) : Prop where
  size : l.size = g.modules.length
  nodes : l.nodes = .ofList g.modules.toList
  graph : l.graph () = g
  node k x : l.node k = some x ↔ x ∈ g.modules.toList ∧ x.1 = k
  fromOutput k x : l.fromOutput k = some x ↔ x ∈ g.connections ∧ x.output = k
  fromInput k x : l.fromInput k = some x ↔ x ∈ g.connections ∧ x.input = k
  inputOwner k x : l.inputOwner k = some x ↔ x ∈ portOwners (·.input) g.modules.toList ∧ x.1 = k
  outputOwner k x : l.outputOwner k = some x ↔ x ∈ portOwners (·.output) g.modules.toList ∧ x.1 = k

theorem For.unique {l l' : GraphLookup Ident Typ} {g} (h : l.For g) (h' : l'.For g) : l = l' := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := l
  obtain ⟨_, _, _, _, _, _, _, _⟩ := l'
  simp only [GraphLookup.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> try funext k
  all_goals first | (ext x; grind [For]) | grind [For]

end GraphLookup

variable {Typ : Type _}

/-- The nodes and connections of a graph in the order of the graph, and hash maps to find them. -/
structure GraphIndex (Typ : Type _) where
  nodes : KeyedList (α := ExprHigh.Entry String Typ) (·.1)
  connections : KeyedList (α := Connection String) (·.output)
  fromInput : Std.HashMap (InternalPort String) (Connection String)
  inputOwners : Std.HashMap (InternalPort String) (PortOwner String)
  outputOwners : Std.HashMap (InternalPort String) (PortOwner String)

/-- The graph that an index stands for.  This walks over all nodes and connections. -/
def GraphIndex.graph (i : GraphIndex Typ) : ExprHigh String Typ := ⟨i.nodes.toList.toAssocList, i.connections.toList⟩

def GraphIndex.lookup (i : GraphIndex Typ) : GraphLookup String Typ where
  size := i.nodes.map.size
  nodes := i.nodes.elements
  graph _ := i.graph
  node := i.nodes.get?
  fromOutput := i.connections.get?
  fromInput := (i.fromInput[·]?)
  inputOwner := (i.inputOwners[·]?)
  outputOwner := (i.outputOwners[·]?)

def ExprHigh.index (g : ExprHigh String Typ) : GraphIndex Typ where
  nodes := .ofList g.modules.toList
  connections := .ofList g.connections
  fromInput := g.connections.indexBy (·.input)
  inputOwners := (portOwners (·.input) g.modules.toList).indexBy (·.1)
  outputOwners := (portOwners (·.output) g.modules.toList).indexBy (·.1)

/-- Look up the nodes of a graph.  The graph is only indexed when the first node, connection or port is looked up. -/
def ExprHigh.lookup (g : ExprHigh String Typ) : GraphLookup String Typ :=
  let i := Thunk.mk fun _ => g.index
  { size := g.modules.length
    nodes := .ofList g.modules.toList
    graph := fun _ => g
    node := fun k => i.get.nodes.get? k
    fromOutput := fun p => i.get.connections.get? p
    fromInput := fun p => i.get.fromInput[p]?
    inputOwner := fun p => i.get.inputOwners[p]?
    outputOwner := fun p => i.get.outputOwners[p]? }

theorem _root_.List.find?_eq_of_iff {α κ} [BEq κ] [LawfulBEq κ] {key : α → κ} {l : List α} {f : κ → Option α}
    (h : ∀ k x, f k = some x ↔ x ∈ l ∧ key x = k) (k) : l.find? (key · == k) = f k := by
  cases hf : l.find? (key · == k) with
  | none => cases hk : f k <;> grind
  | some x => grind

theorem GraphLookup.For.eq_lookup {l : GraphLookup String Typ} {g} (h : l.For g) : g.lookup = l := by
  obtain ⟨_, _, _, _, _, _, _, _⟩ := l
  simp only [ExprHigh.lookup, ExprHigh.index, Thunk.get, List.getElem?_indexBy, KeyedList.get?_ofList, GraphLookup.mk.injEq]
  refine ⟨h.size.symm, h.nodes.symm, funext fun _ => h.graph.symm, ?_, ?_, ?_, ?_, ?_⟩ <;> funext k
  · grind [List.find?_eq_of_iff h.node]
  · grind [List.find?_eq_of_iff h.fromOutput]
  · grind [List.find?_eq_of_iff h.fromInput]
  · grind [List.find?_eq_of_iff h.inputOwner]
  · grind [List.find?_eq_of_iff h.outputOwner]

/-! ## Indices that are kept up to date -/

section Represents

variable {α κ : Type _} [BEq κ] [Hashable κ] {key : α → κ}

/-- Replace the elements `old` by the elements `new`. -/
def replaceBy (key : α → κ) (m : Std.HashMap κ α) (old new : List α) : Std.HashMap κ α :=
  new.foldl (fun m x => m.insert (key x) x) (old.foldl (fun m x => m.erase (key x)) m)

variable [LawfulBEq κ]

theorem Represents.indexBy {l : List α} (h : (l.map key).Nodup) : Represents key ((l.indexBy key)[·]?) l := by
  refine ⟨h, fun k x => ?_⟩
  induction l <;> grind [List.getElem?_indexBy]

theorem Represents.erase {m : Std.HashMap κ α} {x l} (h : Represents key (m[·]?) (x :: l)) :
    Represents key ((m.erase (key x))[·]?) l := by
  grind [Represents]

theorem Represents.insert {m : Std.HashMap κ α} {x l} (h : Represents key (m[·]?) l) (hx : key x ∉ l.map key) :
    Represents key ((m.insert (key x) x)[·]?) (x :: l) := by
  grind [Represents]

theorem Represents.replaceBy {m : Std.HashMap κ α} {old new rest : List α} (h : Represents key (m[·]?) (old ++ rest))
    (hn : (new.map key).Nodup) (hd : ∀ x ∈ new, key x ∉ rest.map key) :
    Represents key ((replaceBy key m old new)[·]?) (new.reverse ++ rest) := by
  have he : Represents key ((old.foldl (fun m x => m.erase (key x)) m)[·]?) rest := by
    induction old generalizing m <;> grind [Represents.erase]
  have key' : ∀ (new : List α) (m : Std.HashMap κ α) rest, Represents key (m[·]?) rest → (new.map key).Nodup →
      (∀ x ∈ new, key x ∉ rest.map key) →
      Represents key ((new.foldl (fun m x => m.insert (key x) x) m)[·]?) (new.reverse ++ rest) := by
    intro new
    induction new with
    | nil => simp
    | cons x new ih =>
      intro m rest hm hn hd
      simpa using ih _ (x :: rest) (hm.insert (by grind)) (by grind) (by grind)
  exact key' _ _ _ he hn hd

omit [BEq κ] [Hashable κ] [LawfulBEq κ] in
/-- The element with a key can only be in the rest of the list if it is not in `old`. -/
theorem Represents.not_mem_rest {f : κ → Option α} {old rest : List α} (h : Represents key f (old ++ rest)) {k}
    (hk : ∀ x, f k = some x → x ∈ old) : k ∉ rest.map key := by
  intro hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  have := hk x ((h.2 _ _).mpr (by grind))
  have := h.1
  grind [List.nodup_append]

end Represents

/-- The names of the nodes and the ports are unique, and the hash maps contain them. -/
structure GraphIndex.Valid (i : GraphIndex Typ) : Prop where
  nodes : i.nodes.Valid
  connections : i.connections.Valid
  fromInput : Represents (·.input) (i.fromInput[·]?) i.graph.connections
  inputOwners : Represents (·.1) (i.inputOwners[·]?) (portOwners (·.input) i.graph.modules.toList)
  outputOwners : Represents (·.1) (i.outputOwners[·]?) (portOwners (·.output) i.graph.modules.toList)

@[simp] theorem GraphIndex.graph_modules {i : GraphIndex Typ} : i.graph.modules.toList = i.nodes.toList := by
  simp [graph]

@[simp] theorem GraphIndex.graph_connections {i : GraphIndex Typ} : i.graph.connections = i.connections.toList := rfl

theorem GraphIndex.Valid.for {i : GraphIndex Typ} (h : i.Valid) : i.lookup.For i.graph where
  size := by
    rw [← AssocList.length_toList, graph_modules]
    exact h.nodes.size
  nodes := by simpa using! KeyedList.elements_eq
  graph := rfl
  node := by simpa using! h.nodes.represents.2
  fromOutput := h.connections.represents.2
  fromInput := h.fromInput.2
  inputOwner := h.inputOwners.2
  outputOwner := h.outputOwners.2

/-- The names of the nodes and the ports are unique. -/
structure ExprHigh.Unique (g : ExprHigh String Typ) : Prop where
  nodes : (g.modules.toList.map (·.1)).Nodup
  outputs : (g.connections.map (·.output)).Nodup
  inputs : (g.connections.map (·.input)).Nodup
  inputOwners : ((portOwners (·.input) g.modules.toList).map (·.1)).Nodup
  outputOwners : ((portOwners (·.output) g.modules.toList).map (·.1)).Nodup

theorem GraphIndex.Valid.unique {i : GraphIndex Typ} (h : i.Valid) : i.graph.Unique :=
  ⟨by simpa using h.nodes.represents.1, h.connections.represents.1, h.fromInput.1, h.inputOwners.1, h.outputOwners.1⟩

theorem ExprHigh.Unique.graph_index {g : ExprHigh String Typ} (h : g.Unique) : g.index.graph = g := by
  simp [GraphIndex.graph, ExprHigh.index, (KeyedList.Valid.ofList h.nodes).2, (KeyedList.Valid.ofList h.outputs).2]

theorem ExprHigh.Unique.valid {g : ExprHigh String Typ} (h : g.Unique) : g.index.Valid where
  nodes := (KeyedList.Valid.ofList h.nodes).1
  connections := (KeyedList.Valid.ofList h.outputs).1
  fromInput := h.graph_index.symm ▸ .indexBy h.inputs
  inputOwners := h.graph_index.symm ▸ .indexBy h.inputOwners
  outputOwners := h.graph_index.symm ▸ .indexBy h.outputOwners

/-- No element of the graph is missing in the hash maps, because another one has the same key. -/
abbrev GraphIndex.Complete (i : GraphIndex Typ) (g : ExprHigh String Typ) : Prop :=
  i.nodes.map.size = g.modules.toList.length ∧ i.connections.map.size = g.connections.length ∧
    i.fromInput.size = g.connections.length ∧ i.inputOwners.size = (portOwners (·.input) g.modules.toList).length ∧
    i.outputOwners.size = (portOwners (·.output) g.modules.toList).length

theorem GraphIndex.Complete.unique {g : ExprHigh String Typ} (h : g.index.Complete g) : g.Unique :=
  ⟨KeyedList.nodup_of_size_ofList h.1, KeyedList.nodup_of_size_ofList h.2.1, List.nodup_of_size_indexBy h.2.2.1,
    List.nodup_of_size_indexBy h.2.2.2.1, List.nodup_of_size_indexBy h.2.2.2.2⟩

theorem ExprHigh.Unique.complete {g : ExprHigh String Typ} (h : g.Unique) : g.index.Complete g := by
  simp [GraphIndex.Complete, ExprHigh.index, (KeyedList.Valid.ofList h.nodes).1.size, (KeyedList.Valid.ofList h.nodes).2,
    (KeyedList.Valid.ofList h.outputs).1.size, (KeyedList.Valid.ofList h.outputs).2, List.size_indexBy h.inputs,
    List.size_indexBy h.inputOwners, List.size_indexBy h.outputOwners]

/-- An index together with the graph that it stands for, which is computed at most once, and only if it is needed. -/
structure CachedIndex (Typ : Type _) where
  index : GraphIndex Typ
  valid : index.Valid
  graph : Thunk (ExprHigh String Typ) := .mk fun _ => index.graph
  graph_eq : graph.get = index.graph := by rfl

def CachedIndex.lookup (i : CachedIndex Typ) : GraphLookup String Typ := { i.index.lookup with graph := fun _ => i.graph.get }

theorem CachedIndex.for (i : CachedIndex Typ) : i.lookup.For i.index.graph :=
  { i.valid.for with graph := i.graph_eq }

/--
The index of a graph, which rewrites update instead of computing it again.  It can only be observed through the graph that
it stands for, so that two indexed graphs are equal if their graphs are equal.
-/
def IndexedGraph (Typ : Type _) := Quot fun i j : CachedIndex Typ => i.index.graph = j.index.graph

namespace IndexedGraph

def mk (i : CachedIndex Typ) : IndexedGraph Typ := Quot.mk _ i

/-- This walks over all nodes and connections of the graph when it is used for the first time. -/
def graph : IndexedGraph Typ → ExprHigh String Typ :=
  Quot.lift (fun i => i.graph.get) fun i j h => i.graph_eq.trans (h.trans j.graph_eq.symm)

@[simp] theorem graph_mk {i : CachedIndex Typ} : (mk i).graph = i.index.graph := i.graph_eq

def lookup : IndexedGraph Typ → GraphLookup String Typ :=
  Quot.lift CachedIndex.lookup fun i j h => i.for.unique (h ▸ j.for)

theorem graph_inj : Function.Injective (graph (Typ := Typ)) := by
  rintro ⟨i⟩ ⟨j⟩ h
  exact Quot.sound (i.graph_eq.symm.trans (h.trans j.graph_eq))

/-- Compute the index of a graph.  It only exists if the names of the nodes and the ports are unique. -/
def of (graph : ExprHigh String Typ) : Option (IndexedGraph Typ) :=
  let index := graph.index
  if h : index.Complete graph then some (mk ⟨index, h.unique.valid, .pure graph, h.unique.graph_index.symm⟩) else none

theorem graph_of {g : ExprHigh String Typ} {g'} (h : of g = some g') : g'.graph = g := by
  simp only [of] at h
  split at h <;> cases h
  rfl

/-- The names and ports are unique, because there is an index. -/
theorem unique (g : IndexedGraph Typ) : g.graph.Unique := by
  obtain ⟨i⟩ := g
  exact (graph_mk (i := i)) ▸ i.valid.unique

theorem lookup_for (g : IndexedGraph Typ) : g.lookup.For g.graph := by
  obtain ⟨i⟩ := g
  exact (graph_mk (i := i)) ▸ i.for

@[simp] theorem of_graph (g : IndexedGraph Typ) : of g.graph = some g := by
  have h : of g.graph = some (mk ⟨_, g.unique.valid, .pure g.graph, g.unique.graph_index.symm⟩) := dite_eq_left g.unique.complete
  exact h.trans (congrArg some (graph_inj rfl))

end IndexedGraph

end Graphiti
