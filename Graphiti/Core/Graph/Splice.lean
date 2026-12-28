/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Std.Data.HashSet
public import Batteries.Data.List.Perm
public import Mathlib.Data.List.Nodup

public import Graphiti.Core.Graph.Index

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

/-! # Replacing a subgraph without reordering the rest of the graph -/

/-- A set of elements.  Only a set with many elements is hashed. -/
structure SmallSet (α : Type _) [BEq α] [Hashable α] where
  list : List α
  hashed : Option (Std.HashSet α)

namespace SmallSet

variable {α : Type _} [BEq α] [Hashable α]

def of (list : List α) : SmallSet α := ⟨list, if list.length ≤ 8 then none else some (.ofList list)⟩

@[inline] def contains (s : SmallSet α) (x : α) : Bool :=
  match s.hashed with
  | none => s.list.contains x
  | some h => h.contains x

@[simp] theorem contains_of [LawfulBEq α] {l : List α} {x} : (of l).contains x = l.contains x := by
  simp only [contains, of]; split <;> split at * <;> simp_all; subst_vars; simp

end SmallSet

namespace ExprHigh

variable {Ident Typ : Type _}

/-- The product of the nodes of a graph, which does not exist if there are none. -/
def nodes (l : List (Entry Ident Typ)) : Option (ExprLow Ident Typ) := l.foldr generate_product none

/-- The input ports of the nodes. -/
def inputs (l : List (Entry Ident Typ)) : List (InternalPort Ident) := l.flatMap (·.2.1.input.valsList)

/-- The output ports of the nodes. -/
def outputs (l : List (Entry Ident Typ)) : List (InternalPort Ident) := l.flatMap (·.2.1.output.valsList)

/-- The graph without the nodes and connections of `old`. -/
def without (g old : ExprHigh String Typ) : ExprHigh String Typ where
  modules := (g.modules.toList.filter fun x => !(old.modules.toList.map (·.1)).contains x.1).toAssocList
  connections := g.connections.filter fun c => !(old.connections.map (·.output)).contains c.output

/-- Add the nodes and connections of `new` to a graph and reverse the list of nodes. -/
def splice (rest new : ExprHigh String Typ) : ExprHigh String Typ where
  modules := (rest.modules.toList ++ new.modules.toList).reverse.toAssocList
  connections := rest.connections ++ new.connections

end ExprHigh

variable {Typ : Type _}

/--
The nodes `sub` with the connections between them, which are found without walking over the graph.  The nodes are in the
same order as in `sub`, and the connections in the order of the outputs of these nodes.
-/
def GraphLookup.extract (l : GraphLookup String Typ) (sub : List String) : Option (ExprHigh String Typ) := do
  let old ← sub.mapM l.node
  let inputs := SmallSet.of (ExprHigh.inputs old)
  let connections := (ExprHigh.outputs old).filterMap fun p => (l.fromOutput p).filter (inputs.contains ·.input)
  return ⟨old.toAssocList, connections⟩

namespace GraphLookup

/-- The port does not belong to a node outside of the subgraph. -/
def freeIn (owner : InternalPort String → Option (PortOwner String)) (sub : List String) (p : InternalPort String) : Bool :=
  match owner p with
  | some owner => sub.contains owner.2.1
  | none => true

/-- The connection does not have an endpoint outside of the subgraph. -/
def freeConnection (l : GraphLookup String Typ) (sub : List String) (c : Connection String) : Bool :=
  freeIn l.outputOwner sub c.output && freeIn l.inputOwner sub c.input

/-- The nodes and connections of `new` are different from each other and from those outside of the subgraph `old`. -/
def fresh (l : GraphLookup String Typ) (sub : List String) (old new : ExprHigh String Typ) : Bool :=
  let unused (find : InternalPort String → Option (Connection String)) (p : InternalPort String) :=
    match find p with
    | some c => old.connections.contains c
    | none => true
  let distinct (owners : List (PortOwner String)) := (owners.indexBy (·.1)).size == owners.length
  let inputs := portOwners (·.input) new.modules.toList
  let outputs := portOwners (·.output) new.modules.toList
  sub.Nodup && new.modules.toList.all (fun x => sub.contains x.1 || (l.node x.1).isNone)
    && (new.modules.toList.map (·.1)).Nodup
    && distinct inputs && distinct outputs
    && inputs.all (freeIn l.inputOwner sub ·.1) && outputs.all (freeIn l.outputOwner sub ·.1)
    && new.connections.all (fun c => unused l.fromOutput c.output && unused l.fromInput c.input && l.freeConnection sub c)
    && (new.connections.map (·.output)).Nodup && (new.connections.map (·.input)).Nodup

end GraphLookup

/-! ## Correctness -/

theorem _root_.List.Perm.portOwners {l l' : List (ExprHigh.Entry String Typ)} (h : l.Perm l') {ports} :
    (portOwners ports l).Perm (Graphiti.portOwners ports l') := h.flatMap_right _

theorem portOwners_append {ports} {l l' : List (ExprHigh.Entry String Typ)} :
    portOwners ports (l ++ l') = portOwners ports l ++ portOwners ports l' := List.flatMap_append

theorem map_portOwners {ports} {l : List (ExprHigh.Entry String Typ)} :
    (portOwners ports l).map (·.1) = l.flatMap fun x => (ports x.2.1).valsList := by
  simp [portOwners, List.map_flatMap, AssocList.valsList, Function.comp_def]

theorem mapM_find_spec {α κ} [BEq κ] [LawfulBEq κ] {key : α → κ} {l old : List α} {sub : List κ} {find : κ → Option α}
    (hf : ∀ k x, find k = some x → x ∈ l ∧ key x = k) (h : sub.mapM find = some old) :
    old.map key = sub ∧ ∀ x ∈ old, x ∈ l := by
  induction sub generalizing old <;> simp_all [List.mapM_cons, Option.bind_eq_some_iff] <;> grind

/-- A list consists of some of its elements and of the elements with other keys. -/
theorem _root_.List.perm_append_filter_key {α κ} [BEq κ] [LawfulBEq κ] {key : α → κ} {l old : List α} (hl : (l.map key).Nodup)
    (ho : (old.map key).Nodup) (h : ∀ x ∈ old, x ∈ l) : l.Perm (old ++ l.filter fun x => !(old.map key).contains (key x)) := by
  have := List.inj_on_of_nodup_map hl
  rw [List.perm_ext_iff_of_nodup hl.of_map]
  · grind
  · rw [List.nodup_append']
    refine ⟨ho.of_map, hl.of_map.filter _, ?_⟩
    simp only [List.Disjoint]; grind

/-- `old` consists of the nodes `sub` of `g` and of the connections between them. -/
structure ExprHigh.Extracted (g : ExprHigh String Typ) (sub : List String) (old : ExprHigh String Typ) : Prop where
  names : old.modules.toList.map (·.1) = sub
  modules : ∀ x ∈ old.modules.toList, x ∈ g.modules.toList
  connections c : c ∈ old.connections ↔ c ∈ g.connections ∧ c.output ∈ outputs old.modules.toList ∧ c.input ∈ inputs old.modules.toList
  nodup : (outputs old.modules.toList).Nodup → (old.connections.map (·.output)).Nodup

theorem GraphLookup.For.extracted {l : GraphLookup String Typ} {g sub old} (h : l.For g) (hx : l.extract sub = some old) :
    g.Extracted sub old := by
  simp only [extract, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hx
  obtain ⟨nodes, hn, rfl⟩ := hx
  obtain ⟨hk, hm⟩ := mapM_find_spec (fun k x => (h.node k x).mp) hn
  refine ⟨by simpa using hk, by simpa using hm, fun c => ?_, fun ho => ?_⟩
  · simp only [List.mem_filterMap, Option.filter_eq_some_iff, h.fromOutput, SmallSet.contains_of,
      List.contains_iff_mem, List.toList_toAssocList]
    grind
  · refine ho.sublist ?_
    simp only [List.toList_toAssocList]
    generalize ExprHigh.inputs nodes = inputs
    induction ExprHigh.outputs nodes with
    | nil => simp
    | cons p ps ih =>
      have := h.fromOutput p
      cases hc : (l.fromOutput p).filter ((SmallSet.of inputs).contains ·.input) <;> grind [Option.filter_eq_some_iff]

namespace ExprHigh.Extracted

variable {g old : ExprHigh String Typ} {sub}

theorem perm_modules (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) :
    g.modules.toList.Perm (old.modules.toList ++ (g.without old).modules.toList) := by
  simpa [without] using List.perm_append_filter_key hg.nodes (h.names ▸ hs) h.modules

theorem nodup_connections (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) :
    (old.connections.map (·.output)).Nodup := by
  have := ((h.perm_modules hg hs).portOwners.map _).nodup_iff.mp hg.outputOwners
  simp only [map_portOwners, List.flatMap_append, List.nodup_append'] at this
  exact h.nodup this.1

theorem perm_connections (h : g.Extracted sub old) (hg : g.Unique) (hs : sub.Nodup) :
    g.connections.Perm (old.connections ++ (g.without old).connections) :=
  List.perm_append_filter_key hg.outputs (h.nodup_connections hg hs) fun c hc => ((h.connections c).mp hc).1

/-- The nodes of the graph with the names `sub` are those of `old`. -/
theorem mem_modules (h : g.Extracted sub old) (hg : g.Unique) : ∀ x ∈ g.modules.toList, x.1 ∈ sub → x ∈ old.modules.toList := by
  intro x hx hs
  obtain ⟨y, hy, hy'⟩ := List.mem_map.mp (h.names ▸ hs)
  have := hg.nodes
  grind [List.inj_on_of_nodup_map, h.modules y hy]

end ExprHigh.Extracted

theorem GraphLookup.freeIn_spec {ports} {owner : InternalPort String → Option (PortOwner String)} {sub p}
    {l old rest : List (ExprHigh.Entry String Typ)} (h : Represents (·.1) owner (portOwners ports l)) (hp : l.Perm (old ++ rest))
    (hs : ∀ y ∈ l, y.1 ∈ sub → y ∈ old) (hf : freeIn owner sub p) : p ∉ (portOwners ports rest).map (·.1) := by
  have h' := h.perm (l' := portOwners ports old ++ portOwners ports rest) (by simpa [portOwners_append] using hp.portOwners)
  refine h'.not_mem_rest fun x hx => ?_
  have := (h.2 _ _).mp hx
  simp only [freeIn, hx, portOwners, List.mem_flatMap, List.contains_eq_mem, decide_eq_true_eq] at *
  grind

/-- What `GraphLookup.fresh` checks. -/
structure GraphLookup.Fresh (l : GraphLookup String Typ) (sub : List String) (old new : ExprHigh String Typ) : Prop where
  sub_nodup : sub.Nodup
  nodes : ∀ x ∈ new.modules.toList, x.1 ∈ sub ∨ l.node x.1 = none
  nodup : (new.modules.toList.map (·.1)).Nodup
  inputs_nodup : ((portOwners (·.input) new.modules.toList).map (·.1)).Nodup
  outputs_nodup : ((portOwners (·.output) new.modules.toList).map (·.1)).Nodup
  inputs : ∀ x ∈ portOwners (·.input) new.modules.toList, freeIn l.inputOwner sub x.1
  outputs : ∀ x ∈ portOwners (·.output) new.modules.toList, freeIn l.outputOwner sub x.1
  fromOutput : ∀ c ∈ new.connections, ∀ c', l.fromOutput c.output = some c' → c' ∈ old.connections
  fromInput : ∀ c ∈ new.connections, ∀ c', l.fromInput c.input = some c' → c' ∈ old.connections
  connections : ∀ c ∈ new.connections, l.freeConnection sub c
  connections_nodup : (new.connections.map (·.output)).Nodup ∧ (new.connections.map (·.input)).Nodup

theorem GraphLookup.fresh_spec {l : GraphLookup String Typ} {sub old new} (h : l.fresh sub old new) : l.Fresh sub old new := by
  simp only [fresh, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩, h₅⟩, h₆⟩, h₇⟩, h₈⟩, h₉⟩, h₁₀⟩ := h
  exact ⟨h₁, by simpa using h₂, h₃, List.nodup_of_size_indexBy h₄, List.nodup_of_size_indexBy h₅, h₆, h₇, by grind, by grind,
    by grind, h₉, h₁₀⟩

/-- Replace the nodes and connections `old` by `new`. -/
def GraphIndex.splice (i : GraphIndex Typ) (old new : ExprHigh String Typ) : GraphIndex Typ :=
  let ⟨nodes, connections, fromInput, inputOwners, outputOwners⟩ := i
  { nodes := nodes.reverse.replace old.modules.toList new.modules.toList
    connections := (connections.reverse.replace old.connections new.connections).reverse
    fromInput := replaceBy (·.input) fromInput old.connections new.connections
    inputOwners := replaceBy (·.1) inputOwners (portOwners (·.input) old.modules.toList) (portOwners (·.input) new.modules.toList)
    outputOwners :=
      replaceBy (·.1) outputOwners (portOwners (·.output) old.modules.toList) (portOwners (·.output) new.modules.toList) }

theorem GraphIndex.Valid.splice {i : GraphIndex Typ} {sub old new} (h : i.Valid) (hx : i.lookup.extract sub = some old)
    (hf : i.lookup.Fresh sub old new) :
    (i.splice old new).Valid ∧ (i.splice old new).graph = (i.graph.without old).splice new := by
  have hx := h.for.extracted hx
  have hp := hx.perm_modules h.unique hf.sub_nodup
  have hc := hx.perm_connections h.unique hf.sub_nodup
  have hs := hx.mem_modules h.unique
  have hn : Represents (·.1) i.lookup.node i.graph.modules.toList := by simpa using! h.nodes.represents
  have hn : ∀ y ∈ new.modules.toList, y.1 ∉ (i.graph.without old).modules.toList.map (·.1) := fun y hy =>
    (hn.perm hp).not_mem_rest fun z hz => by grind [hf.nodes y hy, hn.2 y.1 z]
  have ho : ∀ c ∈ new.connections, c.output ∉ (i.graph.without old).connections.map (·.output) := fun c hc' =>
    (h.connections.represents.perm hc).not_mem_rest (hf.fromOutput c hc')
  have hn := h.nodes.reverse.replace (old := old.modules.toList) hf.nodup (by simpa [ExprHigh.without] using hn)
  have ho := h.connections.reverse.replace (old := old.connections) hf.connections_nodup.1 (by simpa [ExprHigh.without] using ho)
  have hg : (i.splice old new).graph = (i.graph.without old).splice new := by
    simp [graph, GraphIndex.splice, hn.2, ho.2, ExprHigh.splice, ExprHigh.without]
  have hpo {ports} : (portOwners ports i.graph.modules.toList).Perm
      (portOwners ports old.modules.toList ++ portOwners ports (i.graph.without old).modules.toList) := by
    simpa [portOwners_append] using hp.portOwners
  have hpn {ports} : ((portOwners ports new.modules.toList).reverse ++
      portOwners ports (i.graph.without old).modules.toList).Perm
      (portOwners ports ((i.graph.without old).splice new).modules.toList) := by
    simp only [ExprHigh.splice, List.toList_toAssocList]
    refine ((List.reverse_perm _).append_right _).trans ?_
    rw [← portOwners_append]
    exact (List.perm_append_comm.trans (List.reverse_perm _).symm).portOwners
  have hcn : (new.connections.reverse ++ (i.graph.without old).connections).Perm
      ((i.graph.without old).splice new).connections :=
    ((List.reverse_perm _).append_right _).trans List.perm_append_comm
  refine ⟨⟨hn.1, ho.1.reverse, hg ▸ ?_, hg ▸ ?_, hg ▸ ?_⟩, hg⟩
  · exact ((h.fromInput.perm hc).replaceBy hf.connections_nodup.2 fun c hc' =>
      (h.fromInput.perm hc).not_mem_rest (hf.fromInput c hc')).perm hcn
  · exact ((h.inputOwners.perm hpo).replaceBy hf.inputs_nodup fun y hy =>
      GraphLookup.freeIn_spec h.inputOwners hp hs (hf.inputs y hy)).perm hpn
  · exact ((h.outputOwners.perm hpo).replaceBy hf.outputs_nodup fun y hy =>
      GraphLookup.freeIn_spec h.outputOwners hp hs (hf.outputs y hy)).perm hpn

namespace IndexedGraph

/-- Version of `splice` for an index.  The cached graph refers to the index, so we destructure `i` to release the `Thunk`
before updating the index in place. -/
def spliceIndex (sub : List String) (new : ExprHigh String Typ) (i : CachedIndex Typ) : Option (IndexedGraph Typ) :=
  let ⟨index, valid, _, _⟩ := i
  match h : index.lookup.extract sub with
  | some old =>
    if h' : index.lookup.fresh sub old new then
      some (mk { index := index.splice old new, valid := (valid.splice h (GraphLookup.fresh_spec h')).1 })
    else none
  | none => none

theorem map_graph_spliceIndex {sub} {new : ExprHigh String Typ} {i} : (spliceIndex sub new i).map graph =
    (i.index.lookup.extract sub).bind fun old =>
      if i.index.lookup.fresh sub old new then some ((i.index.graph.without old).splice new) else none := by
  obtain ⟨index, valid, _, _⟩ := i
  dsimp only [spliceIndex]
  split
  · rename_i h
    split
    · rename_i h'
      simp [h, h', (valid.splice h (GraphLookup.fresh_spec h')).2]
    · simp_all
  · simp_all

/-- Replace the nodes `sub` by the nodes `new`, whose names and ports are not used by the rest of the graph. -/
def splice (g : IndexedGraph Typ) (sub : List String) (new : ExprHigh String Typ) : Option (IndexedGraph Typ) :=
  Quot.lift (spliceIndex sub new) (fun i j h => Option.map_injective graph_inj <| by
    simp only [map_graph_spliceIndex, i.valid.for.unique (h ▸ j.valid.for), h]) g

/-- The graph that `splice` returns. -/
theorem splice_eq_some {g g' : IndexedGraph Typ} {sub new} (h : g.splice sub new = some g') :
    ∃ old, g.lookup.extract sub = some old ∧ g.lookup.Fresh sub old new ∧ g'.graph = (g.graph.without old).splice new := by
  obtain ⟨i⟩ := g
  have hg := map_graph_spliceIndex (sub := sub) (new := new) (i := i)
  rw [show spliceIndex sub new i = some g' from h, Option.map_some, eq_comm, Option.bind_eq_some_iff] at hg
  obtain ⟨old, hx, hg⟩ := hg
  split at hg <;> simp only [Option.some.injEq, reduceCtorEq] at hg
  rename_i hf
  rw [i.valid.for.unique i.for] at hx hf
  exact ⟨old, hx, GraphLookup.fresh_spec hf, hg.symm.trans (by rw [← i.graph_eq]; rfl)⟩

end IndexedGraph

/-- The pattern is the subgraph `old`, up to the order of its connections. -/
def ExprHigh.isPattern [DecidableEq Typ] (old pat : ExprHigh String Typ) : Bool :=
  pat.connections.isPerm old.connections &&
    match nodes old.modules.toList, nodes pat.modules.toList with
    | some e, some e' => e.check_eq e'
    | _, _ => false

end Graphiti
