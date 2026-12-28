/-
Copyright (c) 2026 VCA Lab, EPFL.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Graph.ExprHighElaborator

@[expose] public section

namespace Graphiti

instance {Ident} [ToString Ident] : Lean.ToJson (Connection Ident) where
  toJson e :=
    Lean.Json.mkObj [("output", Lean.toJson e.output), ("input", Lean.toJson e.input)]

instance {Ident} [FromString Ident] : Lean.FromJson (Connection Ident) where
  fromJson? e := do
    let out ← e.getObjVal? "output" >>= Lean.fromJson?
    let inp ← e.getObjVal? "input" >>= Lean.fromJson?
    return Connection.mk out inp

instance {Ident Typ} [Key Ident] [ToString Ident] [Lean.ToJson Typ] : Lean.ToJson (Graphiti.ExprHigh Ident Typ) where
  toJson e :=
    Lean.Json.mkObj [("nodes", Lean.Json.mkObj <| e.modules.map fun (k, v) => (toString k, Lean.toJson v)), ("edges", Lean.toJson e.connections)]

instance {Ident Typ} [Key Ident] [FromString Ident] [Lean.FromJson Typ] : Lean.FromJson (Graphiti.ExprHigh Ident Typ) where
  fromJson? e := do
    let nodes ← (← e.getObjVal? "nodes").getObj?
    let modules ← nodes.foldlM (fun l k v => return (← FromString.fromString? k, ← Lean.fromJson? v) :: l) []
    let connections ← e.getObjVal? "edges" >>= Lean.fromJson?
    return ExprHigh.mk modules connections

/--
We parse the graph from a json object.  One thing we want to do is normalise the identifiers of each object already, we
then save the mappings separately.
-/
abbrev parseGraph {α} [Lean.FromJson α] (js : String) : Except String (ExprHigh String α × Std.HashMap String String) := do
  ExprHigh.hash_portmappings <$> (Lean.Json.parse js >>= Lean.fromJson?)

abbrev printGraph {α} [Lean.ToJson α] [DecidableEq α] (graph : ExprHigh String α) (renameList : Std.HashMap String String := ∅) (normalisePortNames : Bool := true) : String :=
  let graph := graph |>.renameModules renameList
  let graph := if normalisePortNames then graph.normaliseNames_fast |>.getD graph else graph
  graph |> Lean.toJson |> Lean.Json.pretty

end Graphiti
