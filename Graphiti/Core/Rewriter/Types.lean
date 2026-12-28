/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean.Data.Json

public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Graph.Splice
public import Graphiti.Core.Graph.WellTyped

/-!
# Core rewriter data types and monadic result helpers

Defines `RewriteError`, `Node`, `RuntimeEntry`, `RewriteState`, `RewriteResult`, `Pattern`, `Rewrite`, `Abstraction`,
`Concretisation`, and small state/error helpers shared across the rewriting engine and matcher.
-/

@[expose] public section

namespace Graphiti

variable (Ident : Type _) [Key Ident] (Typ : Type _)

inductive RewriteError where
| error (s : String)
| done
deriving Repr, Inhabited, DecidableEq

instance : ToString RewriteError where
  toString
  | .error s => s!"error: {s}"
  | .done => s!"done"

inductive EntryType where
| rewrite
| abstraction
| concretisation
| debug
| marker (s : String)
deriving Repr, Inhabited, DecidableEq

def EntryType.startMarker? (entry : EntryType) : Bool := entry == .marker "rev-start"

def EntryType.stopMarker? (entry : EntryType) : Bool := entry == .marker "rev-stop"

structure Node where
  name : Ident
  ports : PortMapping Ident
  type : Typ
deriving Repr, Inhabited, DecidableEq

instance {Ident} [Key Ident] [ToString Ident] [Lean.ToJson Ident] [Lean.ToJson Typ] : Lean.ToJson (Node Ident Typ) where
  toJson a :=
    Lean.Json.mkObj [("name", Lean.toJson a.name), ("ports", Lean.toJson a.ports), ("type", Lean.toJson a.type)]

def Node.ofTuple {Ident Typ} [Key Ident] (x : Ident × PortMapping Ident × Typ) : Node Ident Typ :=
  ⟨x.1, x.2.1, x.2.2⟩

def Node.ofGraph {Ident Typ} [Key Ident] [BEq Ident] (g : ExprHigh Ident Typ) (i : Ident) : Option (Node Ident Typ) :=
  Node.ofTuple <$> g.modules.find? (·.1 == i)

def Node.ofGraphList {Ident Typ} [Key Ident] [BEq Ident] (g : ExprHigh Ident Typ) (i : List Ident) : List (Node Ident Typ) :=
  Node.ofGraph g <$> i |>.reduceOption

def _root_.List.toVec {α} (l : List α) n : Option (Vector α n) :=
  if h : l.toArray.size = n then
    .some (Vector.mk l.toArray h)
  else
    .none

def Node.ofGraphVector {Ident Typ n} [Key Ident] [BEq Ident] (g : ExprHigh Ident Typ) (i : List Ident) : Option (Vector (Node Ident Typ) n) :=
  Node.ofGraph g <$> i |>.reduceOption |>.toVec n

structure RuntimeEntry where
  type : EntryType
  input_graph : ExprHigh Ident Typ
  output_graph : ExprHigh Ident Typ
  matched_subgraph : List Ident
  matched_subgraph_types : List Typ
  /-- The new names of the matched nodes, in the order of the pattern. -/
  renamed_input_nodes : List (Ident × Option Ident)
  new_output_nodes : List Ident
  fresh_types : Typ
  debug : Option String := .none
  name : Option String := .none
  deriving Repr, Inhabited, DecidableEq

variable {Ident}
variable {Typ}
variable [Inhabited Ident]
variable [Inhabited Typ]

def RuntimeEntry.marker  (s : String) : RuntimeEntry Ident Typ :=
  {(default : RuntimeEntry Ident Typ) with type := .marker s}

def RuntimeEntry.debugEntry (s : String) : RuntimeEntry Ident Typ :=
  {(default : RuntimeEntry Ident Typ) with type := .debug, debug := .some s }

def RuntimeEntry.startMarker? (entry : RuntimeEntry Ident Typ) : Bool := entry.type.startMarker?

def RuntimeEntry.stopMarker? (entry : RuntimeEntry Ident Typ) : Bool := entry.type.stopMarker?

instance [Repr Ident] [Repr Typ] [Lean.ToJson Ident] [Lean.ToJson Typ] [ToString Ident] : Lean.ToJson (RuntimeEntry Ident Typ) where
  toJson r :=
    Lean.Json.mkObj
      [ ("type", Lean.Format.pretty (width := 10000) <| repr r.type)
      , ("name", Lean.toJson r.name)
      , ("input_graph", Lean.Format.pretty (width := 10000) <| repr <| r.input_graph)
      , ("output_graph", Lean.Format.pretty (width := 10000) <| repr <| r.output_graph)
      , ("matched_subgraph", Lean.toJson r.matched_subgraph)
      , ("matched_subgraph_types", Lean.toJson r.matched_subgraph_types)
      , ("renamed_input_nodes", Lean.Json.mkObj <| r.renamed_input_nodes.map (λ a => (toString a.1, Lean.toJson a.2)))
      , ("new_output_nodes", Lean.toJson r.new_output_nodes)
      , ("fresh_types", Lean.toJson r.fresh_types)
      , ("debug", Lean.toJson r.debug)
      ]

variable (Ident Typ) in
@[simp] abbrev RuntimeTrace := Array (RuntimeEntry Ident Typ)

variable (Ident Typ) in
structure RewriteState where
  runtime_trace : RuntimeTrace Ident Typ
  fresh_prefix : Nat
  fresh_type : Typ
  /-- Store the graphs in the log.  A log with the graphs before and after every rewrite needs a lot of memory. -/
  log_graphs : Bool := true
deriving Repr, Inhabited, DecidableEq

variable (Ident Typ) in
abbrev RewriteResult := EStateM RewriteError (RewriteState Ident Typ)
variable (Ident Typ) in
abbrev RewriteResult' (T : (Ident : Type _) → [Key Ident] → Type _ → Type _) := EStateM RewriteError (RewriteState Ident Typ) (T Ident Typ)
abbrev RewriteResultSL := Except RewriteError

def RewriteResultSL.runWithState {α} (r : RewriteResultSL α) : RewriteResult Ident Typ α :=
  match r with
  | .ok res => fun st => .ok res st
  | .error err => fun st => .error err st

def resToOption {α β γ} (res : EStateM.Result α β γ) : Option γ :=
  match res with
  | .ok s _ => .some s
  | _ => .none

section Rewrite

variable (Ident Typ)
variable [DecidableEq Ident]
variable [DecidableEq Typ]

@[simp] abbrev Pattern (n) := ExprHigh Ident Typ → RewriteResultSL (List Ident × Vector Typ n)

structure Abstraction where
  pattern : Pattern Ident Typ 0
  typ : Typ

structure Concretisation where
  expr : ExprLow Ident Typ
  typ : Typ
deriving Repr, Inhabited, DecidableEq

structure DefiniteRewrite where
  input_expr : ExprLow Ident Typ
  output_expr : ExprLow Ident Typ
deriving Repr, Inhabited, DecidableEq

structure Rewrite where
  params : Nat
  pattern : Pattern Ident Typ params
  /-- The pattern for a graph that is only accessed with functions to look up its nodes, which may be faster than `pattern`. -/
  search : GraphLookup Ident Typ → RewriteResultSL (List Ident × Vector Typ params) := fun l => pattern (l.graph ())
  search_eq : ∀ l g, l.For g → search l = pattern g := by intro _ _ h; cases h.graph; rfl
  rewrite : Vector Typ params → Typ → DefiniteRewrite Ident Typ
  transformedNodes : List (Option (PortMapping Ident)) := []
  addedNodes : List (PortMapping Ident) := []
  fresh_types : Typ → Typ := id
  abstractions : List (Abstraction Ident Typ) := []
  name : Option String := .none

variable {Ident Typ}

/-- Use another pattern for a rewrite. -/
def Rewrite.withPattern (rw : Rewrite Ident Typ) (pattern : Pattern Ident Typ rw.params)
    (search : GraphLookup Ident Typ → RewriteResultSL (List Ident × Vector Typ rw.params) := fun l => pattern (l.graph ()))
    (search_eq : ∀ l g, l.For g → search l = pattern g := by intro _ _ h; cases h.graph; rfl) : Rewrite Ident Typ :=
  { rw with pattern, search, search_eq }

variable [Inhabited Ident]
variable [Inhabited Typ]

def liftError {α σ} : Except String α → EStateM RewriteError σ α
| .ok o => pure o
| .error s => throw (.error s)

end Rewrite

def errorIfDone {α σ} (s : String) (rw : EStateM RewriteError σ α) : EStateM RewriteError σ α :=
  try rw catch
  | .done => throw <| .error s
  | .error s' => throw <| .error s'

def addRuntimeEntry (rinfo : RuntimeEntry Ident Typ) : RewriteResult Ident Typ Unit := do
  let l ← EStateM.get
  EStateM.set <| { l with runtime_trace := l.runtime_trace.push rinfo }

def addRuntimeMarker (s : String) : RewriteResult Ident Typ Unit := do
  let l ← EStateM.get
  EStateM.set <| { l with runtime_trace := l.runtime_trace.push (RuntimeEntry.marker s) }

def updFreshPrefix : RewriteResult Ident Typ Unit := do
  let l ← EStateM.get
  EStateM.set { l with fresh_prefix := l.fresh_prefix + 1 }

/-- The error is only computed if the check fails. -/
@[macro_inline] def EStateM.guard {ε σ} (e : ε) (b : Bool) : EStateM ε σ Unit :=
  if b then pure () else EStateM.throw e

/-- The error is only computed if the check fails. -/
@[macro_inline] def Except.guard {ε} (e : ε) (b : Bool) : Except ε Unit :=
  if b then .ok () else .error e

end Graphiti
