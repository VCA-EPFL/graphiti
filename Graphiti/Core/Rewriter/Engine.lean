/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Types

/-!
# Rewriting engine, undo/reverse rewriting, loops, and graph navigation

Executes `Rewrite`, `Abstraction`, and `Concretisation` on `IndexedGraph` / `ExprHigh`, provides rewrite loops
(`rewrite_loop`, `rewrite_fix`, `withUndo`, `reverse_rewrite`), and basic `Pattern` / traversal combinators.
-/

@[expose] public section

namespace Graphiti

variable {Ident : Type _} [Key Ident] {Typ : Type _}
variable [Inhabited Ident]
variable [Inhabited Typ]

/-- The swaps of ports for a renaming, which `PortMapping.applySwaps` applies to the ports of a node. -/
def _root_.Graphiti.PortMapping.swaps [DecidableEq Ident] (r : PortMapping Ident) : PortMapping Ident :=
  ⟨r.input.swaps, r.output.swaps⟩

def _root_.Graphiti.PortMapping.applySwaps [DecidableEq Ident] (swaps i : PortMapping Ident) : PortMapping Ident :=
  ⟨i.input.map fun _ p => swaps.input.rename p, i.output.map fun _ p => swaps.output.rename p⟩

/-- The log entry of a rewrite that has not replaced anything yet. -/
def Rewrite.initEntry (g : ExprHigh String Typ) (rewrite : Rewrite String Typ) (fresh_type : Typ) : RuntimeEntry String Typ :=
  RuntimeEntry.mk EntryType.debug g default default default default .nil fresh_type .none rewrite.name

/--
Replace the nodes `sub`, which the pattern of the rewrite matched, by the right-hand side of the rewrite.  The result
comes with the log entry of the rewrite; if the rewrite fails, the error comes with an entry that helps to debug it.

The rest of the graph does not change: one pass over its nodes and connections takes out the matched ones, and the index is
only updated for the nodes that are replaced.  The names of the new nodes and of their internal ports are fresh.
-/
def Rewrite.replace [DecidableEq Typ] [Repr Typ] (g : IndexedGraph Typ) (rewrite : Rewrite String Typ) (norm : Bool)
    (st : RewriteState String Typ) (sub : List String) (types : Vector Typ rewrite.params)
    : Except (RewriteError × RuntimeEntry String Typ) (IndexedGraph Typ × RuntimeEntry String Typ) := do
  let def_rewrite := rewrite.rewrite types st.fresh_type
  let logged (g : IndexedGraph Typ) := if st.log_graphs then g.graph else ⟨.nil, []⟩
  let entry := rewrite.initEntry (logged g) st.fresh_type
  let fail (msg : String) := (RewriteError.error msg, entry)

  -- Extract the actual subgraph from the input graph using the list of nodes `sub`, and lower it to an `ExprLow`.
  let old ← ofOption' (fail "could not extract graph") <| g.lookup.extract sub
  let e_sub ← ofOption' (fail "could not lower subgraph: graph is empty") <| old.lower

  let entry := { entry with matched_subgraph := sub, matched_subgraph_types := types.toList }
  let fail (debug msg : String) := (RewriteError.error msg, {entry with debug := some debug})

  -- `weak_beq` is an α-equivalence check that returns a mapping to rename one expression into the other.  This mapping
  -- is split into the external mapping and internal mapping.
  let (ext_mapping, int_mapping) ← def_rewrite.input_expr.weak_beq e_sub
    |>.mapError (fail (toString (repr e_sub) ++ "\n\n" ++ toString (repr def_rewrite.input_expr)) ·)
  let comb_mapping := ext_mapping.append int_mapping |>.filterId

  -- We rewrite the output expression external ports to match the external ports of the internal expression it is
  -- replacing.  In addition to that, we also rename the internal ports of the input_expr so that they match the
  -- internal ports of the extracted subgraph.  We apply the same renaming map to the output_expr, which will mainly
  -- just rename the external ports though.
  let e_sub_output' ← ofOption' (fail (toString ext_mapping) "renaming failed: 1")
    <| def_rewrite.output_expr.renamePorts comb_mapping
  let e_sub_input ← ofOption' (fail (toString ext_mapping) "renaming failed: 2")
    <| def_rewrite.input_expr.renamePorts comb_mapping

  -- `norm` is a function that canonicalises the connections of the input expression given a list of connections as the
  -- ordering guide.
  -- We use def_rewrite, because we only want to normalise fresh internal names that are introduced.
  let e_output_norm :=
    if norm then def_rewrite.output_expr.normalisedNamesMap (λ x => s!"rw_{st.fresh_prefix}_" ++ toString x) |>.filterId else ∅
  let fail (msg : String) := fail (toString e_output_norm) msg

  Except.guard (fail "normalisation modifies IO") <| e_sub_output'.ensureIOUnmodified e_output_norm

  let e_sub_output ← ofOption' (fail "could not rename output") <| e_sub_output'.renamePorts e_output_norm

  -- We are now left with `e_sub_output` which contains an expression where the external ports are renamed, and the
  -- internal ports have not been renamed from the original graph.  `e_sub_input` where all signals have been renamed so
  -- that e_sub_input has all the same internal and external wire names.  It is therefore the subgraph `old`, except for
  -- the order of its connections, and `isPattern` checks this.
  let pat ← ofOption' (fail s!"rewrite: the left-hand side is not a graph: {repr e_sub_input}")
    <| e_sub_input.higher_correct_connections λ _ => ""
  let new ← ofOption' (fail s!"could not lift expression to graph: {repr e_sub_output}")
    <| e_sub_output.higher_correct_connections PortMapping.hashPortMapping

  Except.guard (fail s!"rewrite: subexpression not found in the graph: {repr e_sub}\n\n{repr e_sub_input}")
    <| old.isPattern pat

  -- Finally we do the actual replacement.
  let out ← ofOption' (fail s!"rewrite: the nodes or connections are not fresh: {repr e_sub_output}") <| g.splice sub new

  let combSwaps := comb_mapping.swaps
  let normSwaps := e_output_norm.swaps
  let hash (p : PortMapping String) := (normSwaps.applySwaps (combSwaps.applySwaps p)).hashPortMapping
  let renamedNodes := rewrite.transformedNodes.map (·.map hash)
  let addedNodes := rewrite.addedNodes.map hash

  let entry := { entry with
      type := EntryType.rewrite
      output_graph := logged out
      renamed_input_nodes := sub.zip renamedNodes
      new_output_nodes := addedNodes
      debug := (.some (toString renamedNodes ++ "\n\n" ++ toString addedNodes))
    }

  .ok (out, entry)

/--
Perform a rewrite in the graph: match its pattern, and replace the matched nodes by the right-hand side of the rewrite.
The original graph is returned on the right if the pattern does not match.

In the process, the names of the new nodes and connections are generated so that they are guaranteed to be fresh.
-/
def Rewrite.tryRun [DecidableEq Typ] [Repr Typ] (g : IndexedGraph Typ) (rewrite : Rewrite String Typ) (norm : Bool := true)
    : RewriteResult String Typ (IndexedGraph Typ ⊕ IndexedGraph Typ) := fun st =>
  match rewrite.search g.lookup with
  | .error .done => .ok (.inr g) st
  | .error e => .error e st
  | .ok (sub, types) =>
    let fresh_type := rewrite.fresh_types st.fresh_type
    match rewrite.replace g norm st sub types with
    | .ok (out, entry) =>
      .ok (.inl out) { st with runtime_trace := st.runtime_trace.push entry, fresh_prefix := st.fresh_prefix + 1, fresh_type }
    | .error (e, entry) => .error e { st with runtime_trace := st.runtime_trace.push entry, fresh_type }

/-- Index the graph for `Rewrite.tryRun`. -/
def indexGraph (g : ExprHigh String Typ) : RewriteResult String Typ (IndexedGraph Typ) :=
  ofOption (.error "the names of the nodes or the ports of the graph are not unique") (IndexedGraph.of g)

/--
Perform a single rewrite in a graph that is not indexed, see `Rewrite.tryRun`.  The result is `done` if the pattern does
not match.
-/
@[drunfold] def Rewrite.run' [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrite : Rewrite String Typ) (norm : Bool := true)
  : RewriteResult' String Typ ExprHigh := do
  match ← rewrite.tryRun (← indexGraph g) norm with
  | .inl g' => return g'.graph
  | .inr _ => throw .done

def generateRenaming [DecidableEq Ident] [Append Ident] (l : List (PortMapping Ident)) (e : ExprLow Ident Typ)
    : Option (PortMapping Ident) :=
  (l.zip e.getPortMaps)
  |>.mapM (Function.uncurry PortMapping.generateRenamingPortMapping)
  |>.map PortMapping.combinePortMapping

/--
Generate a reverse rewrite from a definite rewrite and its `RuntimeEntry`.
Note: requires `RewriteState.log_graphs = true` during the forward pass so `rinfo.input_graph` and `rinfo.output_graph`
are populated.
-/
def reverse_rewrite' [DecidableEq Ident] [Append Ident] [Repr Ident] [Repr Typ]
    (def_rewrite : DefiniteRewrite Ident Typ) (rinfo : RuntimeEntry Ident Typ)
    : RewriteResult' Ident Typ Rewrite := do

  -- First we get the list of PortMappings associated with the lhs in their original (unrenamed) form.
  let lhsNodes ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rinfo.matched_subgraph.mapM (λ x => rinfo.input_graph.modules.lookup x |>.map Prod.fst)

  -- Next we get the list of PortMappings for the rhs in their original form.
  let rhsNodes_renamed' := rinfo.renamed_input_nodes.flatMap (λ (x, y) => y.toList)
  let rhsNodes_renamed ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rhsNodes_renamed'.mapM (λ x => rinfo.output_graph.modules.lookup x |>.map Prod.fst)
  let rhsNodes_added ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rinfo.new_output_nodes.mapM (λ x => rinfo.output_graph.modules.lookup x |>.map Prod.fst)
  let rhsNodes' := rhsNodes_renamed' ++ rinfo.new_output_nodes
  let rhsNodes := rhsNodes_renamed ++ rhsNodes_added

  let rhs_renaming ← ofOption (.error "could not generate renaming map")
    <| generateRenaming rhsNodes def_rewrite.output_expr

  let lhs_renaming ← ofOption (.error "could not generate renaming map")
    <| generateRenaming lhsNodes def_rewrite.input_expr

  -- We generate a single renaming for correctness sake, i.e. renaming both expressions with the same renaming is
  -- correct regardless of the renaming.
  let full_renaming := rhs_renaming ++ lhs_renaming

  -- We rename the rhs and lhs expressions into the specialised forms that match the graph directly.
  let lhs_renamed ← ofOption (.error "could not rename") <| def_rewrite.input_expr.renamePorts full_renaming
  let rhs_renamed ← ofOption (.error "could not rename") <| def_rewrite.output_expr.renamePorts full_renaming

  addRuntimeEntry <| RuntimeEntry.mk EntryType.debug default default default default default default default
    (.some <| s!"{repr lhs_renamed}\n\n{repr rhs_renamed}\n\n{repr full_renaming}\n\n{repr rhs_renaming}\n\n{repr lhs_renaming}")
    s!"rev-{rinfo.name.getD "unknown"}"

  return ({ params := 0
            pattern := λ _ => pure (rhsNodes', #v[]),
            rewrite := λ _ _ => ⟨rhs_renamed, lhs_renamed⟩,
            name := s!"rev-{rinfo.name.getD "unknown"}",
            transformedNodes := rhsNodes_renamed.map some ++ rhsNodes_added.map (λ _ => none),
            addedNodes := lhsNodes.drop rhsNodes_renamed.length
            fresh_types := id
          })

/--
Generate a reverse rewrite from a rewrite and the RuntimeEntry associated with the execution.
-/
def reverse_rewrite [DecidableEq Ident] [Append Ident] [Repr Ident] [Repr Typ]
    (rw : Rewrite Ident Typ) (rinfo : RuntimeEntry Ident Typ) : RewriteResult' Ident Typ Rewrite := do
  let .some vec := rinfo.matched_subgraph_types.toVec rw.params
    | throw (.error "could not transform list")
  let def_rewrite := rw.rewrite vec rinfo.fresh_types
  reverse_rewrite' def_rewrite rinfo

/--
Abstract a subgraph into a separate node.  One can imagine that the node type is then a node in the environment which is
referenced in the new graph.
-/
@[drunfold] def Abstraction.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ)
  (abstraction : Abstraction String Typ) (norm : Bool := false)
  : RewriteResult String Typ (ExprHigh String Typ × Concretisation String Typ) := do
  let current_state ← EStateM.get
  let fresh_prefix := s!"rw_{current_state.fresh_prefix}_"

  let (sub, _) ← abstraction.pattern g |>.runWithState
  let (g₁, _g₂) ← ofOption (.error "could not extract graph") <| g.extract sub
  let g₁_l ← ofOption (.error "could not lower subgraph: graph is empty") <| g₁.lower

  let canon := ExprLow.comm_connections' g₁.connections
  let g_lower ← ofOption (.error "failed lowering of the graph: graph is empty") g.lower
  let sub' ← ofOption (.error "could not extract base information") <| sub.mapM (λ a => g.modules.lookup a)
  let g_lower := canon <| ExprLow.comm_bases sub' g_lower

  let g₁_lc := canon <| ExprLow.comm_bases sub' g₁_l
  let portMapping := g₁_lc.build_interface.toIdentityPortMapping'
  let (abstracted', b) := g_lower.force_abstract g₁_lc portMapping abstraction.typ
  EStateM.guard (.error s!"abstraction: subexpression not found in the graph: {repr g₁_l}\n\n{repr g₁_lc}") b

  let g₁_lcr ← ofOption (.error "renaming failed: 4") <| g₁_lc.renamePorts portMapping.inverse

  let mut abstracted := abstracted'

  if norm then
    let norm := abstracted.normalisedNamesMap (λ x => fresh_prefix)
    abstracted ← ofOption (.error "renaming failed: 3") <| abstracted.renamePorts norm
  let highered ← abstracted |> ExprLow.higher_correct PortMapping.hashPortMapping |> ofOption (.error "Could not normalise names 1")

  updFreshPrefix
  return (highered, ⟨g₁_lcr, abstraction.typ⟩)

/--
Can be used to concretise the abstract node again.
-/
@[drunfold] def Concretisation.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ)
  (concretisation : Concretisation String Typ) (norm : Bool := false) (debug := false)
  : RewriteResult' String Typ ExprHigh := do
  let current_state ← EStateM.get
  let fresh_prefix := s!"rw_{current_state.fresh_prefix}_"

  let g_lower ← ofOption (.error "could not lower graph") <| g.lower

  let base ← ofOption (.error "Could not find base of concretisation")
    <| g_lower.findBase concretisation.typ

  let e_sub ← ofOption (.error "concretisation: could not rename ports") <| concretisation.expr.renamePorts base
  let (concr', b) := g_lower.force_concretise e_sub base concretisation.typ
  if debug then
    throw (.error s!"concr: {repr concretisation.expr}\n\n{repr e_sub}\n\n{repr base}")
  EStateM.guard (.error s!"concretisation: subexpression not found in the graph: {repr g_lower}\n\n{repr base}") b

  let mut concr := concr'
  if norm then
    let norm := concr.normalisedNamesMap (λ x => fresh_prefix ++ toString x)
    concr ← ofOption (.error "renaming failed: 5") <| concr.renamePorts norm
  let concr_g ← concr |> ExprLow.higher_correct PortMapping.hashPortMapping |> ofOption (.error "Could not normalise names 2")

  updFreshPrefix
  return concr_g

@[drunfold] def Rewrite.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrite : Rewrite String Typ)
  : RewriteResult' String Typ ExprHigh :=
  rewrite.run' g

def update_state {α} (f : List (Ident × Option Ident) → α → RewriteResult Ident Typ α) (a : α)
    : RewriteResult Ident Typ α := do
  let st ← get >>= λ a => ofOption (.error s!"{decl_name%}: could not get last element") a.runtime_trace.back?
  f st.renamed_input_nodes a

/--
Apply every rewrite exhaustively before moving on to the next one, and return whether a rewrite matched.
-/
def rewrite_loop' {α} [DecidableEq Typ] [Repr Typ] (f : List (String × Option String) → α → RewriteResult String Typ α)
    (orig_n : Nat) (changed : Bool) (a : α) (g : IndexedGraph Typ)
    : (rewrites : List (Rewrite String Typ)) → Nat → RewriteResult String Typ (Bool × IndexedGraph Typ × α)
| _, 0 | [], _ => return (changed, g, a)
| r :: rs, fuel' + 1 => do
  match ← r.tryRun g with
  | .inl g' => rewrite_loop' f orig_n true (← update_state f a) g' (r :: rs) fuel'
  | .inr g => rewrite_loop' f orig_n changed a g rs orig_n

/-- Repeat `rewrite_loop'` until none of the rewrites match. -/
def rewrite_fix' {α} [DecidableEq Typ] [Repr Typ] (f : List (String × Option String) → α → RewriteResult String Typ α)
    (rewrites : List (Rewrite String Typ)) (max_depth : Nat) (a : α) (g : IndexedGraph Typ)
    : Nat → RewriteResult String Typ (IndexedGraph Typ × α)
| 0 => throw <| .error s!"{decl_name%}: ran out of fuel"
| depth + 1 => do
  let (changed, g, a) ← rewrite_loop' f max_depth false a g rewrites max_depth
  if changed then rewrite_fix' f rewrites max_depth a g depth else return (g, a)

/--
Loops over the `rewrite` function, applying one rewrite exhaustively until moving on to the next.
-/
def rewrite_loop [DecidableEq Typ] [Repr Typ] (rewrites : List (Rewrite String Typ)) (g : ExprHigh String Typ) (depth : Nat := 10000)
    : RewriteResult' String Typ ExprHigh := do
  return (← rewrite_loop' (λ _ _ => pure Unit.unit) depth false Unit.unit (← indexGraph g) rewrites depth).2.1.graph

def rewrite_fix [DecidableEq Typ] [Repr Typ] (rewrites : List (Rewrite String Typ)) (g : ExprHigh String Typ) (max_depth : Nat := 10000) (depth : Nat := 10000)
    : RewriteResult' String Typ ExprHigh := do
  return (← rewrite_fix' (λ _ _ => pure Unit.unit) rewrites max_depth Unit.unit (← indexGraph g) depth).1.graph

def rewrite_fix_rename {α} [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrites : List (Rewrite String Typ))
      (upd : List (String × Option String) → α → RewriteResult String Typ α) (a : α)
      (max_depth : Nat := 10000) (depth : Nat := 10000)
    : RewriteResult String Typ (ExprHigh String Typ × α) := do
  let (g, a) ← rewrite_fix' upd rewrites max_depth a (← indexGraph g) depth
  return (g.graph, a)

def withUndo {α} (rw : RewriteResult Ident Typ α) : RewriteResult Ident Typ α := do
  match (addRuntimeMarker "rev-stop" *> rw) (← get) with
  | .ok a st => set st *> addRuntimeMarker "rev-start" *> pure a
  | .error .done st => set st *> addRuntimeMarker "rev-start" *> throw .done
  | .error e st => set st *> addRuntimeMarker "rev-start" *> throw e

section

variable [DecidableEq Ident]

/-- Follow an output to the next node. -/
def followOutput' (g : ExprHigh Ident Typ) (inst : Ident) (output : InternalPort Ident) : RewriteResult' Ident Typ NextNode := do
  let (pmap, _) ← ofOption (.error "instance not in modules")
    <| g.modules.lookup inst
  let localOutputName ← ofOption (.error "port not in instance portmap")
    <| pmap.output[output]?
  let c@⟨_, localInputName⟩ ← ofOption (.error "output not in connections")
    <| g.connections.find? (λ c => c.output = localOutputName)
  let (inst, iport) ← ofOption (.error "input port not in modules")
    <| ExprHigh.findInputPort' localInputName g.modules
  ofOption (.error "instance not in modules") <| (g.modules.find? (·.1 == inst)).map (λ x => ⟨inst, iport, output.name, x.2.1, x.2.2, c⟩)

def followOutput (g : ExprHigh Ident Typ) (inst output : Ident) : Option (NextNode Ident Typ) :=
  (followOutput' g inst ⟨.top, output⟩).run' default

def followOutputFull (g : ExprHigh Ident Typ) (inst : Ident) (output : InternalPort Ident) : Option (NextNode Ident Typ) :=
  (followOutput' g inst output).run' default

/-- Follow an input to the previous node. -/
def followInput' (g : ExprHigh Ident Typ) (inst : Ident) (input : InternalPort Ident) : RewriteResult' Ident Typ NextNode := do
  let (pmap, _) ← ofOption (.error "instance not in modules")
    <| g.modules.lookup inst
  let localInputName ← ofOption (.error "port not in instance portmap")
    <| pmap.input[input]?
  let c@⟨localOutputName, _⟩ ← ofOption (.error "input not in connections")
    <| g.connections.find? (λ c => c.input = localInputName)
  let (inst, iport) ← ofOption (.error "output port not in modules")
    <| ExprHigh.findOutputPort' localOutputName g.modules
  ofOption (.error "instance not in modules") <| (g.modules.find? (·.1 == inst)).map (λ x => ⟨inst, iport, input.name, x.2.1, x.2.2, c⟩)

def followInput (g : ExprHigh Ident Typ) (inst input : Ident) : Option (NextNode Ident Typ) :=
  (followInput' g inst ⟨.top, input⟩).run' default

def followInputFull (g : ExprHigh Ident Typ) (inst : Ident) (input : InternalPort Ident) : Option (NextNode Ident Typ) :=
  (followInput' g inst input).run' default

def findType [DecidableEq Typ] (g : ExprHigh Ident Typ) (typ : Typ) : List Ident :=
  g.modules.foldl (λ l (a, b) => if b.snd = typ then a :: l else l) []

end

def nullTypes {Ident Typ n} [Key Ident] (p : Pattern Ident Typ n) : Pattern Ident Typ 0
| g => (·.1, #v[]) <$> p g

def toPattern {Ident Typ} [Key Ident] [Inhabited Typ] (f : ExprHigh Ident Typ → RewriteResultSL (List Ident))
  : Pattern Ident Typ 0
| g => (·, #v[]) <$> f g

def Pattern.map {Ident Typ n} [Key Ident] (f : List Ident → List Ident) (p : Pattern Ident Typ n) : Pattern Ident Typ n
| g => (fun x => (f x.1, x.2)) <$> p g

def Pattern.nest {Ident Typ n} [Key Ident] [DecidableEq Ident] (a b : Pattern Ident Typ n) : Pattern Ident Typ n
| g => a g >>= λ x => b {g with modules := g.modules.filter (·.1 ∈ x.1)}

end Graphiti
