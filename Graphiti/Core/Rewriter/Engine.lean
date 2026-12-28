/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Types

/-!
# Rewriting engine, undo/reverse rewriting, loops, and graph navigation

Executes `Rewrite`, `Abstraction`, and `Concretisation` on `ExprHigh`, provides rewrite loops
(`rewrite_loop`, `rewrite_fix`, `withUndo`, `reverse_rewrite`), and basic `Pattern` / traversal combinators.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

variable {Ident Typ : Type _}
variable [Inhabited Ident]
variable [Inhabited Typ]

def renamePortMapping [DecidableEq Ident] (i r : PortMapping Ident) : PortMapping Ident :=
  (PortMapping.mk (i.input.mapVal (λ _ => r.input.bijectivePortRenaming))
                  (i.output.mapVal (λ _ => r.output.bijectivePortRenaming)))

/--
Perform a rewrite in the graph by lowering it into an inductive expression using the right ordering, replacing it, and
then reconstructing the graph.

In the process, all names are generated again so that they are guaranteed to be fresh.  This could be unnecessary,
however, currently the low-level expression language does not remember any names.
-/
@[drunfold] def Rewrite.run' [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrite : Rewrite String Typ) (norm : Bool := true)
  : RewriteResult' String Typ ExprHigh := do

  let current_state ← EStateM.get
  let fresh_prefix := s!"rw_{current_state.fresh_prefix}_"

  -- Pattern match on the graph and extract the first list of nodes that correspond to the first subgraph.
  let (sub, types) ← rewrite.pattern g |>.runWithState

  addRuntimeEntry <| RuntimeEntry.mk EntryType.debug g default default default default .nil current_state.fresh_type .none rewrite.name

  let def_rewrite := rewrite.rewrite types current_state.fresh_type
  incrFreshType rewrite.fresh_types

  -- Extract the actual subgraph from the input graph using the list of nodes `sub`.
  let (g₁, g₂) ← ofOption (.error "could not extract graph") <| g.extract sub

  -- Lower the subgraph g₁ to an `ExprLow` expression.
  let e_sub ← ofOption (.error "could not lower subgraph: graph is empty") <| g₁.lower

  -- g_lower is the fully lowered graph with the sub expression that is to be replaced rearranged so that it can be
  -- pattern matched.
  let canon := ExprLow.comm_connections' g₁.connections
  let g_lower ← ofOption (.error "failed lowering of the graph: graph is empty") g.lower
  let sub' ← ofOption (.error "could not extract base information") <| sub.mapM (λ a => g.modules.find? a)
  let g_lower := canon <| ExprLow.comm_bases sub'.reverse g_lower

  updRuntimeEntry λ rw => { rw with
      matched_subgraph := sub
      matched_subgraph_types := types.toList
      debug := (.some <| (toString <| repr e_sub) ++ "\n\n" ++ ((toString <| repr def_rewrite.input_expr)))
    }

  -- beq is an α-equivalence check that returns a mapping to rename one expression into the other.  This mapping is
  -- split into the external mapping and internal mapping.
  -- addRuntimeEntry <| RuntimeEntry.mk EntryType.rewrite g default sub default default (.some s!"{repr sub}") rewrite.name
  let (ext_mapping, int_mapping) ← liftError <| def_rewrite.input_expr.weak_beq e_sub

  let comb_mapping := ext_mapping.append int_mapping |>.filterId

  updRuntimeEntry λ rw => {rw with debug := (.some (toString ext_mapping))}

  -- We rewrite the output expression external ports to match the external ports of the internal expression it is
  -- replacing.  In addition to that, we also rename the internal ports of the input_expr so that they match the
  -- internal ports of the extracted subgraph.  We apply the same renaming map to the output_expr, which will mainly
  -- just rename the external ports though.
  let e_sub_output' ← ofOption (.error "renaming failed: 1") <| def_rewrite.output_expr.renamePorts comb_mapping
  let e_sub_input ← ofOption (.error "renaming failed: 2") <| def_rewrite.input_expr.renamePorts comb_mapping

  -- `norm` is a function that canonicalises the connections of the input expression given a list of connections as the
  -- ordering guide.
  -- We use def_rewrite, because we only want to normalise fresh internal names that are introduced.
  let e_output_norm := if norm then def_rewrite.output_expr.normalisedNamesMap (λ x => fresh_prefix ++ toString x) |>.filterId else ∅

  updRuntimeEntry λ rw => {rw with debug := (.some (toString e_output_norm))}
  EStateM.guard (.error "normalisation modifies IO") <| e_sub_output'.ensureIOUnmodified e_output_norm

  let e_sub_output ← ofOption (.error "could not rename output") <| e_sub_output'.renamePorts e_output_norm

  -- We are now left with `e_sub_output` which contains an expression where the external ports are renamed, and the
  -- internal ports have not been renamed from the original graph.  `e_sub_input` where all signals have been renamed so
  -- that e_sub_input has all the same internal and external wire names, even though it won't be structurally equal to
  -- `e_sub` yet.  For that we will have to canonicalise both sides.

  -- Finally we do the actual replacement.
  let (rewritten, b) := g_lower.force_replace (canon e_sub_input) e_sub_output

  EStateM.guard (.error s!"rewrite: subexpression not found in the graph: {repr g_lower}\n\n{repr (canon e_sub_input)}") b

  let out ← rewritten |> ExprLow.higher_correct PortMapping.hashPortMapping
    |> ofOption (.error s!"could not lift expression to graph: {repr rewritten}")

  let renamedNodes := rewrite.transformedNodes.map (·.map (renamePortMapping · comb_mapping))
    |>.map (·.map (renamePortMapping · e_output_norm))
    |>.map (·.map PortMapping.hashPortMapping)
  let addedNodes := rewrite.addedNodes.map (renamePortMapping · comb_mapping)
    |>.map (renamePortMapping · e_output_norm)
    |>.map PortMapping.hashPortMapping

  /- updRuntimeEntry λ rw => {rw with output_graph := out} -/

  /- let uf ← liftError <| out.infer_equalities ⟨∅, ∅⟩
   - unless uf.check do throw (.error s!"failed in {rewrite.name}\n{uf}") -/

  updRuntimeEntry <| λ _ => {
      type := EntryType.rewrite
      input_graph := g
      output_graph := out
      matched_subgraph := sub
      matched_subgraph_types := types.toList
      renamed_input_nodes := (sub.zip renamedNodes).toAssocList
      new_output_nodes := addedNodes
      fresh_types := current_state.fresh_type
      debug := (.some (toString renamedNodes ++ "\n\n" ++ toString addedNodes))
      name := rewrite.name
    }

  -- updRuntimeEntry λ rw => {rw with debug := (.some (toString e_output_norm))}
  EStateM.guard (.error s!"found duplicate node") out.modules.keysList.Nodup

  updFreshPrefix

  return out

def generateRenaming [DecidableEq Ident] [Append Ident] (l : List (PortMapping Ident)) (e : ExprLow Ident Typ)
    : Option (PortMapping Ident) :=
  (l.zip e.getPortMaps)
  |>.mapM (Function.uncurry PortMapping.generateRenamingPortMapping)
  |>.map PortMapping.combinePortMapping

def reverse_rewrite' [DecidableEq Ident] [Append Ident] [Repr Ident] [Repr Typ]
    (def_rewrite : DefiniteRewrite Ident Typ) (rinfo : RuntimeEntry Ident Typ)
    : RewriteResult' Ident Typ Rewrite := do

  -- First we get the list of PortMappings associated with the lhs in their original (unrenamed) form.
  let lhsNodes ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rinfo.matched_subgraph.mapM (λ x => rinfo.input_graph.modules.find? x |>.map Prod.fst)

  -- addRuntimeEntry <| RuntimeEntry.mk EntryType.rewrite default default default default .nil (.some <| s!"{repr }") rw.name

  -- Next we get the list of PortMappings for the rhs in their original form.  We split these up in multiple
  -- definitions so we can refer to different node groupings later on.  We first get the rhs nodes that were
  -- renamed from the lhs, then we get the fresh PortMappings that were introduced by the rewrite.
  let rhsNodes_renamed' := rinfo.renamed_input_nodes.toList.flatMap (λ (x, y) => y.toList)
  let rhsNodes_renamed ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rhsNodes_renamed'.mapM (λ x => rinfo.output_graph.modules.find? x |>.map Prod.fst)
  let rhsNodes_added ← ofOption (.error "reverse_rewrite: nodes not found")
    <| rinfo.new_output_nodes.mapM (λ x => rinfo.output_graph.modules.find? x |>.map Prod.fst)
  let rhsNodes' := rhsNodes_renamed' ++ rinfo.new_output_nodes
  let rhsNodes := rhsNodes_renamed ++ rhsNodes_added

  -- -- TODO: add types into rinfo
  -- -- We run the matcher again to get the types.
  -- let (_nodes, l) ← pattern rinfo.input_graph

  -- We get the concrete lhs and rhs specialised by the types.
  -- let def_rewrite ← ofOption (.error "could not generate rewrite") <| rewrite l

  let rhs_renaming ← ofOption (.error "could not generate renaming map")
    <| generateRenaming rhsNodes def_rewrite.output_expr

  let lhs_renaming ← ofOption (.error "could not generate renaming map")
    <| generateRenaming lhsNodes def_rewrite.input_expr

  -- We generate a single renaming for correctness sake, i.e. renaming both expressions with the same renaming is
  -- correct regardless of the renaming.
  let full_renaming := rhs_renaming.squash lhs_renaming

  -- We rename the rhs and lhs expressions into the specialised forms that match the graph directly.  This allows
  -- us to apply the rewrites without renaming, allowing us to chain backwards rewrites.
  let lhs_renamed ← ofOption (.error "could not rename") <| def_rewrite.input_expr.renamePorts full_renaming
  let rhs_renamed ← ofOption (.error "could not rename") <| def_rewrite.output_expr.renamePorts full_renaming

  addRuntimeEntry <| RuntimeEntry.mk EntryType.debug default default default default default default default
    (.some <| s!"{repr lhs_renamed}\n\n{repr rhs_renamed}\n\n{repr full_renaming}\n\n{repr rhs_renaming}\n\n{repr lhs_renaming}")
    s!"rev-{rinfo.name.getD "unknown"}"

  return ({ params := 0
            pattern := λ _ => pure (rhsNodes', #v[]),
            rewrite := λ _ _ => ⟨rhs_renamed, lhs_renamed⟩,
            name := s!"rev-{rinfo.name.getD "unknown"}",
            -- TODO: These dictate ordering of nodes quite strictly.
            transformedNodes := rhsNodes_renamed.map some ++ rhsNodes_added.map (λ _ => none),
            addedNodes := lhsNodes.drop rhsNodes_renamed.length
            fresh_types := id
          })

/--
Generate a reverse rewrite from a rewrite and the RuntimeEntry associated with the execution.
-/
def reverse_rewrite [DecidableEq Ident] [Append Ident] [Repr Ident] [Repr Typ]
    (rw : Rewrite Ident Typ) (rinfo : RuntimeEntry Ident Typ) : RewriteResult' Ident Typ Rewrite := do
  /- let (_nodes, l) ← rw.pattern rinfo.input_graph |>.runWithState -/
  let .some vec := rinfo.matched_subgraph_types.toVec rw.params
    | throw (.error "could not transform list")
  let def_rewrite := rw.rewrite vec rinfo.fresh_types
  reverse_rewrite' def_rewrite rinfo

/--
Abstract a subgraph into a separate node.  One can imagine that the node type is then a node in the environment which is
referenced in the new graph.

These two functions do not have to have any additional proofs, because the proofs that are already present in the
framework should be enough.
-/
@[drunfold] def Abstraction.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ)
  (abstraction : Abstraction String Typ) (norm : Bool := false)
  : RewriteResult String Typ (ExprHigh String Typ × Concretisation String Typ) := do
  let current_state ← EStateM.get
  let fresh_prefix := s!"rw_{current_state.fresh_prefix}_"

  -- Extract a list of modules that match the pattern.
  let (sub, types) ← abstraction.pattern g |>.runWithState
  -- Extract the subgraph that matches the pattern.
  let (g₁, _g₂) ← ofOption (.error "could not extract graph") <| g.extract sub
  -- Lower the subgraph g₁ to ExprLow
  let g₁_l ← ofOption (.error "could not lower subgraph: graph is empty") <| g₁.lower

  -- g_lower is the fully lowered graph with the sub expression that is to be replaced rearranged so that it can be
  -- pattern matched.
  let canon := ExprLow.comm_connections' g₁.connections
  let g_lower ← ofOption (.error "failed lowering of the graph: graph is empty") g.lower
  let sub' ← ofOption (.error "could not extract base information") <| sub.mapM (λ a => g.modules.find? a)
  let g_lower := canon <| ExprLow.comm_bases sub' g_lower

  -- Here we have to make sure that the context contains a renamed version of e_sub to show equivalence to the
  -- abstracted version, because the abstracted version has `.top` IO ports.  These are needed because of the matcher
  -- that comes in the second phase.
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
Can be used to concretise the abstract node again.  Currently it assumes that it is unique in the graph (which could be
checked explicitly).  In addition to that, it currently assumes that the internal signals of the concretisation are
still fresh in the graph.
-/
@[drunfold] def Concretisation.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ)
  (concretisation : Concretisation String Typ) (norm : Bool := false) (debug := false)
  : RewriteResult' String Typ ExprHigh := do
  let current_state ← EStateM.get
  let fresh_prefix := s!"rw_{current_state.fresh_prefix}_"

  let g_lower ← ofOption (.error "could not lower graph") <| g.lower

  -- may need to uniquify the concretisation internal connections
  let base ← ofOption (.error "Could not find base of concretisation")
    <| g_lower.findBase concretisation.typ

  let e_sub ← ofOption (.error "concretisation: could not rename ports") <| concretisation.expr.renamePorts base
  let (concr', b) := g_lower.force_concretise e_sub base concretisation.typ
  if debug then
    throw (.error s!"concr: {repr concretisation.expr}\n\n{repr e_sub}\n\n{repr base}")
  EStateM.guard (.error s!"concretisation: subexpression not found in the graph: {repr g_lower}\n\n{repr base}") b

  let mut concr := concr'
  let mut portMap : AssocList String (Option String) := .nil
  if norm then
    let norm := concr.normalisedNamesMap (λ x => fresh_prefix ++ toString x)
    concr ← ofOption (.error "renaming failed: 5") <| concr.renamePorts norm
  let concr_g ← concr |> ExprLow.higher_correct PortMapping.hashPortMapping |> ofOption (.error "Could not normalise names 2")

  updFreshPrefix
  return concr_g

@[drunfold] def Rewrite.run [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrite : Rewrite String Typ)
  : RewriteResult' String Typ ExprHigh := do
  -- let (g, c, _) ← rewrite.abstractions.foldlM (λ (g', c', n) a => do
  --     let (g'', c'') ← a.run (norm := true) g'
  --     return (g'', c''::c', n+1)
  --   ) (g, [], 0)
  rewrite.run' g
  -- c.foldlM (λ (g, n) (c : Concretisation String String) => do
  --   let g' ← c.run (norm := true) g
  --   return (g', n+1)) (g, 0) |>.map Prod.fst

def update_state {α} (f : AssocList Ident (Option Ident) → α → RewriteResult Ident Typ α) (a : α)
    : RewriteResult Ident Typ α := do
  let st ← get >>= λ a => ofOption (.error s!"{decl_name%}: could not get last element") a.1.getLast?
  f st.renamed_input_nodes a

def rewrite_loop' {α} [DecidableEq Typ] [Repr Typ] (f : AssocList String (Option String) → α → RewriteResult String Typ α) (a : α)
    (orig_n : Nat) (g : ExprHigh String Typ)
    : (rewrites : List (Rewrite String Typ)) → Nat → RewriteResult String Typ (Option (ExprHigh String Typ × α))
| _, 0 | [], _ => return .none
| r :: rs, fuel' + 1 =>
  try
    let g' ← r.run g
    let a' ← update_state f a
    return (← rewrite_loop' f a' orig_n g' (r :: rs) fuel').getD (g', a')
  catch
  | .done => rewrite_loop' f a orig_n g rs orig_n
  | .error s => throw <| .error s

/--
Loops over the [rewrite] function, applying one rewrite exhaustively until moving on to the next.  Maybe we should add a
timeout for each single rewrite as well, so that infinite loops in a single rewrite means the next one can still be
started.
-/
def rewrite_loop [DecidableEq Typ] [Repr Typ] (rewrites : List (Rewrite String Typ)) (g : ExprHigh String Typ) (depth : Nat := 10000)
    : RewriteResult' String Typ ExprHigh := do
  return (← rewrite_loop' (λ _ _ => pure Unit.unit) Unit.unit depth g rewrites depth).map (·.fst) |>.getD g

def rewrite_fix [DecidableEq Typ] [Repr Typ] (rewrites : List (Rewrite String Typ)) (g : ExprHigh String Typ) (max_depth : Nat := 10000) (depth : Nat := 10000)
    : RewriteResult' String Typ ExprHigh := do
  match depth with
  | 0 => throw <| .error s!"{decl_name%}: ran out of fuel"
  | depth+1 =>
    match ← rewrite_loop' (λ _ _ => pure Unit.unit) Unit.unit max_depth g rewrites max_depth with
    | .some (g', _) => rewrite_fix rewrites g' max_depth depth
    | .none => return g

def rewrite_fix_rename {α} [DecidableEq Typ] [Repr Typ] (g : ExprHigh String Typ) (rewrites : List (Rewrite String Typ))
      (upd : AssocList String (Option String) → α → RewriteResult String Typ α) (a : α)
      (max_depth : Nat := 10000) (depth : Nat := 10000)
    : RewriteResult String Typ (ExprHigh String Typ × α) := do
  match depth with
  | 0 => throw <| .error s!"{decl_name%}: ran out of fuel"
  | depth+1 =>
    match ← rewrite_loop' upd a max_depth g rewrites max_depth with
    | .some (g', a') => rewrite_fix_rename g' rewrites upd a' max_depth depth
    | .none => return (g, a)

def withUndo {α} (rw : RewriteResult Ident Typ α) : RewriteResult Ident Typ α := do
  match (addRuntimeMarker "rev-stop" *> rw) (← get) with
  | .ok a st => set st *> addRuntimeMarker "rev-start" *> pure a
  | .error .done st => set st *> addRuntimeMarker "rev-start" *> throw .done
  | .error e st => set st *> addRuntimeMarker "rev-start" *> throw e

section

variable [DecidableEq Ident]

/--
Follow an output to the next node.  A similar function could be written to
follow the input to the previous node.
-/
def followOutput' (g : ExprHigh Ident Typ) (inst : Ident) (output : InternalPort Ident) : RewriteResult' Ident Typ NextNode := do
  let (pmap, _) ← ofOption (.error "instance not in modules")
    <| g.modules.find? inst
  let localOutputName ← ofOption (.error "port not in instance portmap")
    <| pmap.output.find? output
  let c@⟨_, localInputName⟩ ← ofOption (.error "output not in connections")
    <| g.connections.find? (λ c => c.output = localOutputName)
  let (inst, iport) ← ofOption (.error "input port not in modules")
    <| ExprHigh.findInputPort' localInputName g.modules
  ofOption (.error "instance not in modules") <| (g.modules.findEntry? inst).map (λ x => ⟨inst, iport, output.name, x.2.1, x.2.2, c⟩)

def followOutput (g : ExprHigh Ident Typ) (inst output : Ident) : Option (NextNode Ident Typ) :=
  (followOutput' g inst ⟨.top, output⟩).run' default

def followOutputFull (g : ExprHigh Ident Typ) (inst : Ident) (output : InternalPort Ident) : Option (NextNode Ident Typ) :=
  (followOutput' g inst output).run' default

/--
Follow an output to the next node.  A similar function could be written to
follow the input to the previous node.
-/
def followInput' (g : ExprHigh Ident Typ) (inst : Ident) (input : InternalPort Ident) : RewriteResult' Ident Typ NextNode := do
  let (pmap, _) ← ofOption (.error "instance not in modules")
    <| g.modules.find? inst
  let localInputName ← ofOption (.error "port not in instance portmap")
    <| pmap.input.find? input
  let c@⟨localOutputName, _⟩ ← ofOption (.error "output not in connections")
    <| g.connections.find? (λ c => c.input = localInputName)
  let (inst, iport) ← ofOption (.error "input port not in modules")
    <| ExprHigh.findOutputPort' localOutputName g.modules
  ofOption (.error "instance not in modules") <| (g.modules.findEntry? inst).map (λ x => ⟨inst, iport, input.name, x.2.1, x.2.2, c⟩)

def followInput (g : ExprHigh Ident Typ) (inst input : Ident) : Option (NextNode Ident Typ) :=
  (followInput' g inst ⟨.top, input⟩).run' default

def followInputFull (g : ExprHigh Ident Typ) (inst : Ident) (input : InternalPort Ident) : Option (NextNode Ident Typ) :=
  (followInput' g inst input).run' default

def findType [DecidableEq Typ] (g : ExprHigh Ident Typ) (typ : Typ) : List Ident :=
  g.modules.foldl (λ l a b => if b.snd = typ then a :: l else l) []

end

def nullTypes {Ident Typ n} (p : Pattern Ident Typ n) : Pattern Ident Typ 0
| g => (·.1, #v[]) <$> p g

def toPattern {Ident Typ} [Inhabited Typ] (f : ExprHigh Ident Typ → RewriteResultSL (List Ident))
  : Pattern Ident Typ 0
| g => (·, #v[]) <$> f g

def Pattern.map {Ident Typ n} (f : List Ident → List Ident) (p : Pattern Ident Typ n) : Pattern Ident Typ n
| g => (fun x => (f x.1, x.2)) <$> p g

def Pattern.nest {Ident Typ n} [DecidableEq Ident] (a b : Pattern Ident Typ n) : Pattern Ident Typ n
| g => a g >>= λ x => b {g with modules := g.modules.filter λ k v => k ∈ x.1}

end Graphiti
