+++
title = "How a rewrite runs"
description = "What Rewrite.run' does to a graph, why its correctness proof ignores the pattern, and how undo works."
weight = 30
[menus.main]
  parent = "explanation"
  weight = 30
+++

Every rewrite the executable applies goes through `Rewrite.tryRun` in `Graphiti/Core/Rewriter.lean`. `Rewrite.run'`
indexes a graph and then calls it, and the main correctness theorem is a statement about `Rewrite.run'`. This page
follows it step by step and then explains why the proof can ignore most of what it does.

## The steps

Given a graph `g` and a rewrite, `Rewrite.run'` does this:

1. It indexes `g`: hash maps find a node by its name, and the connection and the node at a port. This fails if two nodes
   share a name or a port.
2. It runs the pattern on `g` and gets a list of node names and a vector of their types. If the pattern throws `done`,
   so does the rewrite, and nothing is logged.
3. It calls `rewrite.rewrite` with the matched types and the current fresh type, and advances the counter. The result is
   a `DefiniteRewrite`: a left-hand `ExprLow` term and a right-hand one.
4. It looks up the matched nodes and the connections between them, and lowers this subgraph to a term `e_sub`.
5. It compares the rewrite's left-hand side with `e_sub` using `weak_beq`. The shapes agree but the wire names do not,
   so the comparison returns a renaming.
6. It applies that renaming to both sides of the rewrite. The left-hand side now uses the graph's wire names, and the
   right-hand side is attached to the same external wires.
7. It gives the right-hand side's internal wires fresh names with the prefix `rw_N_`, and checks with
   `ensureIOUnmodified` that this renaming left the external wires alone.
8. It checks with `isPattern` that the renamed left-hand side is the matched subgraph, up to the order of the
   connections. If it is not, it fails with `subexpression not found in the graph`.
9. It converts the right-hand side to a graph with `higher_correct_connections`, which names every node after the hash
   of its ports, and replaces the matched nodes in the index by these nodes. This fails if a new node, port or connection
   is already used in the rest of `g`.
10. It logs a rewrite entry listing renamed and added nodes, or a debug entry if a step failed, and advances the name
    prefix.

Steps 3 to 9 only look at the matched nodes, so their cost does not depend on the size of the graph. When several
rewrites run in a row, `rewrite_fix` and the CFG lowering keep the graph as an `IndexedGraph` and do step 1 only once. The
lists of nodes and connections of an `IndexedGraph` are computed when `IndexedGraph.graph` is used for the first time. The
result, the calls to the oracle, the log and undo need them, and so do patterns that do not come with a `search`
function. The matcher that `create_rewrite` generates does not need them.

### The order of the nodes

A pattern returns the first match, so the order of the nodes decides which match a rewrite uses, and it is visible in the
result. A rewrite reverses the list of nodes and puts the new nodes in front of it. The connections keep their order, and
the new ones are added at the end.

`KeyedList` in `Graphiti/Core/Graph/KeyedList.lean` does this without walking over the list. It consists of two arrays
that have the two ends of the list at their ends, so that exchanging them reverses the list, and adding an element pushes
it onto an array. Every element gets a number, and a hash map from the names to the elements and their numbers decides
which entries of the arrays are still in the list. Removing an element only removes it from the hash map, and a new node
can have the name of a removed one because its number is different. Once more than a fifth of the entries are left over
from removed elements, the arrays are filtered.

## Why the proof ignores the pattern

`run'_refines` in `Graphiti/Core/RewriterLemmas.lean` states, in words:

> Suppose the pattern of `rw` matched `g`, `g` lowers to a term that is well formed and well typed in the environment
> `ε_global`, a `VerifiedRewrite` exists for the rewrite at the matched types, and `Rewrite.run' g rw` returns `g'`.
> Then `g'` read in `ε_global ++ vrw.ε_ext` refines `g` read in `ε_global`.

Nothing in that statement depends on which nodes the pattern chose. The pattern is untrusted. If it picks nodes that do
not fit the left-hand side, step 5 or step 8 fails and the rewrite returns an error. If it picks nodes that do fit, the
result is correct however the pattern found them.

The renaming and splitting steps get the same treatment. Renaming wires preserves refinement by the lemmas in
`ExprLowLemmas.lean`. `IndexedGraph.splice_correct` in `Graphiti/Core/Graph/SpliceLemmas.lean` covers steps 4, 8 and 9:
the graph means the same as the matched subgraph surrounded by the rest, because the connections between the matched
nodes do not touch the rest. The one step with real content is replacing the subgraph, and there the proof uses the
rewrite's own `refinement` field together with the congruence lemmas for product and connect.

The index needs no trust either. An `IndexedGraph` is an index together with a proof that its hash maps describe the graph
that it stands for. Two indexed graphs with the same graph are equal, because the type is a quotient, so an updated index
cannot differ from one that is computed again.

This split is the design decision that matters most in Graphiti. Patterns can be hand-written per rewrite, generated
from a graph with `defaultMatcher`, or come from an external program, and none of that code has to be trusted.

## What a verified rewrite provides

`VerifiedRewrite env_well_formed pattern rewrite ε` bundles the facts `run'_refines` needs about one rewrite:

| Field | Meaning |
| --- | --- |
| `ε_ext` | Modules for the node types of the right-hand side. |
| `ε_ext_wf` | `ε_ext` satisfies `env_well_formed`. |
| `ε_compatible` | Every type in `ε_ext` keeps its module in `ε ++ ε_ext`, so adding `ε_ext` changes nothing already in `ε`. |
| `rhs_wf`, `rhs_wt` | The right-hand side is well formed and well typed in `ε_ext`. |
| `lhs_locally_wf` | Every port renaming on the left-hand side is invertible. |
| `refinement` | `[e| rewrite.output_expr, (ε ++ ε_ext).toEnv ] ⊑ [e| rewrite.input_expr, ε.toEnv ]`, whenever `pattern` matched a graph and the lowered match is weakly α-equivalent to `rewrite.input_expr`. |

The environment grows with each rewrite. That is how a fresh type number gets its meaning. If `ε_ext` only holds fresh
numbers, `ε_compatible` follows from `FinEnv.independent_subset_of_union`. A rewrite may also reuse types that `ε`
already contains, as long as `ε_ext` gives them the same modules. The CFG rewrites in `Graphiti/Projects/CFG` need
this, because their node types have no fresh number.

`run'_preserves_well_formed` and `run'_preserves_well_typed` show that the result satisfies the preconditions again in
the larger environment. Together with transitivity of refinement, the theorem extends to a sequence of verified
rewrites.

## Undo

Some stages of the pipeline turn a region into a form that is easy to transform but that nobody wants to build, and
then want the original components back. `withUndo` brackets such a stage with markers in the log. At the end,
`reverseRewrites` walks the bracketed entries from newest to oldest and applies each one backwards.

No rewrite needs a hand-written inverse. A log entry holds the input and output graphs, the matched nodes and their
types. From these, `reverse_rewrite` rebuilds both sides of the original rewrite, works out the renaming that maps them
onto the nodes now in the graph, and returns a rewrite with the sides swapped and a pattern that returns exactly
those nodes. That rewrite then goes through `Rewrite.run'` like any other.

A reversed rewrite needs the opposite proof. Swapping the sides turns `rhs ⊑ lhs` into a claim that `lhs ⊑ rhs`,
which a `VerifiedRewrite` for the forward direction does not give you.

## Abstraction and concretisation

`Abstraction.run` replaces a matched subgraph with a single node of a new type and returns a `Concretisation` holding
the subgraph. `Concretisation.run` puts the subgraph back in place of that node. Both reuse the renaming and
replacement steps above, and the docstring on `Abstraction.run` says they should need no proofs of their own. The
`--fast` pipeline uses them to cut a loop body out of the graph, process it separately and paste the result back.
