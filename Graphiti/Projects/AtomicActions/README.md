# Atomic actions on Graphiti modules

A Bluespec-like rule language on top of Graphiti `Module`s, together with its
refinement theory.  A *design* is a set of submodules plus *rules*: atomic
actions that call several submodule methods in one step.  The main result is
**substitution**: replacing a submodule by an implementation is sound inside any
design, provided the implementation refines the submodule *relative to its
conflict matrix*, and the design's rules respect that matrix.

Build it with

```
lake build Graphiti.Projects.AtomicActions
```

It is not part of the default `lake build` target, like the other projects.

## Status: order-free redesign in progress

The semantics described below fires an action's outputs, then its inputs.
That order is fixed by hand, and it is being replaced by the one in
`OrderFree/`: an action fires in *some order the conflict matrix allows*, and
wires only equate values.  The design and its litmus cases are in
`notes/action-order.md`.  `OrderFree/` already has its own theory (order
irrelevance under commutation, compositionality, node elimination), designs
with substitution (no schedulability hypothesis needed), litmus cases, and a
modularity example (pipelines of any shape from one two-stage proof):

```
lake build Graphiti.Projects.AtomicActions.OrderFree.Litmus Graphiti.Projects.AtomicActions.OrderFree.Chain
```

Next, the examples below move to the new semantics and the old one is removed,
so that only one semantics remains.

## Why a new layer

A Graphiti graph connects one output to one input per edge, and each edge fires
on its own.  A Bluespec rule fires several method calls *atomically*: in
`r1 <= r2; r2 <= r1`, both reads see the old values.  As two separate edges,
the second read sees the value the first edge just wrote.

Atomic multi-port steps break the usual congruence of `⊑`.  An implementation
may fire two methods back to back where the spec needs internal steps in between.
Under `⊑` alone the spec may interleave, so that does not matter.  Inside an
atomic rule it cannot interleave.  `Examples/Inbox.lean` is a concrete instance:
a queue and a pipeline with a one-place inbox are `⊑`-equivalent, but a rule that
enqueues twice fires on the queue and never on the inbox pipeline.

So refinement has to say which batches of method calls the implementation may
fire atomically.  That is what a Bluespec conflict matrix records, and it is
what `⊑[cm]` adds.

## The model, file by file

| File | Contents |
|---|---|
| `Event.lean` | `PortRef` (a port and its direction), `Ev` (a port firing with a value), `evStep` / `evFires` (one event, a batch back to back), `Moves` (Lipton movers), cast-free datasheet lemmas `evStep_inp_of_find` |
| `Action.lean` | `hide` (remove ports), `addRules` (add internal rules), `Action` (a list of `Connection`s), `fireAction`, `addActions` |
| `ConflictMatrix.lean` | `CM`, `Admissible`, `⊑[cm]`, `refines_cm_bot`, the matrices `readsBeforeWrite`, `outputsFirst`, `top`, `CM.sum`, and `refines_φ_of_evStep` (event-based ordinary refinement) |
| `Bridge.lean` | Proving `⊑[cm]` from ordinary `⊑` and pairwise mover facts |
| `Congruence.lean` | `⊑[cm]` is preserved by everything a design is built from |
| `Connect.lean` | A graph edge *is* a one-connection action |
| `Design.lean` | The language: `Design`, `denote`, `Schedulable`, substitution |
| `Primitives/` | `prim1` (one input and one output method), `register`, `fifo`, `slot`, with datasheets |
| `Examples/Swap.lean` | Register swap: from rule to correctness of an implementation |
| `Examples/Pipeline.lean` | Two-FIFO pipeline vs queue, both directions; the pipeline used inside a larger design |
| `Examples/Inbox.lean` | Counterexample: `⊑` holds, `⊑[cm]` fails, and the failing mover fact |

### Actions

```lean
abbrev Action (Ident) := List (Connection Ident)
```

An action is a bundle of ordinary connections.  Like a Bluespec rule, it
**reads all its outputs first, then writes all its inputs**.  Each connection
carries one value from its output to its input, and every connection fires
(`fireAction`).  Actions stay outside `ExprLow`: a design is a module plus
actions, so graphs, rewrites and their proofs are unchanged.

`addActions m as` adds one internal rule per action, then hides every port the
actions use.  Ports are hidden only once all the rules are in place, so several
rules may call the same method.  It is built from two simpler operations, each
with its own refinement lemma: `addRules` and `hide`.

`Connect.lean` proves `m.addAction [c] = m.connect' c.output c.input`.  That is
an equality, so the action layer conservatively extends the graph layer: every
`ExprLow.connect` is a one-connection action (`ExprLow.build_module'_connect`).

### Conflict matrices and `⊑[cm]`

```lean
abbrev CM (Ident) := PortRef Ident → PortRef Ident → Prop
```

`cm x y`: ports `x` and `y` may fire in one atomic batch, `x` before `y`.  In
Bluespec terms, CF means both orders, SB one order, C neither.  Inputs and
outputs live in separate maps of a `Module`, so the matrix is indexed by
direction too.  A batch is admissible when *every ordered pair* in it is allowed
(`CM.Admissible`).  Admissibility only looks at pairs, never at arbitrary
subsets, as in Bluespec.

`imod ⊑[cm] smod` is ordinary refinement plus a `batch` clause.  Every
admissible batch the implementation fires atomically, the spec fires atomically
too, with internal steps only before and after it.

There are two matrices, kept apart on purpose:

- the **interface matrix** `cm` is part of the refinement statement.  It is what
  users of a module rely on;
- **mover facts** are about one port and one *internal rule* of the spec.  They
  appear only as hypotheses of the bridge theorem, as a proof technique, and
  never in a statement users depend on.

### Main theorems

| Theorem | Statement |
|---|---|
| `refines_cm_bot` | `⊑` is `⊑[⊥]`, the all-conflict matrix |
| `refines_cm.to_refines`, `refines_cm.mono` | forgetting or strengthening the matrix |
| `refines_cm_refl`, `refines_cm_trans` | `⊑[cm]` is a preorder |
| `refines_cm_addRules` | adding internal rules simulated by the spec |
| `refines_cm_addActions` | **actions are free**: actions the matrix allows preserve `⊑[cm]` |
| `refines_cm_hide` | hiding ports preserves `⊑[cm]` |
| `refines_cm_product` | `⊑[cm₁]` and `⊑[cm₂]` give `⊑[CM.sum own cm₁ cm₂]` on the product |
| `refines_cm_of_movers` | **bridge**: `⊑` plus pairwise mover facts gives `⊑[cm]` |
| `refines_cm_of_refines_no_internals` | a spec without internal rules satisfies every matrix |
| `addAction_single_eq_connect'` | a graph edge is a one-connection action |
| `Design.refines`, `Design.refines_product` | **substitution** in a design |

The bridge assumes three things:

- the matrix never puts an input before an output (Bluespec's reads before
  writes);
- every output that may be followed by an output is a *left mover* past the
  spec's internal rules;
- the spec's internal rules are *right movers* past every input that may follow
  an input.

Every hypothesis is about one port and one rule.  The proof is a Lipton
reduction: an admissible batch is "outputs, then inputs".  The spec's
preparation steps are pulled before the outputs, and its tidy-up steps are
pushed after the inputs.

## Writing a design

From `Examples/Swap.lean`:

```lean
def regs : Module String (T × T) := (register T "r1" a).product (register T "r2" b)

/-- `rule swap; r1 <= r2; r2 <= r1; endrule` -/
def swapRule : Action String :=
  [⟨port "r1" "read", port "r2" "write"⟩, ⟨port "r2" "read", port "r1" "write"⟩]

def swap : Design String (T × T) := ⟨regs T a b, [swapRule]⟩

def regsCM : CM String := CM.sum (register T "r1" a).owns CM.readsBeforeWrite CM.readsBeforeWrite
```

- **Schedulability** is one `simp`: `Design.Schedulable (regsCM T a) [swapRule]`.
  A rule writing `r2` twice is rejected the same way.
- **Behaviour** comes from the datasheets: `swap_rule` shows that the rule maps
  `(x, y)` to `(y, x)`.
- **Substitution**: given `countedRegister_refines : countedRegister ⊑[cm] register`
  for every `cm`, the swap design built from counted registers refines the swap
  design built from registers:

  ```lean
  Design.refines_product countedRegister_refines countedRegister_refines (swap_schedulable T a)
  ```

## How to prove a refinement

1. **Datasheets.**  State each module's port behaviour once, without casts, as
   in `register_write`, `fifo_deq` or `pipe_enq`.  For a design, the datasheet
   follows from `Design.evStep_denote`, `Module.evStep_product` and the
   primitives' datasheets by `simp`.
2. **Ordinary refinement.**  Use `Module.refines_φ_of_evStep`: simulate one input
   event, one output event and one internal rule at a time.
3. **The matrix.**
   - If the spec has no internal rules, use `refines_cm_of_refines_no_internals`
     and you are done.
   - Otherwise use `refines_cm_of_movers` and prove the mover facts, each about
     one port and one rule (`deq_moves_move`, `move_moves_enq`).
4. **Compose.**  Use `Design.refines_product` (or `refines_cm_product`,
   `refines_cm_addActions`, `refines_cm_hide`, `refines_cm_trans`).  Designs
   nest: `Pipeline.producer_impl` uses the pipeline design as a submodule.

## Limitations and next steps

- **Methods are submodule ports.**  A design's methods are the ports its rules
  do not use.  A Bluespec method that is itself an action, i.e. one external
  call that atomically calls several submethods, is not supported yet.  The
  closest existing construction is the atomic fan-out (`atomicMergeProduct`) on
  the `ek/sequentialization` branch.
- **No computation inside rules.**  A value flows along one connection.  To
  compute, put a function module in the body; to use one value twice, read an
  output that can be read twice (a register can, a FIFO `deq` cannot).  Guards
  are implicit: an action fires only if all its connections can.
- **Bridge scope.**  The bridge needs reads-before-writes matrices and only
  port × rule mover facts.  Specs whose internal rules interact with each other
  inside a batch would need internal × internal entries.
- **Graph-level integration.**  A design's body is a `Module`.  Lifting designs
  to `ExprLow`/`ExprHigh` with an environment, and connecting the rewriter's
  correctness to `⊑[cm]`, is future work.  `Connect.lean` is the first step.
- **Schedules.**  The semantics is the reference one: one rule per step.  Proving
  that a compiled schedule firing several rules per cycle refines it is future
  work, and is where the matrix between *rules* comes in.
