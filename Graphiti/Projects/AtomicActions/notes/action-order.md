# What does an action mean without a fixed order?

Design note. The semantics chosen here is implemented: see §6 and §7 for
what is proved and where.

## 0. Constraints

- **Modules stay unchanged.** A port is a relation `S → T → S → Prop`, and one
  port step is the smallest unit of behaviour.
- **No order fixed by hand**, and no built-in "reads see the old state" rule.
- **The conflict matrix (CM) is the foundation** of what an action means.
- **No clocks.** Actions are atomic steps that interleave.

Notation: `p(v)` is a step of port `p` carrying value `v`. `p;q` is the
sequential composition of two steps, as a relation on states with the values
fixed. A list of events fires with `evFires`.

## 1. The CM is a "may come before" relation

`cm p q` means: in one atomic step, a call to `p` may come before a call to
`q`. This is already its meaning in `⊑[cm]` (`Admissible` is `Pairwise cm`).
The usual Bluespec relations follow from it:

| `cm p q` | `cm q p` | Bluespec | in one step |
|---|---|---|---|
| ✓ | ✓ | CF | together, in either order |
| ✓ | ✗ | `p < q` (SB) | together, only as `p` then `q` |
| ✗ | ✓ | `q < p` | together, only as `q` then `p` |
| ✗ | ✗ | C | never together |

`cm p p` says whether `p` may be called twice in one step.

## 2. Where order comes from: shared state

Port relations are relational, but combining two of them can still hide an
order. Graphiti's own edge, `connect''` (`Core/Graph/Module.lean:106`, in Core
since 2024), is

```lean
fun st st' => ∃ mid v, ruleO st v mid ∧ ruleI mid v st'
```

This is a relational composition, and the input starts from the state `mid`
that the output produced. That is an order: which relation starts from the
other's result.

- **Separate state: the order is invisible.** If the two ports belong to
  different modules, the state is a pair `(a, b)` and each port leaves the
  other side alone. Output-then-input, input-then-output and "both at once"
  (`ro a v a' ∧ ri b v b'`) are the same relation. Relations on separate state
  have a canonical parallel composition.
- **Shared state: there is no "at once".** If both ports act on the same `a`,
  each gives its own new state (`ro a v a₁`, `ri a v a₂`), and nothing combines
  `a₁` and `a₂`. One relation has to start from the other's result, and the two
  orders can differ (register read-then-write ≠ write-then-read). The only other
  way out is extra structure on the state, such as "reads see the old state",
  which we rule out.

**This is why the CM is the foundation.** It supplies the missing parallel
composition on shared state. For each pair of ports of one module, it says
which composition "together" means, or that there is none. Nothing else needs
to supply order:

1. Calls to different modules compose in parallel for free (`CM.sum` is `True`
   across sides).
2. A connection is a **wire**: both ends carry the same value, with no order of
   its own. When its ends are on different modules, they compose in parallel.
   When both are on one module, the pair is just another same-module pair, and
   the CM orders it.

Side remark: for a self-loop edge, from a module to itself, Core's `connect''`
already makes an implicit choice (output, then input).

**Directed wires as an alternative (D).** A connection could also order
producer before consumer. Its only effect is on combinational loops (L8–L10):
with undirected wires (W), a loop becomes an equation on the value, with 0, 1
or many solutions. With (D), a loop is a cycle, so the action is void. See Q1.

## 3. Candidate definition

An **admissible order** of action `a` for `cm` is a list of its events where:

- (a) every pair respects `cm` (`Pairwise cm`), and
- (b) only under (D): every output event comes before the inputs it feeds.

The action's meaning is:

```
fire cm m a s s' := ∃ values, ∃ admissible order o, evFires o s s'
```

- **Void.** If no admissible order exists (a C pair, a cycle in the CM, or
  under (D) a cycle through wires), the definition gives the empty relation: the action never fires. No separate
  legality condition is needed.
- **`Schedulable`** becomes a check that an action is not void
  (`Action.Orderable`, with `fire_void_of_not_orderable`). It is a lint, not
  something the meaning depends on.
- **Obligation.** This is a theorem about a module and its matrix, not part of
  the definition. `Commutes m cm` says: every CF pair of ports of `m` commutes
  exactly (`p;q = q;p`). With it, all admissible orders give the same relation,
  because any two orders consistent with the constraints differ by swaps of
  adjacent unordered events (Mazurkiewicz traces).

## 4. Cases

**L1. Register: `read`, `read`.** Both orders are equal. CF, and the
obligation holds.

**L2. Register: `read`, `write`.** `read;write` reads the old value;
`write;read` reads the new one. They cannot be CF. Both orders are legitimate
matrices: `read < write` gives a normal register, and `write < read` gives a
"bypass register" (Bluespec's wire). Nothing is built in. Each register's
declared matrix decides, and that choice changes what an action means.

**L3. Swap: `r1.read → r2.write`, `r2.read → r1.write`, with `read < write`
registers.** The CM only requires each register's read before its own write.
Every such order gives the swap, for example
`r1.read(x), r1.write(y), r2.read(y), r2.write(x)`: the write to `r1` does not
affect the read of `r2`. Under (D), the extra edges `r1.read < r2.write` and
`r2.read < r1.write` change nothing.

**L4. Register: `write`, `write`.** The last write wins, so the order
matters. C: the action is void.

**L5. Two different modules.** Their calls commute exactly, so there is no
constraint.

**L6. Unbounded FIFO: `enq`, `deq`, with no value passed between them.** The
two orders agree when the queue is non-empty. When it is empty, `enq;deq`
succeeds (the value passes straight through) and `deq;enq` fails. So `enq` and
`deq` are not CF. The choices are `deq < enq` (a pipeline FIFO: the action
fails on an empty queue) or `enq < deq` (a bypass FIFO). If CF were declared
anyway, see Q2.

**L7. Two-place FIFO (Bluespec `mkFIFO`).** When empty, only `enq;deq` works;
when full, only `deq;enq` works. Bluespec calls them CF and fires both only
when both are enabled at the start. No single order reproduces this. Only the
"every admissible order" semantics of Q2 does.

**L8. Rotate: `q.deq → q.enq` on one FIFO.**
- CM `deq < enq` (pipeline FIFO): a rotate under both (W) and (D); it fails on
  an empty queue.
- CM `enq < deq` (bypass FIFO), under (W):
  - non-empty queue: `enq(v); deq` returns the head `h`, the wire forces
    `v = h`, so it is a rotate;
  - empty queue: `enq(v); deq(v)` holds for *any* `v`, and the queue stays
    empty. The value is arbitrary but nothing observes it.
- CM `enq < deq` under (D): a cycle, so it is void, even on a non-empty queue
  where (W) gives a sensible rotate. **(D) is too coarse here.**

**L9. Loop through two bypass registers (`write < read` each): the swap of
L3.** Write `a` for the value on `r1.read → r2.write` and `b` for the one on
`r2.read → r1.write`.
- (W): `r1.write(b)` comes before `r1.read(a)`, so `a = b`; likewise for `r2`.
  Any `a` works, and both registers end up holding it. Here the arbitrary value
  *is* observed: this is a real combinational loop
  (`r1.read < r2.write < r2.read < r1.write < r1.read`).
- (D): that cycle is in the order, so the action is void.
- The cycle spans two modules, so no pairwise check finds it.

**L10. Counter with a `pure` node, `p = pure (· + 1)`.**
- The CM of `pure`: `in < out`, `in`/`in` C, `out`/`out` C. This relies on the
  invariant that `p` is empty between actions: it is hidden, and every action
  that fills it also drains it.
- The action `r.read → p.in`, `p.out → r.write` has the unique order `r.read`,
  `p.in`, `p.out`, `r.write`, which gives `r := r + 1`.
- An action `p.out → p.in`: under (W) it is the equation `x = x + 1`, which
  has no solution, so it never fires; under (D) it is a cycle, so it is void.
  With `pure id` instead, (W) allows any `x`, but `p` stays empty, so nothing
  observes it.

**L11. Fan-out.** One `deq` value goes to two consumers. With one-to-one
connections this is two connections, so two `deq` events, so the queue is
dequeued twice. For a register it makes no difference (reading twice equals
reading once), so only outputs that change state show the problem. Two fixes:
a hyperedge (an input names the output call it reads from), or an explicit
`fork2` node; Q4 chooses the node. With it, `q.deq → f.in`,
`f.out0 → r1.write`, `f.out1 → r2.write` dequeues once and both registers get
the head (`fanOut_fire`).

**L12. `dup`: one value into `enq` twice.** Through a fork, this is two `enq`
events. `enq a; enq b` and `enq b; enq a` agree only when `a = b`, and a matrix
over ports cannot see values. So the natural matrix makes `enq` conflict with
itself, and then `dup` is void (`dup_void`). The current Pipeline producer
example becomes void under this semantics.
- If `enq`/`enq` is declared conflict-free anyway, `dup` enqueues the value
  twice (`dup_top`). Both orders agree here, because the fork gives both calls
  the same value. This is an instance of "CF means both orders are allowed":
  nothing requires `enq` to commute in general, and it does not.

**L13. Void vs. doing nothing.** As an internal rule, the empty relation and
the identity give the same behaviours, since identity is a stutter step. They
differ once methods can be actions: a void method must not be callable. So we
choose the empty relation.

## 5. Open questions

**Q1. Undirected wires (W) or directed wires (D)?** The two differ only on
combinational loops.
- (W): order comes from the CM alone, and a loop is an equation on its value.
  - Arbitrary values appear only when a loop has many solutions, and they
    matter only if they reach state (L9, not L8 or L10).
  - A separate "no loops" check is needed when lowering to hardware anyway.
- (D): loops are void by definition, but some meaningful actions are voided too
  (L8 on a non-empty bypass FIFO), and the order no longer comes only from the
  CM.
- Either way, fan-out (L11) is a separate question (Q4).
- **Chosen: (W).** Reasons:
  - It fits Graphiti's relational style (values are existential; modules may be
    nondeterministic).
  - The CM stays the only source of order.
  - An action's admissible orders (`Pairwise cm`) are exactly what the batch
    clause of `⊑[cm]` talks about, so congruence should be more direct.
- **Condition.** Loops need a separate *loop-free* check, defined with the
  directed view (CM order plus output-before-input on every wire). (D) survives
  as this analysis, not as semantics.
  - For designs lowered to hardware, (W) + the check rejects the same actions as
    (D). For example, the bypass-FIFO rotate of L8 is a loop, and hardware has a
    combinational path there too.
  - The gain is the separation: the meaning uses only the CM, and strictness is
    a property required only where needed (lowering, determinism).
- **Key theorem to prove:** on a loop-free action, (W) and (D) give the same
  relation. Then the choice never matters for well-formed designs.
- **Note.** `Commutes` makes the order irrelevant but does not make values
  unique (loops can allow several). "Deterministic" means `Commutes` plus
  loop-free.

**Q2. What does CF mean?** Current direction (revised): **CF means "both
orders allowed"; commutation is not mandated.**

- The meaning of an action is "some allowed order" (E). The CM stays what it
  already is in Lean: a "may come before" relation, with no side condition.
- `Commutes m cm` (every CF pair satisfies `p;q = q;p`, on reachable states) is
  an optional *property*. Theorems that need it take it as a hypothesis:
  - order irrelevance ("some order" = "every order");
  - one representative order per set of calls in refinement proofs;
  - action merging (later). Fusing actions `a` and `b` into one needs the
    fused order rearranged into "all of `a`, then all of `b`", and those swaps
    are commutations.
- Reasons:
  - Soundness (congruence, substitution, transitivity) never uses it.
  - Mandating it would add a side condition to every spec and design without
    making any theorem true that was not already.
  - It keeps nondeterministic-order specs (a merge) expressible.
  - Commutation rejoins the mover facts: a proof tool, not part of the
    interface. This is the original separation between the interface matrix
    and the mover matrix.
- Risk: a CF entry that does not commute silently means "either order". For
  example, FIFO `enq`/`deq` marked CF sometimes bypasses. Mitigations:
  library primitives come with `Commutes` proofs where true, and a lint flags
  CF entries without one.

Earlier direction, kept for the record: **CF means "commutes"**, mandated. A
pair may be marked CF only if `p;q = q;p`.

- **Consequence: "some order" and "every order" coincide.**
  - Two allowed orders differ only in how they arrange pairs the CM leaves
    unordered, which are CF pairs.
  - Any two allowed orders are connected by swaps of adjacent unordered events
    (linear extensions of a partial order; Mazurkiewicz traces).
  - Each swap exchanges a commuting pair, so the result is the same.
  - So the semantic choice between (E) "some allowed order" and (A) "every
    allowed order" disappears.
- **What remains is a rule on the CM:**

| Entry | Meaning | Obligation |
|---|---|---|
| `p < q` | together means `p;q` | none |
| C | never together | none |
| CF | either order | `p;q = q;p` |

Cases:

| Pair | Commutes? | Verdict |
|---|---|---|
| register `read`/`read` | yes | CF |
| ports of different modules | yes, always | CF (`CM.sum`) |
| counter `inc`/`dec`, no guard | yes | CF |
| bag `insert`/`insert` (self) | yes | CF |
| FIFO `enq`/`enq` (self) | no | C |
| unbounded FIFO `enq`/`deq` | no (empty queue) | `deq < enq` or `enq < deq` |
| FIFO `first`/`enq` | no (empty queue) | ordered |
| register `write`/`write`, equal values | yes, but the CM cannot see values | C |

- **Lost:** specs with a nondeterministic order (two `enq`s in either order);
  write them as a merge module instead.
- **Not lost:** Bluespec's two-place FIFO (L7). Graphiti modules cannot express
  it, and it is an implementation of the pipeline FIFO (`deq < enq`).
- **L12 (`dup`):** void, unless the action calls `enq` once.
- **Who carries the obligation: the spec only** (if mandated; now superseded by
  the optional property above, but the analysis still says where `Commutes` is
  useful).
  - Soundness needs no obligation at all. Congruence and substitution hold with
    the "some allowed order" semantics, for any matrix.
  - **Litmus: a bag implemented as a list.** The spec is a bag, where `insert`
    is CF with itself and commutes exactly. The implementation appends to a
    list: `insert a; insert b` gives `[a, b]`, the other order gives `[b, a]`.
    That is not exact commutation, yet it is a correct implementation
    (`φ` = multiset of the list). Requiring the obligation of every module would
    forbid it.
  - Refinement already gives the implementation everything that matters. Its
    two orders reach states that are both explained by the spec's single result
    (the spec commutes, so both orders have the same set of spec results). The
    implementation commutes "up to the spec" for free.
  - What the spec's obligation buys: designs written against the spec are
    unambiguous, and reasoning about them can pick any convenient order. That
    is where proofs are done.
  - Exact commutation of the implementation is optional. It gives only one
    thing: when proving `impl ⊑[cm] spec`, one representative order per set of
    calls suffices.
  - `⊑[cm]` does not change.
- **All states or reachable states?** Since the obligation is now on specs
  only, reachable states (of the spec under any environment) look sufficient.
  It should still compose: a reachable state of a composite projects onto
  reachable states of its parts, since each part only moves by its own steps.
  To prove.
- **Conjecture:** the obligation composes through product, hiding and adding
  actions, so it is proved only for primitives (§6).
- **Expected benefit:** if the spec satisfies the obligation, the batch clause
  of `⊑[cm]` should need only one representative order per set of calls. To
  prove.

**Summary: what a refinement `impl ⊑[cm] spec` requires** (if commutation is
mandated; with the revised direction, the `spec` row becomes "nothing
required; `Commutes` is an optional property")

| | Requirement |
|---|---|
| the matrix `cm` | one matrix, belonging to the interface and shared by both sides (needed for substitution: the same action must have the same allowed orders on both) |
| `spec` | every CF pair of `cm` commutes, on the spec's reachable states |
| `impl` | nothing beyond the refinement |
| the refinement | `⊑[cm]` as it is today: for every list of calls allowed by `cm`, if `impl` fires it atomically, `spec` fires the same list atomically (with internal steps before and after), ending `φ`-related; plus the usual clauses for internal rules and initial states |

The batch clause covers *every* allowed order, so whichever order `impl` uses,
`spec` matches it: `impl` needs no commutation. The spec commutes, so all those
orders give one spec result: each set of calls has a single meaning, and every
`impl` order maps into it.

**Q3. Void vs. a legality check.** Decided: void by definition, plus the check as a lint.
(2026-12-22: the check became part of a `Design`, and looks for a whole order,
not at pairs only: `Check.lean`, `methods.md` §8.)
- Void-by-definition keeps the meaning total.
- The check (no C pair, no CM cycle) is still useful as a lint, and to prove an
  action is not dead.
- The loop check of Q1 is not pairwise (L9), but the matrix itself stays
  pairwise; only the per-action check looks at the whole action.

**Q4. Fan-out: one output value feeding several inputs (L11).** Decided:
(F), see below.

- **(N) Nets.** Under (W) a wire is an equality, so the natural unit is a
  *net*: a set of port calls that share one value. An action is a list of port
  calls, each assigned to a net, and means
  `∃ value per net, ∃ allowed order, evFires`.
  - A connection is a net with one output and one input.
  - Fan-out is a net with one output and several inputs: one `deq` call.
- **(F) Fork node.** Keep one-to-one connections, and put Graphiti's `fork` in
  the action: `deq → fork.in`, `fork.out₁ → a`, `fork.out₂ → b`, with CM
  `in < outᵢ`. Fan-out is always explicit, as in Graphiti's graphs. The cost:
  a stateful node per fan-out, and an "empty between actions" invariant to
  prove in every example.
- Under (N), unusual nets get a meaning, like loops do:
  - a net with no output: its inputs receive an arbitrary value;
  - a net with two outputs: a guard that both produce the same value.
  As with loops, a lint (exactly one output per net) restricts them for
  lowering.
- **Decided: (F)**, with nets as a theorem.
  - (F) keeps actions as one-to-one connections. Every wire then has exactly
    one output and one input, so the unusual nets above cannot occur; loops
    remain the only unusual case.
  - It is Graphiti's own style: one-to-one edges, explicit `fork2`
    (`Core/Dataflow/Component.lean:118`; CM `in < out₀`, `in < out₁`,
    `out₀`/`out₁` CF, and they commute).
  - **Node elimination (proved).** A *transient* node is hidden, and
    every action that touches it fills and drains it, so it is empty between
    actions (`pure f`, `fork2`, ...). Such a node can be replaced by a constraint
    on values: `pure f` becomes `y = f x`, and `fork2` makes its three ports
    share one value (a net). So (N) is what (F) means, proved instead of
    assumed, and the "empty between actions" invariant is proved once per node
    (its datasheet), not per example. In Lean:
    - `fireEv_product` (separation): if the matrix constrains nothing across
      the two sides of a product, the product fires a bag of calls exactly
      when each side fires its own;
    - `pureNode_fireEv`, `fork2Node_fireEv` (datasheets): on an empty node,
      the calls fire exactly when the values satisfy the constraint, and the
      node is empty again;
    - `fireEv_elim`: the two together.
  - Two things the proofs showed:
    - **The node's own matrix hardly matters.** A datasheet only needs the
      matrix to *allow* the input first. The outputs cannot fire on an empty
      node, so no other order ever fires. The node may as well be declared
      all-CF.
    - **Transience is a condition on actions.** The datasheets assume that
      the action calls each port of the node exactly once. An action that
      calls only `p.in` leaves `p` non-empty, and the next action sees it.
      This is a lint, like the loop check (Q1): every action that touches a
      transient node uses each of its ports once.
- **Does (F) call earlier choices into question?** No. (W) vs (D) is about
  what a wire *means* (whether it orders its ends); (F) vs (N) is about a
  wire's *shape* (binary or hyperedge). They are independent.
  - Under (W), a node cannot recover (D)'s order: nodes connected by undirected
    wires never order calls across modules. For example, `b.read → n.in`,
    `n.out → b.write`, with `n = pure id`, is still the equation `x = x`.
  - Conversely, (D) cannot be undone by nodes.
  - So (W) remains a genuine choice about wires. The CM as foundation, CF as
    "both orders" and void-by-definition are unaffected.

## 6. Option (iii): CM at the leaves, theorems for composites

Proved in `Theory.lean` and `Design.lean`.

- **Leaves.** A primitive (`register`, `fifo`, `pure`) declares its matrix and
  proves `Commutes` once (`register_commutes`). A matrix without CF pairs gives
  `Commutes` for free (`Commutes.of_noCF`): a FIFO with `deq < enq` only.
- **Order irrelevance** (`Commutes.evFires_eq`): under `Commutes`, all allowed
  orders of a bag of calls have the same effect. Proof: the first call of one
  order can be moved to the front of the other past calls it is CF with.
  So an action is computed in one allowed order (`Commutes.fireEv_iff`,
  `fireEv_self`), not by enumerating permutations (`broadcast_fire`).
  Without `Commutes`, an action can be nondeterministic in its order
  (`twoDeqs_fire`: two `deq`s declared CF, either register gets the head).
- **Composites.** `Commutes` is compositional:
  - product, under the sum of the sides' matrices (`Commutes.product`);
  - a module's own property lifts to a sum whose own part is its matrix
    (`Commutes.sum_left`);
  - adding actions keeps it for the remaining ports (`Commutes.withActions`).
- **Separation along sums** (`fireEv_sum`): under `CM.sum m₁.owns cm₁ cm₂`, a
  product fires a bag of calls exactly when each side fires its own calls under
  its own matrix. Proofs about nested products go side by side, by `simp`.
- **Designs** (`Module.withActions cm m rules`): each action an internal rule
  firing it in some allowed order; its ports leave the interface.
- **Substitution** (`refines_cm_withActions`): `bi ⊑[cm] bs` gives
  `bi.withActions cm rules ⊑[cm] bs.withActions cm rules`, with **no
  schedulability hypothesis**. The first, fixed-order version of the layer
  (removed since) needed every rule to be admissible, because its fixed order
  might not be. Now an
  action that fires does so in an allowed order, which is exactly the kind of
  batch `⊑[cm]` transfers, and a void action is void on both sides. This is the
  payoff of Q3 (void by definition): schedulability becomes a lint.
  The old `⊑[cm]` needed no change: its batch clause never mentioned an order.
- **Directed wires are a matrix** (`CM.directed`): (D) is (W) under the matrix
  `cm` minus "an input before the output wired to it". So the CM stays the only
  source of order even for (D). (D) ⊆ (W) (`fire_of_directed`), and they agree
  when `cm` already orients every wire of the action (`directed_eq`), as for
  registers and pipeline FIFOs. With a bypass register, (D) voids the loop
  that (W) gives (`copy_bypass_directed`).
  - Open: (W) = (D) for loop-free actions in general (wires plus SB pairs
    acyclic, under `Commutes`). This needs a topological-sort argument.
- **Modularity** (`Examples/Chain.lean`). `chain m₁ m₂ o i` is the design
  with one wire from `m₁` to `m₂`. The only design proof is
  `chain_refines_queue`: two queues in a row implement a queue. Then
  `chain_queues` (two queue implementations in a row implement a queue) follows
  by substitution and transitivity. Pipelines of any shape follow in one line:
  three stages (`fifo3`), four as two two-stage pipelines (`fifo4`). The
  pipeline is also reused in a different design, the fan-out of L11
  (`fan_pipelined`), whose step is computed once on the simple queue
  (`fan_step`).
- **Methods as actions (later).** Once a design's methods can be actions, the
  design's interface matrix must be *derived* from its parts and its methods.
  Bluespec's rule for this (a method that reads what another writes comes
  first; two methods writing the same state conflict) would become a theorem
  about derived matrices, rather than a built-in convention.

## 7. Lean files

This is now the only semantics of the layer (build: `lake build
Graphiti.Projects.AtomicActions`), without `sorry`.  The first version, with
outputs fired before inputs, has been removed; its examples were re-proved on
this one.

- `Semantics.lean`: `fire` (some order allowed by the CM, undirected wires),
  `Commutes`, void-by-definition (`fire_void`), the orderability lint
  (`Action.Orderable`), separation (`fireEv_product`, `fireEv_sum`), node
  elimination (`fireEv_elim`), one wire across a product (`fire_wire`).
- `Primitives/Nodes.lean`: `pure f` and `fork2`, with their datasheets.
- `Theory.lean`: order irrelevance, compositionality of `Commutes`, directed
  wires as a matrix.
- `Design.lean`: `withActions`, substitution.
- `Connect.lean`: a graph edge is a one-connection action under any matrix
  that orients it (`withActions_single_eq_connect'`).
- `Examples/Chain.lean`: pipelines and their reuse (modularity).
- `Examples/Swap.lean`, `Examples/Pipeline.lean`, `Examples/Inbox.lean`: the
  examples of the first version, re-proved.  The pipeline and a queue replace
  each other in both directions (`queue_refines_pipe` via movers under
  `CM.outputsFirst`), and `dup` inside a producer enqueues the same value twice
  (`dup_fire`).
- `Examples/Litmus.lean`, the cases of §4:
  - L1: register reads commute (`register_commutes`).
  - L2: `r <= r` on a normal register changes nothing (`copy_register`).
  - L2/L9: `r <= r` on a bypass register stores any value (`copy_bypass`); with
    directed wires it is void (`copy_bypass_directed`), and on a normal
    register (D) and (W) agree (`copy_register_directed`).
  - L3: the swap on normal registers swaps in every allowed order
    (`swap_register`).
  - L4: two writes in one action are void (`twoWrites_void`).
  - L6: FIFO `enq`/`deq` marked CF do not commute (`fifo_not_commutes`).
  - L8: rotate on a pipeline FIFO (`rotate_pipeline`) and on a bypass FIFO
    (`rotate_bypass`).
  - L9: the swap on bypass registers is a loop, and both registers end up
    holding the same arbitrary value (`swap_bypass`).
  - L10: the counter through a `pure` node (`counter`).
  - L11: fan-out through `fork2`: one `deq`, both consumers get the head
    (`fanOut_fire`).
  - L12: `dup` through `fork2`: void if `enq` conflicts with itself
    (`dup_void`), two enqueues of the same value if not (`dup_top`).
  - L13: broadcast, three reads of one register, computed in one order thanks
    to `Commutes` (`broadcast_fire`).
  - L14: two `deq`s without a fork, `deq`/`deq` CF: dequeued twice, and which
    register gets the head is not determined (`twoDeqs_fire`).

The proofs about several modules (swap, counter, fan-out, dup, broadcast, two
`deq`s, pipelines) are `simp` with separation and the datasheets, then `grind`.

A practical point: `simp` cannot discharge a side condition through a
definitional unfolding (it reports "failed to assign proof"). So matrix
entries have propositional `simp` lemmas (`CM.sum_iff`, `CM.top_apply`,
`admissible_cons`, ...), and splitting nested products uses `fireEv_sum`,
which has no side condition.

## 8. Next steps

- (W) = (D) on loop-free actions, under `Commutes`: done, `fire_directed_eq`.
- Lints: orderable and loop-free are done, and required by `Design`
  (`Check.lean`).  Transient nodes used once: open.
- Methods as actions, and the derived interface matrix of a design: litmus
  cases and open questions in `notes/methods.md`.
