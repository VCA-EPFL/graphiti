# Methods as actions, and the matrix a design gets from its parts

Design note. Steps 1 and 2 are implemented (§7). It builds on
`notes/action-order.md`: (W) wires, the CM as the only source of order, void
by definition, optional `Commutes`, fan-out by `fork2` nodes.

## 0. Where we are

A design today is `B.withActions cm R`: a body `B` (submodules side by side),
internal rules `R`, and as interface **the ports of `B` that no rule uses**.
So every method of a design is one port of one submodule. Two things are
missing:

1. **A method cannot be an action.** Bluespec's
   `method Action enq(x); f1.enq(x); f2.enq(x); endmethod` is one external call
   that atomically calls two submodule methods.
2. **A design's interface matrix is given by hand.** When a design is used as
   a submodule, the outer design needs its matrix. `Chain` used `CM.top` and
   then *proved* `chain ... ⊑[CM.top] queue`. Nothing says which matrix a
   design has by construction.

## 1. Bluespec, as a reference

- A method's body calls submodule methods, like a rule. A method with an
  argument (`enq(x)`) passes it on; a value method (`first`) returns a value
  read from submodules; an `ActionValue` method does both in one call.
- For a module compiled separately (`(* synthesize *)`), bsc computes the
  annotations between its methods from the annotations of the submethods they
  call. Roughly: `m₁ CF m₂` when every pair of called methods is CF, `m₁ SB m₂`
  when every pair is CF or SB in that direction, `C` otherwise.
- Bluespec has clocks: rules and methods fire in the same cycle, so rules can
  also constrain methods. Without clocks, this part has no counterpart (M4).

## 2. Proposal

### 2.1 The interface is ports and a matrix

There is no separate notion of method. A design's interface is what any
module's interface is: **a set of ports, and a matrix on them**. Callers fire
ports in their actions, in an order the matrix allows. A Bluespec method is a
**set of ports, partially ordered by the matrix**, which callers fire together
in one action.

- `enq(x)` to two FIFOs: one input port.
- `first`: one output port.
- `ActionValue` `exch(x)` returning the old value: two ports, `exch_out` and
  `exch_in`, with `exch_out` before `exch_in` (M6). A caller's action fires
  both, back to back, atomically. "Together" comes from the caller's action,
  which already exists.

So what is new is only how a design makes **one port** out of an action.

### 2.2 A design port is an action with at most one open end

A **design port** `P` over body `B` is:

- an action `a` over `B` (wires between ports of `B`);
- either an **open end**, one port `q` of `B` not wired in `a`, which carries
  the port's value, or no open end, in which case `P` is a `Unit` input
  (decided).

Firing `P` with value `v` fires `a`'s calls plus the open event, in some order
the matrix allows:

```
P s v s' := ∃ vs, vs.length = a.length ∧ B.fireEv cm (open q v ++ a.events vs) s s'
```

where `open q v` is `[.inp q v]`, `[.out q v]`, or `[]` for a `Unit` port.
`q` and `a`'s ports leave the interface. It is still one ordinary Graphiti
port: modules stay unchanged.

- **Uniform.** A leftover port is a design port with an empty action. A rule
  is an action with no open end that nobody calls (internal). A `Unit` port is
  the same action, called from outside.
- **Fan-out of a value** goes through a node, as for rules (F).

### 2.3 The derived matrix

Write `calls P` for the ports `P` fires (its open end and `a.ports`). The
**derived matrix** is

```
cmD P Q := ∀ x ∈ calls P, ∀ y ∈ calls Q, cm x y
```

- **Why this one.** A batch `[P(v), Q(w)]` is `P`'s calls in an allowed order,
  then `Q`'s. To transfer it to `B_spec` (substitution), the concatenation
  must be admissible under `cm`. Inside each part it is; across them, that is
  `cmD P Q`.
- **The order inside a Bluespec method is derived too.** `exch_out` before
  `exch_in` follows from the register's `read SB write`; nobody declares it.
- **Default and stricter (decided).** `cmD` is the design's default matrix,
  sound by construction. A design may declare a stricter one (fewer pairs);
  that is always sound (`refines_cm.mono`). Separately, a design can be
  *proved* to meet a spec under a more permissive matrix
  (M8 vs `queue_refines_pipe`).

### 2.4 Nodes count like any submodule

Leaving nodes out of `calls P` is wrong in general (M10). A node is a
submodule with state and a matrix like any other, and `cmD` uses its matrix:

- A node used **inside one design port** (fully, by one step) returns to its
  state by the end of that step. Its natural matrix is `CM.top`, the one the
  litmus cases already use. It then imposes nothing on `cmD`. That is the
  answer "leave it out" gave, now a consequence, not a convention.
- A node whose ports are spread over **several design ports** holds a value
  between steps: it is real state. Its matrix must then say what it is: for
  example, a one-place slot (`in` before `out`, `in C in`). It constrains
  `cmD` like any submodule (M10).
- Each use of a fan-out is its own node instance, as each fan-out point is its
  own wire in hardware. One shared instance would make every two ports using
  it conflict.
- The "node used within one step" lint (`action-order.md` §8) tells the two
  apart. Node elimination (`fireEv_elim`) applies to the first kind.

### 2.5 Theorems to aim for

1. **Conservative.** Design ports with empty actions give `withActions`.
2. **Substitution with the derived matrix.** `B_impl ⊑[cm] B_spec` gives
   `D(B_impl) ⊑[cmD] D(B_spec)`, with no hypothesis on ports or rules. Designs
   become real submodules: the outer design uses `cmD` as their matrix.
3. **`Commutes` lifts.** If `B` satisfies `Commutes cm`, the design satisfies
   `Commutes cmD`: when `P` and `Q` are CF in `cmD`, both concatenations are
   allowed orders of the union bag (`Commutes.evFires_eq`). Caveat: nodes under
   `CM.top` do not satisfy `Commutes` (`out` before `in` fails). So this needs
   either `Commutes` up to node elimination or a weaker hypothesis. To be
   worked out.
4. **Inlining.** An outer action calling `P` equals the outer action with
   `P`'s calls inlined into the flattened body, nested ⊆ flat, with equality
   under `Commutes`.
5. **Optimality (conjecture).** `cmD` is the largest matrix for which
   substitution holds for every implementation of `B`.

## 3. Litmus cases

FIFOs are pipeline FIFOs: `deq SB enq`, `enq C enq`, `deq C deq`. Registers:
`read CF read`, `read SB write`, `write C write`. Nodes used inside one port:
`CM.top`.

**M1. Broadcast enqueue.** Body: `f1`, `f2`, a `fork2`. Port `enq`: open end
`fork.in`, wires `fork.out₁ → f1.enq`, `fork.out₂ → f2.enq`. Leftover:
`f1.deq`, `f2.deq`.

| before → | `enq` | `deq1` | `deq2` |
|---|---|---|---|
| `enq` | C (`f1.enq` twice) | ✗ (`f1.enq` before `f1.deq`) | ✗ |
| `deq1` | ✓ | C | ✓ (different FIFOs) |
| `deq2` | ✓ | ✓ | C |

The fork (`CM.top`) adds nothing. The derived matrix has a FIFO's shape.

**M2. Value method.** `get = r.read`: empty action, open end `r.read`. A
leftover port, renamed. `get CF get`.

**M3. Counter.** `get = r.read`; `inc`: `Unit` port, action
`r.read → pure(+1) → r.write`.

- `get` before `inc` ✓; `inc` before `get` ✗ (`write` before `read`);
  `inc` before `inc` ✗.
- Derived: `get SB inc`, `inc C inc`. Bluespec gives the same, here from the
  register's matrix alone.

**M4. A rule and a method on the same state.** Counter with
`rule tick: r.read → pure(+1) → r.write` and `get = r.read`.

- Derived: `get CF get`. The rule does not enter `cmD`: in a batch of the
  design's ports no internal step happens in between.
- Bluespec relates `get` and `tick` through the cycle. That relation comes back
  when actions are merged into schedules.

**M5. A port calling one submethod twice.** `put2(x)`: fork to `q.enq` twice.
Void under `enq C enq` (like L12, `dup_void`). The port exists but never
fires; `Action.Orderable` flags it.

**M6. `ActionValue` without coupling.** `exch(x)` returns the old value of
`r` and stores `x`.

- Two design ports: `exch_out = r.read`, `exch_in = r.write`, empty actions.
- Derived: `exch_out` before `exch_in` ✓, the reverse ✗.
- A caller fires both in one action and gets the old value, while `x` is
  stored. No new mechanism is needed.
- Calling only one of them is a plain read or write: harmless.

**M7. The inbox, explained by the derived matrix.** Ports `f1.enq` (slot) and
`f2.deq`. Derived: `enq C enq`. A design whose matrix allows two `enq`s per
batch cannot substitute the inbox for a queue. That is
`Inbox.queue_not_refines_inbox`, now visible from the matrices alone.

**M8. The two-FIFO pipeline.** Ports `f1.enq`, `f2.deq`. Derived: `enq CF deq`
(different FIFOs), `enq C enq`, `deq C deq`.

- This is more permissive than a single FIFO's `deq SB enq`, and it matches
  the behaviour.
- A derived matrix says what a design *is*. A refinement says what it
  *implements* (`queue_refines_pipe` needs `CM.outputsFirst`).

**M9. Nesting.** An outer design over M1, with
`rule twice: c.read → enq; c.read → enq`. Void: `cmD enq enq` is C. Inlined,
it enqueues on `f1` twice, void under the flat matrix as well.

**M10. `ActionValue` with coupling: why nodes cannot be left out.**
`incBy(x)` stores `r + x` and returns `r + x`.

- The result depends on the argument, so the input must fire first and the
  value must *wait* for the output port.
- Design ports:
  - `incBy_in`: open end `add.in₂`, action
    `r.read → add.in₁; add.out → fork.in; fork.out₁ → r.write`;
  - `incBy_out`: open end `fork.out₂`.
- The fork's `out₂` fires in a *later* step than its `in`. Between the two,
  the fork holds the value: it is state, not a wire.
- Leaving the fork out: `incBy_in` and `incBy_out` would share no submodule,
  so `cmD` would say CF. But `incBy_out` before `incBy_in` reads an empty
  fork, and a lone `incBy_in` leaves a value that the next `incBy_out`
  returns, stale.
- Counting it with an honest matrix (a one-place slot): `incBy_in` before
  `incBy_out` ✓, the reverse ✗, `incBy_in C incBy_in`. A lone `incBy_in`
  blocks the next one until the value is collected. That is a protocol,
  visible in the matrix.

## 4. Decisions

Decided:
- **Interface:** ports and a matrix. A Bluespec method is a set of ports,
  partially ordered by the derived matrix, fired together by callers (2.1).
- **No argument:** a `Unit` port (2.2).
- **Argument and result:** two ports fired in one action (M6, M10).
- **Nodes:** not left out. They count with their own matrix; nodes used
  within one port get `CM.top` and impose nothing (2.4).
- **Matrix:** `cmD` is the sound default; a design may declare a stricter one.

Open:
- **Q-M6. Must a method's ports be called together?** Partial calls are
  ordinary port steps. They are harmless without coupling (M6) and a protocol
  with coupling (M10). Options:
  - (a) Documentation: methods have no semantic role. Atomicity happens only
    if each caller fires all ports in one action.
  - (b) A lint on callers: an action that fires one port of a method fires
    all of them. It warns, but means nothing.
  - (a/b) **Methods are part of the interface contract, like the matrix.**
    - The interface is ports, a matrix, and a partition of the ports into
      methods (singletons by default).
    - The matrix says in which *order* calls may come. Methods say which
      *bags* are complete: if a bag fires one port of a method, it fires all
      of them. This is not pairwise, so it is not expressible in the matrix.
    - An action whose bag splits a method is **void by definition**, as an
      action that contradicts the matrix is (Q3 of `action-order.md`).
      Lint (b) is the check that the action is not void.
    - `⊑[cm]` gets the methods as a parameter: its batch clause ranges over
      admissible bags that are unions of whole methods. With singleton
      methods it is today's `⊑[cm]`.
    - So the module still has separate port steps, and modules stay
      unchanged. But every action, the only way a design calls a submodule,
      calls a method atomically or not at all. "A method call is atomic"
      becomes a property of the semantics, not a caller's discipline.
    - Reading alone is still possible: a design can export `get = r.read` as
      a method next to `exch = {exch_out, exch_in}`. Two design ports may
      share an open end.
    - Sub-choice: keep ordinary `⊑` (every single port step) under the batch
      clause, which reuses all current lemmas, or drop single steps of ports
      in multi-port methods, which admits more implementations (they need not
      behave well on partial calls) but changes the base refinement.
      **Chosen for investigation: keep.** Consequence below (§5).
  - (c) Enforce in the module: one port carrying the tuple of values. Under
    (W) a port's direction is only a label, so `incBy` can be one port
    carrying `(x, y)` with `y = r + x`. Callers then need nodes to build and
    split tuples.
- **Q-M7. `Commutes` with nodes (theorem 3).** Nodes under `CM.top` do not
  commute in the strict sense. The likely fix is to state `Commutes` up to
  node elimination, i.e. only for nodes used within one step.

## 5. Keeping ordinary `⊑`: refinement does not change at all

(Later, §7: the base of `⊑[cm]` became a weak simulation. The point of this
section, that methods do not restrict the batch clause, stands.)

With ordinary `⊑` kept, the batch clause should **not** be restricted to whole
methods either: methods constrain *actions* (void if split), and refinement
stays exactly today's `⊑[cm]`.

**Why the restricted batch clause does not fit with nesting.** A design port's
bag goes to each submodule as a separate sub-bag (separation, `fireEv_sum`).
For substitution, each sub-bag must be transferred to the spec.
- A sub-bag of one event is a single step: ordinary `⊑` covers it.
- A sub-bag that is a union of whole methods: the restricted clause covers it.
- A sub-bag of several events that splits a method is covered by neither.
  Example: a submodule `E` with methods `exch = {eo, ei}` and `get`, and a
  design port whose action calls `E.eo` and `E.get`. The design's method may
  well be complete (another of its ports calls `E.ei`), but its ports fire as
  separate steps, so one step splits `exch`.
- With the unrestricted clause, every admissible sub-bag is covered, whole or
  not. Substitution goes through.

**So the methods contract is:**
- an interface is ports, a matrix and methods (singletons by default);
- `fire` is void when the action splits a method of the module it calls;
- `⊑[cm]` is unchanged; spec and implementation have the same methods (part
  of the interface, like ports);
- substitution: the void check looks only at ports, so it is the same on both
  sides, and `refines_cm_withActions` carries over;
- well-formedness of a design (each of its methods, as a whole, calls whole
  submodule methods) is a lint, like orderability.

What is lost: implementations must behave well on partial calls and on
admissible batches that split methods, even though no action makes them. That
is the "drop" direction, left for when an example needs it.

**M11. Keep vs drop, on `incBy` (M10).**
- Spec: `incBy_in(x)` sets `r := r + x` and puts `r + x` in a slot;
  `incBy_out` takes it.
- Implementation: `incBy_in(x)` only stores `x` in a register `arg`;
  `incBy_out` computes `r + arg`, writes it to `r`, and returns it.
- On whole calls (`incBy_in` then `incBy_out`) both do the same.
- After a lone `incBy_in`, the spec has updated `r` and the implementation has
  not.
  - Without a `get` port, a simulation relation absorbs this
    (`(r, arg = x)` relates to `(r + x, slot = r + x)`): it refines under
    "keep".
  - With `get = r.read` exported, `get` after a lone `incBy_in` differs. It
    does not refine under "keep". Under "drop" it would, since a batch with
    `incBy_in` but not `incBy_out` splits `incBy`.


## 6. Orders: one notion, two questions, two places

Several "orders" appear in this note and in `action-order.md`. They are all
about the same operation, sequential composition of steps (`a ; b`), asked in
two places and with two kinds of question.

**Two places.**
- *Inside one atomic step*: the calls of one action, fired back to back with
  nothing in between.
- *Between separate steps* of a run: rules, port calls, interleaved, with
  anything possibly in between.

**Two questions.**
- *Permission* (a contract, chosen): which orders may be used?
- *Fact* (a property of the relations, proved): which orders give the same
  result?

| | permission (contract) | fact (proved) |
|---|---|---|
| inside one step | the **CM**: `cm p q`, "`p` may come before `q`" (register: `read` before `write`) | **`Commutes`**: CF pairs give `p ; q = q ; p` (`register_commutes`; fails for FIFO `enq`/`deq` marked CF, `fifo_not_commutes`) |
| between steps | **none**: every interleaving happens (rule `tick` and port `get`, M4) | **movers**: `a ; b ⊆ b ; a` (`move_moves_enq`), a proof tool for the bridge theorem |

- `Commutes` and movers are the same kind of fact: a mover is one direction,
  `Commutes` both directions, for CF pairs of ports.
- Calls to different submodules commute for free (separation). Order inside a
  step only matters for calls to the same submodule, and that submodule's CM
  governs it.
- The CM is permission only. "CF" does not promise that the orders agree;
  `Commutes` is that promise, and it is optional.

**Levels: the order between actions is the order inside a step, one level
up.** A design port is an action of the body, and a single call for its
callers. Inside an outer action, the order between two design ports `P`, `Q`
is "inside one step" again, now at the design's level. The derived matrix is
the formula that links the two levels: `P` before `Q` is allowed when every
call of `P` may come before every call of `Q` one level down. So there is one
notion of CM, applied at every level, and `cmD` computes the next level's from
this one's.

**Crossing from "between" to "inside": merging.** Two separate steps `a`,
then `b`, can be fused into one atomic step `[a, b]`. The effect is the same
relation `a ; b`. Only two things change: nothing can interleave any more, and
the fused step must be allowed, which is `cmD a b` computed over the two
actions' calls. Fusing only removes runs, so the fused design should refine the
unfused one. This is where a matrix between *rules* appears.
- Example: `tick` twice in one step needs `write` before `read` on the
  register: not allowed, so `tick C tick`, as in Bluespec.

**Bluespec.** Bluespec has one matrix for both "methods inside a rule" and
"rules in a cycle", because a clock cycle is one big atomic step containing
several rules. Its "rule ordering" is the "inside one step" row. Without
clocks, rules are separate steps unless merged, and the CM between rules only
appears through merging.

## 7. Implemented, and one finding

`Ports.lean` and `Examples/Methods.lean`, without `sorry`.

- `DPort`, `Module.withPorts cm meth B rules ins outs`: design ports (an
  action with at most one open end, or a `Unit` input), rules under methods.
  Only declared ports are visible; a leftover port is declared with an empty
  action (`evStep_withPorts_leftover_inp/out`).
- `evStep_withPorts`: a design port's step is its bag of calls, fired on the
  body in some allowed order.
- `CM.derived`: the derived matrix.
- `Methods`, `fireM`, `fireM_void`: a rule that splits a method is void.
  With every port its own method, the rules are those of `withActions`
  (`withPorts_internals_single`).
- `sim_batch_withPorts`: every batch of design ports allowed by the derived
  matrix carries over from an implementation of the body to its spec.
- `refines_cm_withPorts`: substitution, with no condition (after the decision
  below; first proved as `refines_cm_withPorts_of_no_internals`, for a body
  spec without internal rules).
- `Commutes.withPorts`: commutation lifts to the derived matrix (theorem 3).
  It needs the body's `Commutes`, so Q-M7 (nodes) is still open.
- Cases: counter (M3, `counter_matrix`, `counter_inc`), `exch` (M6,
  `exch_order`, `exch_call`, `exch_commutes`, `exch_subst`), methods
  (`split_void`, and `swap_via_exch`: a rule calling the whole `exch` method
  swaps two registers atomically).

**Finding: Graphiti's ordinary refinement is asymmetric.** In `comp_refines`,
the spec takes an *input* step first (internal steps only after it), and an
*output* step last (internal steps only before it). That shape fits a graph
edge, "output, then input": internal steps before the output, after the input.
A design port's bag can mix inputs and outputs in any allowed order, so the
spec may need internal steps on both sides. The batch clause of `⊑[cm]` allows
that; the single-step clauses do not. Hence full substitution is proved only
when the body's spec has no internal rules (`existSR` is then trivial), and
the general case is open. Options:
- (a) Keep Graphiti's `⊑` and add a hypothesis: the spec fires the bag of each
  input port without preparation, and of each output port without tidy-up.
- (b) Base `⊑[cm]` on weak simulation (internal steps before and after every
  step), which is what the batch clause already says. `⊑` still implies it,
  but it is no longer equivalent to `⊑[⊥]`.
- (c) Classify design ports by their bags: a port whose bag has no output of
  a submodule with internal rules may be an input, and so on.

**Decision (2026-12-21): (b).** `comp_refines_cm` no longer extends Graphiti's
`comp_refines`. Its clauses:
- `internals`: an internal step of the implementation is matched by internal
  steps of the spec;
- `batch`: an admissible batch is fired by the spec with internal steps before
  and after it.

A single event is a batch, so every port gets internal steps on both sides.
What changed:
- `refines_cm_withPorts`: substitution for design ports, with no condition.
- `rot_subst` (`Examples/Methods.lean`): a rotating queue (`rot`: `deq` wired
  to `enq`) on one queue implements the same design on the two-FIFO pipeline.
  The pipeline has an internal rule, and `rot` cannot fire on it before `move`
  (`rot_pipe_blocked`): the spec prepares before an input.
- Congruence, the bridge and every example were re-proved unchanged in
  statement. Two lemmas about Graphiti's `⊑` became unused and were removed
  (`refines_φ_hide`, `refines_φ_addRules`).
- What is lost: `refines_cm.to_refines` (`⊑[cm]` gives `⊑`) is false now and
  was removed. `⊑` still gives `⊑[⊥]` (`refines_cm_bot`); the converse fails
  (`Litmus.lazy_refines`, `Litmus.lazy_not_refines`). Results stated with `⊑`,
  such as the graph rewriter's correctness, no longer apply to `⊑[cm]`
  directly.

## 8. Is the design right? What we tested (2026-12-22)

**The weak base is necessary.** `rot` only shows that the spec may need `move`
first. The real counterexample is `armed_design_not_refines`: the body refines
its spec for `⊑`, a design around it does not. And `refines_cm_edge` makes the
link precise: `⊑` gives `⊑[cm]` for the matrix of one edge.

**The pairwise lint was too weak.** `Action.Orderable` accepts a cycle
`a < b < c < a`, which is void (`cycle_orderable`, `cycle_void`). The right
check is that some order exists: `CM.HasOrder`, decided by a greedy search
(`CM.hasOrder_iff`). A `Design` must prove it for its rules and its ports.

**A larger example** (`Examples/Cpu.lean`): a processor whose rule makes ten
calls to five modules, on a register file implemented with a write buffer and
either bypassing or a scoreboard.
- Modularity works: the hazards are handled once, against the register file.
  The processors follow by substitution, one line each.
- Proofs scale as long as modules stay folded behind `simp` datasheets:
  separation turns the ten calls into constraints on values, without listing
  orders of ten calls.
- The derived matrix is a safe default, not the best matrix. It forbids `wr`
  before `rd`, which the bypassed register file supports, because it refines a
  spec without internal rules. A module's matrix should come from its spec.
- Mover proofs were not needed, so this does not test how they scale. That
  needs a spec with internal rules.
- Refinement is safety only: a register file that never answers also refines
  the spec (`stuck_refines`). The order check rules out actions void by the
  matrix, not rules blocked by the state.

## 9. Several rules per instruction, and movers at scale (2026-12-22)

`Examples/PipelinedCpu.lean`: `issue`, `exec`, `commit`, 11 components, with
several instructions in flight and a scoreboard.
- **Lockstep needs no mover** (`refines_cm_of_lockstep`). If every port event of
  the implementation is matched by that event alone, all matrices hold, even
  when the spec has internal rules. Pipeline ⊑ atomic processor ⊑ instruction
  set are of this kind.
- **Movers are needed when a port of the implementation does what the spec does
  in rules.** Instruction set ⊑ pipeline is of this kind.
- **They scale** (`Movers.lean`). A mover fact about a rule reduces to its calls,
  and calls of different components always move. Of 48 (call, port) pairs, only
  the `deq`/`enq` pairs on a shared queue need a proof, and it is one lemma.
- **The matrix is where latency shows**: the instruction set does not implement
  the pipeline if `in` may come before `out` in one step
  (`isa_not_refines_pipelined`).

**Wires.** One semantics, undirected. `fire_directed_eq`: on loop-free rules,
directed wires mean the same, if the body commutes. `Design` requires loop-free
rules. Open: bodies with nodes under `CM.top`, which do not commute (Q-M7).

**Back to `⊑`** (`Traces.lean`). `⊑[cm]` does not give `⊑` in general, but it
does when the spec has no internal rules (`refines_cm_iff_refines`), so
`pipelined ⊑ isa` holds in ordinary Graphiti. For every spec it gives inclusion
of traces, so the weaker definition loses no safety property of traces.

## 10. One action per submodule, as in Fjfj (2026-12-23)

Fjfj (PLDI 2025) lets a rule make any reads and at most one action on each
submodule, and aborts it otherwise. Its simulation has one case per method.

- **It is a matrix here**: `CM.readsBeforeWrite`, for modules whose outputs are
  pure reads and whose inputs are the actions. The language does not change.
- **Proved** (`PerMethod.lean`): one simulation case per method gives
  `⊑[CM.readsBeforeWrite]`, and `⊑`. The converse fails (`lazy_not_per_method`).
- **`⊑` alone is not enough**, even without actions: two reads in one rule can
  see two states of the spec (`torn_refines`, `torn_not_refines_cm`). The
  per-method cases ask one spec state to answer all reads.
- **Direction agreed:** make this the default matrix, and let a module declare a
  richer one (bypass, several `enq`s) with the extra proof.
- **The default is attached to parts** (`Part.lean`): `{ mod := m }` gets
  `CM.readsBeforeWrite`, `p ∥ q` combines the matrices. A richer matrix is one
  field: `{ mod := m, cm := .outputsFirst }`.
- **`queue` and `tick`** (`Primitives/Queue.lean`): `first` is a pure read, `deq`
  a `Unit` input. A rule calls `deq` by wiring `tick` to it.
- **Tried** on the running total (`Examples/RunningTotalDefault.lean`): the
  matrix disappears from the design; the proof stays about as long.
- **Not done:** the other examples and the tutorial still pick matrices by hand,
  and a design's own matrix is still the derived one. Reads with an argument use
  an input port, and are not covered.

## 11. Lowering to a netlist

**Decided**: no compiler.  A model writes the netlist and its proof, following a
skill, and Lean checks them.  Everything stays in Lean, down to an RTLIL value.

What has to be right is then the statement, `Lowers`.  Each part of it rules out a
netlist that would otherwise pass (`Examples/LoweringCheats.lean`):

| Part | Without it |
|---|---|
| `clocked` | a register clocked by a data wire: the meaning of netlists ignores clock pins |
| `runs` | contradictory equations: no execution, so every statement holds |
| progress of inputs | a circuit that is never ready |
| progress of outputs | a circuit that accepts everything and never outputs |

- **One channel per method group.**  `first` and `deq` are one output channel: a
  design port whose open end is `first` and which also fires `deq`.  Nothing new
  was needed.
- **One cycle is a sequence of rules and calls.**  The proof chooses when the rules
  fire.  The order of the calls comes from the matrix (section 12).
- **Progress is stated against the design**, not the spec: `⊑` says nothing about
  progress, so it cannot be carried over.
- **Optional**: that `valid` stays up until `ready` (`Lowering/Steady.lean`).  It is the
  condition used on the branch `latencyInsensitive`.

## 12. Joining netlists

**Question**: the handshakes of a cycle happen at once.  When two circuits are linked,
which order between ports did each proof assume, and do the two agree?

**Decided**: the order comes from the matrix, and from nowhere else.  The alternative was
a fixed "outputs before inputs".  So the contract takes the matrix: a cycle must follow the
module in every order that the matrix allows, and there must be one.

| Case | Result |
|---|---|
| Chain, matrix leaves `in` and `out` free | an order exists |
| Ring, matrix leaves them free | an order exists; what fails is `wellFormed`, if `ready` goes around through gates |
| Ring, both need `out` before `in` | no order (`ring_no_order`) |

So there are two separate checks.  `CM.OneOrder` is about the order of ports, on matrices.
`wellFormed` is about loops of gates, on the netlist.

- **A link is a rule** that fires both ends, so the joined module is a `withActions` like
  any other, and its matrix is computed (`CM.joined`).
- **Specs are enough.**  `Sound.spec` passes a netlist from a design to its spec, so a
  join never looks inside either side.
- **Rules that call several parts** (`Lowering/Rules.lean`).  A link is the smallest such
  rule, so the same check on orders applies, with the calls of a rule as one place.

  There are then two matrices.  The one of the design orders the calls *inside a rule*.
  The ones of the circuits order the *rules inside a cycle*, and they depend on the
  hardware, not on the spec.  Example, the processor with queues of one place:

  | Part | Its circuit needs | So |
  |---|---|---|
  | queues `d`, `e` | `deq` before `enq` | `commit`, `exec`, `issue` |
  | plain memory | `rd` before `wr` | `issue`, `commit`: no order left |
  | memory with a bypass | `wr` before `rd` | `commit`, `issue`: agrees |

  This is the choice between a plain and a bypassed register file in Bluespec, with the
  same consequence.  The one-netlist version escapes it with an argument about data (the
  scoreboard: `issue` and `commit` never use the same register), which no matrix can say.
- **The gates that fire the rules are generated** (`Lowering/Schedule.lean`), and proved
  right once.  A rule fires when all its calls can happen and no more urgent rule that
  shares a call fires.  So there are two orders, as in Bluespec: *urgency*, the order of the
  list, which says who fires when only one can; and the order of the matrices, which says
  how the rules that do fire are read.
- **Rules that share a call need no order**: the gates never fire both in one cycle.  Before,
  the check on orders rejected them, since each `enq` had to come before the other.
- **The matrix of the result is computed** (`CM.exposed`).  For the processor, `out` comes
  before `in`, although the design allows both orders: the queues of one place show.
- **Decided: no progress for now.**  `Sound` is `Lowers` without progress.  The progress
  of one side assumes that its neighbour takes and offers, which is what the other side
  has to prove, so joining them needs a weaker assumption or an argument on time.

## 13. A real processor (2026-12-24)

`Examples/Cpu.lean` has no program counter, no branch and no load.  The plan to replace it
follows section 8.1 of the Fjfj paper ("Making Concurrent Hardware Verification Sequential",
PLDI 2025), in two steps.

**Step 1, done: one instruction at a time** (`Examples/Rv32/`).  The spec is `multicycleRV32I`,
and only the core is described: the two memories are outside.  Findings:

- **Guards.**  `exec` and `request` both call `ib.recv` and `x.rd`, and the instruction decides
  which one fires.  So a rule of a `Schedule` can wait for nets that the data path computes.
- **Data that is chosen.**  `exec` and `finish` both write a register.  The multiplexer needs
  that they never fire together: `Schedule.exclusive`, since they share a call.
- **Order.**  The register file reads before it writes, and no rule has to see the write of
  another one in the same cycle.  So a plain memory is enough.

**Step 2, done: a pipeline.**  It fetches before it knows the next program counter, and may
load early.  The requests seen by the memories are then not those of `multicycleRV32I`.  As in
the paper, the memories go inside the system, and only the devices (MMIO) stay visible.  The
generalized spec (`Spec.lean`) has load buffers: they send loads at any time and address,
**keep** the answers, and serve them to the multicycle core.  The proof splits:

- `pipeline ⊑ generalized`, about the pipeline only: `pipeline_refines`, done;
- `system generalized ⊑ system simple`, once for all pipelines: `valid`, done.

`generalizedRV32ISpec` (used for SERV) drops the extra answers, so it cannot say that an early
load is used.  It stays as it is; the new spec reuses the core, the decoder and the ALU.

| | Program | Early load | | `SpecCases.lean` |
|---|---|---|---|---|
| A | `ld a; ld b` | both sent before an answer | allowed | a run |
| B | `st b; ld a`, `a ≠ b` | `ld a` before `st b` | allowed | a run |
| C | `st a; ld a` | `ld a` before `st a` | its answer is never used | in every state |
| D | `ld a; st b` | `st b` before the answer of `ld a` | cannot happen | in every state |

**Decided for C:** a store to `a` discards every load of `a` that is kept or has no answer.
The core then needs a new load.

Choices made while writing it:

- **The core does not wait for a store.**  The memory runs requests in order, so nothing can
  overtake the store.  The answer to a store is dropped.
- **A kept word can be used more than once**, until a store to its address.
- **An early load may use any address, even that of a device.**  It goes to the data memory,
  never to the `mmio` ports, so no device sees it.
- **Two memories**, as in the paper: a program cannot change itself.
- **The order between `dbus` and `mmio` is free.**  A device may see a request before the
  memory has run an older store.  This would matter for a device that reads the memory.
- D is more than the first pipeline needs.  To allow it, the core would have to go on with
  a load that has no answer.

**The pipeline** (`Pipeline.lean`): eleven rules, four stages.  Findings:

- **No epoch.**  The program counter unit knows the address of the next instruction to run,
  `want`.  An instruction is on the wrong path when its address is another one.  So there is
  no invariant about epochs, and the guess can be any address: a better predictor would not
  change the proof.  The cost is a comparator of 32 bits.  An instruction that was fetched
  before a jump can even run after it, if the jump goes there.
- **Any fetched instruction may be lost** (rule `lose`).  So a circuit may note an epoch with each
  fetch and drop the old ones before `decode`.  The proof does not say when it does this, and
  needs nothing about epochs.
- **`fill` may keep a word that is not yet the value**, and says so.  `e` keeps what is left to do.
  So a long shift does its last part at commit, and only an instruction that needs it waits.
- **The scoreboard is in the register file.**  `rd` reads and announces a write, `fill` gives its
  value when the instruction has run, `wr` does the oldest one, and `skip` takes back the
  announcement of an instruction on the wrong path.  `rd` answers with the value of the last
  write, so an instruction rarely waits for the ones before it.
- **`d` holds what an instruction does**: its result, its next address, its request.  A rule has
  no clock, so the design does not say when this is computed, and the circuit is free to do it
  in the next cycle (see below).
- **A load waits for an older store to the same address**, in the queue `e`.  This is what
  makes case C harmless: when a store commits, no load of its address is in flight, so
  `generalized` has nothing to discard (`no_load`).
- **The invariant quantifies over the writes in flight.**  "Whatever the older instructions
  write, this is what this one leaves to do" (`Flow`).  The scoreboard is only needed when an
  instruction reads its registers.
- Refinement would also hold for a processor that does nothing, so `Pipeline/Cases.lean` has
  runs of the design.

**Its netlist** (`Pipeline/RTL.lean`).  Findings:

- **The order of a cycle goes from the last stage to the first**: a commit, then the rule that
  runs an instruction, then `decode`, then `fetch`.  Each stage refills in the cycle that
  empties it.  `rd` comes after `wr` and `fill`, so an instruction is decoded in the cycle in
  which the one before it computes its operand.
- **`e` refuses a load while it holds any store.**  The design asks for
  less, but the queue would then compare addresses that are computed late in the cycle.
- **One order for each part is enough.**  `CM.line` gives the matrix of a list of methods.
  With it, the whole order is checked by `check_order` before any gate is written.
- **`mmio a` is bit 31 of `a`.**  The design is proved for every choice; the netlist needs one.
- **Do not make a gate depend on who fires, if a weaker fact will do**: such a net depends on
  the `ready` of every part that the rule calls.  This can be slow, or a loop of gates.
- **A circuit may keep operands where the design keeps a result.**  The queue `d` of the netlist
  has 284 bits: operands, addresses computed early, and control bits.  `Micro.token` says what the
  instruction does, as a function of these bits, and it is the abstraction function of the
  queue: `Queue.rtl_tracks` holds for any.  So the arithmetic moves from `decode` to the next
  cycle without a change in the design.  `Decode.decode_eq` and `Execute.steps` are the two
  halves of the proof, and neither looks at the other.
- **Compare early.**  `p` compares the address of the coming instruction with every value that
  `want` can get, in the cycle before it is needed.  `drop` or `exec` is then chosen by a register.
- **One adder and one shifter in the ALU.**  A 34-bit `$add` gives the sum, the difference and
  both comparisons: its lowest bit makes the carry, its top bit is "less".  The shifter goes to
  the right, and `sll` reverses the bits before and after.  `Alu.cells_eq` kept its statement,
  so nothing after it changed.  Mapped by Yosys 0.72 to Xilinx 7-series (`synth_xilinx`, only to
  measure): the ALU alone went from 468 to 335 LUTs and from 22 to 9 CARRY4, the pipeline from
  about 1650 to about 1450 LUTs (the mapper varies by 2 or 3 %) and from 62 to 49 CARRY4, with
  1009 registers and 12 RAM32M.
- **Control without priorities.**  `Schedule.gates` computes "this rule fires, and no more urgent
  one does".  When two rules exclude each other because of what they look at, this is a waste of
  gates on the slowest path.  `Covers` lists the pairs that never fire together and the rules behind
  each request; `decide` checks that nothing is missing, and `Pipeline/Control.lean` proves the pairs.
- **Guesses need tests.**  The design allows any guess, so a wrong predictor is still correct.  One
  wrong net in a predictor cost 38 % more cycles, and no proof could fail.  Count cycles.
- **Speed, measured and not proved.**  Eight small C programs, with memories that answer in the
  next cycle, on the exported netlist; the clock is for ECP5, speed grade 8, placed and routed by
  nextpnr.  Medians, because two placements of one netlist differ by up to 13 %.

  | | no forwarding | forwarding | now |
  |---|---|---|---|
  | cycles, geometric mean | 50792 | 35021 | 33496 |
  | clock | 68 MHz | 115.2 MHz | 133.6 MHz |
  | clock, muxes placed in slices | | | 140.5 MHz |
  | time | 750 µs | 304 µs | 251 µs, or 238 µs with slices |
  | LUT4 | 2227 | 3275 | 3288, or 3053 with slices |
  | placements | 3 | 6 | 12 |

  "Muxes placed in slices": a script outside of Lean replaces trees of two-way multiplexers by the
  slices of ECP5 (two LUT4 and one PFUMX), because the mapper often cuts them in two.  It is not
  proved; the result ran the same programs in the same cycles.  It was not tried on the older netlists.
- **What the ECP5 rewards.**  Three quarters of the slowest path is wire, so count hops, not gates.
  One slice computes a choice of four, or `c ? f : g` with `f` and `g` of four inputs: a choice
  and the inversion for a subtraction take one hop.  Let the signal that comes last choose
  between two results at the end.  The slowest paths
  are now in the forwarding, the predictor and the port to the data memory, all about as long.
- **Names of cells must be different.**  The proofs see a list of cells and do not need it, but
  a file keeps one cell for each name.  The rule `loaded` and a multiplexer had the same name.

**Two instructions per cycle** (`Dual/`, `rtl_correct`).  The netlist is written as equations (`Lowering/Lines.lean`), and
proved against `generalized` itself, with no atomic design in between: the stages of this circuit are not rules of a design,
so a design in the middle would have been the same proof twice.  Findings:

- **A rule that fires twice needs nothing new.**  A cycle is a sequence of steps of the specification, and `run an instruction`
  occurs in it twice.  Only the port of the instruction memory needs a new node, `wide`: one handshake for two words.
- **When does the specification run an instruction?**  When it leaves the execute stage, not when it writes its register.
  Then the registers of the specification are `after …`, a function of the banks and of the last two stages, and forwarding is
  the statement that an operand is `after …`.  Loads and devices run when the answer comes, and take the younger
  instruction of the pair with them.
- **The circuit fetches from a guess**, so its invariant is a chain: each instruction starts where the one before it was
  guessed to go.  A wrong guess cuts the chain, and `decides` says that the circuit knows the right place.
- **A jump to an address that is not a multiple of 4 stops the circuit for ever.**  The specification stops too: its fetch
  never finds such a word.  This is allowed, because the theorem says nothing about progress.
- **The proof found an error that all tests had missed**: `ibus_resp_ready` was 1 when nothing was asked.  The memories of the
  tests never answer without a request.
- **Speed**: 23714 cycles and 119.6 MHz (median of 12 placements; muxes placed in slices as above), so 198 µs against 238 µs.
  6649 LUT4 and 1465 registers.  The second instruction costs 15 % of the clock and saves 29 % of the cycles.
- **A faster clock with the same proof** (`Dual/Fast.lean`, `fast_correct`).  The registers and the cycles stay; some wires have other
  equations, and `Fast.implies_old` shows that these imply the old ones.  So nothing about processors is proved again.
  With one flow for both, medians of 24 placements: 123.9 MHz for the old equations and 132.5 MHz for the new ones, 6380 and 6291 LUT4.
  The time is 179 µs.  From 198 µs, a third of the gain comes from the flow (`measure/map.sh`, not proved) and two thirds from the equations.
- **What helped**: the late signals (`leave`, `moves`, `bad`, the word of the memory) go into the last gate, and both cases are ready before;
  the two operands that read the same register share a port of the memories; the comparison of a tag in two steps; tables that
  the mapper sees with their delay.
- **What did not**: wider comparisons, tables for the legal instructions, `leave` computed directly for each reader, another shifter, and the sum
  going to the operands without the other results.  Each gave less than two placements differ by, so they were dropped before the proof.
- **What limits it now**: an operand, the 32-bit adder, one or two gates, then the operand registers or the address of the data
  memory.  60 to 75 % of this path is wire.  Other equations do not remove it; only other registers would, and these cost cycles and a new proof.
- **With its memories** (`Closed.lean`, `Pipeline/Memories.lean`, `Dual/Memories.lean`).  `withMemories` are the executions of a netlist in which the
  wires of the two memory ports behave as the module `memory` of `System.lean`; only the wires of the devices stay visible.  The processor with
  its memories then runs one instruction at a time (`rtl_with_memories`, `fast_with_memories`).  What is assumed about the memories: they answer in
  the order of the requests, after any delay, and a request is not answered in the cycle that takes it.  A port with two words asks the memory for
  `a`, then for `a + 4`.  The order inside a cycle is that of the matrix (answers before requests), so nothing new had to be assumed.
  `rtl_memories_exist` and `fast_memories_exist` show that such executions exist, for every timing.
- **The file for Yosys** (`Lowering/Text.lean`, `Lowering/Print.lean`, `Files.lean`).  The JSON parser of Lean is `partial`, so nothing can be proved
  about it.  `Text.lean` has a small printer and a total reader, and `J.read_print` holds for every value.  The meaning of a cell comes from the
  function that this repository already used to import files of Yosys (`decodeCellSpec`), so the printer is checked against the reader that
  the other proofs trust.  Two things change on the way, and `numbered_valid` says that they mean nothing: cells get distinct names, and a memory with one
  write port gets an explicit priority mask.  A few names of nets help the mapper; they are in another file (`hints.json`), outside the proof.
- **The parts of the ECP5** (`Ecp5/`, `Pipeline/Mapped.lean`, `Dual/Mapped.lean`).  Yosys maps the netlist, and the kernel compares the result with the
  proved netlist.  Both become one list of gates with four inputs (nodes), in two big numbers, so that the kernel reads a node with a shift.  An
  untrusted program (`find.py`) guesses by simulation which nodes are equal, and which register is which.  Each step of the proof is one equality:
  a truth table over at most 12 nodes (20 in a few steps) that are already known.  The registers are equal by induction over time, and the
  small memories bank by bank.
  *Why not LRAT*: the steps are small, so a table is shorter than a proof by clauses, and the kernel computes it with a few operations on
  big numbers.  Five cones in each processor have too many inputs for a table; for these, `find.py` adds the gates of a decision diagram, and each one is a small step.
  *What the kernel likes*: numbers built in rows of 256 nodes, because each change copies the whole number; the proved netlist as a literal, because
  computing `fast` takes 24 s each time; and one theorem after the other (`Elab.async false`), because all at once need 29 GB.
- **Place and route** (`Dual/Placed.lean`, skill `ecp5-place-route`).  The proof reads the text of the chip, so any tool or hand may place it.
  A floorplan from the data flow, exchanges of cells and a router that knows the exact delays give 146 MHz, and the same from nextpnr's placement 151 MHz, against 120 to
  132 MHz for nextpnr.  Fan-out costs little by itself; what costs time is many ends that need good wires in one place.  The proof found that nextpnr forgets the
  constants of block memories when it reads a design again: a chip that would have been wrong.
- **What is not proved**: progress; the clock of the whole chip; and the bitstream.
