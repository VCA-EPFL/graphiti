# CFG to DFG translation: evaluation and todo list

Written on 2026-10-22 against commit `6fde142` (`Add proof of joincommcorrect`).

The evaluation is based on reading the four files of this project, building them with
`lake build Graphiti.Projects.CFG.Test` (Lean `v4.34.1`, mathlib cache from `make setup`), installing the oracle with
`make bin/graphiti_oracle`, and running the pipeline that is commented out at the bottom of `Test.lean` on the GCD
example and on a second small program. Section 7 lists the exact commands.

## 0. Update of 2026-12-26: semantics and correctness

Sections 1 to 7 describe the project before this update. Decisions D1 (option B), D2 and D3, and items 14, 16 to 18, 20
and 21 of the todo list are done. Items 15, 19 and 24 are done with the limits described below. The semantics of the
dataflow components in `Graphiti/Core` did not change.

**Semantics** (`Semantics/`). `RTL.lean` has the small-step semantics of an instruction, following CompCert's `RTL.v`.
`Token.lean` defines `sem`, the meaning of every node. A token of the CFG is a whole `State` (stack pointer, registers and
memory), and the node that holds it plays the role of the program counter. An instruction may refine undefined values,
and anything may follow if it is stuck (`Instruction.Emits`), because an operator of the DFG always computes some value.

**Correctness.** `lowerToDFG_correct` (`PipelineCorrect.lean`): the graph that the five stages produce refines the CFG. The
oracle is not trusted, because every rewrite that it can return is sound. `lowerToDFG_returns`: every value that this
graph returns is a result that the RTL function reaches. The assumptions are the executable tests `check` and
`Labels.check`. They hold for GCD (`Example.lean`, `GraphitiTest/Projects/CFG.lean`).

**Changes to the translation.**

- `rw_noteq` and `rw_eq` are unsound, see `MoveRWCounterexample.lean`: their right-hand sides can output before the
  other input has arrived. `move_rw` uses `rw_bypass` instead, which keeps the read. The final GCD graph therefore has
  26 nodes instead of 21.
- Nodes are annotated with types, tuples with sizes, and pure nodes with a function (`Fn`). The predicates of the
  rewrites check that the annotations agree.
- `Ireturn` has an output port, `SplitSinkLeft` uses its own graphs, and the sizes in `normalize_loop_rw` are computed.

**Command line.** `graphiti-cfg` (`CFGToDFG.lean`) reads the JSON that `ccomp -drtl` prints, translates one
function and prints the DFG, see `docs/content/reference/cfg-cli.md`. `Function.toCFG` (`Frontend.lean`) runs `check` and
`Labels.check` on the graph, so `lowerToDFG_returns` applies to what is printed. This does item 8 and most of item 9:

- `lowerToDFG` takes the path of the oracle, and nothing is printed to stdout during the translation.
- Stages 3 to 5 keep the graph if they do not match, so functions without a branch are translated as well.
  A match whose pure region is not closed, such as a loop that contains a branch, does not count.
- The `ToString` instances of operations and conditions are total, and a pure node prints its function.

**Reducing pure regions.** `generatePure` turns a region into a single pure node. It used to move all forks to the input of
the region, and then to ask the oracle for rewrites until none were left. Both steps did not scale: moving a fork copies
every node in front of it, so the region grew exponentially, and with many registers the oracle returned valid rewrites
that hardly made the region smaller. `reduceJoins` replaces both of them, and needs no search:

- The splits behind the input of the region take it apart. The first join takes two of these components. `planJoin` follows
  both inputs of the join back to the split where their paths part, and lists the rotations of this split (`SplitAssocL`,
  `SplitAssocR`, `SplitComm`) that make them its two outputs. Then `JoinSplitElim` removes the join and the split.
- Every round removes one join, so the reduction ends. Forks stay where they are and become a pure node and a split.
- A pure node is only moved if it is in between two nodes that the next step rewrites, and `normPure` runs at the end.

`joinSplitReduction` still asks the oracle if a region is not a single pure node after that. None of the functions that we
tried needs it, and a closed region with one input should not: the paths of the first join always part at a split. It is not
a full replacement either. The term for the oracle is a tree, so a join whose output is used twice is written twice, and
the translation fails when the second copy is eliminated. This could not happen while `moveForkUp` was used, which is not
the case any more. An answer without an elimination ends the reduction, because it only reorders joins.

**Several loops.** Stages 3 to 5 run for every branch (`normalizeBranches`), and not only for the first match. `runWithPure`
takes the names of the branches, looks up the regions of all of them, and skips a branch if one of its regions is not
closed. `generatePure` then handles all regions together, so that `normPure`, which looks at the whole graph, does not run
once for every branch. An `if` counts as a branch as well. A branch does not get the normal form if

- the code behind its first output contains another branch, like in the outer one of two nested loops, or
- its condition uses a value that is computed in the same block, like in `while ((a & b) != 0)`, or
- the loop tests its condition at the end, like `do ... while`.

**Speed.** The graph is indexed once and stays an `IndexedGraph` during the whole lowering. A rewrite only looks at the nodes
that it matches and does not walk over the lists of nodes and connections, but the result has the same order as if it did, see
`docs/content/explanation/how-a-rewrite-runs.md`. The name of a new node is a 64-bit hash of its ports
(`PortMapping.hashPortMapping`). It used to be cut to 32 bits, and then two nodes of a graph with tens of thousands of nodes
could get the same name, which stops the translation with "the nodes or connections are not fresh".

**Open.**

- `lowerToDFG_returns` uses `Function.Reaches`, whose steps are `Emits`. Relating it to `Function.Exec` up to undefined
  values needs a memory extension relation as in CompCert. `Exec.reaches` proves the other inclusion.
- Refinement is a safety property. It is not proved that the DFG returns a value whenever the function does.
- A loop whose body contains another loop or an `if` is not normalised, see "Several loops". This needs a rewrite that turns
  the inner one into a single node first.
- Loads, stores, calls and `Ireturn` have a semantics but are not translated.

## 0a. Update of 2026-12-27: a dataflow graph over values

`lowerToDFG` stops at a loop whose token is still the register file. `lowerToValues` (`ToValues.lean`) is a second lowering
that ends in a loop over the live values, which is the last step that section 1 calls missing. It does not use the reads,
writes and normal forms of `lowerToDFG`, which stays as it is.

- **Instructions are functions.** An `Iop` is a pure node that assigns an expression to a register (`Fn.assign`), an `Icond` is
  a fork, a pure node for the condition (`Fn.test`) and a branch, and an `Ireturn` is a pure node that reads the result and
  the final memory (`Fn.observe`). The instructions of a block are composed by substitution (`assignSeq`), so no rewrite has
  to move reads and writes.
- **Loops carry values.** `loopToValues` matches a loop over states with one block as its condition and one as its body.
  The new loop has a `mux` and an `init` instead of the `merge`, and its token is the tuple of the registers that are live at
  the loop head (`loopRegs`). For `fib` these are 3 registers.
- **The order of results.** A `merge` can output its tokens in any order, but the new loop handles one token at a time. Results
  leave in the order in which the states arrived, so they can be joined with the memory, which bypasses the loop.

**Correctness.** `lowerToValues_correct` and `lowerToValues_returns` (`ToValuesCorrect.lean`) say the same as the theorems for
`lowerToDFG`, without further assumptions. The loop over states can hold many states and its `merge` takes any of them, so
`loopToValues_sound` (`LoopToValuesCorrect.lean`) uses a lazy simulation: the specification keeps all states in front of the
loop, and runs the whole loop for the oldest one when the implementation returns a result.

**Out-of-order execution.** `graphiti-cfg --graphiti` prints the graph as a circuit (`Circuit.lean`), and `graphiti` makes its
loops out-of-order. This needed a new rewrite in `Graphiti/Core`, `WhileLoopRewrite`, because `LoopRewrite2` expects a loop
that tests its condition at the end. It is proved as well. `Circuit.lean` and the driver in `Dataflow.lean` are not verified;
`scripts/simulate-dot.py` compares their results with C. `fib` itself does not get faster, because its loop already starts
an iteration in every cycle. Loops with long operators do, such as the remainder in `gcd`.

**Not covered.** CompCert turns a `while` loop into a `do ... while` loop if it knows that the first test succeeds. The latter is
not converted either. A loop is only converted if its body and its condition are single blocks and it is left when the condition is
false. An `if` or a loop inside the loop, loads, stores and calls stay nodes over states.

## 1. Summary

The project turns a CompCert RTL function, parsed from JSON, into a graph over the mixed node universe `DFGandCFG`
(`Basic.lean:321`), and then rewrites that graph step by step towards a dataflow graph. The idea that carries the
whole design is *context threading*: the register file (`Context`, `Basic.lean:26`) is an explicit token that flows
along the control path, every instruction becomes `fork → reads → op → writes` on that token, and later rewrites move
the reads and writes until they can be pulled out of a loop altogether.

What runs today, checked by executing it:

- Every stage of the pipeline in `Test.lean` succeeds on the GCD function `f` of `Basic.lean:384`: node translation,
  read/write normalisation, and three `runWithPure` stages that consult the oracle. In total 101 rewrites are applied
  and the oracle is called 10 times. The loop ends up in a clean normal form: a `merge`, a `fork`, `readsN L → pure`
  for the condition, a `branch`, and `fork → readsN L → pure → writesN L` for the body, with the same register list
  `L` at every read and write.
- The project builds without warnings and contains no `sorry`; CI builds it as part of `lake build GraphitiProjects`.

What is missing before the translation can be called finished:

- The last step, replacing the context-carrying loop by a value-carrying loop, exists only as an ill-formed sketch
  (`LoopRewrite` in `Basic.lean:850`) whose left-hand side does not match the normal form the pipeline produces.
- The function interface is not translated: the final graph has one input (the context) and no outputs at all, and
  `Ireturn`, the parameters and the straight-line code outside the loop are left as they are.
- Only `Iop` with one or two registers, `Icond` with one register and `Inop` are translated. Constants, two-register
  comparisons, loads, stores, calls and jump tables are not. The read/write rewrites are written for the exact arities
  that occur in GCD.
- Nothing works for more than one loop with a straight-line body: there is no handling of conditionals inside a body,
  nested loops, or blocks that do not follow a `branch`.

What is missing before anything can be proved:

- No node of the mixed universe has a semantics. `Denotation.moduleGen` (`Basic.lean:1595`) is a six-line stub, and
  there is no RTL semantics to relate the initial graph to.
- All `pure` nodes share the single type `.dfg .pure`, so an environment cannot give two of them different functions.
  This blocks a `VerifiedRewrite` for every pure-related rewrite in the project. Section 5 proposes the fix.
- `fork`, `merge`, `branch`, `queue`, `join` and `split` carry neither an arity nor the type of what they carry
  (context, value or tuple), so their node type does not determine a module either.

The two decisions in section 5 (how pure nodes name their function, and which types carry arities) should be taken
before any more rewrites are written, because every rewrite and every proof depends on them.

## 2. The design as it stands

### 2.1 Input language

`Instruction`, `Operation`, `Condition`, `Addressing` and `MemoryChunk` (`Basic.lean:37-233`) mirror CompCert's RTL
and its x86/RISC-V operator set, and derive `FromJson`, so a function exported from CompCert as JSON can be read with
`Lean.fromJson? (α := Program)`. The only input in the repository is the string `random` (`Basic.lean:384`), which
holds a function `f` computing GCD and a `main` that calls it. `codeToCCCFG` (`Basic.lean:562`) folds the code into
an `ExprHigh String DFGandCFG` with one node per instruction, connections along `next`, and a `merge` inserted by
`connectCCCFG` wherever two instructions share a successor. `Iload`, `Istore`, `Icall` and `Ijumptable` hit `panic!`
(`Basic.lean:557`).

### 2.2 The intermediate universe

```
DFGandCFG = cfg Instruction          -- untranslated RTL node
          | dfg Component            -- merge, branch, fork, pure, join, split, queue, sink, exit, tuple, op, cond
          | rw  RW                   -- reads l, writes l, readsN l, writesN l
```

The `rw` nodes are the context accessors. `reads l` consumes a context and emits one value per register in `l` on
separate output ports; `writes l` consumes a context and one value per register and emits the updated context.
`readsN`/`writesN` are the same with the values packed into one tuple port, so that the tuple can be handled by the
`join`/`split`/`pure` rewrites inherited from `Graphiti/Core`. `tuple` nodes (`take`, `drop`, `append`, `at`, `set`)
are adapters between tuple layouts.

`DFGandCFG.compare` (`Basic.lean:338`) is the fuzzy comparison used by `defaultMatcher`: two `reads` nodes match
whatever their register lists, two `Iop` nodes match whatever their operation, and so on. The rewrites then rebuild
the exact left-hand side from the matched types, which is what makes `Rewrite.run'`'s `weak_beq` check pass.

### 2.3 Context threading

`TranslateNode` (`CFGNodeToDFGNode.lean`) replaces each `cfg` node by a small subgraph over the context token:

| Instruction | Replacement |
| --- | --- |
| `Iop op [r] d`    | `fork → (reads [r] → op → writes [d].in2 ; fork.out2 → writes [d].in1)` |
| `Iop op [r,s] d`  | the same with a two-output `reads [r, s]` |
| `Icond c [r]`     | `fork → (reads [r] → cond c → branch.in2 ; fork.out2 → branch.in1)` |
| `Inop`            | `queue` |

`MoveRW.move_rw` (`MoveRW.lean:426`) then normalises straight-line runs of these: `rw_noteq` commutes a read past a
write of a different register, `rw_eq` forwards a written value into a read of the same register (replacing the read
by a `fork` of the value), `combine_rw_*` and `combine_write_*` merge adjacent reads and writes into one node, and
`to_readsN_*`/`to_writesN_*` switch to the tuple form with a `split` or `join` tree.

### 2.4 The pipeline

The commented block in `Test.lean:38-51` is the only driver. It runs, in order:

1. `TranslateNode.translate`, a `fix` over the four node rewrites;
2. `MoveRW.move_rw`;
3. `runWithPure generatePure MoveRW.normalize_rw`;
4. `runWithPure generatePure MoveRW.normalize_loop_rw`;
5. `runWithPure generatePure MoveRW.normalize_loop_rw2`.

`runWithPure` (`Basic.lean:1439`) is the interesting combinator. It takes a `RewriteHigh` whose left-hand side
contains `pure` nodes, removes those nodes from the pattern (`pokeAllPures`), matches what is left, and for each hole
computes the `GraphSlice` between the ports that surrounded the hole. `generatePure` (`Basic.lean:1495`) then turns
everything in that slice into one `pure` node: it converts `op`, `cond` and `tuple` nodes to `pure`, pushes forks up,
turns forks into `pure`+`split`, normalises with the pure/join/split rewrites, and finally reads the slice as a
`JSLang` term and asks the oracle for the join/split rewrites that collapse it (`joinSplitReduction`). Once the slice
is a single `pure`, the original pattern matches literally and the rewrite is applied. This is the same strategy as
`pureGeneration` and `eggPureGenerator` in `Dataflow.lean`, rebuilt for the `DFGandCFG` type.

`normalize_rw` (`MoveRW.lean:431`) rewrites a block `branch.out1 → fork → readsN l1 → pure → writesN l2` so that it
reads and writes the same list `l1 ++ l2`, with a `take` and an `append` around the pure. `normalize_loop_rw`
(`MoveRW.lean:481`) does the same across the loop header and body so that the condition's read list, the body's read
list and the body's write list coincide. `normalize_loop_rw2` and `normalize_loop_rw3` are identical to their own
left-hand sides (checked, see 3.5); they are placeholders, and stage 5 only re-runs `generatePure` on the two slices.

### 2.5 Reuse of Core

`RewriteHigh`, `create_rewrite`, `defaultMatcher` and `Rewrite.run'` come from `Graphiti/Core/Rewriter.lean`; the
`RWTree` combinators (`Basic.lean:1001`) are local. Fifteen Core rewrites over `String × Nat` types (join
associativity and commutativity, join/split elimination, pure composition, pure/join and pure/split commutation,
sink removal, fork/pure and fork/join commutation, fork to pure) are imported by mapping their sides through
`toDFGandCFG` (`Basic.lean:1255-1343`); `ForkRewrite`, `OpToPure`, `TupleToPure` and `CondToPure` are generated per
arity. The oracle interface (`JSLang`, `runCommandWithStdin`, `parseRewrites`) is reused unchanged, with a local
`mapToRewrite` (`Basic.lean:1454`) that targets the mapped rewrites by node name.

## 3. Observed behaviour

### 3.1 Build

`lake build Graphiti.Projects.CFG.Test` succeeds (355 jobs). The only `sorry` warnings come from `Graphiti/Core`
(`Environment.lean:64`, `ModuleLemmas.lean:998`, `ExprLowLemmas.lean:2986` and `:3070`); none of the CFG definitions
depends on `sorryAx` (checked with `#print axioms` on every definition the pipeline uses).

### 3.2 The GCD run

| Stage | Rewrites | Oracle calls | Nodes | `cfg`/`rw` nodes left |
| --- | ---: | ---: | ---: | ---: |
| initial `cccfg'` | | | 11 | 10 |
| 1 `translate` | 9 | | 32 | 14 |
| 2 `move_rw` | 16 | | 28 | 8 |
| 3 `normalize_rw` | 45 | 4 | 24 | 8 |
| 4 `normalize_loop_rw` | 16 | 3 | 26 | 8 |
| 5 `normalize_loop_rw2` | 15 | 3 | 21 | 8 |
| 6 `LoopRewrite.rewrite` (sketch) | 0, pattern returns `done` | | | |

Stage 2 applies `expand-reads-2`, four `rw-noteq`, one `rw-eq`, two `combine-rw-2`, `combine-rw-3`, two
`combine-write-2`, `combine-write-3-1`, `to-readsN-3`, `to-writesN-3` and two `to-readsN-1`. Stage 3 is where the
oracle does its work: 45 rewrites, of which `join-assoc-l/r`, `join-comm` and `join-split-elim` come from the oracle
and the rest are the local normalisation.

### 3.3 The final graph

After stage 5 the graph has 21 nodes and 26 connections, one input port and no output port. Reading it region by
region:

```
prologue   in1 → fork → reads [2,1] → op Omove ─┐
                   │                 → op Omove ─┼→ writes [5,4] → queue → merge.in1
                   └─────────────────────────────┘
header     merge → fork → readsN L → pure(cond) → branch.in2
                     └──────────────────────────→ branch.in1
body       branch.out1 → fork → readsN L → pure(body) → writesN L.in2
                           └───────────────────────────→ writesN L.in1 ;  writesN L → queue → merge.in2
epilogue   branch.out2 → fork → readsN [5] → op Omove → writes [6].in2
                           └───────────────────────────→ writes [6].in1 ;  writes [6] → Ireturn (some 6)

L = [4, 4, 5, 4, 3, 4, 5]
```

Four things stand out.

- The loop is exactly in the shape the context-elimination rewrite needs, so the normalisation half of the design
  works on this example.
- The register list `L` has duplicates. `normalize_rw` builds `l1 ++ l2` and `normalize_loop_rw` prefixes the
  condition's list again, so after both stages the list is `[4] ++ ([4, 5, 4] ++ [3, 4, 5])`. Nothing is wrong yet,
  because no semantics is defined, but any semantics for `writesN` must now say what writing register 4 four times
  means, and the loop rewrite must carry a seven-wide tuple round the loop where three values (registers 3, 4
  and 5) would do, or two with a liveness analysis.
- The prologue and the epilogue were not normalised: `reads [2, 1]` and `writes [5, 4]` have arity two, and there is
  no `to_readsN_2` or `to_writesN_2`; the `op Omove` nodes outside the loop were never turned into `pure`; `Ireturn`
  is untouched; the parameters `[2, 1]` exist only as a read of two registers that nobody ever wrote.
- The two `queue` nodes are what the two `Inop` instructions became. They sit on the loop's entry and back edges and
  would also have to be absorbed before any loop pattern can match.

The `pure` nodes carry no information about the function they compute; after `pure-seq-comp` and the oracle rewrites
the only record of it is the runtime trace.

### 3.4 Coverage probe

A second function with an `Icond (Ccomp Clt) [1, 2]`, an `Iop (Ointconst 7) []`, an `Iop Omove [1]`, an `Inop` and
an `Ireturn`, parsed from the same JSON format, translates as follows: `translate` applies `translate-node-op1` and
`translate-node-inop` and leaves the two-register condition, the constant and the return as `cfg` nodes; `move_rw`
applies `to-readsN-1` and nothing else. The if/else join became a `merge`, as expected from `connectCCCFG`.

### 3.5 Other checks

- `DFGandCFG.SplitSinkLeft.rewrite` (`Basic.lean:1315`) is built from `SplitSinkRight.lhs_extract` and
  `SplitSinkRight.rhs_extract`; its left-hand side is equal to the right variant's, so a `split` whose *first* output
  feeds a sink is never removed.
- `getStructure normalize_loop_rw2.lhs == getStructure normalize_loop_rw2.rhs` and the same for `rw3`: both are
  identity rewrites.
- `LoopRewrite.rewrite` in `Basic.lean:916` is named `"fork-assoc"`, has its `transformedNodes` commented out, and its
  right-hand side connects `pure.out1` to both `writes.in2` and `merge.in2`, sends `branch.out2` straight to the
  output and leaves `writes.out1` dangling. Its left-hand side also expects `cond → split → branch` and
  `writes → merge` directly, whereas the pipeline produces `fork → readsN → pure → branch` and a `queue` on both
  edges into the `merge`.
- `runEgg` (`Basic.lean:1449`) looks for `graphiti_oracle` on `PATH` and prints every S-expression to stdout, whereas
  `Dataflow.lean` takes the oracle path from `--oracle`.
- `RWTree.par` falls through to its second branch only on a real error, not when the first branch reports
  `done`; it is unused, so this has no effect today.

## 4. Evaluation

### 4.1 What is in good shape

- The context-threading encoding is simple, local and compositional, and it makes every later step a graph rewrite
  that `Rewrite.run'` can check. That is the right way to get the translation under `run'_refines` eventually.
- `RewriteHigh` plus `create_rewrite` keep each rewrite to its two graphs and a predicate, with the matcher, the
  `transformedNodes` and `addedNodes` derived. This is the lowest-friction way to write the dozens of small rewrites
  this project needs, and the Core documentation already points to this project as the example of that style.
- `runWithPure` is a genuinely useful generalisation of the Core pipeline: a pattern with `pure` holes that are
  filled by region extraction and oracle-driven collapse. It handled every slice in the GCD run.
- Reusing the Core pure/join/split rewrites through `toDFGandCFG` and keeping the oracle interface unchanged avoided
  duplicating a large body of code.
- The `RWTree` combinators are a clear improvement over the ad-hoc `rewrite_fix`/`rewrite_loop` chains in
  `Dataflow.lean`.

### 4.2 Gaps in the executable translation

1. **Context elimination for loops is not implemented.** This is the step that turns a context-threaded loop into a
   dataflow loop, and the reason the project exists. The sketch has the right idea (read `L` once before the loop,
   carry the tuple round `merge`/`branch`, write `L` once after) but must be rewritten against the real normal form.
2. **The function boundary is not translated.** Parameters should become input ports feeding a `writesN params` that
   creates the initial context; `Ireturn r` should become `readsN [r]` feeding an output port; after context
   elimination, those two should cancel against the first `readsN` and the last `writesN` so that no context wire is
   left. `Component.exit` exists but is unused.
3. **Instruction coverage** is `Iop` with one or two registers, `Icond` with one register, `Inop`. The common cases
   `Iop _ []` (constants) and `Icond _ [a, b]` (every two-register comparison) are missing, as is `Ireturn`. Memory
   (`Iload`/`Istore`), `Icall` and `Ijumptable` are out of reach without a memory model and a calling convention and
   should be declared out of scope for now instead of panicking in `codeToCCCFG`.
4. **Arity-specific rewrites.** `expand_reads_2`, `combine_rw_2/3`, `combine_write_2/3_1/3_2`, `to_readsN_1/3` and
   `to_writesN_3` cover the arities of GCD and nothing else. `DFGandCFG.ForkRewrite.rewrite n` shows how to generate
   a family from `PortMapping.generateTop`; the read/write rewrites need the same treatment, or a design where the
   tuple form is produced directly by `TranslateNode` so that no arity-indexed combination rewrites are needed.
5. **GCD-specific constants.** `normalize_loop_rw` uses `take 1` and `drop 1`, assuming the condition reads one
   register; it should use the matched list lengths as `normalize_rw` does. The right-hand side also sets the read
   lists to `l2 ++ l3` and the write list to `l2 ++ l7`, which only agree because stage 3 already made `l3 = l7`.
6. **Duplicate registers** in the lists (3.3). Lists should be treated as sets (`List.union`, or sorted and
   deduplicated) with `take`/`at`-style adapters computed from positions, otherwise every tuple that flows round a
   loop is wider than necessary and the write semantics has to resolve conflicts.
7. **Queues from `Inop`.** A `queue` is the identity in the buffer semantics; `Inop` should become `pure id` (or be
   removed by a queue-absorption rewrite) so that it is swallowed by `pure-seq-comp`.
8. **Only one loop, straight-line body.** `normalize_rw` is anchored on `branch.out1`, so blocks that are not loop
   bodies are never normalised; conditionals inside a loop body produce a `branch` whose arms end in a `merge`, which
   no rewrite handles; the loop rewrite will not apply to nested loops because the inner loop is not a `pure`. The
   fixed sequence of five stages has to become a driver that normalises every block, collapses conditionals
   innermost-first, and eliminates loops innermost-first, in the style of `rewriteGraphAll` in `Dataflow.lean`.
9. **Pure nodes are opaque.** Once operators have been folded into `pure` nodes there is no way back to operators,
   and therefore no way to print hardware. `Dataflow.lean` solves this with `withUndo`/`reverseRewrites`, but the
   undo index (`rewrite_index` and `reverse_rewrite_with_index` in `Rewrites.lean:53-104`) is specific to
   `String × Nat` and the CFG rewrites are not registered in any index. See decision D1.
10. **Loop head is a `merge`**, while every Dynamatic-facing rewrite in Core (`LoopRewrite2`, the mux/branch
    combination) expects `mux` plus `initBool`. The CFG output cannot flow into the existing out-of-order pipeline or
    the Dynamatic printer without a conversion. See D5.

### 4.3 Gaps on the semantic and proof side

1. **No semantics for the mixed universe.** `Graphiti/Core/Dataflow/Component.lean` has modules for `merge`, `fork`,
   `queue`, `join`, `split`, `branch`, `sink`, `pure` and the operator families, but nothing for `cfg` instructions,
   `reads`/`writes`/`readsN`/`writesN`, `tuple`, `op` or `cond`. The `rw` nodes are all `pure`-shaped (stateless
   FIFOs): `readsN l` is `pure (fun c => project l c)`, `writesN l` is a `binary_op` over context and tuple, `reads l`
   is a projecting fork. Writing them is not hard, but it forces the decisions in section 5 (value type, tuple layout,
   duplicate writes, reads of unwritten registers).
2. **No RTL semantics and no link.** To state that the translation is correct one needs (a) an RTL small-step
   semantics over `Function`, (b) modules for the `cfg` nodes such that `[Ge| codeToCCCFG code, ε ]` is the RTL
   semantics with the context as the only token, and (c) a theorem relating the two.
   `Graphiti/Core/StateTransition.lean` and `Trace.lean` give the state-transition and trace-inclusion vocabulary;
   nothing CFG-specific exists.
3. **`.dfg .pure` is one type.** An environment `Env String DFGandCFG` maps a type to one module. With a single type
   for every pure node, `pure-seq-comp` would have to prove `pure h ⊑ pure h ∘ pure h`, which is false in general, and
   the same holds for every rewrite whose right-hand side introduces a pure with a new function. In Core this is
   solved by fresh type numbers `("pure", n)` and `fresh_types`; this project set `fresh_types := id` throughout.
   This is the single biggest blocker for verification and is decision D1.
4. **Arity-less and type-less node types.** `.dfg .fork` stands for forks of any width (the parser maps `fork1` to
   `fork4` to it) and `.dfg .merge` for merges of any width, and no node type says whether a context, a value or a
   tuple flows through it, so the environment can determine neither `n` nor `T` in `StringModule.fork T n`.
   Decision D2.
5. **`Env.well_formed` and `Environment` are `String × Nat` specific.** `Env.well_formed'` (`Component.lean:859`)
   matches on a string, and the `Environment` class (`RewriterLemmas.lean:26`) takes `Vector Nat n` types and a
   `max_type`. `VerifiedRewrite` and `run'_refines` themselves are generic in `Typ` (that generalisation was done in
   September 2026, commits `0a4c70d` and `98d2d75`, and the docs name this project as the reason), so what is needed
   is a `DFGandCFG` well-formedness predicate, a way to state the environment hypotheses, and `drenv`-style lemmas so
   that `dr_reduce_module` can evaluate `[e| lhsLower l, ε ]`.
6. **Tuples and `well_typed`.** `ExprLow.well_typed` requires equal Lean types on both ends of every connection. A
   `readsN l` output must therefore have a Lean type determined by `l` (for instance left-nested pairs, which is what
   `to_readsN_3` and `to_writesN_3` build), and `take`/`drop`/`append` need typed definitions on that layout.
7. **The reverse direction.** If undo is used (D1, option A), every reversed rewrite needs `lhs ⊑ rhs`; the
   documentation records that no such proof exists in the repository. For the pure/join/split rewrites both
   directions hold, so this is work, not an obstacle.
8. **Proof cost.** `JoinCommCorrect.lean` (188 lines, complete, with an axiom check) is the template for a small
   rewrite; `LoopImplementationProof.lean` (1222 lines) for a loop. This project has four translation rewrites, about
   eleven read/write rewrites, the mapped Core rewrites, three normalisation rewrites and the loop rewrite. At the
   current cost per proof that is the largest item in the plan by far, which is why the canonical-environment design
   in D1/D3 matters: it removes the `env_types`/`choose` boilerplate from every proof.

### 4.4 Code health

- `Basic.lean` is 1685 lines and mixes four things: the language and graph construction (lines 1-583), an older
  `String × Nat` encoding that the `DFGandCFG` one replaced (`codeToGraph`, `instrToGraph`, `RWNotEQ`, `RWEQ`,
  `ForkSummary1/2`, `ForkAssoc`, `graph_1` to `graph_5`, `Example.gcd`; roughly 400 lines, unused elsewhere), the
  rewrite infrastructure (`RWTree`, `runWithPure`, oracle glue), and test fixtures evaluated at definition time
  (`pat`, `g`, `g2`, `reg`, `reg2`, `graph_2` to `graph_5`).
- `Test.lean` contains only commented code, so nothing exercises the pipeline in CI. The oracle-free stages (1 and
  2) could be `#guard_msgs` tests today.
- `ToString Operation` and `ToString Condition` `panic!` on most constructors, so printing a graph that contains an
  `Oadd` or a `Ccompl` prints a panic message; `typeToDFGandCFG` is a partial table only needed by the old encoding.
- `forkAssoc`, `combineReads`, `pureGenerator` (the non-renaming variant), `normalize_loop_rw2/3`, `TupOperation.at`
  and `.set`, `Component.exit` and `Denotation` are unused or placeholders.
- The GCD JSON lives in a string literal; a `tests/` file and a loader would make it possible to add programs.
- `docs/content/explanation/what-is-verified.md` still lists `JoinCommCorrect.lean` under remaining `sorry`; it has
  been complete since `6fde142`.

## 5. Design decisions to take first

**D1. How a pure node names its function.** Two options.

- *Option A, fresh numbers (the Core design).* Change the graph type to `DFGandCFG × Nat`, number every node as
  `to_typed_exprhigh` does, give each rewrite a `fresh_types` that bumps the counter, and let the environment assign
  modules to `(.dfg .pure, n)`. Proofs then follow `JoinCommCorrect.lean` with existentially chosen functions
  (`env_types`, `choose`). Printing hardware requires `withUndo`/`reverseRewrites` for `DFGandCFG`, which means a
  rewrite index and reverse-direction proofs.
- *Option B, a syntactic function language.* Replace `Component.pure` by `pure (e : PExpr a b)` where `PExpr` is a
  small intrinsically typed expression language over `Ty := ctx | val | bool | unit | prod Ty Ty`: identity,
  composition, pairing, projections, `swap`/`assoc` (what `join-comm` and `join-assoc` introduce), `op o`, `cond c`,
  `take`/`drop`/`append` on tuples, `readRegs l`, `writeRegs l`. Every rewrite computes the right-hand expression from
  the matched ones (`pure-seq-comp` builds `comp g f`), the semantics is a total function `sem : DFGandCFG → TModule1
  String` with `sem (.dfg (.pure e)) = ⟨_, StringModule.pure e.denote⟩`, and the final graph is self-describing: a
  printer can emit an operator network from each expression, and no undo is needed. The fifteen Core rewrites that
  are currently imported through `toDFGandCFG` have to be restated for `DFGandCFG` with expression-aware right-hand
  sides; the oracle flow is unchanged because it only names join and split nodes.

Recommendation: B. It makes the environment canonical (D3), which is what removes most of the per-proof overhead,
and it gives a usable output graph without reverse proofs. A can be done faster but leaves both problems open.

**D2. Arities and port types in node types.** `Component.fork`, `merge` and `sink` must carry their port count,
and every generic component (`fork`, `merge`, `branch`, `queue`, `join`, `split`, `sink`) must carry the `Ty` of
what flows through it, so that `sem` is a function of the node type alone. `reads`/`writes` determine both from
their register list, and the right-hand side of a rewrite copies or computes the annotations from the matched
left-hand nodes. The alternative is Core's existential environment (`∃ T, ε s = some ⟨_, fork T n⟩`), which keeps
node types small but puts an `env_types`/`choose` step into every proof.

**D3. The proof environment.** With `sem` total, define `envWF ε := ∀ t m, ε t = some m → m = sem t`, prove once that
any two environments agreeing with `sem` satisfy `Env.subsetOf ε_ext (ε ++ ε_ext)`, and provide a helper that builds a
`VerifiedRewrite` from a refinement proof alone, discharging `ε_ext_wf`, `ε_compatible`, `rhs_wf`, `rhs_wt` and
`lhs_locally_wf` generically (by `decide`/`rfl` on the concrete sides). `lhsEvaled`/`rhsEvaled` can then be computed
with `def_module` against `sem` directly, with `@[drenv]` lemmas of the form
`sem (.dfg (.fork .ctx 2)) = ⟨_, fork Context 2⟩`.

**D4. Values.** Keep `Val := Int` and restrict the translatable operations and conditions to the integer subset
(`Omove`, `Ointconst`, `Oadd`, `Osub`, `Omul`, `Oneg`, `Oand`, `Oor`, `Oxor`, shifts, `Ocmp`, `Ccomp*`, `Ccompimm*`),
with `evalOp`/`evalCond` as total functions on that subset and a translation predicate that refuses the rest. A
CompCert-faithful `val` (with `Vundef`, longs, floats, pointers) is a separate project.

**D5. Loop head.** Keep `merge` during translation: with one context token in flight it behaves deterministically.
For the final graph add one rewrite `merge ⇒ mux + initBool` whose left-hand side also contains the condition wire
into the `branch`, so that the right-hand side can fork that wire into the `init` without changing the interface.
This is a valid refinement in the direction `run'_refines` needs: Core's `merge` (`Component.lean:58`) may output
any element it holds, so every behaviour of `mux`/`init` is a behaviour of `merge`. It produces exactly the loop
shape `LoopRewrite2` and the Dynamatic printer expect.

**D6. General control flow.** Replace the fixed five-stage driver by a loop over the following, each a `RewriteHigh`
with `pure` holes for `runWithPure`: (1) normalise every basic block to `readsN L → pure → writesN L`; (2) collapse
`branch → (block | block) → merge` into one block with `pure (ite c t e)`; (3) eliminate the innermost loop
(`merge → cond → branch → block → merge` ⇒ `readsN L → value loop → writesN L`) and abstract the value loop into a
single node (`Abstraction`/`Concretisation` from Core) so that it counts as a block for the enclosing region;
(4) repeat until only the function boundary is left. Irreducible graphs and `Ijumptable` are out of scope.

**D7. Function interface.** Translate `entrypoint` to input ports plus `writesN params` into an empty context, and
`Ireturn r` to `readsN [r]` plus an output port; add the two cancellation rewrites `inputs → writesN → readsN ⇒
inputs → pure` and `pure → writesN → readsN [r] → output ⇒ pure → output`.

## 6. Todo list

Sizes: S under a day, M a few days, L a week or more. Dependencies refer to item numbers.

### Milestone A: a complete executable translation of GCD

1. (S) Rewrite `LoopRewrite` in `Basic.lean:850` against the normal form of 3.3: left-hand side
   `merge → fork → (readsN L → pure → branch.in2 | branch.in1)`, `branch.out1 → fork → (readsN L → pure → writesN L.in2
   | writesN L.in1) → merge.in2`; right-hand side `fork → (readsN L → merge → fork → (pure → branch.in2 | branch.in1)
   | writesN L.in1)`, `branch.out1 → pure → merge.in2`, `branch.out2 → writesN L.in2`, `writesN L → o`. Give it a
   name, `transformedNodes`, and a `#guard_msgs` test that it matches the stage-5 graph.
2. (S) Make `Inop` translate to `pure id` (or add a queue-absorption rewrite) so that the two queues on the loop edges
   disappear before item 1 runs.
3. (S) Deduplicate register lists in `normalize_rw` and `normalize_loop_rw` (`List.union`), and replace the hard-coded
   `take 1`/`drop 1` by lengths computed from the matched lists.
4. (M) Translate the function boundary (D7): `Ireturn`, parameters, the two cancellation rewrites. Acceptance: the
   GCD graph has input ports for registers 2 and 1, one output port, and no `cfg` node.
5. (M) Normalise blocks that are not loop bodies: anchor `normalize_rw` on a block's entry fork instead of on
   `branch.out1`, or run it on every `fork → readsN → … → writesN` region; generate `to_readsN_n`/`to_writesN_n`
   for all n (or produce the tuple form directly in `TranslateNode`). Acceptance: no `reads`/`writes` (non-`N`) and no
   `op` node outside a `pure` remain in the GCD graph.
6. (S) Fix `DFGandCFG.SplitSinkLeft.rewrite` to use `SplitSinkLeft.lhs_extract`/`rhs_extract`.
7. (S) Delete `normalize_loop_rw2/3` or turn them into the rewrites they were meant to be; drop stage 5.
8. (S) Thread the oracle path through `runEgg` as a parameter and remove the unconditional `IO.println`.
9. (S) Turn the commented pipeline in `Test.lean` into a function, add `GraphitiTest/Projects/CFG/` tests with
   `#guard_msgs` for stages 1-2 (oracle-free) and a `make`-level test for the full pipeline that needs
   `bin/graphiti_oracle`.
   Acceptance for the milestone: the full pipeline on GCD ends in a graph with no `cfg` or `rw` nodes, one input per
   parameter and one output, and the test runs in CI for the oracle-free part.

### Milestone B: decisions D1 to D4 in the data type

10. (M) Add arities and `Ty` annotations to the generic components (D2) and fix every `[graphv2| … ]` pattern,
    `typeToDFGandCFG` and `DFGandCFG.compare` accordingly.
11. (L) Introduce `Ty` and `PExpr` and make `Component.pure` carry an expression (D1, option B); restate the fifteen
    imported Core rewrites for `DFGandCFG` with expression-aware right-hand sides; make `OpToPure`, `CondToPure`,
    `TupleToPure`, `ForkToPure` and the `rw`-to-pure steps produce expressions; remove `Component.tuple` if it becomes
    redundant. Acceptance: after the pipeline, every `pure` node's expression is printable, and a small
    `PExpr → ExprHigh` printer regenerates an operator network for GCD.
12. (M) Fix the value model (D4): `evalOp`, `evalCond`, the supported subset, and a translation predicate that rejects
    unsupported instructions with an error instead of a panic in `codeToCCCFG`.
13. (S) Move the GCD JSON to `tests/`, add a loader, add the two-register-condition and constant programs from 3.4 as
    inputs.

### Milestone C: semantics

14. (M) Define `sem : DFGandCFG → TModule1 String`: modules for `cfg` instructions (context in, context out on the
    successor port; `Icond` chooses the port; `Ireturn` emits the value), `reads`/`writes`/`readsN`/`writesN` as
    pure-shaped modules, `op`/`cond` as `unary_op`/`binary_op`, `pure e` as `pure e.denote`, and the existing Core
    modules for the rest. Decide and document the semantics of duplicate writes (left to right, last wins) and of
    reading an unwritten register (`Vundef`-like default). Depends on 10-12.
15. (M) Define an RTL small-step semantics for `Function` and prove that the initial graph
    `[Ge| codeToCCCFG code, sem ]` simulates it (one context token, program counter encoded by the position of the
    token). This is the theorem that gives the whole chain its meaning; it is independent of the rewrites.
16. (S) Prove `well_formed` and `well_typed` of the initial graph in `sem`, which `run'_refines` needs as
    preconditions.

### Milestone D: verification of the rewrites

17. (M) Build the generic environment infrastructure of D3: `envWF`, the compatibility lemma, the `VerifiedRewrite`
    helper, `@[drenv]` lemmas for `sem`, and check that `dr_reduce_module` evaluates `lhsEvaled` for one translation
    rewrite. Depends on 14.
18. (M) Prove the four `TranslateNode` rewrites (each is `fork/reads/op/writes ⊑ Iop`, a four-list state relation in
    the style of `JoinCommCorrect.lean`).
19. (L) Prove the read/write rewrites: `rw_noteq`, `rw_eq`, the combine family and the `N` conversions. With
    generated n-ary rewrites these should be proved once for all n, which argues for stating them over lists rather
    than as a family.
20. (L) Prove the restated pure/join/split rewrites over `DFGandCFG` (the Core proofs for `String × Nat` are the
    template; `JoinComm` is done there, the others are not).
21. (M) Prove `normalize_rw` and `normalize_loop_rw` (tuple reshuffling; mostly equalities after 11).
22. (L) Prove the loop context-elimination rewrite (item 1) with an `iterate`-style invariant as in
    `LoopImplementationProof.lean`; this is the main theorem of the project.
23. (M) Prove the boundary rewrites (item 4) and `merge ⇒ mux/init` (D5).
24. (S) Chain `run'_refines`, `run'_preserves_well_formed` and `run'_preserves_well_typed` over the `RWTree` driver
    so that one theorem states: for every function the pipeline accepts, the output graph refines the input graph.
    Add axiom checks under `#guard_msgs` for each `verified_rewrite` and for the chained theorem.

### Milestone E: generality and integration

25. (M) Instruction coverage: `Iop` with zero and three registers, `Icond` with two registers, `Ireturn none`;
    generate the translation rewrites per arity as `ForkRewrite` does. Acceptance: the program of 3.4 translates
    completely.
26. (L) The general driver of D6: block normalisation everywhere, conditional collapse, innermost-first loop
    elimination with `Abstraction`/`Concretisation`. Acceptance: a function with a nested loop and an if/else inside
    the inner body translates completely.
27. (M) `merge ⇒ mux/initBool` rewrite (D5), then run the Core out-of-order loop rewrite and the Dynamatic printer on
    the result; wire the whole thing into `Dataflow.lean` behind a flag (input JSON instead of DOT).
28. (M) Memory: decide whether `Iload`/`Istore` map to Dynamatic's `load`/`store` with a memory-controller node, and
    what the context-threading story for memory ordering is. Out of scope until 26 is done.

### Milestone F: cleanup and documentation

29. (M) Split `Basic.lean`: language and graph construction; `RWTree` and `runWithPure` (candidates for
    `Graphiti/Core`); mapped Core rewrites; tests. Delete the old `String × Nat` encoding and the definition-time
    fixtures, or move the fixtures into tests.
30. (S) Replace the panicking `ToString` instances by total ones, remove `typeToDFGandCFG` once the old encoding is
    gone, delete `forkAssoc`, `combineReads`, `TupOperation.at`/`.set` if unused after 11.
31. (S) Document the project in `docs/content` (one explanation page on context threading and one how-to for running
    the pipeline), and fix the stale `JoinCommCorrect` remark in `what-is-verified.md`.

Suggested order: A1-A3, A6-A9 first (they are cheap and make the pipeline testable), then B10-B12 before writing any
further rewrite, then A4-A5 on the new types, then C, D17-D18 as a pilot to measure proof cost, and only then decide
how much of D19-D23 to do before E.

## 7. Reproducing this evaluation

```shell
make setup                                   # mathlib cache
lake build Graphiti.Projects.CFG.Test        # 355 jobs, no CFG warnings
make bin/graphiti_oracle                     # needs cargo
```

Then, in a scratch file that imports `Graphiti.Projects.CFG.Test`, run the five stages of the commented pipeline
with `Graphiti.CFG.Test.cccfg'` and the initial state `⟨#[], 0, default, true⟩`, printing `g.modules.toList.map (·.2.2)`
after each stage, with `bin/` on `PATH` so that `runEgg` finds the oracle:

```shell
PATH=$PWD/bin:$PATH lake env lean scratch.lean
```

The stage table in 3.2, the graph in 3.3 and the checks in 3.5 were produced that way.
