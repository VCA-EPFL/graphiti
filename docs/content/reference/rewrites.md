+++
title = "Rewrites"
description = "Every rewrite in Graphiti/Core/Dataflow/Rewrites, what it matches and where the pipeline uses it."
weight = 60
[menus.main]
  parent = "reference"
  weight = 60
+++

Each rewrite lives in its own file under `Graphiti/Core/Dataflow/Rewrites/` and namespace, and exposes a value named
`rewrite` of type `Rewrite String (String × Nat)`. The name column is the `name` field, which also appears in the log.

## Rewrites

| Name | Namespace | Left-hand node types | Right-hand node types |
| --- | --- | --- | --- |
| `fork-3` to `fork-10` | `Fork3Rewrite` to `Fork10Rewrite` | `forkN` | `fork2` feeding `fork(N-1)` |
| `combine-mux` | `CombineMux` | `mux`, `mux`, `fork2` | `join`, `join`, `mux`, `split` |
| `combine-branch` | `CombineBranch` | `branch`, `branch`, `fork2` | `join`, `branch`, `split`, `split` |
| `join-split-loop-cond` | `JoinSplitLoopCond` | `branch`, `fork2`, `initBool` | the same, plus `join` and `split` |
| `join-split-loop-cond-alt` | `JoinSplitLoopCondAlt` | `branch`, `fork2`, `initBool` | the same, plus `join` and `split` |
| `load-rewrite` | `LoadRewrite` | `load`, `mc` | `pure` |
| `reduce-split-join` | `ReduceSplitJoin` | `split`, `join` | `queue` |
| `join-queue-left` | `JoinQueueLeftRewrite` | `queue`, `join` | `join` |
| `join-queue-right` | `JoinQueueRightRewrite` | `queue`, `join` | `join` |
| `mux-queue-right` | `MuxQueueRightRewrite` | `queue`, `mux` | `mux` |
| `split-sink-left` | `SplitSinkLeft` | `split`, `sink` | `pure` |
| `split-sink-right` | `SplitSinkRight` | `split`, `sink` | `pure` |
| `pure-sink` | `PureSink` | `pure`, `sink` | `sink` |
| `pure-join-left` | `PureJoinLeft` | `pure`, `join` | `pure`, `join` |
| `pure-join-right` | `PureJoinRight` | `pure`, `join` | `pure`, `join` |
| `pure-split-left` | `PureSplitLeft` | `split`, `pure` | `split`, `pure` |
| `pure-split-right` | `PureSplitRight` | `split`, `pure` | `split`, `pure` |
| `pure-seq-comp` | `PureSeqComp` | `pure`, `pure` | `pure` |
| `fork-pure` | `ForkPure` | `pure`, `fork2` | `fork2`, `pure`, `pure` |
| `fork-join` | `ForkJoin` | `join`, `fork2` | `fork2`, `fork2`, `join`, `join` |
| `join-assoc-left` | `JoinAssocL` | `join`, `join` | `join`, `join`, `pure` |
| `join-assoc-right` | `JoinAssocR` | `join`, `join` | `join`, `join`, `pure` |
| `join-comm` | `JoinComm` | `join` | `join`, `pure` |
| `join-split-elim` | `JoinSplitElim` | `split`, `join` | `pure` |
| `branch-pure-mux-left` | `BranchPureMuxLeft` | a `branch`, `mux` and `fork2` with a region between them | the region replaced by `pure` nodes |
| `branch-pure-mux-right` | `BranchPureMuxRight` | as above, on the other side | as above |
| `branch-mux-to-pure` | `BranchMuxToPure` | `branch`, `mux`, `fork2`, `pure`, `pure` | `join`, `pure` |
| `loop-rewrite` | `LoopRewrite2` | `mux`, `fork2`, `branch`, `split`, `pure`, `initBool` | `tag_untagger_val`, `merge2`, `branch`, three `split`, two `join`, `pure` |

## Rewrites to pure nodes

`Graphiti/Core/Dataflow/Rewrites/PureRewrites.lean` turns single components into `pure` nodes, adding `join` and
`split` nodes where a component has several inputs or outputs. Each namespace has its own `rewrite`.

| Name | Namespace | Matches |
| --- | --- | --- |
| `pure-constant` | `PureRewrites.Constant` | `constant` |
| `pure-constant-nat` | `PureRewrites.ConstantNat` | `constantNat` |
| `pure-constant-bool` | `PureRewrites.ConstantBool` | `constantBool` |
| `pure-operator1` to `pure-operator3` | `PureRewrites.Operator1` to `Operator3` | `operator1` to `operator3` |
| `pure-cond_operator1`, `pure-cond_operator2` | `PureRewrites.CondOperator1`, `CondOperator2` | `cond_operator1`, `cond_operator2` |
| `pure-fork` | `PureRewrites.Fork` | `fork2` |

The `matcher` in every namespace of this file throws an error saying it is not implemented.
`PureRewrites.specialisedPureRewrites p` returns copies whose patterns take the first node found by `p`.

## Rewrites with a targeted pattern

`JoinComm.rewrite`, `JoinAssocL.rewrite`, `JoinAssocR.rewrite` and `JoinSplitElim.rewrite` have no working general
matcher. Use `targetedRewrite s`, which matches the node named `s`. The oracle pipeline creates them that way from
`JSLangRewrite.mapToRewrite`.

## Where the executable uses them

`Dataflow.lean` groups rewrites into lists:

| List | Rewrites |
| --- | --- |
| `forkRewrites` | `fork-10` down to `fork-3` |
| `combineRewrites` | `combine-mux`, `combine-branch`, `join-split-loop-cond`, `join-split-loop-cond-alt` |
| `loadRewrite` | `load-rewrite` |
| `reduceRewrites` | `reduce-split-join`, `join-queue-left`, `join-queue-right`, `mux-queue-right` |
| `reduceSink` | `split-sink-right`, `split-sink-left`, `pure-sink` |
| `movePureJoin` | `pure-join-left`, `pure-join-right`, `pure-split-right`, `pure-split-left` |

`normaliseLoop` applies `forkRewrites` with `rewrite_fix`, then `combineRewrites` and `loadRewrite` with
`rewrite_loop`, then `reduceRewrites` with `rewrite_fix`. `loadRewrite` runs inside `withUndo`. `pureGeneration` uses
the pure rewrites, `fork-pure`, `fork-join`, `pure-seq-comp`, `movePureJoin` and `reduceSink`. The oracle step applies
`join-assoc-left`, `join-assoc-right`, `join-comm` and `join-split-elim` to named nodes. The last step of each loop is
`loop-rewrite`.

## Undo index

`rewrite_index` in `Graphiti/Core/Dataflow/Rewrites.lean` maps names to rewrites so that `reverseRewrites` can find the
rewrite behind a log entry. It contains every rewrite on this page. For a duplicated name the first entry wins.

## Proofs

Every rewrite on this page except `combine-branch` and `load-rewrite` has a complete proof. The proof sits next to the
rewrite in a file with a `Correct` suffix, for example `ForkJoinCorrect.lean` for `ForkJoin.lean`. Each pure rewrite
has its own file, such as `PureRewritesOperator2Correct.lean`. Every proof file defines `verified_rewrite`, the
`VerifiedRewrite` that `run'_refines` consumes, and pins its axioms to `propext`, `Classical.choice` and `Quot.sound`
with `#print axioms`.

| File | Status |
| --- | --- |
| `<Rewrite>Correct.lean`, one per rewrite | Complete proof, `<Namespace>.verified_rewrite`. `LoopRewrite2Correct.lean` covers the loop rewrite that the executable applies, for any `initNode`. `ForkRewriteLemmas.lean` holds lemmas shared by the `fork-N` proofs. |
| `CombineBranchCounterexample.lean` | `combine-branch` is not a refinement. Its right-hand side buffers the two outputs of the shared `branch` in separate `split` nodes, so a later token can leave on a false output before an earlier token leaves on the true output of the same original branch. `not_refines_built` proves this for the modules of the `refinement` field. The rewrite needs a side condition or a different definition before it can be proved. |
| none | `load-rewrite` has no proof. The node type `mc` has no entry in `Env.well_formed`, so the memory controller has no semantics to prove against. |
| `LoopRewriteCorrect.lean`, `LoopImplementationProof.lean` | Complete proof, `LoopRewrite.verified_rewrite`, of `LoopRewrite.rewrite` from `LoopRewrite.lean` into a ghost right-hand side. Its left-hand side includes two `queue` nodes. |
| `JoinRewrite.lean` | Contains `sorry` and is not imported by `Rewrites.lean`. |
