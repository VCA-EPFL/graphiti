+++
title = "What is verified"
description = "Which theorems carry Graphiti's guarantee, what they assume, and which parts of the tool sit outside the proofs."
weight = 50
[menus.main]
  parent = "explanation"
  weight = 50
+++

"Formally verified" covers a wide range of claims. This page lists what the Lean development in this repository
proves today, what those proofs assume, and which parts of the tool they do not reach.

## The theorems that carry the guarantee

A few kinds of theorem matter, and each has an axiom check that fails the build if its proof ever depends on `sorry`.

`Graphiti.run'_refines` in `Graphiti/Core/RewriterLemmas.lean` is the rewriting engine's correctness theorem. Applying
any rewrite that has a `VerifiedRewrite` yields a graph that refines the original. Its axioms are `propext`,
`Classical.choice` and `Quot.sound`.

Each rewrite's `verified_rewrite`, in the `Correct` file next to it under `Graphiti/Core/Dataflow/Rewrites`, is the
`VerifiedRewrite` for that rewrite, with the same three axioms. Every rewrite the executable uses has one except
`load-rewrite`. [Rewrites]({{< relref "rewrites" >}}) lists the proof files. The older
`Graphiti.LoopRewrite.verified_rewrite` in `LoopImplementationProof.lean` proves the queue-based `LoopRewrite.rewrite`.

`Graphiti.Module.refines_implies_trace_inclusion` in `Graphiti/Core/Trace.lean` connects refinement to observable
behaviour. It uses only `propext`, and its check lives in `GraphitiTest/Core/Trace.lean`.

These three axioms are the standard classical axioms of Lean, and mathlib uses them everywhere.

## Where sorry remains

Building `GraphitiCore` reports `sorry` in a handful of places:

- `FinEnv.exists_fresh` in `Graphiti/Core/Graph/Environment.lean`,
- one declaration in `Graphiti/Core/Graph/ModuleLemmas.lean`,
- two declarations in `Graphiti/Core/Graph/ExprLowLemmas.lean`, one of them `build_module_connect_foldr`,
- the matcher in `Graphiti/Core/Dataflow/Rewrites/JoinRewrite.lean`, which `Rewrites.lean` does not import.

None of them sits under the theorems above. If one did, the axiom list would include `sorryAx` and the check
would fail.

## What the proofs assume

The guarantee is conditional, and the conditions are part of the result:

- The environment is well formed. Every node type named `"join"`, `"pure"` and so on is read as the matching
  component, for any data types and functions. Some Dynamatic names are read as an existing component: `fork3` to
  `fork10` as `fork` with that many outputs, `constantNat` and `constantBool` as `constant`, `cond_operator1` and
  `cond_operator2` as `operator1` and `operator2`, and `tag_untagger_val` as `tagger_untagger_val`.
- The input graph lowers, and is well formed and well typed in that environment.
- The fresh type counter starts above every type number in the environment.
- The definitions in `Component.lean` are the specification. If Lean's `branch` behaves differently from the branch
  Dynamatic generates, the proof is about Lean's. For example, the two outputs of Lean's `branch` do not wait for each
  other, as if each output had its own buffer. A Dynamatic branch without output buffers waits until the selected
  output is ready, and later values wait with it.

## What the proofs do not reach

Some gaps follow from the approach and some from the current state of the code.

- Progress. Refinement rules out new behaviour, not lost behaviour. A rewrite that deadlocks a circuit can still be
  proved. [Modules and refinement]({{< relref "modules-and-refinement" >}}) explains why.
- One rewrite. `load-rewrite` has no proof because the memory controller `mc` has no semantics in
  `Env.well_formed`. It still runs in the executable.
- Undo. A reversed rewrite needs the opposite refinement, and no proof in the repository provides one.
- The pipeline in `Dataflow.lean`: which loops it picks, the order of stages, and the `--fast` path.
- Everything outside the Lean proofs: the Python conversion scripts, the oracle binary, the DOT parser and printers,
  the type inference used for printing, and Dynamatic itself.

That is a long list, and a research tool is expected to have one. The part that is proved, that the engine preserves
refinement for any verified rewrite whatever the pattern and the renaming do, is also the part that is hardest to get
right by testing.

## How the checks work

An axiom check wraps `#print axioms` in `#guard_msgs`, with the expected output in a docstring:

```lean
/--
info: 'Graphiti.LoopRewrite.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite
```

Lean implements `sorry` as the axiom `sorryAx`, so any `sorry` the theorem depends on changes the printed list and
breaks the build. The `named_sorry` tactic in `Tactic.lean` adds an axiom with its own name, and the check catches that
too. `AGENTS.md` tells contributors never to remove or edit these checks.

## Trust by directory

The repository follows the Research Codebase Manifesto, as the README describes. `Graphiti/Core` is built by
continuous integration and held to engineering standards. `Graphiti/Projects` is built by continuous integration too,
but its proofs may be unfinished. `Graphiti/Experimental` is built by nothing. Treat a result as established when it
lives in `Graphiti/Core` and has an axiom check.
