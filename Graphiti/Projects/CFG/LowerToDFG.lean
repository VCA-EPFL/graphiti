/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.CFGNodeToDFGNode
public import Graphiti.Projects.CFG.MoveRW
public import Graphiti.Projects.CFG.PureSynthesis

/-!
# Context-threading lowering from a CFG to a DFG (`lowerToDFG`)

This is the first lowering pipeline, keeping program states as tokens and normalizing every branch/loop into
`readsN L → pure → writesN L` form.  It is kept separate from `PipelineCorrect` so the CLI does not import proof files.
-/

@[expose] public section

namespace Graphiti.CFG

/--
Apply a rewrite with one branch in its pattern once to every branch of the graph where it matches, with a pure node in place
of every closed region that the pattern describes as a pure node.
-/
def normalizeBranches (oracle : Oracle) (rw : RewriteHigh String DFGandCFG) (g : IndexedGraph DFGandCFG) :
    RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) :=
  let branches := g.graph.modules.toList.filterMap fun (name, _, typ) => if typ matches .dfg (.branch _) then some name else none
  runWithPure (generatePure oracle) rw "branch" branches g

/-- Lower a CFG to a DFG: translate the instructions, combine the register accesses, and normalise every
branch, including the loops.  `oracle` is called only if joins or splits remain after `reduceJoins`. -/
def lowerToDFG (oracle : Oracle) (g : ExprHigh String DFGandCFG) : RewriteResult' String DFGandCFG ExprHigh := do
  let g ← indexGraph g
  let g ← (RewriteHigh.lower <$> TranslateNode.translate).exec g
  let g ← (RewriteHigh.lower <$> MoveRW.move_rw).exec g
  let g ← normalizeBranches oracle MoveRW.normalize_rw g
  let g ← normalizeBranches oracle MoveRW.normalize_loop_rw g
  let g ← normalizeBranches oracle MoveRW.normalize_loop_rw2 g
  return g.graph

end Graphiti.CFG
