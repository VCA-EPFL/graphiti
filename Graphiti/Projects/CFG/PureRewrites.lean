/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.IR
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.RewriteTree
public import Graphiti.Core.Graph.Region

/-!
# Pure, join, split, fork, and operator-to-pure rewrites for `DFGandCFG`

These have the shape of the rewrites in `Graphiti.Core.Dataflow.Rewrites`.  The nodes are annotated with types and
functions, and the predicates check that the annotations of connected nodes agree.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

def DFGandCFG.JoinAssocL.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; i_1 [io]; i_2 [io]; o_out [io];

      join1 [type=$(.dfg (.join (getPair l[0]).1 (getPair l[0]).2))];
      join2 [type=$(.dfg (.join (getPair l[1]).1 (getPair l[1]).2))];

      i_0 -> join2.in1;
      i_1 -> join1.in1;
      i_2 -> join1.in2;
      join1.out1 -> join2.in2;
      join2.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let a := (getPair l[1]).1
    let b := (getPair l[0]).1
    let c := (getPair l[0]).2
    [graphv2|
      i_0 [io]; i_1 [io]; i_2 [io]; o_out [io];

      join1 [type=$(.dfg (.join (.prod a b) c))];
      join2 [type=$(.dfg (.join a b))];
      pure [type=$(.dfg (.pure (.prod (.prod a b) c) (.prod a (.prod b c)) .assocR))];

      i_0 -> join2.in1;
      i_1 -> join2.in2;
      i_2 -> join1.in2;
      join2.out1 -> join1.in1;
      join1.out1 -> pure.in1;
      pure.out1 -> o_out;
    ]
  predicate := fun v => (getPair v[1].type).2 = .prod (getPair v[0].type).1 (getPair v[0].type).2
  name := "join-assoc-l"

def DFGandCFG.JoinAssocR.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; i_1 [io]; i_2 [io]; o_out [io];

      join1 [type=$(.dfg (.join (getPair l[0]).1 (getPair l[0]).2))];
      join2 [type=$(.dfg (.join (getPair l[1]).1 (getPair l[1]).2))];

      i_0 -> join1.in1;
      i_1 -> join1.in2;
      i_2 -> join2.in2;
      join1.out1 -> join2.in1;
      join2.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    let c := (getPair l[1]).2
    [graphv2|
      i_0 [io]; i_1 [io]; i_2 [io]; o_out [io];

      join1 [type=$(.dfg (.join a (.prod b c)))];
      join2 [type=$(.dfg (.join b c))];
      pure [type=$(.dfg (.pure (.prod a (.prod b c)) (.prod (.prod a b) c) .assocL))];

      i_1 -> join2.in1;
      i_2 -> join2.in2;
      i_0 -> join1.in1;
      join2.out1 -> join1.in2;
      join1.out1 -> pure.in1;
      pure.out1 -> o_out;
    ]
  predicate := fun v => (getPair v[1].type).1 = .prod (getPair v[0].type).1 (getPair v[0].type).2
  name := "join-assoc-r"

def DFGandCFG.JoinComm.rewrite : RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      join [type=$(.dfg (.join (getPair l[0]).1 (getPair l[0]).2))];

      i_0 -> join.in1;
      i_1 -> join.in2;
      join.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      join [type=$(.dfg (.join b a))];
      pure [type=$(.dfg (.pure (.prod b a) (.prod a b) .swap))];

      i_0 -> join.in2;
      i_1 -> join.in1;
      join.out1 -> pure.in1;
      pure.out1 -> o_out;
    ]
  name := "join-comm"

def DFGandCFG.JoinSplitElim.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; o_out [io];

      join [type=$(.dfg (.join (getPair l[0]).1 (getPair l[0]).2))];
      split [type=$(.dfg (.split (getPair l[1]).1 (getPair l[1]).2))];

      i_0 -> split.in1;
      split.out1 -> join.in1;
      split.out2 -> join.in2;
      join.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let t := .prod (getPair l[1]).1 (getPair l[1]).2
    [graphv2|
      i_0 [io]; o_out [io];

      join [type=$(.dfg (.pure t t .id))];

      i_0 -> join.in1;
      join.out1 -> o_out;
    ]
  predicate := fun v => getPair v[0].type = getPair v[1].type
  name := "join-split-elim"

/-- Group the first two of three components.  The split `split1` separates the first component from the others, and then
only from the second one. -/
def DFGandCFG.SplitAssocL.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      split1 [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      split2 [type=$(.dfg (.split (getPair l[1]).1 (getPair l[1]).2))];

      i -> split1.in1;
      split1.out1 -> o1;
      split1.out2 -> split2.in1;
      split2.out1 -> o2;
      split2.out2 -> o3;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[1]).1
    let c := (getPair l[1]).2
    [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      pure [type=$(.dfg (.pure (.prod a (.prod b c)) (.prod (.prod a b) c) .assocL))];
      split2 [type=$(.dfg (.split (.prod a b) c))];
      split1 [type=$(.dfg (.split a b))];

      i -> pure.in1;
      pure.out1 -> split2.in1;
      split2.out1 -> split1.in1;
      split1.out1 -> o1;
      split1.out2 -> o2;
      split2.out2 -> o3;
    ]
  predicate := fun v => (getPair v[0].type).2 = .prod (getPair v[1].type).1 (getPair v[1].type).2
  name := "split-assoc-l"

/-- Group the last two of three components.  The split `split1` separates the last component from the others, and then
only from the second one. -/
def DFGandCFG.SplitAssocR.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      split1 [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      split2 [type=$(.dfg (.split (getPair l[1]).1 (getPair l[1]).2))];

      i -> split1.in1;
      split1.out1 -> split2.in1;
      split2.out1 -> o1;
      split2.out2 -> o2;
      split1.out2 -> o3;
    ]
  rhs := fun l _ =>
    let a := (getPair l[1]).1
    let b := (getPair l[1]).2
    let c := (getPair l[0]).2
    [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      pure [type=$(.dfg (.pure (.prod (.prod a b) c) (.prod a (.prod b c)) .assocR))];
      split2 [type=$(.dfg (.split a (.prod b c)))];
      split1 [type=$(.dfg (.split b c))];

      i -> pure.in1;
      pure.out1 -> split2.in1;
      split2.out1 -> o1;
      split2.out2 -> split1.in1;
      split1.out1 -> o2;
      split1.out2 -> o3;
    ]
  predicate := fun v => (getPair v[0].type).1 = .prod (getPair v[1].type).1 (getPair v[1].type).2
  name := "split-assoc-r"

def DFGandCFG.SplitComm.rewrite : RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];

      i -> split.in1;
      split.out1 -> o1;
      split.out2 -> o2;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    [graphv2|
      i [io]; o1 [io]; o2 [io];

      pure [type=$(.dfg (.pure (.prod a b) (.prod b a) .swap))];
      split [type=$(.dfg (.split b a))];

      i -> pure.in1;
      pure.out1 -> split.in1;
      split.out2 -> o1;
      split.out1 -> o2;
    ]
  name := "split-comm"

def DFGandCFG.PureSeqComp.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; o_out [io];

      puref [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[0]).2.1 (getPure l[0]).2.2))];
      pureg [type=$(.dfg (.pure (getPure l[1]).1 (getPure l[1]).2.1 (getPure l[1]).2.2))];

      i_0 -> puref.in1;
      puref.out1 -> pureg.in1;
      pureg.out1 -> o_out;
    ]
  rhs := fun l _ => [graphv2|
      i_0 [io]; o_out [io];

      pure [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[1]).2.1 (.comp (getPure l[1]).2.2 (getPure l[0]).2.2)))];

      i_0 -> pure.in1;
      pure.out1 -> o_out;
    ]
  predicate := fun v => (getPure v[1].type).1 = (getPure v[0].type).2.1
  name := "pure-seq-comp"

def DFGandCFG.PureJoinLeft.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      pure [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[0]).2.1 (getPure l[0]).2.2))];
      join [type=$(.dfg (.join (getPair l[1]).1 (getPair l[1]).2))];

      i_0 -> pure.in1;
      i_1 -> join.in2;
      pure.out1 -> join.in1;
      join.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let a := (getPure l[0]).1
    let b := (getPure l[0]).2.1
    let c := (getPair l[1]).2
    [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      pure [type=$(.dfg (.pure (.prod a c) (.prod b c) (.map (getPure l[0]).2.2 .id)))];
      join [type=$(.dfg (.join a c))];

      i_0 -> join.in1;
      i_1 -> join.in2;
      join.out1 -> pure.in1;
      pure.out1 -> o_out;
    ]
  predicate := fun v => (getPair v[1].type).1 = (getPure v[0].type).2.1
  name := "pure-join-left"

def DFGandCFG.PureJoinRight.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      pure [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[0]).2.1 (getPure l[0]).2.2))];
      join [type=$(.dfg (.join (getPair l[1]).1 (getPair l[1]).2))];

      i_0 -> join.in1;
      i_1 -> pure.in1;
      pure.out1 -> join.in2;
      join.out1 -> o_out;
    ]
  rhs := fun l _ =>
    let a := (getPure l[0]).1
    let b := (getPure l[0]).2.1
    let c := (getPair l[1]).1
    [graphv2|
      i_0 [io]; i_1 [io]; o_out [io];

      pure [type=$(.dfg (.pure (.prod c a) (.prod c b) (.map .id (getPure l[0]).2.2)))];
      join [type=$(.dfg (.join c a))];

      i_0 -> join.in1;
      i_1 -> join.in2;
      join.out1 -> pure.in1;
      pure.out1 -> o_out;
    ]
  predicate := fun v => (getPair v[1].type).2 = (getPure v[0].type).2.1
  name := "pure-join-right"

def DFGandCFG.PureSplitRight.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      pure [type=$(.dfg (.pure (getPure l[1]).1 (getPure l[1]).2.1 (getPure l[1]).2.2))];

      i -> split.in1;
      split.out1 -> o1;
      pure.out1 -> o2;
      split.out2 -> pure.in1;
    ]
  rhs := fun l _ =>
    let a := (getPure l[1]).1
    let b := (getPure l[1]).2.1
    let c := (getPair l[0]).1
    [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg (.split c b))];
      pure [type=$(.dfg (.pure (.prod c a) (.prod c b) (.map .id (getPure l[1]).2.2)))];

      i -> pure.in1;
      pure.out1 -> split.in1;
      split.out1 -> o1;
      split.out2 -> o2;
    ]
  predicate := fun v => (getPair v[0].type).2 = (getPure v[1].type).1
  name := "pure-split-right"

def DFGandCFG.PureSplitLeft.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      pure [type=$(.dfg (.pure (getPure l[1]).1 (getPure l[1]).2.1 (getPure l[1]).2.2))];

      i -> split.in1;
      pure.out1 -> o1;
      split.out2 -> o2;
      split.out1 -> pure.in1;
    ]
  rhs := fun l _ =>
    let a := (getPure l[1]).1
    let b := (getPure l[1]).2.1
    let c := (getPair l[0]).2
    [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg (.split b c))];
      pure [type=$(.dfg (.pure (.prod a c) (.prod b c) (.map (getPure l[1]).2.2 .id)))];

      i -> pure.in1;
      pure.out1 -> split.in1;
      split.out1 -> o1;
      split.out2 -> o2;
    ]
  predicate := fun v => (getPair v[0].type).1 = (getPure v[1].type).1
  name := "pure-split-left"

def DFGandCFG.SplitSinkRight.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o [io];

      split [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      sink [type=$(.dfg (.sink (getTy l[1])))];

      i -> split.in1;
      split.out1 -> o;
      split.out2 -> sink.in1;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    [graphv2|
      i [io]; o [io];

      pure [type=$(.dfg (.pure (.prod a b) a .fst))];

      i -> pure.in1;
      pure.out1 -> o;
    ]
  predicate := fun v => getTy v[1].type = (getPair v[0].type).2
  name := "split-sink-right"

def DFGandCFG.SplitSinkLeft.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o [io];

      split [type=$(.dfg (.split (getPair l[0]).1 (getPair l[0]).2))];
      sink [type=$(.dfg (.sink (getTy l[1])))];

      i -> split.in1;
      split.out2 -> o;
      split.out1 -> sink.in1;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    [graphv2|
      i [io]; o [io];

      pure [type=$(.dfg (.pure (.prod a b) b .snd))];

      i -> pure.in1;
      pure.out1 -> o;
    ]
  predicate := fun v => getTy v[1].type = (getPair v[0].type).1
  name := "split-sink-left"

def DFGandCFG.PureSink.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io];

      pure [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[0]).2.1 (getPure l[0]).2.2))];
      sink [type=$(.dfg (.sink (getTy l[1])))];

      i -> pure.in1;
      pure.out1 -> sink.in1;
    ]
  rhs := fun l _ => [graphv2|
      i [io];

      sink [type=$(.dfg (.sink (getPure l[0]).1))];

      i -> sink.in1;
    ]
  predicate := fun v => getTy v[1].type = (getPure v[0].type).2.1
  name := "pure-sink"

def DFGandCFG.ForkPure.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      pure [type=$(.dfg (.pure (getPure l[0]).1 (getPure l[0]).2.1 (getPure l[0]).2.2))];
      fork [type=$(.dfg (.fork (getTy l[1])))];

      i -> pure.in1;
      pure.out1 -> fork.in1;
      fork.out1 -> o1;
      fork.out2 -> o2;
    ]
  rhs := fun l _ =>
    let p := getPure l[0]
    [graphv2|
      i [io]; o1 [io]; o2 [io];

      fork [type=$(.dfg (.fork p.1))];
      pure1 [type=$(.dfg (.pure p.1 p.2.1 p.2.2))];
      pure2 [type=$(.dfg (.pure p.1 p.2.1 p.2.2))];

      i -> fork.in1;
      fork.out1 -> pure1.in1;
      fork.out2 -> pure2.in1;
      pure1.out1 -> o1;
      pure2.out1 -> o2;
    ]
  predicate := fun v => getTy v[1].type = (getPure v[0].type).2.1
  name := "fork-pure"

def DFGandCFG.ForkJoin.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i1 [io]; i2 [io]; o1 [io]; o2 [io];

      join [type=$(.dfg (.join (getPair l[0]).1 (getPair l[0]).2))];
      fork [type=$(.dfg (.fork (getTy l[1])))];

      i1 -> join.in1;
      i2 -> join.in2;
      join.out1 -> fork.in1;
      fork.out1 -> o1;
      fork.out2 -> o2;
    ]
  rhs := fun l _ =>
    let a := (getPair l[0]).1
    let b := (getPair l[0]).2
    [graphv2|
      i1 [io]; i2 [io]; o1 [io]; o2 [io];

      fork1 [type=$(.dfg (.fork a))];
      fork2 [type=$(.dfg (.fork b))];
      join1 [type=$(.dfg (.join a b))];
      join2 [type=$(.dfg (.join a b))];

      i1 -> fork1.in1;
      i2 -> fork2.in1;
      fork1.out1 -> join1.in1;
      fork2.out1 -> join1.in2;
      fork1.out2 -> join2.in1;
      fork2.out2 -> join2.in2;
      join1.out1 -> o1;
      join2.out1 -> o2;
    ]
  predicate := fun v => getTy v[1].type = .prod (getPair v[0].type).1 (getPair v[0].type).2
  name := "fork-join"

def DFGandCFG.ForkToPure.rewrite : RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      fork [type=$(.dfg (.fork (getTy l[0])))];

      i -> fork.in1;
      fork.out1 -> o1;
      fork.out2 -> o2;
    ]
  rhs := fun l _ =>
    let t := getTy l[0]
    [graphv2|
      i [io]; o1 [io]; o2 [io];

      op [type=$(.dfg (.pure t (.prod t t) .dup))];
      split [type=$(.dfg (.split t t))];

      i -> op.in1;
      op.out1 -> split.in1;
      split.out1 -> o1;
      split.out2 -> o2;
    ]
  name := "fork-to-pure"

/-- Replace a node with one input by a pure node.  `node` recovers the node from the matched type. -/
def unaryToPure (name : String) (node : DFGandCFG → DFGandCFG) (a b : DFGandCFG → Ty) (f : DFGandCFG → Fn) :
    RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i [io]; o [io];
      op [type=$(node l[0])];
      i -> op.in1;
      op.out1 -> o;
    ]
  rhs := fun l _ => [graphv2|
      i [io]; o [io];
      op [type=$(.dfg (.pure (a l[0]) (b l[0]) (f l[0])))];
      i -> op.in1;
      op.out1 -> o;
    ]
  name := name

/-- Replace a node with two inputs by a pure node that is applied to the pair of the inputs. -/
def binaryToPure (name : String) (node : DFGandCFG → DFGandCFG) (a b c : DFGandCFG → Ty) (f : DFGandCFG → Fn) :
    RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i1 [io]; i2 [io]; o [io];
      op [type=$(node l[0])];
      i1 -> op.in1;
      i2 -> op.in2;
      op.out1 -> o;
    ]
  rhs := fun l _ => [graphv2|
      i1 [io]; i2 [io]; o [io];
      op [type=$(.dfg (.pure (.prod (a l[0]) (b l[0])) (c l[0]) (f l[0])))];
      join [type=$(.dfg (.join (a l[0]) (b l[0])))];
      i1 -> join.in1;
      i2 -> join.in2;
      join.out1 -> op.in1;
      op.out1 -> o;
    ]
  name := name

/-- The types of the arguments and of the result. -/
def TupOperation.types : TupOperation → List Ty × Ty
| .take n size => ([.tup size], .tup n)
| .drop n size => ([.tup size], .tup (size - n))
| .at _ size => ([.tup size], .val)
| .set _ size => ([.tup size, .val], .tup size)
| .append m n => ([.tup m, .tup n], .tup (m + n))

def DFGandCFG.OpToPure1.rewrite : RewriteHigh String DFGandCFG :=
  unaryToPure "op-to-pure-1" (fun t => .dfg (.op (getOp t))) (fun _ => .val) (fun _ => .val) (fun t => .op (getOp t))

def DFGandCFG.OpToPure2.rewrite : RewriteHigh String DFGandCFG :=
  binaryToPure "op-to-pure-2" (fun t => .dfg (.op (getOp t))) (fun _ => .val) (fun _ => .val) (fun _ => .val)
    (fun t => .op (getOp t))

def DFGandCFG.CondToPure1.rewrite : RewriteHigh String DFGandCFG :=
  unaryToPure "cond-to-pure-1" (fun t => .dfg (.cond (getIcond t))) (fun _ => .val) (fun _ => .bool)
    (fun t => .cond (getIcond t))

def DFGandCFG.CondToPure2.rewrite : RewriteHigh String DFGandCFG :=
  binaryToPure "cond-to-pure-2" (fun t => .dfg (.cond (getIcond t))) (fun _ => .val) (fun _ => .val) (fun _ => .bool)
    (fun t => .cond (getIcond t))

def DFGandCFG.TupleToPure1.rewrite : RewriteHigh String DFGandCFG :=
  unaryToPure "tup-to-pure-1" (fun t => .dfg (.tuple (getTuple t))) (fun t => (getTuple t).types.1.headD default)
    (fun t => (getTuple t).types.2) (fun t => .tup (getTuple t))

def DFGandCFG.TupleToPure2.rewrite : RewriteHigh String DFGandCFG :=
  binaryToPure "tup-to-pure-2" (fun t => .dfg (.tuple (getTuple t))) (fun t => (getTuple t).types.1.headD default)
    (fun t => (getTuple t).types.1.tail.headD default) (fun t => (getTuple t).types.2) (fun t => .tup (getTuple t))

def movePureJoin : RWTree (RewriteHigh String DFGandCFG) :=
  .fix (.base DFGandCFG.PureJoinLeft.rewrite)
  ++ .fix (.base DFGandCFG.PureJoinRight.rewrite)
  ++ .fix (.base DFGandCFG.PureSplitRight.rewrite)
  ++ .fix (.base DFGandCFG.PureSplitLeft.rewrite)

def reduceSink : RWTree (RewriteHigh String DFGandCFG) :=
  .fix (.base DFGandCFG.SplitSinkRight.rewrite)
  ++ .fix (.base DFGandCFG.SplitSinkLeft.rewrite)
  ++ .fix (.base DFGandCFG.PureSink.rewrite)

def normPure : RWTree (RewriteHigh String DFGandCFG) := .fix <|
  .fix (.base DFGandCFG.PureSeqComp.rewrite)
  ++ movePureJoin
  ++ reduceSink

def nodesToPure : RWTree (RewriteHigh String DFGandCFG) :=
  [DFGandCFG.OpToPure2.rewrite, DFGandCFG.OpToPure1.rewrite, DFGandCFG.CondToPure2.rewrite, DFGandCFG.CondToPure1.rewrite,
    DFGandCFG.TupleToPure2.rewrite, DFGandCFG.TupleToPure1.rewrite]
  |>.toRWTreeFix |>.get rfl

def moveForkUp : RWTree (RewriteHigh String DFGandCFG) := .fix <|
  .seq (.fix (.base DFGandCFG.ForkPure.rewrite)) (.fix (.base DFGandCFG.ForkJoin.rewrite))

def forkToPure : RWTree (RewriteHigh String DFGandCFG) :=
  .fix (.base DFGandCFG.ForkToPure.rewrite)

/--
Turn all nodes of a region into pure nodes, joins and splits.  The forks are not moved to the input of the region with
`moveForkUp` first, because this copies every node in front of them, so that the size of the region is exponential.
-/
def preprocessRewrites (slice : GraphSlice) : RWTree (Rewrite String DFGandCFG) :=
  (restrictToRegion slice ·.lower) <$> .seq nodesToPure forkToPure

end Graphiti.CFG
