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

These have the shape of the rewrites in `Graphiti.Core.Dataflow.Rewrites`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

def typeToDFGandCFG : String × Nat → Option DFGandCFG
| ("merge", _) => .some <| .dfg .merge
| ("split", _) => .some <| .dfg .split
| ("sink", _) => .some <| .dfg .sink
| ("fork2", _) => .some <| .dfg .fork
| ("fork1", _) => .some <| .dfg .fork
| ("fork3", _) => .some <| .dfg .fork
| ("fork4", _) => .some <| .dfg .fork
| ("join", _) => .some <| .dfg .join
| ("pure", _) => .some <| .dfg .pure
| ("branch", _) => .some <| .dfg .branch
| ("Read", n) => .some <| .rw (.reads [n])
| ("Write", n) => .some <| .rw (.writes [n])
| ("Ccomp Cne", _) => .some <| .dfg (.cond (.Ccomp .Cne))
| ("Omove", _) => .some <| .dfg .queue
| ("Inop", _) => .some <| .dfg .queue
| ("Omod", _) => .some <| .dfg (.op .Omod)
| ("Ireturn", n) => .some <| .cfg (.Ireturn (.some n))
| _ => .none

def toDFGandCFG (e : ExprHigh String (String × Nat)) : Option (ExprHigh String DFGandCFG) := do
  let m ← e.modules.toList.mapM (fun (k, v) => typeToDFGandCFG v.2 >>= fun f => (k, (v.1, f)))
  return ⟨m.toAssocList, e.connections⟩

def DFGandCFG.JoinAssocL.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (JoinAssocL.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (JoinAssocL.rhs_extract default).1 |>.get rfl
  name := "join-assoc-l"

def DFGandCFG.JoinAssocR.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (JoinAssocR.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (JoinAssocR.rhs_extract default).1 |>.get rfl
  name := "join-assoc-r"

def DFGandCFG.JoinComm.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (JoinComm.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (JoinComm.rhs_extract default).1 |>.get rfl
  name := "join-comm"

def DFGandCFG.JoinSplitElim.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (JoinSplitElim.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (JoinSplitElim.rhs_extract default).1 |>.get rfl
  name := "join-split-elim"

/-- Group the first two of three components.  The split `split1` separates the first component from the others, and then
only from the second one. -/
def DFGandCFG.SplitAssocL.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      split1 [type=$(.dfg .split)];
      split2 [type=$(.dfg .split)];

      i -> split1.in1;
      split1.out1 -> o1;
      split1.out2 -> split2.in1;
      split2.out1 -> o2;
      split2.out2 -> o3;
    ]
  rhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      pure [type=$(.dfg .pure)];
      split2 [type=$(.dfg .split)];
      split1 [type=$(.dfg .split)];

      i -> pure.in1;
      pure.out1 -> split2.in1;
      split2.out1 -> split1.in1;
      split1.out1 -> o1;
      split1.out2 -> o2;
      split2.out2 -> o3;
    ]
  name := "split-assoc-l"

/-- Group the last two of three components.  The split `split1` separates the last component from the others, and then
only from the second one. -/
def DFGandCFG.SplitAssocR.rewrite : RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      split1 [type=$(.dfg .split)];
      split2 [type=$(.dfg .split)];

      i -> split1.in1;
      split1.out1 -> split2.in1;
      split2.out1 -> o1;
      split2.out2 -> o2;
      split1.out2 -> o3;
    ]
  rhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io]; o3 [io];

      pure [type=$(.dfg .pure)];
      split2 [type=$(.dfg .split)];
      split1 [type=$(.dfg .split)];

      i -> pure.in1;
      pure.out1 -> split2.in1;
      split2.out1 -> o1;
      split2.out2 -> split1.in1;
      split1.out1 -> o2;
      split1.out2 -> o3;
    ]
  name := "split-assoc-r"

def DFGandCFG.SplitComm.rewrite : RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      split [type=$(.dfg .split)];

      i -> split.in1;
      split.out1 -> o1;
      split.out2 -> o2;
    ]
  rhs := fun _ _ => [graphv2|
      i [io]; o1 [io]; o2 [io];

      pure [type=$(.dfg .pure)];
      split [type=$(.dfg .split)];

      i -> pure.in1;
      pure.out1 -> split.in1;
      split.out2 -> o1;
      split.out1 -> o2;
    ]
  name := "split-comm"

def DFGandCFG.PureSeqComp.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureSeqComp.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureSeqComp.rhs default) |>.get rfl
  name := "pure-seq-comp"

def DFGandCFG.PureJoinLeft.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureJoinLeft.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureJoinLeft.rhs_extract default).1 |>.get rfl
  name := "pure-join-left"

def DFGandCFG.PureJoinRight.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureJoinRight.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureJoinRight.rhs_extract default).1 |>.get rfl
  name := "pure-join-right"

def DFGandCFG.PureSplitRight.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureSplitRight.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureSplitRight.rhs_extract default).1 |>.get rfl
  name := "pure-split-right"

def DFGandCFG.PureSplitLeft.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureSplitLeft.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureSplitLeft.rhs_extract default).1 |>.get rfl
  name := "pure-split-left"

def DFGandCFG.SplitSinkRight.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (SplitSinkRight.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (SplitSinkRight.rhs_extract default).1 |>.get rfl
  name := "split-sink-right"

def DFGandCFG.SplitSinkLeft.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (SplitSinkRight.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (SplitSinkRight.rhs_extract default).1 |>.get rfl
  name := "split-sink-left"

def DFGandCFG.PureSink.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureSink.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureSink.rhs_extract default).1 |>.get rfl
  name := "pure-sink"

def DFGandCFG.ForkPure.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (ForkPure.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (ForkPure.rhs_extract default).1 |>.get rfl
  name := "fork-pure"

def DFGandCFG.ForkJoin.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (ForkJoin.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (ForkJoin.rhs_extract default).1 |>.get rfl
  name := "fork-join"

def DFGandCFG.ForkToPure.rewrite : RewriteHigh String DFGandCFG where
  params := _
  lhs := fun _ _ => toDFGandCFG (PureRewrites.Fork.lhs_extract default).1 |>.get rfl
  rhs := fun _ _ => toDFGandCFG (PureRewrites.Fork.rhs_extract default).1 |>.get rfl
  name := "fork-to-pure"

def DFGandCFG.ForkRewrite.rewrite (n : Nat) : RewriteHigh String DFGandCFG :=
  let lhs : ExprHigh _ _ := ⟨[("fork", (PortMapping.generateTop 1 (n+3), DFGandCFG.dfg .fork))].toAssocList, []⟩
  let pm := PortMapping.generateTop 1 (n+2) |>.replace ⟨.top, "in1"⟩ ⟨.internal "fork1", "in1"⟩
  let pm2 := PortMapping.generateTop 1 2 |>.replace ⟨.top, "out2"⟩ ⟨.internal "fork2", "out2"⟩
  let rhs : ExprHigh _ _ := ⟨[("fork1", (pm, DFGandCFG.dfg .fork)), ("fork2", (pm2, DFGandCFG.dfg .fork))].toAssocList,
    [⟨⟨.internal "fork2", "out2"⟩, ⟨.internal "fork1", "in1"⟩⟩]⟩
  {params := 1, lhs := fun _ _ => lhs, rhs := fun _ _ => rhs, name := s!"fork-rewrite-{n}"}

def DFGandCFG.OpToPure.rewrite (n : Nat) : RewriteHigh String DFGandCFG :=
  let lhs (v : Vector DFGandCFG 1) : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg (.op (getOp v[0]))))].toAssocList, []⟩
  if n != 0 then
    let pm := PortMapping.generateTop 1 1 |>.replace ⟨.top, "in1"⟩ ⟨.internal "op", "in1"⟩
    let pm2 := PortMapping.generateTop (n+1) 1 |>.replace ⟨.top, "out1"⟩ ⟨.internal "join", "out1"⟩
    let rhs : ExprHigh _ _ := ⟨[("op", (pm, DFGandCFG.dfg .pure)), ("join", (pm2, DFGandCFG.dfg .join))].toAssocList,
      [⟨⟨.internal "join", "out1"⟩, ⟨.internal "op", "in1"⟩⟩]⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"op-to-pure-{n}"}
  else
    let rhs : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg .pure))].toAssocList, []⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"op-to-pure-{n}"}

def DFGandCFG.TupleToPure.rewrite (n : Nat) : RewriteHigh String DFGandCFG :=
  let lhs (v : Vector DFGandCFG 1) : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg (.tuple (getTuple v[0]))))].toAssocList, []⟩
  if n != 0 then
    let pm := PortMapping.generateTop 1 1 |>.replace ⟨.top, "in1"⟩ ⟨.internal "op", "in1"⟩
    let pm2 := PortMapping.generateTop (n+1) 1 |>.replace ⟨.top, "out1"⟩ ⟨.internal "join", "out1"⟩
    let rhs : ExprHigh _ _ := ⟨[("op", (pm, DFGandCFG.dfg .pure)), ("join", (pm2, DFGandCFG.dfg .join))].toAssocList,
      [⟨⟨.internal "join", "out1"⟩, ⟨.internal "op", "in1"⟩⟩]⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"tup-to-pure-{n}"}
  else
    let rhs : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg .pure))].toAssocList, []⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"tup-to-pure-{n}"}

def DFGandCFG.CondToPure.rewrite (n : Nat) : RewriteHigh String DFGandCFG :=
  let lhs (v : Vector DFGandCFG 1) : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg (.cond (getIcond v[0]))))].toAssocList, []⟩
  if n != 0 then
    let pm := PortMapping.generateTop 1 1 |>.replace ⟨.top, "in1"⟩ ⟨.internal "op", "in1"⟩
    let pm2 := PortMapping.generateTop (n+1) 1 |>.replace ⟨.top, "out1"⟩ ⟨.internal "join", "out1"⟩
    let rhs : ExprHigh _ _ := ⟨[("op", (pm, DFGandCFG.dfg .pure)), ("join", (pm2, DFGandCFG.dfg .join))].toAssocList,
      [⟨⟨.internal "join", "out1"⟩, ⟨.internal "op", "in1"⟩⟩]⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"cond-to-pure-{n}"}
  else
    let rhs : ExprHigh _ _ := ⟨[("op", (PortMapping.generateTop (n+1) 1, DFGandCFG.dfg .pure))].toAssocList, []⟩
    {params := 1, lhs := fun l _ => lhs l, rhs := fun _ _ => rhs, name := s!"cond-to-pure-{n}"}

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

def DFGandCFG.forkRewrites := RWTree.fix <|
  List.range 7 |>.reverse |>.map DFGandCFG.ForkRewrite.rewrite |>.toRWTreeFix |>.get rfl

def nodesToPure : RWTree (RewriteHigh String DFGandCFG) :=
  (List.range 2 |>.reverse |>.map DFGandCFG.OpToPure.rewrite)
  ++ (List.range 2 |>.reverse |>.map DFGandCFG.CondToPure.rewrite)
  ++ (List.range 2 |>.reverse |>.map DFGandCFG.TupleToPure.rewrite)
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
