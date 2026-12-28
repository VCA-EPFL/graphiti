/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.RTL
public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Rewriter.Matcher
public import Graphiti.Core.Dataflow.JSLang

/-!
# CFG/DFG intermediate representation

Defines `TupOperation`, `Component`, `RW`, and the mixed node universe `DFGandCFG`.
-/

@[expose] public section

namespace Graphiti.CFG

inductive TupOperation where
| take (n: Nat)
| drop (n: Nat)
| at (n : Nat)
| set (n: Nat)
| append
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString TupOperation where
  toString
  | .take (n: Nat) => s!"take {n}"
  | .drop (n: Nat) => s!"drop {n}"
  | .append => s!"append"
  | .at (n : Nat) => s!"at {n}"
  | .set (n: Nat) => s!"set {n}"

inductive Component where
| merge
| branch
| fork
| pure
| join
| split
| queue
| sink
| exit
| tuple (l : TupOperation)
| op (o : Operation)
| cond (o : Condition)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString Component where
  toString
  | .merge => "merge"
  | .branch => "branch"
  | .fork => "fork"
  | .pure => "pure"
  | .split => "split"
  | .op o => s!"op {o}"
  | .cond o => s!"cond {o}"
  | .queue => "queue"
  | .exit => "exit"
  | .join => "join"
  | .sink => "sink"
  | .tuple l => s!"tuple {l}"

inductive RW where
| reads (l : List Reg)
| writes (l : List Reg)
| readsN (l : List Reg)
| writesN (l : List Reg)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString RW where
  toString
  | .reads l => s!"reads {l}"
  | .writes l => s!"writes {l}"
  -- [2, 3, 4, 5].foldl (fun (st : Σ T, T) x => ⟨st.1 × Nat, (st.2, x)⟩) ⟨_, 1⟩ |>.2
  -- Actually they output a list of values
  | .readsN l => s!"readsN {l}"
  | .writesN l => s!"writesN {l}"

inductive DFGandCFG where
| cfg (i : Instruction)
| dfg (i : Component)
| rw (i : RW)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString DFGandCFG where
  toString
  | .cfg i => toString i
  | .dfg i => toString i
  | .rw i => toString i

instance : JSType DFGandCFG where
  isSplit | .dfg .split => true | _ => false
  isJoin  | .dfg .join  => true | _ => false
  isPure  | .dfg .pure  => true | _ => false

def DFGandCFG.compare (a b : DFGandCFG) : Bool :=
  match a, b with
  | .rw (.reads _), .rw (.reads _) => true
  | .rw (.writes _), .rw (.writes _) => true
  | .rw (.readsN _), .rw (.readsN _) => true
  | .rw (.writesN _), .rw (.writesN _) => true
  | .dfg (.op _), .dfg (.op _) => true
  | .dfg (.cond _), .dfg (.cond _) => true
  | .dfg (.tuple _), .dfg (.tuple _) => true
  | .cfg (.Iop _ _ _ _), .cfg (.Iop _ _ _ _) => true
  | .cfg (.Inop _), .cfg (.Inop _) => true
  | .cfg (.Icond _ _ _ _), .cfg (.Icond _ _ _ _) => true
  | .cfg a, .cfg b
  | .dfg a, .dfg b => a == b
  | _, _ => false

instance : FuzzyCompare DFGandCFG where
  cmp := DFGandCFG.compare

abbrev CCCFG := ExprHigh String DFGandCFG

def extractList : DFGandCFG → List Nat
| .rw (.reads l) => l
| .rw (.writes l) => l
| .rw (.readsN l) => l
| .rw (.writesN l) => l
| _ => []

def getOp : DFGandCFG → Operation
| .dfg (.op op) => op
| _ => default

def getTuple : DFGandCFG → TupOperation
| .dfg (.tuple op) => op
| _ => default

def getIcond : DFGandCFG → Condition
| .dfg (.cond a) => a
| _ => default

end Graphiti.CFG
