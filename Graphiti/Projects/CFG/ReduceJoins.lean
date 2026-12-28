/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.PureRewrites

/-!
# Deterministic reduction of joins and splits in a region

The splits after the input of a region take it apart, and the joins put the components together again.  If the first join
takes two components, then the splits can be rearranged until both of them are the outputs of the same split, and the join
and this split are eliminated.  This is repeated until there are no joins left.  The path from the input of the region to a
component determines the steps, so there is nothing to search for.

The pure nodes on the way are only moved if they are in between two nodes that a step rewrites.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-- The rewrite has to match, unless it is `optional`. -/
def ofStep {β γ δ} (optional : Bool) (msg : String) (r : δ ⊕ δ) : RewriteResult β γ δ :=
  if optional then pure (getVal r) else ofMatch msg r

/--
Apply the steps one after the other, and apply `norm` after each of them.  `upd` renames the nodes in the remaining steps.
A step that is `optional` is skipped if it does not match.
-/
def applySteps {α} [Repr α] (rewrite : α → Rewrite String DFGandCFG) (optional : α → Bool)
    (upd : AssocList String (Option String) → List α → RewriteResult String DFGandCFG (List α))
    (norm : RWTree (Rewrite String DFGandCFG)) (g : IndexedGraph DFGandCFG) :
    List α → Nat → RewriteResult String DFGandCFG (IndexedGraph DFGandCFG)
| _, 0 => fun st => .error (.error "No fuel") st
| [], _ => pure g
| step :: rst, fuel+1 => do
  let r ← rewriteAndUpd upd (g, rst) (rewrite step) >>= ofStep (optional step) s!"could not apply {repr step}"
  let (g, rst) ← norm.execUpd upd r
  applySteps rewrite optional upd norm g rst fuel

inductive StepKind where
/-- Move a pure node to the other side of the split or join.  There may be none. -/
| pureSplitLeft | pureSplitRight | pureJoinLeft | pureJoinRight
| splitAssocL | splitAssocR | splitComm | joinSplitElim
deriving Repr, DecidableEq

/-- A rewrite of the split or join `node`. -/
structure Step where
  kind : StepKind
  node : String
deriving Repr, DecidableEq

def Step.rewrite : Step → RewriteHigh String DFGandCFG
| ⟨.pureSplitLeft, s⟩ => DFGandCFG.PureSplitLeft.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s
| ⟨.pureSplitRight, s⟩ => DFGandCFG.PureSplitRight.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s
| ⟨.pureJoinLeft, s⟩ => DFGandCFG.PureJoinLeft.rewrite.restrict fun (v : Vector _ 2) => v[1].name == s
| ⟨.pureJoinRight, s⟩ => DFGandCFG.PureJoinRight.rewrite.restrict fun (v : Vector _ 2) => v[1].name == s
| ⟨.splitAssocL, s⟩ => DFGandCFG.SplitAssocL.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s
| ⟨.splitAssocR, s⟩ => DFGandCFG.SplitAssocR.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s
| ⟨.splitComm, s⟩ => DFGandCFG.SplitComm.rewrite.restrict fun (v : Vector _ 1) => v[0].name == s
| ⟨.joinSplitElim, s⟩ => DFGandCFG.JoinSplitElim.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s

def Step.optional (s : Step) : Bool := s.kind matches .pureSplitLeft | .pureSplitRight | .pureJoinLeft | .pureJoinRight

def Step.upd (m : AssocList String (Option String)) (l : List Step) : RewriteResult String DFGandCFG (List Step) :=
  return l.map fun s => { s with node := ((m.find? s.node).getD s.node).getD s.node }

/-- The splits on the way to an input of a node, the first one in front, and whether the way takes their first output. -/
def splitPath (l : GraphLookup String DFGandCFG) (path : List (String × Bool)) : Nat → String → String → List (String × Bool)
| 0, _, _ => path
| fuel+1, node, port =>
  match l.followInput node ⟨.top, port⟩ with
  | some p =>
    if JSType.isSplit p.typ then splitPath l ((p.inst, p.incomingPort == "out1") :: path) fuel p.inst "in1"
    else if JSType.isPure p.typ then splitPath l path fuel p.inst "in1"
    else path
  | none => path

/--
Move the component at the end of `path`, which starts at the output `first` of the split `s`, to this output.  Every
rotation of `s` with the next split removes that split from the path.
-/
def liftComponent (s : String) (first : Bool) (path : List (String × Bool)) : List Step :=
  path.flatMap fun (t, d) => (if d = first then [⟨.splitComm, t⟩] else []) ++
    if first then [⟨.pureSplitLeft, s⟩, ⟨.splitAssocR, s⟩] else [⟨.pureSplitRight, s⟩, ⟨.splitAssocL, s⟩]

/-- Make the components at the end of two paths the first and the second output of the split where the paths part. -/
def bringTogether : List (String × Bool) → List (String × Bool) → Option (List Step)
| (s, a) :: p, (t, b) :: q =>
  if s ≠ t then none
  else if a = b then bringTogether p q
  else some <| liftComponent s a p ++ liftComponent s b q ++ if a then [] else [⟨.splitComm, s⟩]
| _, _ => none

/-- The steps that eliminate the join `j`, if both of its inputs are components of the same value. -/
def planJoin (l : GraphLookup String DFGandCFG) (fuel : Nat) (j : String) : Option (List Step) := do
  let (_, _, typ) ← l.node j
  guard (JSType.isJoin typ)
  let steps ← bringTogether (splitPath l [] fuel j "in1") (splitPath l [] fuel j "in2")
  return steps ++ [⟨.pureJoinLeft, j⟩, ⟨.pureJoinRight, j⟩, ⟨.joinSplitElim, j⟩]

def composePure : RWTree (RewriteHigh String DFGandCFG) := .fix (.base DFGandCFG.PureSeqComp.rewrite)

/-- Eliminate at most `fuel` joins in a region. -/
def reduceJoins (slice : GraphSlice) (fuel : Nat) (g : IndexedGraph DFGandCFG) : RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) := do
  match fuel with
  | 0 => return g
  | fuel+1 =>
    let nodes := (regionToNodes g.lookup slice).getD []
    match nodes.findSome? (planJoin g.lookup g.lookup.size) with
    | none => return g
    | some steps =>
      let g ← applySteps (·.rewrite.lower) Step.optional Step.upd (RewriteHigh.lower <$> composePure) g steps (steps.length+1)
      reduceJoins slice fuel g

/-- The region is a single pure node. -/
def isPureRegion (l : GraphLookup String DFGandCFG) (slice : GraphSlice) : Bool :=
  match regionToNodes l slice with
  | some [n] => (l.node n).any (JSType.isPure ·.2.2)
  | _ => false

end Graphiti.CFG
