/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter
public import Graphiti.Core.Dataflow.NonPureMatchers

/-!
# Loop region matchers for dataflow circuits

Matches the loop body and back-edge regions around an `initBool`/`mux`/`branch` loop so `Dataflow.lean` can reduce
them to pure nodes before applying `LoopRewrite2` or `WhileLoopRewrite`.
-/

@[expose] public section

namespace Graphiti.LoopMatchers

def boxLoopBody (initNode : Option String) (g : ExprHigh String (String × Nat)) : RewriteResultSL (List String × List (Connection String)) := do
 let (.some list) ← g.modules.foldlM (λ s inst (pmap, typ) => do
      if s.isSome then return s
      unless (match initNode with | .some initNode' => inst == initNode' | .none => typ.1 == "initBool") do return none

      let (.some mux) := followOutput g inst "out1" | return none
      unless "mux" == mux.typ.1 && mux.incomingPort = "in1" do return none

      let (.some muxNext) := followOutput g mux.inst "out1" | return none

      let (.some condition_fork) := followInput g inst "in1" | return none
      unless "fork2" == condition_fork.typ.1 do return none

      let (.some tag_split) := followInput g condition_fork.inst "in1" | return none
      unless "split" == tag_split.typ.1 do return none

      let (.some tagPrev) := followInput g tag_split.inst "in1" | return none

      -- as an extra check, the tag_split should be feeding a Branch
      let (.some branch) := followOutput g tag_split.inst "out1" | return none
      unless "branch" == branch.typ.1 do return none

      let (.some scc) := findClosedRegion g mux.inst tag_split.inst | return none
      return some (scc.erase mux.inst |>.erase tag_split.inst,
        [ ⟨⟨.internal mux.inst, muxNext.outgoingPort⟩, ⟨.internal muxNext.inst, muxNext.incomingPort⟩⟩
        , ⟨⟨.internal tagPrev.inst, tagPrev.incomingPort⟩, ⟨.internal tag_split.inst, tagPrev.outgoingPort⟩⟩])
    ) none | MonadExceptOf.throw RewriteError.done
  return list

def boxLoopBodyOther (initNode : Option String) : Pattern String (String × Nat) 0 := fun g => do
 let (.some list) ← g.modules.foldlM (λ s inst (pmap, typ) => do
      if s.isSome then return s
      unless (match initNode with | .some initNode' => inst == initNode' | .none => typ.1 == "initBool") do return none

      let (.some mux) := followOutput g inst "out1" | return none
      unless "mux" == mux.typ.1 && mux.incomingPort = "in1" do return none

      let (.some condition_fork) := followInput g inst "in1" | return none
      unless "fork2" == condition_fork.typ.1 do return none

      let (.some tag_split) := followInput g condition_fork.inst "in1" | return none
      unless "split" == tag_split.typ.1 do return none

      -- as an extra check, the tag_split should be feeding a Branch
      let (.some branch) := followOutput g tag_split.inst "out1" | return none
      unless "branch" == branch.typ.1 do return none

      let (.some first) := followOutput g mux.inst "out1" | return none
      -- let (.some first) := followOutput g first.inst "out1" | return none

      let (.some last') := followInput g tag_split.inst "in1" | return none
      let (.some last) := followInput g last'.inst "in1" | return none

      if last'.inst = first.inst then return none

      return some ([first.inst, last.inst], #v[])
    ) none | MonadExceptOf.throw RewriteError.done
  return list

def boxLoopBodyOther' : Pattern String (String × Nat) 0 := fun g => do
  let (.cons inp _ .nil) := g.modules.filter (λ _ (p, _) => p.input.any (λ a b => g.portIsIO b)) | throw .done
  let (.cons out _ .nil) := g.modules.filter (λ _ (p, _) => p.output.any (λ a b => g.portIsIO b)) | throw .done
  return ([inp, out], #v[])

/--
The branch at the end of a loop, and the first and the last node on the way from its first output back to the mux.  This
is where the body of a `while` loop is.  There is no match if the branch is directly connected to the mux.
-/
def backEdge (initNode : Option String) (g : ExprHigh String (String × Nat)) :
    RewriteResultSL (String × NextNode String (String × Nat) × NextNode String (String × Nat)) := do
  let (.some ends) ← g.modules.foldlM (λ s inst (_, typ) => do
      if s.isSome then return s
      unless (match initNode with | .some initNode' => inst == initNode' | .none => typ.1 == "initBool") do return none

      let (.some mux) := followOutput g inst "out1" | return none
      unless "mux" == mux.typ.1 && mux.incomingPort == "in1" do return none

      let (.some condition_fork) := followInput g inst "in1" | return none
      unless "fork2" == condition_fork.typ.1 do return none

      let (.some branch) := followOutput g condition_fork.inst "out1" | return none
      unless "branch" == branch.typ.1 && branch.incomingPort == "in2" do return none

      let (.some first) := followOutput g branch.inst "out1" | return none
      if first.inst == mux.inst then return none

      let (.some last) := followInput g mux.inst "in3" | return none
      return some (branch.inst, first, last)
    ) none | MonadExceptOf.throw RewriteError.done
  return ends

/-- The nodes between the first output of the branch and the mux. -/
def boxBackEdge (initNode : Option String) : Pattern String (String × Nat) 0 := fun g => do
  let (_, first, last) ← backEdge initNode g
  let (.some region) := findClosedRegion g first.inst last.inst | throw .done
  return (region, #v[])

/--
The ends of the part of the back edge that the oracle has to simplify next.  It is in front of the pure node at the end of the
back edge, and starts after the closest pure node that all of it depends on.  In contrast to `boxLoopBodyOther`, there may
be no such node, and then the part starts after the branch.
-/
def boxBackEdgeOther (initNode : Option String) : Pattern String (String × Nat) 0 := fun g => do
  let isPure (typ : String × Nat) := typ.1 == "pure"
  let (branch, first, last) ← backEdge initNode g
  let (.some last) := if isPure last.typ then followInput g last.inst "in1" else some last | throw .done
  if last.inst == branch then throw .done
  let (.some region) := findClosedRegion g first.inst last.inst | throw .done
  let starts := region.filterMap fun n => do
    guard <| n != last.inst && (g.modules.find? n).any (isPure ·.2)
    return (n, (← findClosedRegion g n last.inst).length)
  let start := starts.foldl (fun s n => if s.all (n.2 < ·.2) then some n else s) none
  return ([start.elim branch (·.1), last.inst], #v[])

end Graphiti.LoopMatchers
