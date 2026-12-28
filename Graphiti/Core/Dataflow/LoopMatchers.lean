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

Matches the body of an `initBool`/`mux`/`branch` loop so `Dataflow.lean` can reduce it to a pure node before applying
`LoopRewrite2`.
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

end Graphiti.LoopMatchers
