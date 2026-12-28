/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.Rewrites.QueueAbsorption

@[expose] public section

namespace Graphiti.MuxQueueRightRewrite

open QueueAbsorption

def matcher : Pattern String (String × Nat) 2 := MuxQueue.matcher .right
@[drunfold_defs] abbrev lhs (T : Vector Nat 2) := MuxQueue.lhs .right T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 2) := MuxQueue.lhs_extract .right T
theorem double_check_empty_snd (T : Vector Nat 2) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 2) := MuxQueue.lhsLower .right T
@[drunfold_defs] abbrev rhs (M : Nat) := MuxQueue.rhs M
@[drunfold_defs] abbrev rhs_extract (M : Nat) := MuxQueue.rhs_extract M
@[drunfold_defs] abbrev rhsLower (M : Nat) := MuxQueue.rhsLower M
abbrev findRhs := MuxQueue.findRhs
abbrev rewrite : Rewrite String (String × Nat) := MuxQueue.rewrite .right

end Graphiti.MuxQueueRightRewrite
