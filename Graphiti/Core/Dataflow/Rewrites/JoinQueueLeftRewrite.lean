/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.Rewrites.QueueAbsorption

@[expose] public section

namespace Graphiti.JoinQueueLeftRewrite

open QueueAbsorption

def matcher : Pattern String (String × Nat) 2 := JoinQueue.matcher .left
@[drunfold_defs] abbrev lhs (types : Vector Nat 2) := JoinQueue.lhs .left types
@[drunfold_defs] abbrev lhs_extract (types : Vector Nat 2) := JoinQueue.lhs_extract .left types
theorem double_check_empty_snd (types : Vector Nat 2) : (lhs_extract types).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (types : Vector Nat 2) := JoinQueue.lhsLower .left types
@[drunfold_defs] abbrev rhs (m : Nat) := JoinQueue.rhs m
@[drunfold_defs] abbrev rhs_extract (m : Nat) := JoinQueue.rhs_extract m
@[drunfold_defs] abbrev rhsLower (m : Nat) := JoinQueue.rhsLower m
abbrev findRhs := JoinQueue.findRhs
abbrev rewrite : Rewrite String (String × Nat) := JoinQueue.rewrite .left

end Graphiti.JoinQueueLeftRewrite
