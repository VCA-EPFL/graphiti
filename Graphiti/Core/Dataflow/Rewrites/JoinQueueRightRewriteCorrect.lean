/-
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Dataflow.Rewrites.JoinQueueRightRewrite
public import Graphiti.Core.Dataflow.Rewrites.QueueAbsorptionCorrect

@[expose] public section

namespace Graphiti.JoinQueueRightRewrite

section Proof

variable [e : Environment Env.well_formed lhsLower]

noncomputable def verified_rewrite :
    VerifiedRewrite Env.well_formed rewrite.pattern (rewrite.rewrite (e.types.map ("", ·)) ("", e.max_type)) e.ε :=
  QueueAbsorption.JoinQueue.verified_rewrite .right

/--
info: 'Graphiti.JoinQueueRightRewrite.verified_rewrite' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms verified_rewrite

end Proof

end Graphiti.JoinQueueRightRewrite
