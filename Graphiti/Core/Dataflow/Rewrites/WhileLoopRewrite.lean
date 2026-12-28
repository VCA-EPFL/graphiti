/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter
public meta import Graphiti.Core.Rewriter
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Dataflow.Component

@[expose] public section

/-!
# Out-of-order execution of loops that test their condition first

`LoopRewrite2` expects a loop whose whole body is in front of the branch, like in `do ... while`.  In a `while` loop only the
condition is in front of the branch, and the rest of the body, the node `body`, is on the way back to the mux.
-/

namespace Graphiti.WhileLoopRewrite

open StringModule

def matcher (initNode : Option String) : Pattern String (String × Nat) 7 := fun g => do
  let (.some list) ← g.modules.foldlM (λ s (inst, _, typ) => do
       if s.isSome then return s
       unless (match initNode with | .some initNode' => inst == initNode' | .none => typ.1 == "initBool") do return none

       let (.some mux) := followOutput g inst "out1" | return none
       unless "mux" == mux.typ.1 && mux.incomingPort == "in1" do return none

       let (.some cond) := followOutput g mux.inst "out1" | return none
       unless "pure" == cond.typ.1 do return none

       let (.some cond_split) := followOutput g cond.inst "out1" | return none
       unless "split" == cond_split.typ.1 do return none

       let (.some cond_fork) := followOutput g cond_split.inst "out2" | return none
       unless "fork2" == cond_fork.typ.1 do return none

       let (.some branch) := followOutput g cond_split.inst "out1" | return none
       unless "branch" == branch.typ.1 do return none

       let (.some body) := followOutput g branch.inst "out1" | return none
       unless "pure" == body.typ.1 do return none

       let (.some mux') := followOutput g body.inst "out1" | return none
       unless mux'.inst == mux.inst && mux'.incomingPort == "in3" do return none

       return some ([mux.inst, cond_fork.inst, branch.inst, cond_split.inst, cond.inst, inst, body.inst],
         #v[mux.typ, cond_fork.typ, branch.typ, cond_split.typ, cond.typ, typ, body.typ])
    ) none | MonadExceptOf.throw RewriteError.done
  return list

variable (T : Vector Nat 7)
variable (M : Nat)

@[drunfold_defs]
def lhs : ExprHigh String (String × Nat) := [graph|
    i_in [type = "io"];
    o_out [type = "io"];

    mux [type = "mux", arg = $(T[0])];
    cond_fork [type = "fork2", arg = $(T[1])];
    branch [type = "branch", arg = $(T[2])];
    cond_split [type = "split", arg = $(T[3])];
    cond [type = "pure", arg = $(T[4])];
    loop_init [type = "initBool", arg = $(T[5])];
    body [type = "pure", arg = $(T[6])];

    i_in -> mux [to="in2"];
    branch -> o_out [from="out2"];

    loop_init -> mux [from="out1", to="in1"];
    mux -> cond [from="out1", to="in1"];
    cond -> cond_split [from="out1", to="in1"];
    cond_split -> branch [from="out1", to="in1"];
    cond_split -> cond_fork [from="out2", to="in1"];
    cond_fork -> branch [from="out1", to="in2"];
    cond_fork -> loop_init [from="out2", to="in1"];
    branch -> body [from="out1", to="in1"];
    body -> mux [from="out1", to="in3"];
  ]

@[drunfold_defs]
def lhs_extract := (lhs T).extract ["mux", "cond_fork", "branch", "cond_split", "cond", "loop_init", "body"] |>.get rfl
theorem double_check_empty_snd : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs]
def lhsLower := lhs_extract T |>.fst.lower_TR.get rfl

/-- The tag goes around both `cond` and `body`, so that these two nodes do not change. -/
@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i_in [type = "io"];
    o_out [type = "io"];

    tagger [type = "tag_untagger_val", arg = $(M+1)];
    merge [type = "merge2", arg = $(M+2)];
    split_tag [type = "split", arg = $(M+3)];
    cond [type = "pure", arg = $(T[4])];
    cond_split [type = "split", arg = $(M+4)];
    join_tag [type = "join", arg = $(M+5)];
    branch [type = "branch", arg = $(M+6)];
    split_tag_body [type = "split", arg = $(M+7)];
    body [type = "pure", arg = $(T[6])];
    join_tag_body [type = "join", arg = $(M+8)];

    i_in -> tagger [to="in2"];
    tagger -> o_out [from="out2"];

    tagger -> merge [from="out1", to="in2"];
    merge -> split_tag [from="out1", to="in1"];
    split_tag -> cond [from="out2", to="in1"];
    cond -> cond_split [from="out1", to="in1"];
    split_tag -> join_tag [from="out1", to="in1"];
    cond_split -> join_tag [from="out1", to="in2"];
    join_tag -> branch [from="out1", to="in1"];
    cond_split -> branch [from="out2", to="in2"];
    branch -> split_tag_body [from="out1", to="in1"];
    split_tag_body -> body [from="out2", to="in1"];
    split_tag_body -> join_tag_body [from="out1", to="in1"];
    body -> join_tag_body [from="out1", to="in2"];
    join_tag_body -> merge [from="out1", to="in1"];
    branch -> tagger [from="out2", to="in1"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs T M).extract ["branch", "cond_split", "cond", "body", "merge", "tagger", "split_tag", "join_tag",
  "split_tag_body", "join_tag_body"] |>.get rfl
@[drunfold_defs]
def rhsLower := (rhs_extract T M).fst.lower_TR.get rfl
def findRhs mod := (rhs_extract (Vector.replicate 7 0) 0).fst.modules.lookup mod |>.map Prod.fst

def rewrite (initNode : Option String) : Rewrite String (String × Nat) :=
  {
    params := 7
    pattern := matcher initNode
    rewrite := λ l n => ⟨lhsLower (l.map (·.2)), rhsLower (l.map (·.2)) n.2⟩
    name := .some "while-loop-rewrite"
    transformedNodes := [ .none, .none, findRhs "branch" |>.get rfl, findRhs "cond_split" |>.get rfl, findRhs "cond" |>.get rfl
                        , .none, findRhs "body" |>.get rfl]
    addedNodes := [ findRhs "merge" |>.get rfl, findRhs "tagger" |>.get rfl, findRhs "split_tag" |>.get rfl
                  , findRhs "join_tag" |>.get rfl, findRhs "split_tag_body" |>.get rfl, findRhs "join_tag_body" |>.get rfl]
    fresh_types := fun x => (x.1, x.2+8)
  }

namespace Test

/-- info: true -/
#guard_msgs in
#eval matcher .none (lhs #v[1, 2, 3, 4, 5, 6, 7]) == .ok
  ( ["mux", "cond_fork", "branch", "cond_split", "cond", "loop_init", "body"]
  , #v[("mux", 1), ("fork2", 2), ("branch", 3), ("split", 4), ("pure", 5), ("initBool", 6), ("pure", 7)])

end Test

end Graphiti.WhileLoopRewrite
