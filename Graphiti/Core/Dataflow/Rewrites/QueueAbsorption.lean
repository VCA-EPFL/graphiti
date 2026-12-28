/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Dataflow.Component

/-!
# Shared queue-absorption rewrites (`mux` and `join`)

A `queue` feeding either data input of a `mux` or `join` can be absorbed into the target node's internal input buffer.
The left and right variants differ only in which input port receives the queue; this module defines both families once,
parameterized by `Side`.
-/

@[expose] public section

namespace Graphiti.QueueAbsorption

open StringModule

inductive Side where
  | left
  | right
deriving DecidableEq, Repr

/-- Match a `queue` whose `"out1"` connects to `targetPort` of a `targetType` module. -/
def queueIntoMatcher (targetType targetPort : String) : Pattern String (String × Nat) 2 := fun g => do
  let (.some list) ← g.modules.foldlM (λ s (inst, _, typ) => do
       if s.isSome then return s
       unless "queue" == typ.1 do return none

       let (.some dst) := followOutput g inst "out1" | return none
       unless targetType == dst.typ.1 ∧ dst.incomingPort = targetPort do return none

       return some ([inst, dst.inst], #v[typ, dst.typ])
    ) none | MonadExceptOf.throw RewriteError.done
  return list

namespace MuxQueue

def targetPort : Side → String
  | .left => "in2"
  | .right => "in3"

def matcher (side : Side) : Pattern String (String × Nat) 2 :=
  queueIntoMatcher "mux" (targetPort side)

variable (T : Vector Nat 2)
variable (M : Nat)

@[drunfold_defs]
def lhsLeft : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    i_3 [type = "io"];
    o_out [type = "io"];

    q [type = "queue", arg = $(T[0])];
    mux [type = "mux", arg = $(T[1])];

    i_3 -> mux [to="in3"];
    i_1 -> mux [to="in1"];
    i_2 -> q [to = "in1"];
    mux -> o_out [from="out1"];

    q -> mux [from="out1", to="in2"];
  ]

@[drunfold_defs]
def lhsRight : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    i_3 [type = "io"];
    o_out [type = "io"];

    q [type = "queue", arg = $(T[0])];
    mux [type = "mux", arg = $(T[1])];

    i_2 -> mux [to="in2"];
    i_1 -> mux [to="in1"];
    i_3 -> q [to = "in1"];
    mux -> o_out [from="out1"];

    q -> mux [from="out1", to="in3"];
  ]

@[drunfold_defs]
def lhs : Side → Vector Nat 2 → ExprHigh String (String × Nat)
  | .left, T => lhsLeft T
  | .right, T => lhsRight T

@[drunfold_defs]
def lhs_extract (side : Side) (T : Vector Nat 2) :=
  match side with
  | .left => (lhsLeft T).extract ["q", "mux"] |>.get rfl
  | .right => (lhsRight T).extract ["q", "mux"] |>.get rfl

@[drunfold_defs]
def lhsLower (side : Side) (T : Vector Nat 2) :=
  match side with
  | .left => ((lhsLeft T).extract ["q", "mux"] |>.get rfl).fst.lower_TR.get rfl
  | .right => ((lhsRight T).extract ["q", "mux"] |>.get rfl).fst.lower_TR.get rfl

@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    i_3 [type = "io"];
    o_out [type = "io"];

    mux [type = "mux", arg = $(M+1)];

    i_3 -> mux [to="in3"];
    i_1 -> mux [to="in1"];
    i_2 -> mux [to = "in2"];
    mux -> o_out [from="out1"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs M).extract ["mux"] |>.get rfl

@[drunfold_defs]
def rhsLower := (rhs_extract M).fst.lower_TR.get rfl

def findRhs mod := (rhs_extract 0).fst.modules.lookup mod |>.map Prod.fst

def rewrite (side : Side) : Rewrite String (String × Nat) :=
  { abstractions := [],
    params := 2
    pattern := matcher side,
    rewrite := λ l m => ⟨lhsLower side (l.map (·.2)), rhsLower m.2⟩
    name := match side with | .left => "mux-queue-left" | .right => "mux-queue-right"
    transformedNodes := [.none, findRhs "mux"]
    addedNodes := []
    fresh_types := fun x => (x.1, x.2+1)
  }

end MuxQueue

namespace JoinQueue

def targetPort : Side → String
  | .left => "in1"
  | .right => "in2"

def matcher (side : Side) : Pattern String (String × Nat) 2 :=
  queueIntoMatcher "join" (targetPort side)

variable (types : Vector Nat 2)
variable (m : Nat)

@[drunfold_defs]
def lhsLeft : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    o_out [type = "io"];

    q [type = "queue", arg = $(types[0])];
    join [type = "join", arg = $(types[1])];

    i_1 -> q [to = "in1"];
    i_2 -> join [to = "in2"];
    join -> o_out [from="out1"];

    q -> join [from="out1", to="in1"];
  ]

@[drunfold_defs]
def lhsRight : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    o_out [type = "io"];

    q [type = "queue", arg = $(types[0])];
    join [type = "join", arg = $(types[1])];

    i_2 -> q [to = "in1"];
    i_1 -> join [to = "in1"];
    join -> o_out [from="out1"];

    q -> join [from="out1", to="in2"];
  ]

@[drunfold_defs]
def lhs : Side → Vector Nat 2 → ExprHigh String (String × Nat)
  | .left, types => lhsLeft types
  | .right, types => lhsRight types

@[drunfold_defs]
def lhs_extract (side : Side) (types : Vector Nat 2) :=
  match side with
  | .left => (lhsLeft types).extract ["q", "join"] |>.get rfl
  | .right => (lhsRight types).extract ["q", "join"] |>.get rfl

@[drunfold_defs]
def lhsLower (side : Side) (types : Vector Nat 2) :=
  match side with
  | .left => ((lhsLeft types).extract ["q", "join"] |>.get rfl).fst.lower_TR.get rfl
  | .right => ((lhsRight types).extract ["q", "join"] |>.get rfl).fst.lower_TR.get rfl

@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i_1 [type = "io"];
    i_2 [type = "io"];
    o_out [type = "io"];

    join [type = "join", arg = $(m+1)];

    i_1 -> join [to="in1"];
    i_2 -> join [to="in2"];
    join -> o_out [from="out1"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs m).extract ["join"] |>.get rfl

@[drunfold_defs]
def rhsLower := (rhs_extract m).fst.lower_TR.get rfl

def findRhs mod := (rhs_extract 0).fst.modules.lookup mod |>.map Prod.fst

def rewrite (side : Side) : Rewrite String (String × Nat) :=
  { abstractions := [],
    params := 2,
    pattern := matcher side,
    rewrite := λ l m => ⟨lhsLower side (l.map (·.2)), rhsLower m.2⟩
    name := match side with | .left => "join-queue-left" | .right => "join-queue-right"
    transformedNodes := [.none, findRhs "join"]
    addedNodes := []
    fresh_types := fun x => (x.1, x.2+1)
  }

end JoinQueue

end Graphiti.QueueAbsorption
