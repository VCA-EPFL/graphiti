/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Dataflow.Component

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.JoinSplitElim

open StringModule

variable (T : Vector Nat 2)
variable (M : Nat)

def identMatcher (s : String) : Pattern String (String × Nat) 2 := fun g => do
  let n ← ofOption' (.error s!"{decl_name%}: could not find '{s}'") <| g.modules.find? s
  unless "join" == n.2.1 do throw (.error s!"{decl_name%}: type of '{s}' is '{n.2}' instead of 'join'")
  let next1 ← ofOption' (.error s!"{decl_name%}: could not find next node") <| followInput g s "in1"
  unless "split" == next1.typ.1 do
    throw (.error s!"{decl_name%}: type of '{next1.inst}' is '{next1.typ}' instead of 'split'")
  unless next1.inputPort == "out1" do throw (.error s!"{decl_name%}: output port of split is incorrect")
  let next2 ← ofOption' (.error s!"{decl_name%}: could not find next node") <| followInput g s "in2"
  unless "split" == next2.typ.1 do
    throw (.error s!"{decl_name%}: type of '{next2.inst}' is '{next2.typ}' instead of 'split' 2")
  unless next2.inputPort == "out2" do throw (.error s!"{decl_name%}: output port of split is incorrect")

  return ([s, next1.inst], #v[n.2, next1.typ])

def matcher : Pattern String (String × Nat) 2 := fun g => do
  throw (.error s!"{decl_name%}: matcher not implemented")

@[drunfold_defs]
def lhs : ExprHigh String (String × Nat) := [graph|
    i_0 [type = "io"];
    o_out [type = "io"];

    split [type = "split", arg = $(T[1])];
    join [type = "join", arg = $(T[0])];

    i_0 -> split [to = "in1"];

    split -> join [from="out1", to="in1"];
    split -> join [from="out2", to="in2"];

    join -> o_out [from = "out1"];
  ]

@[drunfold_defs]
def lhs_extract := (lhs T).extract ["join", "split"] |>.get rfl
theorem double_check_empty_snd : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs]
def lhsLower := (lhs_extract T).fst.lower_TR.get rfl

@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i_0 [type = "io"];
    o_out [type = "io"];

    join [type = "pure", arg = $(M+1)];

    i_0 -> join [to = "in1"];
    join -> o_out [from = "out1"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs M).extract ["join"] |>.get rfl
@[drunfold_defs]
def rhsLower := (rhs_extract M).fst.lower_TR.get rfl
def findRhs mod := (rhs_extract 0).fst.modules.find? mod |>.map Prod.fst

def rewrite : Rewrite String (String × Nat) :=
  { abstractions := [],
    params := 2
    pattern := matcher,
    rewrite := λ l n => ⟨lhsLower (l.map (·.2)), rhsLower n.2⟩
    name := "join-split-elim"
    transformedNodes := [findRhs "join" |>.get rfl, .none]
    addedNodes := []
    fresh_types := fun x => (x.1, x.2+1)
  }

def targetedRewrite (s : String) := { rewrite with pattern := identMatcher s }

end Graphiti.JoinSplitElim
