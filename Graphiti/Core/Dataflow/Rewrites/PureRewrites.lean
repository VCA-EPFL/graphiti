/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.Dataflow.Component
public import Graphiti.Core.Dataflow.NonPureMatchers

@[expose] public section

/-!
# Rewrites converting datapath nodes into `pure` nodes

This file transforms every node in a datapath into a `pure` module with a combination of `split`s and `join`s.  This
format can then be optimised externally by egg, and the proof can be reconstructed on the graph.
-/

namespace Graphiti.PureRewrites

open StringModule

/-- Match a single node whose type tag equals `expected`. -/
def extractSingleType (expected : String) (typ : String × Nat) : RewriteResultSL (Vector (String × Nat) 1) := do
  unless typ.1 == expected do throw .done
  return #v[typ]

/-- Placeholder pattern for rewrites that are always driven by `specialisedPureRewrites`. -/
def unimplementedMatcher (label : String) : Pattern String (String × Nat) 1 := fun _ =>
  throw (.error s!"{label}: matcher not implemented")

/-! ### Shared templates for unary and binary pure conversions -/

@[drunfold_defs]
def unaryLhs (ty : String) (T : Vector Nat 1) : ExprHigh String (String × Nat) := [graphv2|
    i [io];
    o [io];

    op [type = $((ty, T[0]))];

    i -> op.in1;
    op.out1 -> o;
  ]

@[drunfold_defs]
def unaryLhsExtract (ty : String) (T : Vector Nat 1) := (unaryLhs ty T).extract ["op"] |>.get rfl

@[drunfold_defs]
def unaryLhsLower (ty : String) (T : Vector Nat 1) := (unaryLhsExtract ty T).fst.lower_TR.get rfl

@[drunfold_defs]
def unaryRhs (M : Nat) : ExprHigh String (String × Nat) := [graph|
    i [type = "io"];
    o [type = "io"];

    op [type = "pure", arg = $(M+1)];

    i -> op [to="in1"];
    op -> o [from="out1"];
  ]

@[drunfold_defs]
def unaryRhsExtract (M : Nat) := (unaryRhs M).extract ["op"] |>.get rfl

@[drunfold_defs]
def unaryRhsLower (M : Nat) := (unaryRhsExtract M).fst.lower_TR.get rfl

def unaryFindRhs (mod : String) := (unaryRhsExtract 0).fst.modules.lookup mod |>.map Prod.fst

abbrev mkUnaryRewrite (ty rwName : String) (matcher : Pattern String (String × Nat) 1) :
    Rewrite String (String × Nat) where
  abstractions := []
  params := 1
  pattern := matcher
  rewrite := fun l n => ⟨unaryLhsLower ty (l.map (·.2)), unaryRhsLower n.2⟩
  name := .some rwName
  transformedNodes := [unaryFindRhs "op" |>.get rfl]
  fresh_types := fun x => (x.1, x.2+1)

@[drunfold_defs]
def binaryLhs (ty : String) (T : Vector Nat 1) : ExprHigh String (String × Nat) := [graphv2|
    i1 [io];
    i2 [io];
    o [io];

    op [type = $((ty, T[0]))];

    i1 -> op.in1;
    i2 -> op.in2;
    op.out1 -> o;
  ]

@[drunfold_defs]
def binaryLhsExtract (ty : String) (T : Vector Nat 1) := (binaryLhs ty T).extract ["op"] |>.get rfl

@[drunfold_defs]
def binaryLhsLower (ty : String) (T : Vector Nat 1) := (binaryLhsExtract ty T).fst.lower_TR.get rfl

@[drunfold_defs]
def binaryRhs (M : Nat) : ExprHigh String (String × Nat) := [graph|
    i1 [type = "io"];
    i2 [type = "io"];
    o [type = "io"];

    join [type = "join", arg = $(M+1)];
    op [type = "pure", arg = $(M+2)];

    i1 -> join [to="in1"];
    i2 -> join [to="in2"];
    join -> op [from="out1", to="in1"];
    op -> o [from="out1"];
  ]

@[drunfold_defs]
def binaryRhsExtract (M : Nat) := (binaryRhs M).extract ["op", "join"] |>.get rfl

@[drunfold_defs]
def binaryRhsLower (M : Nat) := (binaryRhsExtract M).fst.lower_TR.get rfl

def binaryFindRhs (mod : String) := (binaryRhsExtract 0).fst.modules.lookup mod |>.map Prod.fst

abbrev mkBinaryRewrite (ty rwName : String) (matcher : Pattern String (String × Nat) 1) :
    Rewrite String (String × Nat) where
  abstractions := []
  params := 1
  pattern := matcher
  rewrite := fun l n => ⟨binaryLhsLower ty (l.map (·.2)), binaryRhsLower n.2⟩
  name := .some rwName
  transformedNodes := [binaryFindRhs "op" |>.get rfl]
  addedNodes := [binaryFindRhs "join" |>.get rfl]
  fresh_types := fun x => (x.1, x.2+2)

/-! ### Unary node rewrites -/

namespace Constant
def extract_type := extractSingleType "constant"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := unaryLhs "constant" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := unaryLhsExtract "constant" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := unaryLhsLower "constant" T
@[drunfold_defs] abbrev rhs (M : Nat) := unaryRhs M
@[drunfold_defs] abbrev rhsLower (M : Nat) := unaryRhsLower M
def rewrite := mkUnaryRewrite "constant" "pure-constant" matcher
end Constant

namespace ConstantNat
def extract_type := extractSingleType "constantNat"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := unaryLhs "constantNat" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := unaryLhsExtract "constantNat" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := unaryLhsLower "constantNat" T
@[drunfold_defs] abbrev rhs (M : Nat) := unaryRhs M
@[drunfold_defs] abbrev rhsLower (M : Nat) := unaryRhsLower M
def rewrite := mkUnaryRewrite "constantNat" "pure-constant-nat" matcher
end ConstantNat

namespace ConstantBool
def extract_type := extractSingleType "constantBool"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := unaryLhs "constantBool" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := unaryLhsExtract "constantBool" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := unaryLhsLower "constantBool" T
@[drunfold_defs] abbrev rhs (M : Nat) := unaryRhs M
@[drunfold_defs] abbrev rhsLower (M : Nat) := unaryRhsLower M
def rewrite := mkUnaryRewrite "constantBool" "pure-constant-bool" matcher
end ConstantBool

namespace Operator1
def extract_type := extractSingleType "operator1"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := unaryLhs "operator1" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := unaryLhsExtract "operator1" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := unaryLhsLower "operator1" T
@[drunfold_defs] abbrev rhs (M : Nat) := unaryRhs M
@[drunfold_defs] abbrev rhs_extract (M : Nat) := unaryRhsExtract M
@[drunfold_defs] abbrev rhsLower (M : Nat) := unaryRhsLower M
def rewrite := mkUnaryRewrite "operator1" "pure-operator1" matcher
end Operator1

namespace CondOperator1
def extract_type := extractSingleType "cond_operator1"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := unaryLhs "cond_operator1" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := unaryLhsExtract "cond_operator1" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := unaryLhsLower "cond_operator1" T
@[drunfold_defs] abbrev rhs (M : Nat) := unaryRhs M
@[drunfold_defs] abbrev rhs_extract (M : Nat) := unaryRhsExtract M
@[drunfold_defs] abbrev rhsLower (M : Nat) := unaryRhsLower M
def rewrite := mkUnaryRewrite "cond_operator1" "pure-cond_operator1" matcher
end CondOperator1

/-! ### Binary node rewrites -/

namespace Operator2
def extract_type := extractSingleType "operator2"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := binaryLhs "operator2" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := binaryLhsExtract "operator2" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := binaryLhsLower "operator2" T
@[drunfold_defs] abbrev rhs (M : Nat) := binaryRhs M
@[drunfold_defs] abbrev rhs_extract (M : Nat) := binaryRhsExtract M
@[drunfold_defs] abbrev rhsLower (M : Nat) := binaryRhsLower M
def rewrite := mkBinaryRewrite "operator2" "pure-operator2" matcher
end Operator2

namespace CondOperator2
def extract_type := extractSingleType "cond_operator2"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"
@[drunfold_defs] abbrev lhs (T : Vector Nat 1) := binaryLhs "cond_operator2" T
@[drunfold_defs] abbrev lhs_extract (T : Vector Nat 1) := binaryLhsExtract "cond_operator2" T
theorem double_check_empty_snd (T : Vector Nat 1) : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs] abbrev lhsLower (T : Vector Nat 1) := binaryLhsLower "cond_operator2" T
@[drunfold_defs] abbrev rhs (M : Nat) := binaryRhs M
@[drunfold_defs] abbrev rhs_extract (M : Nat) := binaryRhsExtract M
@[drunfold_defs] abbrev rhsLower (M : Nat) := binaryRhsLower M
def rewrite := mkBinaryRewrite "cond_operator2" "pure-cond_operator2" matcher
end CondOperator2

/-! ### Ternary and fork rewrites -/

namespace Operator3

def extract_type := extractSingleType "operator3"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"

variable (T : Vector Nat 1)
variable (M : Nat)

@[drunfold_defs]
def lhs : ExprHigh String (String × Nat) := [graph|
    i1 [type = "io"];
    i2 [type = "io"];
    i3 [type = "io"];
    o [type = "io"];

    op [type = "operator3", arg = $(T[0])];

    i1 -> op [to="in1"];
    i2 -> op [to="in2"];
    i3 -> op [to="in3"];
    op -> o [from="out1"];
  ]

@[drunfold_defs]
def lhs_extract := (lhs T).extract ["op"] |>.get rfl
theorem double_check_empty_snd : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs]
def lhsLower := (lhs_extract T).fst.lower_TR.get rfl

@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i1 [type = "io"];
    i2 [type = "io"];
    i3 [type = "io"];
    o [type = "io"];

    join1 [type = "join", arg = $(M+1)];
    join2 [type = "join", arg = $(M+2)];
    op [type = "pure", arg = $(M+3)];

    i1 -> join2 [to="in1"];
    i2 -> join1 [to="in1"];
    i3 -> join1 [to="in2"];

    join1 -> join2 [from="out1",to="in2"];
    join2 -> op [from="out1", to="in1"];

    op -> o [from="out1"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs M).extract ["op", "join1", "join2"] |>.get rfl
@[drunfold_defs]
def rhsLower := (rhs_extract M).fst.lower_TR.get rfl
def findRhs mod := (rhs_extract 0).fst.modules.lookup mod |>.map Prod.fst

def rewrite : Rewrite String (String × Nat) :=
  { abstractions := []
    params := 1
    pattern := matcher
    rewrite := λ l n => ⟨lhsLower (l.map (·.2)), rhsLower n.2⟩
    name := .some "pure-operator3"
    transformedNodes := [findRhs "op" |>.get rfl]
    addedNodes := [findRhs "join1" |>.get rfl, findRhs "join2" |>.get rfl]
    fresh_types :=fun x => (x.1, x.2+3)
  }

end Operator3

namespace Fork

def extract_type := extractSingleType "fork2"
def match_node := Graphiti.match_node extract_type
def matcher := unimplementedMatcher s!"{decl_name%}"

variable (T : Vector Nat 1)
variable (M : Nat)

@[drunfold_defs]
def lhs : ExprHigh String (String × Nat) := [graph|
    i [type = "io"];
    o1 [type = "io"];
    o2 [type = "io"];

    fork [type = "fork2", arg = $(T[0])];

    i -> fork [to="in1"];
    fork -> o1 [from="out1"];
    fork -> o2 [from="out2"];
  ]

@[drunfold_defs]
def lhs_extract := (lhs T).extract ["fork"] |>.get rfl
theorem double_check_empty_snd : (lhs_extract T).snd = ExprHigh.mk ∅ ∅ := by rfl
@[drunfold_defs]
def lhsLower := (lhs_extract T).fst.lower_TR.get rfl

@[drunfold_defs]
def rhs : ExprHigh String (String × Nat) := [graph|
    i [type = "io"];
    o1 [type = "io"];
    o2 [type = "io"];

    op [type = "pure", arg = $(M+1)];
    split [type = "split", arg = $(M+2)];

    i -> op [to="in1"];
    op -> split [from="out1", to="in1"];
    split -> o1 [from="out1"];
    split -> o2 [from="out2"];
  ]

@[drunfold_defs]
def rhs_extract := (rhs M).extract ["op", "split"] |>.get rfl
@[drunfold_defs]
def rhsLower := (rhs_extract M).fst.lower_TR.get rfl
def findRhs mod := (rhs_extract 0).fst.modules.lookup mod |>.map Prod.fst

def rewrite : Rewrite String (String × Nat) :=
  { abstractions := [],
    params := 1
    pattern := matcher,
    rewrite := λ l n => ⟨lhsLower (l.map (·.2)), rhsLower n.2⟩
    name := .some "pure-fork"
    transformedNodes := [.none]
    addedNodes := [findRhs "op" |>.get rfl, findRhs "split" |>.get rfl]
    fresh_types := fun x => (x.1, x.2+2)
  }

end Fork

-- TODO: do not pass the pattern, instead just precompute the pattern.
def specialisedPureRewrites {n} (p : Pattern String (String × Nat) n) : List (Rewrite String (String × Nat)) :=
  let specialize (rw : Rewrite String (String × Nat))
      (matchNode : String → ExprHigh String (String × Nat) → RewriteResultSL (List String × Vector (String × Nat) rw.params)) :=
    rw.withPattern fun g => do
      let (s :: _, _) ← p g | throw RewriteError.done
      matchNode s g
  [ specialize Constant.rewrite Constant.match_node
  , specialize ConstantNat.rewrite ConstantNat.match_node
  , specialize ConstantBool.rewrite ConstantBool.match_node
  , specialize Operator1.rewrite Operator1.match_node
  , specialize Operator2.rewrite Operator2.match_node
  , specialize Operator3.rewrite Operator3.match_node
  , specialize CondOperator1.rewrite CondOperator1.match_node
  , specialize CondOperator2.rewrite CondOperator2.match_node
  , specialize Fork.rewrite Fork.match_node
  ]

end Graphiti.PureRewrites
