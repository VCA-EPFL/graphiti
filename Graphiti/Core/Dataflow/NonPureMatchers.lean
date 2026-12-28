/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Engine

/-!
# Dataflow-specific pattern matchers

Matchers over `String × Nat` Dynamatic/dataflow node types: filtering out pure/control nodes (`nonPureMatcher`,
`nonPureForkMatcher`), matching single nodes by type (`match_node`), and matching by type predicate (`allPattern`).
-/

@[expose] public section

namespace Graphiti

def isNonPure' (typ : String) : Bool :=
  !"split".isPrefixOf typ
  && !"join".isPrefixOf typ
  && !"pure".isPrefixOf typ
  && !"fork".isPrefixOf typ
  && !"sink".isPrefixOf typ
  && !"mux".isPrefixOf typ
  && !"branch".isPrefixOf typ

def isNonPure {Ident α} [Key Ident] [BEq Ident] (g : ExprHigh Ident (String × α)) (node : Ident) : Bool :=
  match g.modules.lookup node with
  | .none => false
  | .some inst => isNonPure' inst.2.1

def isNonPureFork' (typ : String) : Bool :=
  !"split".isPrefixOf typ
  && !"join".isPrefixOf typ
  && !"pure".isPrefixOf typ
  && !"sink".isPrefixOf typ
  && !"mux".isPrefixOf typ
  && !"branch".isPrefixOf typ

def isNonPureFork {Ident α} [Key Ident] [BEq Ident] (g : ExprHigh Ident (String × α)) (node : Ident) : Bool :=
  match g.modules.lookup node with
  | .none => false
  | .some inst => isNonPureFork' inst.2.1

def nonPureMatcher {Ident α} [Key Ident] [BEq Ident] (p : Pattern Ident (String × α) 0) : Pattern Ident (String × α) 0
| g => p g |>.map λ body => (body.1.filter (fun x => isNonPure g x), #v[])

def nonPureForkMatcher {Ident α} [Key Ident] [BEq Ident] (p : Pattern Ident (String × α) 0) : Pattern Ident (String × α) 0
| g => p g |>.map λ body => (body.1.filter (fun x => isNonPureFork g x), #v[])

def allPattern (f : String → Bool) : Pattern String (String × Nat) 0
| g => pure (g.modules.filter (λ (_, _, typ) => f typ.1) |>.map (·.1), #v[])

def extractType (s : String) : String :=
  let parts := s.splitOn " "
  parts.tail.foldl (λ a b => a ++ " " ++ b) "" |>.drop 1 |>.copy

def match_node {n : Nat} (extract_type : (String × Nat) → RewriteResultSL (Vector (String × Nat) n)) (nn : String)
    (g : ExprHigh String (String × Nat))
    : RewriteResultSL (List String × Vector (String × Nat) n) := do
  let (_map, typ) ← ofOption' (.error s!"{decl_name%}: module '{nn}' not found") (g.modules.lookup nn)
  let types ← extract_type typ
  return ([nn], types)

end Graphiti
