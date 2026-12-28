/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.RTL
public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Rewriter.Matcher
public import Graphiti.Core.Dataflow.JSLang

/-!
# Typed CFG/DFG intermediate representation

Defines `Ty`, `TupOperation`, `Expr`, `Fn`, `Component`, `RW`, and the mixed node universe `DFGandCFG` shared by both
the context-threading pipeline (`lowerToDFG`) and the symbolic value-lowering pipeline (`lowerToValues`).
-/

@[expose] public section

namespace Graphiti.CFG

/--
Operations on tuples of values.  The last argument of `take`, `drop`, `at` and `set` is the size of the tuple they are
applied to, and `append` is annotated with the sizes of both of its arguments.
-/
inductive TupOperation where
| take (n : Nat) (size : Nat)
| drop (n : Nat) (size : Nat)
| at (n : Nat) (size : Nat)
| set (n : Nat) (size : Nat)
| append (size₁ size₂ : Nat)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString TupOperation where
  toString
  | .take n _ => s!"take {n}"
  | .drop n _ => s!"drop {n}"
  | .append _ _ => s!"append"
  | .at n _ => s!"at {n}"
  | .set n _ => s!"set {n}"

/-- The type of the data on a connection. -/
inductive Ty where
/-- The whole state of the program, which is what flows through a control-flow graph. -/
| state
| val
| mem
| bool
| unit
| prod (a b : Ty)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

/-- The type of a tuple of `n` values, which is nested to the left. -/
def Ty.tup : Nat → Ty
| 0 => .unit
| 1 => .val
| n + 2 => .prod (tup (n + 1)) .val

/-- Expressions over numbered variables.  A variable is either a register or the position of a value in a tuple. -/
inductive Expr where
| var (n : Nat)
| const (o : Operation)
| unary (o : Operation) (a : Expr)
| binary (o : Operation) (a b : Expr)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

def Expr.toString : Expr → String
  | .var n => s!"x{n}"
  | .const o => s!"({o})"
  | .unary o a => s!"({o} {a.toString})"
  | .binary o a b => s!"({o} {a.toString} {b.toString})"

instance : ToString Expr := ⟨Expr.toString⟩

namespace Expr

/-- Replace the variables by expressions. -/
def subst (σ : Nat → Expr) : Expr → Expr
  | .var n => σ n
  | .const o => .const o
  | .unary o a => .unary o (a.subst σ)
  | .binary o a b => .binary o (a.subst σ) (b.subst σ)

def vars : Expr → List Nat
  | .var n => [n]
  | .const _ => []
  | .unary _ a => a.vars
  | .binary _ a b => a.vars ++ b.vars

end Expr

/-- The functions that are computed by `pure` nodes. -/
inductive Fn where
-- Categorical combinators used by `lowerToDFG`
| id
| comp (g f : Fn)
/-- Apply `f` to the first and `g` to the second component of a pair. -/
| map (f g : Fn)
| dup
| fst
| snd
| swap
| assocL
| assocR
| op (o : Operation)
| cond (c : Condition)
| tup (t : TupOperation)
-- Symbolic functions used by `lowerToValues`
/-- Assign to registers of a state in parallel.  The expressions are evaluated in the old state. -/
| assign (l : List (Reg × Expr))
/-- A condition on the registers of a state. -/
| test (c : Condition) (args : List Expr)
/-- The values of some expressions over the registers of a state, and the memory after the function has returned. -/
| observe (es : List Expr)
/-- As `test`, for a tuple of `n` values. -/
| testN (n : Nat) (c : Condition) (args : List Expr)
/-- The values of some expressions over a tuple of `n` values. -/
| exprs (n : Nat) (es : List Expr)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

def Fn.toString : Fn → String
  | .id => "id"
  | .comp g f => s!"({g.toString} ∘ {f.toString})"
  | .map f g => s!"({f.toString} × {g.toString})"
  | .dup => "dup"
  | .fst => "fst"
  | .snd => "snd"
  | .swap => "swap"
  | .assocL => "assocL"
  | .assocR => "assocR"
  | .op o => s!"[{o}]"
  | .cond c => s!"[{c}]"
  | .tup t => s!"[{t}]"
  | .assign l => s!"assign {l.map fun p => s!"x{p.1} := {p.2}"}"
  | .test c args | .testN _ c args => s!"test ({c}) {args}"
  | .observe es => s!"observe {es}"
  | .exprs _ es => s!"exprs {es}"

instance : ToString Fn := ⟨Fn.toString⟩

/-- Role of a `pure` node used by fuzzy matching to distinguish state-level blocks, tests, and exits. -/
inductive FnRole where
| other
| assign
| test
| observe
deriving Repr, DecidableEq

/-- Functions on states with different roles do not match, so that a pattern can tell a block from the end of a function. -/
def Fn.role : Fn → FnRole
  | .assign _ => .assign
  | .test _ _ => .test
  | .observe _ => .observe
  | _ => .other

/--
The components of a dataflow graph.  They are annotated with the type of the data they handle, so that the type of a node
determines its behaviour.  Without an annotation, a component handles program states.
-/
inductive Component where
| merge (t : Ty := .state)
| branch (t : Ty := .state)
| fork (t : Ty := .state)
/-- A node that applies the function `f` from `a` to `b`. -/
| pure (a b : Ty := .state) (f : Fn := .id)
| join (a b : Ty := .state)
| split (a b : Ty := .state)
| queue (t : Ty := .state)
| sink (t : Ty := .state)
| tuple (l : TupOperation)
| op (o : Operation)
| cond (o : Condition)
/-- The first input selects between the second input (`false`) and the third (`true`). -/
| mux (t : Ty := .state)
/-- A queue of booleans that starts with the token `false`. -/
| init
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString Component where
  toString
  | .merge _ => "merge"
  | .branch _ => "branch"
  | .fork _ => "fork"
  | .pure _ _ f => s!"pure {f}"
  | .split _ _ => "split"
  | .op o => s!"op {o}"
  | .cond o => s!"cond {o}"
  | .queue _ => "queue"
  | .join _ _ => "join"
  | .sink _ => "sink"
  | .tuple l => s!"tuple {l}"
  | .mux _ => "mux"
  | .init => "init"

inductive RW where
| reads (l : List Reg)
| writes (l : List Reg)
| readsN (l : List Reg)
| writesN (l : List Reg)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString RW where
  toString
  | .reads l => s!"reads {l}"
  | .writes l => s!"writes {l}"
  | .readsN l => s!"readsN {l}"
  | .writesN l => s!"writesN {l}"

inductive DFGandCFG where
| cfg (i : Instruction)
| dfg (i : Component)
| rw (i : RW)
deriving Repr, Inhabited, Lean.ToJson, Lean.FromJson, DecidableEq

instance : ToString DFGandCFG where
  toString
  | .cfg i => toString i
  | .dfg i => toString i
  | .rw i => toString i

instance : JSType DFGandCFG where
  isSplit | .dfg (.split _ _) => true | _ => false
  isJoin  | .dfg (.join _ _) => true | _ => false
  isPure  | .dfg (.pure _ _ _) => true | _ => false

/-- Compare two components up to their annotations. -/
def Component.compare : Component → Component → Bool
  | .pure _ _ f, .pure _ _ g => f.role == g.role
  | .merge _, .merge _ | .branch _, .branch _ | .fork _, .fork _ | .join _ _, .join _ _
  | .split _ _, .split _ _ | .queue _, .queue _ | .sink _, .sink _ | .tuple _, .tuple _ | .op _, .op _
  | .cond _, .cond _ | .mux _, .mux _ | .init, .init => true
  | _, _ => false

def DFGandCFG.compare (a b : DFGandCFG) : Bool :=
  match a, b with
  | .rw (.reads _), .rw (.reads _) => true
  | .rw (.writes _), .rw (.writes _) => true
  | .rw (.readsN _), .rw (.readsN _) => true
  | .rw (.writesN _), .rw (.writesN _) => true
  | .cfg (.Iop _ _ _ _), .cfg (.Iop _ _ _ _) => true
  | .cfg (.Inop _), .cfg (.Inop _) => true
  | .cfg (.Icond _ _ _ _), .cfg (.Icond _ _ _ _) => true
  | .cfg (.Ireturn _), .cfg (.Ireturn _) => true
  | .cfg a, .cfg b => a == b
  | .dfg a, .dfg b => a.compare b
  | _, _ => false

instance : FuzzyCompare DFGandCFG where
  cmp := DFGandCFG.compare

abbrev CCCFG := ExprHigh String DFGandCFG

/-! ### Field extractors for matched nodes -/

def extractList : DFGandCFG → List Nat
| .rw (.reads l) => l
| .rw (.writes l) => l
| .rw (.readsN l) => l
| .rw (.writesN l) => l
| _ => []

def getOp : DFGandCFG → Operation
| .dfg (.op op) => op
| _ => default

def getTuple : DFGandCFG → TupOperation
| .dfg (.tuple op) => op
| _ => default

def getIcond : DFGandCFG → Condition
| .dfg (.cond a) => a
| _ => default

/-- The type of the data of a node that handles a single type. -/
def getTy : DFGandCFG → Ty
| .dfg (.fork t) | .dfg (.sink t) => t
| _ => default

/-- The types of the components of the pair that is built by a join or taken apart by a split. -/
def getPair : DFGandCFG → Ty × Ty
| .dfg (.join a b) | .dfg (.split a b) => (a, b)
| _ => default

def getPure : DFGandCFG → Ty × Ty × Fn
| .dfg (.pure a b f) => (a, b, f)
| _ => default

end Graphiti.CFG
