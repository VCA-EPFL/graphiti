/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.IR
public import Graphiti.Core.Graph.ExprHighElaborator
public import Graphiti.Core.RewriteTree

/-!
# From a CFG to a dataflow graph over values

This is the second way to lower a CFG, next to `lowerToDFG`.  The tokens of its result are tuples of values instead of
whole program states, which is what a circuit needs.

1. Every instruction becomes a pure function on states, and a sequence of instructions becomes a single one.
2. `loopToValues` replaces a loop over states that ends in a return by a loop over the tuple of its live registers.  This
   loop starts with a `mux`, like the loops of Dynamatic.
3. What happens before the loop is composed with the read of the live registers.  Another loop in front of it then also
   ends in such a read, so step 2 applies again.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-! ### Expressions -/

namespace Expr

/-- An operation on registers.  A constant must not depend on the stack pointer or on the address of a symbol. -/
def ofOp : Operation → List Reg → Option Expr
  | .Omove, [r] => some (.var r)
  | o, [] =>
    match o with
    | .Ointconst _ | .Olongconst _ | .Ofloatconst _ | .Osingleconst _ => some (.const o)
    | _ => none
  | o, [r] => some (.unary o (.var r))
  | o, [r, r'] => some (.binary o (.var r) (.var r'))
  | _, _ => none

end Expr

/-- The expression that is assigned to a register. -/
def assigned (l : List (Reg × Expr)) (r : Reg) : Expr := (l.lookup r).getD (.var r)

/-- First assign `u` and then `v`. -/
def assignSeq (u v : List (Reg × Expr)) : List (Reg × Expr) :=
  v.map (fun p => (p.1, p.2.subst (assigned u))) ++ u.filter fun p => (v.lookup p.1).isNone

/-! ### Fields of matched nodes -/

/-- The assignment of a node that maps states to states. -/
def getAssign : DFGandCFG → List (Reg × Expr)
  | .dfg (.pure .state .state (.assign l)) => l
  | _ => []

def getTest : DFGandCFG → Condition × List Expr
  | .dfg (.pure .state .bool (.test c args)) => (c, args)
  | _ => default

def getObserve : DFGandCFG → List Expr
  | .dfg (.pure .state _ (.observe es)) => es
  | _ => []

/-- The nodes that the functions above describe. -/
def assignNode (l : List (Reg × Expr)) : DFGandCFG := .dfg (.pure .state .state (.assign l))
def testNode (t : Condition × List Expr) : DFGandCFG := .dfg (.pure .state .bool (.test t.1 t.2))
def observeNode (es : List Expr) : DFGandCFG := .dfg (.pure .state (.prod (.tup es.length) .mem) (.observe es))

namespace ToValues

/-! ### Instructions -/

def getIop : DFGandCFG → Operation × List Reg × Reg × Node
  | .cfg (.Iop op regs dest next) => (op, regs, dest, next)
  | _ => default

def getIcond : DFGandCFG → Condition × List Reg × Node × Node
  | .cfg (.Icond c regs n₁ n₂) => (c, regs, n₁, n₂)
  | _ => default

def getInop : DFGandCFG → Node
  | .cfg (.Inop next) => next
  | _ => default

def getIreturn : DFGandCFG → Option Reg
  | .cfg (.Ireturn r) => r
  | _ => default

/-- Replace a node with one input and one output. -/
def replaceNode (name : String) (lhs rhs : DFGandCFG → DFGandCFG) (predicate : DFGandCFG → Bool := fun _ => true) :
    RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ => [graphv2|
      i [io]; o [io];
      node [type=$(lhs l[0])];
      i -> node.in1;
      node.out1 -> o;
    ]
  rhs := fun l _ => [graphv2|
      i [io]; o [io];
      pure [type=$(rhs l[0])];
      i -> pure.in1;
      pure.out1 -> o;
    ]
  predicate := fun v => predicate v[0].type
  name := name

def iop : RewriteHigh String DFGandCFG :=
  replaceNode "iop-to-pure" (fun t => let i := getIop t; .cfg (.Iop i.1 i.2.1 i.2.2.1 i.2.2.2))
    (fun t => let i := getIop t; assignNode [(i.2.2.1, (Expr.ofOp i.1 i.2.1).getD default)])
    (fun t => let i := getIop t; (Expr.ofOp i.1 i.2.1).isSome)

def inop : RewriteHigh String DFGandCFG :=
  replaceNode "inop-to-pure" (fun t => .cfg (.Inop (getInop t))) (fun _ => assignNode [])

/-- A function without a result may return any value. -/
def ireturn : RewriteHigh String DFGandCFG :=
  replaceNode "ireturn-to-pure" (fun t => .cfg (.Ireturn (getIreturn t)))
    (fun t => observeNode [((getIreturn t).map Expr.var).getD (.const (.Ointconst 0))])

def icond : RewriteHigh String DFGandCFG where
  params := 1
  lhs := fun l _ =>
    let i := getIcond l[0]
    [graphv2|
      i [io]; o1 [io]; o2 [io];
      node [type=$(.cfg (.Icond i.1 i.2.1 i.2.2.1 i.2.2.2))];
      i -> node.in1;
      node.out1 -> o1;
      node.out2 -> o2;
    ]
  rhs := fun l _ =>
    let i := getIcond l[0]
    [graphv2|
      i [io]; o1 [io]; o2 [io];
      fork [type=$(.dfg .fork)];
      test [type=$(testNode (i.1, i.2.1.map .var))];
      branch [type=$(.dfg .branch)];
      i -> fork.in1;
      fork.out1 -> test.in1;
      test.out1 -> branch.in2;
      fork.out2 -> branch.in1;
      branch.out1 -> o1;
      branch.out2 -> o2;
    ]
  name := "icond-to-pure"

/-! ### Sequences -/

/-- Compose an assignment with the function `rhs` that follows it. -/
def compose (name : String) (lhs : DFGandCFG → DFGandCFG) (rhs : List (Reg × Expr) → DFGandCFG → DFGandCFG) :
    RewriteHigh String DFGandCFG where
  params := 2
  lhs := fun l _ => [graphv2|
      i [io]; o [io];
      first [type=$(assignNode (getAssign l[0]))];
      second [type=$(lhs l[1])];
      i -> first.in1;
      first.out1 -> second.in1;
      second.out1 -> o;
    ]
  rhs := fun l _ => [graphv2|
      i [io]; o [io];
      pure [type=$(rhs (getAssign l[0]) l[1])];
      i -> pure.in1;
      pure.out1 -> o;
    ]
  predicate := fun v => v[0].type = assignNode (getAssign v[0].type) && v[1].type = lhs v[1].type
  name := name

def assignAssign : RewriteHigh String DFGandCFG :=
  compose "assign-assign" (fun t => assignNode (getAssign t)) (fun u t => assignNode (assignSeq u (getAssign t)))

def assignObserve : RewriteHigh String DFGandCFG :=
  compose "assign-observe" (fun t => observeNode (getObserve t))
    (fun u t => observeNode ((getObserve t).map (·.subst (assigned u))))

/-! ### Loops -/

/--
Connect the back edge of a loop to the second input of its merge.  The pattern is the whole loop that `loopToValues` expects,
because a branch, a block and a merge also occur in an `if`.
-/
def swapMerge : RewriteHigh String DFGandCFG where
  params := 6
  lhs := fun l _ => [graphv2|
      i [io]; o [io];
      merge [type=$(.dfg .merge)];
      fork [type=$(.dfg .fork)];
      test [type=$(testNode (getTest l[2]))];
      branch [type=$(.dfg .branch)];
      body [type=$(assignNode (getAssign l[4]))];
      exit [type=$(observeNode (getObserve l[5]))];

      i -> merge.in2;
      merge.out1 -> fork.in1;
      fork.out1 -> test.in1;
      test.out1 -> branch.in2;
      fork.out2 -> branch.in1;
      branch.out1 -> body.in1;
      body.out1 -> merge.in1;
      branch.out2 -> exit.in1;
      exit.out1 -> o;
    ]
  rhs := fun l _ => [graphv2|
      i [io]; o [io];
      merge [type=$(.dfg .merge)];
      fork [type=$(.dfg .fork)];
      test [type=$(testNode (getTest l[2]))];
      branch [type=$(.dfg .branch)];
      body [type=$(assignNode (getAssign l[4]))];
      exit [type=$(observeNode (getObserve l[5]))];

      i -> merge.in1;
      merge.out1 -> fork.in1;
      fork.out1 -> test.in1;
      test.out1 -> branch.in2;
      fork.out2 -> branch.in1;
      branch.out1 -> body.in1;
      body.out1 -> merge.in2;
      branch.out2 -> exit.in1;
      exit.out1 -> o;
    ]
  predicate := fun v =>
    v[2].type = testNode (getTest v[2].type) && v[4].type = assignNode (getAssign v[4].type)
      && v[5].type = observeNode (getObserve v[5].type)
  name := "swap-merge"

/-- The live registers at the head of a loop with the body `body`, if the registers `l` are read. -/
def live (body : List (Reg × Expr)) : Nat → List Reg → List Reg
  | 0, l => l
  | fuel + 1, l => live body fuel (l ++ l.flatMap (assigned body · |>.vars)).eraseDups

/-- The registers that a loop has to keep. -/
def loopRegs (test : Condition × List Expr) (body : List (Reg × Expr)) (exit : List Expr) : List Reg :=
  let l := ((test.2 ++ exit).flatMap Expr.vars).eraseDups
  (live body (l.length + body.length + 1) l).mergeSort

/-- Read the variables of an expression over the registers `l` from a tuple with their values. -/
def atPositions (l : List Reg) (e : Expr) : Expr := e.subst fun r => .var (l.idxOf r)

/--
A loop over states whose exit only reads some values becomes a loop over the values of its live registers.  The loop over
states starts with a `merge`, which may return its tokens in any order.  The new loop starts with a `mux` instead, so that
the results leave in the order in which the states arrived, and each of them can be joined with the memory of its state.
-/
def loopToValues : RewriteHigh String DFGandCFG where
  params := 6
  lhs := fun l _ => [graphv2|
      i [io]; o [io];
      merge [type=$(.dfg .merge)];
      fork [type=$(.dfg .fork)];
      test [type=$(testNode (getTest l[2]))];
      branch [type=$(.dfg .branch)];
      body [type=$(assignNode (getAssign l[4]))];
      exit [type=$(observeNode (getObserve l[5]))];

      i -> merge.in1;
      merge.out1 -> fork.in1;
      fork.out1 -> test.in1;
      test.out1 -> branch.in2;
      fork.out2 -> branch.in1;
      branch.out1 -> body.in1;
      body.out1 -> merge.in2;
      branch.out2 -> exit.in1;
      exit.out1 -> o;
    ]
  rhs := fun l _ =>
    let c := getTest l[2]
    let regs := loopRegs c (getAssign l[4]) (getObserve l[5])
    let n := regs.length
    let bodyExprs := regs.map (atPositions regs <| assigned (getAssign l[4]) ·)
    let exitExprs := (getObserve l[5]).map (atPositions regs)
    [graphv2|
      i [io]; o [io];
      enter [type=$(observeNode (regs.map .var))];
      split [type=$(.dfg (.split (.tup (regs.map Expr.var).length) .mem))];
      init [type=$(.dfg .init)];
      mux [type=$(.dfg (.mux (.tup n)))];
      fork [type=$(.dfg (.fork (.tup n)))];
      test [type=$(.dfg (.pure (.tup n) .bool (.testN n c.1 (c.2.map (atPositions regs)))))];
      condFork [type=$(.dfg (.fork .bool))];
      branch [type=$(.dfg (.branch (.tup n)))];
      body [type=$(.dfg (.pure (.tup n) (.tup bodyExprs.length) (.exprs n bodyExprs)))];
      exit [type=$(.dfg (.pure (.tup n) (.tup exitExprs.length) (.exprs n exitExprs)))];
      join [type=$(.dfg (.join (.tup exitExprs.length) .mem))];

      i -> enter.in1;
      enter.out1 -> split.in1;
      split.out1 -> mux.in2;
      split.out2 -> join.in2;
      init.out1 -> mux.in1;
      mux.out1 -> fork.in1;
      fork.out1 -> test.in1;
      fork.out2 -> branch.in1;
      test.out1 -> condFork.in1;
      condFork.out1 -> branch.in2;
      condFork.out2 -> init.in1;
      branch.out1 -> body.in1;
      body.out1 -> mux.in3;
      branch.out2 -> exit.in1;
      exit.out1 -> join.in1;
      join.out1 -> o;
    ]
  predicate := fun v =>
    let c := getTest v[2].type
    let body := getAssign v[4].type
    let es := getObserve v[5].type
    let regs := loopRegs c body es
    v[2].type = testNode c && v[4].type = assignNode body && v[5].type = observeNode es
      && (c.2 ++ es ++ regs.map (assigned body)).all (·.vars.all (· ∈ regs))
  name := "loop-to-values"

/-! ### The pass -/

def translate : RWTree (RewriteHigh String DFGandCFG) :=
  [iop, inop, ireturn, icond].toRWTreeFix |>.get rfl

def composeAll : RWTree (RewriteHigh String DFGandCFG) :=
  [assignAssign, assignObserve].toRWTreeFix |>.get rfl

def loops : RWTree (RewriteHigh String DFGandCFG) :=
  .fix (.seq (.base swapMerge) (.seq (.base loopToValues) composeAll))

def all : RWTree (RewriteHigh String DFGandCFG) :=
  .seq translate <| .seq composeAll loops

end ToValues

/-- Lower a CFG to a dataflow graph over values.  Nodes that handle states are left if this is not possible. -/
def lowerToValues (g : ExprHigh String DFGandCFG) : RewriteResult' String DFGandCFG ExprHigh := do
  let g ← indexGraph g
  let g ← (RewriteHigh.lower <$> ToValues.all).exec g
  return g.graph

end Graphiti.CFG
