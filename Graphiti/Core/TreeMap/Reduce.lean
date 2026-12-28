/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean
public meta import Lean.Elab.Tactic.Basic
public meta import Lean.Meta.Basic
public import Graphiti.Core.TreeMap.Lemmas

@[expose] public section

/-!
# Evaluating concrete maps in proofs

`Meta.whnf` is exponential in the number of nested operations on a tree map, so these simprocs evaluate maps with the
kernel instead:

- `reduceFind` evaluates a lookup `m[k]?` by definition,
- `reduceMap` turns a map into `.ofList [(k₁, v₁), …]` with sorted keys, which is therefore a normal form of the map.
-/

namespace Std.ExtTreeMap

/-- How `reduceMap` evaluates a map: `l` is the value of `m.toList`. -/
theorem eq_ofList_of_toList {α β} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp] {m : ExtTreeMap α β cmp} {l}
    (h : m.toList = l) : m = ofList l cmp := by rw [← h, ofList_toList]

end Std.ExtTreeMap

namespace Graphiti

open Lean Meta Simp

meta section

/-- Evaluate the head of a term with the kernel. -/
def kernelWhnf (e : Expr) : MetaM Expr := do
  ofExceptKernelException <| Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e)

/-- Evaluate a term that consists of constructors and literals, or fail if it contains anything else. -/
partial def kernelEval (e : Expr) : OptionT MetaM Expr := do
  if e.isRawNatLit || e.isStringLit then return e
  if (← instantiateMVars (← inferType e)).isConstOf ``Nat then
    -- The kernel evaluates numerals to raw literals.
    match ← kernelWhnf e with
    | .lit (.natVal n) => return mkNatLit n
    | .const ``Nat.zero _ => return mkNatLit 0
    | _ => failure
  let e ← kernelWhnf e
  if e.isStringLit then return e
  let .const c _ := e.getAppFn | failure
  let some (.ctorInfo info) := (← getEnv).find? c | failure
  -- A string that is not a literal has not been computed.
  guard (info.induct != ``String)
  let args := e.getAppArgs
  let fields ← (args.extract info.numParams args.size).mapM kernelEval
  return mkAppN e.getAppFn (args.extract 0 info.numParams ++ fields)

/-- Remove projections and beta-redexes that are left over after evaluating a map. -/
partial def cleanValue (v : Expr) : MetaM Expr := do
  Core.betaReduce (← whnfR v)

/-- The entries of a list of pairs with evaluated keys. -/
partial def evalEntries (l : Expr) : OptionT MetaM (List (Expr × Expr)) := do
  match_expr ← kernelWhnf l with
  | List.nil _ => return []
  | List.cons _ x xs =>
    let_expr Prod.mk _ _ k v := ← kernelWhnf x | failure
    return (← kernelEval k, ← cleanValue v) :: (← evalEntries xs)
  | _ => failure

/-- Evaluate a lookup to `some v` or `none`. -/
def evalFind? (e : Expr) : MetaM (Option Expr) := do
  let r ← kernelWhnf e
  match_expr r with
  | Option.some α v => return some <| mkApp2 r.getAppFn α (← cleanValue v)
  | Option.none _ => return some r
  | _ => return none

def isMap (e : Expr) : MetaM Bool := return (← whnfR (← inferType e)).isAppOf ``Std.ExtTreeMap

/-- Evaluate a lookup `m[k]?` in a concrete map. -/
dsimproc_decl reduceFind (_[_]?) := fun e => do
  let_expr GetElem?.getElem? _ _ _ _ _ m _ := e | return .continue
  unless ← isMap m do return .continue
  if let some r ← evalFind? e then return .visit r
  return .continue

/-- Evaluate `m.contains k` in a concrete map. -/
dsimproc_decl reduceContains (Std.ExtTreeMap.contains _ _) := fun e => do
  let r ← kernelWhnf e
  if r.isConstOf ``true || r.isConstOf ``false then return .done r
  return .continue

/-- Evaluate the number of entries of a concrete map. -/
dsimproc_decl reduceSize (Std.ExtTreeMap.size _) := fun e => do
  let some n ← (kernelEval e).run | return .continue
  return .done n

/-- Evaluate the entries of a concrete map. -/
dsimproc_decl reduceToList (Std.ExtTreeMap.toList _) := fun e => do
  let some entries ← (evalEntries e).run | return .continue
  let_expr List α := ← whnfR (← inferType e) | return .continue
  let_expr Prod α β := α | return .continue
  let pair ← mkAppOptM ``Prod.mk #[α, β]
  return .visit <| ← mkListLit (← mkAppM ``Prod #[α, β]) (entries.map fun (k, v) => mkApp2 pair k v)

/-- Evaluate a concrete map `m` to a list `l`, and return `Std.ExtTreeMap.ofList l` with a proof that it is equal to `m`. -/
def evalMap? (m : Expr) : MetaM (Option (Expr × Expr)) := do
  let_expr Std.ExtTreeMap α β cmp := ← whnfR (← inferType m) | return none
  let toList ← mkAppM ``Std.ExtTreeMap.toList #[m]
  let some entries ← (evalEntries toList).run | return none
  let pair ← mkAppOptM ``Prod.mk #[α, β]
  let l ← mkListLit (← mkAppM ``Prod #[α, β]) (entries.map fun (k, v) => mkApp2 pair k v)
  let result ← mkAppOptM ``Std.ExtTreeMap.ofList #[α, β, l, cmp]
  -- The kernel checks that `toList` evaluates to `l`.
  let proof ← mkAppOptM ``Std.ExtTreeMap.eq_ofList_of_toList
    #[α, β, cmp, none, none, m, l, some (← mkExpectedTypeHint (← mkEqRefl toList) (← mkEq toList l))]
  return some (result, proof)

def reduceMapImp : Simproc := fun e => do
  unless ← isMap e do return .continue
  let some (r, h) ← evalMap? e | return .continue
  return .visit { expr := r, proof? := h }

simproc_decl reduceUnion (_ ∪ _) := reduceMapImp
simproc_decl reduceErase (Std.ExtTreeMap.erase _ _) := reduceMapImp
simproc_decl reduceInsert (Std.ExtTreeMap.insert _ _ _) := reduceMapImp
simproc_decl reduceMapValues (Std.ExtTreeMap.map _ _) := reduceMapImp
simproc_decl reduceMapKeys (Std.ExtTreeMap.mapKey _ _) := reduceMapImp

end

/--
Prove an equality by evaluating both sides with the kernel.  In contrast to `rfl` it does not use `Meta.isDefEq`, which is
slow for maps, and in contrast to `decide` the goal may contain free variables.
-/
elab "kernel_rfl" : tactic => Elab.Tactic.liftMetaFinishingTactic fun goal => do
  let some (_, a, b) := (← instantiateMVars (← goal.getType)).eq? | throwError "the goal is not an equality"
  unless ← ofExceptKernelException <| Kernel.isDefEq (← getEnv) (← getLCtx) a b do
    throwError "the kernel evaluates the two sides to different terms"
  goal.assign (← mkExpectedTypeHint (← mkEqRefl a) (← mkEq a b))

/-- Evaluate concrete maps in the goal to `.ofList [(k₁, v₁), …]`. -/
macro "reduce_maps" : tactic =>
  `(tactic| simp -failIfUnchanged only [↓reduceUnion, ↓reduceErase, ↓reduceInsert, ↓reduceMapValues, ↓reduceMapKeys])

end Graphiti
