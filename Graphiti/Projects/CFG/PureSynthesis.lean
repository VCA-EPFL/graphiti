/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.PureRewrites

/-!
# Pure-node region synthesis

Provides `runWithPure` and `generatePure`, which turn closed regions matched by `pure` holes in a rewrite pattern into
single `pure` nodes with the help of an external oracle.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

def regionToJSLang {Typ} [Inhabited Typ] [JSType Typ] (g : ExprHigh String Typ) (r : GraphSlice) : Option JSLang := do
  let fend ← followIO g r.regEnd.1 r.regEnd.2.2
  let succ ← calcSucc g.invert
  JSLang.construct 10000 (JSLang.ofNNHashMap succ) r.regStart.1 ⟨fend.inst, fend.typ, default, default⟩

def runWithPure (pureGen : ExprHigh String DFGandCFG → GraphSlice → RewriteResult' String DFGandCFG ExprHigh)
  (rw : RewriteHigh String DFGandCFG) (g : ExprHigh String DFGandCFG) : RewriteResult' String DFGandCFG ExprHigh := do
  let l ← findNodesFromPures FuzzyCompare.cmp JSType.isPure (getStructure rw.lhs) g |>.runWithState
  let g' ← l.toList.foldlM (fun g x => pureGen g x.2) g
  rw.lower.run' g'

local instance {α} : MonadExcept IO.Error (RewriteResult String α) where
  throw e := throw <| .error <| toString e
  tryCatch m h := throw (.error "Cannot catch IO.Error")

def runEgg (js : JSLang) : RewriteResult String DFGandCFG (List JSLangRewrite) := ofExcept <| unsafe unsafeIO do
  IO.println s!"{(toString js.toSExpr)}"
  let out ← runCommandWithStdin "graphiti_oracle" #[] (toString js.toSExpr)
  IO.ofExcept <| parseRewrites out.stdout

def mapToRewrite : JSLangRewrite → Rewrite String DFGandCFG
| .assocL s true
| .assocR s false => {DFGandCFG.JoinAssocL.rewrite with predicate := fun v => v[1].name == s}.lower
| .assocR s true
| .assocL s false => {DFGandCFG.JoinAssocR.rewrite with predicate := fun v => v[1].name == s}.lower
| .comm s => {DFGandCFG.JoinComm.rewrite with predicate := fun v => v[0].name == s}.lower
| .elim s => {DFGandCFG.JoinSplitElim.rewrite with predicate := fun v => v[0].name == s}.lower

def doneToErr {α β γ} (msg : String) (r : RewriteResult α β γ) : RewriteResult α β γ := fun s =>
  match r.run s with
  | .error .done s' => .error (.error msg) s'
  | x => x

def pureGenerator.impl (g : ExprHigh String DFGandCFG) : List JSLangRewrite → Nat → RewriteResult' String DFGandCFG ExprHigh
| _, 0 => fun st => .error (.error "No fuel") st
| [], _ => pure g
| jsRw :: rst, fuel+1 => do
  let rw ← doneToErr s!"could not apply {repr jsRw}" <| rewriteAndUpd JSLang.upd (g, rst) (mapToRewrite jsRw)
  let (rw, rst') ← doneToErr s!"could not apply normalization for {repr jsRw}" <| (RewriteHigh.lower <$> normPure).execUpd JSLang.upd rw
  pureGenerator.impl rw rst' fuel

def pureGeneratorWithRenaming (g : ExprHigh String DFGandCFG) (ls : List JSLangRewrite) : RewriteResult' String DFGandCFG ExprHigh :=
  pureGenerator.impl g ls (ls.length+1)

def pureGenerator (g : ExprHigh String DFGandCFG) : List JSLangRewrite → RewriteResult' String DFGandCFG ExprHigh
| [] => pure g
| jsRw :: rst => do
  let g ← (mapToRewrite jsRw).run' g >>= (RewriteHigh.lower <$> normPure).exec
  pureGenerator g rst

def joinSplitReduction (fuel : Nat) (g : ExprHigh String DFGandCFG) (slice : GraphSlice) : RewriteResult' String DFGandCFG ExprHigh := do
  match fuel with
  | n+1 =>
    let js ← ofOption (.error "could not generate JSLang from region") <| regionToJSLang g slice
    let elimJS := js.elimPure
    let res ← runEgg elimJS
    if res == [] then return g
    let g' ← pureGeneratorWithRenaming g res
    joinSplitReduction n g' slice
  | 0 => fun s => .error (.error "ran out of fuel") s

def generatePure (g : ExprHigh String DFGandCFG) (slice : GraphSlice) : RewriteResult' String DFGandCFG ExprHigh := do
  let l ← ofOption (.error "could not transform region to node") <| regionToNodes g slice
  let g' ← (preprocessRewrites g slice).exec g
  let g' ← (RewriteHigh.lower <$> normPure).exec g'
  joinSplitReduction 10000 g' slice

end Graphiti.CFG
