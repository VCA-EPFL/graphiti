/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.ReduceJoins

/-!
# Pure-node region synthesis and untrusted oracle interface

Provides `runWithPure` and `generatePure`, which turn closed regions matched by `pure` holes in a rewrite pattern into
single `pure` nodes using `reduceJoins` and, as a fallback, a pure `Oracle` callback (so `IO` stays confined to the
executable driver).
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-- An untrusted oracle that suggests join/split rewrites to simplify a `JSLang` term. -/
abbrev Oracle := JSLang → Except String (List JSLangRewrite)

/-- A pure oracle that always fails (for oracle-free tests and pipelines). -/
def noOracle : Oracle := fun _ => .error "oracle disabled"

def regionToJSLang {Typ} [Inhabited Typ] [JSType Typ] (l : GraphLookup String Typ) (g : ExprHigh String Typ) (r : GraphSlice) : Option JSLang := do
  let fend ← followIO l r.regEnd.1 r.regEnd.2.2
  let succ ← calcSucc g.invert
  JSLang.construct 10000 (JSLang.ofNNHashMap succ) r.regStart.1 ⟨fend.inst, fend.typ, default, default⟩

/-- The regions that the pure nodes of a rewrite stand for, if it matches at `inst` and all of its regions are closed. -/
def pureRegions (rw : RewriteHigh String DFGandCFG) (node inst : String) (l : GraphLookup String DFGandCFG) : Option (List GraphSlice) := do
  let regions ← findNodesFromPures FuzzyCompare.cmp JSType.isPure (getStructure rw.lhs) node inst l |>.toOption
  guard (regions.valsList.all fun r => (regionToNodes l r).isSome)
  return regions.valsList

/--
Generate the pure nodes of a rewrite, and then apply it.  This is done for all nodes `insts` of the graph that match the
node `node` of its pattern.  The matches may not overlap.
-/
def runWithPure (pureGen : IndexedGraph DFGandCFG → List GraphSlice → RewriteResult String DFGandCFG (IndexedGraph DFGandCFG))
    (rw : RewriteHigh String DFGandCFG) (node : String) (insts : List String) (g : IndexedGraph DFGandCFG) :
    RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) := do
  let regions := insts.filterMap fun inst => return (inst, ← pureRegions rw node inst g.lookup)
  let g ← pureGen g (regions.flatMap (·.2))
  regions.foldlM (init := g) fun g (inst, _) =>
    (rw.restrict (matchesAt (getStructure rw.lhs) node inst)).lower.tryRun g
      >>= ofMatch s!"could not apply {rw.name} after generating its pure nodes"

def mapToRewriteHigh : JSLangRewrite → RewriteHigh String DFGandCFG
| .assocL s true
| .assocR s false => DFGandCFG.JoinAssocL.rewrite.restrict fun (v : Vector _ 2) => v[1].name == s
| .assocR s true
| .assocL s false => DFGandCFG.JoinAssocR.rewrite.restrict fun (v : Vector _ 2) => v[1].name == s
| .comm s => DFGandCFG.JoinComm.rewrite.restrict fun (v : Vector _ 1) => v[0].name == s
| .elim s => DFGandCFG.JoinSplitElim.rewrite.restrict fun (v : Vector _ 2) => v[0].name == s

def mapToRewrite (js : JSLangRewrite) : Rewrite String DFGandCFG := (mapToRewriteHigh js).lower

def pureGenerator (g : IndexedGraph DFGandCFG) (ls : List JSLangRewrite) : RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) :=
  applySteps mapToRewrite (fun _ => false) JSLang.upd (RewriteHigh.lower <$> normPure) g ls (ls.length+1)

/--
Ask `oracle` how to reduce the joins and splits that are left in a region.  An answer that does not eliminate anything
only reorders the joins, and following it may never end.
-/
def joinSplitReduction (oracle : Oracle) (fuel : Nat) (g : IndexedGraph DFGandCFG) (slice : GraphSlice)
    : RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) := do
  match fuel with
  | n+1 =>
    let js ← ofOption (.error "could not generate JSLang from region") <| regionToJSLang g.lookup g.graph slice
    let elimJS := js.elimPure
    if elimJS = .I then return g
    let res ← liftError (oracle elimJS)
    unless res.any (· matches .elim _) do return g
    let g' ← pureGenerator g res
    joinSplitReduction oracle n g' slice
  | 0 => fun s => .error (.error "ran out of fuel") s

/-- Turn every region into a single pure node.  A pass over the whole graph runs once for all of them. -/
def generatePure (oracle : Oracle) (g : IndexedGraph DFGandCFG) (slices : List GraphSlice)
    : RewriteResult String DFGandCFG (IndexedGraph DFGandCFG) := do
  let slices := slices.filter (!isPureRegion g.lookup ·)
  let g ← slices.foldlM (fun g slice => (preprocessRewrites slice).exec g) g
  let g ← (RewriteHigh.lower <$> normPure).exec g
  let g ← slices.foldlM (fun g slice => reduceJoins slice g.lookup.size g) g
  let g ← (RewriteHigh.lower <$> normPure).exec g
  slices.foldlM (fun g slice => if isPureRegion g.lookup slice then pure g else joinSplitReduction oracle 10000 g slice) g

end Graphiti.CFG
