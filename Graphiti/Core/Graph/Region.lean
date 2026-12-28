/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Graph.Analysis
public import Graphiti.Core.Rewriter.Matcher

/-!
# Region extraction and pattern hole-poking

Supports matching patterns whose "pure" nodes stand for arbitrary closed subgraphs (`pokeHole`, `pokeAllPures`,
`findNodesFromPures`, `GraphSlice`, `regionToNodes`) and restricting a rewrite to a matched region (`restrictToRegion`).
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

/--
Removes a node from the graph, creating a hole, returning the port mapping for that hole, which will either point to IO
ports inside of the graph when connections were removed, or they will point to new IO ports that were present in the
graph beforehand.
-/
def pokeHole {Ident Typ} [Inhabited Ident] [DecidableEq Ident] (i : Ident) (e : ExprHigh Ident Typ) : Option (ExprHigh Ident Typ × PortMapping Ident) := do
  let pm ← e.modules.find? i
  return ({modules := e.modules.eraseAll i,
           connections := e.connections.filter (fun x => not (x.output ∈ pm.1.output.valsList || x.input ∈ pm.1.input.valsList))},
          pm.1.mapPairs (λ _ x => e.connections.find? (fun ⟨o, i⟩ => i == x || o == x)
                                  |>.map (fun ⟨o, i⟩ => if i == x then o else i) |>.getD x))

def ExprHigh.findPort' {Typ} (p : InternalPort String) (i : ExprHigh String Typ) : Option (String × String) :=
  ExprHigh.findInputPort' p i.modules <|> ExprHigh.findOutputPort' p i.modules

def followIO {Typ} (g : GraphLookup String Typ) (mainMod intPort : String) : Option (NextNode String Typ) :=
  g.followInput mainMod ⟨.top, intPort⟩ <|> g.followOutput mainMod ⟨.top, intPort⟩

def getIndexInOtherGraph {Typ} (pat : ExprHigh String Typ) (main : List String) (port : InternalPort String)
    : Option (String × InternalPort String) := do
  let (mod, intPort) ← ExprHigh.findPort' port pat
  let idx ← pat.modules.toList.findIdx? (fun x => x.1 == mod)
  let mainMod ← main[idx]?
  return (mainMod, intPort)

structure GraphSlice where
  regStart : String × InternalPort String
  regEnd : String × InternalPort String
deriving Repr, Inhabited, DecidableEq

def extendWithDFS {Typ} (e : ExprHigh String Typ) (l : List String) (out inp : InternalPort String)
    : RewriteResultSL GraphSlice := do
  let actualOut ← getIndexInOtherGraph e l out |>.toExcept (.error "could not find output port")
  let actualInp ← getIndexInOtherGraph e l inp |>.toExcept (.error "could not find input port")
  return ⟨actualOut, actualInp⟩

def pokeAllPures {Typ} (isPure : Typ → Bool) (e : ExprHigh String Typ) : Option (ExprHigh String Typ × AssocList String (PortMapping String)) := do
  let allPures := e.modules.toList.filter (fun (_, v) => isPure v.2) |>.map Prod.fst
  let v ← allPures.foldlM (fun st p => pokeHole p st.1 >>= fun (g', pm) => pure (g', st.2.concat pm)) (e, [])
  return (v.1, (allPures.zip v.2).toAssocList)

/-- The node `node` of the pattern `pat` is matched with the node `inst` of the graph. -/
def matchesAt {Typ n} (pat : ExprHigh String Typ) (node inst : String) (v : Vector (Graphiti.Node String Typ) n) : Bool :=
  (pat.modules.keysList.zip v.toList).any fun (k, x) => k == node && x.name == inst

/--
Match a pattern whose pure nodes stand for regions of the graph, and return these regions.  The node `node` of the pattern,
which is not a pure node, has to match the node `inst` of the graph.
-/
def findNodesFromPures {Typ} (cmp : Typ → Typ → Bool) (isPure : Typ → Bool) (pat : ExprHigh String Typ) (node inst : String)
    (g : GraphLookup String Typ) : RewriteResultSL (AssocList String GraphSlice) := do
  let new_pat ← pokeAllPures isPure pat |>.toExcept (.error "could not remove all pures")
  let (l, _) ← defaultMatcher.search (n := new_pat.1.modules.length) (defaultMatcher.compile new_pat.1) (matchesAt new_pat.1 node inst) cmp g
  let ms ← new_pat.2.toList.foldlM (fun st (k, el) => do
      let out ← el.input.find? ⟨.top, "in1"⟩ |>.toExcept (.error "could not find input in pure")
      let inp ← el.output.find? ⟨.top, "out1"⟩ |>.toExcept (.error "could not find output in pure")
      let res ← extendWithDFS new_pat.1 l out inp
      return st.concat (k, res)
    ) []
  return ms.toAssocList

def regionToNodes {Typ} (l : GraphLookup String Typ) (r : GraphSlice) : Option (List String) := do
  let fstart ← followIO l r.regStart.1 r.regStart.2.2
  let fend ← followIO l r.regEnd.1 r.regEnd.2.2
  if fstart.inst == r.regEnd.1 && fend.inst == r.regStart.1 then
    return []
  else
    l.findClosedRegion fstart.inst fend.inst

/-- Match the pattern of a rewrite in a region of the graph. -/
def matchInRegion {Typ} (slice : GraphSlice) (r : Rewrite String Typ) (l : GraphLookup String Typ) :
    RewriteResultSL (List String × Vector Typ r.params) :=
  let nodes := (regionToNodes l slice).getD []
  ofOption' (.error "could not extract nodes") (l.extract nodes) >>= r.pattern

/-- Only apply a rewrite in a region of the graph. -/
def restrictToRegion {Typ} (slice : GraphSlice) (r : Rewrite String Typ) : Rewrite String Typ :=
  r.withPattern (fun g => matchInRegion slice r g.lookup) (matchInRegion slice r) fun _ _ h => by rw [h.eq_lookup]

end Graphiti
