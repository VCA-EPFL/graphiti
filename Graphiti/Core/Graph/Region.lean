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
`findNodesFromPures`, `GraphSlice`, `regionToNodes`).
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
          pm.1.mapPairs (λ k x => e.connections.find? (fun ⟨o, i⟩ => i == x || o == x)
                                  |>.map (fun ⟨o, i⟩ => if i == x then o else i) |>.getD x))

def ExprHigh.findPort' {Typ} (p : InternalPort String) (i : ExprHigh String Typ) : Option (String × String) :=
  ExprHigh.findInputPort' p i.modules <|> ExprHigh.findOutputPort' p i.modules

def followIO {Ident Typ} [DecidableEq Ident] [Inhabited Typ] (g : ExprHigh Ident Typ) mainMod intPort :=
  followInput g mainMod intPort <|> followOutput g mainMod intPort

def getIndexInOtherGraph {Typ} [Inhabited Typ] (pat g : ExprHigh String Typ) (main : List String) (port : InternalPort String)
    : Option (String × InternalPort String) := do
  let (mod, intPort) ← ExprHigh.findPort' port pat
  let idx ← pat.modules.toList.findIdx? (fun x => x.1 == mod)
  let mainMod ← main[idx]?
  return (mainMod, intPort)

structure GraphSlice where
  regStart : String × InternalPort String
  regEnd : String × InternalPort String
deriving Repr, Inhabited, DecidableEq

def extendWithDFS {Typ} [Inhabited Typ] (e : ExprHigh String Typ) (l : List String)
    (out inp : InternalPort String) (g : ExprHigh String Typ)
    : RewriteResultSL GraphSlice := do
  let actualOut ← getIndexInOtherGraph e g l out |>.toExcept (.error "could not find output port")
  let actualInp ← getIndexInOtherGraph e g l inp |>.toExcept (.error "could not find input port")
  return ⟨actualOut, actualInp⟩

def pokeAllPures {Typ} (isPure : Typ → Bool) (e : ExprHigh String Typ) : Option (ExprHigh String Typ × AssocList String (PortMapping String)) := do
  let allPures := e.modules.toList.filter (fun (k, v) => isPure v.2) |>.map Prod.fst
  let v ← allPures.foldlM (fun st p => pokeHole p st.1 >>= fun (g', pm) => pure (g', st.2.concat pm)) (e, [])
  return (v.1, (allPures.zip v.2).toAssocList)

def findNodesFromPures {Typ} [Inhabited Typ] [ToString Typ] [Repr Typ] (cmp : Typ → Typ → Bool) (isPure : Typ → Bool) (pat g : ExprHigh String Typ)
    : RewriteResultSL (AssocList String GraphSlice) := do
  let new_pat ← pokeAllPures isPure pat |>.toExcept (.error "could not remove all pures")
  let (l, _) ← match (defaultMatcher (cmp := cmp) new_pat.1) g with
                | .error .done => .error (.error s!"could not match poked graph: {new_pat.1}")
                | x => x
  let ms ← new_pat.2.toList.foldlM (fun st (k, el) => do
      let out ← el.input.find? ⟨.top, "in1"⟩ |>.toExcept (.error "could not find input in pure")
      let inp ← el.output.find? ⟨.top, "out1"⟩ |>.toExcept (.error "could not find output in pure")
      let res ← extendWithDFS new_pat.1 l out inp g
      return st.concat (k, res)
    ) []
  return ms.toAssocList

def regionToNodes {Typ} [Inhabited Typ] (g : ExprHigh String Typ) (r : GraphSlice) : Option (List String) := do
  let fstart ← followIO g r.regStart.1 r.regStart.2.2
  let fend ← followIO g r.regEnd.1 r.regEnd.2.2
  if fstart.inst == r.regEnd.1 && fend.inst == r.regStart.1 then
    return []
  else
    findClosedRegion g fstart.inst fend.inst

end Graphiti
