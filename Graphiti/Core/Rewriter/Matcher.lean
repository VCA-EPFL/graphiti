/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Engine

/-!
# Structural pattern matcher and high-level rewrites

Matches graph patterns (`defaultMatcher`), and provides `RewriteHigh` +
`create_rewrite` for defining rewrites from two `ExprHigh` templates and a predicate.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

def defaultMatcher.impl {α} [Inhabited α] (cmp : α → α → Bool) (pat g : ExprHigh String α) (fuel : Nat) (visited worklist : List (String × String))
    (state : List String × List α)
    : Option (List String × List α × List (String × String) × List (String × String)) :=
  match fuel with
  | 0 => none
  | fuel'+1 =>
    match worklist with
    | [] => some (state.1, state.2, visited, worklist)
    | curr :: worklist' => do
      let visited' := visited.cons curr
      let (curr1_inst, curr1_typ) ← pat.modules.find? curr.1
      let (curr2_inst, curr2_typ) ← g.modules.find? curr.2
      unless cmp curr1_typ curr2_typ do .none
      unless curr1_inst.input.keysList.length == curr2_inst.input.keysList.length do .none
      unless curr1_inst.output.keysList.length == curr2_inst.output.keysList.length do .none
      unless (curr1_inst.input.keysList.inter curr2_inst.input.keysList).length == curr2_inst.input.keysList.length do .none
      unless (curr1_inst.output.keysList.inter curr2_inst.output.keysList).length == curr2_inst.output.keysList.length do .none
      let state' := (state.1.cons curr.2, state.2.cons curr2_typ)
      let worklist' ← curr1_inst.input.toList.foldlM (λ wl a => do
          if pat.portIsIO a.2 then return wl
          let nn ← followInput pat curr.1 a.1.name
          let nn' ← followInput g curr.2 a.1.name
          let new_wl_el := (nn.inst, nn'.inst)
          return if new_wl_el ∈ visited' || new_wl_el ∈ wl then wl else wl.cons new_wl_el
        ) worklist'
      let worklist' ← curr1_inst.output.toList.foldlM (λ wl a => do
          if pat.portIsIO a.2 then return wl
          let nn ← followOutput pat curr.1 a.1.name
          let nn' ← followOutput g curr.2 a.1.name
          let new_wl_el := (nn.inst, nn'.inst)
          return if new_wl_el ∈ visited' || new_wl_el ∈ wl then wl else wl.cons new_wl_el
        ) worklist'
      defaultMatcher.impl cmp pat g fuel' visited' worklist' state'

def defaultMatcher.inside {α} [Inhabited α] (cmp : α → α → Bool) (pat g : ExprHigh String α) (m : String) : Option (List (Node String α)) := do
  let m_pat ← pat.modules.keysList.head?
  let (i, t, visited, _) ← defaultMatcher.impl cmp pat g (g.modules.length+1) [] [(m_pat, m)] ([], [])
  let it_map := (i.zip t).toAssocList
  pat.modules.toList.foldlM (λ s a => do
      let g_name ← visited.toAssocList.find? a.1
      let g_type ← Node.ofTuple <$> g.modules.findEntry? g_name
      return s.concat g_type
    ) []

def defaultMatcher {α} [Inhabited α]
      (pat : ExprHigh String α) (pred : Vector (Node String α) pat.modules.length → Bool := fun _ => true) (cmp : α → α → Bool := by exact fun a b => a == b)
    : Pattern String α pat.modules.length := fun g => do
  let (.some list) ← g.modules.foldlM (λ s inst (pmap, typ) => do
       if s.isSome then return s
       match defaultMatcher.inside cmp pat g inst with
       | .some v =>
         let .some vec := v.toVec pat.modules.length
           | throw (.error "list not the right size")
         if pred vec
         then return .some v
         else return .none
       | .none =>
         return none
    ) none | throw RewriteError.done
  let .some vec := list.toVec pat.modules.length
    | throw (.error "could not transform list")
  return (vec.toList.map (·.name), vec.map (·.type))

def rewrites_to_map {α β} (l : List (Rewrite α β)) : AssocList String (Rewrite α β) :=
  l.flatMap (λ x => match x.name with | .some n => [(n, x)] | _ => []) |>.toAssocList

def getStructure {α β} [Inhabited α] {n} (lhs : Vector α n → α → ExprHigh β α) : ExprHigh β α :=
  lhs (Vector.ofFn (fun _ => default)) default

def create_rewrite {α} [Inhabited α] {n} (name : String) (lhs rhs : Vector α n → α → ExprHigh String α)
    (pred : Vector (Node String α) n → Bool := fun _ => true)
    (cmp : α → α → Bool := by exact fun a b => a == b)
    (h : n = (getStructure lhs).modules.length := by rfl) : Rewrite String α where
  params := _
  pattern :=
    defaultMatcher (getStructure lhs) (h ▸ pred) cmp
  rewrite := λ l n =>
    ⟨lhs (h ▸ l) n |>.lower |>.getD default, rhs (h ▸ l) n |>.lower |>.getD default⟩
  name := name
  transformedNodes :=
    (getStructure lhs).modules.toList.map
      (λ x => (getStructure rhs).modules.find? x.1 |>.map Prod.fst)
  addedNodes :=
    (getStructure rhs).modules.toList
    |>.filter (λ x => x.1 ∉ (getStructure lhs).modules.keysList)
    |>.map (λ x => x.2.1)

class FuzzyCompare (α : Type _) where
  cmp : α → α → Bool

structure RewriteHigh (Ident Typ : Type _) where
  params : Nat
  lhs : Vector Typ params → Typ → ExprHigh Ident Typ
  rhs : Vector Typ params → Typ → ExprHigh Ident Typ
  well_formed : ∀ [Inhabited Typ], params = (getStructure lhs).modules.length := by intros; rfl
  predicate : Vector (Node Ident Typ) params → Bool := fun _ => True
  name : String := by exact (toString decl_name%)

def RewriteHigh.lower {Typ} [Inhabited Typ] [FuzzyCompare Typ] (rw : RewriteHigh String Typ) : Rewrite String Typ :=
  create_rewrite rw.name rw.lhs rw.rhs rw.predicate FuzzyCompare.cmp rw.well_formed

/-- Only apply a rewrite to nodes that also satisfy `p`. -/
def RewriteHigh.restrict {Ident Typ} (rw : RewriteHigh Ident Typ)
    (p : Vector (Node Ident Typ) rw.params → Bool) : RewriteHigh Ident Typ :=
  { rw with predicate := fun v => p v && rw.predicate v }

end Graphiti
