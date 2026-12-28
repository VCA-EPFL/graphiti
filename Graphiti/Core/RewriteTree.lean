/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Rewriter.Engine

/-!
# Compositional rewrite trees (`RWTree`)

Provides a small strategy DSL for composing rewrites sequentially (`seq`), with fallback (`par`), or to fixpoint (`fix`).
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti

inductive RWTree (α : Type _) where
| base (r : α)
| seq (r1 r2 : RWTree α)
| par (r1 r2 : RWTree α)
| fix (r : RWTree α)
deriving Repr, Inhabited

def RWTree.map {α β} (f : α → β) : RWTree α → RWTree β
| .base r => .base (f r)
| .seq a b => .seq (map f a) (map f b)
| .par a b => .par (map f a) (map f b)
| .fix a => .fix (map f a)

instance : Functor RWTree where
  map := RWTree.map

instance {α : Type _} : Append (RWTree α) where
  append a b := .seq a b

def getVal {β} : Sum β β → β
| .inl g => g
| .inr g => g

def toInL {β} : Sum β β → Sum β β
| .inl g => .inl g
| .inr g => .inl g

def toInR {β} : Sum β β → Sum β β
| .inl g => .inr g
| .inr g => .inr g

def RWTree.execFuel {α β i} (runSingle : β → Rewrite i α → RewriteResult i α (Sum β β)) (fuel : Nat)
    (g : β) : RWTree (Rewrite i α) → RewriteResult i α (Sum β β)
| base r => runSingle g r
| seq r1 r2 => fun s =>
  match r1.execFuel runSingle fuel g s with
  | .error e s' => .error e s'
  | .ok (.inl g') s' => (toInL <$> r2.execFuel runSingle fuel g') s'
  | .ok (.inr g') s' => r2.execFuel runSingle fuel g' s'
| par r1 r2 => fun s =>
  match r1.execFuel runSingle fuel g s with
  | .error _ _ => r2.execFuel runSingle fuel g s
  | x => x
| fix r => fun s =>
  match r.execFuel runSingle fuel g s with
  | .error e s' => .error e s'
  | .ok (.inl g') s' =>
    match fuel with
    | fuel'+1 => (toInL <$> (RWTree.fix r).execFuel runSingle fuel' g') s'
    | _ => .error (.error "ran out of fuel") s'
  | .ok (.inr g') s' => .ok (.inr g') s'

def computeUnderSum {β} {γ : Type _ → Type _} [Functor γ] (f : β → γ (Sum β β)) : β → γ β :=
  fun a => getVal <$> f a

def RWTree.execWithFuel {α} [Inhabited α] [DecidableEq α] [Repr α] (fuel : Nat) (g : IndexedGraph α)
    (r : RWTree (Rewrite String α)) : RewriteResult String α (IndexedGraph α) :=
  (computeUnderSum <| r.execFuel (fun g rw => rw.tryRun g) fuel) g

def RWTree.exec {α} [Inhabited α] [DecidableEq α] [Repr α] (g : IndexedGraph α) (r : RWTree (Rewrite String α))
    : RewriteResult String α (IndexedGraph α) :=
  r.execWithFuel 100000 g

/-- Apply a rewrite and update the state `ru.2` with the names of the nodes that it renamed. -/
def rewriteAndUpd {α β} [Inhabited β] [DecidableEq β] [Repr β]
    (upd : AssocList String (Option String) → α → RewriteResult String β α)
    (ru : IndexedGraph β × α) (rw : Rewrite String β)
    : RewriteResult String β ((IndexedGraph β × α) ⊕ (IndexedGraph β × α)) := do
  let (g, a) := ru
  match ← rw.tryRun g with
  | .inl g => return .inl (g, ← update_state upd a)
  | .inr g => return .inr (g, a)

def RWTree.execUpdWithFuel {α β} [Inhabited α] [DecidableEq α] [Repr α] (fuel : Nat)
    (upd : AssocList String (Option String) → β → RewriteResult String α β)
    (r : RWTree (Rewrite String α)) : IndexedGraph α × β → RewriteResult String α (IndexedGraph α × β) :=
  computeUnderSum <| r.execFuel (rewriteAndUpd upd) fuel

def RWTree.execUpd {α β} [Inhabited α] [DecidableEq α] [Repr α]
    (upd : AssocList String (Option String) → β → RewriteResult String α β)
    (r : RWTree (Rewrite String α)) : IndexedGraph α × β → RewriteResult String α (IndexedGraph α × β) :=
  r.execUpdWithFuel 100000 upd

def _root_.List.toRWTreeFix {α} (l : List α) : Option (RWTree α) :=
  match l with
  | [] => .none
  | x :: xs =>
    .some <| xs.map (RWTree.fix <| .base ·) |>.foldl (· ++ ·) (.fix <| .base x)

/-- The rewrite has to match. -/
def ofMatch {β γ δ} (msg : String) : δ ⊕ δ → RewriteResult β γ δ
| .inl g => pure g
| .inr _ => throw (.error msg)

end Graphiti
