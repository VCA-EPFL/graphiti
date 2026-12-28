/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Std.Data.ExtTreeMap
public import Lean.Data.Json.FromToJson.Extra
public import Graphiti.Core.Basic
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.List.Nodup

@[expose] public section

/-!
# Finite maps

Ports, port renamings and environments are finite maps without an order, so we use `Std.ExtTreeMap`.  Two maps with the
same entries are equal, so that no separate notion of equivalence is needed.  This file adds the few operations that the
standard library does not have.
-/

namespace Graphiti

/-- Types that can be the keys of a finite map: they are ordered, and only equal keys compare as equal. -/
class Key (α : Type _) extends Ord α where
  [trans : Std.TransOrd α]
  [lawful : Std.LawfulEqOrd α]

attribute [instance] Key.trans Key.lawful

instance : Key String where
instance : Key Nat where

instance {α β} [Key α] [Key β] : Key (α × β) where
  toOrd := lexOrd
  trans := inferInstanceAs <| Std.TransCmp (compareLex (compareOn (α := α × β) (·.1)) (compareOn (·.2)))
  lawful := inferInstanceAs <| Std.LawfulEqCmp (@compare (α × β) lexOrd)

end Graphiti

namespace Std.ExtTreeMap

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w} {cmp : α → α → Ordering} [TransCmp cmp]
variable {cmp' : γ → γ → Ordering} [TransCmp cmp']

/-- Apply `f` to all keys. -/
def mapKey (f : α → γ) (m : ExtTreeMap α β cmp) : ExtTreeMap γ β cmp' :=
  .ofList (m.toList.map fun x => (f x.1, x.2)) cmp'

/-- The maps do not have a value in common. -/
def disjointValues {α' : Type _} {cmp' : α' → α' → Ordering} [TransCmp cmp'] [DecidableEq β] (m : ExtTreeMap α β cmp)
    (m' : ExtTreeMap α' β cmp') : Bool := m.values.all (· ∉ m'.values)

/-- Exchange the keys and the values. -/
def inverse {cmp' : β → β → Ordering} (m : ExtTreeMap α β cmp) : ExtTreeMap β α cmp' :=
  .ofList (m.toList.map Prod.swap) cmp'

/-- The maps do not have a key in common. -/
def disjointKeys (m : ExtTreeMap α β cmp) (m' : ExtTreeMap α γ cmp) : Bool := m.keys.all fun k => !m'.contains k

instance [Hashable α] [Hashable β] : Hashable (ExtTreeMap α β cmp) where
  hash m := m.foldr (fun k v h => mixHash (mixHash (mixHash 1 (hash k)) (hash v)) h) 0

/-- A map is printed as an object, whose fields are the keys. -/
instance [ToString α] [Lean.ToJson β] : Lean.ToJson (ExtTreeMap α β cmp) where
  toJson m := Lean.Json.mkObj <| m.toList.map fun x => (toString x.1, Lean.toJson x.2)

instance {α β : Type} {cmp : α → α → Ordering} [TransCmp cmp] [Graphiti.FromString α] [Lean.FromJson β] :
    Lean.FromJson (ExtTreeMap α β cmp) where
  fromJson? r := do
    let fields ← r.getObj?
    fields.foldlM (fun m k v => return m.insert (← Graphiti.FromString.fromString? k) (← Lean.fromJson? v)) ∅

section Renaming

variable [DecidableEq α]

/-- Remove the keys that are mapped to themselves. -/
def filterId (m : ExtTreeMap α α cmp) : ExtTreeMap α α cmp := m.filter (· ≠ ·)

/-- Different keys have different values, and a key that is renamed is not renamed to another key. -/
def invertible (m : ExtTreeMap α α cmp) : Bool :=
  -- `Nodup` comes last: when it is first, the compiler copies it into the loop and checks it again for every key.
  (m.toList.all fun x => x.1 = x.2 || !m.contains x.2) && m.values.Nodup

/-- The swaps that `bijectivePortRenaming m` performs.  They can be computed once and then applied to many ports. -/
def swaps (m : ExtTreeMap α α cmp) : ExtTreeMap α α cmp :=
  if m.invertible then m.filterId ∪ m.inverse.filterId else ∅

/-- Look up a name, and keep the name if it is not in the map. -/
def rename (m : ExtTreeMap α α cmp) (i : α) : α := m.getD i i

/-- Rename the keys of `m` to their values and the values to the keys, so that the renaming is always a bijection. -/
def bijectivePortRenaming (m : ExtTreeMap α α cmp) (i : α) : α := m.swaps.rename i

end Renaming

end Std.ExtTreeMap
