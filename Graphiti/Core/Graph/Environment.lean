/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean

public import Graphiti.Core.Simp
public import Graphiti.Core.TreeMap.Lemmas
public import Graphiti.Core.Graph.Module
public import Graphiti.Core.Graph.ExprHigh

@[expose] public section

namespace Graphiti

def Env (Ident) [Key Ident] (Typ) := Typ → Option (TModule1 Ident)

/-- An environment with finitely many components. -/
abbrev FinEnv (Ident) [Key Ident] (Typ) [Key Typ] := Std.ExtTreeMap Typ (TModule1 Ident) compare

namespace Env

def subsetOf {Ident Typ} [Key Ident] (ε₁ ε₂ : Env Ident Typ) : Prop :=
  ∀ i v, ε₁ i = .some v → ε₂ i = .some v

theorem subsetOf_reflexive {Ident Typ} [Key Ident] {ε : Env Ident Typ} :
  subsetOf ε ε := by simp [subsetOf]

def union {Ident Typ} [Key Ident] (ε₁ ε₂ : Env Ident Typ) : Env Ident Typ := λ s =>
  match ε₁ s with
  | some x => pure x
  | none => ε₂ s

def independent {Ident Typ} [Key Ident] (ε₁ ε₂ : Env Ident Typ) : Prop :=
  ∀ i v, ε₁ i = some v → ε₂ i = none

theorem independent_symm {Ident Typ} [Key Ident] {ε₁ ε₂ : Env Ident Typ} :
  independent ε₁ ε₂ → independent ε₂ ε₁ := by
  unfold independent
  intro h i v h1
  cases h:  ε₁ i <;> grind

theorem subset_of_union {Ident Typ} [Key Ident] {ε₁ ε₂ : Env Ident Typ} :
  ε₁.subsetOf (ε₁.union ε₂) := by
  intros; simp only [subsetOf, independent, union] at *
  intros; simp only [*]; rfl

theorem independent_subset_of_union {Ident Typ} [Key Ident] {ε₁ ε₂ : Env Ident Typ} :
  ε₁.independent ε₂ →
  ε₂.subsetOf (ε₁.union ε₂) := by
  intros; simp [subsetOf, independent, union] at *
  grind

end Env

namespace FinEnv

/-- The map with these components. -/
abbrev ofList {Ident Typ} [Key Ident] [Key Typ] (l : List (Typ × TModule1 Ident)) : FinEnv Ident Typ := Std.ExtTreeMap.ofList l compare

@[simp]
def toEnv {Ident Typ} [Key Ident] [Key Typ] (ε : FinEnv Ident Typ) : Env Ident Typ := (ε[·]?)

theorem exists_fresh {Ident} [Key Ident] {ε : FinEnv Ident (String × String)} {a : List String}
  : ∃ (b : List String), a.length = b.length ∧ (∀ a' b', (a', b') ∈ a.zip b → ¬ ε.contains (a', b')) ∧ (a.zip b).Nodup := by sorry

noncomputable def select_fresh' {Ident} [Key Ident] (ε : FinEnv Ident (String × String)) (a : List String) : List String :=
  Exists.choose (exists_fresh (ε := ε) (a := a))

theorem select_fresh'_spec {Ident} [Key Ident] {ε : FinEnv Ident (String × String)} {a : List String} :
  a.length = (select_fresh' ε a).length ∧ (∀ a' b', (a', b') ∈ a.zip (select_fresh' ε a) → ¬ ε.contains (a', b')) ∧ (a.zip (select_fresh' ε a)).Nodup :=
  Exists.choose_spec exists_fresh

noncomputable def select_fresh {Ident} [Key Ident] (ε : FinEnv Ident (String × String)) (a : List String) : List (String × String) :=
  a.zip (select_fresh' ε a)

theorem select_fresh_spec {Ident} [Key Ident] {ε : FinEnv Ident (String × String)} {a : List String} :
  a.length = (select_fresh ε a).length ∧ (∀ a' b', (a', b') ∈ select_fresh ε a → ¬ ε.contains (a', b')) ∧ (select_fresh ε a).Nodup := by
  grind [select_fresh, select_fresh'_spec]

def max_type {Ident β α} [Key Ident] [Key β] [Key α] [Max α] (f : FinEnv Ident (β × α)) : Option α :=
  f.keys.map Prod.snd |>.max?

def max_typeD {Ident β α} [Key Ident] [Key β] [Key α] [Max α] [Inhabited α] (f : FinEnv Ident (β × α)) : α :=
  f.max_type |>.getD default

theorem max_typeD_none {Ident} [Key Ident] {n : String × Nat} {m : Nat} {f : FinEnv Ident (String × Nat)} (h : f.max_typeD ≤ m) (hlt : m < n.2) :
    f[n]? = none := by
  by_contra hn
  have hmem : n.2 ∈ f.keys.map Prod.snd := List.mem_map_of_mem (by simpa using hn)
  simp only [max_typeD, max_type] at h
  cases hmax : (f.keys.map Prod.snd).max? with
  | none => simp_all
  | some k =>
    have := (List.max?_le_iff hmax (x := k)).mp (by simp) _ hmem
    simp only [hmax, Option.getD_some] at h
    omega

theorem union_eq {Ident Typ} [Key Ident] [Key Typ] {ε₁ ε₂ : FinEnv Ident Typ} :
  (ε₂ ∪ ε₁).toEnv = Env.union ε₁.toEnv ε₂.toEnv := by
  funext i; simp only [toEnv, Env.union, Std.ExtTreeMap.getElem?_union]
  cases ε₁[i]? <;> rfl

theorem subset_of_union {Ident Typ} [Key Ident] [Key Typ] {ε₁ ε₂ : FinEnv Ident Typ} :
  Env.subsetOf ε₁.toEnv (ε₂ ∪ ε₁).toEnv := by
  rw [union_eq]; exact Env.subset_of_union

theorem independent_subset_of_union {Ident Typ} [Key Ident] [Key Typ] {ε₁ ε₂ : FinEnv Ident Typ} :
  Env.independent ε₁.toEnv ε₂.toEnv →
  Env.subsetOf ε₂.toEnv (ε₂ ∪ ε₁).toEnv := by
  rw [union_eq]; exact Env.independent_subset_of_union

end FinEnv

end Graphiti
