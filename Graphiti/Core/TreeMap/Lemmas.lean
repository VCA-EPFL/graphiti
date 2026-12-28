/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.TreeMap.Basic

@[expose] public section

namespace Std.ExtTreeMap

universe u v w

variable {α : Type u} {β : Type v} {γ : Type w} {δ : Type _} {cmp : α → α → Ordering} [TransCmp cmp] [LawfulEqCmp cmp]
variable {cmp' : γ → γ → Ordering} [TransCmp cmp'] [LawfulEqCmp cmp']

/-- Two maps are equal if they have the same entries. -/
theorem ext_some {m m' : ExtTreeMap α β cmp} (h : ∀ (k : α) (v : β), m[k]? = some v ↔ m'[k]? = some v) : m = m' :=
  ext_getElem? fun k => Option.ext (h k)

theorem nodup_map_fst_toList {m : ExtTreeMap α β cmp} : (m.toList.map Prod.fst).Nodup := by
  simpa using m.nodup_keys

/-- The entries of a map that is built from a list with different keys. -/
theorem getElem?_ofList_eq_some {l : List (α × β)} (h : (l.map Prod.fst).Nodup) {k v} :
    (ofList l cmp)[k]? = some v ↔ (k, v) ∈ l := by
  suffices ∀ m : ExtTreeMap α β cmp, (∀ x ∈ l, x.1 ∉ m) → ((m.insertMany l)[k]? = some v ↔ (k, v) ∈ l ∨ m[k]? = some v) by
    simpa [ofList_eq_insertMany_empty] using this ∅
  induction l with
  | nil => simp
  | cons x l ih =>
    intro m hm
    simp only [List.map_cons, List.nodup_cons] at h
    have : ∀ y ∈ l, y.1 ∉ m.insert x.1 x.2 := by simp [mem_insert]; grind
    rw [insertMany_cons, ih h.2 _ this, getElem?_insert]
    simp only [LawfulEqCmp.compare_eq_iff_eq, List.mem_cons]
    grind

@[simp] theorem ofList_toList (m : ExtTreeMap α β cmp) : ofList m.toList cmp = m :=
  ext_some fun _ _ => by simp [getElem?_ofList_eq_some nodup_map_fst_toList]

theorem map_snd_toList_eq_values {m : ExtTreeMap α β cmp} : m.toList.map Prod.snd = m.values := by
  have : m.values = m.foldr (fun _ v l => v :: l) [] := rfl
  simp [this, foldr_eq_foldr_toList]

theorem mem_values_iff {m : ExtTreeMap α β cmp} {v : β} : v ∈ m.values ↔ ∃ k : α, m[k]? = some v := by
  simp only [← map_snd_toList_eq_values, List.mem_map, Prod.exists, mem_toList_iff_getElem?_eq_some]
  grind

theorem disjointKeys_iff {m : ExtTreeMap α β cmp} {m' : ExtTreeMap α δ cmp} :
    m.disjointKeys m' ↔ ∀ k : α, m.contains k → ¬m'.contains k := by
  simp only [disjointKeys, List.all_eq_true, mem_keys, ← contains_iff_mem, Bool.not_eq_true', Bool.not_eq_true]

theorem getElem?_filter_eq {m : ExtTreeMap α β cmp} {p : α → β → Bool} {k : α} : (m.filter p)[k]? = m[k]?.filter (p k) :=
  Option.ext fun v => by simp [getElem?_filter, Option.filter_eq_some_iff]

@[simp] theorem filter_true {m : ExtTreeMap α β cmp} : m.filter (fun _ _ => true) = m :=
  ext_some fun k v => by simp [getElem?_filter]

/-! ### Comparing keys with equality instead of `cmp` -/

section DecidableEq

variable [DecidableEq α] {m : ExtTreeMap α β cmp} {i k : α}

@[simp] theorem getElem?_insert_eq_ite {v : β} : (m.insert i v)[k]? = if i = k then some v else m[k]? := by
  simp only [getElem?_insert, LawfulEqCmp.compare_eq_iff_eq (cmp := cmp)]

theorem getElem?_erase_eq_ite : (m.erase i)[k]? = if i = k then none else m[k]? := by
  simp only [getElem?_erase, LawfulEqCmp.compare_eq_iff_eq (cmp := cmp)]

theorem getElem?_erase_of_ne (h : i ≠ k) : (m.erase i)[k]? = m[k]? := by simp [getElem?_erase_eq_ite, h]

theorem contains_erase_eq_and : (m.erase i).contains k = (i ≠ k && m.contains k) := by
  grind [contains_eq_isSome_getElem?, getElem?_erase_eq_ite]

end DecidableEq

/-! ### Entries as a list -/

section Literals

variable {l : List (α × β)} {k : α}

/--
Look up a key in a literal map whose keys are not closed terms, so that the map cannot be evaluated.  The priority is high,
because `simp` would otherwise first prove that the key is in the map.
-/
@[simp high] theorem getElem?_ofList_cons [DecidableEq α] {x : α × β} :
    (ofList (x :: l) cmp)[k]? = ((ofList l cmp)[k]?).or (if x.1 = k then some x.2 else none) := by
  have h : ∀ (l : List (α × β)) (m : ExtTreeMap α β cmp), (m.insertMany l)[k]? = ((ofList l cmp)[k]?).or m[k]? := by
    intro l
    induction l with
    | nil => simp
    | cons y l ih =>
      intro m
      rw [insertMany_cons, ih, ofList_eq_insertMany_empty (l := y :: l), insertMany_cons, ih (insert ∅ _ _),
        getElem?_insert_eq_ite, getElem?_insert_eq_ite, getElem?_empty, Option.or_assoc]
      split <;> simp
  rw [ofList_eq_insertMany_empty, insertMany_cons, h, getElem?_insert_eq_ite, getElem?_empty]

theorem mem_of_getElem?_ofList {v : β} (h : (ofList l cmp)[k]? = some v) : (k, v) ∈ l := by
  classical
  induction l with
  | nil => simp at h
  | cons x l ih => grind [getElem?_ofList_cons]

end Literals

theorem nodup_toList {m : ExtTreeMap α β cmp} : m.toList.Nodup := nodup_map_fst_toList.of_map _

theorem toList_insert_perm {m : ExtTreeMap α β cmp} {k : α} {v : β} (hk : m[k]? = none) :
    (m.insert k v).toList.Perm ((k, v) :: m.toList) := by
  classical
  refine (List.perm_ext_iff_of_nodup nodup_toList (List.nodup_cons.mpr ⟨by simp [hk], nodup_toList⟩)).mpr fun ⟨i, w⟩ => ?_
  simp only [mem_toList_iff_getElem?_eq_some, getElem?_insert_eq_ite, List.mem_cons, Prod.mk.injEq]
  grind

theorem mem_toList_erase {m : ExtTreeMap α β cmp} {k : α} {x : α × β} : x ∈ (m.erase k).toList ↔ k ≠ x.1 ∧ x ∈ m.toList := by
  classical
  obtain ⟨i, v⟩ := x
  simp only [mem_toList_iff_getElem?_eq_some, getElem?_erase_eq_ite]
  grind

/-! ### Combining operations -/

section Operations

variable {m : ExtTreeMap α β cmp} {i k : α}

theorem erase_comm : (m.erase i).erase k = (m.erase k).erase i :=
  ext_getElem? fun _ => by classical grind [getElem?_erase_eq_ite]

theorem erase_eq_self (h : i ∉ m) : m.erase i = m :=
  ext_getElem? fun _ => by classical grind [getElem?_erase_eq_ite]

theorem erase_union {m' : ExtTreeMap α β cmp} : (m ∪ m').erase i = m.erase i ∪ m'.erase i :=
  ext_getElem? fun _ => by classical simp only [getElem?_union, getElem?_erase_eq_ite]; grind

theorem map_erase {f : α → β → δ} : (m.erase i).map f = (m.map f).erase i :=
  ext_getElem? fun _ => by classical simp only [getElem?_map, getElem?_erase_eq_ite]; grind

theorem erase_filter [DecidableEq α] {p : α → β → Bool} : (m.filter p).erase i = m.filter fun k v => k ≠ i && p k v :=
  ext_some fun k v => by simp [getElem?_erase_eq_ite, getElem?_filter]; grind

theorem union_assoc {m₁ m₂ m₃ : ExtTreeMap α β cmp} : (m₁ ∪ m₂) ∪ m₃ = m₁ ∪ (m₂ ∪ m₃) :=
  ext_getElem? fun _ => by rw [getElem?_union, getElem?_union, getElem?_union, getElem?_union, Option.or_assoc]

theorem union_comm_of_disjointKeys {m m' : ExtTreeMap α β cmp} (h : m.disjointKeys m') : m ∪ m' = m' ∪ m := by
  refine ext_getElem? fun k => ?_
  have := disjointKeys_iff.mp h k
  rw [contains_eq_isSome_getElem?, contains_eq_isSome_getElem?] at this
  rw [getElem?_union, getElem?_union]
  cases h : m[k]? <;> cases h' : m'[k]? <;> simp_all

theorem map_union {f : α → β → δ} {m' : ExtTreeMap α β cmp} : (m ∪ m').map f = m.map f ∪ m'.map f :=
  ext_getElem? fun _ => by simp only [getElem?_map, getElem?_union]; grind

end Operations

/-! ### Mapping keys -/

section MapKey

variable {f : α → γ} {m : ExtTreeMap α β cmp}

theorem getElem?_mapKey_eq_some (hf : f.Injective) {k v} :
    (m.mapKey f : ExtTreeMap γ β cmp')[k]? = some v ↔ ∃ i, f i = k ∧ m[i]? = some v := by
  rw [mapKey, getElem?_ofList_eq_some]
  · simp; grind
  · simpa [Function.comp_def] using nodup_map_fst_toList.map hf

theorem getElem?_mapKey (hf : f.Injective) {k} : (m.mapKey f : ExtTreeMap γ β cmp')[f k]? = m[k]? :=
  Option.ext fun v => by rw [getElem?_mapKey_eq_some hf]; grind [Function.Injective]

theorem mem_mapKey {k : γ} : k ∈ (m.mapKey f : ExtTreeMap γ β cmp') ↔ ∃ i ∈ m, f i = k := by
  classical
  simp only [mapKey, mem_ofList, List.map_map, List.contains_iff_mem, List.mem_map, ← mem_keys (t := m), ← map_fst_toList_eq_keys]
  grind

theorem exists_of_mem_toList_mapKey {x : γ × β} (h : x ∈ (m.mapKey f : ExtTreeMap γ β cmp').toList) :
    ∃ y ∈ m.toList, x = (f y.1, y.2) := by
  have := mem_of_getElem?_ofList (mem_toList_iff_getElem?_eq_some.mp h)
  grind

theorem contains_mapKey (hf : f.Injective) {k} : (m.mapKey f : ExtTreeMap γ β cmp').contains (f k) = m.contains k := by
  simp only [contains_eq_isSome_getElem?, getElem?_mapKey hf]

@[simp] theorem mapKey_empty : (∅ : ExtTreeMap α β cmp).mapKey f = (∅ : ExtTreeMap γ β cmp') := by simp [mapKey]

@[simp] theorem mapKey_id : m.mapKey id = m := by simp [mapKey]

theorem mapKey_congr {g : α → γ} (h : ∀ i ∈ m, f i = g i) : (m.mapKey f : ExtTreeMap γ β cmp') = m.mapKey g := by
  unfold mapKey; congr 1; apply List.map_congr_left; grind

theorem mapKey_eq_self {f : α → α} {m : ExtTreeMap α β cmp} (h : ∀ i ∈ m, f i = i) : m.mapKey f (cmp' := cmp) = m := by
  rw [mapKey_congr (g := id) h, mapKey_id]

theorem mapKey_mapKey {cmp'' : δ → δ → Ordering} [TransCmp cmp''] [LawfulEqCmp cmp''] {g : γ → δ} (hf : f.Injective)
    (hg : g.Injective) : (m.mapKey f (cmp' := cmp')).mapKey g = m.mapKey (cmp' := cmp'') (g ∘ f) :=
  ext_some fun _ _ => by simp [getElem?_mapKey_eq_some, hf, hg, hg.comp hf]

theorem erase_mapKey (hf : f.Injective) {i} : (m.mapKey f : ExtTreeMap γ β cmp').erase (f i) = (m.erase i).mapKey f := by
  classical
  refine ext_some fun k v => ?_
  simp only [getElem?_mapKey_eq_some hf, getElem?_erase_eq_ite, apply_ite (· = some v), reduceCtorEq]
  grind [Function.Injective]

theorem map_mapKey (hf : f.Injective) {g : β → δ} :
    (m.mapKey f : ExtTreeMap γ β cmp').map (fun _ => g) = (m.map fun _ => g).mapKey f :=
  ext_some fun _ _ => by
    simp only [getElem?_mapKey_eq_some hf, getElem?_map, Option.map_eq_some_iff]; grind

theorem mapKey_union (hf : f.Injective) {m' : ExtTreeMap α β cmp} :
    (m ∪ m').mapKey f = (m.mapKey f ∪ m'.mapKey f : ExtTreeMap γ β cmp') := by
  refine ext_some fun k _ => ?_
  by_cases h : ∃ i, f i = k
  · obtain ⟨i, rfl⟩ := h; simp only [getElem?_mapKey hf, getElem?_union]
  · simp only [getElem?_mapKey_eq_some hf, getElem?_union, Option.or_eq_some_iff]
    grind [getElem?_mapKey_eq_some]

end MapKey

/-! ### Exchanging keys and values -/

theorem getElem?_inverse {cmp' : β → β → Ordering} [TransCmp cmp'] [LawfulEqCmp cmp'] {m : ExtTreeMap α β cmp}
    (h : m.values.Nodup) {k : β} {v : α} : (m.inverse : ExtTreeMap β α cmp')[k]? = some v ↔ m[v]? = some k := by
  rw [inverse, getElem?_ofList_eq_some]
  · simp
  · simpa [Function.comp_def, ← map_snd_toList_eq_values] using h

section Renaming

variable [DecidableEq α] {m : ExtTreeMap α α cmp} {i j : α}

theorem nodup_values_iff {m : ExtTreeMap α β cmp} :
    m.values.Nodup ↔ ∀ (i j : α) (v : β), m[i]? = some v → m[j]? = some v → i = j := by
  rw [← map_snd_toList_eq_values, List.nodup_map_iff_inj_on (nodup_map_fst_toList.of_map _)]
  simp; grind

theorem invertible_iff : m.invertible ↔
    (∀ i j v : α, m[i]? = some v → m[j]? = some v → i = j) ∧ ∀ i j : α, m[i]? = some j → i ≠ j → j ∉ m := by
  simp only [invertible, ← nodup_values_iff, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall,
    mem_toList_iff_getElem?_eq_some, Bool.or_eq_true, Bool.not_eq_true', ← contains_iff_mem]
  grind

theorem nodup_values_of_invertible (h : m.invertible) : m.values.Nodup := nodup_values_iff.mpr (invertible_iff.mp h).1

theorem getElem?_filterId : m.filterId[i]? = some j ↔ m[i]? = some j ∧ i ≠ j := by
  simp [filterId, getElem?_filter]

theorem getElem?_swaps (h : m.invertible) :
    m.swaps[i]? = some j ↔ i ≠ j ∧ (m[i]? = some j ∨ m[j]? = some i) := by
  obtain ⟨h₁, h₂⟩ := invertible_iff.mp h
  have hi {i j : α} : (m.inverse (cmp' := cmp)).filterId[i]? = some j ↔ m[j]? = some i ∧ i ≠ j := by
    rw [getElem?_filterId, getElem?_inverse (nodup_values_of_invertible h)]
  simp only [swaps, h, if_true, getElem?_union, Option.or_eq_some_iff, getElem?_filterId, hi, Option.eq_none_iff_forall_ne_some,
    ne_eq]
  grind

theorem swaps_of_not_invertible (h : ¬m.invertible) : m.swaps = ∅ := by simp [swaps, h]

theorem bijectivePortRenaming_eq_iff (h : m.invertible) :
    m.bijectivePortRenaming i = j ↔ (i ≠ j ∧ (m[i]? = some j ∨ m[j]? = some i)) ∨
      (i = j ∧ ∀ k, i ≠ k → m[i]? ≠ some k ∧ m[k]? ≠ some i) := by
  have := @getElem?_swaps (h := h) (i := i)
  simp only [bijectivePortRenaming, rename, getD_eq_getD_getElem?]
  cases h' : m.swaps[i]? <;> grind [invertible_iff]

@[simp] theorem bijectivePortRenaming_empty : (∅ : ExtTreeMap α α cmp).bijectivePortRenaming = id := by
  have h : ∀ i j : α, (∅ : ExtTreeMap α α cmp).swaps[i]? ≠ some j := by
    by_cases h : (∅ : ExtTreeMap α α cmp).invertible
    · simp [getElem?_swaps h]
    · simp [swaps_of_not_invertible h]
  funext i; simp [bijectivePortRenaming, rename, getD_eq_getD_getElem?, Option.eq_none_iff_forall_ne_some.mpr (h i)]

theorem bijectivePortRenaming_involutive : Function.Involutive m.bijectivePortRenaming := by
  intro i
  by_cases h : m.invertible
  · have := (bijectivePortRenaming_eq_iff h (i := i)).mp rfl
    rw [bijectivePortRenaming_eq_iff h]
    grind [invertible_iff.mp h]
  · simp [bijectivePortRenaming, swaps_of_not_invertible h, rename]

theorem bijectivePortRenaming_bijective : Function.Bijective m.bijectivePortRenaming :=
  bijectivePortRenaming_involutive.bijective

theorem bijectivePortRenaming_injective : Function.Injective m.bijectivePortRenaming :=
  bijectivePortRenaming_bijective.injective

/-- An invertible renaming maps its keys to their values. -/
theorem bijectivePortRenaming_of_getElem? (h : m.invertible) (hi : m[i]? = some j) : m.bijectivePortRenaming i = j := by
  grind [bijectivePortRenaming_eq_iff, invertible_iff]

theorem mem_iff_of_keys_eq {β γ} {m : ExtTreeMap α β cmp} {m' : ExtTreeMap α γ cmp} (h : m.keys = m'.keys) {i : α} :
    i ∈ m ↔ i ∈ m' := by rw [← mem_keys, ← mem_keys, h]

/-- Names that do not occur in the renaming are not changed. -/
theorem bijectivePortRenaming_of_notMem (hk : i ∉ m.keys) (hv : i ∉ m.values) : m.bijectivePortRenaming i = i := by
  by_cases h : m.invertible
  · rw [mem_values_iff] at hv
    rw [mem_keys, mem_iff_isSome_getElem?] at hk
    rw [bijectivePortRenaming_eq_iff h]
    grind
  · simp [bijectivePortRenaming, swaps_of_not_invertible h, rename]

theorem mem_values_of_bijectivePortRenaming_mem (h : m.invertible) (hi : m.bijectivePortRenaming i ∈ m.keys) :
    i ∈ m.values := by
  have := (bijectivePortRenaming_eq_iff h (i := i)).mp rfl
  obtain ⟨h₁, h₂⟩ := invertible_iff.mp h
  rw [mem_keys] at hi
  rw [mem_values_iff]
  grind

/-- An invertible renaming of all keys replaces the keys by the values of the renaming. -/
theorem mem_mapKey_bijectivePortRenaming {β} {m' : ExtTreeMap α β cmp} (h : m.invertible) (hk : m.keys = m'.keys) :
    i ∈ m'.mapKey m.bijectivePortRenaming (cmp' := cmp) ↔ i ∈ m.values := by
  have hi : i = m.bijectivePortRenaming (m.bijectivePortRenaming i) := (bijectivePortRenaming_involutive i).symm
  rw [hi, ← contains_iff_mem, contains_mapKey bijectivePortRenaming_injective, contains_iff_mem, ← mem_iff_of_keys_eq hk, ← hi]
  refine ⟨fun h' => mem_values_of_bijectivePortRenaming_mem h (mem_keys.mpr h'), fun h' => ?_⟩
  obtain ⟨k, hk⟩ := mem_values_iff.mp h'
  rw [← bijectivePortRenaming_of_getElem? h hk, bijectivePortRenaming_involutive k]
  simp [mem_iff_isSome_getElem?, hk]

end Renaming

end Std.ExtTreeMap
