/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Std.Data.HashMap
public import Mathlib.Data.List.Nodup

@[expose] public section

namespace Graphiti

/-! # Lists that can be changed without walking over them -/

section Represents

variable {α κ : Type _} {key : α → κ}

/-- The keys of the elements of `l` are all different, and `f` maps them to the elements. -/
def Represents (key : α → κ) (f : κ → Option α) (l : List α) : Prop :=
  (l.map key).Nodup ∧ ∀ k x, f k = some x ↔ x ∈ l ∧ key x = k

theorem Represents.perm {f : κ → Option α} {l l'} (h : Represents key f l) (hp : l.Perm l') : Represents key f l' :=
  ⟨(hp.map key).nodup_iff.mp h.1, by grind [Represents, hp.mem_iff]⟩

end Represents

/--
A list of elements with different keys.  Finding, removing and adding an element, and reversing the list, do not walk over
the list.

The list consists of `front`, starting from the end of the array, and `back`, so that it is reversed by exchanging the
arrays.  Every element has a number.  It is removed by removing it from `map`: an entry of the arrays only belongs to the
list if `map` contains its number.  The key of a removed element can therefore be used again.
-/
structure KeyedList {κ α : Type _} [BEq κ] [Hashable κ] (key : α → κ) where
  front : Array (Nat × α) := #[]
  back : Array (Nat × α) := #[]
  map : Std.HashMap κ (Nat × α) := ∅
  /-- The number of the next element. -/
  next : Nat := 0

/-! ### Trying the elements one after the other -/

/-- The first result of `f` for the last `n` elements.  In contrast to `Array.findSome?` it does not allocate. -/
@[specialize] def _root_.Array.findLast {α β} (a : Array α) (f : α → Option β) : Nat → Option β
  | 0 => none
  | n + 1 => match a[a.size - (n + 1)]?.bind f with
    | some y => some y
    | none => a.findLast f n

/-- The first result of `f` for the first `n` elements in reverse order. -/
@[specialize] def _root_.Array.findFirstRev {α β} (a : Array α) (f : α → Option β) : Nat → Option β
  | 0 => none
  | n + 1 => match a[n]?.bind f with
    | some y => some y
    | none => a.findFirstRev f n

theorem _root_.Array.findLast_eq {α β} {a : Array α} {f : α → Option β} {n} (h : n ≤ a.size) :
    a.findLast f n = (a.toList.drop (a.size - n)).findSome? f := by
  induction n with
  | zero => simp [Array.findLast, List.drop_eq_nil_of_le]
  | succ n ih =>
    rw [List.drop_eq_getElem_cons (by simp; omega), show a.size - (n + 1) + 1 = a.size - n by omega, List.findSome?_cons,
      ← ih (by omega), Array.findLast, Array.getElem?_eq_getElem (by omega)]
    simp; rfl

theorem _root_.Array.findFirstRev_eq {α β} {a : Array α} {f : α → Option β} {n} (h : n ≤ a.size) :
    a.findFirstRev f n = (a.toList.take n).reverse.findSome? f := by
  induction n with
  | zero => simp [Array.findFirstRev]
  | succ n ih =>
    rw [List.take_succ_eq_append_getElem (by simp; omega), List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.findSome?_cons, ← ih (by omega), Array.findFirstRev, Array.getElem?_eq_getElem (by omega)]
    simp; rfl

/-- The list `front.reverse ++ back` without the elements that are not `live`, followed by `list`. -/
structure Elements.Rep (α : Type _) where
  front : Array (Nat × α) := #[]
  back : Array (Nat × α) := #[]
  live : Nat × α → Bool := fun _ => true
  list : List α := []

namespace Elements.Rep

variable {α β : Type _}

def toList (r : Rep α) : List α := ((r.front.toList.reverse ++ r.back.toList).filter r.live).map (·.2) ++ r.list

@[specialize] def findSome? (r : Rep α) (p : α → Bool) (f : α → Option β) : Option β :=
  let f' x := if p x.2 && r.live x then f x.2 else none
  r.front.findFirstRev f' r.front.size <|> r.back.findLast f' r.back.size <|> r.list.findSome? fun x => if p x then f x else none

theorem findSome?_eq {r : Rep α} {p} {f : α → Option β} :
    r.findSome? p f = r.toList.findSome? fun x => if p x then f x else none := by
  have h (es : List (Nat × α)) : es.findSome? (fun x => if p x.2 && r.live x then f x.2 else none) =
      ((es.filter r.live).map (·.2)).findSome? fun x => if p x then f x else none := by
    induction es with
    | nil => rfl
    | cons x es ih => cases hl : r.live x <;> cases hp : p x.2 <;> simp_all [List.findSome?_cons]
  rw [toList, List.findSome?_append, ← h, List.findSome?_append]
  simp [findSome?, Array.findLast_eq, Array.findFirstRev_eq, List.take_of_length_le, Option.or_assoc]

end Elements.Rep

/--
The elements of a list, which may be stored as a `KeyedList`.  They are data and not a function, so that the loop of
`findSome?` can be specialized.  The type is a quotient, so that they only depend on the list.
-/
def Elements (α : Type _) := Quot fun r r' : Elements.Rep α => r.toList = r'.toList

namespace Elements

variable {α β : Type _}

def ofList (l : List α) : Elements α := Quot.mk _ { list := l }

/--
The first result of `f` for an element that satisfies `p`.  Elements that have been removed from the list are only tested
with `p`, which should be cheap.
-/
@[specialize] def findSome? (l : Elements α) (p : α → Bool) (f : α → Option β) : Option β :=
  Quot.lift (fun r => r.findSome? p f) (fun _ _ h => by simp only [Rep.findSome?_eq, h]) l

@[simp] theorem findSome?_ofList {l : List α} {p} {f : α → Option β} :
    (ofList l).findSome? p f = l.findSome? fun x => if p x then f x else none := by
  simpa [Rep.toList] using! Rep.findSome?_eq (r := { list := l })

end Elements

namespace KeyedList

variable {κ α : Type _} [BEq κ] [Hashable κ] {key : α → κ}

/-- The entry has not been removed. -/
def live (key : α → κ) (map : Std.HashMap κ (Nat × α)) (x : Nat × α) : Bool :=
  match map[key x.2]? with
  | some y => y.1 == x.1
  | none => false

/-- The elements of the list, together with those that have been removed. -/
def entries (l : KeyedList key) : List (Nat × α) := l.front.toList.reverse ++ l.back.toList

def toList (l : KeyedList key) : List α :=
  let add x l' := if live key l.map x then x.2 :: l' else l'
  l.front.foldl (fun l' x => add x l') (l.back.foldr add [])

def get? (l : KeyedList key) (k : κ) : Option α := (l.map[k]?).map (·.2)

/-- The elements for `Elements.findSome?`. -/
def elements (l : KeyedList key) : Elements α := Quot.mk _ { front := l.front, back := l.back, live := live key l.map }

def reverse (l : KeyedList key) : KeyedList key := { l with front := l.back, back := l.front }

/-- Add an element in front of the list. -/
def push (l : KeyedList key) (x : α) : KeyedList key :=
  { l with front := l.front.push (l.next, x), map := l.map.insert (key x) (l.next, x), next := l.next + 1 }

def erase (l : KeyedList key) (k : κ) : KeyedList key := { l with map := l.map.erase k }

/-- Drop the removed elements if they are more than a fifth of the entries, because `findSome?` tests them as well. -/
def compact (l : KeyedList key) : KeyedList key :=
  if 4 * (l.front.size + l.back.size) > 5 * l.map.size + 8 then
    { l with front := l.front.filter (live key l.map), back := l.back.filter (live key l.map) }
  else l

def ofList (l : List α) : KeyedList key := l.foldr (fun x l => l.push x) {}

/-- Remove the elements with the keys of `old`, and add the elements `new` in front, the last one first. -/
def replace (l : KeyedList key) (old new : List α) : KeyedList key :=
  (new.foldl push (old.foldl (fun l x => l.erase (key x)) l)).compact

/-! ## Correctness -/

theorem toList_eq {l : KeyedList key} : l.toList = (l.entries.filter (live key l.map)).map (·.2) := by
  have h₁ (es : List (Nat × α)) (acc : List α) :
      es.foldl (fun l' x => if live key l.map x then x.2 :: l' else l') acc =
        ((es.reverse.filter (live key l.map)).map (·.2)) ++ acc := by
    induction es generalizing acc <;> grind
  have h₂ (es : List (Nat × α)) :
      es.foldr (fun x l' => if live key l.map x then x.2 :: l' else l') [] = (es.filter (live key l.map)).map (·.2) := by
    induction es <;> grind
  simp [toList, entries, ← Array.foldl_toList, ← Array.foldr_toList, h₁, h₂]

theorem elements_eq {l : KeyedList key} : l.elements = .ofList l.toList :=
  Quot.sound (by simp [Elements.Rep.toList, toList_eq, entries])

/-- The numbers of the entries are different, and `map` only contains entries. -/
structure Valid (l : KeyedList key) : Prop where
  nodup : (l.entries.map (·.1)).Nodup
  lt x : x ∈ l.entries → x.1 < l.next
  map k x : l.map[k]? = some x → x ∈ l.entries ∧ key x.2 = k

@[simp] theorem entries_reverse {l : KeyedList key} : l.reverse.entries = l.entries.reverse := by
  simp [entries, reverse]

@[simp] theorem toList_reverse {l : KeyedList key} : l.reverse.toList = l.toList.reverse := by
  simp [toList_eq]; rfl

theorem Valid.reverse {l : KeyedList key} (h : l.Valid) : l.reverse.Valid :=
  ⟨by simpa using h.nodup, by simpa using! h.lt, by simpa using! h.map⟩

variable [LawfulBEq κ]

theorem Valid.live_iff {l : KeyedList key} (h : l.Valid) {x} (hx : x ∈ l.entries) :
    live key l.map x ↔ l.map[key x.2]? = some x := by
  have := h.map (key x.2)
  have := List.inj_on_of_nodup_map h.nodup
  grind [live]

theorem Valid.represents {l : KeyedList key} (h : l.Valid) : Represents key l.get? l.toList := by
  have hl {x} := h.live_iff (x := x)
  refine ⟨?_, fun k x => ?_⟩
  · rw [toList_eq, List.map_map]
    refine (List.Nodup.filter _ h.nodup.of_map).map_on fun x hx y hy hk => ?_
    grind
  · have := h.map k
    simp only [get?, toList_eq, Option.map_eq_some_iff, List.mem_map, List.mem_filter]
    grind

/-- A hash map with the keys of a list has as many entries as the list. -/
theorem _root_.Std.HashMap.size_eq_length {β} {m : Std.HashMap κ β} {l : List α} (hn : (l.map key).Nodup)
    (h : ∀ k, k ∈ m ↔ k ∈ l.map key) : m.size = l.length := by
  simpa using ((List.perm_ext_iff_of_nodup m.nodup_keys hn).mpr (by simpa using h)).length_eq

theorem Valid.size {l : KeyedList key} (h : l.Valid) : l.map.size = l.toList.length := by
  refine Std.HashMap.size_eq_length h.represents.1 fun k => ?_
  have := h.represents.2 k
  simp only [get?] at this
  rw [Std.HashMap.mem_iff_isSome_getElem?, ← Option.isSome_map (f := (·.2)), Option.isSome_iff_exists]
  simp [this]

theorem Valid.erase {l : KeyedList key} (h : l.Valid) (k) :
    (l.erase k).Valid ∧ (l.erase k).toList = l.toList.filter (key · != k) := by
  have hl : live key (l.erase k).map = fun x => key x.2 != k && live key l.map x := by
    funext x; grind [live, KeyedList.erase]
  refine ⟨⟨h.nodup, h.lt, fun k' x hx => h.map k' x (by grind [KeyedList.erase])⟩, ?_⟩
  simp [toList_eq, List.filter_map, hl, Function.comp_def]; rfl

theorem Valid.push {l : KeyedList key} (h : l.Valid) {x} (hx : key x ∉ l.toList.map key) :
    (l.push x).Valid ∧ (l.push x).toList = x :: l.toList := by
  have he : (l.push x).entries = (l.next, x) :: l.entries := by simp [entries, KeyedList.push]
  have hx : l.map[key x]? = none := by
    have := h.represents.2 (key x)
    simp only [get?] at this
    cases hm : l.map[key x]? <;> grind
  have hl : ∀ y ∈ l.entries, live key (l.push x).map y = live key l.map y := by
    intro y hy
    have := h.lt y hy
    grind [live, KeyedList.push]
  have hl' : live key (l.push x).map (l.next, x) := by simp [live, KeyedList.push]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have := h.nodup
    have := h.lt
    simp only [he, List.map_cons, List.nodup_cons]
    grind
  · intro y hy
    have := h.lt y
    grind [KeyedList.push]
  · intro k y hy
    have := h.map k y
    grind [KeyedList.push]
  · simp [toList_eq, he, hl', List.filter_congr hl]

theorem Valid.compact {l : KeyedList key} (h : l.Valid) : l.compact.Valid ∧ l.compact.toList = l.toList := by
  unfold KeyedList.compact
  split
  · generalize hl' : ({ l with front := l.front.filter _, back := _ } : KeyedList key) = l'
    have he : l'.entries = l.entries.filter (live key l.map) := by simp [← hl', entries]
    have hm : l'.map = l.map ∧ l'.next = l.next := by simp [← hl']
    refine ⟨⟨?_, ?_, fun k x hx => ?_⟩, by simp [toList_eq, he, hm]⟩
    · simpa [he] using h.nodup.sublist (List.filter_sublist.map _)
    · intro x hx
      have := h.lt x
      grind
    · rw [hm.1] at hx
      have hk := h.map k x hx
      have hl := (h.live_iff hk.1).mpr (hk.2 ▸ hx)
      simp [he, hk, hl]
  · exact ⟨h, rfl⟩

/-- `replace` keeps the elements whose key is not in `old`. -/
theorem Valid.replace {l : KeyedList key} {old new : List α} (h : l.Valid) (hn : (new.map key).Nodup)
    (hd : ∀ x ∈ new, key x ∉ (l.toList.filter fun x => !(old.map key).contains (key x)).map key) :
    (l.replace old new).Valid ∧
      (l.replace old new).toList = new.reverse ++ l.toList.filter fun x => !(old.map key).contains (key x) := by
  have he : ∀ (old : List α) (l : KeyedList key), l.Valid → (old.foldl (fun l x => l.erase (key x)) l).Valid ∧
      (old.foldl (fun l x => l.erase (key x)) l).toList = l.toList.filter fun x => !(old.map key).contains (key x) := by
    intro old
    induction old with
    | nil => simp
    | cons x old ih =>
      intro l hl
      have := ih _ (hl.erase (key x)).1
      simp only [List.foldl_cons, this, (hl.erase (key x)).2, List.filter_filter, true_and]
      exact List.filter_congr fun y _ => by grind
  have hp : ∀ (new : List α) (l : KeyedList key), l.Valid → (new.map key).Nodup → (∀ x ∈ new, key x ∉ l.toList.map key) →
      (new.foldl KeyedList.push l).Valid ∧ (new.foldl KeyedList.push l).toList = new.reverse ++ l.toList := by
    intro new
    induction new with
    | nil => simp
    | cons x new ih =>
      intro l hl hn hd
      have := hl.push (x := x) (by grind)
      have := ih _ this.1 (by grind) (by grind)
      grind
  have he := he old l h
  have hp := hp new _ he.1 hn (by grind)
  have := hp.1.compact
  grind [KeyedList.replace]

theorem get?_ofList {l : List α} {k} : (ofList l : KeyedList key).get? k = l.find? (key · == k) := by
  induction l <;> grind [ofList, get?, KeyedList.push]

theorem nodup_of_size_ofList {l : List α} (h : (ofList l : KeyedList key).map.size = l.length) : (l.map key).Nodup := by
  have hs : ∀ l : List α, (ofList l : KeyedList key).map.size ≤ l.length := by
    intro l; induction l <;> grind [ofList, KeyedList.push]
  have hm : ∀ (l : List α) k, k ∈ (ofList l : KeyedList key).map ↔ k ∈ l.map key := by
    intro l; induction l <;> grind [ofList, KeyedList.push]
  induction l with
  | nil => simp
  | cons x l ih => grind [ofList, KeyedList.push]

theorem Valid.ofList {l : List α} (h : (l.map key).Nodup) :
    (ofList l : KeyedList key).Valid ∧ (KeyedList.ofList l : KeyedList key).toList = l := by
  induction l with
  | nil => exact ⟨⟨by simp [KeyedList.ofList, entries], by simp [KeyedList.ofList, entries], by simp [KeyedList.ofList]⟩, rfl⟩
  | cons x l ih =>
    have ih := ih (by grind)
    have := ih.1.push (x := x) (by grind)
    grind [KeyedList.ofList]

end KeyedList

end Graphiti
