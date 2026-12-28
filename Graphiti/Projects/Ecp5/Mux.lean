/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Name

/-!
# Multiplexers, and how a text sets them

`settings` reads the connections that a text names.  A connection that the chip does not have is an error.  Each one is read alone: a chip has the same
few thousand connections again and again, and the kernel computes the same term only once.
-/

namespace Graphiti.Ecp5

abbrev Wire := Nat

/-- A multiplexer of the routing: exactly one of its inputs can drive its output. -/
structure Mux where
  name : Name
  sink : Wire
  /-- The wire reaches other tiles. -/
  out : Bool
  choices : List (Name × Wire)

/-- The wires of one side of a block memory. -/
structure Side where
  addr : List Wire
  data : List Wire
  out : List Wire
  /-- The side does something only when these have the values of the setting. -/
  select : List Wire
  clk : Wire
  enable : Wire
  write : Wire
  reset : Wire
  /-- The enable of the output register. -/
  load : Wire

/-- One of the columns that bring clocks to the rows: it serves the tiles up to `left` with one set of wires, and those up to `right` with
the other.  It gets the clocks from the place `up` in the upper half of the chip, and from `down` in the lower one. -/
structure Tap where
  left : Nat
  right : Nat
  column : Nat
  up : Nat × Nat
  down : Nat × Nat

structure Taps where
  /-- The last row of the upper half. -/
  half : Nat
  columns : List Tap

/-- The first entry of a number.  `Nat.beq` is what the kernel computes directly: with `=`, this would be several times slower. -/
def find {α : Type} : List (Nat × α) → Nat → Option α
  | [], _ => none
  | a :: l, n => match a.1.beq n with
    | true => some a.2
    | false => find l n

/-- The multiplexer with this name. -/
def named : List Mux → Name → Option Mux
  | [], _ => none
  | m :: ms, n => match m.name.beq n with
    | true => some m
    | false => named ms n

/-- What a connection of the text sets: the wire that is driven, and the one that drives it. -/
def setting (ms : List Mux) : Name × Name → Option (Wire × Wire)
  | (snk, src) => match named ms snk with
    | some m => (find m.choices src).map (m.sink, ·)
    | none => none

/-- All connections of the text.  One that the chip does not have is an error. -/
def settings (ms : List Mux) : List (Name × Name) → Option (List (Wire × Wire))
  | [] => some []
  | a :: l => match setting ms a, settings ms l with
    | some x, some r => some (x :: r)
    | _, _ => none

theorem named_mem {ms : List Mux} {n : Name} {m : Mux} (h : named ms n = some m) : m ∈ ms := by
  induction ms with
  | nil => simp [named] at h
  | cons b l ih => unfold named at h; split at h <;> grind

/-- What is read are multiplexers of the chip. -/
theorem settings_sinks {ms : List Mux} {as : List (Name × Name)} {r : List (Wire × Wire)} (h : settings ms as = some r) :
    ∀ x ∈ r, ∃ m ∈ ms, x.1 = m.sink := by
  induction as generalizing r with
  | nil => simp_all [settings]
  | cons a as ih =>
    unfold settings at h
    split at h <;> try simp at h
    next x r' e e' =>
      have := ih e'
      obtain ⟨snk, src⟩ := a
      simp only [setting] at e
      split at e <;> grind [named_mem, Option.map_eq_some_iff]

/-! ## Search trees

A tree finds the entry of a wire by the digits of its number, so a chip with many wires can be read in the kernel. -/

inductive Tree (α : Type) where
  | leaf
  | node (l : Tree α) (v : Option α) (r : Tree α)

namespace Tree

variable {α : Type}

def get : Tree α → Nat → Option α
  | leaf, _ => none
  | node l v r, n => match n.beq 0 with
    | true => v
    | false => match (n % 2).beq 0 with
      | true => l.get (n / 2)
      | false => r.get (n / 2)

/-- `k` is a bound for the number of digits. -/
def insert (k n : Nat) (a : α) (t : Tree α) : Tree α :=
  match k with
  | 0 => t
  | k + 1 =>
    let (l, v, r) := match t with
      | leaf => (leaf, none, leaf)
      | node l v r => (l, v, r)
    match n.beq 0 with
    | true => node l (some a) r
    | false => match (n % 2).beq 0 with
      | true => node (insert k (n / 2) a l) v r
      | false => node l v (insert k (n / 2) a r)

def build (k : Nat) : List (Nat × α) → Tree α
  | [] => leaf
  | a :: l => (build k l).insert k a.1 a.2

/-- The numbers of all wires have less than 26 digits. -/
def ofList (l : List (Nat × α)) : Tree α := build 26 l

theorem get_leaf {n : Nat} : (leaf : Tree α).get n = none := rfl

theorem get_insert {k n m : Nat} {a b : α} {t : Tree α} (h : (t.insert k n a).get m = some b) : m = n ∧ b = a ∨ t.get m = some b := by
  induction k generalizing n m t with
  | zero => simp_all [insert]
  | succ k ih =>
    have e : ∀ x : Nat, x.beq 0 = decide (x = 0) := fun x => by cases x <;> rfl
    unfold insert at h
    cases t <;> simp only [e] at h <;> split at h <;> (try split at h) <;> simp only [get, e] at h ⊢ <;> grind [get_leaf]

theorem get_build {k n : Nat} {l : List (Nat × α)} {a : α} (h : (build k l).get n = some a) : (n, a) ∈ l := by
  induction l with
  | nil => simp [build, get] at h
  | cons b l ih =>
    unfold build at h
    rcases get_insert h with h | h <;> grind

theorem get_ofList {n : Nat} {l : List (Nat × α)} {a : α} (h : (ofList l).get n = some a) : (n, a) ∈ l := get_build h

attribute [irreducible] ofList

theorem get_insert_some {k n m : Nat} {a : α} {t : Tree α} (h : (t.get m).isSome ∨ m = n) (hk : 2 * n + 1 < 2 ^ k) :
    ((t.insert k n a).get m).isSome := by
  induction k generalizing n m t with
  | zero => simp_all
  | succ k ih =>
    have e : ∀ x : Nat, x.beq 0 = decide (x = 0) := fun x => by cases x <;> rfl
    have : n = 0 ∨ 2 * (n / 2) + 1 < 2 ^ k := by cases k <;> grind
    unfold insert
    cases t <;> simp only [e, get] at h ⊢ <;> split <;> (try split) <;> simp only [get, e] <;> grind [get_leaf]

/-- A tree with all numbers of a list, if they are different and have less than `k` digits. -/
def distinct (k : Nat) : List Nat → Option (Tree Unit)
  | [] => some leaf
  | a :: l => match distinct k l with
    | none => none
    | some t => match (t.get a).isNone && Nat.blt (2 * a + 1) (2 ^ k) with
      | true => some (t.insert k a ())
      | false => none

theorem nodup_of_distinct {k : Nat} {l : List Nat} (h : (distinct k l).isSome) : l.Nodup := by
  suffices ∀ t, distinct k l = some t → l.Nodup ∧ ∀ a ∈ l, (t.get a).isSome by
    obtain ⟨t, e⟩ := Option.isSome_iff_exists.mp h
    refine (this t e).1
  clear h
  induction l with
  | nil => simp
  | cons a l ih =>
    intro t h
    unfold distinct at h
    split at h
    · simp at h
    · next t' e =>
      obtain ⟨n, i⟩ := ih t' e
      split at h
      · next b =>
        simp only [Bool.and_eq_true, Nat.blt_eq, Option.isNone_iff_eq_none, Option.some.injEq] at b h
        subst h
        have := @get_insert_some Unit k a
        grind
      · simp at h

end Tree

end Graphiti.Ecp5
