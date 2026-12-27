/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Wire

/-!
# Tables of wires for the kernel

A chip has more than 60000 connections.  `Table` says for each wire what drives it, and the kernel finds and changes an entry in few steps: a table is a
search tree (`Book`) with a page for each tile, and a page is one number with 32 digits for each of its 512 wires.

All functions compute their results at once (`now!`): the kernel would otherwise keep what is not computed yet as larger and larger terms.
`Table.Right` says that a table is right for a run of a circuit.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- Computes `m` first, so that the kernel does not compute it again for each use. -/
def now! {β : Type} (m : Nat) (f : Nat → β) : β :=
  match m with
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp] theorem now!_eq {β : Type} {m : Nat} {f : Nat → β} : now! m f = f m := by cases m <;> rfl

/-! ## Books -/

/-- A search tree with a page for each number. -/
inductive Book (α : Type) where
  | leaf
  | node (l : Book α) (key : Nat) (page : α) (r : Book α)
deriving Inhabited

namespace Book

variable {α β γ : Type}

def get : Book α → Nat → Option α
  | leaf, _ => none
  | node l n p r, q => match n.beq q with
    | true => some p
    | false => match n.ble q with
      | true => r.get q
      | false => l.get q

/-- Change the page `q`, if there is one. -/
def set (q : Nat) (p' : α) : Book α → Book α
  | leaf => leaf
  | node l n p r => match n.beq q with
    | true => node l n p' r
    | false => match n.ble q with
      | true => node l n p (r.set q p')
      | false => node (l.set q p') n p r

/-- The same, and then `k`: `f` gives the new page, and one more result, to what comes next.  Without a page, this result is `c`. -/
def put (q : Nat) (f : α → (α → γ → β) → β) (c : γ) : Book α → (Book α → γ → β) → β
  | leaf, k => k leaf c
  | node l n p r, k => match n.beq q with
    | true => f p fun p => k (node l n p r)
    | false => match n.ble q with
      | true => r.put q f c fun r => k (node l n p r)
      | false => l.put q f c fun l => k (node l n p r)

def all (f : α → Bool) : Book α → Bool
  | leaf => true
  | node l _ p r => match f p with
    | true => match l.all f with
      | true => r.all f
      | false => false
    | false => false

def toList : Book α → List α
  | leaf => []
  | node l _ p r => l.toList ++ p :: r.toList

/-- The same book, for numbers. -/
def same : Book Nat → Book Nat → Bool
  | leaf, leaf => true
  | node l n p r, node l' n' p' r' => match n.beq n' with
    | true => match p.beq p' with
      | true => match l.same l' with
        | true => r.same r'
        | false => false
      | false => false
    | false => false
  | _, _ => false

theorem same_eq {b b' : Book Nat} (h : b.same b' = true) : b = b' := by
  induction b generalizing b' with
  | leaf => cases b' <;> simp_all [same]
  | node l n p r hl hr => cases b' <;> simp only [same, Bool.false_eq_true] at h; split at h <;> (try split at h) <;> (try split at h) <;> grind [Nat.beq_eq]

theorem put_none {q : Nat} {f : α → (α → γ → β) → β} {c : γ} {b : Book α} (e : b.get q = none) (k : Book α → γ → β) : b.put q f c k = k b c := by
  induction b generalizing k with
  | leaf => rfl
  | node l n p r hl hr => unfold put; unfold get at e; split at e <;> (try split at e) <;> simp_all

theorem put_some {q : Nat} {f : α → (α → γ → β) → β} {c c' : γ} {b : Book α} {p p' : α} (e : b.get q = some p) (h : ∀ k, f p k = k p' c')
    (k : Book α → γ → β) : b.put q f c k = k (b.set q p') c' := by
  induction b generalizing k with
  | leaf => simp [get] at e
  | node l n p r hl hr => unfold put set; unfold get at e; split at e <;> (try split at e) <;> simp_all

theorem get_set {q n : Nat} {p : α} {b : Book α} {p' : α} (h : (b.set q p).get n = some p') : n = q ∧ p' = p ∨ b.get n = some p' := by
  induction b with
  | leaf => simp [get, set] at h
  | node l m p r hl hr => unfold set at h; split at h <;> (try split at h) <;> simp only [get] at h ⊢ <;> split at h <;> (try split at h) <;> grind [Nat.beq_eq, Nat.ble_eq]

theorem get_all {f : α → Bool} {b : Book α} (h : b.all f = true) {n : Nat} {p : α} (e : b.get n = some p) : f p = true := by
  induction b with
  | leaf => simp [get] at e
  | node l m q r hl hr => unfold all at h; unfold get at e; split at h <;> (try split at h) <;> split at e <;> (try split at e) <;> simp_all

theorem all_toList {f : α → Bool} {b : Book α} (h : b.all f = true) : ∀ p ∈ b.toList, f p = true := by
  induction b with
  | leaf => simp [toList]
  | node l m q r hl hr => unfold all at h; split at h <;> (try split at h) <;> grind [toList]

theorem get_mem {b : Book α} {n : Nat} {p : α} (e : b.get n = some p) : p ∈ b.toList := by
  induction b with
  | leaf => simp [get] at e
  | node l m q r hl hr => unfold get at e; split at e <;> (try split at e) <;> simp_all [toList]

end Book

/-! ## Pages -/

/-- What is written for wire `n` of the page: 0 if there is nothing.  The lowest 64 digits have no meaning: the kernel uses them to find a number again, so they
should be different for different pages. -/
def slot (p n : Nat) : Nat := (p >>> (32 * n + 64)) % 2 ^ 32

def fill (p n v : Nat) : Nat := (p ||| v <<< (32 * n + 64)) ^^^ v

theorem slot_bit {p n i : Nat} : (slot p n).testBit i = (decide (i < 32) && p.testBit (32 * n + 64 + i)) := by
  simp [slot, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, -Nat.reducePow]

theorem low_digits {v i : Nat} (h : v < 2 ^ 32) (hi : 32 ≤ i) : v.testBit i = false :=
  Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) hi))

theorem slot_fill {p n m v : Nat} (h : v < 2 ^ 32) (e : slot p n = 0) : slot (fill p n v) m = if m = n then v else slot p m := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e : ∀ i < 32, p.testBit (32 * n + 64 + i) = false := fun i hi => by
    have := @slot_bit p n i
    simp_all
  have f : (fill p n v).testBit (32 * m + 64 + i) =
      (p.testBit (32 * m + 64 + i) || (decide (32 * n + 64 ≤ 32 * m + 64 + i) && v.testBit (32 * m + 64 + i - (32 * n + 64)))) := by
    simp [fill, Nat.testBit_xor, Nat.testBit_or, Nat.testBit_shiftLeft, low_digits h (show 32 ≤ 32 * m + 64 + i by omega)]
  rw [slot_bit, f]
  by_cases hi : i < 32
  · by_cases q : m = n
    · simp [q, hi, e i hi]
    · by_cases hm : m < n
      · simp [q, slot_bit, show ¬ 32 * n + 64 ≤ 32 * m + 64 + i by omega]
      · simp [q, slot_bit, low_digits h (show 32 ≤ 32 * m + 64 + i - (32 * n + 64) by omega)]
  · split <;> simp [hi, slot_bit, low_digits h (show 32 ≤ i by omega)]

/-! ## Tables -/

abbrev Table := Book Nat

namespace Table

/-- What the number `v` in the place of `w` says. -/
def meaning (w : Wire) : Nat → Bit
  | 0 => .net w
  | 1 => .zero
  | 2 => .one
  | n + 3 => .net n

/-- The number for a wire or a constant. -/
def code : Bit → Nat
  | .one => 2
  | .net n => n + 3
  | _ => 1

/-- What the page `q` says is right. -/
def PageRight (env : NetEnv) (q p : Nat) : Prop := ∀ n < 512, ∀ t, evalBit env t (meaning (512 * q + n) (slot p n)) = env t (512 * q + n)

/-- **The table is right**: each wire has the value of what is written for it. -/
def Right (env : NetEnv) (T : Table) : Prop := ∀ q p, T.get q = some p → PageRight env q p

/-- Write the first entries of a list into the page `q`, as long as they are for this page.  An entry is kept only if the place is free. -/
def run {β : Type} (q p : Nat) (l : List (Wire × Nat)) (k : Nat → List (Wire × Nat) → β) : β :=
  match l with
  | [] => k p []
  | (w, v) :: l => match (w / 512).beq q with
    | true => now! (w % 512) fun n => match (slot p n).beq 0 && Nat.blt v (2 ^ 32) with
      | true => now! (fill p n v) fun p => run q p l k
      | false => run q p l k
    | false => k p ((w, v) :: l)

/-- Write all entries.  `fuel` is a bound for the number of changes of the page. -/
def add {β : Type} (T : Table) (fuel : Nat) (l : List (Wire × Nat)) (k : Table → β) : β :=
  match fuel with
  | 0 => k T
  | fuel + 1 => match l with
    | [] => k T
    | (w, v) :: l => now! (w / 512) fun q => T.put q (fun p k => run q p ((w, v) :: l) k) l fun T l => add T fuel l k

def read (T : Table) (w : Wire) : Nat :=
  match now! (w / 512) (Book.get T) with
  | none => 0
  | some p => slot p (w % 512)

variable {β : Type} {env : NetEnv} {T : Table}

theorem right_blank (h : T.all (·.beq 0) = true) : T.Right env := by
  intro q p e n _ t
  have := Book.get_all h e
  simp_all [slot, meaning]

theorem run_eq {q p : Nat} {l : List (Wire × Nat)} (h : PageRight env q p) (e : ∀ a ∈ l, ∀ t, evalBit env t (meaning a.1 a.2) = env t a.1) :
    ∃ p' l', PageRight env q p' ∧ (∀ a ∈ l', a ∈ l) ∧ ∀ (β : Type) (k : Nat → List (Wire × Nat) → β), run q p l k = k p' l' := by
  induction l generalizing p with
  | nil => exact ⟨p, [], h, by simp, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨w, v⟩ := a
    simp only [run, now!_eq]
    split
    · next hq =>
      split
      · next hs =>
        simp only [Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at hs hq
        have : PageRight env q (fill p (w % 512) v) := fun n hn t => by
          rw [slot_fill hs.2 hs.1]
          split
          · next r =>
            have : 512 * q + n = w := by rw [r, ← hq, Nat.div_add_mod]
            simpa [this] using e (w, v) (by simp) t
          · exact h n hn t
        obtain ⟨p', l', h', m, r⟩ := ih this fun a ha => e a (by simp [ha])
        exact ⟨p', l', h', fun a ha => by simp [m a ha], r⟩
      · obtain ⟨p', l', h', m, r⟩ := ih h fun a ha => e a (by simp [ha])
        exact ⟨p', l', h', fun a ha => by simp [m a ha], r⟩
    · exact ⟨p, _, h, fun _ h => h, fun _ _ => rfl⟩

/-- **Entries that are right keep the table right.** -/
theorem right_add (h : T.Right env) {fuel : Nat} {l : List (Wire × Nat)} (e : ∀ a ∈ l, ∀ t, evalBit env t (meaning a.1 a.2) = env t a.1) (k : Table → β) :
    ∃ T' : Table, T'.Right env ∧ T.add fuel l k = k T' := by
  induction fuel generalizing T l with
  | zero => exact ⟨T, h, rfl⟩
  | succ fuel ih =>
    cases l with
    | nil => exact ⟨T, h, rfl⟩
    | cons a l =>
      obtain ⟨w, v⟩ := a
      simp only [add, now!_eq]
      cases g : Book.get T (w / 512) with
      | none => simpa only [Book.put_none g] using ih h (l := l) fun a ha => e a (by simp [ha])
      | some p =>
        obtain ⟨p', l', h', m, r⟩ := run_eq (h _ _ g) e
        have : Right env (T.set (w / 512) p') := fun q p e => by
          rcases Book.get_set e with ⟨rfl, rfl⟩ | e
          · exact h'
          · exact h _ _ e
        rw [Book.put_some (f := fun p k => run (w / 512) p ((w, v) :: l) k) g (r β)]
        exact ih this fun a ha => e a (m a ha)

theorem add_eq (T : Table) (fuel : Nat) (l : List (Wire × Nat)) (k : Table → β) : ∃ T', T.add fuel l k = k T' := by
  have run_eq : ∀ q p l, ∃ p' l', ∀ k : Nat → List (Wire × Nat) → β, run q p l k = k p' l' := fun q p l => by
    induction l generalizing p with
    | nil => exact ⟨p, [], fun _ => rfl⟩
    | cons a l ih =>
      obtain ⟨w, v⟩ := a
      simp only [run, now!_eq]
      split
      · split <;> exact ih _
      · exact ⟨_, _, fun _ => rfl⟩
  induction fuel generalizing T l with
  | zero => exact ⟨T, rfl⟩
  | succ fuel ih =>
    cases l with
    | nil => exact ⟨T, rfl⟩
    | cons a l =>
      obtain ⟨w, v⟩ := a
      simp only [add, now!_eq]
      cases g : Book.get T (w / 512) with
      | none => simpa only [Book.put_none g] using ih T l
      | some p =>
        obtain ⟨p', l', r⟩ := run_eq (w / 512) p ((w, v) :: l)
        rw [Book.put_some (f := fun p k => run (w / 512) p ((w, v) :: l) k) g r]
        exact ih _ l'

theorem Right.read (h : T.Right env) (w : Wire) (t : Nat) : evalBit env t (meaning w (T.read w)) = env t w := by
  unfold Table.read
  rw [now!_eq]
  cases g : Book.get T (w / 512) with
  | none => rfl
  | some p => simpa only [Nat.div_add_mod] using h _ _ g (w % 512) (Nat.mod_lt _ (by omega)) t

/-! ### Routes -/

/-- One step back: what drives the wire, or the wire itself. -/
def back (T : Table) (w : Wire) : Bit := meaning w (T.read w)

/-- `2 ^ k` steps back.  Routes that have a part in common need it only once: the kernel computes the same term only once. -/
def look (T : Table) : Nat → Wire → Bit
  | 0, w => T.back w
  | k + 1, w => match T.look k w with
    | .net n => now! n (T.look k)
    | b => b

theorem Right.look (h : T.Right env) (k w t : Nat) : evalBit env t (T.look k w) = env t w := by
  induction k generalizing w with
  | zero => exact h.read w t
  | succ k ih =>
    have := ih w
    unfold Table.look
    split <;> simp_all

end Table

end Graphiti.Ecp5
