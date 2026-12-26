/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# JSON as text

A printer and a reader for the part of JSON that netlists use, both total, and `J.read_print`: the reader gets back what was
printed.  The reader looks at one character at a time, then at one token at a time, with a stack of the lists that are open.
(`Lean.Json.parse` cannot be used in a proof: it is `partial`.)
-/

namespace Graphiti.AtomicActions.Lowering.Text

inductive J where
  | str (s : String)
  | num (n : Nat)
  | arr (l : List J)
  | obj (l : List (String × J))

/-! ## From characters to tokens -/

inductive Tok where
  | str (s : List Char)
  | num (n : Nat)
  | sign (c : Char)
  deriving DecidableEq

def digits (n : Nat) : List Char :=
  if n < 10 then [.ofNat (48 + n)] else digits (n / 10) ++ [.ofNat (48 + n % 10)]

def escape : List Char → List Char
  | [] => []
  | c :: s => if c = '"' ∨ c = '\\' then '\\' :: c :: escape s else c :: escape s

def Tok.print : Tok → List Char
  | .str s => '"' :: escape s ++ ['"']
  | .num n => digits n
  | .sign c => [c]

/-- What the reader has seen of the current token. -/
inductive Seen where
  | none
  | num (n : Nat)
  | str (s : List Char)
  | escaped (s : List Char)
  deriving DecidableEq

def digit? (c : Char) : Option Nat := if 48 ≤ c.toNat ∧ c.toNat < 58 then some (c.toNat - 48) else .none

def start (c : Char) : List Tok × Seen :=
  if c = '"' then ([], .str []) else if c = ' ' ∨ c = '\n' then ([], .none) else
    match digit? c with
    | some d => ([], .num d)
    | .none => ([.sign c], .none)

def next : Seen → Char → List Tok × Seen
  | .none, c => start c
  | .num n, c => match digit? c with
    | some d => ([], .num (10 * n + d))
    | .none => let (l, s) := start c; (.num n :: l, s)
  | .str s, c => if c = '"' then ([.str s.reverse], .none) else if c = '\\' then ([], .escaped s) else ([], .str (c :: s))
  | .escaped s, c => ([], .str (c :: s))

def scan : Seen → List Char → List Tok
  | .num n, [] => [.num n]
  | _, [] => []
  | s, c :: l => let (t, s) := next s c; t ++ scan s l

/-- A sign of JSON. -/
def isSign (c : Char) : Bool := c ∈ ['{', '}', '[', ']', ':', ',']

theorem scan_digits (n : Nat) {l : List Char} : scan .none (digits n ++ l) = scan (.num n) l := by
  have d : ∀ k < 10, digit? (.ofNat (48 + k)) = some k ∧ start (.ofNat (48 + k)) = ([], .num k) := by decide
  induction n using digits.induct generalizing l with
  | case1 n h => rw [digits, ite_eq_left h]; simp [scan, next, d n h]
  | case2 n h ih => rw [digits, ite_eq_right h, List.append_assoc, ih]; simp [scan, next, d (n % 10) (Nat.mod_lt _ (by decide))]; grind

theorem scan_escape (s r l : List Char) : scan (.str r) (escape s ++ '"' :: l) = .str (r.reverse ++ s) :: scan .none l := by
  induction s generalizing r with
  | nil => simp [escape, scan, next]
  | cons c s ih => rw [escape]; split <;> simp_all [scan, next]

/-- Two numbers in a row need a sign between them. -/
def apart : List Tok → Bool
  | .num _ :: .num _ :: _ => false
  | .sign c :: l => isSign c && apart l
  | _ :: l => apart l
  | [] => true

theorem scan_print {l : List Tok} (h : apart l) : scan .none (l.flatMap Tok.print) = l := by
  have sign : ∀ c, isSign c → digit? c = .none ∧ start c = ([.sign c], .none) := by
    intro c h
    simp only [isSign, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  induction l with
  | nil => rfl
  | cons t l ih =>
    have ih := ih (by rcases l with _ | ⟨u, l⟩ <;> cases t <;> (try cases u) <;> simp_all [apart])
    cases t with
    | str s => simp [Tok.print, scan, next, start, scan_escape, ih]
    | sign c => simp [Tok.print, scan, next, sign c (by simp_all [apart]), ih]
    | num n =>
      rw [List.flatMap_cons, Tok.print, scan_digits]
      cases l with
      | nil => rfl
      | cons t l =>
        cases t with
        | num => simp [apart] at h
        | str s => simpa [Tok.print, scan, next, start, digit?] using ih
        | sign c => simpa [Tok.print, scan, next, sign c (by simp_all [apart])] using ih

/-! ## From tokens to JSON -/

namespace J

mutual
def toks : J → List Tok
  | str s => [.str s.toList]
  | num n => [.num n]
  | arr l => .sign '[' :: elems l ++ [.sign ']']
  | obj l => .sign '{' :: fields l ++ [.sign '}']
def elems : List J → List Tok
  | [] => []
  | j :: l => j.toks ++ match l with
    | [] => []
    | _ :: _ => .sign ',' :: elems l
def fields : List (String × J) → List Tok
  | [] => []
  | (k, j) :: l => .str k.toList :: .sign ':' :: j.toks ++ match l with
    | [] => []
    | _ :: _ => .sign ',' :: fields l
end

/-- An open list, or the result. -/
inductive Frame where
  | arr (l : List J)
  | arrNext (l : List J)
  | obj (l : List (String × J))
  | key (k : String) (l : List (String × J))
  | value (k : String) (l : List (String × J))
  | objNext (l : List (String × J))
  | done (j : J)
  | bad

/-- A value has been read. -/
def put (j : J) : List Frame → List Frame
  | [] => [.done j]
  | .arr l :: st => .arrNext (j :: l) :: st
  | .value k l :: st => .objNext ((k, j) :: l) :: st
  | _ => [.bad]

def step (st : List Frame) : Tok → List Frame
  | .num n => put (num n) st
  | .str s => match st with
    | .obj l :: st => .key (.ofList s) l :: st
    | st => put (str (.ofList s)) st
  | .sign c => if c = '[' then .arr [] :: st else if c = '{' then .obj [] :: st else
    match c, st with
    | ']', .arr l :: st | ']', .arrNext l :: st => put (arr l.reverse) st
    | '}', .obj l :: st | '}', .objNext l :: st => put (obj l.reverse) st
    | ',', .arrNext l :: st => .arr l :: st
    | ',', .objNext l :: st => .obj l :: st
    | ':', .key k l :: st => .value k l :: st
    | _, _ => [.bad]

def print (j : J) : List Char := j.toks.flatMap Tok.print

/-- The JSON value of a text, if it is one. -/
def read (s : List Char) : Option J :=
  match (scan .none s).foldl step [] with
  | [.done j] => some j
  | _ => none

mutual
theorem foldl_toks (j : J) {st : List Frame} (h : ∀ l st', st ≠ .obj l :: st') : j.toks.foldl step st = put j st := by
  match j with
  | str s => cases st with
    | nil => simp [toks, step]
    | cons f st => cases f <;> simp_all [toks, step]
  | num n => simp [toks, step]
  | arr l => simp [toks, step, List.foldl_append, foldl_elems l]; cases l <;> simp
  | obj l => simp [toks, step, List.foldl_append, foldl_fields l]; cases l <;> simp
theorem foldl_elems (l : List J) {a : List J} {st : List Frame} :
    (elems l).foldl step (.arr a :: st) = if l = [] then .arr a :: st else .arrNext (l.reverse ++ a) :: st := by
  match l with
  | [] => simp [elems]
  | [j] => simp [elems, foldl_toks j, put]
  | j :: k :: l => rw [elems]; simp [List.foldl_append, foldl_toks j, put, step, foldl_elems (k :: l)]
theorem foldl_fields (l : List (String × J)) {a : List (String × J)} {st : List Frame} :
    (fields l).foldl step (.obj a :: st) = if l = [] then .obj a :: st else .objNext (l.reverse ++ a) :: st := by
  match l with
  | [] => simp [fields]
  | [(k, j)] => simp [fields, step, foldl_toks j, put]
  | (k, j) :: k' :: l => rw [fields]; simp [List.foldl_append, foldl_toks j, put, step, foldl_fields (k' :: l)]
end

/-- A sign comes first. -/
def Sign : List Tok → Prop
  | .sign _ :: _ | [] => True
  | _ => False

mutual
theorem apart_toks (j : J) {l : List Tok} (s : Sign l) (h : apart l) : apart (j.toks ++ l) := by
  match j with
  | str s => simpa [toks, apart] using h
  | num n => rcases l with _ | ⟨_ | _ | _, _⟩ <;> simp_all [toks, apart, Sign]
  | arr k => simpa [toks, apart, isSign] using apart_elems k (l := .sign ']' :: l) trivial (by simpa [apart, isSign] using h)
  | obj k => simpa [toks, apart, isSign] using apart_fields k (l := .sign '}' :: l) trivial (by simpa [apart, isSign] using h)
theorem apart_elems (k : List J) {l : List Tok} (s : Sign l) (h : apart l) : apart (elems k ++ l) := by
  match k with
  | [] => simpa [elems] using h
  | [j] => simpa [elems] using apart_toks j s h
  | j :: j' :: k =>
    simpa [elems] using apart_toks j (l := .sign ',' :: (elems (j' :: k) ++ l)) trivial (by simpa [apart, isSign] using apart_elems (j' :: k) s h)
theorem apart_fields (k : List (String × J)) {l : List Tok} (s : Sign l) (h : apart l) : apart (fields k ++ l) := by
  match k with
  | [] => simpa [fields] using h
  | [(_, j)] => simpa [fields, apart, isSign] using apart_toks j s h
  | (_, j) :: j' :: k =>
    simpa [fields, apart, isSign] using apart_toks j (l := .sign ',' :: (fields (j' :: k) ++ l)) trivial
      (by simpa [apart, isSign] using apart_fields (j' :: k) s h)
end

/-- **The reader gets back what was printed.** -/
theorem read_print (j : J) : read j.print = some j := by
  have := apart_toks j (l := []) trivial rfl
  simp [read, print, scan_print (by simpa using this), foldl_toks j, put]

end J

end Graphiti.AtomicActions.Lowering.Text

#print axioms Graphiti.AtomicActions.Lowering.Text.J.read_print
