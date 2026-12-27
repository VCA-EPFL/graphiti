/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.Nat.Bitwise

/-!
# Two circuits that compute the same bits

All bits of two circuits are numbered together: these are the nodes.  `sweep` replaces nodes by equal ones, one after the other,
as programs for equivalence checking do ("SAT sweeping").  Each step has a reason that is small enough for a truth table: a few
leaves, and the gates between them and the two nodes.  The list of steps comes from a program that nobody has to trust.

Everything here is made for the kernel, which is slow, except on numbers.  So a truth table is a number, the gates of a circuit are
one number, and the replacements that were found are one number.  `slot` reads from such a number.  The definitions use `Nat.mul`
and not `*`, because the kernel then has less to unfold.
-/

namespace Graphiti.AtomicActions.Ecp5

/-! ## Numbers as arrays -/

/-- Entry `i` of an array with entries of `w` bits. -/
def slot (w A i : Nat) : Nat := (A.shiftRight (w.mul i)).mod ((2).pow w)

/-- `A` with the entry `x` at place `i`, where there was 0. -/
def add (w A i x : Nat) : Nat := A.lor (x.shiftLeft (w.mul i))

/-- `A` with the entry `x` at place `i`, whatever was there. -/
def put (w A i x : Nat) : Nat := A.xor (((slot w A i).xor x).shiftLeft (w.mul i))

theorem slot_eq {w A i : Nat} : slot w A i = A >>> (w * i) % 2 ^ w := rfl

theorem slot_lt {w A i : Nat} : slot w A i < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos _)

theorem slot_testBit {w A i j : Nat} : (slot w A i).testBit j = (decide (j < w) && A.testBit (w * i + j)) := by
  simp [slot_eq, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem slot_zero {w i : Nat} : slot w 0 i = 0 := by simp [slot_eq]

theorem slot_add {w A i x j : Nat} (hx : x < 2 ^ w) (h : slot w A i = 0) : slot w (add w A i x) j = if j = i then x else slot w A j := by
  have hA := fun k => congrArg (·.testBit k) h
  simp only [slot_testBit, Nat.zero_testBit] at hA
  refine Nat.eq_of_testBit_eq fun k => ?_
  have e : add w A i x = A ||| x <<< (w * i) := rfl
  by_cases hk : k < w
  · split
    · next e' =>
      subst e'
      simpa [slot_testBit, e, hk, Nat.testBit_or, Nat.testBit_shiftLeft] using by simp [show A.testBit (w * j + k) = false by simpa [hk] using hA k]
    · next ne =>
      have : (x <<< (w * i)).testBit (w * j + k) = false := by
        rw [Nat.testBit_shiftLeft]
        rcases Nat.lt_or_gt_of_ne ne with h | h
        · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
          simp [show ¬ w * i ≤ w * j + k by omega]
        · have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt h)
          simp only [Nat.succ_eq_add_one, Nat.mul_add, Nat.mul_one] at this
          rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
          simp
      simp [slot_testBit, e, hk, Nat.testBit_or, this]
  · split <;> simp [slot_testBit, hk, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))]

theorem slot_put {w A i x j : Nat} (hx : x < 2 ^ w) : slot w (put w A i x) j = if j = i then x else slot w A j := by
  let B := A ^^^ slot w A i <<< (w * i)
  have testB : ∀ j k, k < w → B.testBit (w * j + k) = if j = i then false else A.testBit (w * j + k) := by
    intro j k hk
    have := slot_add (w := w) (A := 0) (i := i) (j := j) (slot_lt (w := w) (A := A) (i := i)) slot_zero
    have := congrArg (·.testBit k) this
    simp only [slot_testBit, hk, decide_true, Bool.true_and, show Ecp5.add w 0 i (slot w A i) = 0 ||| slot w A i <<< (w * i) from rfl,
      Nat.zero_or] at this
    rw [Nat.testBit_xor, this]
    split
    · next e => simp [e, slot_testBit, hk]
    · simp [slot_zero]
  have free : slot w B i = 0 := by
    refine Nat.eq_of_testBit_eq fun k => ?_
    by_cases hk : k < w <;> simp [slot_testBit, hk, testB]
  have e : put w A i x = B ^^^ x <<< (w * i) := by
    rw [show put w A i x = A ^^^ (slot w A i ^^^ x) <<< (w * i) from rfl, Nat.shiftLeft_xor_distrib, ← Nat.xor_assoc]
  refine Nat.eq_of_testBit_eq fun k => ?_
  by_cases hk : k < w
  · have := congrArg (·.testBit k) (slot_add (w := w) (A := 0) (i := i) (j := j) hx slot_zero)
    simp only [slot_testBit, hk, decide_true, Bool.true_and, show Ecp5.add w 0 i x = 0 ||| x <<< (w * i) from rfl, Nat.zero_or] at this
    simp only [slot_testBit, hk, decide_true, Bool.true_and, e, Nat.testBit_xor, this, testB j k hk]
    split <;> simp [slot_zero, slot_testBit, hk]
  · split <;> simp [slot_testBit, hk, Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hk)))]

theorem slot_of_lt {w A i j : Nat} (h : A < 2 ^ (w * i)) (hj : i ≤ j) : slot w A j = 0 := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  have := Nat.mul_le_mul_left w hj
  simp [slot_testBit, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (show w * i ≤ w * j + k by omega)))]

theorem add_lt {w A i x : Nat} (hx : x < 2 ^ w) (h : A < 2 ^ (w * i)) : add w A i x < 2 ^ (w * (i + 1)) := by
  refine Nat.or_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left w (Nat.le_succ i)))) ?_
  rw [show x.shiftLeft (w.mul i) = x * 2 ^ (w * i) from Nat.shiftLeft_eq .., Nat.mul_add, Nat.mul_one, Nat.pow_add, Nat.mul_comm (2 ^ (w * i))]
  exact Nat.mul_lt_mul_of_pos_right hx (Nat.two_pow_pos _)

/-! ## Gates -/

/-- The values of all nodes in one cycle. -/
abbrev Val := Nat → Bool

/-- A gate is a number: 16 bits for its table, four inputs with 20 bits each, and a one. -/
def input (c j : Nat) : Nat := (c.shiftRight ((16).add ((20).mul j))).mod 1048576

/-- The value of the gate `c`.  The first input is the lowest digit of the row. -/
def gate (v : Val) (c : Nat) : Bool :=
  (c % 65536).testBit ((v (input c 0)).toNat + 2 * (v (input c 1)).toNat + 4 * (v (input c 2)).toNat + 8 * (v (input c 3)).toNat)

/-- A node, or its negation: `2 * node`, or one more. -/
abbrev Lit := Nat

def lit (v : Val) (l : Lit) : Bool := v (l / 2) ^^ (l % 2).beq 1

/-! ## Tables of `2 ^ k` rows as numbers

`full` has ones in all rows.  An input can be missing: it then only matters if the table looks at it. -/

/-- The table of a gate with one input, from that of the input. -/
def table1 (full f : Nat) (a : Option Nat) : Option Nat :=
  bif f.beq 0 then some 0 else bif f.beq 3 then some full else
  match a with
  | none => none
  | some T => some (bif f.beq 2 then T else full.xor T)

/-- One input more: `w` is the first number that is too large for the table of the others. -/
def branch (f w : Nat) (a : Option Nat) (g : Nat → Option Nat) : Option Nat :=
  bif (f.mod w).beq (f.div w) then g (f.mod w) else
  match a, g (f.mod w), g (f.div w) with
  | some T, some x, some y => some (x.xor (T.land (x.xor y)))
  | _, _, _ => none

def table (full f : Nat) (d c b a : Option Nat) : Option Nat :=
  branch f 256 d fun f => branch f 16 c fun f => branch f 4 b fun f => table1 full f a

/-- `a` has the value `x` in row `i`, if it is there. -/
abbrev Shows (w i : Nat) (a : Option Nat) (x : Bool) : Prop := ∀ T, a = some T → T < 2 ^ w ∧ T.testBit i = x

theorem table1_shows {w i f : Nat} (hi : i < w) {a : Option Nat} {x : Bool} (h : Shows w i a x) (hf : f < 4) :
    Shows w i (table1 (2 ^ w - 1) f a) (f.testBit x.toNat) := by
  have one : (2 ^ w - 1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, hi]
  have pos := Nat.two_pow_pos w
  intro T hT
  unfold table1 at hT
  have bit : ∀ x : Bool, Nat.testBit 0 x.toNat = false ∧ Nat.testBit 1 x.toNat = !x ∧ Nat.testBit 2 x.toNat = x ∧
    Nat.testBit 3 x.toNat = true := by decide
  match f, hf with
  | 0, _ | 3, _ =>
    simp only [bit, Nat.beq, Bool.cond_true, Bool.cond_false, Option.some.injEq] at hT ⊢
    subst hT
    exact ⟨by omega, by simp [one]⟩
  | 1, _ | 2, _ =>
    cases a with
    | none => simp [Nat.beq] at hT
    | some A =>
      obtain ⟨lt, rfl⟩ := h A rfl
      have := Nat.xor_lt_two_pow (show 2 ^ w - 1 < 2 ^ w by omega) lt
      simp only [bit, Nat.beq, Bool.cond_true, Bool.cond_false, Option.some.injEq] at hT ⊢
      subst hT
      have flip : ((2 ^ w - 1) ^^^ A).testBit i = !A.testBit i := by rw [Nat.testBit_xor, one, Bool.true_xor]
      first
      | exact ⟨lt, rfl⟩
      | exact ⟨this, flip⟩

theorem branch_shows {w i m f r : Nat} {a : Option Nat} {x : Bool} (h : Shows w i a x) {g : Nat → Option Nat} (hr : r < 2 ^ m)
    (hg : ∀ f, f < 2 ^ 2 ^ m → Shows w i (g f) (f.testBit r)) (hf : f < 2 ^ 2 ^ (m + 1)) :
    Shows w i (branch f (2 ^ 2 ^ m) a g) (f.testBit (r + 2 ^ m * x.toNat)) := by
  have lo := hg (f % 2 ^ 2 ^ m) (Nat.mod_lt _ (Nat.two_pow_pos _))
  have hi := hg (f / 2 ^ 2 ^ m) (Nat.div_lt_of_lt_mul (by rwa [← Nat.pow_add, ← Nat.mul_two, ← Nat.pow_succ]))
  rw [Nat.testBit_mod_two_pow, decide_eq_true hr, Bool.true_and] at lo
  rw [Nat.testBit_div_two_pow] at hi
  intro T hT
  unfold branch at hT
  rw [show f.mod (2 ^ 2 ^ m) = f % 2 ^ 2 ^ m from rfl, show f.div (2 ^ 2 ^ m) = f / 2 ^ 2 ^ m from rfl] at hT
  cases e : (f % 2 ^ 2 ^ m).beq (f / 2 ^ 2 ^ m) with
  | true =>
    rw [e, Bool.cond_true] at hT
    have l := lo T hT
    rw [Nat.eq_of_beq_eq_true e] at hT
    have h := hi T hT
    cases x <;> simp_all
  | false =>
    rw [e, Bool.cond_false] at hT
    split at hT
    · next A X Y hX hY =>
      obtain ⟨ltA, rfl⟩ := h A rfl
      obtain ⟨ltX, bX⟩ := lo X hX
      obtain ⟨ltY, bY⟩ := hi Y hY
      simp only [Option.some.injEq] at hT
      subst hT
      refine ⟨Nat.xor_lt_two_pow ltX (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow ltX ltY)), ?_⟩
      rw [show X.xor (A.land (X.xor Y)) = X ^^^ (A &&& (X ^^^ Y)) from rfl, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_xor, bX, bY]
      cases A.testBit i <;> simp
    · simp at hT

theorem table_shows {w i f : Nat} (hi : i < w) {a b c d : Option Nat} {x y z u : Bool} (ha : Shows w i a x) (hb : Shows w i b y)
    (hc : Shows w i c z) (hd : Shows w i d u) (hf : f < 65536) :
    Shows w i (table (2 ^ w - 1) f d c b a) (f.testBit (x.toNat + 2 * y.toNat + 4 * z.toNat + 8 * u.toNat)) := by
  have hx := x.toNat_le
  have hy := y.toNat_le
  have hz := z.toNat_le
  refine branch_shows (m := 3) hd (by omega) (fun f hf => ?_) hf
  refine branch_shows (m := 2) hc (by omega) (fun f hf => ?_) hf
  refine branch_shows (m := 1) hb (by omega) (fun f hf => ?_) hf
  exact table1_shows hi ha hf

/-! ## One window -/

/-- The replacement of node `n`: entry 0 says that there is none. -/
def rep (R n : Nat) : Lit := (fun c => bif c.beq 0 then (2).mul n else c.pred) (slot 24 R n)

/-- The next gate of a window: its node, and where in the window its inputs are. -/
structure Ins where
  (n a b c d : Nat)

/-- The table of node `x`, which is at place `s` of the window, perhaps negated.  `M` has the nodes of the window, `E` their tables. -/
def fetch (w full R M E x s : Nat) : Option Nat :=
  (fun l => bif (slot 20 M s).beq (l.div 2) then
    some (bif (l.mod 2).beq 1 then full.xor (slot w E s) else slot w E s) else none) (rep R x)

/-- Add some gates to a window that has `m` nodes, then go on with `k`. -/
def window (G R w full : Nat) (k : (M E : Nat) → Bool) : List Ins → (m M E : Nat) → Bool
  | [], _, M, E => k M E
  | i :: l, m, M, E =>
    (fun c => match table full (c.mod 65536) (fetch w full R M E (input c 3) i.d) (fetch w full R M E (input c 2) i.c)
        (fetch w full R M E (input c 1) i.b) (fetch w full R M E (input c 0) i.a) with
      | none => false
      | some T => bif (i.n.ble 1048575).and (c.beq 0).not then window G R w full k l m.succ (add 20 M m i.n) (add w E m T) else false)
      (slot 104 G i.n)

/-- `G` has the gates of `v`.  Entry 0 says that nothing is known. -/
def Gates (v : Val) (G : Nat) : Prop := ∀ n, slot 104 G n ≠ 0 → v n = gate v (slot 104 G n)

/-- The replacements in `R` are right. -/
def Reps (v : Val) (R : Nat) : Prop := ∀ n, v n = lit v (rep R n)

/-- Row `i` of the tables has the values of the nodes. -/
structure Window (v : Val) (w i m M E : Nat) : Prop where
  names : M < 2 ^ (20 * m)
  tables : E < 2 ^ (w * m)
  shows : ∀ j, (slot w E j).testBit i = v (slot 20 M j)

section

variable {v : Val} {w i : Nat} (hi : i < w)

include hi in
theorem fetch_shows {R m M E x s : Nat} (hR : Reps v R) (h : Window v w i m M E) : Shows w i (fetch w (2 ^ w - 1) R M E x s) (v x) := by
  intro T hT
  have pos := Nat.two_pow_pos w
  have lt := slot_lt (w := w) (A := E) (i := s)
  have := Nat.xor_lt_two_pow (show 2 ^ w - 1 < 2 ^ w by omega) lt
  have one : (2 ^ w - 1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, hi]
  rw [hR x, lit]
  simp only [fetch, cond_eq_ite, Nat.beq_eq] at hT ⊢
  split at hT
  · next e =>
    rw [show rep R x / 2 = (rep R x).div 2 from rfl, ← e, ← h.shows]
    simp only [Option.some.injEq, show (rep R x).mod 2 = rep R x % 2 from rfl] at hT
    split at hT
    · next e =>
      subst hT
      exact ⟨this, by rw [show ∀ a b : Nat, a.xor b = a ^^^ b from fun _ _ => rfl, Nat.testBit_xor, one, e]; simp⟩
    · next e =>
      subst hT
      exact ⟨lt, by simp [show (rep R x % 2).beq 1 = false from Bool.eq_false_iff.mpr (by simpa [Nat.beq_eq] using e)]⟩
  · simp at hT

include hi in
theorem window_shows {G R : Nat} (hG : Gates v G) (hR : Reps v R) {k : Nat → Nat → Bool} {l : List Ins} {m M E : Nat}
    (h : Window v w i m M E) (e : window G R w (2 ^ w - 1) k l m M E = true) : ∃ m M E, Window v w i m M E ∧ k M E = true := by
  induction l generalizing m M E with
  | nil => exact ⟨m, M, E, h, e⟩
  | cons a l ih =>
    simp only [window] at e
    split at e
    · simp at e
    · next T hT =>
      simp only [cond_eq_ite, Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq] at e
      split at e
      · next ok =>
        obtain ⟨small, ne⟩ := ok
        have small : a.n < 2 ^ 20 := by omega
        obtain ⟨lt, val⟩ := table_shows hi (fetch_shows hi hR h) (fetch_shows hi hR h) (fetch_shows hi hR h) (fetch_shows hi hR h)
          (Nat.mod_lt _ (by decide)) T hT
        refine ih ⟨add_lt small h.names, add_lt lt h.tables, fun j => ?_⟩ e
        rw [slot_add small (slot_of_lt h.names (Nat.le_refl _)), slot_add lt (slot_of_lt h.tables (Nat.le_refl _))]
        split
        · rw [val, hG a.n (Nat.ne_of_beq_eq_false ne)]
          rfl
        · exact h.shows j
      · simp at e

end

/-! ## Leaves -/

/-- The table of leaf `i` of `k`: ones in the rows that have a one at place `i`. -/
def leaf (i : Nat) : (k : Nat) → Nat
  | 0 => 0
  | k + 1 => if i = k then (2 ^ 2 ^ k - 1) <<< 2 ^ k else leaf i k ||| leaf i k <<< 2 ^ k

/-- The table of 0, and those of the first `i` leaves of `k`. -/
def leaves (k : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => add (2 ^ k) (leaves k i) (i + 1) (leaf i k)

theorem leaf_lt {i k : Nat} : leaf i k < 2 ^ 2 ^ k := by
  induction k with
  | zero => simp [leaf]
  | succ k ih =>
    have e : 2 ^ 2 ^ (k + 1) = 2 ^ 2 ^ k * 2 ^ 2 ^ k := by rw [← Nat.pow_add, Nat.pow_succ, Nat.mul_two]
    simp only [leaf]
    split
    · rw [Nat.shiftLeft_eq, e]
      exact Nat.mul_lt_mul_of_pos_right (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.two_pow_pos _)
    · have := Nat.two_pow_pos (2 ^ k)
      refine Nat.or_lt_two_pow (ih.trans_le (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) (by omega)))) ?_
      rw [Nat.shiftLeft_eq, e]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

theorem leaf_testBit {i k r : Nat} (hi : i < k) (hr : r < 2 ^ k) : (leaf i k).testBit r = r.testBit i := by
  induction k generalizing r with
  | zero => omega
  | succ k ih =>
    simp only [leaf]
    have top : r.testBit k = decide (2 ^ k ≤ r) := by
      by_cases h : 2 ^ k ≤ r
      · simp [h, Nat.testBit_eq_decide_div_mod_eq, show r / 2 ^ k = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
      · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_not_le h)]
    split
    · next e =>
      subst e
      rw [top]
      by_cases h : 2 ^ i ≤ r <;> simp [Nat.testBit_shiftLeft, h, Nat.testBit_two_pow_sub_one]
      omega
    · by_cases h : 2 ^ k ≤ r
      · have := ih (r := r - 2 ^ k) (by omega) (by omega)
        have low : (leaf i k).testBit r = false := Nat.testBit_lt_two_pow (leaf_lt.trans_le (Nat.pow_le_pow_right (by decide) h))
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, low, h, decide_true, Bool.true_and, Bool.false_or, this]
        conv_rhs => rw [← Nat.sub_add_cancel h, Nat.add_comm, Nat.testBit_two_pow_add_gt (by omega)]
      · simp [Nat.testBit_shiftLeft, h, ih (by omega) (Nat.lt_of_not_le h)]

theorem leaves_spec {k i : Nat} (hi : i ≤ k) : leaves k i < 2 ^ (2 ^ k * (i + 1)) ∧ ∀ r < 2 ^ k, ∀ j,
    (slot (2 ^ k) (leaves k i) j).testBit r = (decide (0 < j ∧ j ≤ i) && r.testBit (j - 1)) := by
  induction i with
  | zero => exact ⟨Nat.two_pow_pos _, fun r _ j => by simp [leaves, slot_zero]; omega⟩
  | succ i ih =>
    obtain ⟨lt, val⟩ := ih (by omega)
    refine ⟨add_lt leaf_lt lt, fun r hr j => ?_⟩
    rw [leaves, slot_add leaf_lt (slot_of_lt lt (Nat.le_refl _))]
    split
    · next e => subst e; simp [leaf_testBit (show i < k by omega) hr]
    · next ne => rw [val r hr j]; congr 2; simp; omega

/-- The row where the leaves have their values: they are the nodes `1` to `k` of `M`. -/
def leafRow (v : Val) (M : Nat) : (k : Nat) → Nat
  | 0 => 0
  | k + 1 => leafRow v M k + 2 ^ k * (v (slot 20 M (k + 1))).toNat

theorem leafRow_spec {v : Val} {M k : Nat} : leafRow v M k < 2 ^ k ∧ ∀ j < k, (leafRow v M k).testBit j = v (slot 20 M (j + 1)) := by
  induction k with
  | zero => simp [leafRow]
  | succ k ih =>
    obtain ⟨lt, val⟩ := ih
    refine ⟨?_, fun j hj => ?_⟩
    · cases h : v (slot 20 M (k + 1)) <;> simp [leafRow, h, Nat.pow_succ] <;> omega
    · rw [leafRow, Nat.add_comm, Nat.mul_comm]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
      · cases v (slot 20 M (k + 1)) <;> simp [val j h, Nat.testBit_two_pow_add_gt h]
      · cases v (slot 20 M (j + 1)) <;> simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow lt]

/-! ## Steps -/

/-- Node `n` is `l`.  `leaves` has the nodes of the `k` leaves, from place 1, and `gates` are the gates above them.  `q` says where `n` is,
and `p` where the node of `l` is; other nodes with the same replacement do as well. -/
structure Step where
  (n l k leaves : Nat)
  gates : List Ins
  (p q : Nat)

/-- `leaves k k` for all `k` that are used often. -/
def leafTables : List Nat := (List.range 13).map fun k => leaves k k

/-- The tables at `q` and `p` are equal, or one is the negation of the other, whichever makes `l` right for `q`. -/
def same (w full R l p q M E : Nat) : Bool :=
  (fun k => ((k.blt 2).and (l.blt 16777215)).and ((slot w E q).beq (bif k.beq 1 then full.xor (slot w E p) else slot w E p)))
    (((rep R (l.div 2)).xor (l.mod 2)).xor (rep R (slot 20 M p)))

/-- The steps, one after the other.  `L` is `leafTables`. -/
def sweep (L : List Nat) (G : Nat) : List Step → Nat → Option Nat
  | [], R => some R
  | s :: l, R => (fun E w => (fun full =>
        bif ((s.leaves.mod 1048576).beq 0).and (((s.leaves.shiftRight ((20).mul s.k.succ)).beq 0).and
          (window G R w full (fun M E => ((rep R (slot 20 M s.q)).beq (rep R s.n)).and (same w full R s.l s.p s.q M E)) s.gates s.k.succ s.leaves E))
        then sweep L G l (put 24 R s.n s.l.succ) else none) (((2).pow w).pred)) (L[s.k]?.getD (leaves s.k s.k)) ((2).pow s.k)

theorem lit_two_mul {v : Val} {n : Nat} : lit v (2 * n) = v n := by simp [lit, show Nat.beq 0 1 = false from rfl]

theorem Reps.add {v : Val} {R n l : Nat} (h : Reps v R) (hn : slot 24 R n = 0) (hl : l < 2 ^ 24 - 1) (e : v n = lit v l) :
    Reps v (add 24 R n l.succ) := by
  intro m
  have := h m
  unfold rep at this ⊢
  rw [slot_add (show l.succ < 2 ^ 24 by omega) hn]
  split
  · next e' => subst e'; simpa using e
  · exact this

theorem lit_xor {v : Val} {l b : Nat} (hb : b < 2) : lit v (l.xor b) = (lit v l ^^ b.beq 1) := by
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · simp [show Nat.beq 0 1 = false from rfl]
  · have half : l.xor 1 / 2 = l / 2 := by
      have := Nat.xor_div_two_pow (a := l) (b := 1) (n := 1)
      simpa using this
    have low : l.xor 1 % 2 = (l % 2 + 1) % 2 := by
      have := Nat.xor_mod_two_eq (m := l) (n := 1)
      rw [show l.xor 1 = l ^^^ 1 from rfl, this]
      omega
    rw [lit, lit, half, low]
    obtain h | h : l % 2 = 0 ∨ l % 2 = 1 := by omega
    all_goals simp [h, show Nat.beq 0 1 = false from rfl, show Nat.beq 1 1 = true from rfl]

theorem Reps.put {v : Val} {R n l : Nat} (h : Reps v R) (hl : l < 2 ^ 24 - 1) (e : v n = lit v l) : Reps v (put 24 R n l.succ) := by
  intro m
  have := h m
  unfold rep at this ⊢
  rw [slot_put (show l.succ < 2 ^ 24 by omega)]
  split
  · next e' => subst e'; simpa using e
  · exact this

theorem step_ok {v : Val} {w i m M E R l p q n : Nat} (hi : i < w) (hR : Reps v R) (h : Window v w i m M E) (hn : rep R (slot 20 M q) = rep R n)
    (e : same w (2 ^ w - 1) R l p q M E = true) : v n = lit v l ∧ l < 2 ^ 24 - 1 := by
  have one : (2 ^ w - 1).testBit i = true := by simp [Nat.testBit_two_pow_sub_one, hi]
  simp only [same, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq] at e
  obtain ⟨⟨small, lt⟩, eq⟩ := e
  refine ⟨?_, lt⟩
  have back : ∀ a b : Nat, a = b.xor (a.xor b) := fun a b => by
    simp only [show ∀ a b : Nat, a.xor b = a ^^^ b from fun _ _ => rfl]
    rw [Nat.xor_comm a, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  have own : lit v l = lit v ((rep R (l.div 2)).xor (l.mod 2)) := by rw [lit_xor (show l.mod 2 < 2 from Nat.mod_lt _ (by decide)), ← hR]; rfl
  rw [own, back (Nat.xor _ _) (rep R (slot 20 M p)), lit_xor small, ← hR, ← h.shows, hR n, ← hn, ← hR, ← h.shows, eq]
  cases (((rep R (l.div 2)).xor (l.mod 2)).xor (rep R (slot 20 M p))).beq 1 <;> simp [Nat.testBit_xor, one]

/-- **What a sweep finds is true.** -/
theorem sweep_ok {v : Val} (h0 : v 0 = false) {G : Nat} (hG : Gates v G) {l : List Step} {R R' : Nat} (hR : Reps v R)
    (e : sweep leafTables G l R = some R') : Reps v R' := by
  induction l generalizing R with
  | nil => simp_all [sweep]
  | cons s l ih =>
    simp only [sweep] at e
    have hE : leafTables[s.k]?.getD (leaves s.k s.k) = leaves s.k s.k := by
      by_cases h : s.k < 13 <;> simp [leafTables, h]
    rw [hE] at e
    simp only [cond_eq_ite, Bool.and_eq_true, Nat.beq_eq, show (((2).pow ((2).pow s.k)).pred) = 2 ^ 2 ^ s.k - 1 from rfl,
      show (2).pow s.k = 2 ^ s.k from rfl] at e
    split at e
    · next ok =>
      obtain ⟨zero, small, win⟩ := ok
      obtain ⟨lt, row⟩ := leafRow_spec (v := v) (M := s.leaves) (k := s.k)
      obtain ⟨ltE, val⟩ := leaves_spec (Nat.le_refl s.k)
      have ltM : s.leaves < 2 ^ (20 * (s.k + 1)) := by
        have small : s.leaves >>> (20 * (s.k + 1)) = 0 := small
        rwa [Nat.shiftRight_eq_div_pow, Nat.div_eq_zero_iff_lt (Nat.two_pow_pos _)] at small
      have start : Window v (2 ^ s.k) (leafRow v s.leaves s.k) (s.k + 1) s.leaves (leaves s.k s.k) := by
        refine ⟨ltM, ltE, fun j => ?_⟩
        rw [val _ lt]
        rcases j with _ | j
        · rw [show slot 20 s.leaves 0 = s.leaves.mod 1048576 by simp [slot_eq]; rfl, zero, h0]
          simp
        · by_cases hj : j < s.k
          · simp [row j hj, show j + 1 ≤ s.k from hj]
          · simp [show ¬ j + 1 ≤ s.k from hj, slot_of_lt ltM (show s.k + 1 ≤ j + 1 by omega), h0]
      obtain ⟨m, M, E, h, k⟩ := window_shows lt hG hR start win
      simp only [Bool.and_eq_true, Nat.beq_eq] at k
      obtain ⟨eq, small⟩ := step_ok lt hR h k.1 k.2
      exact ih (hR.put small eq) e
    · simp at e

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.sweep_ok
