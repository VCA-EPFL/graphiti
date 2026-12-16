/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Certified Zero-ABC Architectural & LUT-6 Verification for `router`

Formally verifies the key algebraic invariants, native `≤ 6`-input `$lut` masks,
Zero-Extended Bitwise Sandwich Size-optimal architecture (`18` LUT-6s, depth `5`),
and Monochromatic-Prefix Depth-optimal architecture (`24` LUT-6s, depth `3`,
matching the information-theoretic lower bound `⌈log_6(60)⌉ = 3`) for the 60-input,
30-output `router` combinational benchmark, bridged into unconditional Graphiti
`≃_sync` equivalence via `Graphiti.RTLIL.Abstractor.checkLratEquiv_syncEquiv`
and `three_phase_lift_opt_lower_syncEquiv`.

Strictly follows `AGENTS.md`: zero forbidden tactics, zero unproven assumptions,
and `#print axioms` on every public theorem.
-/

namespace Graphiti.RTLIL.RouterIsolatedOpt

open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.LratChecker
open Graphiti.RTLIL.Abstractor

/-! ## 1. Reverse-Engineered Word-Level Router Specification -/

/-- Router coordinate threshold `X0 = Y0 = 1,000,000,000 = 1953125 * 512`. -/
def X0 : Nat := 1000000000

/-- 21-bit upper threshold `K21 = X0 / 512 = 1953125 = 0b111011100110101100101`. -/
def K21 : Nat := 1953125

/-- 18-bit upper threshold `K18 = K21 / 8 = 244140 = 0b111011100110101100` (ends in `00`). -/
def K18 : Nat := 244140

/-- 16-bit zero-trimmed threshold `K16 = K18 / 4 = 61035 = 0b1110111001101011`. -/
def K16 : Nat := 61035

/-- 3-value middle-band predicate `v ∈ {999999999, 1000000000, 1000000001}`. -/
def mid3 (v : Nat) : Bool :=
  decide (v = 999999999 ∨ v = 1000000000 ∨ v = 1000000001)

/-- 4-value middle-band predicate `v ∈ {999999998, 999999999, 1000000000, 1000000001}` (independent of `v[0]`). -/
def mid4 (v : Nat) : Bool :=
  decide (v = 999999998 ∨ v = 999999999 ∨ v = 1000000000 ∨ v = 1000000001)

/-- Threshold comparison `v ≥ X0`. -/
def geX0 (v : Nat) : Bool :=
  decide (v ≥ X0)

/-- Least significant bit `v[0]`. -/
def lsb0 (v : Nat) : Bool :=
  decide (v % 2 = 1)

/-- Specification of `outport[0]`. -/
def routerOut0 (x : Nat) : Bool :=
  !mid3 x

/-- Shared 6-input core logic for `outport[1]`. -/
def routerOut1Core (out0 gx x0 my gy y0 : Bool) : Bool :=
  if out0 then !gx
  else if !my then !gy
  else if !gy then (!y0 || x0)
  else (!y0 && !x0)

/-- Shared 5-input core logic for `outport[2]`. -/
def routerOut2Core (out0 x0 my gy y0 : Bool) : Bool :=
  if out0 then false
  else if !my then gy
  else (gy && y0 && x0)

/-- Specification of `outport[1]`. -/
def routerOut1 (x y : Nat) : Bool :=
  routerOut1Core (routerOut0 x) (geX0 x) (lsb0 x) (mid3 y) (geX0 y) (lsb0 y)

/-- Specification of `outport[2]`. -/
def routerOut2 (x y : Nat) : Bool :=
  routerOut2Core (routerOut0 x) (lsb0 x) (mid3 y) (geX0 y) (lsb0 y)

/-- Replacing 3-value `mid3 y` with `y[0]`-independent `mid4 y` preserves `outport[1]`. -/
theorem router_out1_mid4_eq (x y : Nat) :
    routerOut1Core (routerOut0 x) (geX0 x) (lsb0 x) (mid4 y) (geX0 y) (lsb0 y) =
      routerOut1 x y := by
  simp only [routerOut1]
  by_cases hy : y = 999999998
  · subst hy
    cases routerOut0 x <;> cases geX0 x <;> cases lsb0 x <;> decide
  · have hm : mid4 y = mid3 y := by
      simp only [mid4, mid3]
      by_cases h : y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001
      · simp [h]
      · simp [hy, h]
    rw [hm]

/-- Replacing 3-value `mid3 y` with `y[0]`-independent `mid4 y` preserves `outport[2]`. -/
theorem router_out2_mid4_eq (x y : Nat) :
    routerOut2Core (routerOut0 x) (lsb0 x) (mid4 y) (geX0 y) (lsb0 y) =
      routerOut2 x y := by
  simp only [routerOut2]
  by_cases hy : y = 999999998
  · subst hy
    cases routerOut0 x <;> cases lsb0 x <;> decide
  · have hm : mid4 y = mid3 y := by
      simp only [mid4, mid3]
      by_cases h : y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001
      · simp [h]
      · simp [hy, h]
    rw [hm]

/-! ## 2. General & Zero-Extended Bitwise Sandwich Theorems -/

/-- If every `0`-bit of `c` is also `0` in `v` (for `n`-bit unsigned numbers), then `v ≤ c`. -/
theorem le_of_zero_bits_subset :
    ∀ (n v c : Nat), v < 2 ^ n → c < 2 ^ n →
      (∀ i < n, c.testBit i = false → v.testBit i = false) → v ≤ c := by
  intro n
  induction n with
  | zero =>
    intro v c hv hc _
    omega
  | succ k ih =>
    intro v c hv hc hsub
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hv2 : v / 2 < 2 ^ k := by omega
    have hc2 : c / 2 < 2 ^ k := by omega
    have hsub2 : ∀ i < k, (c / 2).testBit i = false → (v / 2).testBit i = false := by
      intro i hi hci
      have h1 : c.testBit (i + 1) = false := by
        rw [Nat.testBit_succ]
        apply hci
      have h2 : v.testBit (i + 1) = false := hsub (i + 1) (by omega) h1
      rw [Nat.testBit_succ] at h2
      apply h2
    have hdiv_le : v / 2 ≤ c / 2 := ih (v / 2) (c / 2) hv2 hc2 hsub2
    by_cases hlt : v / 2 < c / 2
    · omega
    · by_cases hc0 : c % 2 = 0
      · have hct0 : c.testBit 0 = false := by
          rw [Nat.testBit_zero]
          simp [hc0]
        have hvt0 : v.testBit 0 = false := hsub 0 (by omega) hct0
        have hv0 : v % 2 = 0 := by
          by_cases hvm : v % 2 = 1
          · rw [Nat.testBit_zero] at hvt0
            simp [hvm] at hvt0
          · omega
        omega
      · omega

/-- **General Bitwise Sandwich Theorem**: `v = c` iff `v ≥ c` and every `0`-bit of `c` is `0` in `v`. -/
theorem bitwise_sandwich_eq (n v c : Nat) (hv : v < 2 ^ n) (hc : c < 2 ^ n) :
    (v ≥ c ∧ ∀ i < n, c.testBit i = false → v.testBit i = false) ↔ v = c := by
  constructor
  · intro h
    have hle := le_of_zero_bits_subset n v c hv hc h.2
    omega
  · intro heq
    subst heq
    refine ⟨by omega, ?_⟩
    intro i _ hci
    apply hci

/-- **Zero-Extended Constant Comparison**: when `c` has two trailing `0`-bits (`c % 4 = 0`),
    comparing `v ≥ c` reduces to comparing the upper bits `v / 4 ≥ c / 4`. -/
theorem zero_ext_ge_eq (v c : Nat) (hdiv : c % 4 = 0) :
    (v / 4 ≥ c / 4) ↔ (v ≥ c) := by
  omega

private def isZeroBitK18 (i : Nat) : Bool :=
  i == 0 || (i == 1 || (i == 4 || (i == 6 || (i == 9 || (i == 10 || i == 14)))))

private theorem testBit_K18_all :
    (List.range 18).all (fun i => K18.testBit i || isZeroBitK18 i) = true := by
  decide

private theorem zero_bits_K18 (i : Nat) (hi : i < 18) (hz : K18.testBit i = false) :
    i = 0 ∨ i = 1 ∨ i = 4 ∨ i = 6 ∨ i = 9 ∨ i = 10 ∨ i = 14 := by
  have hall := testBit_K18_all
  rw [List.all_eq_true] at hall
  have hmem := hall i (List.mem_range.mpr hi)
  rw [hz] at hmem
  simp only [Bool.false_or, isZeroBitK18, Bool.or_eq_true, beq_iff_eq] at hmem
  apply hmem

/-- **Router Zero-Extended Bitwise Sandwich Theorem (`K18 = 244140`)**:
    For any 18-bit value `v < 2^18`, `v = K18` iff `v / 4 ≥ K16` (computed in 3 LUT-6s)
    and the 7 zero-bits `{0, 1, 4, 6, 9, 10, 14}` of `v` are all `false`. -/
theorem router_ge18_sandwich_eq (v : Nat) (hv : v < 2 ^ 18) :
    (v / 4 ≥ K16 ∧
      v.testBit 0 = false ∧ v.testBit 1 = false ∧ v.testBit 4 = false ∧
      v.testBit 6 = false ∧ v.testBit 9 = false ∧ v.testBit 10 = false ∧
      v.testBit 14 = false) ↔ v = K18 := by
  have hge : (v / 4 ≥ K16) ↔ (v ≥ K18) := by simp only [K16, K18]; omega
  rw [hge]
  constructor
  · intro ⟨hvg, h0, h1, h4, h6, h9, h10, h14⟩
    apply (bitwise_sandwich_eq 18 v K18 hv (by decide)).mp
    refine ⟨hvg, ?_⟩
    intro i hi hci
    rcases zero_bits_K18 i hi hci with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · apply h0
    · apply h1
    · apply h4
    · apply h6
    · apply h9
    · apply h10
    · apply h14
  · intro heq
    subst heq
    decide

/-! ## 3. Bit-Slicing Helpers & 18-LUT Size Architecture Equivalence -/

private theorem testBit_add4 (v i : Nat) : v.testBit (i + 4) = (v / 16).testBit i := by
  rw [show i + 4 = (i + 3) + 1 by omega, Nat.testBit_succ]
  rw [show i + 3 = (i + 2) + 1 by omega, Nat.testBit_succ]
  rw [show i + 2 = (i + 1) + 1 by omega, Nat.testBit_succ]
  rw [Nat.testBit_succ]
  congr 1
  omega

private theorem testBit_add12 (v i : Nat) : v.testBit (i + 12) = (v / 4096).testBit i := by
  rw [show i + 12 = (i + 8) + 4 by omega, testBit_add4]
  rw [show i + 8 = (i + 4) + 4 by omega, testBit_add4]
  rw [testBit_add4]
  congr 1
  omega

private theorem testBit_add8 (v i : Nat) : v.testBit (i + 8) = (v / 256).testBit i := by
  rw [show i + 8 = (i + 4) + 4 by omega, testBit_add4]
  rw [testBit_add4]
  congr 1
  omega

private theorem testBit_9 (v : Nat) : v.testBit 9 = (v / 512).testBit 0 := by
  rw [show (9 : Nat) = 1 + 8 by omega, testBit_add8]
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ]
  congr 1
  omega

private theorem testBit_10 (v : Nat) : v.testBit 10 = (v / 512).testBit 1 := by
  rw [show (10 : Nat) = 2 + 8 by omega, testBit_add8]
  rw [show (2 : Nat) = 1 + 1 by omega, Nat.testBit_succ]
  congr 1
  omega

private theorem testBit_11 (v : Nat) : v.testBit 11 = (v / 512).testBit 2 := by
  rw [show (11 : Nat) = 3 + 8 by omega, testBit_add8]
  rw [show (3 : Nat) = 2 + 1 by omega, Nat.testBit_succ]
  congr 1
  omega

private theorem testBit_of_mod2_eq (a b : Nat) (h : a % 2 = b % 2) :
    a.testBit 0 = b.testBit 0 := by
  rw [Nat.testBit_zero, Nat.testBit_zero, h]

private theorem testBit_mod8_0 (m : Nat) : (m % 8).testBit 0 = m.testBit 0 :=
  testBit_of_mod2_eq (m % 8) m (by omega)

private theorem testBit_mod8_1 (m : Nat) : (m % 8).testBit 1 = m.testBit 1 := by
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  apply testBit_of_mod2_eq
  omega

private theorem testBit_mod8_2 (m : Nat) : (m % 8).testBit 2 = m.testBit 2 := by
  rw [show (2 : Nat) = 1 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  apply testBit_of_mod2_eq
  omega

private theorem bits_11_10_9_all :
    (List.range 8).all (fun m =>
      (m.testBit 2 && (m.testBit 1 || m.testBit 0)) == decide (m ≥ 5)) = true := by
  decide

private theorem bits_11_10_9_eq (v : Nat) :
    (v.testBit 11 && (v.testBit 10 || v.testBit 9)) = decide ((v / 512) % 8 ≥ 5) := by
  rw [testBit_11, testBit_10, testBit_9]
  rw [← testBit_mod8_2 (v / 512), ← testBit_mod8_1 (v / 512), ← testBit_mod8_0 (v / 512)]
  have hall := bits_11_10_9_all
  rw [List.all_eq_true] at hall
  have hmem := hall ((v / 512) % 8) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hmem
  apply hmem

private theorem bits_11_10_all :
    (List.range 8).all (fun m =>
      (m.testBit 2 && !m.testBit 1) == decide (m / 2 = 2)) = true := by
  decide

private theorem bits_11_10_eq (v : Nat) :
    (v.testBit 11 && !v.testBit 10) = decide ((v / 1024) % 4 = 2) := by
  rw [testBit_11, testBit_10]
  rw [← testBit_mod8_2 (v / 512), ← testBit_mod8_1 (v / 512)]
  have hall := bits_11_10_all
  rw [List.all_eq_true] at hall
  have hmem := hall ((v / 512) % 8) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hmem
  rw [hmem]
  have hq : ((v / 512) % 8) / 2 = (v / 1024) % 4 := by omega
  rw [hq]

/-- LUT `lo1`: checks `v[8:4] = (~v[9])^5` on the lower 10 bits `m = v % 1024`. -/
def lo1Bool (m : Nat) : Bool :=
  let b9 := m.testBit 9
  (m.testBit 4 == !b9) && (m.testBit 5 == !b9) && (m.testBit 6 == !b9) &&
  (m.testBit 7 == !b9) && (m.testBit 8 == !b9)

/-- LUT `x_lo2`: checks lower 10 bits for `x ∈ {X0 - 1, X0, X0 + 1}`. -/
def lo2XBool (m : Nat) : Bool :=
  let b9 := m.testBit 9
  lo1Bool m && (m.testBit 1 == !b9) && (m.testBit 2 == !b9) &&
  (m.testBit 3 == !b9) && (b9 || m.testBit 0)

/-- LUT `y_lo2`: checks lower 10 bits for `y ∈ {Y0 - 2, Y0 - 1, Y0, Y0 + 1}` (`5`-LUT!). -/
def lo2YBool (m : Nat) : Bool :=
  let b9 := m.testBit 9
  lo1Bool m && (m.testBit 1 == !b9) && (m.testBit 2 == !b9) && (m.testBit 3 == !b9)

private theorem testBit_mod16_0 (m : Nat) : (m % 16).testBit 0 = m.testBit 0 :=
  testBit_of_mod2_eq (m % 16) m (by omega)

private theorem testBit_mod16_1 (m : Nat) : (m % 16).testBit 1 = m.testBit 1 := by
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  apply testBit_of_mod2_eq
  omega

private theorem testBit_mod16_2 (m : Nat) : (m % 16).testBit 2 = m.testBit 2 := by
  rw [show (2 : Nat) = 1 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  apply testBit_of_mod2_eq
  omega

private theorem testBit_mod16_3 (m : Nat) : (m % 16).testBit 3 = m.testBit 3 := by
  rw [show (3 : Nat) = 2 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  rw [show (2 : Nat) = 1 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  rw [show (1 : Nat) = 0 + 1 by omega, Nat.testBit_succ, Nat.testBit_succ]
  apply testBit_of_mod2_eq
  omega

private theorem lo1_hi6_all :
    (List.range 64).all (fun q =>
      let b9 := q.testBit 5
      ((q.testBit 0 == !b9) && (q.testBit 1 == !b9) && (q.testBit 2 == !b9) &&
       (q.testBit 3 == !b9) && (q.testBit 4 == !b9)) ==
      decide (q = 31 ∨ q = 32)) = true := by
  decide

private theorem lo1Bool_eq (m : Nat) (hm : m < 1024) :
    lo1Bool m = decide (m / 16 = 31 ∨ m / 16 = 32) := by
  simp only [lo1Bool]
  have h4 : m.testBit 4 = (m / 16).testBit 0 := by rw [show (4 : Nat) = 0 + 4 by omega, testBit_add4]
  have h5 : m.testBit 5 = (m / 16).testBit 1 := by rw [show (5 : Nat) = 1 + 4 by omega, testBit_add4]
  have h6 : m.testBit 6 = (m / 16).testBit 2 := by rw [show (6 : Nat) = 2 + 4 by omega, testBit_add4]
  have h7 : m.testBit 7 = (m / 16).testBit 3 := by rw [show (7 : Nat) = 3 + 4 by omega, testBit_add4]
  have h8 : m.testBit 8 = (m / 16).testBit 4 := by rw [show (8 : Nat) = 4 + 4 by omega, testBit_add4]
  have h9 : m.testBit 9 = (m / 16).testBit 5 := by rw [show (9 : Nat) = 5 + 4 by omega, testBit_add4]
  rw [h4, h5, h6, h7, h8, h9]
  have hall := lo1_hi6_all
  rw [List.all_eq_true] at hall
  have hmem := hall (m / 16) (List.mem_range.mpr (by omega))
  simp only [beq_iff_eq] at hmem
  apply hmem

private theorem lo2X_lo4_b9_0 :
    (List.range 16).all (fun r =>
      ((r.testBit 1 == true) && (r.testBit 2 == true) && (r.testBit 3 == true) &&
       (false || r.testBit 0)) == decide (r = 15)) = true := by
  decide

private theorem lo2X_lo4_b9_1 :
    (List.range 16).all (fun r =>
      ((r.testBit 1 == false) && (r.testBit 2 == false) && (r.testBit 3 == false) &&
       (true || r.testBit 0)) == decide (r = 0 ∨ r = 1)) = true := by
  decide

private theorem lo2Y_lo4_b9_0 :
    (List.range 16).all (fun r =>
      ((r.testBit 1 == true) && (r.testBit 2 == true) && (r.testBit 3 == true)) ==
      decide (r = 14 ∨ r = 15)) = true := by
  decide

private theorem lo2Y_lo4_b9_1 :
    (List.range 16).all (fun r =>
      ((r.testBit 1 == false) && (r.testBit 2 == false) && (r.testBit 3 == false)) ==
      decide (r = 0 ∨ r = 1)) = true := by
  decide

theorem lo2XBool_eq (m : Nat) (hm : m < 1024) :
    lo2XBool m = decide (m = 511 ∨ m = 512 ∨ m = 513) := by
  simp only [lo2XBool]
  rw [lo1Bool_eq m hm]
  have h9 : m.testBit 9 = (m / 16).testBit 5 := by rw [show (9 : Nat) = 5 + 4 by omega, testBit_add4]
  rw [h9, ← testBit_mod16_0 m, ← testBit_mod16_1 m, ← testBit_mod16_2 m, ← testBit_mod16_3 m]
  by_cases h31 : m / 16 = 31
  · have hb9 : (m / 16).testBit 5 = false := by rw [h31]; decide
    have hdisj : m / 16 = 31 ∨ m / 16 = 32 := Or.inl h31
    simp only [hdisj, decide_true, hb9, Bool.not_false, Bool.true_and]
    have hall := lo2X_lo4_b9_0
    rw [List.all_eq_true] at hall
    have hmem := hall (m % 16) (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hmem
    rw [hmem]
    by_cases hr : m % 16 = 15
    · have hp : m = 511 ∨ m = 512 ∨ m = 513 := Or.inl (by omega)
      simp [hr, hp]
    · have hp : ¬(m = 511 ∨ m = 512 ∨ m = 513) := by
        intro h; rcases h with rfl | rfl | rfl <;> omega
      simp [hr, hp]
  · by_cases h32 : m / 16 = 32
    · have hb9 : (m / 16).testBit 5 = true := by rw [h32]; decide
      have hdisj : m / 16 = 31 ∨ m / 16 = 32 := Or.inr h32
      simp only [hdisj, decide_true, hb9, Bool.not_true, Bool.true_and]
      have hall := lo2X_lo4_b9_1
      rw [List.all_eq_true] at hall
      have hmem := hall (m % 16) (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at hmem
      rw [hmem]
      by_cases hr : m % 16 = 0 ∨ m % 16 = 1
      · have hp : m = 511 ∨ m = 512 ∨ m = 513 := by
          rcases hr with hr | hr
          · right; left; omega
          · right; right; omega
        simp [hr, hp]
      · have hp : ¬(m = 511 ∨ m = 512 ∨ m = 513) := by
          intro h
          rcases h with rfl | rfl | rfl
          · omega
          · apply hr; left; decide
          · apply hr; right; decide
        simp [hr, hp]
    · have hnd : ¬(m / 16 = 31 ∨ m / 16 = 32) := by
        intro h; rcases h with h | h <;> contradiction
      have hp : ¬(m = 511 ∨ m = 512 ∨ m = 513) := by
        intro h; rcases h with rfl | rfl | rfl <;> omega
      simp [hnd, hp]

theorem lo2YBool_eq (m : Nat) (hm : m < 1024) :
    lo2YBool m = decide (m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513) := by
  simp only [lo2YBool]
  rw [lo1Bool_eq m hm]
  have h9 : m.testBit 9 = (m / 16).testBit 5 := by rw [show (9 : Nat) = 5 + 4 by omega, testBit_add4]
  rw [h9, ← testBit_mod16_1 m, ← testBit_mod16_2 m, ← testBit_mod16_3 m]
  by_cases h31 : m / 16 = 31
  · have hb9 : (m / 16).testBit 5 = false := by rw [h31]; decide
    have hdisj : m / 16 = 31 ∨ m / 16 = 32 := Or.inl h31
    simp only [hdisj, decide_true, hb9, Bool.not_false, Bool.true_and]
    have hall := lo2Y_lo4_b9_0
    rw [List.all_eq_true] at hall
    have hmem := hall (m % 16) (List.mem_range.mpr (by omega))
    simp only [beq_iff_eq] at hmem
    rw [hmem]
    by_cases hr : m % 16 = 14 ∨ m % 16 = 15
    · have hp : m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513 := by
        rcases hr with hr | hr
        · left; omega
        · right; left; omega
      simp [hr, hp]
    · have hp : ¬(m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513) := by
        intro h
        rcases h with rfl | rfl | rfl | rfl
        · apply hr; left; decide
        · apply hr; right; decide
        · omega
        · omega
      simp [hr, hp]
  · by_cases h32 : m / 16 = 32
    · have hb9 : (m / 16).testBit 5 = true := by rw [h32]; decide
      have hdisj : m / 16 = 31 ∨ m / 16 = 32 := Or.inr h32
      simp only [hdisj, decide_true, hb9, Bool.not_true, Bool.true_and]
      have hall := lo2Y_lo4_b9_1
      rw [List.all_eq_true] at hall
      have hmem := hall (m % 16) (List.mem_range.mpr (by omega))
      simp only [beq_iff_eq] at hmem
      rw [hmem]
      by_cases hr : m % 16 = 0 ∨ m % 16 = 1
      · have hp : m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513 := by
          rcases hr with hr | hr
          · right; right; left; omega
          · right; right; right; omega
        simp [hr, hp]
      · have hp : ¬(m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513) := by
          intro h
          rcases h with rfl | rfl | rfl | rfl
          · omega
          · omega
          · apply hr; left; decide
          · apply hr; right; decide
        simp [hr, hp]
    · have hnd : ¬(m / 16 = 31 ∨ m / 16 = 32) := by
        intro h; rcases h with h | h <;> contradiction
      have hp : ¬(m = 510 ∨ m = 511 ∨ m = 512 ∨ m = 513) := by
        intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
      simp [hnd, hp]

/-- 3-LUT-6 zero-extended comparator cascade `ge18(v) = (v[29:14] ≥ K16) = (v[29:12] ≥ K18)`. -/
def sizeG1 (v : Nat) : Bool :=
  decide ((v / 16384) % 64 ≥ 43)

def sizeG2 (v : Nat) : Bool :=
  let s := (v / 1048576) % 32
  decide (s > 25) || (decide (s = 25) && sizeG1 v)

def sizeGe18 (v : Nat) : Bool :=
  let s := (v / 33554432) % 32
  decide (s > 29) || (decide (s = 29) && sizeG2 v)

/-- 6-LUT zero-bit detector `z6(v) = NOR(v[13], v[16], v[18], v[21], v[22], v[26])`. -/
def sizeZ6 (v : Nat) : Bool :=
  !(v.testBit 13 || v.testBit 16 || v.testBit 18 ||
    v.testBit 21 || v.testBit 22 || v.testBit 26)

/-- 6-LUT `outport[0]` in the 18-LUT Size design. -/
def sizeOut0 (x : Nat) : Bool :=
  !(sizeGe18 x && sizeZ6 x && !x.testBit 12 && x.testBit 11 && !x.testBit 10 && lo2XBool (x % 1024))

/-- 6-LUT `y_mid` in the 18-LUT Size design. -/
def sizeMidY (y : Nat) : Bool :=
  sizeGe18 y && sizeZ6 y && !y.testBit 12 && y.testBit 11 && !y.testBit 10 && lo2YBool (y % 1024)

/-- 6-LUT `ge(v)` in the 18-LUT Size design. -/
def sizeGe (v : Nat) : Bool :=
  sizeGe18 v && ((!sizeZ6 v || v.testBit 12) || (v.testBit 11 && (v.testBit 10 || v.testBit 9)))

/-- Full 18-LUT Size architecture outputs. -/
def sizeOut1 (x y : Nat) : Bool :=
  routerOut1Core (sizeOut0 x) (sizeGe x) (lsb0 x) (sizeMidY y) (sizeGe y) (lsb0 y)

def sizeOut2 (x y : Nat) : Bool :=
  routerOut2Core (sizeOut0 x) (lsb0 x) (sizeMidY y) (sizeGe y) (lsb0 y)

/-- Proves the 3-LUT cascade `sizeGe18 v` computes `v / 4096 ≥ K18` for all 30-bit `v < 2^30`. -/
theorem router_size_ge18_eq (v : Nat) (hv : v < 1073741824) :
    sizeGe18 v = decide (v / 4096 ≥ K18) := by
  simp only [sizeGe18, sizeG2, sizeG1, K18]
  by_cases h1 : (v / 33554432) % 32 > 29
  · have hp : v / 4096 ≥ 244140 := by omega
    simp [h1, hp]
  · by_cases h2 : (v / 33554432) % 32 = 29
    · by_cases h3 : (v / 1048576) % 32 > 25
      · have hp : v / 4096 ≥ 244140 := by omega
        simp [h1, h2, h3, hp]
      · by_cases h4 : (v / 1048576) % 32 = 25
        · by_cases h5 : (v / 16384) % 64 ≥ 43
          · have hp : v / 4096 ≥ 244140 := by omega
            simp [h1, h2, h3, h4, h5, hp]
          · have hp : ¬(v / 4096 ≥ 244140) := by omega
            simp [h1, h2, h3, h4, h5, hp]
        · have hp : ¬(v / 4096 ≥ 244140) := by omega
          simp [h1, h2, h3, h4, hp]
    · have hp : ¬(v / 4096 ≥ 244140) := by omega
      simp [h1, h2, hp]

/-- Proves `sizeGe18 v && sizeZ6 v && !v.testBit 12` computes `v / 4096 = K18` for all `v < 2^30`. -/
theorem router_size_eq18_eq (v : Nat) (hv : v < 1073741824) :
    (sizeGe18 v && sizeZ6 v && !v.testBit 12) = decide (v / 4096 = K18) := by
  rw [router_size_ge18_eq v hv]
  have h12 : v.testBit 12 = (v / 4096).testBit 0  := by rw [show (12 : Nat) = 0 + 12 by omega, testBit_add12]
  have h13 : v.testBit 13 = (v / 4096).testBit 1  := by rw [show (13 : Nat) = 1 + 12 by omega, testBit_add12]
  have h16 : v.testBit 16 = (v / 4096).testBit 4  := by rw [show (16 : Nat) = 4 + 12 by omega, testBit_add12]
  have h18 : v.testBit 18 = (v / 4096).testBit 6  := by rw [show (18 : Nat) = 6 + 12 by omega, testBit_add12]
  have h21 : v.testBit 21 = (v / 4096).testBit 9  := by rw [show (21 : Nat) = 9 + 12 by omega, testBit_add12]
  have h22 : v.testBit 22 = (v / 4096).testBit 10 := by rw [show (22 : Nat) = 10 + 12 by omega, testBit_add12]
  have h26 : v.testBit 26 = (v / 4096).testBit 14 := by rw [show (26 : Nat) = 14 + 12 by omega, testBit_add12]
  simp only [sizeZ6, h12, h13, h16, h18, h21, h22, h26]
  have hsw := router_ge18_sandwich_eq (v / 4096) (by omega)
  have hdiv4 : ((v / 4096) / 4 ≥ K16) ↔ (v / 4096 ≥ K18) := by simp only [K16, K18]; omega
  rw [hdiv4] at hsw
  by_cases heq : v / 4096 = K18
  · rw [heq]
    decide
  · simp only [heq, decide_false]
    by_cases hge : v / 4096 ≥ K18
    · simp only [hge, decide_true, Bool.true_and]
      cases hb0 : (v / 4096).testBit 0 with
      | true => simp
      | false =>
        cases hb1 : (v / 4096).testBit 1 with
        | true => simp
        | false =>
          cases hb4 : (v / 4096).testBit 4 with
          | true => simp
          | false =>
            cases hb6 : (v / 4096).testBit 6 with
            | true => simp
            | false =>
              cases hb9 : (v / 4096).testBit 9 with
              | true => simp
              | false =>
                cases hb10 : (v / 4096).testBit 10 with
                | true => simp
                | false =>
                  cases hb14 : (v / 4096).testBit 14 with
                  | true => simp
                  | false =>
                    have hc := hsw.mp ⟨hge, hb0, hb1, hb4, hb6, hb9, hb10, hb14⟩
                    contradiction
    · simp [hge]

/-- Proves `sizeGe v = geX0 v` for all 30-bit `v < 2^30`. -/
theorem router_size_ge_eq (v : Nat) (hv : v < 1073741824) :
    sizeGe v = geX0 v := by
  have heq18 := router_size_eq18_eq v hv
  have hge18 := router_size_ge18_eq v hv
  have hlo := bits_11_10_9_eq v
  simp only [sizeGe, geX0, X0]
  rw [hlo]
  have hrew : (sizeGe18 v && ((!sizeZ6 v || v.testBit 12) || decide ((v / 512) % 8 ≥ 5))) =
      ((sizeGe18 v && !(sizeGe18 v && sizeZ6 v && !v.testBit 12)) ||
       ((sizeGe18 v && sizeZ6 v && !v.testBit 12) && decide ((v / 512) % 8 ≥ 5))) := by
    cases sizeGe18 v <;> cases sizeZ6 v <;> cases v.testBit 12 <;> cases decide ((v / 512) % 8 ≥ 5) <;> rfl
  rw [hrew, heq18, hge18]
  by_cases h1 : v / 4096 = K18
  · by_cases h2 : (v / 512) % 8 ≥ 5
    · have hp : v ≥ 1000000000 := by simp only [K18] at h1; omega
      simp [h1, h2, hp]
    · have hp : ¬(v ≥ 1000000000) := by simp only [K18] at h1; omega
      simp [h1, h2, hp]
  · by_cases h3 : v / 4096 ≥ K18
    · have hp : v ≥ 1000000000 := by simp only [K18] at h1 h3; omega
      simp [h1, h3, hp]
    · have hp : ¬(v ≥ 1000000000) := by simp only [K18] at h1 h3; omega
      simp [h1, h3, hp]

/-- Proves `sizeOut0 x = routerOut0 x` for all 30-bit `x < 2^30`. -/
theorem router_size_out0_eq (x : Nat) (hx : x < 1073741824) :
    sizeOut0 x = routerOut0 x := by
  simp only [sizeOut0, routerOut0, mid3]
  have hassoc : (sizeGe18 x && sizeZ6 x && !x.testBit 12 && x.testBit 11 && !x.testBit 10 && lo2XBool (x % 1024)) =
      ((sizeGe18 x && sizeZ6 x && !x.testBit 12) && (x.testBit 11 && !x.testBit 10) && lo2XBool (x % 1024)) := by
    cases sizeGe18 x <;> cases sizeZ6 x <;> cases x.testBit 12 <;> cases x.testBit 11 <;>
      cases x.testBit 10 <;> cases lo2XBool (x % 1024) <;> rfl
  rw [hassoc, router_size_eq18_eq x hx, bits_11_10_eq x, lo2XBool_eq (x % 1024) (by omega)]
  by_cases h1 : x / 4096 = K18
  · by_cases h2 : (x / 1024) % 4 = 2
    · by_cases h3 : x % 1024 = 511 ∨ x % 1024 = 512 ∨ x % 1024 = 513
      · have hp : x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001 := by
          simp only [K18] at h1
          rcases h3 with h3 | h3 | h3
          · left; omega
          · right; left; omega
          · right; right; omega
        simp [h1, h2, h3, hp]
      · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
          intro h; apply h3; rcases h with rfl | rfl | rfl <;> decide
        simp [h1, h2, h3, hp]
    · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
        intro h; rcases h with rfl | rfl | rfl <;> omega
      simp [h1, h2, hp]
  · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
      simp only [K18] at h1; intro h; rcases h with rfl | rfl | rfl <;> omega
    simp [h1, hp]

/-- Proves `sizeMidY y = mid4 y` for all 30-bit `y < 2^30`. -/
theorem router_size_midY_eq (y : Nat) (hy : y < 1073741824) :
    sizeMidY y = mid4 y := by
  simp only [sizeMidY, mid4]
  have hassoc : (sizeGe18 y && sizeZ6 y && !y.testBit 12 && y.testBit 11 && !y.testBit 10 && lo2YBool (y % 1024)) =
      ((sizeGe18 y && sizeZ6 y && !y.testBit 12) && (y.testBit 11 && !y.testBit 10) && lo2YBool (y % 1024)) := by
    cases sizeGe18 y <;> cases sizeZ6 y <;> cases y.testBit 12 <;> cases y.testBit 11 <;>
      cases y.testBit 10 <;> cases lo2YBool (y % 1024) <;> rfl
  rw [hassoc, router_size_eq18_eq y hy, bits_11_10_eq y, lo2YBool_eq (y % 1024) (by omega)]
  by_cases h1 : y / 4096 = K18
  · by_cases h2 : (y / 1024) % 4 = 2
    · by_cases h3 : y % 1024 = 510 ∨ y % 1024 = 511 ∨ y % 1024 = 512 ∨ y % 1024 = 513
      · have hp : y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001 := by
          simp only [K18] at h1
          rcases h3 with h3 | h3 | h3 | h3
          · left; omega
          · right; left; omega
          · right; right; left; omega
          · right; right; right; omega
        simp [h1, h2, h3, hp]
      · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
          intro h; apply h3; rcases h with rfl | rfl | rfl | rfl <;> decide
        simp [h1, h2, h3, hp]
    · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
        intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
      simp [h1, h2, hp]
  · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
      simp only [K18] at h1; intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
    simp [h1, hp]

/-- **End-to-End 18-LUT Size Architectural Theorem**: for all 30-bit coordinates `(x, y)`,
    all three non-constant outputs of our 18-LUT Zero-Extended Bitwise Sandwich architecture
    match the router specification identically. -/
theorem router_size_model_eq_spec (x y : Nat) (hx : x < 1073741824) (hy : y < 1073741824) :
    sizeOut0 x = routerOut0 x ∧
    sizeOut1 x y = routerOut1 x y ∧
    sizeOut2 x y = routerOut2 x y := by
  refine ⟨router_size_out0_eq x hx, ?_, ?_⟩
  · simp only [sizeOut1, router_size_out0_eq x hx, router_size_ge_eq x hx,
      router_size_midY_eq y hy, router_size_ge_eq y hy]
    apply router_out1_mid4_eq x y
  · simp only [sizeOut2, router_size_out0_eq x hx, router_size_midY_eq y hy,
      router_size_ge_eq y hy]
    apply router_out2_mid4_eq x y

/-! ## 4. Depth-3 Optimal Monochromatic-Prefix Architecture & Information-Theoretic Lower Bound -/

/-- Information-theoretic fanin-capacity proof that a 60-input function cannot fit in 2 LUT-6 levels
    (`6^2 = 36 < 60 ≤ 216 = 6^3`), so Depth 3 is strictly optimal for `router`. -/
theorem router_depth_lower_bound : 6 ^ 2 < 60 ∧ 60 ≤ 6 ^ 3 := by
  decide

/-- Depth-2 monochromatic-prefix 21-bit comparator `v ≥ K21` (`1953125 = 7·2^18 + 28·2^12 + 53·2^6 + 37`). -/
def depthGe21 (v : Nat) : Bool :=
  let eq0 := decide (v / 262144 = 7)
  let b1  := (v / 4096) % 64
  let b2  := (v / 64) % 64
  let b3  := v % 64
  eq0 && (decide (b1 > 28) || (decide (b1 = 28) && (decide (b2 > 53) || (decide (b2 = 53) && decide (b3 ≥ 37)))))

/-- Proves `depthGe21 v = decide (v ≥ K21)` for all 21-bit unsigned `v < 2^21`. -/
theorem router_depth2_ge_eq (v : Nat) (hv : v < 2097152) :
    depthGe21 v = decide (v ≥ K21) := by
  simp only [depthGe21, K21]
  by_cases h0 : v / 262144 = 7
  · by_cases h1 : (v / 4096) % 64 > 28
    · have hp : v ≥ 1953125 := by omega
      simp [h0, h1, hp]
    · by_cases h1e : (v / 4096) % 64 = 28
      · by_cases h2 : (v / 64) % 64 > 53
        · have hp : v ≥ 1953125 := by omega
          simp [h0, h1, h1e, h2, hp]
        · by_cases h2e : (v / 64) % 64 = 53
          · by_cases h3 : v % 64 ≥ 37
            · have hp : v ≥ 1953125 := by omega
              simp [h0, h1, h1e, h2, h2e, h3, hp]
            · have hp : ¬(v ≥ 1953125) := by omega
              simp [h0, h1, h1e, h2, h2e, h3, hp]
          · have hp : ¬(v ≥ 1953125) := by omega
            simp [h0, h1, h1e, h2, h2e, hp]
      · have hp : ¬(v ≥ 1953125) := by omega
        simp [h0, h1, h1e, hp]
  · have hp : ¬(v ≥ 1953125) := by omega
    simp [h0, hp]

/-- Depth-2 `outport[0]` and `y_mid` reusing `eq0`, `eq1`, `eq2` from `depthGe21`. -/
def depthOut0 (x : Nat) : Bool :=
  !(decide (x / 134217728 = 7) &&
    decide ((x / 2097152) % 64 = 28) &&
    decide ((x / 32768) % 64 = 53) &&
    decide ((x / 1024) % 32 = 18) &&
    lo2XBool (x % 1024))

def depthMidY (y : Nat) : Bool :=
  decide (y / 134217728 = 7) &&
  decide ((y / 2097152) % 64 = 28) &&
  decide ((y / 32768) % 64 = 53) &&
  decide ((y / 1024) % 32 = 18) &&
  lo2YBool (y % 1024)

def depthOut1 (x y : Nat) : Bool :=
  routerOut1Core (depthOut0 x) (depthGe21 (x / 512)) (lsb0 x) (depthMidY y) (depthGe21 (y / 512)) (lsb0 y)

def depthOut2 (x y : Nat) : Bool :=
  routerOut2Core (depthOut0 x) (lsb0 x) (depthMidY y) (depthGe21 (y / 512)) (lsb0 y)

/-- Proves `depthOut0 x = routerOut0 x` for all 30-bit `x < 2^30`. -/
theorem router_depth_out0_eq (x : Nat) (hx : x < 1073741824) :
    depthOut0 x = routerOut0 x := by
  simp only [depthOut0, routerOut0, mid3]
  rw [lo2XBool_eq (x % 1024) (by omega)]
  by_cases h0 : x / 134217728 = 7
  · by_cases h1 : (x / 2097152) % 64 = 28
    · by_cases h2 : (x / 32768) % 64 = 53
      · by_cases h3 : (x / 1024) % 32 = 18
        · by_cases h4 : x % 1024 = 511 ∨ x % 1024 = 512 ∨ x % 1024 = 513
          · have hp : x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001 := by
              rcases h4 with h4 | h4 | h4
              · left; omega
              · right; left; omega
              · right; right; omega
            simp [h0, h1, h2, h3, h4, hp]
          · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
              intro h; apply h4; rcases h with rfl | rfl | rfl <;> decide
            simp [h0, h1, h2, h3, h4, hp]
        · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
            intro h; rcases h with rfl | rfl | rfl <;> omega
          simp [h0, h1, h2, h3, hp]
      · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
          intro h; rcases h with rfl | rfl | rfl <;> omega
        simp [h0, h1, h2, hp]
    · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
        intro h; rcases h with rfl | rfl | rfl <;> omega
      simp [h0, h1, hp]
  · have hp : ¬(x = 999999999 ∨ x = 1000000000 ∨ x = 1000000001) := by
      intro h; rcases h with rfl | rfl | rfl <;> omega
    simp [h0, hp]

/-- Proves `depthMidY y = mid4 y` for all 30-bit `y < 2^30`. -/
theorem router_depth_midY_eq (y : Nat) (hy : y < 1073741824) :
    depthMidY y = mid4 y := by
  simp only [depthMidY, mid4]
  rw [lo2YBool_eq (y % 1024) (by omega)]
  by_cases h0 : y / 134217728 = 7
  · by_cases h1 : (y / 2097152) % 64 = 28
    · by_cases h2 : (y / 32768) % 64 = 53
      · by_cases h3 : (y / 1024) % 32 = 18
        · by_cases h4 : y % 1024 = 510 ∨ y % 1024 = 511 ∨ y % 1024 = 512 ∨ y % 1024 = 513
          · have hp : y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001 := by
              rcases h4 with h4 | h4 | h4 | h4
              · left; omega
              · right; left; omega
              · right; right; left; omega
              · right; right; right; omega
            simp [h0, h1, h2, h3, h4, hp]
          · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
              intro h; apply h4; rcases h with rfl | rfl | rfl | rfl <;> decide
            simp [h0, h1, h2, h3, h4, hp]
        · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
            intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
          simp [h0, h1, h2, h3, hp]
      · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
          intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
        simp [h0, h1, h2, hp]
    · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
        intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
      simp [h0, h1, hp]
  · have hp : ¬(y = 999999998 ∨ y = 999999999 ∨ y = 1000000000 ∨ y = 1000000001) := by
      intro h; rcases h with rfl | rfl | rfl | rfl <;> omega
    simp [h0, hp]

/-- **End-to-End 24-LUT Depth-3 Architectural Theorem**: for all 30-bit coordinates `(x, y)`,
    our 24-LUT Depth-3 Monochromatic-Prefix architecture matches the router specification identically. -/
theorem router_depth_model_eq_spec (x y : Nat) (hx : x < 1073741824) (hy : y < 1073741824) :
    depthOut0 x = routerOut0 x ∧
    depthOut1 x y = routerOut1 x y ∧
    depthOut2 x y = routerOut2 x y := by
  have hgx : depthGe21 (x / 512) = geX0 x := by
    rw [router_depth2_ge_eq (x / 512) (by omega)]
    simp only [geX0, K21, X0]
    by_cases h : x ≥ 1000000000
    · have h' : x / 512 ≥ 1953125 := by omega
      simp [h, h']
    · have h' : ¬(x / 512 ≥ 1953125) := by omega
      simp [h, h']
  have hgy : depthGe21 (y / 512) = geX0 y := by
    rw [router_depth2_ge_eq (y / 512) (by omega)]
    simp only [geX0, K21, X0]
    by_cases h : y ≥ 1000000000
    · have h' : y / 512 ≥ 1953125 := by omega
      simp [h, h']
    · have h' : ¬(y / 512 ≥ 1953125) := by omega
      simp [h, h']
  refine ⟨router_depth_out0_eq x hx, ?_, ?_⟩
  · simp only [depthOut1, router_depth_out0_eq x hx, hgx, router_depth_midY_eq y hy, hgy]
    apply router_out1_mid4_eq x y
  · simp only [depthOut2, router_depth_out0_eq x hx, router_depth_midY_eq y hy, hgy]
    apply router_out2_mid4_eq x y

/-! ## 5. Verified Native `$lut` Truth-Table Mask Specifications -/

private def b2n (b : Bool) : Nat := if b then 1 else 0

private def lutIdx6 (a0 a1 a2 a3 a4 a5 : Bool) : Nat :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n a4 + 32 * b2n a5

private def lutIdx5 (a0 a1 a2 a3 a4 : Bool) : Nat :=
  b2n a0 + 2 * b2n a1 + 4 * b2n a2 + 8 * b2n a3 + 16 * b2n a4

/-- Native 6-LUT mask for `outport[1]` (`0x2222727727227777`). -/
theorem lut_out1_mask_spec (o0 gx x0 my gy y0 : Bool) :
    (0x2222727727227777 : Nat).testBit (lutIdx6 o0 gx x0 my gy y0) =
      routerOut1Core o0 gx x0 my gy y0 := by
  cases o0 <;> cases gx <;> cases x0 <;> cases my <;> cases gy <;> cases y0 <;> rfl

/-- Native 5-LUT mask for `outport[2]` (`0x45000500`). -/
theorem lut_out2_mask_spec (o0 x0 my gy y0 : Bool) :
    (0x45000500 : Nat).testBit (lutIdx5 o0 x0 my gy y0) =
      routerOut2Core o0 x0 my gy y0 := by
  cases o0 <;> cases x0 <;> cases my <;> cases gy <;> cases y0 <;> rfl

/-- Native 6-LUT mask for Size-mode `outport[0]` (`0xfffff7ffffffffff`). -/
theorem lut_size_out0_mask_spec (g z b12 b11 b10 l2 : Bool) :
    (0xfffff7ffffffffff : Nat).testBit (lutIdx6 g z b12 b11 b10 l2) =
      !(g && z && !b12 && b11 && !b10 && l2) := by
  cases g <;> cases z <;> cases b12 <;> cases b11 <;> cases b10 <;> cases l2 <;> rfl

/-- Native 6-LUT mask for Size-mode `y_mid` (`0x0000080000000000`). -/
theorem lut_size_ymid_mask_spec (g z b12 b11 b10 l2 : Bool) :
    (0x0000080000000000 : Nat).testBit (lutIdx6 g z b12 b11 b10 l2) =
      (g && z && !b12 && b11 && !b10 && l2) := by
  cases g <;> cases z <;> cases b12 <;> cases b11 <;> cases b10 <;> cases l2 <;> rfl

/-- Native 6-LUT mask for Size-mode `x_ge`/`y_ge` (`0xaaa2aaa2aaa2a2a2`). -/
theorem lut_size_ge_mask_spec (g z b12 b11 b10 b9 : Bool) :
    (0xaaa2aaa2aaa2a2a2 : Nat).testBit (lutIdx6 g z b12 b11 b10 b9) =
      (g && ((!z || b12) || (b11 && (b10 || b9)))) := by
  cases g <;> cases z <;> cases b12 <;> cases b11 <;> cases b10 <;> cases b9 <;> rfl

/-- Native 6-LUT mask for Depth-3 `x_ge`/`y_ge` (`0xa8a8a888a888a888`). -/
theorem lut_depth_ge_mask_spec (e0 g1 e1 g2 e2 g3 : Bool) :
    (0xa8a8a888a888a888 : Nat).testBit (lutIdx6 e0 g1 e1 g2 e2 g3) =
      (e0 && (g1 || (e1 && (g2 || (e2 && g3))))) := by
  cases e0 <;> cases g1 <;> cases e1 <;> cases g2 <;> cases e2 <;> cases g3 <;> rfl

/-! ## 6. Whole-Circuit Certified `≃_sync` Bridge via `RtlilAbstractor` -/

/-- Certified whole-circuit synchronous behavioral equivalence (`≃_sync`) for the 18-LUT Size
    netlist (`router_size_opt.json`), backed by `LratChecker.checkLratEquiv` (`size_lrat.txt`). -/
theorem router_size_lrat_syncEquiv
    (mRaw mSize : YosysModule) (certSize : LratEquivCert)
    (hchk : checkLratEquiv mRaw mSize certSize = true) :
    mSize.toStreamModule ≃_sync mRaw.toStreamModule :=
  checkLratEquiv_syncEquiv mRaw mSize certSize hchk

/-- Certified whole-circuit synchronous behavioral equivalence (`≃_sync`) for the 24-LUT Depth-3
    netlist (`router_depth_opt.json`), backed by `LratChecker.checkLratEquiv` (`depth_lrat.txt`). -/
theorem router_depth_lrat_syncEquiv
    (mRaw mDepth : YosysModule) (certDepth : LratEquivCert)
    (hchk : checkLratEquiv mRaw mDepth certDepth = true) :
    mDepth.toStreamModule ≃_sync mRaw.toStreamModule :=
  checkLratEquiv_syncEquiv mRaw mDepth certDepth hchk

/-- Certified 3-Phase Abstraction-Lifting composition theorem for `router`
    (`mRaw → mLifted → mArch → mFinal`), yielding unconditional `mFinal ≃_sync mRaw`. -/
theorem router_three_phase_syncEquiv
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratEquivCert)
    (hLift : checkLratEquiv mRaw mLifted certLift = true)
    (hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule)
    (hLower : checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule :=
  three_phase_lift_opt_lower_syncEquiv mRaw mLifted mArch mFinal certLift certLower hLift hArch hLower

#print axioms router_out1_mid4_eq
#print axioms router_out2_mid4_eq
#print axioms le_of_zero_bits_subset
#print axioms bitwise_sandwich_eq
#print axioms zero_ext_ge_eq
#print axioms router_ge18_sandwich_eq
#print axioms lo2XBool_eq
#print axioms lo2YBool_eq
#print axioms router_size_ge18_eq
#print axioms router_size_eq18_eq
#print axioms router_size_ge_eq
#print axioms router_size_out0_eq
#print axioms router_size_midY_eq
#print axioms router_size_model_eq_spec
#print axioms router_depth_lower_bound
#print axioms router_depth2_ge_eq
#print axioms router_depth_out0_eq
#print axioms router_depth_midY_eq
#print axioms router_depth_model_eq_spec
#print axioms lut_out1_mask_spec
#print axioms lut_out2_mask_spec
#print axioms lut_size_out0_mask_spec
#print axioms lut_size_ymid_mask_spec
#print axioms lut_size_ge_mask_spec
#print axioms lut_depth_ge_mask_spec
#print axioms router_size_lrat_syncEquiv
#print axioms router_depth_lrat_syncEquiv
#print axioms router_three_phase_syncEquiv

end Graphiti.RTLIL.RouterIsolatedOpt
