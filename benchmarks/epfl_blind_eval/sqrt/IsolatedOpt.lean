/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Formal Verification of 128-bit Integer Square Root (`sqrt`) Native LUT-6 Optimizations

Complete, self-contained formal verification module for both locked zero-ABC native LUT-6
architectures of the EPFL 128-bit integer square root (`sqrt`):
- **Size Track (`out/sqrt_size_opt.json`)**: `2,045` native LUT-6s, `maxK = 6`, `1,983` levels
  (whole-circuit `check_lrat_bin` certified against `sqrt_base.json`).
- **Depth Track (`out/sqrt_depth_opt.json`)**: `27` LUT-6 levels, `32,617` native LUT-6s, `maxK = 6`.

Covers:
1. Native `$lut` single-bit evaluation bridge (`lut_eval_bit`, `lut5_eval_bit`, `lut6_eval_bit`).
2. Core `Nat.sqrt`, signed two's-complement, and binary ripple-carry addition lemmas.
3. **Track 1 — Size Architecture**: Output-recoverable non-restoring 128-bit square root:
   - Parametric `n`-stage restoring & non-restoring recurrences, inductive invariants,
     tight bit-width & sign-bit bounds, and two's-complement addend identity.
   - Native 6-LUT mask theorems for output-recoverable conditional add/sub, `a_lo_prev`-independent
     `S_k[4]` (`c_4`-eliminated!), Stage-4 6-LUT `q[60]` (`S_3[3]`-eliminated!), `c_5`/`S_6` bypass,
     and Stage-64 2-bit carry-only chain.
   - Reachable SDC sign-bit mutex (`!(akp1 && c_{k+1})` when `p = 1`), complete local carry-borrow
     invariant linking restoring `sqrt_base` to non-restoring `sqrt_size_opt`, and tight 32-LUT
     Stage-64 fanin lower bound.
4. **Track 2 — Depth Architecture**: 4-level even-exponent normalizer, Degree-4 piecewise
   Chebyshev (`K = 12`, `4096` bins, `bias_g10 = 711`) + Heron-Newton rounding theorems,
   split Carry-Save (`split = 36`) `mod 2^66` squaring & sign-bit rounding, and native 6-LUT
   arithmetic building blocks (`6:3` compressor, free-`CONST1` `7:3` compressor, `3:2` CSA,
   fused 3-row `(g, p)`, 3-way parallel prefix `(G, P)` + fused sum, Radix-4 Booth partial
   products, Carry-Save wrap-around correction, and Shannon-folded `c_55` final mux).
5. **Graphiti `≃_sync` Bridge Theorems**: Clean wrappers connecting to
   `RtlilAbstractor.checkLratEquiv_syncEquiv`, `RtlilAbstractor.three_phase_lift_opt_lower_syncEquiv`,
   `RtlilAbstractor.subblock_replace_under_inv_syncEquiv`, and
   `CombLogicOpt.combDag_syncEquiv_of_valid_spec`.

All proofs strictly adhere to Graphiti verification standards and depend exclusively
on standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).
-/

namespace Graphiti.RTLIL.SqrtIsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.Abstractor

/-! ## 1. Native `$lut` Semantics Helpers -/

/-- Extract single-bit evaluation of a Yosys `$lut` cell from `cellValid`. -/
theorem lut_eval_bit {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w mask a [y]) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsWAt (env t) w a).toNat := by
  simp only [cellValid, hsp, evalLut, evalBitsW_eq_evalBitsWAt] at hcv
  have h0 := congrArg BitVec.toNat (hcv t)
  simp only [evalBitsWAt, evalBitsNatAt, BitVec.toNat_ofNat] at h0 ⊢
  cases h1 : evalBitAt (env t) y <;>
    cases h2 : mask.testBit (evalBitsNatAt (env t) a % 2 ^ w) <;>
    simp [h1, h2] at h0 ⊢

/-- LSB-first 5-bit LUT address index. -/
@[simp] def lut5Idx (x0 x1 x2 x3 x4 : Bool) : Nat :=
  x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat + 16 * x4.toNat

/-- LSB-first 6-bit LUT address index. -/
@[simp] def lut6Idx (x0 x1 x2 x3 x4 x5 : Bool) : Nat :=
  x0.toNat + 2 * x1.toNat + 4 * x2.toNat + 8 * x3.toNat + 16 * x4.toNat + 32 * x5.toNat

private theorem evalBitsNatAt_lt (st : Nat → Bool) (bs : List Bit) :
    evalBitsNatAt st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons, Nat.pow_succ]
    cases evalBitAt st b <;> simp <;> omega

private theorem ite_bool_toNat (b : Bool) : (if b then 1 else 0) = b.toNat := by
  cases b <;> rfl

theorem evalBitsWAt_toNat_5 (st : Nat → Bool) (a0 a1 a2 a3 a4 : Bit) :
    (evalBitsWAt st 5 [a0, a1, a2, a3, a4]).toNat =
      lut5Idx (evalBitAt st a0) (evalBitAt st a1) (evalBitAt st a2)
        (evalBitAt st a3) (evalBitAt st a4) := by
  have hlt := evalBitsNatAt_lt st [a0, a1, a2, a3, a4]
  simp only [evalBitsWAt, BitVec.toNat_ofNat, List.length_cons, List.length_nil] at hlt ⊢
  rw [Nat.mod_eq_of_lt hlt]
  simp only [evalBitsNatAt, lut5Idx, ite_bool_toNat]
  omega

theorem evalBitsWAt_toNat_6 (st : Nat → Bool) (a0 a1 a2 a3 a4 a5 : Bit) :
    (evalBitsWAt st 6 [a0, a1, a2, a3, a4, a5]).toNat =
      lut6Idx (evalBitAt st a0) (evalBitAt st a1) (evalBitAt st a2)
        (evalBitAt st a3) (evalBitAt st a4) (evalBitAt st a5) := by
  have hlt := evalBitsNatAt_lt st [a0, a1, a2, a3, a4, a5]
  simp only [evalBitsWAt, BitVec.toNat_ofNat, List.length_cons, List.length_nil] at hlt ⊢
  rw [Nat.mod_eq_of_lt hlt]
  simp only [evalBitsNatAt, lut6Idx, ite_bool_toNat]
  omega

/-- Direct single-bit semantics for a native 5-LUT cell. -/
theorem lut5_eval_bit {env : NetEnv} {c : Cell} {mask : Nat} {a0 a1 a2 a3 a4 y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut 5 mask [a0, a1, a2, a3, a4] [y]) (t : Nat) :
    evalBitAt (env t) y =
      mask.testBit (lut5Idx (evalBitAt (env t) a0) (evalBitAt (env t) a1)
        (evalBitAt (env t) a2) (evalBitAt (env t) a3) (evalBitAt (env t) a4)) := by
  rw [lut_eval_bit hcv hsp t, evalBitsWAt_toNat_5]

/-- Direct single-bit semantics for a native 6-LUT cell. -/
theorem lut6_eval_bit {env : NetEnv} {c : Cell} {mask : Nat} {a0 a1 a2 a3 a4 a5 y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut 6 mask [a0, a1, a2, a3, a4, a5] [y]) (t : Nat) :
    evalBitAt (env t) y =
      mask.testBit (lut6Idx (evalBitAt (env t) a0) (evalBitAt (env t) a1)
        (evalBitAt (env t) a2) (evalBitAt (env t) a3) (evalBitAt (env t) a4)
        (evalBitAt (env t) a5)) := by
  rw [lut_eval_bit hcv hsp t, evalBitsWAt_toNat_6]

/-! ## 2. Core `Nat.sqrt`, Two's-Complement, and Ripple-Carry Addition Lemmas -/

/-- Uniqueness characterization of `Nat.sqrt`: `q^2 ≤ x < (q + 1)^2 → q = Nat.sqrt x`. -/
theorem eq_sqrt_of_bounds {x q : Nat} (hle : q * q ≤ x) (hlt : x < (q + 1) * (q + 1)) :
    q = Nat.sqrt x := by
  have hs1 : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  have hs2 : x < (Nat.sqrt x + 1) * (Nat.sqrt x + 1) := Nat.lt_succ_sqrt x
  by_cases hlt1 : q < Nat.sqrt x
  · have h1 : q + 1 ≤ Nat.sqrt x := by omega
    have h2 : (q + 1) * (q + 1) ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul h1 h1
    omega
  · by_cases hlt2 : Nat.sqrt x < q
    · have h1 : Nat.sqrt x + 1 ≤ q := by omega
      have h2 : (Nat.sqrt x + 1) * (Nat.sqrt x + 1) ≤ q * q := Nat.mul_le_mul h1 h1
      omega
    · omega

/-- If `x < b * b`, then `Nat.sqrt x < b`. -/
theorem sqrt_lt_of_lt_sq {x b : Nat} (h : x < b * b) : Nat.sqrt x < b := by
  have hs : Nat.sqrt x * Nat.sqrt x ≤ x := Nat.sqrt_le x
  by_cases hge : b ≤ Nat.sqrt x
  · have hmul : b * b ≤ Nat.sqrt x * Nat.sqrt x := Nat.mul_le_mul hge hge
    omega
  · omega

/-- `4 ^ n = 2 ^ n * 2 ^ n`. -/
theorem pow4_eq_pow2_sq (n : Nat) : 4 ^ n = 2 ^ n * 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ, ih]
    grind

/-- `4 ^ n = 2 ^ (2 * n)`. -/
theorem pow4_eq_pow2_two_mul (n : Nat) : 4 ^ n = 2 ^ (2 * n) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
    rw [Nat.pow_succ, h1, Nat.pow_succ, Nat.pow_succ, ih]
    omega

/-- If `a < 4 ^ n`, then `Nat.sqrt a < 2 ^ n`. -/
theorem sqrt_lt_pow2 {n a : Nat} (ha : a < 4 ^ n) : Nat.sqrt a < 2 ^ n := by
  apply sqrt_lt_of_lt_sq
  rw [← pow4_eq_pow2_sq]
  assumption

/-- `w`-bit signed two's-complement unsigned representation of `x : Int`. -/
@[simp] def twosComp (w : Nat) (x : Int) : Nat :=
  (x % ((2 ^ w : Nat) : Int)).toNat

/-- Sign bit of a `w`-bit two's-complement value in `[-2^(w-1), 2^(w-1))` equals `!decide (0 ≤ x)`. -/
theorem twosComp_signBit {w : Nat} {x : Int} (hw : 1 ≤ w)
    (hlo : -((2 ^ (w - 1) : Nat) : Int) ≤ x) (hhi : x < ((2 ^ (w - 1) : Nat) : Int)) :
    (twosComp w x).testBit (w - 1) = !decide (0 ≤ x) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    cases w with
    | zero => omega
    | succ k => simp [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ (w - 1) := Nat.two_pow_pos (w - 1)
  have hdiv : ∀ n : Nat, n < 2 ^ w → n.testBit (w - 1) = decide (2 ^ (w - 1) ≤ n) := by
    intro n hn
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hlt2 : n / 2 ^ (w - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
    have hq : n / 2 ^ (w - 1) = 0 ∨ n / 2 ^ (w - 1) = 1 := by
      cases h : n / 2 ^ (w - 1) with
      | zero => left; rfl
      | succ k =>
        cases k with
        | zero => right; rfl
        | succ _ => omega
    rcases hq with h0 | h1
    · have hdm := Nat.div_add_mod n (2 ^ (w - 1))
      have hml := Nat.mod_lt n hpos
      rw [h0] at hdm
      have hlt : n < 2 ^ (w - 1) := by omega
      simp [h0, Nat.not_le.mpr hlt]
    · have hdm := Nat.div_add_mod n (2 ^ (w - 1))
      rw [h1] at hdm
      have hge : 2 ^ (w - 1) ≤ n := by omega
      simp [h1, hge]
  have hmod_lt : twosComp w x < 2 ^ w := by
    simp only [twosComp]
    have hm1 : 0 ≤ x % ((2 ^ w : Nat) : Int) := Int.emod_nonneg x (by omega)
    have hm2 : x % ((2 ^ w : Nat) : Int) < ((2 ^ w : Nat) : Int) := Int.emod_lt_of_pos x (by omega)
    omega
  rw [hdiv (twosComp w x) hmod_lt]
  by_cases hx : 0 ≤ x
  · have hmod : x % ((2 ^ w : Nat) : Int) = x := Int.emod_eq_of_lt hx (by omega)
    have hval : (x % (2 : Int) ^ w).toNat < 2 ^ (w - 1) := by
      have h1 : (x % ((2 ^ w : Nat) : Int)).toNat < 2 ^ (w - 1) := by rw [hmod]; omega
      simpa using h1
    simp only [hx, decide_true, Bool.not_true, twosComp]
    simpa [Nat.not_le.mpr hval] using (rfl : false = false)
  · have hmod : x % ((2 ^ w : Nat) : Int) = x + ((2 ^ w : Nat) : Int) := by
      have h1 : (x + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) = x % ((2 ^ w : Nat) : Int) := by
        simp [Int.add_emod_right]
      rw [← h1]
      apply Int.emod_eq_of_lt <;> omega
    have hval : 2 ^ (w - 1) ≤ (x % (2 : Int) ^ w).toNat := by
      have h1 : 2 ^ (w - 1) ≤ (x % ((2 ^ w : Nat) : Int)).toNat := by rw [hmod]; omega
      simpa using h1
    simp only [hx, decide_false, Bool.not_false, twosComp]
    simpa [hval] using (rfl : true = true)

/-- 3-input Boolean majority (carry-out of a full adder). -/
@[simp] def boolMaj (a b c : Bool) : Bool :=
  (a && b) || (a && c) || (b && c)

/-- Ripple carry into bit position `j` of unsigned binary addition `a + b`. -/
@[simp] def rippleCarry (a b : Nat) : Nat → Bool
  | 0     => false
  | j + 1 => boolMaj (a.testBit j) (b.testBit j) (rippleCarry a b j)

private theorem nat_mod_pow2_succ (x j : Nat) :
    x % 2 ^ (j + 1) = x % 2 ^ j + 2 ^ j * (x.testBit j).toNat := by
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
  have htb : (x.testBit j).toNat = (x / 2 ^ j) % 2 := by
    rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    have hm : (x / 2 ^ j) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (x / 2 ^ j) % 2 with
    | zero => simp
    | succ k =>
      cases k with
      | zero => simp
      | succ _ => omega
  rw [htb, hpow, Nat.mod_mul]

/-- Carry into bit `j` of `a + b` equals `(a % 2^j + b % 2^j) / 2^j`. -/
theorem add_div_pow2_eq (a b j : Nat) :
    (a % 2 ^ j + b % 2 ^ j) / 2 ^ j = (rippleCarry a b j).toNat := by
  induction j with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have ha := nat_mod_pow2_succ a k
    have hb := nat_mod_pow2_succ b k
    have hdm := Nat.div_add_mod (a % 2 ^ k + b % 2 ^ k) (2 ^ k)
    have hml : (a % 2 ^ k + b % 2 ^ k) % 2 ^ k < 2 ^ k := Nat.mod_lt _ hpos
    rw [ih] at hdm
    have hsum : a % 2 ^ (k + 1) + b % 2 ^ (k + 1) =
        (a % 2 ^ k + b % 2 ^ k) % 2 ^ k +
        2 ^ k * ((a.testBit k).toNat + (b.testBit k).toNat + (rippleCarry a b k).toNat) := by
      rw [ha, hb]; grind
    rw [hsum, hpow]
    have hstep :
        ((a % 2 ^ k + b % 2 ^ k) % 2 ^ k +
          2 ^ k * ((a.testBit k).toNat + (b.testBit k).toNat + (rippleCarry a b k).toNat)) /
          (2 * 2 ^ k) =
        ((a.testBit k).toNat + (b.testBit k).toNat + (rippleCarry a b k).toNat) / 2 := by
      have h1 : 2 * 2 ^ k = 2 ^ k * 2 := by omega
      rw [h1, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hpos,
          Nat.div_eq_of_lt hml, Nat.zero_add]
    rw [hstep]
    simp only [rippleCarry]
    cases a.testBit k <;> cases b.testBit k <;> cases rippleCarry a b k <;> decide

/-- Exact bit `j` of unsigned binary addition `a + b`. -/
theorem add_testBit_eq (a b j : Nat) :
    (a + b).testBit j = ((a.testBit j ^^ b.testBit j) ^^ rippleCarry a b j) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := by rw [Nat.pow_succ]
  have ha := nat_mod_pow2_succ a j
  have hb := nat_mod_pow2_succ b j
  have hdm := Nat.div_add_mod (a % 2 ^ j + b % 2 ^ j) (2 ^ j)
  have hml : (a % 2 ^ j + b % 2 ^ j) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
  rw [add_div_pow2_eq] at hdm
  have hmod_eq : (a + b) % 2 ^ (j + 1) = (a % 2 ^ (j + 1) + b % 2 ^ (j + 1)) % 2 ^ (j + 1) := by
    rw [Nat.add_mod]
  have hbit : ((a + b).testBit j).toNat = ((a + b) % 2 ^ (j + 1)) / 2 ^ j := by
    rw [nat_mod_pow2_succ (a + b) j, Nat.add_mul_div_left _ _ hpos,
        Nat.div_eq_of_lt (Nat.mod_lt _ hpos), Nat.zero_add]
  have hsum : a % 2 ^ (j + 1) + b % 2 ^ (j + 1) =
      (a % 2 ^ j + b % 2 ^ j) % 2 ^ j +
      2 ^ j * ((a.testBit j).toNat + (b.testBit j).toNat + (rippleCarry a b j).toNat) := by
    rw [ha, hb]; grind
  have hdiv : ((a + b) % 2 ^ (j + 1)) / 2 ^ j =
      ((a.testBit j).toNat + (b.testBit j).toNat + (rippleCarry a b j).toNat) % 2 := by
    rw [hmod_eq, hsum, hpow]
    set r := (a % 2 ^ j + b % 2 ^ j) % 2 ^ j
    set s := (a.testBit j).toNat + (b.testBit j).toNat + (rippleCarry a b j).toNat
    have hrem : (r + 2 ^ j * s) % (2 ^ j * 2) = r + 2 ^ j * (s % 2) := by
      have hs : s = 2 * (s / 2) + s % 2 := by omega
      have hrewrite : r + 2 ^ j * s = (r + 2 ^ j * (s % 2)) + (2 ^ j * 2) * (s / 2) := by grind
      rw [hrewrite, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt
      have hm : s % 2 < 2 := Nat.mod_lt _ (by omega)
      cases hs2 : s % 2 with
      | zero => simp; omega
      | succ m =>
        cases m with
        | zero => simp; omega
        | succ _ => omega
    rw [hrem, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hml, Nat.zero_add]
  have hfinal : ((a + b).testBit j).toNat =
      (((a.testBit j ^^ b.testBit j) ^^ rippleCarry a b j)).toNat := by
    rw [hbit, hdiv]
    cases a.testBit j <;> cases b.testBit j <;> cases rippleCarry a b j <;> decide
  cases h1 : (a + b).testBit j <;>
    cases h2 : ((a.testBit j ^^ b.testBit j) ^^ rippleCarry a b j) <;>
    simp [h1, h2] at hfinal ⊢

/-- Exact bit `j < w` of modular binary addition `(a + b) % 2^w`. -/
theorem add_mod_pow2_testBit_eq (a b w j : Nat) (hj : j < w) :
    ((a + b) % 2 ^ w).testBit j = ((a.testBit j ^^ b.testBit j) ^^ rippleCarry a b j) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hj, Bool.true_and, add_testBit_eq]

/-! ## 3. Track 1 — Size Architecture (Output-Recoverable Non-Restoring 128-bit Square Root) -/

/-- One restoring digit-by-digit square-root step consuming 2 input bits `pair ∈ {0,1,2,3}`. -/
@[simp] def restStep (st : Nat × Nat) (pair : Nat) : Nat × Nat :=
  let (q, r) := st
  let trial := 4 * r + pair
  if 4 * q + 1 ≤ trial then (2 * q + 1, trial - (4 * q + 1)) else (2 * q, trial)

/-- Run `k` steps of restoring square root on an `n`-pair (`2n`-bit) input `a`. -/
def restRun (n a : Nat) : Nat → Nat × Nat
  | 0     => (0, 0)
  | k + 1 => restStep (restRun n a k) ((a / 4 ^ (n - (k + 1))) % 4)

/-- Parametric `n`-pair restoring integer square root. -/
def restoringSqrt (n a : Nat) : Nat := (restRun n a n).1

private theorem prefix_step_eq (n a k : Nat) (hk : k < n) :
    a / 4 ^ (n - (k + 1)) = 4 * (a / 4 ^ (n - k)) + (a / 4 ^ (n - (k + 1))) % 4 := by
  have heq : n - k = (n - (k + 1)) + 1 := by omega
  have hpow : 4 ^ (n - k) = 4 ^ (n - (k + 1)) * 4 := by rw [heq, Nat.pow_succ]
  rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (a / 4 ^ (n - (k + 1))) 4
  omega

/-- Inductive invariant of the restoring square-root recurrence for all `k ≤ n`. -/
theorem restRun_inv (n a k : Nat) (ha : a < 4 ^ n) (hk : k ≤ n) :
    let st := restRun n a k
    let x := a / 4 ^ (n - k)
    st.1 = Nat.sqrt x ∧ st.2 = x - st.1 * st.1 ∧
    st.1 * st.1 ≤ x ∧ x < (st.1 + 1) * (st.1 + 1) := by
  induction k with
  | zero =>
    have hx : a / 4 ^ n = 0 := Nat.div_eq_of_lt ha
    simp [restRun, hx]
    decide
  | succ j ih =>
    have hjlt : j < n := by omega
    have hprev := ih (by omega)
    rcases hprev with ⟨_, hr, hlo, hhi⟩
    set q := (restRun n a j).1
    set r := (restRun n a j).2
    set xPrev := a / 4 ^ (n - j)
    set pair := (a / 4 ^ (n - (j + 1))) % 4
    set xCur := a / 4 ^ (n - (j + 1))
    have hpair : pair < 4 := Nat.mod_lt _ (by omega)
    have hxCur : xCur = 4 * xPrev + pair := prefix_step_eq n a j hjlt
    have htrial : 4 * r + pair = xCur - (2 * q) * (2 * q) := by grind
    have h4q : (2 * q) * (2 * q) ≤ xCur := by grind
    have h4hi : xCur < (2 * q + 2) * (2 * q + 2) := by grind
    simp only [restRun, restStep]
    by_cases hcmp : 4 * q + 1 ≤ 4 * r + pair
    · simp only [q, r, pair] at hcmp
      simp only [hcmp, ↓reduceIte]
      have hlo' : (2 * q + 1) * (2 * q + 1) ≤ xCur := by grind
      have hhi' : xCur < (2 * q + 1 + 1) * (2 * q + 1 + 1) := by grind
      have hr' : 4 * r + pair - (4 * q + 1) = xCur - (2 * q + 1) * (2 * q + 1) := by grind
      refine ⟨eq_sqrt_of_bounds hlo' hhi', hr', hlo', hhi'⟩
    · simp only [q, r, pair] at hcmp
      simp only [hcmp, ↓reduceIte]
      have hhi' : xCur < (2 * q + 1) * (2 * q + 1) := by grind
      refine ⟨eq_sqrt_of_bounds h4q hhi', htrial, h4q, hhi'⟩

/-- Restoring `n`-step square root computes `Nat.sqrt a` for all `a < 4^n`. -/
theorem restoringSqrt_eq_sqrt (n a : Nat) (ha : a < 4 ^ n) :
    restoringSqrt n a = Nat.sqrt a := by
  have h := restRun_inv n a n ha (Nat.le_refl n)
  simpa [restoringSqrt] using h.1

/-- Specialized 128-bit restoring square root theorem. -/
theorem restoringSqrt_64_eq_sqrt (a : Nat) (ha : a < 2 ^ 128) :
    restoringSqrt 64 a = Nat.sqrt a := by
  apply restoringSqrt_eq_sqrt 64 a
  have hpow : 4 ^ 64 = 2 ^ 128 := by decide
  omega

/-- One non-restoring signed square-root step on `(Q_{k-1}, S_{k-1})` consuming 2 input bits `pair`. -/
@[simp] def nonRestStep (st : Nat × Int) (pair : Nat) : Nat × Int :=
  let (q, s) := st
  let p := decide (0 ≤ s)
  let s' : Int := 4 * s + (pair : Int) + (if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3))
  let qbit := decide (0 ≤ s')
  (2 * q + (if qbit then 1 else 0), s')

/-- Run `k` steps of the non-restoring signed square-root recurrence on an `n`-pair input `a`. -/
def nonRestRun (n a : Nat) : Nat → Nat × Int
  | 0     => (0, 0)
  | k + 1 => nonRestStep (nonRestRun n a k) ((a / 4 ^ (n - (k + 1))) % 4)

/-- Parametric `n`-pair non-restoring integer square root. -/
def nonRestoringSqrt (n a : Nat) : Nat := (nonRestRun n a n).1

/-- Core inductive invariant of the non-restoring recurrence for ALL `k ≤ n`:
    1. `Q_k = Nat.sqrt (a / 4^(n - k))`
    2. `Q_k < 2^k`
    3. `S_k = if S_k ≥ 0 then X_k - Q_k^2 else X_k - (Q_k + 1)^2`. -/
theorem nonRestRun_inv (n a k : Nat) (ha : a < 4 ^ n) (hk : k ≤ n) :
    let st := nonRestRun n a k
    let x := a / 4 ^ (n - k)
    st.1 = Nat.sqrt x ∧ st.1 < 2 ^ k ∧
    st.2 = if decide (0 ≤ st.2) then (x : Int) - (st.1 : Int) * (st.1 : Int)
           else (x : Int) - ((st.1 + 1 : Nat) : Int) * ((st.1 + 1 : Nat) : Int) := by
  induction k with
  | zero =>
    have hx : a / 4 ^ n = 0 := Nat.div_eq_of_lt ha
    simp [nonRestRun, hx]
    decide
  | succ j ih =>
    have hjlt : j < n := by omega
    have hprev := ih (by omega)
    rcases hprev with ⟨hqPrev, hqLt, hsPrev⟩
    set q := (nonRestRun n a j).1
    set s := (nonRestRun n a j).2
    set xPrev := a / 4 ^ (n - j)
    set pair := (a / 4 ^ (n - (j + 1))) % 4
    set xCur := a / 4 ^ (n - (j + 1))
    have hpair : pair < 4 := Nat.mod_lt _ (by omega)
    have hxCur : xCur = 4 * xPrev + pair := prefix_step_eq n a j hjlt
    have hloPrev : q * q ≤ xPrev := by rw [hqPrev]; apply Nat.sqrt_le
    have hhiPrev : xPrev < (q + 1) * (q + 1) := by rw [hqPrev]; apply Nat.lt_succ_sqrt
    have hstepS :
        4 * s + (pair : Int) + (if decide (0 ≤ s) then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3)) =
        (xCur : Int) - ((2 * q + 1 : Nat) : Int) * ((2 * q + 1 : Nat) : Int) := by
      by_cases hp : 0 ≤ s
      · simp only [hp, decide_true, ↓reduceIte] at hsPrev ⊢
        rw [hsPrev, hxCur]; push_cast; grind
      · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at hsPrev ⊢
        rw [hsPrev, hxCur]; push_cast; grind
    simp only [nonRestRun, nonRestStep]
    simp only [q, s, pair] at hstepS
    simp only [hstepS]
    have hpow2 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    by_cases hs' : 0 ≤ (xCur : Int) - ((2 * (nonRestRun n a j).1 + 1 : Nat) : Int) * ((2 * (nonRestRun n a j).1 + 1 : Nat) : Int)
    · simp only [hs', decide_true, ↓reduceIte]
      rw [← Int.natCast_mul] at hs'
      have hlo' : (2 * (nonRestRun n a j).1 + 1) * (2 * (nonRestRun n a j).1 + 1) ≤ xCur := by omega
      have hhi' : xCur < (2 * (nonRestRun n a j).1 + 1 + 1) * (2 * (nonRestRun n a j).1 + 1 + 1) := by
        change xCur < (2 * q + 1 + 1) * (2 * q + 1 + 1); grind
      refine ⟨eq_sqrt_of_bounds hlo' hhi', by omega, trivial⟩
    · simp only [hs', decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [← Int.natCast_mul] at hs'
      have hlo' : (2 * (nonRestRun n a j).1) * (2 * (nonRestRun n a j).1) ≤ xCur := by
        change (2 * q) * (2 * q) ≤ xCur; grind
      have hhi' : xCur < (2 * (nonRestRun n a j).1 + 1) * (2 * (nonRestRun n a j).1 + 1) := by omega
      refine ⟨eq_sqrt_of_bounds hlo' hhi', by omega, trivial⟩

/-- Every step `k + 1` satisfies the closed-form `S_{k+1} = X_{k+1} - (2*Q_k + 1)^2`. -/
theorem nonRestRun_step_sq_eq (n a k : Nat) (ha : a < 4 ^ n) (hk : k < n) :
    (nonRestRun n a (k + 1)).2 =
      ((a / 4 ^ (n - (k + 1)) : Nat) : Int) -
      ((2 * (nonRestRun n a k).1 + 1 : Nat) : Int) * ((2 * (nonRestRun n a k).1 + 1 : Nat) : Int) := by
  have hprev := nonRestRun_inv n a k ha (by omega)
  have hsPrev := hprev.2.2
  have hxCur : a / 4 ^ (n - (k + 1)) = 4 * (a / 4 ^ (n - k)) + (a / 4 ^ (n - (k + 1))) % 4 :=
    prefix_step_eq n a k hk
  simp only [nonRestRun, nonRestStep]
  by_cases hp : 0 ≤ (nonRestRun n a k).2
  · simp only [hp, decide_true, ↓reduceIte] at hsPrev ⊢
    rw [hsPrev, hxCur]; push_cast; grind
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at hsPrev ⊢
    rw [hsPrev, hxCur]; push_cast; grind

/-- Exact bridge between restoring state `(Q_k, R_k)` and non-restoring state `(Q_k, S_k)`:
    `S_k = if q_k then R_k else R_k - (2*Q_k + 1)`. -/
theorem nonRestRun_bridge_restRun (n a k : Nat) (ha : a < 4 ^ n) (hk : k ≤ n) :
    (nonRestRun n a k).1 = (restRun n a k).1 ∧
    (nonRestRun n a k).2 =
      if decide (0 ≤ (nonRestRun n a k).2) then ((restRun n a k).2 : Int)
      else ((restRun n a k).2 : Int) - (2 * ((restRun n a k).1 : Int) + 1) := by
  have hn := nonRestRun_inv n a k ha hk
  have hr := restRun_inv n a k ha hk
  have hq : (nonRestRun n a k).1 = (restRun n a k).1 := by rw [hn.1, hr.1]
  refine ⟨hq, ?_⟩
  have hs := hn.2.2
  have hrem : (restRun n a k).2 = a / 4 ^ (n - k) - (restRun n a k).1 * (restRun n a k).1 := hr.2.1
  have hle : (restRun n a k).1 * (restRun n a k).1 ≤ a / 4 ^ (n - k) := hr.2.2.1
  by_cases hp : 0 ≤ (nonRestRun n a k).2
  · simp only [hp, decide_true, ↓reduceIte] at hs ⊢
    rw [hs, hq, hrem]; omega
  · simp only [hp, decide_false, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    rw [hs, hq, hrem]; push_cast; grind

/-- Exact tight signed bit-width bound on `S_k` for all `1 ≤ k ≤ n`:
    `-(2^{k+1} - 3) ≤ S_k ≤ 2^{k+1} - 2`. -/
theorem nonRestRun_bounds (n a k : Nat) (ha : a < 4 ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    -(((2 ^ (k + 1) : Nat) : Int) - 3) ≤ (nonRestRun n a k).2 ∧
    (nonRestRun n a k).2 ≤ ((2 ^ (k + 1) : Nat) : Int) - 2 := by
  cases k with
  | zero => omega
  | succ j =>
    have hstep := nonRestRun_step_sq_eq n a j ha (by omega)
    have hprev := nonRestRun_inv n a j ha (by omega)
    have hcur := nonRestRun_inv n a (j + 1) ha hkn
    set qPrev := (nonRestRun n a j).1
    set qCur := (nonRestRun n a (j + 1)).1
    set sCur := (nonRestRun n a (j + 1)).2
    set xCur := a / 4 ^ (n - (j + 1))
    have hqPrevLt : qPrev < 2 ^ j := hprev.2.1
    have hqCurLt : qCur < 2 ^ (j + 1) := hcur.2.1
    have hloCur : qCur * qCur ≤ xCur := by
      change (nonRestRun n a (j + 1)).1 * (nonRestRun n a (j + 1)).1 ≤ xCur
      rw [hcur.1]; apply Nat.sqrt_le
    have hhiCur : xCur < (qCur + 1) * (qCur + 1) := by
      change xCur < ((nonRestRun n a (j + 1)).1 + 1) * ((nonRestRun n a (j + 1)).1 + 1)
      rw [hcur.1]; apply Nat.lt_succ_sqrt
    have hpow : 2 ^ (j + 2) = 4 * 2 ^ j := by rw [Nat.pow_succ, Nat.pow_succ]; omega
    have hpow1 : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
    have hpos : 1 ≤ 2 ^ j := Nat.two_pow_pos j
    have hloPrev : (2 * qPrev) * (2 * qPrev) ≤ xCur := by
      have hxP : xCur = 4 * (a / 4 ^ (n - j)) + (a / 4 ^ (n - (j + 1))) % 4 :=
        prefix_step_eq n a j (by omega)
      have hsqP : qPrev * qPrev ≤ a / 4 ^ (n - j) := by
        change (nonRestRun n a j).1 * (nonRestRun n a j).1 ≤ a / 4 ^ (n - j)
        rw [hprev.1]; apply Nat.sqrt_le
      grind
    constructor
    · -- Lower bound: `S_{j+1} = X_{j+1} - (2*Q_j + 1)^2 ≥ (2*Q_j)^2 - (2*Q_j + 1)^2 = -(4*Q_j + 1) ≥ -(4*(2^j - 1) + 1) = -(2^{j+2} - 3)`
      rw [hstep]
      have h1 : (((2 * qPrev) * (2 * qPrev) : Nat) : Int) ≤ (xCur : Int) := Int.ofNat_le.mpr hloPrev
      have h2 : (qPrev : Int) ≤ ((2 ^ j : Nat) : Int) - 1 := by omega
      have hpow' : ((2 ^ (j + 1 + 1) : Nat) : Int) = 4 * ((2 ^ j : Nat) : Int) := by omega
      push_cast at h1 ⊢; grind
    · -- Upper bound: `S_{j+1} ≤ X_{j+1} - Q_{j+1}^2 ≤ 2*Q_{j+1} ≤ 2*(2^{j+1} - 1) = 2^{j+2} - 2`
      have hs := hcur.2.2
      by_cases hp : 0 ≤ (nonRestRun n a (j + 1)).2
      · simp only [hp, decide_true, ↓reduceIte] at hs
        have h1 : (xCur : Int) ≤ (((qCur + 1) * (qCur + 1) : Nat) : Int) - 1 := by
          have : xCur + 1 ≤ (qCur + 1) * (qCur + 1) := hhiCur
          omega
        have h2 : (qCur : Int) ≤ ((2 ^ (j + 1) : Nat) : Int) - 1 := by omega
        have hpow' : ((2 ^ (j + 1 + 1) : Nat) : Int) = 2 * ((2 ^ (j + 1) : Nat) : Int) := by omega
        change (nonRestRun n a (j + 1)).2 ≤ _
        rw [hs]; push_cast at h1 ⊢; grind
      · have hpow' : ((2 ^ (j + 1 + 1) : Nat) : Int) ≥ 4 := by omega
        omega

/-- Sign bit `(k + 1)` of `(k + 2)`-bit two's-complement `S_k` equals `!decide (0 ≤ S_k)`. -/
theorem nonRestRun_signBit (n a k : Nat) (ha : a < 4 ^ n) (hk : k ≤ n) :
    (twosComp (k + 2) (nonRestRun n a k).2).testBit (k + 1) =
      !decide (0 ≤ (nonRestRun n a k).2) := by
  have h1 : k + 2 - 1 = k + 1 := by omega
  have hsb := @twosComp_signBit (k + 2) (nonRestRun n a k).2 (by omega)
  rw [h1] at hsb
  apply hsb
  · cases k with
    | zero => simp [nonRestRun]
    | succ j =>
      have hb := nonRestRun_bounds n a (j + 1) ha (by omega) hk
      omega
  · cases k with
    | zero => simp [nonRestRun]
    | succ j =>
      have hb := nonRestRun_bounds n a (j + 1) ha (by omega) hk
      omega

/-- For all `1 ≤ k ≤ n`, the LSB `Q_k[0]` equals the sign bit `q_k = decide (0 ≤ S_k)`. -/
theorem nonRestRun_lsb_eq_sign (n a k : Nat) (ha : a < 4 ^ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (nonRestRun n a k).1.testBit 0 = decide (0 ≤ (nonRestRun n a k).2) := by
  cases k with
  | zero => omega
  | succ j =>
    simp only [nonRestRun, nonRestStep]
    set s' : Int := 4 * (nonRestRun n a j).2 + (((a / 4 ^ (n - (j + 1))) % 4 : Nat) : Int) +
      if decide (0 ≤ (nonRestRun n a j).2) then -(4 * ((nonRestRun n a j).1 : Int) + 1)
      else 4 * ((nonRestRun n a j).1 : Int) + 3
    change (2 * (nonRestRun n a j).1 + if decide (0 ≤ s') then 1 else 0).testBit 0 = decide (0 ≤ s')
    rw [Nat.testBit_zero]
    cases decide (0 ≤ s') <;> simp

/-- End-to-end parametric correctness: `nonRestoringSqrt n a = Nat.sqrt a` for all `a < 4^n`. -/
theorem nonRestoringSqrt_eq_sqrt (n a : Nat) (ha : a < 4 ^ n) :
    nonRestoringSqrt n a = Nat.sqrt a := by
  have h := nonRestRun_inv n a n ha (Nat.le_refl n)
  simpa [nonRestoringSqrt] using h.1

/-- End-to-end 128-bit non-restoring square-root correctness (`n = 64`, `a < 2^128`). -/
theorem nonRestoringSqrt_64_eq_sqrt (a : Nat) (ha : a < 2 ^ 128) :
    nonRestoringSqrt 64 a = Nat.sqrt a := by
  apply nonRestoringSqrt_eq_sqrt 64 a
  have hpow : 4 ^ 64 = 2 ^ 128 := by decide
  omega

/-! ### Track 1 Two's-Complement Addend Identity & Bitwise Stage Recurrence -/

/-- Unsigned `w`-bit addend `B_k` representing `if p then -(4*q + 1) else (4*q + 3)` mod `2^w`:
    since `-(4*q + 1) ≡ 4*(~q) + 3 (mod 2^w)`, both branches share `B_k[1:0] = 3` and zero carry-in! -/
@[simp] def nonRestAddend (w q : Nat) (p : Bool) : Nat :=
  if p then 4 * (2 ^ (w - 2) - 1 - q) + 3 else 4 * q + 3

/-- Two's-complement modular equivalence: `-(4*q + 1) ≡ 4*(~q) + 3 (mod 2^w)`. -/
theorem nonRestAddend_mod_eq (w q : Nat) (p : Bool) (hw : 2 ≤ w) (hq : q < 2 ^ (w - 2)) :
    (((if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3)) % ((2 ^ w : Nat) : Int)).toNat) =
      nonRestAddend w q p := by
  have hpow : 2 ^ w = 4 * 2 ^ (w - 2) := by
    have : w = (w - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.pow_succ]
    omega
  cases p
  · simp only [Bool.false_eq_true, ↓reduceIte, nonRestAddend]
    have hmod : (4 * (q : Int) + 3) % ((2 ^ w : Nat) : Int) = 4 * (q : Int) + 3 := by
      apply Int.emod_eq_of_lt <;> omega
    rw [hmod]; omega
  · simp only [↓reduceIte, nonRestAddend]
    have hmod : (-(4 * (q : Int) + 1)) % ((2 ^ w : Nat) : Int) =
        ((2 ^ w : Nat) : Int) - (4 * (q : Int) + 1) := by
      have h1 : (-(4 * (q : Int) + 1) + ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int) =
          (-(4 * (q : Int) + 1)) % ((2 ^ w : Nat) : Int) := by simp [Int.add_emod_right]
      rw [← h1]
      have h2 : -(4 * (q : Int) + 1) + ((2 ^ w : Nat) : Int) = ((2 ^ w : Nat) : Int) - (4 * (q : Int) + 1) := by omega
      rw [h2]
      apply Int.emod_eq_of_lt <;> omega
    rw [hmod]; omega

private theorem testBit_complement_sub (m q i : Nat) (hq : q < 2 ^ m) (hi : i < m) :
    (2 ^ m - 1 - q).testBit i = !q.testBit i := by
  have hsum : (2 ^ m - 1 - q) + q = 2 ^ m - 1 := by omega
  have hsub_lt : 2 ^ m - 1 - q < 2 ^ m := by omega
  have hcarry : ∀ j ≤ m, rippleCarry (2 ^ m - 1 - q) q j = false := by
    intro j hj
    induction j with
    | zero => rfl
    | succ r ih =>
      have hc0 := ih (by omega)
      have hbit := add_testBit_eq (2 ^ m - 1 - q) q r
      rw [hsum, hc0] at hbit
      have h1 : (2 ^ m - 1).testBit r = true := by
        rw [Nat.testBit_two_pow_sub_one]; simp; omega
      rw [h1] at hbit
      simp only [rippleCarry, hc0]
      cases ha : (2 ^ m - 1 - q).testBit r <;> cases hb : q.testBit r <;> simp [ha, hb] at hbit ⊢
  have hbit := add_testBit_eq (2 ^ m - 1 - q) q i
  rw [hsum, hcarry i (by omega)] at hbit
  have h1 : (2 ^ m - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]; simp; omega
  rw [h1] at hbit
  cases ha : (2 ^ m - 1 - q).testBit i <;> cases hb : q.testBit i <;> simp [ha, hb] at hbit ⊢

private theorem testBit_four_mul_add_three (x j : Nat) :
    (4 * x + 3).testBit 0 = true ∧
    (4 * x + 3).testBit 1 = true ∧
    (2 ≤ j → (4 * x + 3).testBit j = x.testBit (j - 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.testBit_zero]; simp; omega
  · rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]; simp; omega
  · intro hj
    have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
      have : j = (j - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.pow_succ]
      omega
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow]
    have hdiv : (4 * x + 3) / (4 * 2 ^ (j - 2)) = x / 2 ^ (j - 2) := by
      rw [← Nat.div_div_eq_div_mul]
      have h1 : (4 * x + 3) / 4 = x := by omega
      rw [h1]
    rw [hdiv]

/-- Exact bit specification of the conditional addend `B_k`:
    - `B_k[0] = 1`, `B_k[1] = 1`
    - `B_k[j] = Q[j - 2] ^^ p` for all `2 ≤ j < w`
    - Whenever `Q[0] = p` (true for every stage `k ≥ 2`), `B_k[2] = 0`! -/
theorem nonRestAddend_bits (w q : Nat) (p : Bool) (hw : 3 ≤ w) (hq : q < 2 ^ (w - 2)) :
    (nonRestAddend w q p).testBit 0 = true ∧
    (nonRestAddend w q p).testBit 1 = true ∧
    (q.testBit 0 = p → (nonRestAddend w q p).testBit 2 = false) ∧
    (∀ j, 2 ≤ j → j < w → (nonRestAddend w q p).testBit j = (q.testBit (j - 2) ^^ p)) := by
  have hbits : ∀ j, 2 ≤ j → j < w → (nonRestAddend w q p).testBit j = (q.testBit (j - 2) ^^ p) := by
    intro j hj1 hj2
    cases p
    · simp only [nonRestAddend, Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      apply (testBit_four_mul_add_three q j).2.2 hj1
    · simp only [nonRestAddend, ↓reduceIte, Bool.xor_true]
      rw [(testBit_four_mul_add_three _ j).2.2 hj1]
      apply testBit_complement_sub (w - 2) q (j - 2) hq (by omega)
  refine ⟨?_, ?_, ?_, hbits⟩
  · cases p <;> simp only [nonRestAddend, Bool.false_eq_true, ↓reduceIte] <;> apply (testBit_four_mul_add_three _ 0).1
  · cases p <;> simp only [nonRestAddend, Bool.false_eq_true, ↓reduceIte] <;> apply (testBit_four_mul_add_three _ 0).2.1
  · intro h0
    rw [hbits 2 (by omega) (by omega), h0]
    cases p <;> rfl

/-- Exact `(k + 3)`-bit unsigned modular stage equation:
    `twosComp (k + 3) S_{k+1} = ((4 * twosComp (k + 1) S_k + pair) % 2^(k+3) + B_{k+1}) % 2^(k+3)`. -/
theorem nonRest_twosComp_step_eq (n a k : Nat) (ha : a < 4 ^ n) (hk : k < n) :
    let sPrev := twosComp (k + 1) (nonRestRun n a k).2
    let qPrev := (nonRestRun n a k).1
    let p := decide (0 ≤ (nonRestRun n a k).2)
    let pair := (a / 4 ^ (n - (k + 1))) % 4
    let Ak := (4 * sPrev + pair) % 2 ^ (k + 3)
    let Bk := nonRestAddend (k + 3) qPrev p
    twosComp (k + 3) (nonRestRun n a (k + 1)).2 = (Ak + Bk) % 2 ^ (k + 3) := by
  dsimp only
  have hprev := nonRestRun_inv n a k ha (by omega)
  have hqLt : (nonRestRun n a k).1 < 2 ^ (k + 1) := by
    have : (nonRestRun n a k).1 < 2 ^ k := hprev.2.1
    have : 2 ^ k < 2 ^ (k + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos k; omega
    omega
  set s := (nonRestRun n a k).2
  set q := (nonRestRun n a k).1
  set p := decide (0 ≤ s)
  set pair := (a / 4 ^ (n - (k + 1))) % 4
  set W := k + 3
  have hW : 2 ≤ W := by omega
  have hW2 : W - 2 = k + 1 := by omega
  have hB : nonRestAddend W q p =
      (((if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3)) % ((2 ^ W : Nat) : Int)).toNat) := by
    symm
    apply nonRestAddend_mod_eq W q p hW
    rw [hW2]; assumption
  have hpowW : ((2 ^ W : Nat) : Int) = 4 * ((2 ^ (k + 1) : Nat) : Int) := by
    have h1 : 2 ^ W = 4 * 2 ^ (k + 1) := by
      have h2 : W = (k + 1) + 2 := by omega
      rw [h2, Nat.pow_succ, Nat.pow_succ]; omega
    omega
  have h4s : (4 * ((twosComp (k + 1) s : Nat) : Int)) % ((2 ^ W : Nat) : Int) =
      (4 * s) % ((2 ^ W : Nat) : Int) := by
    have hm1 : 0 ≤ s % ((2 ^ (k + 1) : Nat) : Int) := Int.emod_nonneg s (by omega)
    have hto : ((twosComp (k + 1) s : Nat) : Int) = s % ((2 ^ (k + 1) : Nat) : Int) := by
      simp only [twosComp]; omega
    rw [hto, hpowW, Int.mul_emod_mul_of_pos _ _ (by omega), Int.mul_emod_mul_of_pos _ _ (by omega)]
    simp [Int.emod_emod]
  have hmod_int :
      ((4 * s + (pair : Int) + (if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3))) % ((2 ^ W : Nat) : Int)) =
      ((((4 * twosComp (k + 1) s + pair) % 2 ^ W + nonRestAddend W q p) % 2 ^ W : Nat) : Int) := by
    set d : Int := if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3)
    have hd_nn : 0 ≤ d % ((2 ^ W : Nat) : Int) := Int.emod_nonneg d (by omega)
    have hB_int : ((nonRestAddend W q p : Nat) : Int) = d % ((2 ^ W : Nat) : Int) := by
      rw [hB]; omega
    conv_rhs =>
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, hB_int,
          Int.natCast_add, Int.natCast_mul]
    simp only [Int.add_emod, Int.emod_emod]
    rw [show ((4 : Nat) : Int) = 4 from rfl, h4s]
  simp only [twosComp, nonRestRun, nonRestStep]
  change ((4 * s + (pair : Int) + (if p then -(4 * (q : Int) + 1) else (4 * (q : Int) + 3))) % ((2 ^ W : Nat) : Int)).toNat =
    ((4 * twosComp (k + 1) s + pair) % 2 ^ W + nonRestAddend W q p) % 2 ^ W
  rw [hmod_int]
  rfl

/-! ### Track 1 Native 6-LUT Mask Theorems (Size Architecture) -/

/-- Output-recoverable carry: `c_j = maj(A_{j-1}, B_{j-1}, A_{j-1} ^^ B_{j-1} ^^ s_{j-1})`. -/
@[simp] def recoverCarry (a b s : Bool) : Bool :=
  boolMaj a b ((a ^^ b) ^^ s)

/-- Output-recoverable carry recovers `maj(a, b, cin)` directly from sum bit `s = a ^^ b ^^ cin`. -/
theorem recoverCarry_eq_maj (a b cin : Bool) :
    recoverCarry a b ((a ^^ b) ^^ cin) = boolMaj a b cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Equivalent compact mux form of `recoverCarry`: `if a == b then a else !s`. -/
theorem recoverCarry_eq_ite (a b s : Bool) :
    recoverCarry a b s = if a == b then a else !s := by
  cases a <;> cases b <;> cases s <;> rfl

/-- Output-recoverable conditional add/sub 6-LUT function computing `s_j` in ONE 6-LUT! -/
@[simp] def outRecovCondAddSum (aj qj aj1 qj1 sj1 p : Bool) : Bool :=
  (aj ^^ (qj ^^ p)) ^^ recoverCarry aj1 (qj1 ^^ p) sj1

/-- Exact 64-bit truth-table mask for `outRecovCondAddSum`. -/
def outRecovCondAddMask : Nat := 0x9969696696669996

/-- Kernel-checked exhaustive equivalence of `outRecovCondAddMask` across all 64 inputs. -/
theorem outRecovCondAddMask_eq (aj qj aj1 qj1 sj1 p : Bool) :
    outRecovCondAddMask.testBit (lut6Idx aj qj aj1 qj1 sj1 p) =
      outRecovCondAddSum aj qj aj1 qj1 sj1 p := by
  cases aj <;> cases qj <;> cases aj1 <;> cases qj1 <;> cases sj1 <;> cases p <;> decide

/-- Soundness of `outRecovCondAddSum` for bit `j ≥ 3` of `(Ak + Bk) % 2^W`. -/
theorem outRecovCondAddSum_correct (aj qj aj1 qj1 cin p : Bool) :
    outRecovCondAddSum aj qj aj1 qj1 ((aj1 ^^ (qj1 ^^ p)) ^^ cin) p =
      ((aj ^^ (qj ^^ p)) ^^ boolMaj aj1 (qj1 ^^ p) cin) := by
  cases aj <;> cases qj <;> cases aj1 <;> cases qj1 <;> cases cin <;> cases p <;> rfl

/-- Native `$lut` cell theorem for the output-recoverable conditional add/sub 6-LUT. -/
theorem lut6_outRecovCondAdd_valid {env : NetEnv} {c : Cell}
    {aj qj aj1 qj1 sj1 p y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 outRecovCondAddMask [aj, qj, aj1, qj1, sj1, p] [y]) (t : Nat) :
    evalBitAt (env t) y =
      outRecovCondAddSum (evalBitAt (env t) aj) (evalBitAt (env t) qj)
        (evalBitAt (env t) aj1) (evalBitAt (env t) qj1)
        (evalBitAt (env t) sj1) (evalBitAt (env t) p) := by
  rw [lut6_eval_bit hcv hsp t, outRecovCondAddMask_eq]

/-- LSBs and carries `c_2, c_3, c_4` of stage addition `Ak + Bk` when `Bk[1:0] = 3` and `Bk[2] = 0`. -/
theorem nonRest_low_bits_and_carries (A B : Nat)
    (hB0 : B.testBit 0 = true) (hB1 : B.testBit 1 = true) (hB2 : B.testBit 2 = false) :
    (A + B).testBit 0 = !A.testBit 0 ∧
    (A + B).testBit 1 = !(A.testBit 1 ^^ A.testBit 0) ∧
    rippleCarry A B 2 = (A.testBit 1 || A.testBit 0) ∧
    (A + B).testBit 2 = (A.testBit 2 ^^ (A.testBit 1 || A.testBit 0)) ∧
    rippleCarry A B 3 = (A.testBit 2 && (A.testBit 1 || A.testBit 0)) ∧
    (A + B).testBit 3 = ((A.testBit 3 ^^ B.testBit 3) ^^ (A.testBit 2 && (A.testBit 1 || A.testBit 0))) ∧
    rippleCarry A B 4 = boolMaj (A.testBit 3) (B.testBit 3) (A.testBit 2 && (A.testBit 1 || A.testBit 0)) := by
  have hc1 : rippleCarry A B 1 = A.testBit 0 := by
    simp [rippleCarry, hB0]
  have hc2 : rippleCarry A B 2 = (A.testBit 1 || A.testBit 0) := by
    change boolMaj (A.testBit 1) (B.testBit 1) (rippleCarry A B 1) = (A.testBit 1 || A.testBit 0)
    rw [hc1, hB1]
    cases A.testBit 1 <;> cases A.testBit 0 <;> rfl
  have hc3 : rippleCarry A B 3 = (A.testBit 2 && (A.testBit 1 || A.testBit 0)) := by
    change boolMaj (A.testBit 2) (B.testBit 2) (rippleCarry A B 2) = (A.testBit 2 && (A.testBit 1 || A.testBit 0))
    rw [hc2, hB2]
    cases A.testBit 2 <;> cases (A.testBit 1 || A.testBit 0) <;> rfl
  have hc4 : rippleCarry A B 4 =
      boolMaj (A.testBit 3) (B.testBit 3) (A.testBit 2 && (A.testBit 1 || A.testBit 0)) := by
    change boolMaj (A.testBit 3) (B.testBit 3) (rippleCarry A B 3) = _
    rw [hc3]
  refine ⟨?_, ?_, hc2, ?_, hc3, ?_, hc4⟩
  · rw [add_testBit_eq, hB0]; simp [rippleCarry]
  · rw [add_testBit_eq, hB1, hc1]
    cases A.testBit 1 <;> cases A.testBit 0 <;> rfl
  · rw [add_testBit_eq, hB2, hc2]; simp
  · rw [add_testBit_eq, hc3]

/-- `S_k[3]` 6-LUT eliminating `S_{k-1}[1]` directly from `(a_{k-1}[1:0], a_k[1:0], Q_{k-1}[1], p)`. -/
@[simp] def s3ElimS1Fn (ahp alp ah al q1 p : Bool) : Bool :=
  (!(ahp ^^ alp) ^^ (q1 ^^ p)) ^^ ((!alp) && (ah || al))

/-- `c_4`-substitution 6-LUT eliminating `S_{k-1}[1]` directly from `(a_{k-1}[1:0], a_k[1:0], Q_{k-1}[1], p)`. -/
@[simp] def c4ElimS1Fn (ahp alp ah al q1 p : Bool) : Bool :=
  boolMaj (!(ahp ^^ alp)) (q1 ^^ p) ((!alp) && (ah || al))

/-- Exact 64-bit masks for `s3ElimS1Fn` and `c4ElimS1Fn`. -/
def s3ElimS1Mask : Nat := 0xaaa955565556aaa9
def c4ElimS1Mask : Nat := 0x1110bbb9bbb91110

theorem s3ElimS1Mask_eq (ahp alp ah al q1 p : Bool) :
    s3ElimS1Mask.testBit (lut6Idx ahp alp ah al q1 p) = s3ElimS1Fn ahp alp ah al q1 p := by
  cases ahp <;> cases alp <;> cases ah <;> cases al <;> cases q1 <;> cases p <;> decide

theorem c4ElimS1Mask_eq (ahp alp ah al q1 p : Bool) :
    c4ElimS1Mask.testBit (lut6Idx ahp alp ah al q1 p) = c4ElimS1Fn ahp alp ah al q1 p := by
  cases ahp <;> cases alp <;> cases ah <;> cases al <;> cases q1 <;> cases p <;> decide

/-- Soundness of `c_4`-substitution & `S_k[3]` 6-LUTs when `A[2] = !alp`, `A[3] = !(ahp ^^ alp)`,
    `B[1:0] = 3`, `B[2] = 0`, `B[3] = q1 ^^ p`. -/
theorem c4_s3_elim_s1_correct (A B : Nat) (ahp alp q1 p : Bool)
    (hA2 : A.testBit 2 = !alp) (hA3 : A.testBit 3 = !(ahp ^^ alp))
    (hB0 : B.testBit 0 = true) (hB1 : B.testBit 1 = true) (hB2 : B.testBit 2 = false)
    (hB3 : B.testBit 3 = (q1 ^^ p)) :
    (A + B).testBit 3 = s3ElimS1Fn ahp alp (A.testBit 1) (A.testBit 0) q1 p ∧
    rippleCarry A B 4 = c4ElimS1Fn ahp alp (A.testBit 1) (A.testBit 0) q1 p := by
  have hl := nonRest_low_bits_and_carries A B hB0 hB1 hB2
  rw [hl.2.2.2.2.2.1, hl.2.2.2.2.2.2, hA2, hA3, hB3]
  simp [s3ElimS1Fn, c4ElimS1Fn]

/-- `S_k[4]` and `c_5` 6-LUTs eliminating `S_{k-1}[2]` as well, plus parallel `S_k[6]` bypass 6-LUT. -/
@[simp] def s4ElimS2Fn (alp2 ahp alp q2 p c4 : Bool) : Bool :=
  (((!alp2) ^^ (ahp || alp)) ^^ (q2 ^^ p)) ^^ c4

@[simp] def c5ElimS2Fn (alp2 ahp alp q2 p c4 : Bool) : Bool :=
  boolMaj ((!alp2) ^^ (ahp || alp)) (q2 ^^ p) c4

@[simp] def s6BypassFn (a6 q4 a5 q3 c5 p : Bool) : Bool :=
  (a6 ^^ (q4 ^^ p)) ^^ boolMaj a5 (q3 ^^ p) c5

def s4ElimS2Mask : Nat := 0x56a9a956a95656a9
def c5ElimS2Mask : Nat := 0xa9ffffa900a9a900
def s6BypassMask : Nat := 0x6966996999969666

theorem s4ElimS2Mask_eq (alp2 ahp alp q2 p c4 : Bool) :
    s4ElimS2Mask.testBit (lut6Idx alp2 ahp alp q2 p c4) = s4ElimS2Fn alp2 ahp alp q2 p c4 := by
  cases alp2 <;> cases ahp <;> cases alp <;> cases q2 <;> cases p <;> cases c4 <;> decide

theorem c5ElimS2Mask_eq (alp2 ahp alp q2 p c4 : Bool) :
    c5ElimS2Mask.testBit (lut6Idx alp2 ahp alp q2 p c4) = c5ElimS2Fn alp2 ahp alp q2 p c4 := by
  cases alp2 <;> cases ahp <;> cases alp <;> cases q2 <;> cases p <;> cases c4 <;> decide

theorem s6BypassMask_eq (a6 q4 a5 q3 c5 p : Bool) :
    s6BypassMask.testBit (lut6Idx a6 q4 a5 q3 c5 p) = s6BypassFn a6 q4 a5 q3 c5 p := by
  cases a6 <;> cases q4 <;> cases a5 <;> cases q3 <;> cases c5 <;> cases p <;> decide

/-- Stage-64 2-bit carry-only 6-LUT advancing carry `c_j → c_{j+2}` in ONE 6-LUT! -/
@[simp] def stage64Carry2Fn (aj1 qj1 aj0 qj0 cin p : Bool) : Bool :=
  boolMaj aj1 (qj1 ^^ p) (boolMaj aj0 (qj0 ^^ p) cin)

/-- Final Stage-64 sign-bit 5-LUT computing `q_0 = !S_64[65]` from `(A64[65], A64[64], Q63[62], c64, p)`. -/
@[simp] def stage64SignBitFn (a65 a64 q62 c64 p : Bool) : Bool :=
  !((a65 ^^ p) ^^ boolMaj a64 (q62 ^^ p) c64)

def stage64Carry2Mask : Nat := 0xb2bb22b2eee8e888
def stage64SignBitMask : Nat := 0x65a6a995

theorem stage64Carry2Mask_eq (aj1 qj1 aj0 qj0 cin p : Bool) :
    stage64Carry2Mask.testBit (lut6Idx aj1 qj1 aj0 qj0 cin p) =
      stage64Carry2Fn aj1 qj1 aj0 qj0 cin p := by
  cases aj1 <;> cases qj1 <;> cases aj0 <;> cases qj0 <;> cases cin <;> cases p <;> decide

theorem stage64SignBitMask_eq (a65 a64 q62 c64 p : Bool) :
    stage64SignBitMask.testBit (lut5Idx a65 a64 q62 c64 p) =
      stage64SignBitFn a65 a64 q62 c64 p := by
  cases a65 <;> cases a64 <;> cases q62 <;> cases c64 <;> cases p <;> decide

/-- 2-bit carry-chain step exactness on `rippleCarry`. -/
theorem rippleCarry_step2 (A B j : Nat) :
    rippleCarry A B (j + 2) =
      boolMaj (A.testBit (j + 1)) (B.testBit (j + 1))
        (boolMaj (A.testBit j) (B.testBit j) (rippleCarry A B j)) := rfl

/-- Iterated 2-bit carry-only chain advancing `m` 2-bit pairs starting at bit `j0`. -/
def carry2Chain (A Q : Nat) (p : Bool) (j0 : Nat) (c0 : Bool) : Nat → Bool
  | 0     => c0
  | m + 1 =>
    let j := j0 + 2 * m
    stage64Carry2Fn (A.testBit (j + 1)) (Q.testBit (j - 1))
      (A.testBit j) (Q.testBit (j - 2)) (carry2Chain A Q p j0 c0 m) p

/-- Inductive correctness of the 2-bit carry-only chain for any `j0 ≥ 2` and `m` steps. -/
theorem carry2Chain_eq_rippleCarry (A Q : Nat) (p : Bool) (w j0 : Nat)
    (hj0 : 2 ≤ j0) (hw : 3 ≤ w) (hQ : Q < 2 ^ (w - 2)) (m : Nat)
    (hm : j0 + 2 * m ≤ w) :
    carry2Chain A Q p j0 (rippleCarry A (nonRestAddend w Q p) j0) m =
      rippleCarry A (nonRestAddend w Q p) (j0 + 2 * m) := by
  induction m with
  | zero => simp [carry2Chain]
  | succ k ih =>
    have hB := (nonRestAddend_bits w Q p hw hQ).2.2.2
    have hstep : j0 + 2 * (k + 1) = (j0 + 2 * k) + 2 := by omega
    rw [hstep, rippleCarry_step2]
    simp only [carry2Chain]
    rw [ih (by omega)]
    have h1 := hB (j0 + 2 * k) (by omega) (by omega)
    have h2 := hB (j0 + 2 * k + 1) (by omega) (by omega)
    have hsub : j0 + 2 * k + 1 - 2 = j0 + 2 * k - 1 := by omega
    rw [hsub] at h2
    rw [h1, h2]
    rfl

/-- Native `$lut` cell theorem for the Stage-64 2-bit carry-only 6-LUT. -/
theorem lut6_stage64Carry2_valid {env : NetEnv} {c : Cell}
    {aj1 qj1 aj0 qj0 cin p y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 stage64Carry2Mask [aj1, qj1, aj0, qj0, cin, p] [y]) (t : Nat) :
    evalBitAt (env t) y =
      stage64Carry2Fn (evalBitAt (env t) aj1) (evalBitAt (env t) qj1)
        (evalBitAt (env t) aj0) (evalBitAt (env t) qj0)
        (evalBitAt (env t) cin) (evalBitAt (env t) p) := by
  rw [lut6_eval_bit hcv hsp t, stage64Carry2Mask_eq]

/-- Native `$lut` cell theorem for the `c_4`-substitution 6-LUT eliminating `S_{k-1}[1]`. -/
theorem lut6_c4ElimS1_valid {env : NetEnv} {c : Cell}
    {ahp alp ah al q1 p y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 c4ElimS1Mask [ahp, alp, ah, al, q1, p] [y]) (t : Nat) :
    evalBitAt (env t) y =
      c4ElimS1Fn (evalBitAt (env t) ahp) (evalBitAt (env t) alp)
        (evalBitAt (env t) ah) (evalBitAt (env t) al)
        (evalBitAt (env t) q1) (evalBitAt (env t) p) := by
  rw [lut6_eval_bit hcv hsp t, c4ElimS1Mask_eq]

/-- Master Stage-64 sign-bit theorem: chaining 30 2-bit carry 6-LUTs from `c_4` to `c_64`
    followed by the 5-LUT `stage64SignBitFn` computes the true LSB `(Nat.sqrt a).testBit 0`
    for ALL `a < 2^128`! -/
theorem stage64_carry2_signBit_eq_sqrt_lsb (a : Nat) (ha : a < 2 ^ 128) :
    let st63 := nonRestRun 64 a 63
    let p64 := decide (0 ≤ st63.2)
    let A64 := (4 * twosComp 64 st63.2 + a % 4) % 2 ^ 66
    let B64 := nonRestAddend 66 st63.1 p64
    let c4 := rippleCarry A64 B64 4
    let c64 := carry2Chain A64 st63.1 p64 4 c4 30
    stage64SignBitFn (A64.testBit 65) (A64.testBit 64) (st63.1.testBit 62) c64 p64 =
      (Nat.sqrt a).testBit 0 := by
  dsimp only
  have ha4 : a < 4 ^ 64 := by
    have : 4 ^ 64 = 2 ^ 128 := by decide
    omega
  set st63 := nonRestRun 64 a 63
  set p64 := decide (0 ≤ st63.2)
  set A64 := (4 * twosComp 64 st63.2 + a % 4) % 2 ^ 66
  set B64 := nonRestAddend 66 st63.1 p64
  have hinv63 := nonRestRun_inv 64 a 63 ha4 (by omega)
  have hQ63lt : st63.1 < 2 ^ 63 := hinv63.2.1
  have hQ63lt64 : st63.1 < 2 ^ 64 := by
    have : 2 ^ 63 < 2 ^ 64 := by decide
    omega
  have hc64 : carry2Chain A64 st63.1 p64 4 (rippleCarry A64 B64 4) 30 =
      rippleCarry A64 B64 64 := by
    apply carry2Chain_eq_rippleCarry A64 st63.1 p64 66 4 (by omega) (by omega) hQ63lt64 30 (by omega)
  rw [hc64]
  have hB := (nonRestAddend_bits 66 st63.1 p64 (by omega) hQ63lt64).2.2.2
  have hB64 : B64.testBit 64 = (st63.1.testBit 62 ^^ p64) := hB 64 (by omega) (by omega)
  have hB65 : B64.testBit 65 = p64 := by
    rw [hB 65 (by omega) (by omega)]
    have hzero : st63.1.testBit 63 = false := Nat.testBit_lt_two_pow hQ63lt
    simp [hzero]
  have hS64 : twosComp 66 (nonRestRun 64 a 64).2 = (A64 + B64) % 2 ^ 66 := by
    have hstep := nonRest_twosComp_step_eq 64 a 63 ha4 (by omega)
    simpa [st63, p64, A64, B64] using hstep
  have hsign := nonRestRun_signBit 64 a 64 ha4 (by omega)
  have hlsb := nonRestRun_lsb_eq_sign 64 a 64 ha4 (by omega) (by omega)
  have hsqrt : (nonRestRun 64 a 64).1 = Nat.sqrt a := nonRestoringSqrt_64_eq_sqrt a ha
  rw [← hsqrt, hlsb]
  have hbit65 : ((A64 + B64) % 2 ^ 66).testBit 65 =
      ((A64.testBit 65 ^^ p64) ^^ boolMaj (A64.testBit 64) (st63.1.testBit 62 ^^ p64) (rippleCarry A64 B64 64)) := by
    rw [add_mod_pow2_testBit_eq A64 B64 66 65 (by omega), hB65]
    simp only [rippleCarry, hB64]
  rw [← hS64] at hbit65
  rw [hsign] at hbit65
  simp only [stage64SignBitFn]
  rw [← hbit65]
  simp

/-! ### Track 1 Final Locked Size Additions (`2,045` Native LUT-6s, `c_4` & `S_3[3]` Eliminated) -/

/-- **Key `a_lo_p`-Independent `c_4`-Elimination Identity**:
    For ALL `(a_hi_p, a_lo_p, a_hi, a_lo, B_3)`, setting `A_3 = !(a_hi_p ^^ a_lo_p)`,
    `c_3 = (!a_lo_p) && (a_hi || a_lo)`, `s_3 = A_3 ^^ B_3 ^^ c_3`, `c_4 = maj3 A_3 B_3 c_3`,
    the combined XOR `(a_hi_p || a_lo_p) ^^ c_4` is 100% independent of `a_lo_p`! -/
theorem c4_elim_alo_indep (a_hi_p a_lo_p a_hi a_lo B_3 : Bool) :
    let A_3 := !(a_hi_p ^^ a_lo_p)
    let c_3 := (!a_lo_p) && (a_hi || a_lo)
    let s_3 := (A_3 ^^ B_3) ^^ c_3
    let c_4 := boolMaj A_3 B_3 c_3
    ((a_hi_p || a_lo_p) ^^ c_4) = (if a_hi_p != B_3 then true else (a_hi_p ^^ !s_3)) := by
  cases a_hi_p <;> cases a_lo_p <;> cases a_hi <;> cases a_lo <;> cases B_3 <;> rfl

/-- Single-LUT-6 `S_k[4]` eliminating ALL 60 `c_4` LUTs:
    depends ONLY on `(a_lo_p2, a_hi_p, Q_2, Q_1, p, s_3)` (zero `a_lo_p`, zero `c_4`)! -/
@[simp] def s4NoC4Fn (alp2 ahp q2 q1 p s3 : Bool) : Bool :=
  ((!alp2) ^^ (q2 ^^ p)) ^^ (if ahp != (q1 ^^ p) then true else (ahp ^^ !s3))

/-- Concrete 64-bit truth-table mask for `s4NoC4Fn`. -/
def s4NoC4Mask : Nat := 0x96a55a69a569965a

theorem s4NoC4Mask_eq (alp2 ahp q2 q1 p s3 : Bool) :
    s4NoC4Mask.testBit (lut6Idx alp2 ahp q2 q1 p s3) = s4NoC4Fn alp2 ahp q2 q1 p s3 := by
  cases alp2 <;> cases ahp <;> cases q2 <;> cases q1 <;> cases p <;> cases s3 <;> decide

/-- Soundness of `s4NoC4Fn`: directly equals `(A + B).testBit 4` without materializing `c_4`
    or reading `a_lo_p`! -/
theorem s4NoC4_correct (A B : Nat) (alp2 ahp alp q2 q1 p : Bool)
    (hA2 : A.testBit 2 = !alp)
    (hA3 : A.testBit 3 = !(ahp ^^ alp))
    (hA4 : A.testBit 4 = ((!alp2) ^^ (ahp || alp)))
    (hB0 : B.testBit 0 = true) (hB1 : B.testBit 1 = true) (hB2 : B.testBit 2 = false)
    (hB3 : B.testBit 3 = (q1 ^^ p)) (hB4 : B.testBit 4 = (q2 ^^ p)) :
    (A + B).testBit 4 = s4NoC4Fn alp2 ahp q2 q1 p ((A + B).testBit 3) := by
  have h34 := c4_s3_elim_s1_correct A B ahp alp q1 p hA2 hA3 hB0 hB1 hB2 hB3
  rw [add_testBit_eq A B 4, hA4, hB4, h34.2, h34.1]
  have hid := c4_elim_alo_indep ahp alp (A.testBit 1) (A.testBit 0) (q1 ^^ p)
  simp only [s4NoC4Fn, s3ElimS1Fn, c4ElimS1Fn] at hid ⊢
  cases alp2 <;> cases ahp <;> cases alp <;> cases A.testBit 1 <;> cases A.testBit 0 <;>
    cases q2 <;> cases q1 <;> cases p <;> decide

/-- Native `$lut` cell theorem for the `c_4`-eliminating `S_k[4]` 6-LUT. -/
theorem lut6_s4NoC4_valid {env : NetEnv} {c : Cell}
    {alp2 ahp q2 q1 p s3 y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 s4NoC4Mask [alp2, ahp, q2, q1, p, s3] [y]) (t : Nat) :
    evalBitAt (env t) y =
      s4NoC4Fn (evalBitAt (env t) alp2) (evalBitAt (env t) ahp)
        (evalBitAt (env t) q2) (evalBitAt (env t) q1)
        (evalBitAt (env t) p) (evalBitAt (env t) s3) := by
  rw [lut6_eval_bit hcv hsp t, s4NoC4Mask_eq]

/-- Stage-4 6-LUT mask computing `q[60]` from `(x[4], x[5], q[63], q[62], q[61], S4[4])`,
    eliminating `S_3[3]` completely! -/
def stage4Q60Mask : Nat := 0x80109040c891c661

/-- Exhaustive kernel-checked Stage-4 `q[60]` theorem for all `x < 256` (`a[127:120]`):
    `(Nat.sqrt x).testBit 0` is uniquely computed by ONE 6-LUT of
    `(x[4], x[5], q63, q62, q61, S4[4])`, eliminating `S_3[3]`! -/
theorem stage4_q60_elim_s3_3 (x : Nat) (hx : x < 256) :
    stage4Q60Mask.testBit
      (lut6Idx (x.testBit 4) (x.testBit 5)
        ((Nat.sqrt x).testBit 3) ((Nat.sqrt x).testBit 2) ((Nat.sqrt x).testBit 1)
        ((twosComp 6 (nonRestRun 4 x 4).2).testBit 4)) =
      (Nat.sqrt x).testBit 0 := by
  have h4 : 4 ^ 4 = 256 := by decide
  have hsqrt : (nonRestRun 4 x 4).1 = Nat.sqrt x :=
    nonRestoringSqrt_eq_sqrt 4 x (by omega)
  rw [← hsqrt]
  have hall : ∀ hi : Fin 16, ∀ lo : Fin 16,
      let y := 16 * hi.val + lo.val
      let r := (nonRestRun 4 y 4).1
      stage4Q60Mask.testBit
        (lut6Idx (y.testBit 4) (y.testBit 5)
          (r.testBit 3) (r.testBit 2) (r.testBit 1)
          ((twosComp 6 (nonRestRun 4 y 4).2).testBit 4)) =
        r.testBit 0 := by
    decide
  have hspec := hall ⟨x / 16, by omega⟩ ⟨x % 16, by omega⟩
  have hxy : 16 * (x / 16) + x % 16 = x := Nat.div_add_mod x 16
  simpa [hxy] using hspec

private theorem nonRestRun_prefix_eq (n m a k : Nat) (hmn : m ≤ n) (hk : k ≤ m) :
    nonRestRun n a k = nonRestRun m (a / 4 ^ (n - m)) k := by
  induction k with
  | zero => rfl
  | succ j ih =>
    simp only [nonRestRun]
    rw [ih (by omega)]
    congr 1
    have hsum : n - (j + 1) = (n - m) + (m - (j + 1)) := by omega
    rw [hsum, Nat.pow_add, ← Nat.div_div_eq_div_mul]

/-- Lifted 128-bit Stage-4 `q[60]` theorem: for all `a < 2^128`,
    `q[60] = (nonRestRun 64 a 4).1.testBit 0` is computed by ONE 6-LUT eliminating `S_3[3]`. -/
theorem stage4_q60_elim_s3_3_128 (a : Nat) (ha : a < 2 ^ 128) :
    let q4 := (nonRestRun 64 a 4).1
    let s4 := twosComp 6 (nonRestRun 64 a 4).2
    stage4Q60Mask.testBit
      (lut6Idx (a.testBit 124) (a.testBit 125)
        (q4.testBit 3) (q4.testBit 2) (q4.testBit 1) (s4.testBit 4)) =
      q4.testBit 0 := by
  dsimp only
  set x := a / 4 ^ 60
  have hx : x < 256 := by
    have hpow : 4 ^ 60 * 256 = 2 ^ 128 := by decide
    apply Nat.div_lt_of_lt_mul
    omega
  have hrun : nonRestRun 64 a 4 = nonRestRun 4 x 4 :=
    nonRestRun_prefix_eq 64 4 a 4 (by omega) (by omega)
  have hq4 : (nonRestRun 4 x 4).1 = Nat.sqrt x := by
    have h4 : 4 ^ 4 = 256 := by decide
    have hinv := nonRestRun_inv 4 x 4 (by omega) (by omega)
    simpa using hinv.1
  have hbit4 : a.testBit 124 = x.testBit 4 := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 124 = 4 ^ 60 * 2 ^ 4 := by decide
    rw [hpow, ← Nat.div_div_eq_div_mul]
  have hbit5 : a.testBit 125 = x.testBit 5 := by
    rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ 125 = 4 ^ 60 * 2 ^ 5 := by decide
    rw [hpow, ← Nat.div_div_eq_div_mul]
  rw [hrun, hq4, hbit4, hbit5]
  apply stage4_q60_elim_s3_3 x hx

/-- **SDC-Aligned Sign-Bit Mutual-Exclusion Theorem**:
    Whenever `p = true` (`S_k ≥ 0`, so `R_k ≤ 2 * Q_k`), at stage `k + 1` (`W = k + 3`),
    the MSB `akp1 = A_{k+1}[k + 2]` and carry `c_{k+2} = rippleCarry A_{k+1} B_{k+1} (k + 2)`
    are mutually exclusive (`!(akp1 && c_{k+2})`), so `akp1 ^^ c_{k+2} = akp1 || c_{k+2}`! -/
theorem sdc_signBit_mutex (n a k : Nat) (ha : a < 4 ^ n) (hk : k < n)
    (hp : 0 ≤ (nonRestRun n a k).2) :
    let sPrev := twosComp (k + 1) (nonRestRun n a k).2
    let qPrev := (nonRestRun n a k).1
    let pair := (a / 4 ^ (n - (k + 1))) % 4
    let Ak := (4 * sPrev + pair) % 2 ^ (k + 3)
    let Bk := nonRestAddend (k + 3) qPrev true
    let akp1 := Ak.testBit (k + 2)
    let ckp1 := rippleCarry Ak Bk (k + 2)
    !(akp1 && ckp1) = true ∧ (akp1 ^^ ckp1) = (akp1 || ckp1) := by
  dsimp only
  have hinv := nonRestRun_inv n a k ha (by omega)
  have hbr := nonRestRun_bridge_restRun n a k ha (by omega)
  have hrinv := restRun_inv n a k ha (by omega)
  set q := (nonRestRun n a k).1
  set r := (restRun n a k).2
  set pair := (a / 4 ^ (n - (k + 1))) % 4
  have hpair : pair < 4 := Nat.mod_lt _ (by omega)
  have hqLt : q < 2 ^ k := hinv.2.1
  have hrLe : r ≤ 2 * q := by
    have h1 := hrinv.2.1
    have h2 := hrinv.2.2.1
    have h3 := hrinv.2.2.2
    have hqeq : q = (restRun n a k).1 := hbr.1
    rw [← hqeq] at h1 h2 h3
    grind
  have hrLt : r < 2 ^ (k + 1) := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hsEq : (nonRestRun n a k).2 = (r : Int) := by
    have h2 := hbr.2
    simp only [hp, decide_true, ↓reduceIte] at h2
    assumption
  have hsPrev : twosComp (k + 1) (nonRestRun n a k).2 = r := by
    simp only [twosComp, hsEq]
    have hmod : (r : Int) % ((2 ^ (k + 1) : Nat) : Int) = (r : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; rfl
  have hpow2 : 2 ^ (k + 2) = 4 * 2 ^ k := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; omega
  have hAk_eq : (4 * twosComp (k + 1) (nonRestRun n a k).2 + pair) % 2 ^ (k + 3) = 4 * r + pair := by
    rw [hsPrev]
    apply Nat.mod_eq_of_lt
    omega
  set Ak := (4 * twosComp (k + 1) (nonRestRun n a k).2 + pair) % 2 ^ (k + 3)
  set Bk := nonRestAddend (k + 3) q true
  have hBk_eq : Bk = 2 ^ (k + 3) - (4 * q + 1) := by
    simp only [Bk, nonRestAddend, ↓reduceIte, show k + 3 - 2 = k + 1 from by omega]
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hBk_bit : Bk.testBit (k + 2) = true := by
    have hb := (nonRestAddend_bits (k + 3) q true (by omega) (by
      have : 2 ^ (k + 3 - 2) = 2 * 2 ^ k := by
        simp only [show k + 3 - 2 = k + 1 from by omega, Nat.pow_succ]; omega
      omega)).2.2.2 (k + 2) (by omega) (by omega)
    rw [hb]
    have hqbit : q.testBit k = false := Nat.testBit_lt_two_pow hqLt
    simp [hqbit]
  have hAk_lt : Ak < 2 ^ (k + 3) := by rw [hAk_eq]; omega
  have hBk_lt : Bk < 2 ^ (k + 3) := by rw [hBk_eq]; have := Nat.two_pow_pos (k + 3); omega
  have hAk_decomp : Ak = Ak % 2 ^ (k + 2) + 2 ^ (k + 2) * (Ak.testBit (k + 2)).toNat := by
    have h1 := nat_mod_pow2_succ Ak (k + 2)
    rw [Nat.mod_eq_of_lt hAk_lt] at h1
    assumption
  have hBk_decomp : Bk = Bk % 2 ^ (k + 2) + 2 ^ (k + 2) := by
    have h1 := nat_mod_pow2_succ Bk (k + 2)
    rw [Nat.mod_eq_of_lt hBk_lt, hBk_bit] at h1
    simpa using h1
  have hcar : (Ak % 2 ^ (k + 2) + Bk % 2 ^ (k + 2)) / 2 ^ (k + 2) = (rippleCarry Ak Bk (k + 2)).toNat :=
    add_div_pow2_eq Ak Bk (k + 2)
  have hdm := Nat.div_add_mod (Ak % 2 ^ (k + 2) + Bk % 2 ^ (k + 2)) (2 ^ (k + 2))
  rw [hcar] at hdm
  have hsum_bound : Ak + Bk < 2 ^ (k + 3) + 2 ^ (k + 2) := by
    rw [hAk_eq, hBk_eq]
    omega
  have hmutex : !(Ak.testBit (k + 2) && rippleCarry Ak Bk (k + 2)) = true := by
    cases ha1 : Ak.testBit (k + 2) <;> cases hc1 : rippleCarry Ak Bk (k + 2)
    · rfl
    · rfl
    · rfl
    · rw [ha1] at hAk_decomp; rw [hc1] at hdm
      simp only [Bool.toNat_true, Nat.mul_one] at hAk_decomp hdm
      omega
  refine ⟨hmutex, ?_⟩
  cases ha1 : Ak.testBit (k + 2) <;> cases hc1 : rippleCarry Ak Bk (k + 2)
  · rfl
  · rfl
  · rfl
  · rw [ha1, hc1] at hmutex; simp at hmutex

/-- Unsigned binary subtraction borrow into bit `j` of `u - v`: `borrow u v j ↔ u % 2^j < v % 2^j`. -/
@[simp] def borrow (u v j : Nat) : Bool :=
  decide (u % 2 ^ j < v % 2 ^ j)

/-- Bitwise recurrence of `borrow u v (j + 1)`. -/
theorem borrow_succ (u v j : Nat) :
    borrow u v (j + 1) =
      ((!u.testBit j && v.testBit j) || ((!u.testBit j || v.testBit j) && borrow u v j)) := by
  simp only [borrow]
  have hu := nat_mod_pow2_succ u j
  have hv := nat_mod_pow2_succ v j
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hul : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
  have hvl : v % 2 ^ j < 2 ^ j := Nat.mod_lt v hpos
  rw [hu, hv]
  cases hu0 : u.testBit j <;> cases hv0 : v.testBit j
  · simp [hu0, hv0]
  · simp; omega
  · simp; omega
  · simp [hu0, hv0]

private theorem twosComp_mod_pow2 (x : Int) (m w : Nat) (hmw : m ≤ w) :
    twosComp w x % 2 ^ m = twosComp m x := by
  have hposm : 0 < 2 ^ m := Nat.two_pow_pos m
  have hposw : 0 < 2 ^ w := Nat.two_pow_pos w
  have hdvd : 2 ^ m ∣ 2 ^ w := Nat.pow_dvd_pow 2 hmw
  rcases hdvd with ⟨q, hq⟩
  have hm0 : 0 ≤ x % ((2 ^ w : Nat) : Int) := Int.emod_nonneg x (by omega)
  have hmod_int : (x % ((2 ^ w : Nat) : Int)) % ((2 ^ m : Nat) : Int) = x % ((2 ^ m : Nat) : Int) := by
    have hdm := Int.emod_add_mul_ediv x ((2 ^ w : Nat) : Int)
    have hrew : x = ((2 ^ m : Nat) : Int) * ((q : Int) * (x / ((2 ^ w : Nat) : Int))) +
        x % ((2 ^ w : Nat) : Int) := by
      have hq_int : ((2 ^ w : Nat) : Int) = ((2 ^ m : Nat) : Int) * (q : Int) := by
        rw [hq, Int.natCast_mul]
      grind
    conv_rhs => rw [hrew, Int.mul_add_emod_self_left]
  simp only [twosComp]
  have hcast : (((x % ((2 ^ w : Nat) : Int)).toNat % 2 ^ m : Nat) : Int) =
      x % ((2 ^ m : Nat) : Int) := by
    rw [Int.natCast_emod]
    have hto : (((x % ((2 ^ w : Nat) : Int)).toNat : Nat) : Int) = x % ((2 ^ w : Nat) : Int) := by omega
    rw [hto, hmod_int]
  rw [← hcast]
  rfl

/-- Bit `j < w` of `w`-bit signed two's-complement difference `u - v` equals `u[j] ^^ v[j] ^^ borrow u v j`. -/
theorem sub_twosComp_testBit_eq (u v w j : Nat) (hj : j < w) :
    (twosComp w ((u : Int) - (v : Int))).testBit j =
      ((u.testBit j ^^ v.testBit j) ^^ borrow u v j) := by
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hpow : 2 ^ (j + 1) = 2 * 2 ^ j := by rw [Nat.pow_succ]; omega
  have hmod_le : ((twosComp w ((u : Int) - (v : Int))) % 2 ^ (j + 1)) =
      twosComp (j + 1) ((u : Int) - (v : Int)) :=
    twosComp_mod_pow2 ((u : Int) - (v : Int)) (j + 1) w (by omega)
  have hbit : ((twosComp w ((u : Int) - (v : Int))).testBit j).toNat =
      (twosComp (j + 1) ((u : Int) - (v : Int))) / 2 ^ j := by
    have h1 := nat_mod_pow2_succ (twosComp w ((u : Int) - (v : Int))) j
    rw [hmod_le] at h1
    have hml : twosComp w ((u : Int) - (v : Int)) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hml, Nat.zero_add]
  have htc : twosComp (j + 1) ((u : Int) - (v : Int)) =
      (u % 2 ^ (j + 1) + 2 ^ (j + 1) - v % 2 ^ (j + 1)) % 2 ^ (j + 1) := by
    have h1 : (u % 2 ^ (j + 1) + 2 ^ (j + 1) - v % 2 ^ (j + 1)) % 2 ^ (j + 1) =
        twosComp (j + 1) ((u : Int) - (v : Int)) := by
      have hu := Nat.mod_lt u (Nat.two_pow_pos (j + 1))
      have hv := Nat.mod_lt v (Nat.two_pow_pos (j + 1))
      have hge : v % 2 ^ (j + 1) ≤ u % 2 ^ (j + 1) + 2 ^ (j + 1) := by omega
      have hcast :
          (((u % 2 ^ (j + 1) + 2 ^ (j + 1) - v % 2 ^ (j + 1)) % 2 ^ (j + 1) : Nat) : Int) =
          ((u : Int) - (v : Int)) % ((2 ^ (j + 1) : Nat) : Int) := by
        rw [Int.natCast_emod, Int.natCast_sub hge, Int.natCast_add, Int.natCast_emod, Int.natCast_emod]
        have hrew : (u : Int) % ((2 ^ (j + 1) : Nat) : Int) + ((2 ^ (j + 1) : Nat) : Int) -
            (v : Int) % ((2 ^ (j + 1) : Nat) : Int) =
            ((u : Int) % ((2 ^ (j + 1) : Nat) : Int) - (v : Int) % ((2 ^ (j + 1) : Nat) : Int)) +
            ((2 ^ (j + 1) : Nat) : Int) := by omega
        rw [hrew, Int.add_emod_right, ← Int.sub_emod]
      simp only [twosComp]; rw [← hcast]; rfl
    symm; assumption
  have hu := nat_mod_pow2_succ u j
  have hv := nat_mod_pow2_succ v j
  have hul : u % 2 ^ j < 2 ^ j := Nat.mod_lt u hpos
  have hvl : v % 2 ^ j < 2 ^ j := Nat.mod_lt v hpos
  have hval : ((twosComp w ((u : Int) - (v : Int))).testBit j).toNat =
      (((u.testBit j ^^ v.testBit j) ^^ borrow u v j)).toNat := by
    rw [hbit, htc, hu, hv]
    simp only [borrow]
    by_cases hlt : u % 2 ^ j < v % 2 ^ j
    · simp only [hlt, decide_true]
      set r := u % 2 ^ j + 2 ^ j - v % 2 ^ j
      have hr : r < 2 ^ j := by omega
      cases hu0 : u.testBit j <;> cases hv0 : v.testBit j <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
      · have h1 : (u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0)) % 2 ^ (j + 1) =
            r + 2 ^ j * 1 := by
          have h2 : u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0) = r + 2 ^ j * 1 := by omega
          rw [h2]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1)) % 2 ^ (j + 1) = r := by
          have h2 : u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1) = r := by omega
          rw [h2]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0)) % 2 ^ (j + 1) = r := by
          have h2 : u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0) = r + 2 ^ (j + 1) := by omega
          rw [h2, Nat.add_mod_right]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1)) % 2 ^ (j + 1) =
            r + 2 ^ j * 1 := by
          have h2 : u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1) = r + 2 ^ j * 1 := by omega
          rw [h2]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr]
    · simp only [hlt, decide_false]
      set r := u % 2 ^ j - v % 2 ^ j
      have hr : r < 2 ^ j := by omega
      cases hu0 : u.testBit j <;> cases hv0 : v.testBit j <;>
        simp only [Bool.toNat_false, Bool.toNat_true, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
      · have h1 : (u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0)) % 2 ^ (j + 1) = r := by
          have h2 : u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0) = r + 2 ^ (j + 1) := by omega
          rw [h2, Nat.add_mod_right]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1)) % 2 ^ (j + 1) =
            r + 2 ^ j * 1 := by
          have h2 : u % 2 ^ j + 2 ^ j * 0 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1) = r + 2 ^ j * 1 := by omega
          rw [h2]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0)) % 2 ^ (j + 1) =
            r + 2 ^ j * 1 := by
          have h2 : u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 0) =
              r + 2 ^ j * 1 + 2 ^ (j + 1) := by omega
          rw [h2, Nat.add_mod_right]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hr]
      · have h1 : (u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1)) % 2 ^ (j + 1) = r := by
          have h2 : u % 2 ^ j + 2 ^ j * 1 + 2 ^ (j + 1) - (v % 2 ^ j + 2 ^ j * 1) = r + 2 ^ (j + 1) := by omega
          rw [h2, Nat.add_mod_right]; apply Nat.mod_eq_of_lt; omega
        rw [h1, Nat.div_eq_of_lt hr]
  cases h1 : (twosComp w ((u : Int) - (v : Int))).testBit j <;>
    cases h2 : ((u.testBit j ^^ v.testBit j) ^^ borrow u v j)
  · rfl
  · rw [h1, h2] at hval; simp at hval
  · rw [h1, h2] at hval; simp at hval
  · rfl

private theorem testBit_four_mul_add_small (x d j : Nat) (hd : d < 4) (hj : 2 ≤ j) :
    (4 * x + d).testBit j = x.testBit (j - 2) := by
  have hpow : 2 ^ j = 4 * 2 ^ (j - 2) := by
    have : j = (j - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.pow_succ]
    omega
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
      ← Nat.div_div_eq_div_mul]
  have hdiv : (4 * x + d) / 4 = x := by omega
  rw [hdiv]

/-- **Local Carry-Borrow Invariant (Part 1 — Remainder Bit Bridge)**:
    At every stage `k + 1` (`k < n`), for all `2 ≤ j < k + 3`:
    `S_{k+1}[j] = R_k[j - 2] ^^ Q_k[j - 2] ^^ b_{k+1}[j]`,
    where `trial_{k+1} = 4 * R_k + pair`, `D_{k+1} = 4 * Q_k + 1`, and `b_{k+1}[j] = borrow trial_{k+1} D_{k+1} j`. -/
theorem local_Sk_borrow_eq (n a k j : Nat) (ha : a < 4 ^ n) (hk : k < n)
    (hj2 : 2 ≤ j) (hjW : j < k + 3) :
    let Rk := (restRun n a k).2
    let Qk := (restRun n a k).1
    let pair := (a / 4 ^ (n - (k + 1))) % 4
    let trial := 4 * Rk + pair
    let D := 4 * Qk + 1
    (twosComp (k + 3) (nonRestRun n a (k + 1)).2).testBit j =
      ((Rk.testBit (j - 2) ^^ Qk.testBit (j - 2)) ^^ borrow trial D j) := by
  dsimp only
  have hstep := nonRestRun_step_sq_eq n a k ha hk
  have hbr := nonRestRun_bridge_restRun n a k ha (by omega)
  have hrinv := restRun_inv n a k ha (by omega)
  have hxCur := prefix_step_eq n a k hk
  set Rk := (restRun n a k).2
  set Qk := (restRun n a k).1
  set pair := (a / 4 ^ (n - (k + 1))) % 4
  have hpair : pair < 4 := Nat.mod_lt _ (by omega)
  have hS_eq : (nonRestRun n a (k + 1)).2 = ((4 * Rk + pair : Nat) : Int) - ((4 * Qk + 1 : Nat) : Int) := by
    rw [hstep, hbr.1, hxCur]
    have hr : Rk = a / 4 ^ (n - k) - Qk * Qk := hrinv.2.1
    have hle : Qk * Qk ≤ a / 4 ^ (n - k) := hrinv.2.2.1
    have hRk_int : (Rk : Int) = ((a / 4 ^ (n - k) : Nat) : Int) - (Qk : Int) * (Qk : Int) := by
      rw [hr, Int.natCast_sub hle, Int.natCast_mul]
    push_cast; rw [hRk_int]; grind
  rw [hS_eq, sub_twosComp_testBit_eq _ _ (k + 3) j hjW,
      testBit_four_mul_add_small Rk pair j hpair hj2,
      testBit_four_mul_add_small Qk 1 j (by omega) hj2]

/-- **Local Carry-Borrow Invariant (Part 2 — `p = 1` Case)**:
    When `p = true` (`S_k ≥ 0`), at stage `k + 1` (`W = k + 3`),
    `carry_{k+1}[j] = !b_{k+1}[j]` for ALL `1 ≤ j ≤ k + 3`! -/
theorem local_carry_borrow_pos (n a k j : Nat) (ha : a < 4 ^ n) (hk : k < n)
    (hp : 0 ≤ (nonRestRun n a k).2) (hj1 : 1 ≤ j) (hjW : j ≤ k + 3) :
    let sPrev := twosComp (k + 1) (nonRestRun n a k).2
    let Qk := (restRun n a k).1
    let Rk := (restRun n a k).2
    let pair := (a / 4 ^ (n - (k + 1))) % 4
    let Ak := (4 * sPrev + pair) % 2 ^ (k + 3)
    let Bk := nonRestAddend (k + 3) (nonRestRun n a k).1 true
    rippleCarry Ak Bk j = !borrow (4 * Rk + pair) (4 * Qk + 1) j := by
  dsimp only
  have hinv := nonRestRun_inv n a k ha (by omega)
  have hbr := nonRestRun_bridge_restRun n a k ha (by omega)
  have hrinv := restRun_inv n a k ha (by omega)
  set Qk := (restRun n a k).1
  set Rk := (restRun n a k).2
  set pair := (a / 4 ^ (n - (k + 1))) % 4
  have hpair : pair < 4 := Nat.mod_lt _ (by omega)
  have hqLt : Qk < 2 ^ k := by rw [← hbr.1]; apply hinv.2.1
  have hrLe : Rk ≤ 2 * Qk := by
    have h1 := hrinv.2.1; have h2 := hrinv.2.2.1; have h3 := hrinv.2.2.2; grind
  have hrLt : Rk < 2 ^ (k + 1) := by
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hsEq : (nonRestRun n a k).2 = (Rk : Int) := by
    have h2 := hbr.2; simp only [hp, decide_true, ↓reduceIte] at h2; assumption
  have hsPrev : twosComp (k + 1) (nonRestRun n a k).2 = Rk := by
    simp only [twosComp, hsEq]
    have hmod : (Rk : Int) % ((2 ^ (k + 1) : Nat) : Int) = (Rk : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [hmod]; rfl
  have hpow3 : 2 ^ (k + 3) = 4 * 2 ^ (k + 1) := by rw [Nat.pow_succ, Nat.pow_succ]; omega
  have hAk : (4 * twosComp (k + 1) (nonRestRun n a k).2 + pair) % 2 ^ (k + 3) = 4 * Rk + pair := by
    rw [hsPrev]; apply Nat.mod_eq_of_lt; omega
  have hBk : nonRestAddend (k + 3) (nonRestRun n a k).1 true = 2 ^ (k + 3) - (4 * Qk + 1) := by
    rw [hbr.1]
    simp only [nonRestAddend, ↓reduceIte, show k + 3 - 2 = k + 1 from by omega]
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  rw [hAk, hBk]
  have hD_lt : 4 * Qk + 1 < 2 ^ (k + 3) := by
    have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    omega
  have hpos : 0 < 2 ^ j := Nat.two_pow_pos j
  have hD_mod_pos : 1 ≤ (4 * Qk + 1) % 2 ^ j := by
    have hodd : (4 * Qk + 1) % 2 = 1 := by omega
    have h2dvd : 2 ∣ 2 ^ j := by
      cases j with
      | zero => omega
      | succ m => rw [Nat.pow_succ]; apply Nat.dvd_mul_left
    rcases h2dvd with ⟨q, hq⟩
    have hm2 : ((4 * Qk + 1) % 2 ^ j) % 2 = 1 := by
      rw [hq, Nat.mod_mul_right_mod]; assumption
    omega
  have hD_mod_lt : (4 * Qk + 1) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
  have hBk_mod : (2 ^ (k + 3) - (4 * Qk + 1)) % 2 ^ j = 2 ^ j - (4 * Qk + 1) % 2 ^ j := by
    have hdvd : 2 ^ j ∣ 2 ^ (k + 3) := Nat.pow_dvd_pow 2 hjW
    rcases hdvd with ⟨q, hq⟩
    have hdm := Nat.div_add_mod (4 * Qk + 1) (2 ^ j)
    have hqge : (4 * Qk + 1) / 2 ^ j + 1 ≤ q := by
      have hlt : 2 ^ j * ((4 * Qk + 1) / 2 ^ j) < 2 ^ j * q := by omega
      have h1 : (4 * Qk + 1) / 2 ^ j < q := Nat.lt_of_mul_lt_mul_left hlt
      omega
    have hrew : 2 ^ (k + 3) - (4 * Qk + 1) =
        (2 ^ j - (4 * Qk + 1) % 2 ^ j) + 2 ^ j * (q - ((4 * Qk + 1) / 2 ^ j + 1)) := by
      have hmul : 2 ^ j * (q - ((4 * Qk + 1) / 2 ^ j + 1)) + 2 ^ j * ((4 * Qk + 1) / 2 ^ j + 1) = 2 ^ j * q := by
        rw [← Nat.mul_add]; congr 1; omega
      have hmul2 : 2 ^ j * ((4 * Qk + 1) / 2 ^ j + 1) = 2 ^ j * ((4 * Qk + 1) / 2 ^ j) + 2 ^ j := by grind
      omega
    rw [hrew, Nat.add_mul_mod_self_left]
    apply Nat.mod_eq_of_lt
    omega
  have hcar := add_div_pow2_eq (4 * Rk + pair) (2 ^ (k + 3) - (4 * Qk + 1)) j
  rw [hBk_mod] at hcar
  have ht_lt : (4 * Rk + pair) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
  simp only [borrow]
  by_cases hlt : (4 * Rk + pair) % 2 ^ j < (4 * Qk + 1) % 2 ^ j
  · simp only [hlt, decide_true, Bool.not_true]
    have hzero : ((4 * Rk + pair) % 2 ^ j + (2 ^ j - (4 * Qk + 1) % 2 ^ j)) / 2 ^ j = 0 :=
      Nat.div_eq_of_lt (by omega)
    rw [hzero] at hcar
    cases hc : rippleCarry (4 * Rk + pair) (2 ^ (k + 3) - (4 * Qk + 1)) j <;> simp [hc] at hcar ⊢
  · simp only [hlt, decide_false, Bool.not_false]
    have hone : ((4 * Rk + pair) % 2 ^ j + (2 ^ j - (4 * Qk + 1) % 2 ^ j)) / 2 ^ j = 1 := by
      have hrew : (4 * Rk + pair) % 2 ^ j + (2 ^ j - (4 * Qk + 1) % 2 ^ j) =
          ((4 * Rk + pair) % 2 ^ j - (4 * Qk + 1) % 2 ^ j) + 2 ^ j * 1 := by omega
      rw [hrew, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (by omega)]
    rw [hone] at hcar
    cases hc : rippleCarry (4 * Rk + pair) (2 ^ (k + 3) - (4 * Qk + 1)) j <;> simp [hc] at hcar ⊢

/-- **Local Carry-Borrow Invariant (Part 3 — `p = 0` Case)**:
    When `p = false` (`S_k < 0`, so `k ≥ 1`), at stage `k + 1` (`W = k + 3`), for ALL `3 ≤ j ≤ k + 3`:
    `b_k[j - 2] + Q_k[j - 3] - b_{k+1}[j] ∈ {0, 1}` AND
    `carry_{k+1}[j] = (b_k[j - 2] ^^ Q_k[j - 3]) ^^ b_{k+1}[j]`! -/
theorem local_carry_borrow_neg (n a k j : Nat) (ha : a < 4 ^ n) (hk1 : 1 ≤ k) (hk : k < n)
    (hp : ¬(0 ≤ (nonRestRun n a k).2)) (hj3 : 3 ≤ j) (hjW : j ≤ k + 3) :
    let sPrev := twosComp (k + 1) (nonRestRun n a k).2
    let Qk := (restRun n a k).1
    let Rk := (restRun n a k).2
    let Qkm1 := (restRun n a (k - 1)).1
    let Rkm1 := (restRun n a (k - 1)).2
    let pair := (a / 4 ^ (n - (k + 1))) % 4
    let pairPrev := (a / 4 ^ (n - k)) % 4
    let Ak := (4 * sPrev + pair) % 2 ^ (k + 3)
    let Bk := nonRestAddend (k + 3) (nonRestRun n a k).1 false
    let ck := rippleCarry Ak Bk j
    let bk := borrow (4 * Rk + pair) (4 * Qk + 1) j
    let bkm1 := borrow (4 * Rkm1 + pairPrev) (4 * Qkm1 + 1) (j - 2)
    let qj3 := Qk.testBit (j - 3)
    ((ck.toNat : Int) = (bkm1.toNat : Int) + (qj3.toNat : Int) - (bk.toNat : Int)) ∧
    (0 ≤ (bkm1.toNat : Int) + (qj3.toNat : Int) - (bk.toNat : Int) ∧
      (bkm1.toNat : Int) + (qj3.toNat : Int) - (bk.toNat : Int) ≤ 1) ∧
    ck = ((bkm1 ^^ qj3) ^^ bk) := by
  dsimp only
  cases k with
  | zero => omega
  | succ r =>
    simp only [Nat.add_sub_cancel]
    have hbrCur := nonRestRun_bridge_restRun n a (r + 1) ha (by omega)
    have hbrPrev := nonRestRun_bridge_restRun n a r ha (by omega)
    have hstepPrev := nonRestRun_step_sq_eq n a r ha (by omega)
    have hrinvPrev := restRun_inv n a r ha (by omega)
    have hxPrev := prefix_step_eq n a r (by omega)
    set Qk := (restRun n a (r + 1)).1
    set Rk := (restRun n a (r + 1)).2
    set Qkm1 := (restRun n a r).1
    set Rkm1 := (restRun n a r).2
    set pair := (a / 4 ^ (n - (r + 2))) % 4
    set pairPrev := (a / 4 ^ (n - (r + 1))) % 4
    have hpair : pair < 4 := Nat.mod_lt _ (by omega)
    have hpairPrev : pairPrev < 4 := Nat.mod_lt _ (by omega)
    -- Step `r + 1` had `S_{r+1} < 0`, so `trialPrev < DPrev`, hence `Qk = 2 * Qkm1` and `Rk = 4 * Rkm1 + pairPrev`
    have hSPrev_eq : (nonRestRun n a (r + 1)).2 =
        ((4 * Rkm1 + pairPrev : Nat) : Int) - ((4 * Qkm1 + 1 : Nat) : Int) := by
      rw [hstepPrev, hbrPrev.1, hxPrev]
      have hr : Rkm1 = a / 4 ^ (n - r) - Qkm1 * Qkm1 := hrinvPrev.2.1
      have hle : Qkm1 * Qkm1 ≤ a / 4 ^ (n - r) := hrinvPrev.2.2.1
      have hR_int : (Rkm1 : Int) = ((a / 4 ^ (n - r) : Nat) : Int) - (Qkm1 : Int) * (Qkm1 : Int) := by
        rw [hr, Int.natCast_sub hle, Int.natCast_mul]
      push_cast; rw [hR_int]; grind
    have hltPrev : 4 * Rkm1 + pairPrev < 4 * Qkm1 + 1 := by omega
    have hRestPrev : restRun n a (r + 1) = (2 * Qkm1, 4 * Rkm1 + pairPrev) := by
      simp only [Rkm1, Qkm1, pairPrev] at hltPrev
      simp only [restRun, restStep, Nat.not_le.mpr hltPrev, ↓reduceIte]
      rfl
    have hQk_eq : Qk = 2 * Qkm1 := congrArg Prod.fst hRestPrev
    have hRk_eq : Rk = 4 * Rkm1 + pairPrev := congrArg Prod.snd hRestPrev
    set m := j - 2
    have hm1 : 1 ≤ m := by omega
    have hmW : m ≤ r + 2 := by omega
    have hj_eq : j = m + 2 := by omega
    have hm_eq : m = (m - 1) + 1 := by omega
    have hpow_j : 2 ^ j = 4 * 2 ^ m := by
      rw [hj_eq, Nat.pow_succ, Nat.pow_succ]; omega
    have hpow_m : 2 ^ m = 2 * 2 ^ (m - 1) := by
      conv_lhs => rw [hm_eq, Nat.pow_succ]
      omega
    have hpos_j : 0 < 2 ^ j := Nat.two_pow_pos j
    have hpos_m : 0 < 2 ^ m := Nat.two_pow_pos m
    -- Compute `Ak % 2^j`
    set Ak := (4 * twosComp (r + 2) (nonRestRun n a (r + 1)).2 + pair) % 2 ^ (r + 4)
    set Bk := nonRestAddend (r + 4) (nonRestRun n a (r + 1)).1 false
    have hAk_mod : Ak % 2 ^ j = 4 * (twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m) + pair := by
      have hdvd : 2 ^ j ∣ 2 ^ (r + 4) := Nat.pow_dvd_pow 2 hjW
      rcases hdvd with ⟨q, hq⟩
      have h1 : Ak % 2 ^ j = (4 * twosComp (r + 2) (nonRestRun n a (r + 1)).2 + pair) % 2 ^ j := by
        simp only [Ak]; rw [hq, Nat.mod_mul_right_mod]
      rw [h1, hpow_j]
      have hdm := Nat.div_add_mod (twosComp (r + 2) (nonRestRun n a (r + 1)).2) (2 ^ m)
      have hml := Nat.mod_lt (twosComp (r + 2) (nonRestRun n a (r + 1)).2) hpos_m
      have hrew : 4 * twosComp (r + 2) (nonRestRun n a (r + 1)).2 + pair =
          (4 * (twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m) + pair) +
          (4 * 2 ^ m) * (twosComp (r + 2) (nonRestRun n a (r + 1)).2 / 2 ^ m) := by grind
      rw [hrew, Nat.add_mul_mod_self_left]
      apply Nat.mod_eq_of_lt; omega
    -- Compute `twosComp (r + 2) S_{r+1} % 2^m` via `borrow (4*Rkm1+pairPrev) (4*Qkm1+1) m`
    have hsPrev_mod :
        ((twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m : Nat) : Int) =
        ((Rk % 2 ^ m : Nat) : Int) - (((4 * Qkm1 + 1) % 2 ^ m : Nat) : Int) +
          ((borrow Rk (4 * Qkm1 + 1) m).toNat : Int) * ((2 ^ m : Nat) : Int) := by
      have hdvd : 2 ^ m ∣ 2 ^ (r + 2) := Nat.pow_dvd_pow 2 hmW
      rcases hdvd with ⟨q, hq⟩
      have htc_m : twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m =
          twosComp m ((Rk : Int) - ((4 * Qkm1 + 1 : Nat) : Int)) := by
        rw [hSPrev_eq, ← hRk_eq]
        apply twosComp_mod_pow2 _ m (r + 2) hmW
      rw [htc_m]
      have hsub : twosComp m ((Rk : Int) - ((4 * Qkm1 + 1 : Nat) : Int)) =
          (Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m) % 2 ^ m := by
        have h1 : (Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m) % 2 ^ m =
            twosComp m ((Rk : Int) - ((4 * Qkm1 + 1 : Nat) : Int)) := by
          have hr1 := Nat.mod_lt Rk hpos_m
          have hd1 := Nat.mod_lt (4 * Qkm1 + 1) hpos_m
          have hge : (4 * Qkm1 + 1) % 2 ^ m ≤ Rk % 2 ^ m + 2 ^ m := by omega
          have hcast : (((Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m) % 2 ^ m : Nat) : Int) =
              ((Rk : Int) - ((4 * Qkm1 + 1 : Nat) : Int)) % ((2 ^ m : Nat) : Int) := by
            rw [Int.natCast_emod, Int.natCast_sub hge, Int.natCast_add, Int.natCast_emod, Int.natCast_emod]
            have hrew : (Rk : Int) % ((2 ^ m : Nat) : Int) + ((2 ^ m : Nat) : Int) -
                ((4 * Qkm1 + 1 : Nat) : Int) % ((2 ^ m : Nat) : Int) =
                ((Rk : Int) % ((2 ^ m : Nat) : Int) - ((4 * Qkm1 + 1 : Nat) : Int) % ((2 ^ m : Nat) : Int)) +
                ((2 ^ m : Nat) : Int) := by omega
            rw [hrew, Int.add_emod_right, ← Int.sub_emod]
          simp only [twosComp]; rw [← hcast]; rfl
        symm; assumption
      rw [hsub]
      have hr1 := Nat.mod_lt Rk hpos_m
      have hd1 := Nat.mod_lt (4 * Qkm1 + 1) hpos_m
      simp only [borrow]
      by_cases hlt : Rk % 2 ^ m < (4 * Qkm1 + 1) % 2 ^ m
      · simp only [hlt, decide_true, Bool.toNat_true]
        have hmod : (Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m) % 2 ^ m =
            Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m := Nat.mod_eq_of_lt (by omega)
        rw [hmod]; omega
      · simp only [hlt, decide_false, Bool.toNat_false]
        have hrew : Rk % 2 ^ m + 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m =
            (Rk % 2 ^ m - (4 * Qkm1 + 1) % 2 ^ m) + 2 ^ m := by omega
        rw [hrew, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    -- Compute `4 * (Rk % 2^m) + pair = (4 * Rk + pair) % 2^j`
    have htrial_mod : (4 * Rk + pair) % 2 ^ j = 4 * (Rk % 2 ^ m) + pair := by
      rw [hpow_j]
      have hdm := Nat.div_add_mod Rk (2 ^ m)
      have hml := Nat.mod_lt Rk hpos_m
      have hrew : 4 * Rk + pair = (4 * (Rk % 2 ^ m) + pair) + (4 * 2 ^ m) * (Rk / 2 ^ m) := by grind
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Compute `Bk % 2^j = 4 * (Qk % 2^m) + 3` and `(4 * Qk + 1) % 2^j = 4 * (Qk % 2^m) + 1`
    have hBk_mod : Bk % 2 ^ j = 4 * (Qk % 2 ^ m) + 3 := by
      simp only [Bk, nonRestAddend, Bool.false_eq_true, ↓reduceIte, hbrCur.1]
      rw [hpow_j]
      have hdm := Nat.div_add_mod Qk (2 ^ m)
      have hml := Nat.mod_lt Qk hpos_m
      have hrew : 4 * Qk + 3 = (4 * (Qk % 2 ^ m) + 3) + (4 * 2 ^ m) * (Qk / 2 ^ m) := by grind
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    have hDk_mod : (4 * Qk + 1) % 2 ^ j = 4 * (Qk % 2 ^ m) + 1 := by
      rw [hpow_j]
      have hdm := Nat.div_add_mod Qk (2 ^ m)
      have hml := Nat.mod_lt Qk hpos_m
      have hrew : 4 * Qk + 1 = (4 * (Qk % 2 ^ m) + 1) + (4 * 2 ^ m) * (Qk / 2 ^ m) := by grind
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Compute `(4 * Qkm1 + 1) % 2^m = 2 * (Qk % 2^(m-1)) + 1`
    have hDprev_mod : (4 * Qkm1 + 1) % 2 ^ m = 2 * (Qk % 2 ^ (m - 1)) + 1 := by
      have h4q : 4 * Qkm1 + 1 = 2 * Qk + 1 := by omega
      rw [h4q, hpow_m]
      have hdm := Nat.div_add_mod Qk (2 ^ (m - 1))
      have hml := Nat.mod_lt Qk (Nat.two_pow_pos (m - 1))
      have hrew : 2 * Qk + 1 = (2 * (Qk % 2 ^ (m - 1)) + 1) + (2 * 2 ^ (m - 1)) * (Qk / 2 ^ (m - 1)) := by grind
      rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
    -- Expand `Qk % 2^m = Qk % 2^(m-1) + 2^(m-1) * Qk[m-1]`
    have hQk_split : Qk % 2 ^ m = Qk % 2 ^ (m - 1) + 2 ^ (m - 1) * (Qk.testBit (m - 1)).toNat := by
      have h1 := nat_mod_pow2_succ Qk (m - 1)
      have h2 : (m - 1) + 1 = m := by omega
      rw [h2] at h1
      assumption
    -- Combine into `Ak % 2^j + Bk % 2^j`
    have hsum_eq :
        ((Ak % 2 ^ j + Bk % 2 ^ j : Nat) : Int) =
        (((4 * Rk + pair) % 2 ^ j : Nat) : Int) - (((4 * Qk + 1) % 2 ^ j : Nat) : Int) +
          (((borrow Rk (4 * Qkm1 + 1) m).toNat : Int) + ((Qk.testBit (m - 1)).toNat : Int)) * ((2 ^ j : Nat) : Int) := by
      rw [Int.natCast_add, hAk_mod, hBk_mod]
      have h4_int : ((4 * (twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m) + pair : Nat) : Int) =
          4 * ((twosComp (r + 2) (nonRestRun n a (r + 1)).2 % 2 ^ m : Nat) : Int) + (pair : Int) := by omega
      rw [h4_int, hsPrev_mod, hDprev_mod, htrial_mod, hDk_mod]
      have hpow_int : ((2 ^ j : Nat) : Int) = 4 * ((2 ^ m : Nat) : Int) := by omega
      have hpowm_int : ((2 ^ m : Nat) : Int) = 2 * ((2 ^ (m - 1) : Nat) : Int) := by omega
      have hQk_int : ((Qk % 2 ^ m : Nat) : Int) =
          ((Qk % 2 ^ (m - 1) : Nat) : Int) + ((2 ^ (m - 1) : Nat) : Int) * ((Qk.testBit (m - 1)).toNat : Int) := by
        rw [hQk_split, Int.natCast_add, Int.natCast_mul]
      have h4B : ((4 * (Qk % 2 ^ m) + 3 : Nat) : Int) = 4 * ((Qk % 2 ^ m : Nat) : Int) + 3 := by omega
      have h4R : ((4 * (Rk % 2 ^ m) + pair : Nat) : Int) = 4 * ((Rk % 2 ^ m : Nat) : Int) + (pair : Int) := by omega
      have h4D : ((4 * (Qk % 2 ^ m) + 1 : Nat) : Int) = 4 * ((Qk % 2 ^ m : Nat) : Int) + 1 := by omega
      have h2Q : ((2 * (Qk % 2 ^ (m - 1)) + 1 : Nat) : Int) = 2 * ((Qk % 2 ^ (m - 1) : Nat) : Int) + 1 := by omega
      rw [h4B, h4R, h4D, h2Q, hQk_int, hpow_int, hpowm_int]; grind
    -- Extract quotient `(Ak % 2^j + Bk % 2^j) / 2^j = (rippleCarry Ak Bk j).toNat`
    have hcar := add_div_pow2_eq Ak Bk j
    have hdm := Nat.div_add_mod (Ak % 2 ^ j + Bk % 2 ^ j) (2 ^ j)
    rw [hcar] at hdm
    have hrem_lt : (Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos_j
    have ht_lt : (4 * Rk + pair) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos_j
    have hd_lt : (4 * Qk + 1) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos_j
    have hrem_int :
        (((Ak % 2 ^ j + Bk % 2 ^ j : Nat) : Int)) =
        ((rippleCarry Ak Bk j).toNat : Int) * ((2 ^ j : Nat) : Int) +
          (((Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j : Nat) : Int) := by
      have : Ak % 2 ^ j + Bk % 2 ^ j = (rippleCarry Ak Bk j).toNat * 2 ^ j + (Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j := by grind
      omega
    have hm_sub : m - 1 = j - 3 := by omega
    rw [hm_sub] at hsum_eq
    have hmain :
        ((rippleCarry Ak Bk j).toNat : Int) =
        ((borrow (4 * Rkm1 + pairPrev) (4 * Qkm1 + 1) (j - 2)).toNat : Int) +
        ((Qk.testBit (j - 3)).toNat : Int) -
        ((borrow (4 * Rk + pair) (4 * Qk + 1) j).toNat : Int) := by
      rw [← hRk_eq]
      set lhsQ : Int := ((rippleCarry Ak Bk j).toNat : Int)
      set rhsQ : Int :=
        ((borrow Rk (4 * Qkm1 + 1) (j - 2)).toNat : Int) +
        ((Qk.testBit (j - 3)).toNat : Int) -
        ((borrow (4 * Rk + pair) (4 * Qk + 1) j).toNat : Int)
      have hdiff_bounds :
          -(((2 ^ j : Nat) : Int)) <
            (((4 * Rk + pair) % 2 ^ j : Nat) : Int) - (((4 * Qk + 1) % 2 ^ j : Nat) : Int) +
            ((borrow (4 * Rk + pair) (4 * Qk + 1) j).toNat : Int) * ((2 ^ j : Nat) : Int) -
            (((Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j : Nat) : Int) ∧
          (((4 * Rk + pair) % 2 ^ j : Nat) : Int) - (((4 * Qk + 1) % 2 ^ j : Nat) : Int) +
            ((borrow (4 * Rk + pair) (4 * Qk + 1) j).toNat : Int) * ((2 ^ j : Nat) : Int) -
            (((Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j : Nat) : Int) <
            ((2 ^ j : Nat) : Int) := by
        simp only [borrow]
        by_cases hlt : (4 * Rk + pair) % 2 ^ j < (4 * Qk + 1) % 2 ^ j
        · simp only [hlt, decide_true, Bool.toNat_true]; omega
        · simp only [hlt, decide_false, Bool.toNat_false]; omega
      have hmul_eq : (lhsQ - rhsQ) * ((2 ^ j : Nat) : Int) =
          (((4 * Rk + pair) % 2 ^ j : Nat) : Int) - (((4 * Qk + 1) % 2 ^ j : Nat) : Int) +
          ((borrow (4 * Rk + pair) (4 * Qk + 1) j).toNat : Int) * ((2 ^ j : Nat) : Int) -
          (((Ak % 2 ^ j + Bk % 2 ^ j) % 2 ^ j : Nat) : Int) := by
        simp only [lhsQ, rhsQ, m] at hsum_eq ⊢
        grind
      have hpow_pos : (0 : Int) < ((2 ^ j : Nat) : Int) := by omega
      by_cases hgt : 1 ≤ lhsQ - rhsQ
      · have : ((2 ^ j : Nat) : Int) ≤ (lhsQ - rhsQ) * ((2 ^ j : Nat) : Int) := by
          have := Int.mul_le_mul_of_nonneg_right hgt (by omega : (0 : Int) ≤ ((2 ^ j : Nat) : Int))
          omega
        omega
      · by_cases hlt : lhsQ - rhsQ ≤ -1
        · have : (lhsQ - rhsQ) * ((2 ^ j : Nat) : Int) ≤ -((2 ^ j : Nat) : Int) := by
            have := Int.mul_le_mul_of_nonneg_right hlt (by omega : (0 : Int) ≤ ((2 ^ j : Nat) : Int))
            omega
          omega
        · omega
    refine ⟨hmain, ?_, ?_⟩
    · have h01 : (0 : Int) ≤ ((rippleCarry Ak Bk j).toNat : Int) ∧ ((rippleCarry Ak Bk j).toNat : Int) ≤ 1 := by
        cases rippleCarry Ak Bk j <;> simp
      rw [← hmain]
      assumption
    · cases hc : rippleCarry Ak Bk j <;>
        cases hb1 : borrow (4 * Rkm1 + pairPrev) (4 * Qkm1 + 1) (j - 2) <;>
        cases hq : Qk.testBit (j - 3) <;>
        cases hb2 : borrow (4 * Rk + pair) (4 * Qk + 1) j <;>
        (rw [hc, hb1, hq, hb2] at hmain; simp at hmain ⊢)

/-- **General `K`-LUT DAG Fanin Bound**:
    Expanding a single wire through `m` LUTs of width `≤ K` can cover at most `1 + m * (K - 1)`
    distinct primary inputs. -/
theorem lut_dag_fanin_lower_bound (K m N : Nat) (hK : 1 ≤ K)
    (hCover : N ≤ 1 + m * (K - 1)) :
    (N - 1 + (K - 2)) / (K - 1) ≤ m ∨ K = 1 := by
  by_cases hK1 : K = 1
  · right; assumption
  · left
    have hpos : 0 < K - 1 := by omega
    have h1 : N - 1 + (K - 2) < (m + 1) * (K - 1) := by
      have : (m + 1) * (K - 1) = m * (K - 1) + (K - 1) := by grind
      omega
    have hlt : (N - 1 + (K - 2)) / (K - 1) < m + 1 := Nat.div_lt_of_lt_mul (by
      have : (K - 1) * (m + 1) = (m + 1) * (K - 1) := Nat.mul_comm _ _
      omega)
    omega

/-- Recursive count of distinct non-`p` data inputs absorbed by a chain of `m` conditional `K`-LUTs,
    each sharing polarity pin `p` and feeding its single carry output into the next LUT:
    the first LUT absorbs `≤ K - 1` data bits (plus `p`), and each additional LUT replaces `1` carry
    wire with `≤ K - 2` fresh data bits (plus `p`), covering at most `1 + m * (K - 2)` data bits! -/
@[simp] def condCarryMaxDataInputs (K : Nat) : Nat → Nat
  | 0     => 1
  | m + 1 => condCarryMaxDataInputs K m + (K - 2)

theorem condCarryMaxDataInputs_eq (K m : Nat) :
    condCarryMaxDataInputs K m = 1 + m * (K - 2) := by
  induction m with
  | zero => simp
  | succ r ih =>
    simp only [condCarryMaxDataInputs, ih]
    grind

/-- **Stage-64 6-LUT Fanin Lower Bound Theorem (Tight at 32 LUT-6s!)**:
    Computing the Stage-64 final sign bit depends on `128` non-`p` data inputs
    (`a[3:0]` = 4 bits, `S_63[2..63]` = 62 bits, `Q_63[1..62]` = 62 bits) plus polarity `p = Q_63[0]`.
    Any shared-`p` conditional 6-LUT carry chain absorbing all `128` data bits satisfies `32 ≤ m`,
    matching our delivered 32-LUT Stage-64 (`1 c_4 + 30 carry2 + 1 sign5 = 32` LUT-6s)! -/
theorem stage64_fanin_lower_bound (m : Nat)
    (hCover : 128 ≤ condCarryMaxDataInputs 6 m) :
    32 ≤ m := by
  rw [condCarryMaxDataInputs_eq] at hCover
  omega

/-! ## 4. Track 2 — Depth Architecture (Normalized Piecewise-Quadratic + Heron-Newton + `mod 2^66` Rounding) -/

/-! ### 4.1 Even-Exponent Normalization -/

/-- Even-exponent scaling identity: `Nat.sqrt (a * 4^s) / 2^s = Nat.sqrt a` for all `a, s : Nat`. -/
theorem sqrt_mul_pow4_div_pow2 (a s : Nat) :
    Nat.sqrt (a * 4 ^ s) / 2 ^ s = Nat.sqrt a := by
  set q := Nat.sqrt a
  have hq1 : q * q ≤ a := Nat.sqrt_le a
  have hq2 : a < (q + 1) * (q + 1) := Nat.lt_succ_sqrt a
  have hp2pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hp4pos : 0 < 4 ^ s := by rw [pow4_eq_pow2_sq]; apply Nat.mul_pos hp2pos hp2pos
  have hlo : (q * 2 ^ s) * (q * 2 ^ s) ≤ a * 4 ^ s := by
    have h1 : (q * 2 ^ s) * (q * 2 ^ s) = (q * q) * 4 ^ s := by rw [pow4_eq_pow2_sq]; grind
    rw [h1]
    apply Nat.mul_le_mul_right (4 ^ s) hq1
  have hhi : a * 4 ^ s < ((q + 1) * 2 ^ s) * ((q + 1) * 2 ^ s) := by
    have h1 : ((q + 1) * 2 ^ s) * ((q + 1) * 2 ^ s) = ((q + 1) * (q + 1)) * 4 ^ s := by
      rw [pow4_eq_pow2_sq]; grind
    rw [h1]
    apply Nat.mul_lt_mul_of_pos_right hq2 hp4pos
  have hsLo : q * 2 ^ s ≤ Nat.sqrt (a * 4 ^ s) := by
    by_cases hlt : Nat.sqrt (a * 4 ^ s) < q * 2 ^ s
    · have h1 : Nat.sqrt (a * 4 ^ s) + 1 ≤ q * 2 ^ s := by omega
      have h2 : (Nat.sqrt (a * 4 ^ s) + 1) * (Nat.sqrt (a * 4 ^ s) + 1) ≤ (q * 2 ^ s) * (q * 2 ^ s) :=
        Nat.mul_le_mul h1 h1
      have h3 : a * 4 ^ s < (Nat.sqrt (a * 4 ^ s) + 1) * (Nat.sqrt (a * 4 ^ s) + 1) :=
        Nat.lt_succ_sqrt (a * 4 ^ s)
      omega
    · omega
  have hsHi : Nat.sqrt (a * 4 ^ s) < (q + 1) * 2 ^ s := sqrt_lt_of_lt_sq hhi
  have hdiv : Nat.sqrt (a * 4 ^ s) = q * 2 ^ s + (Nat.sqrt (a * 4 ^ s) - q * 2 ^ s) := by omega
  have hrem : Nat.sqrt (a * 4 ^ s) - q * 2 ^ s < 2 ^ s := by
    have : (q + 1) * 2 ^ s = q * 2 ^ s + 2 ^ s := by grind
    omega
  rw [hdiv, Nat.add_comm, Nat.add_mul_div_right _ _ hp2pos, Nat.div_eq_of_lt hrem, Nat.zero_add]

/-- Parametric even-exponent normalization into `[4^(n-1), 4^n)` for any nonzero `a < 4^n`. -/
theorem exists_even_norm (n a : Nat) (hpos : 0 < a) (hlt : a < 4 ^ n) :
    ∃ s < n, 4 ^ (n - 1) ≤ a * 4 ^ s ∧ a * 4 ^ s < 4 ^ n := by
  induction n with
  | zero => simp at hlt; omega
  | succ m ih =>
    by_cases hge : 4 ^ m ≤ a
    · refine ⟨0, by omega, ?_, ?_⟩
      · simpa using hge
      · simpa using hlt
    · have hltm : a < 4 ^ m := by omega
      rcases ih hltm with ⟨s', hs'lt, hlo', hhi'⟩
      cases m with
      | zero => simp at hltm; omega
      | succ r =>
        refine ⟨s' + 1, by omega, ?_, ?_⟩
        · have h1 : a * 4 ^ (s' + 1) = (a * 4 ^ s') * 4 := by rw [Nat.pow_succ]; grind
          have h2 : 4 ^ (r + 1) = 4 ^ r * 4 := by rw [Nat.pow_succ]
          simp only [Nat.add_sub_cancel] at hlo' ⊢
          rw [h1, h2]
          apply Nat.mul_le_mul_right 4 hlo'
        · have h1 : a * 4 ^ (s' + 1) = (a * 4 ^ s') * 4 := by rw [Nat.pow_succ]; grind
          have h2 : 4 ^ (r + 2) = 4 ^ (r + 1) * 4 := by rw [Nat.pow_succ]
          rw [h1, h2]
          apply Nat.mul_lt_mul_of_pos_right hhi' (by omega)

/-- 128-bit even-exponent normalization into `[2^126, 2^128)` with exact root recovery. -/
theorem exists_even_norm_128 (a : Nat) (hpos : 0 < a) (hlt : a < 2 ^ 128) :
    ∃ s < 64, 2 ^ 126 ≤ a * 4 ^ s ∧ a * 4 ^ s < 2 ^ 128 ∧
      Nat.sqrt (a * 4 ^ s) / 2 ^ s = Nat.sqrt a := by
  have h4 : 4 ^ 64 = 2 ^ 128 := by decide
  have h4' : 4 ^ 63 = 2 ^ 126 := by decide
  rcases exists_even_norm 64 a hpos (by omega) with ⟨s, hslt, hlo, hhi⟩
  refine ⟨s, hslt, ?_, ?_, sqrt_mul_pow4_div_pow2 a s⟩
  · simp only [show 64 - 1 = 63 from rfl, h4'] at hlo; assumption
  · rw [h4] at hhi; assumption

/-- Full 128-bit even-exponent normalization spec (handling `A = 0` cleanly via `A_nz = (A != 0)`). -/
theorem norm_isqrt_spec (A s : Nat) :
    (if A = 0 then 0 else Nat.sqrt (A * 4 ^ s) / 2 ^ s) = Nat.sqrt A := by
  by_cases hA : A = 0
  · subst hA; simp; decide
  · simp [hA, sqrt_mul_pow4_div_pow2]

/-- Combined 4-level normalizer existence theorem for ALL `A < 2^128` (including `A = 0`). -/
theorem exists_even_norm_128_full (A : Nat) (hA : A < 2 ^ 128) :
    ∃ s < 64,
      (A ≠ 0 → 2 ^ 126 ≤ A * 4 ^ s ∧ A * 4 ^ s < 2 ^ 128) ∧
      (if A = 0 then 0 else Nat.sqrt (A * 4 ^ s) / 2 ^ s) = Nat.sqrt A := by
  by_cases h0 : A = 0
  · refine ⟨0, by omega, fun h => absurd h0 h, norm_isqrt_spec A 0⟩
  · rcases exists_even_norm_128 A (by omega) hA with ⟨s, hslt, hlo, hhi, _⟩
    refine ⟨s, hslt, fun _ => ⟨hlo, hhi⟩, norm_isqrt_spec A s⟩

/-! ### 4.2 Direct Degree-4 Piecewise Chebyshev (`K = 12`, `bias_g10 = 711`) & Heron/Newton Rounding -/

/-- **Parametric Direct Chebyshev Floor-Rounding Candidate Theorem**:
    For ANY `X : Nat`, fractional scale `S > 0`, and scaled estimate `Q_est` satisfying
    `S * √X ≤ Q_est ≤ S * √X + S` (stated purely in `Nat`:
    `S^2 * X ≤ Q_est^2` and `(Q_est - S)^2 ≤ S^2 * X`),
    the truncated candidate `Q_cand := Q_est / S` unconditionally satisfies
    `Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1`! -/
theorem chebyshev_floor_candidate (X Q_est S : Nat) (hS : 0 < S)
    (hLo : S * S * X ≤ Q_est * Q_est)
    (hHi : (Q_est - S) * (Q_est - S) ≤ S * S * X) :
    Q_est / S = Nat.sqrt X ∨ Q_est / S = Nat.sqrt X + 1 := by
  set Q_cand := Q_est / S
  set r := Nat.sqrt X
  have hrLo : r * r ≤ X := Nat.sqrt_le X
  have hrHi : X < (r + 1) * (r + 1) := Nat.lt_succ_sqrt X
  have hdm : S * Q_cand + Q_est % S = Q_est := Nat.div_add_mod Q_est S
  have hml : Q_est % S < S := Nat.mod_lt Q_est hS
  have hdivLo : Q_cand * S ≤ Q_est := by
    have : Q_cand * S = S * Q_cand := Nat.mul_comm _ _
    omega
  have hdivHi : Q_est < (Q_cand + 1) * S := by
    have : (Q_cand + 1) * S = S * Q_cand + S := by grind
    omega
  have hge : r ≤ Q_cand := by
    by_cases hlt : Q_cand < r
    · have h1 : Q_cand + 1 ≤ r := by omega
      have h2 : (Q_cand + 1) * S ≤ r * S := Nat.mul_le_mul_right S h1
      have h3 : Q_est < r * S := by omega
      have h4 : Q_est * Q_est < (r * S) * (r * S) := Nat.mul_lt_mul'' h3 h3
      have h5 : (r * S) * (r * S) = S * S * (r * r) := by grind
      have h6 : S * S * (r * r) ≤ S * S * X := Nat.mul_le_mul_left (S * S) hrLo
      omega
    · omega
  have hle : Q_cand ≤ r + 1 := by
    by_cases hgt : r + 2 ≤ Q_cand
    · have h1 : (r + 2) * S ≤ Q_cand * S := Nat.mul_le_mul_right S hgt
      have h2 : (r + 2) * S = (r + 1) * S + S := by grind
      have h3 : (r + 1) * S ≤ Q_est - S := by omega
      have h4 : ((r + 1) * S) * ((r + 1) * S) ≤ (Q_est - S) * (Q_est - S) := Nat.mul_le_mul h3 h3
      have h5 : ((r + 1) * S) * ((r + 1) * S) = S * S * ((r + 1) * (r + 1)) := by grind
      have hSSpos : 0 < S * S := Nat.mul_pos hS hS
      have h6 : S * S * X < S * S * ((r + 1) * (r + 1)) := Nat.mul_lt_mul_of_pos_left hrHi hSSpos
      omega
    · omega
  omega

/-- **Direct Degree-4 Piecewise Chebyshev (`K = 12`, 4096 bins, `bias_g10 = 711`) Interval Theorem**:
    For `X ∈ [2^126, 2^128)` and `2^10`-scaled estimate `Q_est_scaled` satisfying
    `0 < Q_est_scaled - 1024 * √X < 1024` (matching our proven `[+0.03213, +0.96810]` LSB interval),
    `Q_cand := Q_est_scaled / 1024` guarantees `Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1`! -/
theorem chebyshev_g10_candidate (X Q_est_scaled : Nat)
    (hLo : 1024 * 1024 * X < Q_est_scaled * Q_est_scaled)
    (hHi : (Q_est_scaled - 1024) * (Q_est_scaled - 1024) < 1024 * 1024 * X) :
    Q_est_scaled / 1024 = Nat.sqrt X ∨ Q_est_scaled / 1024 = Nat.sqrt X + 1 :=
  chebyshev_floor_candidate X Q_est_scaled 1024 (by omega) (by omega) (by omega)

/-! ### 4.2b Heron/Newton Quadratic Convergence & 1-Step Rounding Theorem -/

/-- Exact Heron iteration quadratic error identity: `(y^2 + x)^2 - 4 y^2 x = (y^2 - x)^2`. -/
theorem heron_step_identity (y x : Int) :
    (y * y + x) * (y * y + x) - 4 * y * y * x = (y * y - x) * (y * y - x) := by
  grind

/-- Exact inverse-square-root Newton iteration quadratic error identity:
    `4 - x * (r * (3 - x r^2))^2 = (1 - x r^2)^2 * (4 - x r^2)`. -/
theorem inv_sqrt_newton_identity (r x : Int) :
    4 - x * (r * (3 - x * r * r)) * (r * (3 - x * r * r)) =
      (1 - x * r * r) * (1 - x * r * r) * (4 - x * r * r) := by
  grind

/-- **Heron/Newton 1/2-LSB Candidate Theorem**:
    For ANY `X : Nat`, fractional precision `F ≥ 1`, and fixed-point estimate `Q_est`
    satisfying `|Q_est - 2^F * √X| ≤ 2^{F-1}` (stated purely in `Nat`:
    `(Q_est - 2^{F-1})^2 ≤ 4^F * X ≤ (Q_est + 2^{F-1})^2`),
    rounding `Q_cand := (Q_est + 2^{F-1}) / 2^F` unconditionally guarantees
    `Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1`! -/
theorem heron_half_lsb_candidate (X Q_est F : Nat) (hF : 1 ≤ F)
    (hLo : (Q_est - 2 ^ (F - 1)) * (Q_est - 2 ^ (F - 1)) ≤ 4 ^ F * X)
    (hHi : 4 ^ F * X ≤ (Q_est + 2 ^ (F - 1)) * (Q_est + 2 ^ (F - 1))) :
    let Q_cand := (Q_est + 2 ^ (F - 1)) / 2 ^ F
    Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1 := by
  dsimp only
  set H := 2 ^ (F - 1)
  set S := 2 ^ F
  set Q_cand := (Q_est + H) / S
  set r := Nat.sqrt X
  have hS : S = 2 * H := by
    have : F = (F - 1) + 1 := by omega
    simp only [S, H]
    conv_lhs => rw [this, Nat.pow_succ]
    omega
  have hSpos : 0 < S := Nat.two_pow_pos F
  have h4F : 4 ^ F = S * S := pow4_eq_pow2_sq F
  have hrLo : r * r ≤ X := Nat.sqrt_le X
  have hrHi : X < (r + 1) * (r + 1) := Nat.lt_succ_sqrt X
  have hdivLo : Q_cand * S ≤ Q_est + H := by
    have hdm : S * Q_cand + (Q_est + H) % S = Q_est + H := Nat.div_add_mod (Q_est + H) S
    have hmul : Q_cand * S = S * Q_cand := Nat.mul_comm Q_cand S
    omega
  have hdivHi : Q_est + H < (Q_cand + 1) * S := by
    have hdm : S * Q_cand + (Q_est + H) % S = Q_est + H := Nat.div_add_mod (Q_est + H) S
    have hml := Nat.mod_lt (Q_est + H) hSpos
    have h1 : (Q_cand + 1) * S = S * Q_cand + S := by grind
    omega
  -- Lower bound: `r ≤ Q_cand`
  have hge : r ≤ Q_cand := by
    by_cases hlt : Q_cand < r
    · have h1 : Q_cand + 1 ≤ r := by omega
      have h2 : (Q_cand + 1) * S ≤ r * S := Nat.mul_le_mul_right S h1
      have h3 : Q_est + H < r * S := by omega
      have h4 : (Q_est + H) * (Q_est + H) < (r * S) * (r * S) :=
        Nat.mul_lt_mul'' h3 h3
      have h5 : (r * S) * (r * S) = 4 ^ F * (r * r) := by rw [h4F]; grind
      have h6 : 4 ^ F * (r * r) ≤ 4 ^ F * X := Nat.mul_le_mul_left (4 ^ F) hrLo
      omega
    · omega
  -- Upper bound: `Q_cand ≤ r + 1`
  have hle : Q_cand ≤ r + 1 := by
    by_cases hgt : r + 2 ≤ Q_cand
    · have h1 : (r + 2) * S ≤ Q_cand * S := Nat.mul_le_mul_right S hgt
      have h2 : (r + 2) * S = (r + 1) * S + 2 * H := by rw [hS]; grind
      have h3 : (r + 1) * S ≤ Q_est - H := by omega
      have h4 : ((r + 1) * S) * ((r + 1) * S) ≤ (Q_est - H) * (Q_est - H) :=
        Nat.mul_le_mul h3 h3
      have h5 : ((r + 1) * S) * ((r + 1) * S) = 4 ^ F * ((r + 1) * (r + 1)) := by rw [h4F]; grind
      have h4pos : 0 < 4 ^ F := by rw [h4F]; apply Nat.mul_pos hSpos hSpos
      have h6 : 4 ^ F * X < 4 ^ F * ((r + 1) * (r + 1)) :=
        Nat.mul_lt_mul_of_pos_left hrHi h4pos
      omega
    · omega
  omega

/-- Exact 1-step conditional decrement when `Q_cand ∈ {Nat.sqrt X, Nat.sqrt X + 1}`. -/
theorem heron_one_step_round_exact (X Q_cand : Nat)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    (if Q_cand * Q_cand ≤ X then Q_cand else Q_cand - 1) = Nat.sqrt X := by
  have hrLo : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
  have hrHi : X < (Nat.sqrt X + 1) * (Nat.sqrt X + 1) := Nat.lt_succ_sqrt X
  rcases hCand with h0 | h1
  · subst h0; simp [hrLo]
  · subst h1; simp [Nat.not_le.mpr hrHi]

/-- End-to-end Heron/Newton 1/2-LSB estimate → exact `Nat.sqrt X`. -/
theorem heron_est_round_eq_sqrt (X Q_est F : Nat) (hF : 1 ≤ F)
    (hLo : (Q_est - 2 ^ (F - 1)) * (Q_est - 2 ^ (F - 1)) ≤ 4 ^ F * X)
    (hHi : 4 ^ F * X ≤ (Q_est + 2 ^ (F - 1)) * (Q_est + 2 ^ (F - 1))) :
    let Q_cand := (Q_est + 2 ^ (F - 1)) / 2 ^ F
    (if Q_cand * Q_cand ≤ X then Q_cand else Q_cand - 1) = Nat.sqrt X := by
  apply heron_one_step_round_exact
  apply heron_half_lsb_candidate X Q_est F hF hLo hHi

/-! ### 4.3 Exact `mod 2^66` Sign-Bit Rounding Theorem -/

/-- For any `X < 2^128` and `Q_cand ∈ {Nat.sqrt X, Nat.sqrt X + 1}`,
    the residual `X - Q_cand^2` strictly fits in 66-bit signed range `(-2^65, 2^65)`. -/
theorem diff_sq_bound_65 (X Q_cand : Nat) (hX : X < 2 ^ 128)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    -((2 ^ 65 : Nat) : Int) < (X : Int) - ((Q_cand * Q_cand : Nat) : Int) ∧
    (X : Int) - ((Q_cand * Q_cand : Nat) : Int) < ((2 ^ 65 : Nat) : Int) := by
  set r := Nat.sqrt X
  have hrLt : r < 2 ^ 64 := by
    apply sqrt_lt_pow2
    have hpow : 4 ^ 64 = 2 ^ 128 := by decide
    omega
  have hrLo : r * r ≤ X := Nat.sqrt_le X
  have hrHi : X < (r + 1) * (r + 1) := Nat.lt_succ_sqrt X
  have hpow65 : 2 ^ 65 = 2 * 2 ^ 64 := by decide
  rcases hCand with h0 | h1
  · subst h0
    have hupper : X - r * r ≤ 2 * r := by grind
    omega
  · subst h1
    have hlower : (r + 1) * (r + 1) - X ≤ 2 * r + 1 := by grind
    omega

/-- Bit 65 of 66-bit two's-complement `(X - Q_cand^2) mod 2^66` is `true` IFF `X < Q_cand^2`. -/
theorem mod_pow66_signBit_iff_lt (X Q_cand : Nat) (hX : X < 2 ^ 128)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    (twosComp 66 ((X : Int) - ((Q_cand * Q_cand : Nat) : Int))).testBit 65 =
      decide (X < Q_cand * Q_cand) := by
  have hb := diff_sq_bound_65 X Q_cand hX hCand
  have hsb := @twosComp_signBit 66 ((X : Int) - ((Q_cand * Q_cand : Nat) : Int))
    (by omega) (by omega) (by omega)
  simp only [show 66 - 1 = 65 from rfl] at hsb
  rw [hsb]
  by_cases hlt : X < Q_cand * Q_cand
  · have hneg : ¬(0 ≤ (X : Int) - ((Q_cand * Q_cand : Nat) : Int)) := by omega
    simp only [hlt, hneg, decide_true, decide_false, Bool.not_false]
  · have hnn : 0 ≤ (X : Int) - ((Q_cand * Q_cand : Nat) : Int) := by omega
    simp only [hlt, hnn, decide_true, decide_false, Bool.not_true]

private theorem nat_sub_mod_eq_twosComp (w a b : Nat) :
    (a % 2 ^ w + 2 ^ w - b % 2 ^ w) % 2 ^ w = twosComp w ((a : Int) - (b : Int)) := by
  have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
  have ha : a % 2 ^ w < 2 ^ w := Nat.mod_lt a hpos
  have hb : b % 2 ^ w < 2 ^ w := Nat.mod_lt b hpos
  have hge : b % 2 ^ w ≤ a % 2 ^ w + 2 ^ w := by omega
  have hcast :
      (((a % 2 ^ w + 2 ^ w - b % 2 ^ w) % 2 ^ w : Nat) : Int) =
      ((a : Int) - (b : Int)) % ((2 ^ w : Nat) : Int) := by
    rw [Int.natCast_emod, Int.natCast_sub hge, Int.natCast_add, Int.natCast_emod, Int.natCast_emod]
    have h1 : (((a : Int) % ((2 ^ w : Nat) : Int) + ((2 ^ w : Nat) : Int) -
        (b : Int) % ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int)) =
        (((a : Int) % ((2 ^ w : Nat) : Int) - (b : Int) % ((2 ^ w : Nat) : Int)) % ((2 ^ w : Nat) : Int)) := by
      have hrew : (a : Int) % ((2 ^ w : Nat) : Int) + ((2 ^ w : Nat) : Int) - (b : Int) % ((2 ^ w : Nat) : Int) =
          ((a : Int) % ((2 ^ w : Nat) : Int) - (b : Int) % ((2 ^ w : Nat) : Int)) + ((2 ^ w : Nat) : Int) := by omega
      rw [hrew, Int.add_emod_right]
    rw [h1, ← Int.sub_emod]
  simp only [twosComp]
  rw [← hcast]
  rfl

/-- Low-66-bit unsigned hardware rounding test:
    computing ONLY `(X % 2^66 - (Q_cand^2) % 2^66) mod 2^66`, its MSB (bit 65, i.e. `/ 2^65 == 1`)
    is `true` IFF `X < Q_cand^2`! -/
theorem nat_mod_pow66_signBit_iff_lt (X Q_cand : Nat) (hX : X < 2 ^ 128)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    (((X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66) / 2 ^ 65 == 1) =
      decide (X < Q_cand * Q_cand) := by
  have htc := nat_sub_mod_eq_twosComp 66 X (Q_cand * Q_cand)
  have hbit := mod_pow66_signBit_iff_lt X Q_cand hX hCand
  rw [← htc] at hbit
  set v := (X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66
  have hvlt : v < 2 ^ 66 := Nat.mod_lt _ (by decide)
  have hdivlt : v / 2 ^ 65 < 2 := Nat.div_lt_of_lt_mul (by
    have hpow : 2 ^ 66 = 2 ^ 65 * 2 := by decide
    omega)
  rw [← hbit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  cases hq : v / 2 ^ 65 with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ _ => omega

/-- Also holds with unreduced `X`: `((X + 2^66 - (Q_cand^2) % 2^66) % 2^66) / 2^65 == 1 ↔ X < Q_cand^2`. -/
theorem nat_mod_pow66_unreduced_signBit_iff_lt (X Q_cand : Nat) (hX : X < 2 ^ 128)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    (((X + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66) / 2 ^ 65 == 1) =
      decide (X < Q_cand * Q_cand) := by
  have hmod : (X + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66 =
      (X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66 := by
    have hqlt : (Q_cand * Q_cand) % 2 ^ 66 < 2 ^ 66 := Nat.mod_lt _ (by decide)
    have hrew1 : X + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66 = X + (2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) := by omega
    have hrew2 : X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66 =
        X % 2 ^ 66 + (2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) := by omega
    rw [hrew1, hrew2]
    conv_rhs => rw [Nat.add_mod]
    rw [Nat.add_mod, Nat.mod_mod]
  rw [hmod]
  apply nat_mod_pow66_signBit_iff_lt X Q_cand hX hCand

/-- End-to-end low-66-bit rounding recovers `Nat.sqrt X` exactly! -/
theorem mod_pow66_round_eq_sqrt (X Q_cand : Nat) (hX : X < 2 ^ 128)
    (hCand : Q_cand = Nat.sqrt X ∨ Q_cand = Nat.sqrt X + 1) :
    (if ((X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66).testBit 65
     then Q_cand - 1 else Q_cand) = Nat.sqrt X := by
  rw [nat_sub_mod_eq_twosComp, mod_pow66_signBit_iff_lt X Q_cand hX hCand]
  have h1 := heron_one_step_round_exact X Q_cand hCand
  by_cases hlt : X < Q_cand * Q_cand
  · have hnle : ¬(Q_cand * Q_cand ≤ X) := by omega
    simp only [hlt, decide_true, ↓reduceIte]
    simp only [hnle, ↓reduceIte] at h1
    assumption
  · have hle : Q_cand * Q_cand ≤ X := by omega
    simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    simp only [hle, ↓reduceIte] at h1
    assumption

/-- **End-to-End Degree-4 Chebyshev (`g10`) + `mod 2^66` Rounding Theorem**:
    For any `X < 2^128` and `2^10`-scaled Chebyshev estimate `Q_est_scaled` in `(0, 1)` LSB above `√X`,
    `Q_cand = Q_est_scaled / 1024` with low-66-bit sign-bit decrement computes `Nat.sqrt X`! -/
theorem chebyshev_g10_mod66_eq_sqrt (X Q_est_scaled : Nat) (hX : X < 2 ^ 128)
    (hLo : 1024 * 1024 * X < Q_est_scaled * Q_est_scaled)
    (hHi : (Q_est_scaled - 1024) * (Q_est_scaled - 1024) < 1024 * 1024 * X) :
    let Q_cand := Q_est_scaled / 1024
    (if ((X % 2 ^ 66 + 2 ^ 66 - (Q_cand * Q_cand) % 2 ^ 66) % 2 ^ 66).testBit 65
     then Q_cand - 1 else Q_cand) = Nat.sqrt X :=
  mod_pow66_round_eq_sqrt X (Q_est_scaled / 1024) hX (chebyshev_g10_candidate X Q_est_scaled hLo hHi)

/-! ### 4.3b Split Carry-Save (`split = 36`) `mod 2^66` Squaring Identity (Stage 4B + 4C) -/

/-- High-part square vanishes modulo `2^66`: `(Q_H * 2^36)^2 ≡ 0 (mod 2^66)` since `2^72 = 2^6 * 2^66`. -/
theorem split36_high_sq_mod66 (Q_H : Nat) :
    (Q_H * 2 ^ 36) * (Q_H * 2 ^ 36) % 2 ^ 66 = 0 := by
  have hpow : 2 ^ 36 * 2 ^ 36 = 2 ^ 6 * 2 ^ 66 := by decide
  have hmul : (Q_H * 2 ^ 36) * (Q_H * 2 ^ 36) = (Q_H * Q_H * 2 ^ 6) * 2 ^ 66 := by grind
  rw [hmul, Nat.mul_mod_left]

/-- **Split Carry-Save `mod 2^66` Squaring Identity (`split = 36`)**:
    For `Q_cand = u_int + v_int + Q_H * 2^36 + c_frac`, Stage 4B computes `Q_cand^2 mod 2^66`
    directly from Carry-Save `(u_int, v_int)`, `Q_H`, and `c_frac` (dropping `(Q_H * 2^36)^2`)
    without waiting for a `Q_cand` CPA! -/
theorem split36_cs_sq_mod66 (u_int v_int Q_H c_frac : Nat) :
    let Q_cand := u_int + v_int + Q_H * 2 ^ 36 + c_frac
    Q_cand * Q_cand % 2 ^ 66 =
      (u_int * u_int + v_int * v_int + 2 * u_int * v_int +
        2 * Q_H * (u_int + v_int) * 2 ^ 36 +
        2 * c_frac * (u_int + v_int + Q_H * 2 ^ 36) +
        c_frac * c_frac) % 2 ^ 66 := by
  dsimp only
  have hpow : 2 ^ 36 * 2 ^ 36 = 2 ^ 6 * 2 ^ 66 := by decide
  have hexp :
      (u_int + v_int + Q_H * 2 ^ 36 + c_frac) * (u_int + v_int + Q_H * 2 ^ 36 + c_frac) =
      (u_int * u_int + v_int * v_int + 2 * u_int * v_int +
        2 * Q_H * (u_int + v_int) * 2 ^ 36 +
        2 * c_frac * (u_int + v_int + Q_H * 2 ^ 36) +
        c_frac * c_frac) + (Q_H * Q_H * 2 ^ 6) * 2 ^ 66 := by
    grind
  rw [hexp, Nat.add_mul_mod_self_right]

/-- **End-to-End Stage 4B + Stage 4C Theorem**:
    Combining `split36_cs_sq_mod66` with `mod_pow66_round_eq_sqrt`, computing `sq_cs mod 2^66`
    directly from Carry-Save `(u_int, v_int)` and `Q_H` recovers `Nat.sqrt X`! -/
theorem split36_cs_mod66_round_eq_sqrt (X u_int v_int Q_H c_frac : Nat)
    (hX : X < 2 ^ 128)
    (hCand : (u_int + v_int + Q_H * 2 ^ 36 + c_frac) = Nat.sqrt X ∨
             (u_int + v_int + Q_H * 2 ^ 36 + c_frac) = Nat.sqrt X + 1) :
    let Q_cand := u_int + v_int + Q_H * 2 ^ 36 + c_frac
    let sq_cs :=
      (u_int * u_int + v_int * v_int + 2 * u_int * v_int +
        2 * Q_H * (u_int + v_int) * 2 ^ 36 +
        2 * c_frac * (u_int + v_int + Q_H * 2 ^ 36) +
        c_frac * c_frac) % 2 ^ 66
    (if ((X % 2 ^ 66 + 2 ^ 66 - sq_cs) % 2 ^ 66).testBit 65
     then Q_cand - 1 else Q_cand) = Nat.sqrt X := by
  dsimp only
  rw [← split36_cs_sq_mod66 u_int v_int Q_H c_frac]
  apply mod_pow66_round_eq_sqrt X (u_int + v_int + Q_H * 2 ^ 36 + c_frac) hX hCand

/-! ### 4.4 Native 6-LUT Arithmetic Building-Block Theorems -/

/-! #### (a) `6:3` LUT-6 Compressor -/

@[simp] def popcount6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat

@[simp] def comp63_s0 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount6 b0 b1 b2 b3 b4 b5).testBit 0
@[simp] def comp63_s1 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount6 b0 b1 b2 b3 b4 b5).testBit 1
@[simp] def comp63_s2 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount6 b0 b1 b2 b3 b4 b5).testBit 2

def comp63_s0_mask : Nat := 0x6996966996696996
def comp63_s1_mask : Nat := 0x8117177e177e7ee8
def comp63_s2_mask : Nat := 0xfee8e880e8808000

/-- Exact arithmetic weight preservation of the `6:3` compressor:
    `b0 + b1 + b2 + b3 + b4 + b5 = s0 + 2*s1 + 4*s2`. -/
theorem comp63_exact (b0 b1 b2 b3 b4 b5 : Bool) :
    b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat =
      (comp63_s0 b0 b1 b2 b3 b4 b5).toNat +
      2 * (comp63_s1 b0 b1 b2 b3 b4 b5).toNat +
      4 * (comp63_s2 b0 b1 b2 b3 b4 b5).toNat := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp63_s0_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp63_s0_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp63_s0 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp63_s1_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp63_s1_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp63_s1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp63_s2_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp63_s2_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp63_s2 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Native 3-cell `$lut` theorem for the `6:3` LUT-6 compressor. -/
theorem lut6_comp63_valid {env : NetEnv} {c0 c1 c2 : Cell}
    {a0 a1 a2 a3 a4 a5 y0 y1 y2 : Bit}
    (hv0 : cellValid env c0) (hv1 : cellValid env c1) (hv2 : cellValid env c2)
    (hs0 : c0.spec = .lut 6 comp63_s0_mask [a0, a1, a2, a3, a4, a5] [y0])
    (hs1 : c1.spec = .lut 6 comp63_s1_mask [a0, a1, a2, a3, a4, a5] [y1])
    (hs2 : c2.spec = .lut 6 comp63_s2_mask [a0, a1, a2, a3, a4, a5] [y2]) (t : Nat) :
    (evalBitAt (env t) a0).toNat + (evalBitAt (env t) a1).toNat +
      (evalBitAt (env t) a2).toNat + (evalBitAt (env t) a3).toNat +
      (evalBitAt (env t) a4).toNat + (evalBitAt (env t) a5).toNat =
    (evalBitAt (env t) y0).toNat + 2 * (evalBitAt (env t) y1).toNat +
      4 * (evalBitAt (env t) y2).toNat := by
  rw [lut6_eval_bit hv0 hs0 t, lut6_eval_bit hv1 hs1 t, lut6_eval_bit hv2 hs2 t,
      comp63_s0_mask_eq, comp63_s1_mask_eq, comp63_s2_mask_eq]
  apply comp63_exact

/-! #### (a2) Free-`CONST1` `7:3` LUT-6 Compressor (`1 + popcount(6)` in 3 LUT-6s!) -/

@[simp] def popcount7c1 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  1 + b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat

@[simp] def comp73_c1_s0 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount7c1 b0 b1 b2 b3 b4 b5).testBit 0
@[simp] def comp73_c1_s1 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount7c1 b0 b1 b2 b3 b4 b5).testBit 1
@[simp] def comp73_c1_s2 (b0 b1 b2 b3 b4 b5 : Bool) : Bool := (popcount7c1 b0 b1 b2 b3 b4 b5).testBit 2

def comp73_c1_s0_mask : Nat := 0x9669699669969669
def comp73_c1_s1_mask : Nat := 0xe88181178117177e
def comp73_c1_s2_mask : Nat := 0xfffefee8fee8e880

/-- Arithmetic weight preservation of the free-`CONST1` `7:3` compressor:
    `1 + b0 + b1 + b2 + b3 + b4 + b5 = s0 + 2*s1 + 4*s2` in 3 LUT-6s! -/
theorem comp73_c1_exact (b0 b1 b2 b3 b4 b5 : Bool) :
    1 + b0.toNat + b1.toNat + b2.toNat + b3.toNat + b4.toNat + b5.toNat =
      (comp73_c1_s0 b0 b1 b2 b3 b4 b5).toNat +
      2 * (comp73_c1_s1 b0 b1 b2 b3 b4 b5).toNat +
      4 * (comp73_c1_s2 b0 b1 b2 b3 b4 b5).toNat := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp73_c1_s0_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp73_c1_s0_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp73_c1_s0 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp73_c1_s1_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp73_c1_s1_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp73_c1_s1 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

theorem comp73_c1_s2_mask_eq (b0 b1 b2 b3 b4 b5 : Bool) :
    comp73_c1_s2_mask.testBit (lut6Idx b0 b1 b2 b3 b4 b5) = comp73_c1_s2 b0 b1 b2 b3 b4 b5 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> decide

/-- Native 3-cell `$lut` theorem for the free-`CONST1` `7:3` LUT-6 compressor. -/
theorem lut6_comp73_c1_valid {env : NetEnv} {c0 c1 c2 : Cell}
    {a0 a1 a2 a3 a4 a5 y0 y1 y2 : Bit}
    (hv0 : cellValid env c0) (hv1 : cellValid env c1) (hv2 : cellValid env c2)
    (hs0 : c0.spec = .lut 6 comp73_c1_s0_mask [a0, a1, a2, a3, a4, a5] [y0])
    (hs1 : c1.spec = .lut 6 comp73_c1_s1_mask [a0, a1, a2, a3, a4, a5] [y1])
    (hs2 : c2.spec = .lut 6 comp73_c1_s2_mask [a0, a1, a2, a3, a4, a5] [y2]) (t : Nat) :
    1 + (evalBitAt (env t) a0).toNat + (evalBitAt (env t) a1).toNat +
      (evalBitAt (env t) a2).toNat + (evalBitAt (env t) a3).toNat +
      (evalBitAt (env t) a4).toNat + (evalBitAt (env t) a5).toNat =
    (evalBitAt (env t) y0).toNat + 2 * (evalBitAt (env t) y1).toNat +
      4 * (evalBitAt (env t) y2).toNat := by
  rw [lut6_eval_bit hv0 hs0 t, lut6_eval_bit hv1 hs1 t, lut6_eval_bit hv2 hs2 t,
      comp73_c1_s0_mask_eq, comp73_c1_s1_mask_eq, comp73_c1_s2_mask_eq]
  apply comp73_c1_exact

/-! #### (b) `3:2` CSA Exactness (Bit-Level & Word-Level) -/

/-- Exact 1-bit `3:2` Carry-Save Adder identity: `a + b + c = (a ^^ b ^^ c) + 2 * maj(a, b, c)`. -/
theorem csa32_bit_exact (a b c : Bool) :
    a.toNat + b.toNat + c.toNat = ((a ^^ b) ^^ c).toNat + 2 * (boolMaj a b c).toNat := by
  cases a <;> cases b <;> cases c <;> decide

/-- Bitwise `3:2` CSA sum and carry words on `Nat`. -/
@[simp] def csa32Sum (a b c : Nat) : Nat := (a ^^^ b) ^^^ c
@[simp] def csa32Carry (a b c : Nat) : Nat := (a &&& b) ||| (a &&& c) ||| (b &&& c)

theorem csa32Sum_testBit (a b c i : Nat) :
    (csa32Sum a b c).testBit i = ((a.testBit i ^^ b.testBit i) ^^ c.testBit i) := by
  simp [csa32Sum, Nat.testBit_xor]

theorem csa32Carry_testBit (a b c i : Nat) :
    (csa32Carry a b c).testBit i = boolMaj (a.testBit i) (b.testBit i) (c.testBit i) := by
  simp [csa32Carry, boolMaj, Nat.testBit_or, Nat.testBit_and]

private theorem testBit_two_mul_succ (x i : Nat) :
    (2 * x).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
  rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_div_right _ (by omega)]

private theorem nat_div2_xor (a b : Nat) : (a ^^^ b) / 2 = a / 2 ^^^ b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_xor]

private theorem nat_div2_and (a b : Nat) : (a &&& b) / 2 = a / 2 &&& b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_and]

private theorem nat_div2_or (a b : Nat) : (a ||| b) / 2 = a / 2 ||| b / 2 := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two, Nat.testBit_or]

private theorem nat_mod2_eq_testBit0 (x : Nat) : x % 2 = (x.testBit 0).toNat := by
  rw [Nat.testBit_zero]
  have hm : x % 2 < 2 := Nat.mod_lt x (by omega)
  cases h : x % 2 with
  | zero => simp
  | succ k =>
    cases k with
    | zero => simp
    | succ _ => omega

private theorem csa32_nat_exact_aux (n : Nat) :
    ∀ a b c : Nat, a < 2 ^ n → b < 2 ^ n → c < 2 ^ n →
      csa32Sum a b c + 2 * csa32Carry a b c = a + b + c := by
  induction n with
  | zero =>
    intro a b c ha hb hc
    simp at ha hb hc
    have : a = 0 ∧ b = 0 ∧ c = 0 := by omega
    rcases this with ⟨rfl, rfl, rfl⟩
    rfl
  | succ k ih =>
    intro a b c ha hb hc
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have ha' : a / 2 < 2 ^ k := by omega
    have hb' : b / 2 < 2 ^ k := by omega
    have hc' : c / 2 < 2 ^ k := by omega
    have hih := ih (a / 2) (b / 2) (c / 2) ha' hb' hc'
    have hsumDiv : csa32Sum a b c / 2 = csa32Sum (a / 2) (b / 2) (c / 2) := by
      simp [csa32Sum, nat_div2_xor]
    have hcarDiv : csa32Carry a b c / 2 = csa32Carry (a / 2) (b / 2) (c / 2) := by
      simp [csa32Carry, nat_div2_or, nat_div2_and]
    have hbit0 := csa32_bit_exact (a.testBit 0) (b.testBit 0) (c.testBit 0)
    have hsumMod : csa32Sum a b c % 2 = ((a.testBit 0 ^^ b.testBit 0) ^^ c.testBit 0).toNat := by
      rw [nat_mod2_eq_testBit0, csa32Sum_testBit]
    have hcarMod : csa32Carry a b c % 2 = (boolMaj (a.testBit 0) (b.testBit 0) (c.testBit 0)).toNat := by
      rw [nat_mod2_eq_testBit0, csa32Carry_testBit]
    have haMod : a % 2 = (a.testBit 0).toNat := nat_mod2_eq_testBit0 a
    have hbMod : b % 2 = (b.testBit 0).toNat := nat_mod2_eq_testBit0 b
    have hcMod : c % 2 = (c.testBit 0).toNat := nat_mod2_eq_testBit0 c
    have hda := Nat.div_add_mod a 2
    have hdb := Nat.div_add_mod b 2
    have hdc := Nat.div_add_mod c 2
    have hds := Nat.div_add_mod (csa32Sum a b c) 2
    have hdca := Nat.div_add_mod (csa32Carry a b c) 2
    omega

/-- Exact word-level `3:2` CSA identity for ALL `a, b, c : Nat`:
    `csa32Sum a b c + 2 * csa32Carry a b c = a + b + c`. -/
theorem csa32_nat_exact (a b c : Nat) :
    csa32Sum a b c + 2 * csa32Carry a b c = a + b + c := by
  set n := a + b + c + 1
  have hlt (x : Nat) : x < 2 ^ x := Nat.lt_two_pow_self
  have ha : a < 2 ^ n := Nat.lt_of_lt_of_le (hlt a) (Nat.pow_le_pow_right (by omega) (by omega))
  have hb : b < 2 ^ n := Nat.lt_of_lt_of_le (hlt b) (Nat.pow_le_pow_right (by omega) (by omega))
  have hc : c < 2 ^ n := Nat.lt_of_lt_of_le (hlt c) (Nat.pow_le_pow_right (by omega) (by omega))
  apply csa32_nat_exact_aux n a b c ha hb hc

/-! #### (c) Fused 3-Row → `(g, p)` 6-LUT Exactness -/

/-- Fused 3-row carry-generate `g_i` and carry-propagate `p_i` computed in ONE LUT-6 level! -/
@[simp] def fused3RowG (ai bi ci am bm cm : Bool) : Bool :=
  ((ai ^^ bi) ^^ ci) && boolMaj am bm cm

@[simp] def fused3RowP (ai bi ci am bm cm : Bool) : Bool :=
  ((ai ^^ bi) ^^ ci) ^^ boolMaj am bm cm

def fused3RowG_mask : Nat := 0x9696960096000000
def fused3RowP_mask : Nat := 0x6969699669969696

theorem fused3RowG_mask_eq (ai bi ci am bm cm : Bool) :
    fused3RowG_mask.testBit (lut6Idx ai bi ci am bm cm) = fused3RowG ai bi ci am bm cm := by
  cases ai <;> cases bi <;> cases ci <;> cases am <;> cases bm <;> cases cm <;> decide

theorem fused3RowP_mask_eq (ai bi ci am bm cm : Bool) :
    fused3RowP_mask.testBit (lut6Idx ai bi ci am bm cm) = fused3RowP ai bi ci am bm cm := by
  cases ai <;> cases bi <;> cases ci <;> cases am <;> cases bm <;> cases cm <;> decide

/-- Soundness of fused 3-row `(g, p)` 6-LUTs: for all `i ≥ 1`, they compute the exact
    `(g_i, p_i)` inputs of the final 2-row addition `csa32Sum A B C + 2 * csa32Carry A B C = A + B + C`. -/
theorem fused3Row_gp_exact (A B C i : Nat) (hi : 1 ≤ i) :
    fused3RowG (A.testBit i) (B.testBit i) (C.testBit i)
      (A.testBit (i - 1)) (B.testBit (i - 1)) (C.testBit (i - 1)) =
      ((csa32Sum A B C).testBit i && (2 * csa32Carry A B C).testBit i) ∧
    fused3RowP (A.testBit i) (B.testBit i) (C.testBit i)
      (A.testBit (i - 1)) (B.testBit (i - 1)) (C.testBit (i - 1)) =
      ((csa32Sum A B C).testBit i ^^ (2 * csa32Carry A B C).testBit i) := by
  cases i with
  | zero => omega
  | succ k =>
    simp only [Nat.add_sub_cancel, fused3RowG, fused3RowP,
      csa32Sum_testBit, testBit_two_mul_succ, csa32Carry_testBit]
    trivial

/-- Native `$lut` cell theorems for fused 3-row `(g, p)` 6-LUTs. -/
theorem lut6_fused3Row_gp_valid {env : NetEnv} {cg cp : Cell}
    {ai bi ci am bm cm yg yp : Bit}
    (hvg : cellValid env cg) (hvp : cellValid env cp)
    (hsg : cg.spec = .lut 6 fused3RowG_mask [ai, bi, ci, am, bm, cm] [yg])
    (hsp : cp.spec = .lut 6 fused3RowP_mask [ai, bi, ci, am, bm, cm] [yp]) (t : Nat) :
    evalBitAt (env t) yg =
      fused3RowG (evalBitAt (env t) ai) (evalBitAt (env t) bi) (evalBitAt (env t) ci)
        (evalBitAt (env t) am) (evalBitAt (env t) bm) (evalBitAt (env t) cm) ∧
    evalBitAt (env t) yp =
      fused3RowP (evalBitAt (env t) ai) (evalBitAt (env t) bi) (evalBitAt (env t) ci)
        (evalBitAt (env t) am) (evalBitAt (env t) bm) (evalBitAt (env t) cm) := by
  rw [lut6_eval_bit hvg hsg t, lut6_eval_bit hvp hsp t, fused3RowG_mask_eq, fused3RowP_mask_eq]
  trivial

/-! #### (d) 3-Way Parallel Prefix `(G, P)` Composition & Fused Sum 6-LUT -/

/-- Binary parallel-prefix `(G, P)` associative operator. -/
@[simp] def gpOp (hi lo : Bool × Bool) : Bool × Bool :=
  (hi.1 || (hi.2 && lo.1), hi.2 && lo.2)

/-- 3-way parallel-prefix `(G, P)` operator (fits in a single 5-LUT for `G` + 3-LUT for `P`). -/
@[simp] def gpOp3 (b2 b1 b0 : Bool × Bool) : Bool × Bool :=
  (b2.1 || (b2.2 && b1.1) || (b2.2 && b1.2 && b0.1), b2.2 && b1.2 && b0.2)

/-- Carry transfer function `applyGP (g, p) cin = g || (p && cin)`. -/
@[simp] def applyGP (gp : Bool × Bool) (cin : Bool) : Bool :=
  gp.1 || (gp.2 && cin)

theorem gpOp_assoc (a b c : Bool × Bool) :
    gpOp (gpOp a b) c = gpOp a (gpOp b c) := by
  rcases a with ⟨g2, p2⟩; rcases b with ⟨g1, p1⟩; rcases c with ⟨g0, p0⟩
  cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases g0 <;> cases p0 <;> rfl

theorem gpOp3_eq_gpOp (a b c : Bool × Bool) :
    gpOp3 a b c = gpOp a (gpOp b c) := by
  rcases a with ⟨g2, p2⟩; rcases b with ⟨g1, p1⟩; rcases c with ⟨g0, p0⟩
  cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases g0 <;> cases p0 <;> rfl

theorem applyGP_gpOp (a b : Bool × Bool) (cin : Bool) :
    applyGP (gpOp a b) cin = applyGP a (applyGP b cin) := by
  rcases a with ⟨g1, p1⟩; rcases b with ⟨g0, p0⟩
  cases g1 <;> cases p1 <;> cases g0 <;> cases p0 <;> cases cin <;> rfl

theorem applyGP_gpOp3 (a b c : Bool × Bool) (cin : Bool) :
    applyGP (gpOp3 a b c) cin = applyGP a (applyGP b (applyGP c cin)) := by
  rw [gpOp3_eq_gpOp, applyGP_gpOp, applyGP_gpOp]

theorem applyGP_bit_eq_maj (a b cin : Bool) :
    applyGP (a && b, a ^^ b) cin = boolMaj a b cin := by
  cases a <;> cases b <;> cases cin <;> rfl

/-- Fused 3-block prefix merge + final sum XOR `s_j = p_j ^^ c_j` in ONE 6-LUT! -/
@[simp] def prefixSum3Fn (pj g2 p2 g1 p1 g0 : Bool) : Bool :=
  pj ^^ (g2 || (p2 && g1) || (p2 && p1 && g0))

def gp3G_mask : Nat := 0xeeeaeaea
def prefixSum3Mask : Nat := 0x5656566656665666

theorem gp3G_mask_eq (g2 p2 g1 p1 g0 : Bool) :
    gp3G_mask.testBit (lut5Idx g2 p2 g1 p1 g0) = (g2 || (p2 && g1) || (p2 && p1 && g0)) := by
  cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases g0 <;> decide

theorem prefixSum3Mask_eq (pj g2 p2 g1 p1 g0 : Bool) :
    prefixSum3Mask.testBit (lut6Idx pj g2 p2 g1 p1 g0) = prefixSum3Fn pj g2 p2 g1 p1 g0 := by
  cases pj <;> cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases g0 <;> decide

/-- `prefixSum3Fn` equals `pj ^^ applyGP (gpOp (g2, p2) (g1, p1)) g0`. -/
theorem prefixSum3_eq (pj g2 p2 g1 p1 g0 : Bool) :
    prefixSum3Fn pj g2 p2 g1 p1 g0 = (pj ^^ applyGP (gpOp (g2, p2) (g1, p1)) g0) := by
  cases pj <;> cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases g0 <;> rfl

/-- Native `$lut` cell theorem for the fused 3-block prefix + sum 6-LUT. -/
theorem lut6_prefixSum3_valid {env : NetEnv} {c : Cell}
    {pj g2 p2 g1 p1 g0 y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 prefixSum3Mask [pj, g2, p2, g1, p1, g0] [y]) (t : Nat) :
    evalBitAt (env t) y =
      (evalBitAt (env t) pj ^^
        applyGP (gpOp (evalBitAt (env t) g2, evalBitAt (env t) p2)
                      (evalBitAt (env t) g1, evalBitAt (env t) p1))
          (evalBitAt (env t) g0)) := by
  rw [lut6_eval_bit hcv hsp t, prefixSum3Mask_eq, prefixSum3_eq]

/-- Prefix `(G, P)` fold over bit range `[0, j)` of `A + B`. -/
@[simp] def prefixRangeGP (A B : Nat) : Nat → Bool × Bool
  | 0     => (false, true)
  | j + 1 => gpOp (A.testBit j && B.testBit j, A.testBit j ^^ B.testBit j) (prefixRangeGP A B j)

/-- Exact bridge: parallel prefix `(G, P)` over `[0, j)` computes `rippleCarry A B j`. -/
theorem prefixRangeGP_eq_rippleCarry (A B j : Nat) :
    (prefixRangeGP A B j).1 = rippleCarry A B j := by
  have haux : ∀ k, applyGP (prefixRangeGP A B k) false = rippleCarry A B k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih =>
      simp only [prefixRangeGP, rippleCarry]
      rw [applyGP_gpOp, ih, applyGP_bit_eq_maj]
  have h1 := haux j
  simp only [applyGP, Bool.and_false, Bool.or_false] at h1
  assumption

/-! #### (e) Radix-4 Booth Partial-Product 5-LUT Exactness & Full Sum Identity -/

/-- Radix-4 Booth digit `d ∈ {-2, -1, 0, +1, +2}` from 3 overlapping multiplier bits `(y2, y1, y0)`. -/
@[simp] def boothDigit (y2 y1 y0 : Bool) : Int :=
  -2 * (y2.toNat : Int) + (y1.toNat : Int) + (y0.toNat : Int)

/-- Native 5-LUT Radix-4 Booth partial-product bit (Variant A: `neg = y2`, uniform 2's complement). -/
@[simp] def boothPPBit (y2 y1 y0 xj xjm1 : Bool) : Bool :=
  let isSingle := y1 ^^ y0
  let isDouble := (y2 ^^ y1) && !isSingle
  let mag := (isSingle && xj) || (isDouble && xjm1)
  mag ^^ y2

/-- Native 5-LUT Radix-4 Booth partial-product bit (Variant B: `neg = y2 && !(y1 && y0)`, zero for `111`). -/
@[simp] def boothPPBitNoNeg0 (y2 y1 y0 xj xjm1 : Bool) : Bool :=
  let isSingle := y1 ^^ y0
  let isDouble := (y2 ^^ y1) && !isSingle
  let mag := (isSingle && xj) || (isDouble && xjm1)
  mag ^^ (y2 && !(y1 && y0))

def boothPPBitMask : Nat := 0xd4e896aa
def boothPPBitNoNeg0Mask : Nat := 0x5468162a

theorem boothPPBitMask_eq (y2 y1 y0 xj xjm1 : Bool) :
    boothPPBitMask.testBit (lut5Idx y2 y1 y0 xj xjm1) = boothPPBit y2 y1 y0 xj xjm1 := by
  cases y2 <;> cases y1 <;> cases y0 <;> cases xj <;> cases xjm1 <;> decide

theorem boothPPBitNoNeg0Mask_eq (y2 y1 y0 xj xjm1 : Bool) :
    boothPPBitNoNeg0Mask.testBit (lut5Idx y2 y1 y0 xj xjm1) = boothPPBitNoNeg0 y2 y1 y0 xj xjm1 := by
  cases y2 <;> cases y1 <;> cases y0 <;> cases xj <;> cases xjm1 <;> decide

/-- Native `$lut` cell theorem for the Radix-4 Booth partial-product 5-LUT. -/
theorem lut5_boothPPBit_valid {env : NetEnv} {c : Cell}
    {y2 y1 y0 xj xjm1 y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 boothPPBitMask [y2, y1, y0, xj, xjm1] [y]) (t : Nat) :
    evalBitAt (env t) y =
      boothPPBit (evalBitAt (env t) y2) (evalBitAt (env t) y1) (evalBitAt (env t) y0)
        (evalBitAt (env t) xj) (evalBitAt (env t) xjm1) := by
  rw [lut5_eval_bit hcv hsp t, boothPPBitMask_eq]

/-- `w`-bit unsigned Booth partial product word matching `boothPPBit` at every bit `j < w`. -/
@[simp] def boothPPWord (w : Nat) (y2 y1 y0 : Bool) (x : Nat) : Nat :=
  let mag :=
    if y1 ^^ y0 then x
    else if y2 ^^ y1 then 2 * x
    else 0
  if y2 then 2 ^ w - 1 - mag else mag

private theorem testBit_two_mul_zero (x : Nat) : (2 * x).testBit 0 = false := by
  rw [Nat.testBit_zero]; simp

/-- Every bit `j < w` of `boothPPWord` is computed by ONE 5-LUT (`boothPPBit`). -/
theorem boothPPWord_testBit (w : Nat) (y2 y1 y0 : Bool) (x j : Nat)
    (hw : 2 ≤ w) (hx : x < 2 ^ (w - 2)) (hj : j < w) :
    (boothPPWord w y2 y1 y0 x).testBit j =
      boothPPBit y2 y1 y0 (x.testBit j) (if j = 0 then false else x.testBit (j - 1)) := by
  have h2xlt : 2 * x < 2 ^ w := by
    have hpow : 2 ^ w = 4 * 2 ^ (w - 2) := by
      have : w = (w - 2) + 2 := by omega
      conv_lhs => rw [this, Nat.pow_succ, Nat.pow_succ]
      omega
    omega
  have hxlt : x < 2 ^ w := by omega
  have h0lt : 0 < 2 ^ w := Nat.two_pow_pos w
  have h2bit : (2 * x).testBit j = if j = 0 then false else x.testBit (j - 1) := by
    cases j with
    | zero => simp [testBit_two_mul_zero]
    | succ k => simp [testBit_two_mul_succ]
  cases y2 <;> cases y1 <;> cases y0 <;>
    simp only [boothPPWord, boothPPBit, Bool.xor_self, Bool.xor_false, Bool.xor_true,
      Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  · simp
  · simp
  · simp
  · simp [h2bit]
  · rw [testBit_complement_sub w (2 * x) j h2xlt hj, h2bit]; simp
  · rw [testBit_complement_sub w x j hxlt hj]; simp
  · rw [testBit_complement_sub w x j hxlt hj]; simp
  · rw [testBit_complement_sub w 0 j h0lt hj]; simp

/-- Exact signed two's-complement value of `boothPPWord`:
    `boothPPWord + y2 - y2 * 2^w = boothDigit(y2, y1, y0) * x`! -/
theorem boothPPWord_exact (w : Nat) (y2 y1 y0 : Bool) (x : Nat)
    (hw : 2 ≤ w) (hx : x < 2 ^ (w - 2)) :
    (boothPPWord w y2 y1 y0 x : Int) + (y2.toNat : Int) - (if y2 then ((2 ^ w : Nat) : Int) else 0) =
      boothDigit y2 y1 y0 * (x : Int) := by
  have hpow : 2 ^ w = 4 * 2 ^ (w - 2) := by
    have : w = (w - 2) + 2 := by omega
    conv_lhs => rw [this, Nat.pow_succ, Nat.pow_succ]
    omega
  have hpos : 1 ≤ 2 ^ w := Nat.two_pow_pos w
  cases y2 <;> cases y1 <;> cases y0 <;>
    (simp only [boothPPWord, boothDigit, Bool.toNat_true, Bool.toNat_false,
      Bool.xor_self, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte]; omega)

/-- Partial Radix-4 Booth recoded sum of the first `k` digits of `y`. -/
def boothRadix4Sum (y : Nat) : Nat → Int
  | 0     => 0
  | k + 1 =>
    boothRadix4Sum y k +
      boothDigit (y.testBit (2 * k + 1)) (y.testBit (2 * k))
        (if k = 0 then false else y.testBit (2 * k - 1)) * ((4 ^ k : Nat) : Int)

private theorem nat_mod_pow4_succ (y k : Nat) :
    y % 4 ^ (k + 1) =
      y % 4 ^ k + 4 ^ k * ((y.testBit (2 * k)).toNat + 2 * (y.testBit (2 * k + 1)).toNat) := by
  have h1 := nat_mod_pow2_succ y (2 * k)
  have h2 := nat_mod_pow2_succ y (2 * k + 1)
  have hp0 : 4 ^ k = 2 ^ (2 * k) := pow4_eq_pow2_two_mul k
  have hp1 : 4 ^ (k + 1) = 2 ^ (2 * k + 2) := by
    rw [pow4_eq_pow2_two_mul]; congr 1
  have hp2 : 2 ^ (2 * k + 1) = 2 * 2 ^ (2 * k) := by rw [Nat.pow_succ]; omega
  rw [hp1, h2, h1, ← hp0, hp2, ← hp0]
  grind

/-- Telescoping Radix-4 Booth invariant for any `k` groups of 2 bits. -/
theorem boothRadix4Sum_inv (y k : Nat) :
    boothRadix4Sum y k =
      ((y % 4 ^ k : Nat) : Int) -
      (if k = 0 then 0 else ((y.testBit (2 * k - 1)).toNat : Int) * ((4 ^ k : Nat) : Int)) := by
  induction k with
  | zero => simp [boothRadix4Sum]
  | succ m ih =>
    simp only [boothRadix4Sum, boothDigit]
    rw [ih, nat_mod_pow4_succ y m]
    have hpow4 : ((4 ^ (m + 1) : Nat) : Int) = 4 * ((4 ^ m : Nat) : Int) := by
      have : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [Nat.pow_succ]; omega
      omega
    have hsub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hsub, hpow4]
    cases m with
    | zero =>
      simp only [↓reduceIte, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.one_mul]
      push_cast; grind
    | succ r =>
      simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte]
      push_cast; grind

/-- Exact full Radix-4 Booth recoding sum: `m + 1` digits reconstruct ANY unsigned `y < 4^m`! -/
theorem boothRadix4Sum_exact (m y : Nat) (hy : y < 4 ^ m) :
    boothRadix4Sum y (m + 1) = (y : Int) := by
  rw [boothRadix4Sum_inv]
  have hlt : y < 4 ^ (m + 1) := by
    have : 4 ^ (m + 1) = 4 * 4 ^ m := by rw [Nat.pow_succ]; omega
    omega
  have hmod : y % 4 ^ (m + 1) = y := Nat.mod_eq_of_lt hlt
  have htop : y.testBit (2 * (m + 1) - 1) = false := by
    apply Nat.testBit_lt_two_pow
    have hpow : 4 ^ m = 2 ^ (2 * m) := pow4_eq_pow2_two_mul m
    have hle : 2 ^ (2 * m) ≤ 2 ^ (2 * (m + 1) - 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  simp [hmod, htop]

/-! #### (f) Carry-Save Wrap-Around Correction Identity -/

/-- Exact Carry-Save wrap-around algebraic identity:
    if `U + V = R + k * 2^W`, then `h * R = h * U + h * V - k * 2^W * h`. -/
theorem cs_wrap_correction_int (h U V R k : Int) (W : Nat)
    (hWrap : U + V = R + k * ((2 ^ W : Nat) : Int)) :
    h * R = h * U + h * V - k * ((2 ^ W : Nat) : Int) * h := by
  grind

/-- Exact unsigned `W`-bit Carry-Save wrap-around theorem:
    for `U, V < 2^W`, setting `R = (U + V) % 2^W` and carry-out `k = (U + V) / 2^W ∈ {0, 1}`,
    multiplying `h * R` reduces directly to `h * U + h * V - k * 2^W * h` without a CPA! -/
theorem cs_wrap_correction_nat (h U V W : Nat) (hU : U < 2 ^ W) (hV : V < 2 ^ W) :
    let R := (U + V) % 2 ^ W
    let k := (U + V) / 2 ^ W
    (k = 0 ∨ k = 1) ∧
    (h : Int) * (R : Int) =
      (h : Int) * (U : Int) + (h : Int) * (V : Int) -
      (k : Int) * ((2 ^ W : Nat) : Int) * (h : Int) := by
  dsimp only
  have hlt2 : (U + V) / 2 ^ W < 2 := Nat.div_lt_of_lt_mul (by omega)
  have hk : (U + V) / 2 ^ W = 0 ∨ (U + V) / 2 ^ W = 1 := by
    cases hq : (U + V) / 2 ^ W with
    | zero => left; rfl
    | succ m =>
      cases m with
      | zero => right; rfl
      | succ _ => omega
  have hdm : 2 ^ W * ((U + V) / 2 ^ W) + (U + V) % 2 ^ W = U + V :=
    Nat.div_add_mod (U + V) (2 ^ W)
  have hWrap : (U : Int) + (V : Int) =
      (((U + V) % 2 ^ W : Nat) : Int) + (((U + V) / 2 ^ W : Nat) : Int) * ((2 ^ W : Nat) : Int) := by
    have h1 : U + V = (U + V) % 2 ^ W + ((U + V) / 2 ^ W) * 2 ^ W := by grind
    omega
  refine ⟨hk, cs_wrap_correction_int (h : Int) (U : Int) (V : Int)
    (((U + V) % 2 ^ W : Nat) : Int) (((U + V) / 2 ^ W : Nat) : Int) W hWrap⟩

/-! #### (g) Shannon-Folded `c_55` Final Mux (Depth-27 Critical Path) -/

/-- **Shannon-Cofactor Final Mux Theorem**:
    Expanding `too_big = too_big_fn c_55` around carry `c_55` into pre-computed cofactors
    `out_0 = if too_big_fn false then Qm1_sh else Q_sh` and
    `out_1 = if too_big_fn true  then Qm1_sh else Q_sh`, the single final-level LUT
    `A_nz && (if c_55 then out_1 else out_0)` equals
    `if A_nz then (if too_big_fn c_55 then Qm1_sh else Q_sh) else false`! -/
theorem shannon_final_mux_eq (too_big_fn : Bool → Bool) (A_nz c_55 Qm1_sh Q_sh : Bool) :
    let out_0 := if too_big_fn false then Qm1_sh else Q_sh
    let out_1 := if too_big_fn true  then Qm1_sh else Q_sh
    (A_nz && (if c_55 then out_1 else out_0)) =
      (if A_nz then (if too_big_fn c_55 then Qm1_sh else Q_sh) else false) := by
  cases A_nz <;> cases c_55 <;> rfl

/-- Specialized Stage-4C prefix Shannon cofactor theorem:
    when `too_big = p_65 ^^ applyGP (g_hi, p_hi) c_55`, pre-computing both `c_55 ∈ {0, 1}`
    cofactors folds the upper-11-bit sign evaluation off the `c_55` critical path! -/
theorem shannon_prefix_final_mux_eq (A_nz c_55 p_65 g_hi p_hi Qm1_sh Q_sh : Bool) :
    let out_0 := if (p_65 ^^ applyGP (g_hi, p_hi) false) then Qm1_sh else Q_sh
    let out_1 := if (p_65 ^^ applyGP (g_hi, p_hi) true)  then Qm1_sh else Q_sh
    (A_nz && (if c_55 then out_1 else out_0)) =
      (if A_nz then (if (p_65 ^^ applyGP (g_hi, p_hi) c_55) then Qm1_sh else Q_sh) else false) :=
  shannon_final_mux_eq (fun c => p_65 ^^ applyGP (g_hi, p_hi) c) A_nz c_55 Qm1_sh Q_sh

/-! ## 5. Graphiti `≃_sync` Bridge Theorems -/

/-- Direct LRAT full-circuit combinational equivalence bridge (`mDst ≃_sync mSrc`). -/
theorem sqrt_lrat_syncEquiv (mSrc mDst : YosysModule) (cert : LratChecker.LratEquivCert)
    (hchk : LratChecker.checkLratEquiv mSrc mDst cert = true) :
    mDst.toStreamModule ≃_sync mSrc.toStreamModule :=
  Abstractor.checkLratEquiv_syncEquiv mSrc mDst cert hchk

/-- Certified 3-phase abstraction-lifting pipeline bridge (`mFinal ≃_sync mRaw`). -/
theorem sqrt_three_phase_syncEquiv
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratChecker.LratEquivCert)
    (hLift : LratChecker.checkLratEquiv mRaw mLifted certLift = true)
    (hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule)
    (hLower : LratChecker.checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule :=
  Abstractor.three_phase_lift_opt_lower_syncEquiv
    mRaw mLifted mArch mFinal certLift certLower hLift hArch hLower

/-- Modular assume-guarantee subblock replacement bridge under context invariant `Inv`. -/
theorem sqrt_subblock_inv_syncEquiv
    (m : YosysModule) (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (Inv : NetEnv → Prop)
    (hPart : ∀ c, c ∈ m.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m.ports, bitsCovered boundary p.bits)
    (hCtxInv : ∀ env, cellsValid ctxCells env → Inv env)
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hInitsPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (initsValid m.inits env₁ ↔ initsValid m.inits env₂))
    (hFwd : ∀ env, Inv env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, Inv env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    (concretiseSubblock m ctxCells optCells).toStreamModule ≃_sync m.toStreamModule :=
  Abstractor.subblock_replace_under_inv_syncEquiv
    m subCells ctxCells optCells boundary Inv hPart hPortsCov hCtxInv hCtxPres hInitsPres hFwd hBwd

/-- Spec-mediated combinational DAG equivalence bridge (`m₁ ≃_sync m₂` via shared `spec`). -/
theorem sqrt_combDag_spec_syncEquiv {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (spec : (p : Port) → (Nat → Bool) → BitVec p.bits.length)
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : CombLogicOpt.checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : CombLogicOpt.checkCombDag d₂ m₂ topo₂ = true)
    (hSpecDep : ∀ p ∈ m₁.outputPorts, ∀ st₁ st₂ : Nat → Bool,
      (∀ q ∈ m₁.inputPorts, evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) →
      spec p st₁ = spec p st₂)
    (hSpec₁ : ∀ env, m₁.valid env → ∀ p ∈ m₁.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t))
    (hSpec₂ : ∀ env, m₂.valid env → ∀ p ∈ m₁.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t)) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule :=
  CombLogicOpt.combDag_syncEquiv_of_valid_spec spec hPorts hDag₁ hDag₂ hSpecDep hSpec₁ hSpec₂

/-- Transitive cross-track equivalence: when both `mSize` and `mDepth` are LRAT-certified
    against `mBase`, they are synchronously equivalent to each other (`mSize ≃_sync mDepth`). -/
theorem sqrt_tracks_equiv_of_lrat
    (mBase mSize mDepth : YosysModule)
    (certSize certDepth : LratChecker.LratEquivCert)
    (hSize : LratChecker.checkLratEquiv mBase mSize certSize = true)
    (hDepth : LratChecker.checkLratEquiv mBase mDepth certDepth = true) :
    mSize.toStreamModule ≃_sync mDepth.toStreamModule :=
  syncEquiv_trans
    (Abstractor.checkLratEquiv_syncEquiv mBase mSize certSize hSize)
    (syncEquiv_symm (Abstractor.checkLratEquiv_syncEquiv mBase mDepth certDepth hDepth))

/-! ## 6. Mandatory `#print axioms` Verification for EVERY Public Theorem -/

#print axioms lut_eval_bit
#print axioms evalBitsWAt_toNat_5
#print axioms evalBitsWAt_toNat_6
#print axioms lut5_eval_bit
#print axioms lut6_eval_bit
#print axioms eq_sqrt_of_bounds
#print axioms sqrt_lt_of_lt_sq
#print axioms pow4_eq_pow2_sq
#print axioms pow4_eq_pow2_two_mul
#print axioms sqrt_lt_pow2
#print axioms twosComp_signBit
#print axioms add_div_pow2_eq
#print axioms add_testBit_eq
#print axioms add_mod_pow2_testBit_eq
#print axioms restRun_inv
#print axioms restoringSqrt_eq_sqrt
#print axioms restoringSqrt_64_eq_sqrt
#print axioms nonRestRun_inv
#print axioms nonRestRun_step_sq_eq
#print axioms nonRestRun_bridge_restRun
#print axioms nonRestRun_bounds
#print axioms nonRestRun_signBit
#print axioms nonRestRun_lsb_eq_sign
#print axioms nonRestoringSqrt_eq_sqrt
#print axioms nonRestoringSqrt_64_eq_sqrt
#print axioms nonRestAddend_mod_eq
#print axioms nonRestAddend_bits
#print axioms nonRest_twosComp_step_eq
#print axioms recoverCarry_eq_maj
#print axioms recoverCarry_eq_ite
#print axioms outRecovCondAddMask_eq
#print axioms outRecovCondAddSum_correct
#print axioms lut6_outRecovCondAdd_valid
#print axioms nonRest_low_bits_and_carries
#print axioms s3ElimS1Mask_eq
#print axioms c4ElimS1Mask_eq
#print axioms c4_s3_elim_s1_correct
#print axioms s4ElimS2Mask_eq
#print axioms c5ElimS2Mask_eq
#print axioms s6BypassMask_eq
#print axioms stage64Carry2Mask_eq
#print axioms stage64SignBitMask_eq
#print axioms lut6_stage64Carry2_valid
#print axioms lut6_c4ElimS1_valid
#print axioms rippleCarry_step2
#print axioms carry2Chain_eq_rippleCarry
#print axioms stage64_carry2_signBit_eq_sqrt_lsb
#print axioms c4_elim_alo_indep
#print axioms s4NoC4Mask_eq
#print axioms s4NoC4_correct
#print axioms lut6_s4NoC4_valid
#print axioms stage4_q60_elim_s3_3
#print axioms stage4_q60_elim_s3_3_128
#print axioms sdc_signBit_mutex
#print axioms borrow_succ
#print axioms sub_twosComp_testBit_eq
#print axioms local_Sk_borrow_eq
#print axioms local_carry_borrow_pos
#print axioms local_carry_borrow_neg
#print axioms lut_dag_fanin_lower_bound
#print axioms condCarryMaxDataInputs_eq
#print axioms stage64_fanin_lower_bound
#print axioms sqrt_mul_pow4_div_pow2
#print axioms exists_even_norm
#print axioms exists_even_norm_128
#print axioms norm_isqrt_spec
#print axioms exists_even_norm_128_full
#print axioms chebyshev_floor_candidate
#print axioms chebyshev_g10_candidate
#print axioms heron_step_identity
#print axioms inv_sqrt_newton_identity
#print axioms heron_half_lsb_candidate
#print axioms heron_one_step_round_exact
#print axioms heron_est_round_eq_sqrt
#print axioms diff_sq_bound_65
#print axioms mod_pow66_signBit_iff_lt
#print axioms nat_mod_pow66_signBit_iff_lt
#print axioms nat_mod_pow66_unreduced_signBit_iff_lt
#print axioms mod_pow66_round_eq_sqrt
#print axioms chebyshev_g10_mod66_eq_sqrt
#print axioms split36_high_sq_mod66
#print axioms split36_cs_sq_mod66
#print axioms split36_cs_mod66_round_eq_sqrt
#print axioms comp63_exact
#print axioms comp63_s0_mask_eq
#print axioms comp63_s1_mask_eq
#print axioms comp63_s2_mask_eq
#print axioms lut6_comp63_valid
#print axioms comp73_c1_exact
#print axioms comp73_c1_s0_mask_eq
#print axioms comp73_c1_s1_mask_eq
#print axioms comp73_c1_s2_mask_eq
#print axioms lut6_comp73_c1_valid
#print axioms csa32_bit_exact
#print axioms csa32Sum_testBit
#print axioms csa32Carry_testBit
#print axioms csa32_nat_exact
#print axioms fused3RowG_mask_eq
#print axioms fused3RowP_mask_eq
#print axioms fused3Row_gp_exact
#print axioms lut6_fused3Row_gp_valid
#print axioms gpOp_assoc
#print axioms gpOp3_eq_gpOp
#print axioms applyGP_gpOp
#print axioms applyGP_gpOp3
#print axioms applyGP_bit_eq_maj
#print axioms gp3G_mask_eq
#print axioms prefixSum3Mask_eq
#print axioms prefixSum3_eq
#print axioms lut6_prefixSum3_valid
#print axioms prefixRangeGP_eq_rippleCarry
#print axioms boothPPBitMask_eq
#print axioms boothPPBitNoNeg0Mask_eq
#print axioms lut5_boothPPBit_valid
#print axioms boothPPWord_testBit
#print axioms boothPPWord_exact
#print axioms boothRadix4Sum_inv
#print axioms boothRadix4Sum_exact
#print axioms cs_wrap_correction_int
#print axioms cs_wrap_correction_nat
#print axioms shannon_final_mux_eq
#print axioms shannon_prefix_final_mux_eq
#print axioms sqrt_lrat_syncEquiv
#print axioms sqrt_three_phase_syncEquiv
#print axioms sqrt_subblock_inv_syncEquiv
#print axioms sqrt_combDag_spec_syncEquiv
#print axioms sqrt_tracks_equiv_of_lrat

end Graphiti.RTLIL.SqrtIsolatedOpt
