/-
Isolated Formal Verification Proof Suite for Size- & Depth-Optimal 64x64 Multipliers
(`/tmp/epfl_blind_eval/multiplier/out/IsolatedOpt.lean`).

Self-contained single-file Lean 4 library importing strictly Graphiti core modules:
1. Native `$lut` (`WIDTH ≤ 6`) single-bit semantics (`lut_eval_bit`) & mask synthesis (`lutMaskOf`).
2. Intrinsic information-theoretic lower bounds (LUT-6 GPC 1.0 LUT/bit barrier, fan-in depth ≥ 3,
   shared-Y 6k Karatsuba 4-state carry obstruction, idealized 2x/level GPC depth floor).
3. Phase-1 lifted Radix-8 Booth 64x64 multiplier model (`radix8BoothMul64`, `radix8_booth_mul_eq`).
4. Final Size Architecture (`SKarat-Fused 64 -> 32 -> 16`, 3,091 LUT-6s, 123 levels):
   - Shift-and-Conditional-Add `n×m` base multiplier (`mulBaseShiftCondAdd`) + `S_1[n]` inlining,
   - Serial unsigned `cmp_lt` (6/5/3-LUTs) + `abs_diff` 6-LUT,
   - Output-recoverable `add`, `cond_add`, `cond_add_sub`, stride-4 6-LUT lookahead incrementer,
   - All 7 bit-0 & bit-2k algebraic Karatsuba fusion identities (`F[k], M[1], T[1], F[k+1], F[2k], F[2k+1], T[2k]`),
   - Executable 64x64 `sizeOptMul64` + `sizeOptMul64_eq` + `sizeOptMul64_bv_eq`.
5. Final Depth Architecture (`Depth-10 2-Bit Fused-Top Radix-4 Booth + GPC Tree + CPA v7`, 4,533 LUT-6s, 10 levels):
   - 2-bit Fused-Top Radix-4 Booth (`V_j` 6-LUTs + `const[65]` & `~s_30+6` folding + col 0..2 fusion),
   - All 7 native LUT-6 GPCs (`(6;3)`, `(5,1;3)`, `(3,2;3)`, `(3;2)`, `(4,1;3)`, `(5;3)`, `(2,2;3)`)
     + general bit-heap weight conservation (`heapReplace_sum_eq`),
   - CPA v7 primitives (3/4-bit `(G,P)` with disjointness `!(G && P)`, 2/3-way merges, 1-LUT carry-only
     2/3-way spine, carry-select `fin_csum`, fused 1-GP `fuse1_blk` & shared-M2 2-GP `fuse2_csum`),
   - Executable 64x64 `depthOptMul64` + `depthOptMul64_eq` + `depthOptMul64_bv_eq`.
6. Cross-architecture equivalence (`all_three_mul64_equiv`), Graphiti `≃_sync` bridges
   (`mul64_syncEquiv_of_valid_spec`, `mul64_combDagOrder_syncEquiv_of_valid_spec`,
   `mul64_three_phase_bridge`), and concrete kernel-checked `YosysModule` `≃_sync` instantiation.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor
import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.VerifiedLutOpt

namespace Multiplier.IsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedLutOpt hiding b2n
open Graphiti.RTLIL.Abstractor

/-- Convert `Bool` to `Nat` (`false ↦ 0`, `true ↦ 1`). -/
@[simp] def b2n (b : Bool) : Nat := if b then 1 else 0

/-! ## Section 1: Native `$lut` (`WIDTH ≤ 6`) Semantics & `lutMaskOf` Framework -/

theorem evalBitsNatAt_lt (st : Nat → Bool) (bs : List Bit) :
    evalBitsNatAt st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons, Nat.pow_succ]
    cases evalBitAt st b <;> simp <;> omega

/-- Single-bit semantics of a Yosys `$lut` cell extracted from `cellValid env c`
    via `congrArg BitVec.toNat`. -/
theorem lut_eval_bit {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w mask a [y]) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsNatAt (env t) a % 2 ^ w) := by
  simp only [cellValid, hsp] at hcv
  have h0 := congrArg BitVec.toNat (hcv t)
  simp only [evalBitsW_eq_evalBitsWAt, evalBitsWAt, evalLut, evalBitsNatAt,
             BitVec.toNat_ofNat] at h0
  cases h1 : evalBitAt (env t) y <;>
    cases h2 : mask.testBit (evalBitsNatAt (env t) a % 2 ^ w) <;>
    simp [h1, h2] at h0 ⊢

/-- When `a.length ≤ w`, the modulo `% 2 ^ w` simplifies away in `lut_eval_bit`. -/
theorem lut_eval_bit_of_len {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w mask a [y]) (hlen : a.length ≤ w) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsNatAt (env t) a) := by
  have h := lut_eval_bit hcv hsp t
  have hlt1 : evalBitsNatAt (env t) a < 2 ^ a.length := evalBitsNatAt_lt (env t) a
  have hlt2 : 2 ^ a.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hlen
  have hmod : evalBitsNatAt (env t) a % 2 ^ w = evalBitsNatAt (env t) a :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt1 hlt2)
  rw [hmod] at h
  apply h

/-- Construct a truth-table bitmask on `[0, n)` from a predicate `f : Nat → Bool`. -/
def lutMaskAux (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | k + 1 => lutMaskAux f k + if f k then 2 ^ k else 0

/-- Construct the `2 ^ w`-bit Yosys `$lut` mask for a `w`-input Boolean function `f`. -/
def lutMaskOf (w : Nat) (f : Nat → Bool) : Nat :=
  lutMaskAux f (2 ^ w)

private theorem lutMaskAux_lt (f : Nat → Bool) (n : Nat) : lutMaskAux f n < 2 ^ n := by
  induction n with
  | zero => simp [lutMaskAux]
  | succ k ih =>
    simp only [lutMaskAux, Nat.pow_succ]
    cases f k <;> simp <;> omega

private theorem add_pow2_testBit_lt {m k i : Nat} (hi : i < k) :
    (m + 2 ^ k).testBit i = m.testBit i := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
  have hsplit : 2 ^ k = 2 ^ i * (2 * 2 ^ (k - i - 1)) := by
    rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]
    congr 1; omega
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hdiv : (m + 2 ^ k) / 2 ^ i = m / 2 ^ i + 2 * 2 ^ (k - i - 1) := by
    rw [hsplit, Nat.add_mul_div_left _ _ hpos]
  rw [hdiv]
  simp [Nat.add_mod]

private theorem add_pow2_testBit_self {m k : Nat} (hm : m < 2 ^ k) :
    (m + 2 ^ k).testBit k = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hdiv : (m + 2 ^ k) / 2 ^ k = 1 := by
    rw [Nat.add_div_right _ hpos, Nat.div_eq_of_lt hm]
  simp [hdiv]

private theorem testBit_false_of_lt_pow2 {m k : Nat} (hm : m < 2 ^ k) :
    m.testBit k = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hm]
  simp

private theorem lutMaskAux_testBit (f : Nat → Bool) (n i : Nat) (hi : i < n) :
    (lutMaskAux f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [lutMaskAux]
    by_cases heq : i = k
    · subst heq
      cases hfk : f i
      · simp [testBit_false_of_lt_pow2 (lutMaskAux_lt f i)]
      · simp [add_pow2_testBit_self (lutMaskAux_lt f i)]
    · have hlt : i < k := by omega
      cases hfk : f k
      · simp [ih hlt]
      · simp [add_pow2_testBit_lt hlt, ih hlt]

theorem lutMaskOf_testBit (w : Nat) (f : Nat → Bool) (idx : Nat) (hidx : idx < 2 ^ w) :
    (lutMaskOf w f).testBit idx = f idx :=
  lutMaskAux_testBit f (2 ^ w) idx hidx

/-- Direct cell soundness for any `w`-input `$lut` synthesized by `lutMaskOf w f`. -/
theorem lut_eval_bit_mask {env : NetEnv} {c : Cell} {w : Nat} {f : Nat → Bool}
    {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w (lutMaskOf w f) a [y])
    (hlen : a.length ≤ w) (t : Nat) :
    evalBitAt (env t) y = f (evalBitsNatAt (env t) a) := by
  rw [lut_eval_bit_of_len hcv hsp hlen t]
  have hlt1 : evalBitsNatAt (env t) a < 2 ^ a.length := evalBitsNatAt_lt (env t) a
  have hlt2 : 2 ^ a.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hlen
  apply lutMaskOf_testBit w f _ (Nat.lt_of_lt_of_le hlt1 hlt2)

/-- LSB-first bit packing helpers for 2..6 Boolean inputs. -/
@[simp] def idx2 (x0 x1 : Bool) : Nat :=
  b2n x0 + 2 * b2n x1

@[simp] def idx3 (x0 x1 x2 : Bool) : Nat :=
  b2n x0 + 2 * (b2n x1 + 2 * b2n x2)

@[simp] def idx4 (x0 x1 x2 x3 : Bool) : Nat :=
  b2n x0 + 2 * (b2n x1 + 2 * (b2n x2 + 2 * b2n x3))

@[simp] def idx5 (x0 x1 x2 x3 x4 : Bool) : Nat :=
  b2n x0 + 2 * (b2n x1 + 2 * (b2n x2 + 2 * (b2n x3 + 2 * b2n x4)))

@[simp] def idx6 (x0 x1 x2 x3 x4 x5 : Bool) : Nat :=
  b2n x0 + 2 * (b2n x1 + 2 * (b2n x2 + 2 * (b2n x3 + 2 * (b2n x4 + 2 * b2n x5))))

private theorem evalBitsNatAt_2 (st : Nat → Bool) (b0 b1 : Bit) :
    evalBitsNatAt st [b0, b1] = idx2 (evalBitAt st b0) (evalBitAt st b1) := by
  simp [evalBitsNatAt, idx2, b2n]

private theorem evalBitsNatAt_3 (st : Nat → Bool) (b0 b1 b2 : Bit) :
    evalBitsNatAt st [b0, b1, b2] = idx3 (evalBitAt st b0) (evalBitAt st b1) (evalBitAt st b2) := by
  simp [evalBitsNatAt, idx3, b2n]

private theorem evalBitsNatAt_4 (st : Nat → Bool) (b0 b1 b2 b3 : Bit) :
    evalBitsNatAt st [b0, b1, b2, b3] =
      idx4 (evalBitAt st b0) (evalBitAt st b1) (evalBitAt st b2) (evalBitAt st b3) := by
  simp [evalBitsNatAt, idx4, b2n]

private theorem evalBitsNatAt_5 (st : Nat → Bool) (b0 b1 b2 b3 b4 : Bit) :
    evalBitsNatAt st [b0, b1, b2, b3, b4] =
      idx5 (evalBitAt st b0) (evalBitAt st b1) (evalBitAt st b2)
           (evalBitAt st b3) (evalBitAt st b4) := by
  simp [evalBitsNatAt, idx5, b2n]

private theorem evalBitsNatAt_6 (st : Nat → Bool) (b0 b1 b2 b3 b4 b5 : Bit) :
    evalBitsNatAt st [b0, b1, b2, b3, b4, b5] =
      idx6 (evalBitAt st b0) (evalBitAt st b1) (evalBitAt st b2)
           (evalBitAt st b3) (evalBitAt st b4) (evalBitAt st b5) := by
  simp [evalBitsNatAt, idx6, b2n]

private theorem testBit_b2n_zero (b : Bool) : (b2n b).testBit 0 = b := by
  cases b <;> decide

private theorem testBit_cons_zero (b : Bool) (n : Nat) :
    (b2n b + 2 * n).testBit 0 = b := by
  cases b <;> simp [Nat.testBit_zero] <;> omega

private theorem testBit_cons_succ (b : Bool) (n i : Nat) :
    (b2n b + 2 * n).testBit (i + 1) = n.testBit i := by
  rw [Nat.testBit_succ]
  have hdiv : (b2n b + 2 * n) / 2 = n := by cases b <;> simp <;> omega
  rw [hdiv]

@[simp] theorem testBit_idx2_0 (x0 x1 : Bool) : (idx2 x0 x1).testBit 0 = x0 := by
  simp only [idx2, testBit_cons_zero]
@[simp] theorem testBit_idx2_1 (x0 x1 : Bool) : (idx2 x0 x1).testBit 1 = x1 := by
  simp only [idx2, testBit_cons_succ, testBit_b2n_zero]

@[simp] theorem testBit_idx3_0 (x0 x1 x2 : Bool) : (idx3 x0 x1 x2).testBit 0 = x0 := by
  simp only [idx3, testBit_cons_zero]
@[simp] theorem testBit_idx3_1 (x0 x1 x2 : Bool) : (idx3 x0 x1 x2).testBit 1 = x1 := by
  simp only [idx3, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx3_2 (x0 x1 x2 : Bool) : (idx3 x0 x1 x2).testBit 2 = x2 := by
  simp only [idx3, testBit_cons_succ, testBit_b2n_zero]

@[simp] theorem testBit_idx4_0 (x0 x1 x2 x3 : Bool) : (idx4 x0 x1 x2 x3).testBit 0 = x0 := by
  simp only [idx4, testBit_cons_zero]
@[simp] theorem testBit_idx4_1 (x0 x1 x2 x3 : Bool) : (idx4 x0 x1 x2 x3).testBit 1 = x1 := by
  simp only [idx4, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx4_2 (x0 x1 x2 x3 : Bool) : (idx4 x0 x1 x2 x3).testBit 2 = x2 := by
  simp only [idx4, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx4_3 (x0 x1 x2 x3 : Bool) : (idx4 x0 x1 x2 x3).testBit 3 = x3 := by
  simp only [idx4, testBit_cons_succ, testBit_b2n_zero]

@[simp] theorem testBit_idx5_0 (x0 x1 x2 x3 x4 : Bool) :
    (idx5 x0 x1 x2 x3 x4).testBit 0 = x0 := by
  simp only [idx5, testBit_cons_zero]
@[simp] theorem testBit_idx5_1 (x0 x1 x2 x3 x4 : Bool) :
    (idx5 x0 x1 x2 x3 x4).testBit 1 = x1 := by
  simp only [idx5, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx5_2 (x0 x1 x2 x3 x4 : Bool) :
    (idx5 x0 x1 x2 x3 x4).testBit 2 = x2 := by
  simp only [idx5, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx5_3 (x0 x1 x2 x3 x4 : Bool) :
    (idx5 x0 x1 x2 x3 x4).testBit 3 = x3 := by
  simp only [idx5, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx5_4 (x0 x1 x2 x3 x4 : Bool) :
    (idx5 x0 x1 x2 x3 x4).testBit 4 = x4 := by
  simp only [idx5, testBit_cons_succ, testBit_b2n_zero]

@[simp] theorem testBit_idx6_0 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 0 = x0 := by
  simp only [idx6, testBit_cons_zero]
@[simp] theorem testBit_idx6_1 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 1 = x1 := by
  simp only [idx6, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx6_2 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 2 = x2 := by
  simp only [idx6, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx6_3 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 3 = x3 := by
  simp only [idx6, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx6_4 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 4 = x4 := by
  simp only [idx6, testBit_cons_succ, testBit_cons_zero]
@[simp] theorem testBit_idx6_5 (x0 x1 x2 x3 x4 x5 : Bool) :
    (idx6 x0 x1 x2 x3 x4 x5).testBit 5 = x5 := by
  simp only [idx6, testBit_cons_succ, testBit_b2n_zero]

/-! ## Section 2: Intrinsic Information-Theoretic Lower Bounds -/

/-- **LUT-6 GPC Compression Efficiency Lower Bound:**
    Any `≤ 6`-input GPC with `k ≤ 6` positive-weight inputs (max sum `M ≥ k`) and `m` output bits
    (`M < 2 ^ m`) satisfies `k - m ≤ m` (at least `1.0` LUT-6 per bit eliminated). -/
theorem gpc_lut6_efficiency_lb (k m M : Nat)
    (hk : k ≤ 6) (hMlo : k ≤ M) (hMhi : M < 2 ^ m) :
    k - m ≤ m := by
  have hklt : k < 2 ^ m := Nat.lt_of_le_of_lt hMlo hMhi
  match m with
  | 0 => simp at hklt; omega
  | 1 => simp at hklt; omega
  | 2 => simp at hklt; omega
  | _ + 3 => omega

/-- **Tightness Characterization of Optimal LUT-6 GPCs:**
    For `0 < k ≤ 6` and `k ≤ M < 2 ^ m`, equality `k - m = m` holds iff `k = 6 ∧ m = 3`. -/
theorem gpc_lut6_equality_iff (k m M : Nat)
    (hk : k ≤ 6) (hpos : 0 < k) (hMlo : k ≤ M) (hMhi : M < 2 ^ m) :
    k - m = m ↔ k = 6 ∧ m = 3 := by
  have hklt : k < 2 ^ m := Nat.lt_of_le_of_lt hMlo hMhi
  constructor
  · intro heq
    match m with
    | 0 => simp at hklt; omega
    | 1 => simp at hklt; omega
    | 2 => simp at hklt; omega
    | 3 => omega
    | _ + 4 => omega
  · intro ⟨hk6, hm3⟩
    omega

/-- **Complete Classification of Optimal 6-Input 3-Output GPCs (`(6;3)` and `(1,5;3)`):**
    Any 6 positive weights summing to `< 8` are either all `1` (`(6;3)`) or five `1`s and one `2` (`(1,5;3)`). -/
theorem gpc_lut6_optimal_weights_classify (w0 w1 w2 w3 w4 w5 : Nat)
    (h0 : 1 ≤ w0) (h1 : 1 ≤ w1) (h2 : 1 ≤ w2)
    (h3 : 1 ≤ w3) (h4 : 1 ≤ w4) (h5 : 1 ≤ w5)
    (hsum : w0 + w1 + w2 + w3 + w4 + w5 < 8) :
    (w0 = 1 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1 ∧ w4 = 1 ∧ w5 = 1) ∨
    (w0 + w1 + w2 + w3 + w4 + w5 = 7 ∧
     ((w0 = 2 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1 ∧ w4 = 1 ∧ w5 = 1) ∨
      (w0 = 1 ∧ w1 = 2 ∧ w2 = 1 ∧ w3 = 1 ∧ w4 = 1 ∧ w5 = 1) ∨
      (w0 = 1 ∧ w1 = 1 ∧ w2 = 2 ∧ w3 = 1 ∧ w4 = 1 ∧ w5 = 1) ∨
      (w0 = 1 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 2 ∧ w4 = 1 ∧ w5 = 1) ∨
      (w0 = 1 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1 ∧ w4 = 2 ∧ w5 = 1) ∨
      (w0 = 1 ∧ w1 = 1 ∧ w2 = 1 ∧ w3 = 1 ∧ w4 = 1 ∧ w5 = 2))) := by
  omega

/-- **Support Fan-In Depth Lower Bound (`6^2 < 128 ≤ 6^3`):**
    Any 6-LUT network depending on all 128 primary inputs requires depth at least 3. -/
theorem lut6_depth_lb_128 : 6 ^ 2 < 128 ∧ 128 ≤ 6 ^ 3 := by
  decide

theorem lut6_depth_ge_3_of_support_128 (d : Nat) (h : 128 ≤ 6 ^ d) : 3 ≤ d := by
  match d with
  | 0 => simp at h
  | 1 => simp at h
  | 2 => simp at h
  | _ + 3 => omega

/-- Slice carry `K = c_Y + c_0 + cb` in shared-`Y` (`Y = L_2 + H_0`) 6k Karatsuba recombination. -/
def sharedYCarry (m a0 b0 a1 b1 : Nat) : Int :=
  let B := 2 ^ m
  let p0 := a0 * b0; let L0 := p0 % B; let H0 := p0 / B
  let p2 := a1 * b1; let L2 := p2 % B
  let Y := L2 + H0; let cY := Y / B; let Ylo := Y % B
  let isAdd := decide (a1 < a0) ^^ decide (b1 < b0)
  let dA := if a1 < a0 then a0 - a1 else a1 - a0
  let dB := if b1 < b0 then b0 - b1 else b1 - b0
  let L1 := (dA * dB) % B
  let c0 := (L0 + Ylo) / B
  let s0 := (L0 + Ylo) % B
  let cb : Int := if isAdd then ((s0 + L1) / B : Nat) else if s0 < L1 then -1 else 0
  (cY : Int) + (c0 : Int) + cb

/-- **Shared-`Y` `6k` Karatsuba 4-State Carry Obstruction (`sharedY_karatsuba_4state_obstruction`):**
    Both addition (`K ∈ {0,1,2,3}`) and subtraction (`K ∈ {-1,0,1,2}`) attain 4 distinct carry states
    already at `m = 4`, strictly exceeding the 3-state capacity of two 1-bit carry-in adders/subtractors! -/
theorem sharedY_karatsuba_4state_obstruction :
    -- Addition mode achieves all 4 values {0, 1, 2, 3}:
    (sharedYCarry 4 0 1 0 0 = 0 ∧
     sharedYCarry 4 0 2 8 1 = 1 ∧
     sharedYCarry 4 1 5 6 2 = 2 ∧
     sharedYCarry 4 9 14 11 7 = 3) ∧
    -- Subtraction mode achieves all 4 values {-1, 0, 1, 2}:
    (sharedYCarry 4 0 1 2 8 = -1 ∧
     sharedYCarry 4 0 0 0 0 = 0 ∧
     sharedYCarry 4 1 1 1 15 = 1 ∧
     sharedYCarry 4 6 13 6 13 = 2) ∧
    -- Two 1-bit carries have at most 3 states ({0,1,2} for sum, {-1,0,1} for diff):
    (∀ c1 c2 : Bool, (b2n c1 : Int) + (b2n c2 : Int) ≠ 3 ∧
                     (b2n c1 : Int) - (b2n c2 : Int) ≠ 2) := by
  refine ⟨by decide, by decide, ?_⟩
  intro c1 c2
  cases c1 <;> cases c2 <;> decide

/-- **Idealized 2x-per-Level GPC Compression Depth Floor (`gpc_ideal_depth_lb`):**
    Even under an idealized 2x-per-level compressor oracle (`h_0 ≤ 2^d * h_d`):
    - From `h_1 = 32` to height `≤ 2` requires `d ≥ 4` compression levels (+ 1 Booth + 4 CPA ≥ Depth 9, ruling out Depth 8).
    - From actual peak `h_1 = 33` (col 65) to uniform height `≤ 2` requires `d ≥ 5` compression levels (+ 1 Booth + 4 CPA = Depth 10). -/
theorem gpc_ideal_depth_lb :
    (∀ d h : Nat, h ≤ 2 → 32 ≤ 2 ^ d * h → 4 ≤ d) ∧
    (∀ d h : Nat, h ≤ 2 → 33 ≤ 2 ^ d * h → 5 ≤ d) := by
  constructor
  · intro d h hh hle
    match d with
    | 0 => simp at hle; omega
    | 1 => simp at hle; omega
    | 2 => simp at hle; omega
    | 3 => simp at hle; omega
    | _ + 4 => omega
  · intro d h hh hle
    match d with
    | 0 => simp at hle; omega
    | 1 => simp at hle; omega
    | 2 => simp at hle; omega
    | 3 => simp at hle; omega
    | 4 => simp at hle; omega
    | _ + 5 => omega

/-! ## Section 3: Phase-1 Lifted Radix-8 Booth Array Model (`design/multiplier_base.json`) -/

private theorem mod_of_ge_lt {x m : Nat} (hge : m ≤ x) (hlt : x < 2 * m) :
    x % m = x - m := by
  have hsub : x = (x - m) + m := by omega
  conv_lhs => rw [hsub]
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem mod_pow2_succ (n i : Nat) :
    n % 2 ^ (i + 1) = n % 2 ^ i + b2n (n.testBit i) * 2 ^ i := by
  have h1 : n / 2 ^ i = 2 * (n / 2 ^ (i + 1)) + b2n (n.testBit i) := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hm : (n / 2 ^ i) % 2 = 0 ∨ (n / 2 ^ i) % 2 = 1 := by omega
    rcases hm with h0 | h0 <;> simp [h0, b2n] <;> omega
  have hdiv : n = 2 ^ i * (n / 2 ^ i) + n % 2 ^ i := (Nat.div_add_mod n (2 ^ i)).symm
  have hdiv2 : n = 2 ^ (i + 1) * (n / 2 ^ (i + 1)) + n % 2 ^ (i + 1) :=
    (Nat.div_add_mod n (2 ^ (i + 1))).symm
  rw [h1, Nat.mul_add, ← Nat.mul_assoc, show 2 ^ i * 2 = 2 ^ (i + 1) by rw [Nat.pow_succ]] at hdiv
  rw [Nat.mul_comm (2 ^ i) (b2n (n.testBit i))] at hdiv
  omega

/-- Previous-slice overlap bit `b[3k - 1]` (`false` for `k = 0`). -/
def booth8Lo (b k : Nat) : Bool :=
  match k with
  | 0 => false
  | k' + 1 => b.testBit (3 * k' + 2)

/-- Signed Radix-8 Booth digit `d8_k ∈ {-4, -3, -2, -1, 0, 1, 2, 3, 4}` for slice `k`. -/
def booth8Digit (b k : Nat) : Int :=
  (b2n (booth8Lo b k) : Int) + (b2n (b.testBit (3 * k)) : Int) +
    2 * (b2n (b.testBit (3 * k + 1)) : Int) -
    4 * (b2n (b.testBit (3 * k + 2)) : Int)

theorem booth8Digit_bounds (b k : Nat) :
    -4 ≤ booth8Digit b k ∧ booth8Digit b k ≤ 4 := by
  unfold booth8Digit
  cases booth8Lo b k <;> cases b.testBit (3 * k) <;>
    cases b.testBit (3 * k + 1) <;> cases b.testBit (3 * k + 2) <;>
    simp [b2n]

/-- Weighted sum of the first `n` signed Radix-8 Booth partial products. -/
def booth8WeightedSum (a b : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => booth8WeightedSum a b n + (booth8Digit b n * (a : Int)) * (8 ^ n : Nat)

/-- Executable Phase-1 lifted 22-slice Radix-8 Booth 64×64 multiplier. -/
def radix8BoothMul64 (a b : Nat) : Nat :=
  (booth8WeightedSum a b 22).toNat

private theorem booth8DigitSum_eq (b n : Nat) :
    booth8WeightedSum 1 b n + (b2n (booth8Lo b n) : Int) * (8 ^ n : Nat) =
      ((b % 2 ^ (3 * n) : Nat) : Int) := by
  induction n with
  | zero => simp [booth8WeightedSum, booth8Lo]
  | succ k ih =>
    have hmod1 := mod_pow2_succ b (3 * k)
    have hmod2 := mod_pow2_succ b (3 * k + 1)
    have hmod3 := mod_pow2_succ b (3 * k + 2)
    have h8k : (8 ^ k : Nat) = 2 ^ (3 * k) := by
      rw [show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_mul]
    have h8s : (8 ^ (k + 1) : Nat) = 8 * (8 ^ k : Nat) := by
      rw [Nat.pow_succ]; omega
    have h3s : 3 * (k + 1) = (3 * k + 2) + 1 := by omega
    rw [h3s, hmod3, hmod2, hmod1]
    simp only [booth8WeightedSum, booth8Digit, booth8Lo, Nat.pow_succ] at ih ⊢
    cases booth8Lo b k <;> cases b.testBit (3 * k) <;>
      cases b.testBit (3 * k + 1) <;> cases b.testBit (3 * k + 2) <;>
      simp [b2n] at ih ⊢ <;> grind

private theorem booth8WeightedSum_mul (a b n : Nat) :
    booth8WeightedSum a b n = booth8WeightedSum 1 b n * (a : Int) := by
  induction n with
  | zero => simp [booth8WeightedSum]
  | succ k ih =>
    simp only [booth8WeightedSum, ih]
    grind

theorem booth8Digit_top_nonneg (b : Nat) (hb : b < 2 ^ 64) :
    0 ≤ booth8Digit b 21 ∧ booth8Digit b 21 ≤ 2 := by
  have hb64 : b.testBit 64 = false := testBit_false_of_lt_pow2 hb
  have hb65 : b.testBit 65 = false :=
    testBit_false_of_lt_pow2 (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold booth8Digit
  simp only [hb64, hb65]
  cases booth8Lo b 21 <;> cases b.testBit 63 <;> simp [b2n]

/-- **Phase-1 Radix-8 Booth 64×64 Soundness (`radix8_booth_mul_eq`):**
    For ALL `a < 2^64`, `b < 2^64`, the 22-slice Radix-8 Booth decomposition sums to `a * b`. -/
theorem radix8_booth_mul_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    booth8WeightedSum a b 22 = ((a * b : Nat) : Int) ∧ radix8BoothMul64 a b = a * b := by
  have _ := ha
  have h1 := booth8DigitSum_eq b 22
  have hb65 : b.testBit 65 = false :=
    testBit_false_of_lt_pow2 (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  have hlo22 : booth8Lo b 22 = false := hb65
  have hmod : b % 2 ^ (3 * 22) = b :=
    Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hlo22, hmod] at h1
  simp only [b2n, Bool.false_eq_true, ↓reduceIte, Int.natCast_zero, Int.zero_mul, Int.add_zero] at h1
  have hsum : booth8WeightedSum a b 22 = ((a * b : Nat) : Int) := by
    rw [booth8WeightedSum_mul, h1, Int.natCast_mul, Int.mul_comm]
  refine ⟨hsum, ?_⟩
  rw [radix8BoothMul64, hsum]
  rfl

/-! ## Section 4: Final Size Architecture (`SKarat-Fused 64 → 32 → 16`, 3,091 LUT-6s, 123 levels) -/

/-! ### 4.1 Ripple-Carry Arithmetic & Output-Recoverable Primitives (`add`, `cond_add`, `cond_add_sub`, Stride-4 Incrementer) -/

/-- Binary carry into bit `i` of `a + b`. -/
def addCarry (a b i : Nat) : Bool :=
  decide (a % 2 ^ i + b % 2 ^ i ≥ 2 ^ i)

/-- Binary borrow into bit `i` of `a - b` (for `b ≤ a`). -/
def subBorrow (a b i : Nat) : Bool :=
  decide (a % 2 ^ i < b % 2 ^ i)

theorem nat_add_bit_and_carry (a b i : Nat) :
    (a + b).testBit i = (a.testBit i ^^ b.testBit i ^^ addCarry a b i) ∧
    addCarry a b (i + 1) =
      ((a.testBit i && b.testBit i) || (!(a + b).testBit i && (a.testBit i ^^ b.testBit i))) := by
  have ha := mod_pow2_succ a i
  have hb := mod_pow2_succ b i
  have hab := mod_pow2_succ (a + b) i
  have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; omega
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hma : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hmb : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hlo : (a + b) % 2 ^ i + b2n (addCarry a b i) * 2 ^ i = a % 2 ^ i + b % 2 ^ i := by
    unfold addCarry
    by_cases hge : a % 2 ^ i + b % 2 ^ i ≥ 2 ^ i
    · simp only [hge, decide_true, b2n, ↓reduceIte, Nat.one_mul]
      rw [Nat.add_mod, mod_of_ge_lt hge (by omega)]; omega
    · simp only [hge, decide_false, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  have hhi : (a + b) % 2 ^ (i + 1) + b2n (addCarry a b (i + 1)) * 2 ^ (i + 1) =
      a % 2 ^ (i + 1) + b % 2 ^ (i + 1) := by
    unfold addCarry
    have hma1 : a % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by omega)
    have hmb1 : b % 2 ^ (i + 1) < 2 ^ (i + 1) := Nat.mod_lt _ (by omega)
    by_cases hge : a % 2 ^ (i + 1) + b % 2 ^ (i + 1) ≥ 2 ^ (i + 1)
    · simp only [hge, decide_true, b2n, ↓reduceIte, Nat.one_mul]
      rw [Nat.add_mod, mod_of_ge_lt hge (by omega)]; omega
    · simp only [hge, decide_false, b2n, Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.add_zero]
      rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega)]
  have hsum : b2n ((a + b).testBit i) + 2 * b2n (addCarry a b (i + 1)) =
      b2n (a.testBit i) + b2n (b.testBit i) + b2n (addCarry a b i) := by
    have hmul : (b2n ((a + b).testBit i) + 2 * b2n (addCarry a b (i + 1))) * 2 ^ i =
        (b2n (a.testBit i) + b2n (b.testBit i) + b2n (addCarry a b i)) * 2 ^ i := by
      rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.mul_assoc, Nat.mul_left_comm 2 _ (2 ^ i), ← hpow]
      rw [ha, hb, hab] at hhi
      omega
    apply Nat.eq_of_mul_eq_mul_right hpos hmul
  cases hta : a.testBit i <;> cases htb : b.testBit i <;>
    cases htc : addCarry a b i <;> cases hts : (a + b).testBit i <;>
    cases htc1 : addCarry a b (i + 1) <;>
    simp [hta, htb, htc, hts, htc1, b2n] at hsum ⊢ <;> omega

theorem nat_sub_bit_and_borrow (a b i : Nat) (hle : b ≤ a) :
    (a - b).testBit i = (a.testBit i ^^ b.testBit i ^^ subBorrow a b i) ∧
    subBorrow a b (i + 1) =
      ((!a.testBit i && b.testBit i) || ((a - b).testBit i && !(a.testBit i ^^ b.testBit i))) := by
  have hadd : (a - b) + b = a := Nat.sub_add_cancel hle
  have hcarEq : ∀ j, subBorrow a b j = addCarry (a - b) b j := by
    intro j
    unfold subBorrow addCarry
    have hpos : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have hm1 : (a - b) % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    have hm2 : b % 2 ^ j < 2 ^ j := Nat.mod_lt _ hpos
    have hmod : a % 2 ^ j = ((a - b) % 2 ^ j + b % 2 ^ j) % 2 ^ j := by
      conv_lhs => rw [← hadd]
      rw [Nat.add_mod]
    by_cases hge : (a - b) % 2 ^ j + b % 2 ^ j ≥ 2 ^ j
    · have hlt : a % 2 ^ j < b % 2 ^ j := by
        rw [hmod, mod_of_ge_lt hge (by omega)]; omega
      simp [hge, hlt]
    · have hnge : ¬(a % 2 ^ j < b % 2 ^ j) := by
        rw [hmod, Nat.mod_eq_of_lt (by omega)]; omega
      simp [hge, hnge]
  have hbit := (nat_add_bit_and_carry (a - b) b i).1
  have hc1  := (nat_add_bit_and_carry (a - b) b i).2
  rw [hadd, ← hcarEq i] at hbit
  rw [hadd, ← hcarEq (i + 1)] at hc1
  cases ha : a.testBit i <;> cases hb : b.testBit i <;>
    cases hd : (a - b).testBit i <;> cases hbr : subBorrow a b i <;>
    simp [ha, hb, hd, hbr] at hbit hc1 ⊢ <;> grind

private theorem mul_pow2_testBit (k q i : Nat) :
    (2 ^ k * q).testBit i = if i < k then false else q.testBit (i - k) := by
  rw [Nat.mul_comm, ← Nat.shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases h : i < k
  · have hge : ¬(k ≤ i) := by omega
    simp [h, hge]
  · have hge : k ≤ i := by omega
    simp [h, hge]

/-- Output-recoverable carry & borrow recovery identities. -/
theorem or_carry_recovery (a b cin : Bool) :
    let s := a ^^ b ^^ cin
    ((a && b) || (!s && (a ^^ b))) = ((a && b) || (cin && (a ^^ b))) := by
  cases a <;> cases b <;> cases cin <;> decide

theorem or_borrow_recovery (a b bin : Bool) :
    let d := a ^^ b ^^ bin
    ((!a && b) || (d && !(a ^^ b))) = ((!a && b) || (bin && !(a ^^ b))) := by
  cases a <;> cases b <;> cases bin <;> decide

/-- 5-LUT Output-Recoverable Adder (`add`) step `s_{i+1}`. -/
def orAdd5Fn (idx : Nat) : Bool :=
  let a0 := idx.testBit 0; let b0 := idx.testBit 1; let s0 := idx.testBit 2
  let a1 := idx.testBit 3; let b1 := idx.testBit 4
  a1 ^^ b1 ^^ ((a0 && b0) || (!s0 && (a0 ^^ b0)))

def orAdd5Mask : Nat := lutMaskOf 5 orAdd5Fn

theorem orAdd5_lut_sound {env : NetEnv} {c : Cell} {a0 b0 s0 a1 b1 s1 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 orAdd5Mask [a0, b0, s0, a1, b1] [s1]) (t : Nat)
    (cin : Bool)
    (hs0 : evalBitAt (env t) s0 = (evalBitAt (env t) a0 ^^ evalBitAt (env t) b0 ^^ cin)) :
    evalBitAt (env t) s1 =
      (evalBitAt (env t) a1 ^^ evalBitAt (env t) b1 ^^
        ((evalBitAt (env t) a0 && evalBitAt (env t) b0) ||
          (cin && (evalBitAt (env t) a0 ^^ evalBitAt (env t) b0)))) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5, hs0]
  simp only [orAdd5Fn, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]
  rw [or_carry_recovery]

/-- 6-LUT Output-Recoverable Conditional Adder (`cond_add`: `A + (en ? B : 0)`). -/
def condAdd6Fn (idx : Nat) : Bool :=
  let en := idx.testBit 0; let a0 := idx.testBit 1; let b0 := idx.testBit 2
  let s0 := idx.testBit 3; let a1 := idx.testBit 4; let b1 := idx.testBit 5
  let be0 := en && b0; let be1 := en && b1
  a1 ^^ be1 ^^ ((a0 && be0) || (!s0 && (a0 ^^ be0)))

def condAdd6Mask : Nat := lutMaskOf 6 condAdd6Fn

theorem condAdd6_lut_sound {env : NetEnv} {c : Cell} {en a0 b0 s0 a1 b1 s1 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 condAdd6Mask [en, a0, b0, s0, a1, b1] [s1]) (t : Nat)
    (cin : Bool)
    (hs0 : evalBitAt (env t) s0 =
      (evalBitAt (env t) a0 ^^ (evalBitAt (env t) en && evalBitAt (env t) b0) ^^ cin)) :
    let ven := evalBitAt (env t) en
    let va0 := evalBitAt (env t) a0; let vb0 := evalBitAt (env t) b0
    let va1 := evalBitAt (env t) a1; let vb1 := evalBitAt (env t) b1
    evalBitAt (env t) s1 =
      (va1 ^^ (ven && vb1) ^^ ((va0 && (ven && vb0)) || (cin && (va0 ^^ (ven && vb0))))) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6, hs0]
  simp only [condAdd6Fn, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  rw [or_carry_recovery]

/-- 6-LUT Output-Recoverable Conditional Add/Sub (`cond_add_sub`: `is_add ? (A + B) : (A - B)`),
    matching `size_report.md` Section 5.3 directly with borrow recovery when `is_add = false`. -/
def condAddSubCB (isAdd a b r : Bool) : Bool :=
  if isAdd then (a && b) || (!r && (a ^^ b)) else (!a && b) || (r && !(a ^^ b))

def condAddSub6Fn (idx : Nat) : Bool :=
  let isAdd := idx.testBit 0
  let a0 := idx.testBit 1; let b0 := idx.testBit 2; let r0 := idx.testBit 3
  let a1 := idx.testBit 4; let b1 := idx.testBit 5
  a1 ^^ b1 ^^ condAddSubCB isAdd a0 b0 r0

def condAddSub6Mask : Nat := lutMaskOf 6 condAddSub6Fn

theorem condAddSub6_lut_sound {env : NetEnv} {c : Cell} {isAdd a0 b0 r0 a1 b1 r1 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 condAddSub6Mask [isAdd, a0, b0, r0, a1, b1] [r1]) (t : Nat)
    (cbIn : Bool)
    (hr0 : evalBitAt (env t) r0 = (evalBitAt (env t) a0 ^^ evalBitAt (env t) b0 ^^ cbIn)) :
    let vAdd := evalBitAt (env t) isAdd
    let va0  := evalBitAt (env t) a0; let vb0 := evalBitAt (env t) b0
    let va1  := evalBitAt (env t) a1; let vb1 := evalBitAt (env t) b1
    let cbOut := if vAdd then (va0 && vb0) || (cbIn && (va0 ^^ vb0))
                         else (!va0 && vb0) || (cbIn && !(va0 ^^ vb0))
    evalBitAt (env t) r1 = (va1 ^^ vb1 ^^ cbOut) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6, hr0]
  simp only [condAddSub6Fn, condAddSubCB, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  cases evalBitAt (env t) isAdd
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [or_borrow_recovery]
  · simp only [↓reduceIte]; rw [or_carry_recovery]

/-- **Stride-4 6-LUT Lookahead Incrementer (`incStride4_sound`, `incStride4_lut6_sound`):**
    Compresses 4 ripple incrementer stages (`146 -> 123` levels at 0 extra LUTs!):
    `s_{i+4} = a_{i+4} ^^ (a_{i+3} && a_{i+2} && a_{i+1} && a_i && !s_i)`. -/
def incStride4Fn (idx : Nat) : Bool :=
  let si := idx.testBit 0
  let a0 := idx.testBit 1; let a1 := idx.testBit 2
  let a2 := idx.testBit 3; let a3 := idx.testBit 4; let a4 := idx.testBit 5
  a4 ^^ (a3 && a2 && a1 && a0 && !si)

def incStride4Mask : Nat := lutMaskOf 6 incStride4Fn

theorem incStride4_sound (a0 a1 a2 a3 a4 cin : Bool) :
    let s0 := a0 ^^ cin; let c1 := a0 && cin
    let c2 := a1 && c1
    let c3 := a2 && c2
    let c4 := a3 && c3
    let s4 := a4 ^^ c4
    (a4 ^^ (a3 && a2 && a1 && a0 && !s0)) = s4 := by
  have h : ∀ (x0 x1 x2 x3 x4 c : Bool),
      (x4 ^^ (x3 && x2 && x1 && x0 && !(x0 ^^ c))) =
        (x4 ^^ (x3 && (x2 && (x1 && (x0 && c))))) := by decide
  apply h

theorem incStride4_lut6_sound {env : NetEnv} {c : Cell} {s0 a0 a1 a2 a3 a4 s4 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 incStride4Mask [s0, a0, a1, a2, a3, a4] [s4]) (t : Nat)
    (cin : Bool)
    (hs0 : evalBitAt (env t) s0 = (evalBitAt (env t) a0 ^^ cin)) :
    let va0 := evalBitAt (env t) a0; let va1 := evalBitAt (env t) a1
    let va2 := evalBitAt (env t) a2; let va3 := evalBitAt (env t) a3
    let va4 := evalBitAt (env t) a4
    evalBitAt (env t) s4 = (va4 ^^ (va3 && (va2 && (va1 && (va0 && cin))))) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6, hs0]
  simp only [incStride4Fn, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply incStride4_sound

/-! ### 4.2 Serial Unsigned Comparator (`cmp_lt`) & 6-LUT `abs_diff` -/

/-- General limb-split lemma for serial unsigned `<` comparison (`a % 2^(i+k) < b % 2^(i+k)`). -/
theorem cmp_lt_chunk_step (a b i k : Nat) :
    decide (a % 2 ^ (i + k) < b % 2 ^ (i + k)) =
      (decide ((a / 2 ^ i) % 2 ^ k < (b / 2 ^ i) % 2 ^ k) ||
        (decide ((a / 2 ^ i) % 2 ^ k = (b / 2 ^ i) % 2 ^ k) &&
          decide (a % 2 ^ i < b % 2 ^ i))) := by
  have hsplit : ∀ n : Nat, n % 2 ^ (i + k) = n % 2 ^ i + ((n / 2 ^ i) % 2 ^ k) * 2 ^ i := by
    intro n
    have h1 := (Nat.div_add_mod n (2 ^ i)).symm
    have h2 := (Nat.div_add_mod (n / 2 ^ i) (2 ^ k)).symm
    have h3 := (Nat.div_add_mod n (2 ^ (i + k))).symm
    have hpow : 2 ^ (i + k) = 2 ^ i * 2 ^ k := Nat.pow_add 2 i k
    have hdiv : (n / 2 ^ i) / 2 ^ k = n / 2 ^ (i + k) := by rw [hpow, Nat.div_div_eq_div_mul]
    rw [hdiv] at h2
    rw [h2, Nat.mul_add, ← Nat.mul_assoc, ← hpow, Nat.mul_comm (2 ^ i)] at h1
    omega
  have ha := hsplit a
  have hb := hsplit b
  have hpos : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hma : a % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  have hmb : b % 2 ^ i < 2 ^ i := Nat.mod_lt _ hpos
  set ah := (a / 2 ^ i) % 2 ^ k
  set bh := (b / 2 ^ i) % 2 ^ k
  by_cases hlt : ah < bh
  · have htot : a % 2 ^ (i + k) < b % 2 ^ (i + k) := by
      have h1 : (ah + 1) * 2 ^ i ≤ bh * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      omega
    simp [hlt, htot]
  · by_cases heq : ah = bh
    · rw [heq] at ha
      by_cases hlo : a % 2 ^ i < b % 2 ^ i
      · have htot : a % 2 ^ (i + k) < b % 2 ^ (i + k) := by omega
        simp [hlt, heq, hlo, htot]
      · have hntot : ¬(a % 2 ^ (i + k) < b % 2 ^ (i + k)) := by omega
        simp [hlt, heq, hlo, hntot]
    · have hgt : bh < ah := by omega
      have hntot : ¬(a % 2 ^ (i + k) < b % 2 ^ (i + k)) := by
        have h1 : (bh + 1) * 2 ^ i ≤ ah * 2 ^ i := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1
        omega
      simp [hlt, heq, hntot]

/-- Bottom 3-bit 6-LUT for `cmp_lt`: `a[2:0] < b[2:0]`. -/
def cmpLt3Fn (idx : Nat) : Bool :=
  let a := b2n (idx.testBit 0) + 2 * b2n (idx.testBit 1) + 4 * b2n (idx.testBit 2)
  let b := b2n (idx.testBit 3) + 2 * b2n (idx.testBit 4) + 4 * b2n (idx.testBit 5)
  decide (a < b)

def cmpLt3Mask : Nat := lutMaskOf 6 cmpLt3Fn

theorem cmpLt3_lut6_sound {env : NetEnv} {c : Cell} {a0 a1 a2 b0 b1 b2 y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 cmpLt3Mask [a0, a1, a2, b0, b1, b2] [y]) (t : Nat) :
    let va := b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) + 4 * b2n (evalBitAt (env t) a2)
    let vb := b2n (evalBitAt (env t) b0) + 2 * b2n (evalBitAt (env t) b1) + 4 * b2n (evalBitAt (env t) b2)
    evalBitAt (env t) y = decide (va < vb) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6]
  simp only [cmpLt3Fn, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]

/-- 2-bit step 5-LUT for `cmp_lt`: `(a[i+1:i] < b[i+1:i]) || ((a[i+1:i] == b[i+1:i]) && lt_prev)`. -/
def cmpLt2StepFn (idx : Nat) : Bool :=
  let a := b2n (idx.testBit 0) + 2 * b2n (idx.testBit 1)
  let b := b2n (idx.testBit 2) + 2 * b2n (idx.testBit 3)
  let prev := idx.testBit 4
  decide (a < b) || (decide (a = b) && prev)

def cmpLt2StepMask : Nat := lutMaskOf 5 cmpLt2StepFn

theorem cmpLt2Step_lut5_sound {env : NetEnv} {c : Cell} {a0 a1 b0 b1 prev y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 cmpLt2StepMask [a0, a1, b0, b1, prev] [y]) (t : Nat) :
    let va := b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1)
    let vb := b2n (evalBitAt (env t) b0) + 2 * b2n (evalBitAt (env t) b1)
    evalBitAt (env t) y = (decide (va < vb) || (decide (va = vb) && evalBitAt (env t) prev)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5]
  simp only [cmpLt2StepFn, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]

/-- Top 1-bit 3-LUT for `cmp_lt`: `(!a && b) || ((a == b) && lt_prev)`. -/
def cmpLt1StepFn (idx : Nat) : Bool :=
  let a := idx.testBit 0; let b := idx.testBit 1; let prev := idx.testBit 2
  (!a && b) || ((a == b) && prev)

def cmpLt1StepMask : Nat := lutMaskOf 3 cmpLt1StepFn

theorem cmpLt1Step_lut3_sound {env : NetEnv} {c : Cell} {a b prev y : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 3 cmpLt1StepMask [a, b, prev] [y]) (t : Nat) :
    let va := b2n (evalBitAt (env t) a); let vb := b2n (evalBitAt (env t) b)
    evalBitAt (env t) y = (decide (va < vb) || (decide (va = vb) && evalBitAt (env t) prev)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_3]
  simp only [cmpLt1StepFn, testBit_idx3_0, testBit_idx3_1, testBit_idx3_2]
  cases evalBitAt (env t) a <;> cases evalBitAt (env t) b <;> cases evalBitAt (env t) prev <;> decide

/-- 6-LUT Absolute Difference (`abs_diff`: `sgn ? (B - A) : (A - B)` with borrow recovery). -/
def absDiff6Fn (idx : Nat) : Bool :=
  let sgn := idx.testBit 0
  let a0 := idx.testBit 1; let b0 := idx.testBit 2; let d0 := idx.testBit 3
  let a1 := idx.testBit 4; let b1 := idx.testBit 5
  let x0 := if sgn then b0 else a0
  let y0 := if sgn then a0 else b0
  let bout := (!x0 && y0) || (d0 && !(x0 ^^ y0))
  a1 ^^ b1 ^^ bout

def absDiff6Mask : Nat := lutMaskOf 6 absDiff6Fn

theorem absDiff6_lut_sound {env : NetEnv} {c : Cell} {sgn a0 b0 d0 a1 b1 d1 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 absDiff6Mask [sgn, a0, b0, d0, a1, b1] [d1]) (t : Nat)
    (bin : Bool)
    (hd0 : evalBitAt (env t) d0 = (evalBitAt (env t) a0 ^^ evalBitAt (env t) b0 ^^ bin)) :
    let vs := evalBitAt (env t) sgn
    let va0 := evalBitAt (env t) a0; let vb0 := evalBitAt (env t) b0
    let va1 := evalBitAt (env t) a1; let vb1 := evalBitAt (env t) b1
    let x0 := if vs then vb0 else va0
    let y0 := if vs then va0 else vb0
    evalBitAt (env t) d1 = (va1 ^^ vb1 ^^ ((!x0 && y0) || (bin && !(x0 ^^ y0)))) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6, hd0]
  simp only [absDiff6Fn, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  cases evalBitAt (env t) sgn
  · simp only [Bool.false_eq_true, ↓reduceIte]; rw [or_borrow_recovery]
  · simp only [↓reduceIte]
    cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) b0 <;> cases bin <;> simp

/-! ### 4.3 Fused Shift-and-Conditional-Add `n×m` Base Multiplier (`n^2 - 1` LUT-6s) -/

/-- Iterative shift-and-conditional-add accumulator `S_r = (S_{r-1} >> 1) + (b_r ? A : 0)`. -/
def mulShiftCondAddStep (a b : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | k + 1 =>
    let (lo, hi) := mulShiftCondAddStep a b k
    let s' := hi + if b.testBit k then a else 0
    (lo + (s' % 2) * 2 ^ k, s' / 2)

/-- Complete `n×m` Shift-and-Conditional-Add base multiplier. -/
def mulBaseShiftCondAdd (_n m a b : Nat) : Nat :=
  let (lo, hi) := mulShiftCondAddStep a b m
  lo + hi * 2 ^ m

private theorem mulShiftCondAddStep_inv (a b k : Nat) :
    let (lo, hi) := mulShiftCondAddStep a b k
    lo + hi * 2 ^ k = a * (b % 2 ^ k) := by
  induction k with
  | zero => simp [mulShiftCondAddStep, Nat.mod_one]
  | succ r ih =>
    simp only [mulShiftCondAddStep]
    rcases hp : mulShiftCondAddStep a b r with ⟨lo, hi⟩
    rw [hp] at ih
    dsimp only at ih ⊢
    have hmod := mod_pow2_succ b r
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by rw [Nat.pow_succ]; omega
    set s' := hi + if b.testBit r then a else 0
    have hs' : s' = 2 * (s' / 2) + s' % 2 := (Nat.div_add_mod s' 2).symm
    have hstep : lo + s' % 2 * 2 ^ r + s' / 2 * 2 ^ (r + 1) = lo + s' * 2 ^ r := by
      rw [hpow]; grind
    rw [hstep, hmod]
    cases hb : b.testBit r <;> simp [hb, b2n, s'] at ih ⊢ <;> grind

theorem mulShiftCondAddStep_hi_lt (n a b k : Nat) (ha : a < 2 ^ n) :
    (mulShiftCondAddStep a b k).2 < 2 ^ n := by
  induction k with
  | zero => simp [mulShiftCondAddStep]; apply Nat.pow_pos (by omega)
  | succ r ih =>
    simp only [mulShiftCondAddStep]
    cases b.testBit r <;> simp <;> omega

/-- **Shift-and-Conditional-Add Base Multiplier Soundness (`mulBaseShiftCondAdd_eq`):**
    For ALL `a < 2^n`, `b < 2^m`, `mulBaseShiftCondAdd n m a b = a * b`. -/
theorem mulBaseShiftCondAdd_eq (n m a b : Nat) (ha : a < 2 ^ n) (hb : b < 2 ^ m) :
    mulBaseShiftCondAdd n m a b = a * b := by
  have _ := ha
  unfold mulBaseShiftCondAdd
  have h := mulShiftCondAddStep_inv a b m
  rcases hp : mulShiftCondAddStep a b m with ⟨lo, hi⟩
  rw [hp] at h
  dsimp only at h ⊢
  rw [h, Nat.mod_eq_of_lt hb]

/-- **`S_1[n]` Inlining Identity (`mulBase_S1_top_inline`):**
    Eliminates the `n`-th carry-out LUT of row 1 in every `n×n` base multiplier (`256 -> 255` LUTs):
    for `S_1 = (b_0 ? A >> 1 : 0) + (b_1 ? A : 0)` with `a < 2^n` (`n ≥ 1`),
    `S_1.testBit n = (!S_1.testBit (n - 1) && b_1 && a.testBit (n - 1))`! -/
theorem mulBase_S1_top_inline (n a : Nat) (hn : 1 ≤ n) (ha : a < 2 ^ n) (b0 b1 : Bool) :
    let S1 := (if b0 then a / 2 else 0) + (if b1 then a else 0)
    S1.testBit n = (!S1.testBit (n - 1) && b1 && a.testBit (n - 1)) := by
  dsimp only
  have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, Nat.pow_succ]
    omega
  have hpos : 0 < 2 ^ (n - 1) := Nat.pow_pos (by omega)
  have hdiv2 : a / 2 < 2 ^ (n - 1) := by omega
  cases b1 with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Bool.and_false, Bool.false_and]
    apply testBit_false_of_lt_pow2
    cases b0 <;> simp <;> omega
  | true =>
    simp only [↓reduceIte, Bool.and_true]
    cases haTop : a.testBit (n - 1) with
    | false =>
      simp only [Bool.and_false]
      have halt : a < 2 ^ (n - 1) := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at haTop
        have _ : 0 ≤ a / 2 ^ (n - 1) := Nat.zero_le _
        have hq : a / 2 ^ (n - 1) < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hq0 : a / 2 ^ (n - 1) = 0 := by
          by_cases h0 : a / 2 ^ (n - 1) = 0
          · apply h0
          · have h1 : a / 2 ^ (n - 1) = 1 := by omega
            simp [h1] at haTop
        have hdiv := Nat.div_add_mod a (2 ^ (n - 1))
        have hmod := Nat.mod_lt a hpos
        rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv
        omega
      apply testBit_false_of_lt_pow2
      cases b0 <;> simp <;> omega
    | true =>
      simp only [Bool.and_true]
      have hage : 2 ^ (n - 1) ≤ a := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at haTop
        have _ : 0 ≤ a / 2 ^ (n - 1) := Nat.zero_le _
        have hq : a / 2 ^ (n - 1) ≠ 0 := by
          intro h0; simp [h0] at haTop
        have hdiv := Nat.div_add_mod a (2 ^ (n - 1))
        rw [Nat.mul_comm] at hdiv
        have h1 : 1 * 2 ^ (n - 1) ≤ (a / 2 ^ (n - 1)) * 2 ^ (n - 1) :=
          Nat.mul_le_mul_right _ (by omega)
        omega
      set S1 := (if b0 then a / 2 else 0) + a
      have hS1lo : 2 ^ (n - 1) ≤ S1 := by cases b0 <;> simp [S1] <;> omega
      have hS1hi : S1 < 3 * 2 ^ (n - 1) := by cases b0 <;> simp [S1] <;> omega
      have hqRange : S1 / 2 ^ (n - 1) = 1 ∨ S1 / 2 ^ (n - 1) = 2 := by
        have _ : 0 ≤ S1 / 2 ^ (n - 1) := Nat.zero_le _
        have hdiv := Nat.div_add_mod S1 (2 ^ (n - 1))
        have hmod := Nat.mod_lt S1 hpos
        have hlt3 : S1 / 2 ^ (n - 1) < 3 := Nat.div_lt_of_lt_mul (by omega)
        have hge1 : 1 ≤ S1 / 2 ^ (n - 1) := by
          by_contra h0
          have hz : S1 / 2 ^ (n - 1) = 0 := by omega
          rw [hz, Nat.mul_zero, Nat.zero_add] at hdiv
          omega
        omega
      have hnDiv : S1 / 2 ^ n = (S1 / 2 ^ (n - 1)) / 2 := by
        rw [hpow, Nat.mul_comm, ← Nat.div_div_eq_div_mul]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hnDiv]
      rcases hqRange with h1 | h1 <;> simp [h1]

/-! ### 4.4 All 7 Bit-0 & Bit-`2k` Karatsuba Algebraic Fusion Identities (`size_report.md` Section 5.7) -/

private theorem mul_testBit_zero (x y : Nat) :
    (x * y).testBit 0 = (x.testBit 0 && y.testBit 0) := by
  rw [Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod]
  have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
  have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
  rcases hx with h0 | h0 <;> rcases hy with h1 | h1 <;> simp [h0, h1]

private theorem signedDiff_cross_eq (a0 b0 a1 b1 : Nat) :
    let isAdd := decide (a1 < a0) ^^ decide (b1 < b0)
    let dA := if a1 < a0 then a0 - a1 else a1 - a0
    let dB := if b1 < b0 then b0 - b1 else b1 - b0
    let M := a1 * b1 + a0 * b0
    let P1 := dA * dB
    (isAdd = false → P1 ≤ M) ∧
    (if isAdd then M + P1 else M - P1) = a1 * b0 + a0 * b1 := by
  dsimp only
  by_cases hA : a1 < a0 <;> by_cases hB : b1 < b0
  · simp only [hA, hB, ↓reduceIte, decide_true, Bool.xor_self]
    have hD : (a0 - a1) * (b0 - b1) + (a1 * b0 + a0 * b1) = a1 * b1 + a0 * b0 := by
      have h1 : a0 = (a0 - a1) + a1 := by omega
      have h2 : b0 = (b0 - b1) + b1 := by omega
      conv_rhs => rw [h1, h2]
      grind
    refine ⟨fun _ => by omega, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · simp only [hA, hB, ↓reduceIte, decide_true, decide_false, Bool.true_xor, Bool.not_false]
    have hD : (a0 - a1) * (b1 - b0) + (a1 * b1 + a0 * b0) = a1 * b0 + a0 * b1 := by
      have h1 : a0 = (a0 - a1) + a1 := by omega
      have h2 : b1 = (b1 - b0) + b0 := by omega
      conv_rhs => rw [h1, h2]
      grind
    refine ⟨(fun h => by cases h), by omega⟩
  · simp only [hA, hB, ↓reduceIte, decide_false, decide_true, Bool.false_xor, Bool.not_false]
    have hD : (a1 - a0) * (b0 - b1) + (a1 * b1 + a0 * b0) = a1 * b0 + a0 * b1 := by
      have h1 : a1 = (a1 - a0) + a0 := by omega
      have h2 : b0 = (b0 - b1) + b1 := by omega
      conv_rhs => rw [h1, h2]
      grind
    refine ⟨(fun h => by cases h), by omega⟩
  · simp only [hA, hB, ↓reduceIte, decide_false, Bool.xor_self]
    have hD : (a1 - a0) * (b1 - b0) + (a1 * b0 + a0 * b1) = a1 * b1 + a0 * b0 := by
      have h1 : a1 = (a1 - a0) + a0 := by omega
      have h2 : b1 = (b1 - b0) + b0 := by omega
      conv_rhs => rw [h1, h2]
      grind
    refine ⟨fun _ => by omega, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]; omega

private theorem shift_add_testBit (x y k j : Nat) (hy : y < 2 ^ k) :
    (x * 2 ^ k + y).testBit j = if j < k then y.testBit j else x.testBit (j - k) := by
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  by_cases hj : j < k
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ k = 2 ^ j * (2 * 2 ^ (k - j - 1)) := by
      rw [← Nat.mul_assoc, ← Nat.pow_succ, ← Nat.pow_add]; congr 1; omega
    have hposj : 0 < 2 ^ j := Nat.pow_pos (by omega)
    have hdiv : (x * 2 ^ k + y) / 2 ^ j = y / 2 ^ j + 2 * (x * 2 ^ (k - j - 1)) := by
      rw [Nat.add_comm, hpow, Nat.mul_left_comm x (2 ^ j), Nat.add_mul_div_left _ _ hposj]
      grind
    rw [hdiv]; simp [Nat.add_mod]
  · simp only [hj, ↓reduceIte]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow, ← Nat.div_div_eq_div_mul, Nat.mul_comm x (2 ^ k),
        Nat.mul_add_div hpos, Nat.div_eq_of_lt hy, Nat.add_zero]

/-- **All 7 Bit-0 & Bit-`2k` Karatsuba Algebraic Fusion Identities (`skarat_all7_fusions_sound`):**
    Simultaneously verifies every single identity from `size_report.md` Section 5.7
    (`F[k]`, `M[1]`, `T[1]`, `F[k+1]`, `F[2k]`, `F[2k+1]`, `T[2k]`) for ALL `k ≥ 2` and
    ALL `k`-bit limbs `A_0, B_0, A_1, B_1 < 2^k`! -/
theorem skarat_all7_fusions_sound (k A0 B0 A1 B1 : Nat)
    (hk : 2 ≤ k) (hA0 : A0 < 2 ^ k) (hB0 : B0 < 2 ^ k) (hA1 : A1 < 2 ^ k) (hB1 : B1 < 2 ^ k) :
    let B := 2 ^ k
    let A := A1 * B + A0
    let Bv := B1 * B + B0
    let F := A * Bv
    let P0 := A0 * B0; let H0 := P0 / B
    let P2 := A1 * B1
    let isAdd := decide (A1 < A0) ^^ decide (B1 < B0)
    let P1 := (if A1 < A0 then A0 - A1 else A1 - A0) * (if B1 < B0 then B0 - B1 else B1 - B0)
    let M := P2 + P0
    let T := if isAdd then M + P1 else M - P1
    let a0 := A0.testBit 0; let b0 := B0.testBit 0
    let a1 := A1.testBit 0; let b1 := B1.testBit 0
    -- (1) F[k] (5-LUT):
    (F.testBit k = (H0.testBit 0 ^^ (a1 && b0) ^^ (a0 && b1))) ∧
    -- (2) M[1] (6-LUT):
    (M.testBit 1 = (P2.testBit 1 ^^ P0.testBit 1 ^^ (a1 && b1 && a0 && b0))) ∧
    -- (3) T[1] (6-LUT):
    (T.testBit 1 = (M.testBit 1 ^^ P1.testBit 1 ^^ (P1.testBit 0 && (isAdd ^^ F.testBit k ^^ H0.testBit 0)))) ∧
    -- (4) F[k+1] (4-LUT):
    (F.testBit (k + 1) = (H0.testBit 1 ^^ T.testBit 1 ^^ (H0.testBit 0 && !F.testBit k))) ∧
    -- (5) F[2k] (6-LUT):
    (F.testBit (2 * k) = ((a1 && b1) ^^ T.testBit k ^^
      ((H0.testBit (k - 1) && T.testBit (k - 1)) ||
        (!F.testBit (2 * k - 1) && (H0.testBit (k - 1) ^^ T.testBit (k - 1)))))) ∧
    -- (6) F[2k+1] (6-LUT):
    (F.testBit (2 * k + 1) = (P2.testBit 1 ^^ T.testBit (k + 1) ^^
      (((a1 && b1) && T.testBit k) || (!F.testBit (2 * k) && ((a1 && b1) ^^ T.testBit k))))) ∧
    -- (7) T[2k] (6-LUT):
    (T.testBit (2 * k) =
      (((P2.testBit (2 * k - 1) && P0.testBit (2 * k - 1)) ||
         (!M.testBit (2 * k - 1) && (P2.testBit (2 * k - 1) ^^ P0.testBit (2 * k - 1)))) ^^
       condAddSubCB isAdd (M.testBit (2 * k - 1)) (P1.testBit (2 * k - 1)) (T.testBit (2 * k - 1)))) := by
  dsimp only
  have hBpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hL0lt : A0 * B0 % 2 ^ k < 2 ^ k := Nat.mod_lt _ hBpos
  have hP0lt : A0 * B0 < 2 ^ k * 2 ^ k := Nat.mul_lt_mul_of_lt_of_lt hA0 hB0
  have hH0lt : A0 * B0 / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul hP0lt
  have hP2lt : A1 * B1 < 2 ^ (2 * k) := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]; apply Nat.mul_lt_mul_of_lt_of_lt hA1 hB1
  have hP0lt2 : A0 * B0 < 2 ^ (2 * k) := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]; apply hP0lt
  have hP1lt : (if A1 < A0 then A0 - A1 else A1 - A0) * (if B1 < B0 then B0 - B1 else B1 - B0) < 2 ^ (2 * k) := by
    rw [show 2 * k = k + k by omega, Nat.pow_add]
    apply Nat.mul_lt_mul_of_lt_of_lt <;> split <;> omega
  have hcross := signedDiff_cross_eq A0 B0 A1 B1
  dsimp only at hcross
  set isAdd := decide (A1 < A0) ^^ decide (B1 < B0)
  set P1 := (if A1 < A0 then A0 - A1 else A1 - A0) * (if B1 < B0 then B0 - B1 else B1 - B0)
  set M := A1 * B1 + A0 * B0
  set T := if isAdd then M + P1 else M - P1
  have hTeq : T = A1 * B0 + A0 * B1 := hcross.2
  have hFsplit : (A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0) =
      (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k + T) * 2 ^ k + A0 * B0 % 2 ^ k := by
    have hP0s : A0 * B0 = (A0 * B0 / 2 ^ k) * 2 ^ k + A0 * B0 % 2 ^ k := by
      rw [Nat.mul_comm (A0 * B0 / 2 ^ k)]; apply (Nat.div_add_mod (A0 * B0) (2 ^ k)).symm
    rw [hTeq]; grind
  have hFbit : ∀ j, ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (k + j) =
      ((A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) + T).testBit j := by
    intro j
    rw [hFsplit, shift_add_testBit _ _ k (k + j) hL0lt]
    have hnot : ¬(k + j < k) := by omega
    simp only [hnot, ↓reduceIte, Nat.add_sub_cancel_left]
  -- (1) F[k]:
  have hF_k : ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k =
      ((A0 * B0 / 2 ^ k).testBit 0 ^^ (A1.testBit 0 && B0.testBit 0) ^^ (A0.testBit 0 && B1.testBit 0)) := by
    have h0 := hFbit 0
    simp only [Nat.add_zero] at h0
    rw [h0, (nat_add_bit_and_carry _ T 0).1]
    have hc0 : addCarry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T 0 = false := by
      simp [addCarry, Nat.mod_one]
    have hhi0 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit 0 = (A0 * B0 / 2 ^ k).testBit 0 := by
      rw [shift_add_testBit _ _ k 0 hH0lt]; simp [show 0 < k by omega]
    have hT0 : T.testBit 0 = ((A1.testBit 0 && B0.testBit 0) ^^ (A0.testBit 0 && B1.testBit 0)) := by
      rw [hTeq, (nat_add_bit_and_carry _ _ 0).1]
      have hct0 : addCarry (A1 * B0) (A0 * B1) 0 = false := by simp [addCarry, Nat.mod_one]
      rw [hct0, Bool.xor_false, mul_testBit_zero, mul_testBit_zero]
    rw [hc0, Bool.xor_false, hhi0, hT0, Bool.xor_assoc]
  -- (2) M[1]:
  have hM_1 : M.testBit 1 =
      ((A1 * B1).testBit 1 ^^ (A0 * B0).testBit 1 ^^ (A1.testBit 0 && B1.testBit 0 && A0.testBit 0 && B0.testBit 0)) := by
    have h1 := (nat_add_bit_and_carry (A1 * B1) (A0 * B0) 1).1
    have hc1 : addCarry (A1 * B1) (A0 * B0) 1 = ((A1 * B1).testBit 0 && (A0 * B0).testBit 0) := by
      have hc := (nat_add_bit_and_carry (A1 * B1) (A0 * B0) 0).2
      have hb0 := (nat_add_bit_and_carry (A1 * B1) (A0 * B0) 0).1
      have hc0 : addCarry (A1 * B1) (A0 * B0) 0 = false := by simp [addCarry, Nat.mod_one]
      rw [hc0, Bool.xor_false] at hb0
      rw [hb0] at hc
      cases h1 : (A1 * B1).testBit 0 <;> cases h2 : (A0 * B0).testBit 0 <;> simp [h1, h2] at hc ⊢ <;> apply hc
    simp only [M, h1, hc1, mul_testBit_zero, Bool.and_assoc]
  -- (3) T[1]:
  have hT_1 : T.testBit 1 =
      (M.testBit 1 ^^ P1.testBit 1 ^^
        (P1.testBit 0 && (isAdd ^^ ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k ^^ (A0 * B0 / 2 ^ k).testBit 0))) := by
    have hT0eq : (((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k ^^ (A0 * B0 / 2 ^ k).testBit 0) = T.testBit 0 := by
      have h0 := hFbit 0; simp only [Nat.add_zero] at h0
      rw [h0, (nat_add_bit_and_carry _ T 0).1]
      have hc0 : addCarry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T 0 = false := by simp [addCarry, Nat.mod_one]
      have hhi0 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit 0 = (A0 * B0 / 2 ^ k).testBit 0 := by
        rw [shift_add_testBit _ _ k 0 hH0lt]; simp [show 0 < k by omega]
      rw [hc0, Bool.xor_false, hhi0]
      cases (A0 * B0 / 2 ^ k).testBit 0 <;> cases T.testBit 0 <;> decide
    rw [show (isAdd ^^ ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k ^^ (A0 * B0 / 2 ^ k).testBit 0) =
        (isAdd ^^ T.testBit 0) by rw [Bool.xor_assoc, hT0eq]]
    cases hAdd : isAdd
    · have hle : P1 ≤ M := hcross.1 hAdd
      have hTsub : T = M - P1 := by simp [T, hAdd]
      rw [hTsub]
      have h1 := (nat_sub_bit_and_borrow M P1 1 hle).1
      have hbr1 := (nat_sub_bit_and_borrow M P1 0 hle).2
      have hd0 := (nat_sub_bit_and_borrow M P1 0 hle).1
      have hbr0 : subBorrow M P1 0 = false := by simp [subBorrow, Nat.mod_one]
      rw [hbr0, Bool.xor_false] at hd0
      rw [h1, hbr1]
      cases hm0 : M.testBit 0 <;> cases hp0 : P1.testBit 0 <;> cases hd0' : (M - P1).testBit 0 <;>
        simp [hm0, hp0, hd0'] at hd0 ⊢
    · have hTadd : T = M + P1 := by simp [T, hAdd]
      rw [hTadd]
      have h1 := (nat_add_bit_and_carry M P1 1).1
      have hc1 := (nat_add_bit_and_carry M P1 0).2
      have hs0 := (nat_add_bit_and_carry M P1 0).1
      have hc0 : addCarry M P1 0 = false := by simp [addCarry, Nat.mod_one]
      rw [hc0, Bool.xor_false] at hs0
      rw [h1, hc1]
      cases hm0 : M.testBit 0 <;> cases hp0 : P1.testBit 0 <;> cases hs0' : (M + P1).testBit 0 <;>
        simp [hm0, hp0, hs0'] at hs0 ⊢
  -- (4) F[k+1]:
  have hF_k1 : ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (k + 1) =
      ((A0 * B0 / 2 ^ k).testBit 1 ^^ T.testBit 1 ^^
        ((A0 * B0 / 2 ^ k).testBit 0 && !((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k)) := by
    rw [hFbit 1, (nat_add_bit_and_carry _ T 1).1, (nat_add_bit_and_carry _ T 0).2]
    have hhi1 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit 1 = (A0 * B0 / 2 ^ k).testBit 1 := by
      rw [shift_add_testBit _ _ k 1 hH0lt]; simp [show 1 < k by omega]
    have hhi0 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit 0 = (A0 * B0 / 2 ^ k).testBit 0 := by
      rw [shift_add_testBit _ _ k 0 hH0lt]; simp [show 0 < k by omega]
    have hFk0 : ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit k =
        (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k + T).testBit 0 := by
      have h0 := hFbit 0; simpa using h0
    have hs0 := (nat_add_bit_and_carry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T 0).1
    have hc0 : addCarry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T 0 = false := by simp [addCarry, Nat.mod_one]
    rw [hc0, Bool.xor_false, hhi0] at hs0
    rw [hhi1, hhi0, hFk0]
    cases hh0 : (A0 * B0 / 2 ^ k).testBit 0 <;> cases ht0 : T.testBit 0 <;>
      cases hf0 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k + T).testBit 0 <;>
      simp [hh0, ht0, hf0] at hs0 ⊢
  -- (5) F[2k]:
  have hF_2k : ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (2 * k) =
      ((A1.testBit 0 && B1.testBit 0) ^^ T.testBit k ^^
        (((A0 * B0 / 2 ^ k).testBit (k - 1) && T.testBit (k - 1)) ||
          (!((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (2 * k - 1) &&
            ((A0 * B0 / 2 ^ k).testBit (k - 1) ^^ T.testBit (k - 1))))) := by
    have h2k : 2 * k = k + k := by omega
    have h2km1 : 2 * k - 1 = k + (k - 1) := by omega
    rw [h2km1, h2k, hFbit k, hFbit (k - 1)]
    have hbit := (nat_add_bit_and_carry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T k).1
    have hcar := (nat_add_bit_and_carry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T (k - 1)).2
    have hkm1 : k - 1 + 1 = k := by omega
    rw [hkm1] at hcar
    have hhiK : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit k = (A1.testBit 0 && B1.testBit 0) := by
      rw [shift_add_testBit _ _ k k hH0lt]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, mul_testBit_zero]
    have hhiKm1 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit (k - 1) = (A0 * B0 / 2 ^ k).testBit (k - 1) := by
      rw [shift_add_testBit _ _ k (k - 1) hH0lt]; simp [show k - 1 < k by omega]
    rw [hbit, hcar, hhiK, hhiKm1]
  -- (6) F[2k+1]:
  have hF_2k1 : ((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (2 * k + 1) =
      ((A1 * B1).testBit 1 ^^ T.testBit (k + 1) ^^
        (((A1.testBit 0 && B1.testBit 0) && T.testBit k) ||
          (!((A1 * 2 ^ k + A0) * (B1 * 2 ^ k + B0)).testBit (2 * k) &&
            ((A1.testBit 0 && B1.testBit 0) ^^ T.testBit k)))) := by
    have h2k1 : 2 * k + 1 = k + (k + 1) := by omega
    have h2k : 2 * k = k + k := by omega
    rw [h2k1, h2k, hFbit (k + 1), hFbit k]
    have hbit := (nat_add_bit_and_carry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T (k + 1)).1
    have hcar := (nat_add_bit_and_carry (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k) T k).2
    have hhiK1 : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit (k + 1) = (A1 * B1).testBit 1 := by
      rw [shift_add_testBit _ _ k (k + 1) hH0lt]
      have hnot : ¬(k + 1 < k) := by omega
      simp [hnot]
    have hhiK : (A1 * B1 * 2 ^ k + A0 * B0 / 2 ^ k).testBit k = (A1.testBit 0 && B1.testBit 0) := by
      rw [shift_add_testBit _ _ k k hH0lt]
      simp only [Nat.lt_irrefl, ↓reduceIte, Nat.sub_self, mul_testBit_zero]
    rw [hbit, hcar, hhiK1, hhiK]
  -- (7) T[2k]:
  have hT_2k : T.testBit (2 * k) =
      ((((A1 * B1).testBit (2 * k - 1) && (A0 * B0).testBit (2 * k - 1)) ||
         (!M.testBit (2 * k - 1) && ((A1 * B1).testBit (2 * k - 1) ^^ (A0 * B0).testBit (2 * k - 1)))) ^^
       condAddSubCB isAdd (M.testBit (2 * k - 1)) (P1.testBit (2 * k - 1)) (T.testBit (2 * k - 1))) := by
    have h2k : 2 * k = (2 * k - 1) + 1 := by omega
    have hP2top : (A1 * B1).testBit (2 * k) = false := testBit_false_of_lt_pow2 hP2lt
    have hP0top : (A0 * B0).testBit (2 * k) = false := testBit_false_of_lt_pow2 hP0lt2
    have hP1top : P1.testBit (2 * k) = false := testBit_false_of_lt_pow2 hP1lt
    have hMtop : M.testBit (2 * k) =
        (((A1 * B1).testBit (2 * k - 1) && (A0 * B0).testBit (2 * k - 1)) ||
          (!M.testBit (2 * k - 1) && ((A1 * B1).testBit (2 * k - 1) ^^ (A0 * B0).testBit (2 * k - 1)))) := by
      have h1 := (nat_add_bit_and_carry (A1 * B1) (A0 * B0) (2 * k)).1
      have h2 := (nat_add_bit_and_carry (A1 * B1) (A0 * B0) (2 * k - 1)).2
      rw [← h2k] at h2
      rw [h1, hP2top, hP0top, Bool.false_xor, Bool.false_xor, h2]
    rw [← hMtop]
    cases hAdd : isAdd
    · have hle : P1 ≤ M := hcross.1 hAdd
      have hTsub : T = M - P1 := by simp [T, hAdd]
      rw [hTsub]
      have h1 := (nat_sub_bit_and_borrow M P1 (2 * k) hle).1
      have h2 := (nat_sub_bit_and_borrow M P1 (2 * k - 1) hle).2
      rw [← h2k] at h2
      rw [h1, hP1top, Bool.xor_false, h2]
      simp [condAddSubCB]
    · have hTadd : T = M + P1 := by simp [T, hAdd]
      rw [hTadd]
      have h1 := (nat_add_bit_and_carry M P1 (2 * k)).1
      have h2 := (nat_add_bit_and_carry M P1 (2 * k - 1)).2
      rw [← h2k] at h2
      rw [h1, hP1top, Bool.xor_false, h2]
      simp [condAddSubCB]
  refine ⟨hF_k, hM_1, hT_1, hF_k1, hF_2k, hF_2k1, hT_2k⟩

/-- Concrete `$lut` (`WIDTH ≤ 6`) masks & cell soundness for the Karatsuba bit-0 & bit-2k fusions. -/
def skaratFk5Mask : Nat :=
  lutMaskOf 5 (fun idx => idx.testBit 0 ^^ (idx.testBit 1 && idx.testBit 2) ^^ (idx.testBit 3 && idx.testBit 4))

def skaratM16Mask : Nat :=
  lutMaskOf 6 (fun idx => idx.testBit 0 ^^ idx.testBit 1 ^^
    (idx.testBit 2 && idx.testBit 3 && idx.testBit 4 && idx.testBit 5))

def skaratT16Mask : Nat :=
  lutMaskOf 6 (fun idx => idx.testBit 0 ^^ idx.testBit 1 ^^
    (idx.testBit 2 && (idx.testBit 3 ^^ idx.testBit 4 ^^ idx.testBit 5)))

def skaratFk14Mask : Nat :=
  lutMaskOf 4 (fun idx => idx.testBit 0 ^^ idx.testBit 1 ^^ (idx.testBit 2 && !idx.testBit 3))

def skaratT2k6Mask : Nat :=
  lutMaskOf 6 (fun idx =>
    let p2 := idx.testBit 0; let p0 := idx.testBit 1; let m := idx.testBit 2
    let isAdd := idx.testBit 3; let p1 := idx.testBit 4; let t := idx.testBit 5
    ((p2 && p0) || (!m && (p2 ^^ p0))) ^^ condAddSubCB isAdd m p1 t)

theorem skaratFk5_lut_sound {env : NetEnv} {c : Cell} {h0_0 a1 b0 a0 b1 fk : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 skaratFk5Mask [h0_0, a1, b0, a0, b1] [fk]) (t : Nat) :
    evalBitAt (env t) fk =
      (evalBitAt (env t) h0_0 ^^ (evalBitAt (env t) a1 && evalBitAt (env t) b0) ^^
        (evalBitAt (env t) a0 && evalBitAt (env t) b1)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4]

theorem skaratT2k6_lut_sound {env : NetEnv} {c : Cell} {p2 p0 m isAdd p1 tb t2k : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 skaratT2k6Mask [p2, p0, m, isAdd, p1, tb] [t2k]) (t : Nat) :
    let vp2 := evalBitAt (env t) p2; let vp0 := evalBitAt (env t) p0; let vm := evalBitAt (env t) m
    evalBitAt (env t) t2k =
      (((vp2 && vp0) || (!vm && (vp2 ^^ vp0))) ^^
        condAddSubCB (evalBitAt (env t) isAdd) vm (evalBitAt (env t) p1) (evalBitAt (env t) tb)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]

/-! ### 4.5 End-to-End Executable Size Architecture (`sizeOptMul64`, 3,091 LUT-6s, 123 levels) -/

/-- One level of Zero-Underflow Signed-Diff Karatsuba (`2k`-bit from three `k`-bit sub-multipliers). -/
def skaratStep (k : Nat) (subMul : Nat → Nat → Nat) (a b : Nat) : Nat :=
  let B := 2 ^ k
  let a0 := a % B; let a1 := a / B
  let b0 := b % B; let b1 := b / B
  let p0 := subMul a0 b0
  let p2 := subMul a1 b1
  let l0 := p0 % B; let h0 := p0 / B
  let sgnA := decide (a1 < a0)
  let sgnB := decide (b1 < b0)
  let dA := if sgnA then a0 - a1 else a1 - a0
  let dB := if sgnB then b0 - b1 else b1 - b0
  let isAdd := sgnA ^^ sgnB
  let p1 := subMul dA dB
  let m := p2 + p0
  let t := if isAdd then m + p1 else m - p1
  l0 + B * ((p2 * B + h0) + t)

theorem skaratStep_eq (k : Nat) (subMul : Nat → Nat → Nat)
    (hSub : ∀ x y, x < 2 ^ k → y < 2 ^ k → subMul x y = x * y)
    (a b : Nat) (ha : a < 2 ^ (2 * k)) (hb : b < 2 ^ (2 * k)) :
    skaratStep k subMul a b = a * b := by
  simp only [skaratStep]
  have hBpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have h2k : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by rw [← Nat.pow_add, show k + k = 2 * k by omega]
  have ha0 : a % 2 ^ k < 2 ^ k := Nat.mod_lt _ hBpos
  have hb0 : b % 2 ^ k < 2 ^ k := Nat.mod_lt _ hBpos
  have ha1 : a / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← h2k]; apply ha)
  have hb1 : b / 2 ^ k < 2 ^ k := Nat.div_lt_of_lt_mul (by rw [← h2k]; apply hb)
  have hdA : (if decide (a / 2 ^ k < a % 2 ^ k) = true then a % 2 ^ k - a / 2 ^ k else a / 2 ^ k - a % 2 ^ k) < 2 ^ k := by
    have _ : 0 ≤ a / 2 ^ k := Nat.zero_le _
    split <;> omega
  have hdB : (if decide (b / 2 ^ k < b % 2 ^ k) = true then b % 2 ^ k - b / 2 ^ k else b / 2 ^ k - b % 2 ^ k) < 2 ^ k := by
    have _ : 0 ≤ b / 2 ^ k := Nat.zero_le _
    split <;> omega
  rw [hSub _ _ ha0 hb0, hSub _ _ ha1 hb1, hSub _ _ hdA hdB]
  have hcross := (signedDiff_cross_eq (a % 2 ^ k) (b % 2 ^ k) (a / 2 ^ k) (b / 2 ^ k)).2
  simp only [decide_eq_true_eq] at hcross ⊢
  rw [hcross]
  have haSplit : a = (a / 2 ^ k) * 2 ^ k + a % 2 ^ k := by
    rw [Nat.mul_comm (a / 2 ^ k)]; apply (Nat.div_add_mod a (2 ^ k)).symm
  have hbSplit : b = (b / 2 ^ k) * 2 ^ k + b % 2 ^ k := by
    rw [Nat.mul_comm (b / 2 ^ k)]; apply (Nat.div_add_mod b (2 ^ k)).symm
  have hp0Split : (a % 2 ^ k) * (b % 2 ^ k) =
      ((a % 2 ^ k) * (b % 2 ^ k) / 2 ^ k) * 2 ^ k + (a % 2 ^ k) * (b % 2 ^ k) % 2 ^ k := by
    rw [Nat.mul_comm ((a % 2 ^ k) * (b % 2 ^ k) / 2 ^ k)]
    apply (Nat.div_add_mod ((a % 2 ^ k) * (b % 2 ^ k)) (2 ^ k)).symm
  conv_rhs => rw [haSplit, hbSplit]
  grind

/-- Mid-level `32×32` Signed-Diff Karatsuba over `16×16` Shift-and-Conditional-Add base multipliers. -/
def sizeOptMul32 (a b : Nat) : Nat :=
  skaratStep 16 (mulBaseShiftCondAdd 16 16) a b

/-- **Final Size Champion Executable Model (`SKarat-Fused 64 -> 32 -> 16`, 3,091 LUT-6s, 123 levels).** -/
def sizeOptMul64 (a b : Nat) : Nat :=
  skaratStep 32 sizeOptMul32 a b

theorem sizeOptMul32_eq (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    sizeOptMul32 a b = a * b := by
  apply skaratStep_eq 16 (mulBaseShiftCondAdd 16 16)
  · intro x y hx hy; apply mulBaseShiftCondAdd_eq 16 16 x y hx hy
  · apply ha
  · apply hb

theorem sizeOptMul64_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    sizeOptMul64 a b = a * b := by
  apply skaratStep_eq 32 sizeOptMul32
  · intro x y hx hy; apply sizeOptMul32_eq x y hx hy
  · apply ha
  · apply hb

theorem sizeOptMul64_bv_eq (a b : BitVec 64) :
    BitVec.ofNat 128 (sizeOptMul64 a.toNat b.toNat) = a.zeroExtend 128 * b.zeroExtend 128 := by
  rw [sizeOptMul64_eq a.toNat b.toNat a.isLt b.isLt]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

/-! ## Section 5: Final Depth Architecture (`Depth-10 2-Bit Fused-Top Booth + GPC Tree + CPA v7`, 4,533 LUT-6s, 10 levels) -/

/-! ### 5.1 Radix-4 Booth & 2-Bit Fused-Top Partial-Product Array (Stage 1) -/

/-- Previous-slice overlap bit `b[2k - 1]` (`false` for `k = 0`). -/
def booth4Lo (b k : Nat) : Bool :=
  match k with
  | 0 => false
  | k' + 1 => b.testBit (2 * k' + 1)

/-- Signed Radix-4 Booth digit `d_k ∈ {-2, -1, 0, 1, 2}` for slice `k`. -/
def booth4Digit (b k : Nat) : Int :=
  (b2n (booth4Lo b k) : Int) + (b2n (b.testBit (2 * k)) : Int) -
    2 * (b2n (b.testBit (2 * k + 1)) : Int)

theorem booth4Digit_bounds (b k : Nat) :
    -2 ≤ booth4Digit b k ∧ booth4Digit b k ≤ 2 := by
  unfold booth4Digit
  cases booth4Lo b k <;> cases b.testBit (2 * k) <;> cases b.testBit (2 * k + 1) <;>
    simp [b2n]

/-- Weighted sum of the first `n` signed Radix-4 Booth digits. -/
def booth4DigitSum (b : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => booth4DigitSum b n + booth4Digit b n * (4 ^ n : Nat)

theorem booth4DigitSum_eq (b n : Nat) :
    booth4DigitSum b n + (b2n (booth4Lo b n) : Int) * (4 ^ n : Nat) =
      ((b % 2 ^ (2 * n) : Nat) : Int) := by
  induction n with
  | zero => simp [booth4DigitSum, booth4Lo]
  | succ k ih =>
    have hmod1 := mod_pow2_succ b (2 * k)
    have hmod2 := mod_pow2_succ b (2 * k + 1)
    have h4k : (4 ^ k : Nat) = 2 ^ (2 * k) := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have h4s : (4 ^ (k + 1) : Nat) = 4 * (4 ^ k : Nat) := by
      rw [Nat.pow_succ]; omega
    have h2s : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [h2s, hmod2, hmod1]
    simp only [booth4DigitSum, booth4Digit, booth4Lo, Nat.pow_succ] at ih ⊢
    cases booth4Lo b k <;> cases b.testBit (2 * k) <;> cases b.testBit (2 * k + 1) <;>
      simp [b2n] at ih ⊢ <;> grind

/-- Sign-bit / hot-1 negation flag for Radix-4 Booth slice `k`. -/
def booth4Sign (b k : Nat) : Bool := b.testBit (2 * k + 1)

/-- Unsigned magnitude `|d_k| * a` for Radix-4 Booth slice `k`. -/
def booth4Mag (a b k : Nat) : Nat :=
  let bLo := booth4Lo b k
  let bMid := b.testBit (2 * k)
  let bHi := b.testBit (2 * k + 1)
  let use1 := bMid ^^ bLo
  let use2 := (bHi && !bMid && !bLo) || (!bHi && bMid && bLo)
  if use2 then 2 * a else if use1 then a else 0

/-- 65-bit unsigned Booth partial product row `pp_k = s_k ? (2^65 - 1 - mag_k) : mag_k`. -/
def booth4Row (a b k : Nat) : Nat :=
  if booth4Sign b k then (2 ^ 65 - 1) - booth4Mag a b k else booth4Mag a b k

theorem booth4Mag_le (a b k : Nat) (ha : a < 2 ^ 64) :
    booth4Mag a b k ≤ 2 ^ 65 - 1 := by
  unfold booth4Mag
  cases booth4Lo b k <;> cases b.testBit (2 * k) <;> cases b.testBit (2 * k + 1) <;>
    simp <;> omega

theorem booth4Row_signed_eq (a b k : Nat) (ha : a < 2 ^ 64) :
    ((booth4Row a b k + b2n (booth4Sign b k) : Nat) : Int) -
      (b2n (booth4Sign b k) : Int) * (2 ^ 65 : Int) =
    booth4Digit b k * (a : Int) := by
  have hle := booth4Mag_le a b k ha
  unfold booth4Row booth4Mag booth4Sign booth4Digit
  cases hlo : booth4Lo b k <;> cases hmid : b.testBit (2 * k) <;> cases hhi : b.testBit (2 * k + 1)
  all_goals
    simp only [hlo, hmid, hhi, Bool.false_xor, Bool.true_xor, Bool.not_false, Bool.not_true,
               Bool.and_false, Bool.and_true, Bool.false_and, Bool.true_and,
               Bool.or_false, Bool.or_true, Bool.false_or, Bool.true_or,
               ↓reduceIte, Bool.false_eq_true, b2n]
    omega

/-- Weighted unsigned sum of the first `n` Booth rows + hot-1 negation bits. -/
def booth4RowsSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => booth4RowsSum a b n + (booth4Row a b n + b2n (booth4Sign b n)) * 4 ^ n

/-- Packed sign-extension vector `S_neg = ∑_{k=0}^{n-1} s_k * 4^k`. -/
def booth4Sneg (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => booth4Sneg b n + b2n (booth4Sign b n) * 4 ^ n

theorem booth4Sneg_lt (b n : Nat) : 3 * booth4Sneg b n < 4 ^ n := by
  induction n with
  | zero => simp [booth4Sneg]
  | succ k ih =>
    simp only [booth4Sneg]
    have h4 : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
    cases booth4Sign b k <;> simp [b2n] <;> omega

private theorem booth4RowsSum_signed_eq (a b n : Nat) (ha : a < 2 ^ 64) :
    (booth4RowsSum a b n : Int) - (booth4Sneg b n : Int) * (2 ^ 65 : Int) =
      booth4DigitSum b n * (a : Int) := by
  induction n with
  | zero => simp [booth4RowsSum, booth4Sneg, booth4DigitSum]
  | succ k ih =>
    simp only [booth4RowsSum, booth4Sneg, booth4DigitSum]
    have hrow := booth4Row_signed_eq a b k ha
    grind

/-- Concrete 5-LUT mask for each bit `i` of a 65-bit Radix-4 Booth row:
    inputs `(b_lo, b_mid, b_hi, a_i, a_{i-1})`. -/
def booth4Pp5Fn (idx : Nat) : Bool :=
  let bLo  := idx.testBit 0
  let bMid := idx.testBit 1
  let bHi  := idx.testBit 2
  let ai   := idx.testBit 3
  let aim1 := idx.testBit 4
  let use1 := bMid ^^ bLo
  let use2 := (bHi && !bMid && !bLo) || (!bHi && bMid && bLo)
  let magBit := (use1 && ai) || (use2 && aim1)
  magBit ^^ bHi

def booth4Pp5Mask : Nat := lutMaskOf 5 booth4Pp5Fn

private theorem sub_pow2_sub1_testBit {w m i : Nat} (hm : m < 2 ^ w) (hi : i < w) :
    ((2 ^ w - 1) - m).testBit i = !m.testBit i := by
  have hpow : 1 ≤ 2 ^ w := Nat.pow_pos (by omega)
  have hadd : ((2 ^ w - 1) - m) + m = 2 ^ w - 1 := by omega
  have hbit := (nat_add_bit_and_carry ((2 ^ w - 1) - m) m i).1
  have hlo : ∀ j, j ≤ w → addCarry ((2 ^ w - 1) - m) m j = false := by
    intro j hj
    unfold addCarry
    have hlt1 : ((2 ^ w - 1) - m) % 2 ^ j + m % 2 ^ j < 2 ^ j := by
      have hdiv : 2 ^ j ∣ 2 ^ w := Nat.pow_dvd_pow 2 hj
      rcases hdiv with ⟨q, hq⟩
      have hqpos : 1 ≤ q := by
        cases q with
        | zero => simp at hq
        | succ _ => omega
      have hmodAll : (2 ^ w - 1) % 2 ^ j = 2 ^ j - 1 := by
        have hposj : 0 < 2 ^ j := Nat.pow_pos (by omega)
        have hq' : 2 ^ w = 2 ^ j + 2 ^ j * (q - 1) := by
          have hqsplit : q = 1 + (q - 1) := by omega
          rw [hq]
          conv_lhs => rw [hqsplit]
          rw [Nat.mul_add, Nat.mul_one]
        have hrew : 2 ^ w - 1 = (2 ^ j - 1) + 2 ^ j * (q - 1) := by omega
        rw [hrew, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
      have hsumMod : (((2 ^ w - 1) - m) % 2 ^ j + m % 2 ^ j) % 2 ^ j = 2 ^ j - 1 := by
        rw [← Nat.add_mod, hadd, hmodAll]
      have ha1 : ((2 ^ w - 1) - m) % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.pow_pos (by omega))
      have hb1 : m % 2 ^ j < 2 ^ j := Nat.mod_lt _ (Nat.pow_pos (by omega))
      by_cases hge : ((2 ^ w - 1) - m) % 2 ^ j + m % 2 ^ j ≥ 2 ^ j
      · have hmodGe := mod_of_ge_lt hge (by omega)
        omega
      · omega
    simp [Nat.not_le.mpr hlt1]
  have hall1 : (2 ^ w - 1).testBit i = true := by
    rw [Nat.testBit_two_pow_sub_one]
    simp [hi]
  rw [hadd, hall1, hlo i (by omega)] at hbit
  cases h1 : (((2 ^ w - 1) - m).testBit i) <;> cases h2 : (m.testBit i) <;> simp [h1, h2] at hbit ⊢

theorem booth4Pp5_lut_sound {env : NetEnv} {c : Cell} {bLo bMid bHi ai aim1 pp : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 booth4Pp5Mask [bLo, bMid, bHi, ai, aim1] [pp]) (t : Nat)
    (a b k i : Nat) (ha : a < 2 ^ 64) (hi : i < 65)
    (hLo  : evalBitAt (env t) bLo  = booth4Lo b k)
    (hMid : evalBitAt (env t) bMid = b.testBit (2 * k))
    (hHi  : evalBitAt (env t) bHi  = b.testBit (2 * k + 1))
    (hAi  : evalBitAt (env t) ai   = a.testBit i)
    (hAm1 : evalBitAt (env t) aim1 = if i = 0 then false else a.testBit (i - 1)) :
    evalBitAt (env t) pp = (booth4Row a b k).testBit i := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5, hLo, hMid, hHi, hAi, hAm1]
  simp only [booth4Pp5Fn, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]
  have h2a : (2 * a).testBit i = if i = 0 then false else a.testBit (i - 1) := by
    have h := mul_pow2_testBit 1 a i
    simp only [Nat.pow_one] at h
    rw [h]
    by_cases hz : i = 0 <;> simp [hz] <;> omega
  have hmagLt : booth4Mag a b k < 2 ^ 65 := by
    have := booth4Mag_le a b k ha; omega
  unfold booth4Row booth4Sign
  cases hbHi : b.testBit (2 * k + 1)
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
    unfold booth4Mag
    cases hbLo : booth4Lo b k <;> cases hbMid : b.testBit (2 * k) <;>
      simp [hbHi, hbLo, hbMid, h2a]
  · simp only [↓reduceIte, Bool.xor_true]
    rw [sub_pow2_sub1_testBit hmagLt hi]
    congr 1
    unfold booth4Mag
    cases hbLo : booth4Lo b k <;> cases hbMid : b.testBit (2 * k) <;>
      simp [hbHi, hbLo, hbMid, h2a]

/-- Bit `i` of unsigned top term `r31a = b[63] * a` (placed at offset `2^63`). -/
@[simp] def r31aBit (b63 : Bool) (a i : Nat) : Bool :=
  b63 && a.testBit i

/-- Bit `i` of unsigned top term `r31b = (b[62] + b[61]) * a` (placed at offset `2^62`). -/
@[simp] def r31bBit (b62 b61 : Bool) (a i : Nat) : Bool :=
  ((b62 ^^ b61) && a.testBit i) || (b62 && b61 && (if i = 0 then false else a.testBit (i - 1)))

private theorem r31aBit_eq (b63 : Bool) (a i : Nat) :
    (b2n b63 * a).testBit i = r31aBit b63 a i := by
  cases b63 <;> simp [b2n, r31aBit]

private theorem r31bBit_eq (b62 b61 : Bool) (a i : Nat) :
    ((b2n b62 + b2n b61) * a).testBit i = r31bBit b62 b61 a i := by
  have h2a : (2 * a).testBit i = if i = 0 then false else a.testBit (i - 1) := by
    have h := mul_pow2_testBit 1 a i
    simp only [Nat.pow_one] at h
    rw [h]
    by_cases hz : i = 0 <;> simp [hz] <;> omega
  cases b62 <;> cases b61 <;> simp [b2n, r31bBit, h2a]

/-- **2-Bit Fused-Top Chunk `V_j` (6 inputs `{b63, b62, b61, a_{2j}, a_{2j+1}, a_{2j+2}}`):**
    Combines two consecutive columns of `r31a` (offset `2^63`) and `r31b` (offset `2^62`) into a
    3-bit value `V_j ≤ 6` (3 LUT-6s), reducing top-slice partial products from 129 to 97 bits. -/
def fusedTopV (b63 b62 b61 a2j a2j1 a2j2 : Bool) : Nat :=
  let aLo := b63 && a2j
  let bLo := ((b62 ^^ b61) && a2j1) || (b62 && b61 && a2j)
  let aHi := b63 && a2j1
  let bHi := ((b62 ^^ b61) && a2j2) || (b62 && b61 && a2j1)
  b2n aLo + b2n bLo + 2 * (b2n aHi + b2n bHi)

theorem fusedTopV_le (b63 b62 b61 a2j a2j1 a2j2 : Bool) :
    fusedTopV b63 b62 b61 a2j a2j1 a2j2 ≤ 6 := by
  simp only [fusedTopV]
  have h1 : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h1 (b63 && a2j)
  have := h1 (((b62 ^^ b61) && a2j1) || (b62 && b61 && a2j))
  have := h1 (b63 && a2j1)
  have := h1 (((b62 ^^ b61) && a2j2) || (b62 && b61 && a2j1))
  omega

/-- Concrete 6-LUT masks for general `V_j` (`k = 0`), `V_1` (`k = 1`, absorbing `const[65]`),
    and `V_31` (5-LUT absorbing `~s_30 + const[126] + const[127]` mod `8`). -/
def fusedTopVMask (k bit : Nat) : Nat :=
  lutMaskOf 6 (fun idx =>
    (fusedTopV (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
               (idx.testBit 3) (idx.testBit 4) (idx.testBit 5) + k).testBit bit)

def fusedTopV31Mask (bit : Nat) : Nat :=
  lutMaskOf 5 (fun idx =>
    ((fusedTopV (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
                (idx.testBit 3) (idx.testBit 4) false +
      b2n (!(idx.testBit 2)) + 6) % 8).testBit bit)

private theorem nat_eq_bits3 (n : Nat) (hn : n < 8) :
    n = b2n (n.testBit 0) + 2 * b2n (n.testBit 1) + 4 * b2n (n.testBit 2) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | 7 => decide
  | _ + 8 => omega

private theorem nat_eq_bits2 (n : Nat) (hn : n < 4) :
    n = b2n (n.testBit 0) + 2 * b2n (n.testBit 1) := by
  match n with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | _ + 4 => omega

/-- **6-LUT Soundness of `V_j` (general `k = 0` and `V_1` with `k = 1` absorbing `const[65]`).** -/
theorem fusedTopV_lut6_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {b63 b62 b61 a0 a1 a2 y0 y1 y2 : Bit} {k : Nat} (hk : k ≤ 1)
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 6 (fusedTopVMask k 0) [b63, b62, b61, a0, a1, a2] [y0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 6 (fusedTopVMask k 1) [b63, b62, b61, a0, a1, a2] [y1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 6 (fusedTopVMask k 2) [b63, b62, b61, a0, a1, a2] [y2])
    (t : Nat) :
    fusedTopV (evalBitAt (env t) b63) (evalBitAt (env t) b62) (evalBitAt (env t) b61)
              (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) a2) + k =
      b2n (evalBitAt (env t) y0) + 2 * b2n (evalBitAt (env t) y1) + 4 * b2n (evalBitAt (env t) y2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_6]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply nat_eq_bits3
  have hle := fusedTopV_le (evalBitAt (env t) b63) (evalBitAt (env t) b62) (evalBitAt (env t) b61)
                           (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) a2)
  omega

/-- **5-LUT Soundness of `V_31` (folding `~s_30 = !b[61]`, `const[126]`, and `const[127]` mod `8`).** -/
theorem fusedTopV31_lut5_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {b63 b62 b61 a62 a63 y0 y1 y2 : Bit}
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 5 (fusedTopV31Mask 0) [b63, b62, b61, a62, a63] [y0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 5 (fusedTopV31Mask 1) [b63, b62, b61, a62, a63] [y1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 5 (fusedTopV31Mask 2) [b63, b62, b61, a62, a63] [y2])
    (t : Nat) :
    (fusedTopV (evalBitAt (env t) b63) (evalBitAt (env t) b62) (evalBitAt (env t) b61)
               (evalBitAt (env t) a62) (evalBitAt (env t) a63) false +
      b2n (!(evalBitAt (env t) b61)) + 6) % 8 =
      b2n (evalBitAt (env t) y0) + 2 * b2n (evalBitAt (env t) y1) + 4 * b2n (evalBitAt (env t) y2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_5]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4]
  apply nat_eq_bits3
  apply Nat.mod_lt _ (by omega)

/-- **Bottom Column 0–2 Fusion (Stage 1):**
    Fuses Row-0 carry `c_2 = (pp_0 % 4 + s_0) / 4`, `pp_0[2]`, and Row-1 hot-1 `s_1 = b[3]` into
    2 6-LUTs on `[b3, b1, b0, a2, a1, a0]`, while directly outputting `f[0]` (2-LUT) and `f[1]` (4-LUT). -/
def foldCol2Sum (b3 b1 b0 a2 a1 a0 : Bool) : Nat :=
  let pp0 := booth4Pp5Fn (idx5 false b0 b1 a0 false)
  let pp1 := booth4Pp5Fn (idx5 false b0 b1 a1 a0)
  let pp2 := booth4Pp5Fn (idx5 false b0 b1 a2 a1)
  let c2  := (b2n pp0 + 2 * b2n pp1 + b2n b1) / 4
  c2 + b2n pp2 + b2n b3

def foldCol2Mask (bit : Nat) : Nat :=
  lutMaskOf 6 (fun idx =>
    (foldCol2Sum (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
                 (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)).testBit bit)

theorem foldCol2_sound (a b : Nat) (ha : a < 2 ^ 64) :
    let pp0 := booth4Row a b 0
    let s0 := booth4Sign b 0
    let s1 := booth4Sign b 1
    let c2 := (pp0 % 4 + b2n s0) / 4
    let z := foldCol2Sum (b.testBit 3) (b.testBit 1) (b.testBit 0)
                         (a.testBit 2) (a.testBit 1) (a.testBit 0)
    (pp0 + b2n s0) % 4 = (a * b) % 4 ∧
    (a * b).testBit 0 = (a.testBit 0 && b.testBit 0) ∧
    (a * b).testBit 1 = ((a.testBit 1 && b.testBit 0) ^^ (a.testBit 0 && b.testBit 1)) ∧
    z = c2 + b2n (pp0.testBit 2) + b2n s1 ∧
    z < 4 := by
  have hppBit : ∀ i < 65,
      (booth4Row a b 0).testBit i =
        booth4Pp5Fn (idx5 false (b.testBit 0) (b.testBit 1) (a.testBit i)
                          (if i = 0 then false else a.testBit (i - 1))) := by
    intro i hi
    have h2a : (2 * a).testBit i = if i = 0 then false else a.testBit (i - 1) := by
      have h := mul_pow2_testBit 1 a i; simp only [Nat.pow_one] at h; rw [h]
      by_cases hz : i = 0 <;> simp [hz] <;> omega
    have hmagLt : booth4Mag a b 0 < 2 ^ 65 := by have := booth4Mag_le a b 0 ha; omega
    simp only [booth4Pp5Fn, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
               testBit_idx5_3, testBit_idx5_4, booth4Row, booth4Sign, Nat.mul_zero, Nat.zero_add]
    cases hb1 : b.testBit 1
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false]
      unfold booth4Mag booth4Lo
      simp only [Nat.mul_zero, Nat.zero_add, hb1]
      cases hb0 : b.testBit 0 <;> simp [hb0, h2a]
    · simp only [↓reduceIte, Bool.xor_true]
      rw [sub_pow2_sub1_testBit hmagLt hi]
      congr 1
      unfold booth4Mag booth4Lo
      simp only [Nat.mul_zero, Nat.zero_add, hb1]
      cases hb0 : b.testBit 0 <;> simp [hb0, h2a]
  have hppMod4 : booth4Row a b 0 % 4 =
      b2n ((booth4Row a b 0).testBit 0) + 2 * b2n ((booth4Row a b 0).testBit 1) := by
    have h1 := mod_pow2_succ (booth4Row a b 0) 0
    have h2 := mod_pow2_succ (booth4Row a b 0) 1
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.pow_one] at h1 h2
    rw [show (4 : Nat) = 2 ^ 2 by rfl, h2, h1]; omega
  have haMod4 : a % 4 = b2n (a.testBit 0) + 2 * b2n (a.testBit 1) := by
    have h1 := mod_pow2_succ a 0; have h2 := mod_pow2_succ a 1
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.pow_one] at h1 h2
    rw [show (4 : Nat) = 2 ^ 2 by rfl, h2, h1]; omega
  have hbMod4 : b % 4 = b2n (b.testBit 0) + 2 * b2n (b.testBit 1) := by
    have h1 := mod_pow2_succ b 0; have h2 := mod_pow2_succ b 1
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.pow_one] at h1 h2
    rw [show (4 : Nat) = 2 ^ 2 by rfl, h2, h1]; omega
  have habMod4 : (a * b) % 4 = ((a % 4) * (b % 4)) % 4 := Nat.mul_mod a b 4
  have hpp0 := hppBit 0 (by omega)
  have hpp1 := hppBit 1 (by omega)
  have hpp2 := hppBit 2 (by omega)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega] at hpp0 hpp1 hpp2
  have hppModEq : (booth4Row a b 0 + b2n (booth4Sign b 0)) % 4 = (a * b) % 4 := by
    rw [Nat.add_mod, hppMod4, habMod4, haMod4, hbMod4, hpp0, hpp1]
    simp only [booth4Sign, booth4Pp5Fn, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
               testBit_idx5_3, testBit_idx5_4]
    cases a.testBit 0 <;> cases a.testBit 1 <;> cases b.testBit 0 <;> cases b.testBit 1 <;> decide
  have hab0 : (a * b).testBit 0 = (a.testBit 0 && b.testBit 0) := mul_testBit_zero a b
  have hab1 : (a * b).testBit 1 = ((a.testBit 1 && b.testBit 0) ^^ (a.testBit 0 && b.testBit 1)) := by
    have ht : (a * b).testBit 1 = ((a * b) % 4).testBit 1 := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, Nat.testBit_mod_two_pow]; simp
    rw [ht, habMod4, haMod4, hbMod4]
    cases a.testBit 0 <;> cases a.testBit 1 <;> cases b.testBit 0 <;> cases b.testBit 1 <;> decide
  have hzEq : foldCol2Sum (b.testBit 3) (b.testBit 1) (b.testBit 0)
                          (a.testBit 2) (a.testBit 1) (a.testBit 0) =
      (booth4Row a b 0 % 4 + b2n (booth4Sign b 0)) / 4 +
        b2n ((booth4Row a b 0).testBit 2) + b2n (booth4Sign b 1) := by
    simp only [foldCol2Sum, booth4Sign, hppMod4, hpp0, hpp1, hpp2]
  have hzLt : foldCol2Sum (b.testBit 3) (b.testBit 1) (b.testBit 0)
                          (a.testBit 2) (a.testBit 1) (a.testBit 0) < 4 := by
    rw [hzEq]
    have hlt4 : booth4Row a b 0 % 4 < 4 := Nat.mod_lt _ (by omega)
    have h1 : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
    have := h1 (booth4Sign b 0)
    have := h1 ((booth4Row a b 0).testBit 2)
    have := h1 (booth4Sign b 1)
    omega
  refine ⟨hppModEq, hab0, hab1, hzEq, hzLt⟩

theorem foldCol2_lut6_sound {env : NetEnv} {c0 c1 : Cell}
    {b3 b1 b0 a2 a1 a0 z2 z3 : Bit}
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 6 (foldCol2Mask 0) [b3, b1, b0, a2, a1, a0] [z2])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 6 (foldCol2Mask 1) [b3, b1, b0, a2, a1, a0] [z3])
    (t : Nat) (a b : Nat) (ha : a < 2 ^ 64)
    (hb3 : evalBitAt (env t) b3 = b.testBit 3) (hb1 : evalBitAt (env t) b1 = b.testBit 1)
    (hb0 : evalBitAt (env t) b0 = b.testBit 0) (ha2 : evalBitAt (env t) a2 = a.testBit 2)
    (ha1 : evalBitAt (env t) a1 = a.testBit 1) (ha0 : evalBitAt (env t) a0 = a.testBit 0) :
    (booth4Row a b 0 % 4 + b2n (booth4Sign b 0)) / 4 +
      b2n ((booth4Row a b 0).testBit 2) + b2n (booth4Sign b 1) =
        b2n (evalBitAt (env t) z2) + 2 * b2n (evalBitAt (env t) z3) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t, evalBitsNatAt_6,
      hb3, hb1, hb0, ha2, ha1, ha0]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  have h := foldCol2_sound a b ha
  rw [← h.2.2.2.1]
  apply nat_eq_bits2 _ h.2.2.2.2

/-! ### 5.2 All 7 Native LUT-6 GPCs & General Bit-Heap Weight Conservation Invariant (Stage 2) -/

/-- (1) `(6;3)` GPC with optional free `+k` constant (`k ≤ 1`): 3 LUT-6s (`1.00` LUT/bit). -/
def gpc63Sum (k : Nat) (idx : Nat) : Nat :=
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2) +
  b2n (idx.testBit 3) + b2n (idx.testBit 4) + b2n (idx.testBit 5) + k

def gpc63Mask (k bit : Nat) : Nat := lutMaskOf 6 (fun idx => (gpc63Sum k idx).testBit bit)

theorem gpc63_sound (x0 x1 x2 x3 x4 x5 : Bool) (k : Nat) (hk : k ≤ 1) :
    let sum := b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5 + k
    b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5 + k =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h x0; have := h x1; have := h x2; have := h x3; have := h x4; have := h x5
  omega

theorem gpc63_lut6_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 x2 x3 x4 x5 s0 s1 s2 : Bit} {k : Nat} (hk : k ≤ 1)
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 6 (gpc63Mask k 0) [x0, x1, x2, x3, x4, x5] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 6 (gpc63Mask k 1) [x0, x1, x2, x3, x4, x5] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 6 (gpc63Mask k 2) [x0, x1, x2, x3, x4, x5] [s2])
    (t : Nat) :
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + b2n (evalBitAt (env t) x2) +
    b2n (evalBitAt (env t) x3) + b2n (evalBitAt (env t) x4) + b2n (evalBitAt (env t) x5) + k =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_6]
  simp only [gpc63Sum, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply gpc63_sound _ _ _ _ _ _ k hk

/-- (2) `(5,1;3)` GPC: 5 bits of weight 1 + 1 bit of weight 2 → 3 LUT-6s (`1.00` LUT/bit). -/
def gpc153Sum (idx : Nat) : Nat :=
  2 * b2n (idx.testBit 5) +
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2) +
  b2n (idx.testBit 3) + b2n (idx.testBit 4)

def gpc153Mask (bit : Nat) : Nat := lutMaskOf 6 (fun idx => (gpc153Sum idx).testBit bit)

theorem gpc153_sound (y x0 x1 x2 x3 x4 : Bool) :
    let sum := 2 * b2n y + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4
    2 * b2n y + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h y; have := h x0; have := h x1; have := h x2; have := h x3; have := h x4
  omega

theorem gpc153_lut6_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 x2 x3 x4 y s0 s1 s2 : Bit}
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 6 (gpc153Mask 0) [x0, x1, x2, x3, x4, y] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 6 (gpc153Mask 1) [x0, x1, x2, x3, x4, y] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 6 (gpc153Mask 2) [x0, x1, x2, x3, x4, y] [s2])
    (t : Nat) :
    2 * b2n (evalBitAt (env t) y) +
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + b2n (evalBitAt (env t) x2) +
    b2n (evalBitAt (env t) x3) + b2n (evalBitAt (env t) x4) =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_6]
  simp only [gpc153Sum, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply gpc153_sound

/-- (3) `(3,2;3)` GPC: 3 bits of weight 1 + 2 bits of weight 2 → 3 LUT-5s (`1.50` LUT/bit). -/
def gpc233Sum (idx : Nat) : Nat :=
  2 * (b2n (idx.testBit 3) + b2n (idx.testBit 4)) +
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2)

def gpc233Mask (bit : Nat) : Nat := lutMaskOf 5 (fun idx => (gpc233Sum idx).testBit bit)

theorem gpc233_sound (y0 y1 x0 x1 x2 : Bool) :
    let sum := 2 * (b2n y0 + b2n y1) + b2n x0 + b2n x1 + b2n x2
    2 * (b2n y0 + b2n y1) + b2n x0 + b2n x1 + b2n x2 =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h y0; have := h y1; have := h x0; have := h x1; have := h x2
  omega

theorem gpc233_lut5_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 x2 y0 y1 s0 s1 s2 : Bit}
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 5 (gpc233Mask 0) [x0, x1, x2, y0, y1] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 5 (gpc233Mask 1) [x0, x1, x2, y0, y1] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 5 (gpc233Mask 2) [x0, x1, x2, y0, y1] [s2])
    (t : Nat) :
    2 * (b2n (evalBitAt (env t) y0) + b2n (evalBitAt (env t) y1)) +
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + b2n (evalBitAt (env t) x2) =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_5]
  simp only [gpc233Sum, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]
  apply gpc233_sound

/-- (4) `(3;2)` GPC (Full Adder): 3 bits of weight 1 → 2 LUT-3s. -/
def gpc32Sum (idx : Nat) : Nat :=
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2)

def gpc32Mask (bit : Nat) : Nat := lutMaskOf 3 (fun idx => (gpc32Sum idx).testBit bit)

theorem gpc32_sound (x0 x1 x2 : Bool) :
    let sum := b2n x0 + b2n x1 + b2n x2
    b2n x0 + b2n x1 + b2n x2 = b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) := by
  apply nat_eq_bits2
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h x0; have := h x1; have := h x2
  omega

theorem gpc32_lut3_sound {env : NetEnv} {c0 c1 : Cell}
    {x0 x1 x2 s0 s1 : Bit}
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 3 (gpc32Mask 0) [x0, x1, x2] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 3 (gpc32Mask 1) [x0, x1, x2] [s1])
    (t : Nat) :
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + b2n (evalBitAt (env t) x2) =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t, evalBitsNatAt_3]
  simp only [gpc32Sum, testBit_idx3_0, testBit_idx3_1, testBit_idx3_2]
  apply gpc32_sound

/-- (5) `(4,1;3)` GPC with optional free `+k` constant (`k ≤ 1`): 3 LUT-5s (`1.50` LUT/bit). -/
def gpc143Sum (k : Nat) (idx : Nat) : Nat :=
  2 * b2n (idx.testBit 4) +
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2) + b2n (idx.testBit 3) + k

def gpc143Mask (k bit : Nat) : Nat := lutMaskOf 5 (fun idx => (gpc143Sum k idx).testBit bit)

theorem gpc143_sound (y x0 x1 x2 x3 : Bool) (k : Nat) (hk : k ≤ 1) :
    let sum := 2 * b2n y + b2n x0 + b2n x1 + b2n x2 + b2n x3 + k
    2 * b2n y + b2n x0 + b2n x1 + b2n x2 + b2n x3 + k =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h y; have := h x0; have := h x1; have := h x2; have := h x3
  omega

theorem gpc143_lut5_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 x2 x3 y s0 s1 s2 : Bit} {k : Nat} (hk : k ≤ 1)
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 5 (gpc143Mask k 0) [x0, x1, x2, x3, y] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 5 (gpc143Mask k 1) [x0, x1, x2, x3, y] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 5 (gpc143Mask k 2) [x0, x1, x2, x3, y] [s2])
    (t : Nat) :
    2 * b2n (evalBitAt (env t) y) +
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) +
    b2n (evalBitAt (env t) x2) + b2n (evalBitAt (env t) x3) + k =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_5]
  simp only [gpc143Sum, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]
  apply gpc143_sound _ _ _ _ _ k hk

/-- (6) `(5;3)` GPC with optional free `+k` constant (`k ≤ 2`): 3 LUT-5s (`1.50` LUT/bit). -/
def gpc53Sum (k : Nat) (idx : Nat) : Nat :=
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + b2n (idx.testBit 2) +
  b2n (idx.testBit 3) + b2n (idx.testBit 4) + k

def gpc53Mask (k bit : Nat) : Nat := lutMaskOf 5 (fun idx => (gpc53Sum k idx).testBit bit)

theorem gpc53_sound (x0 x1 x2 x3 x4 : Bool) (k : Nat) (hk : k ≤ 2) :
    let sum := b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + k
    b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + k =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h x0; have := h x1; have := h x2; have := h x3; have := h x4
  omega

theorem gpc53_lut5_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 x2 x3 x4 s0 s1 s2 : Bit} {k : Nat} (hk : k ≤ 2)
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 5 (gpc53Mask k 0) [x0, x1, x2, x3, x4] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 5 (gpc53Mask k 1) [x0, x1, x2, x3, x4] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 5 (gpc53Mask k 2) [x0, x1, x2, x3, x4] [s2])
    (t : Nat) :
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + b2n (evalBitAt (env t) x2) +
    b2n (evalBitAt (env t) x3) + b2n (evalBitAt (env t) x4) + k =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_5]
  simp only [gpc53Sum, testBit_idx5_0, testBit_idx5_1, testBit_idx5_2,
             testBit_idx5_3, testBit_idx5_4]
  apply gpc53_sound _ _ _ _ _ k hk

/-- (7) `(2,2;3)` GPC with optional free `+k` constant (`k ≤ 1`): 2 bits of weight 1 + 2 bits of
    weight 2 → 3 LUT-4s (used 8 times in the Depth-10 compressor exit layer). -/
def gpc223Sum (k : Nat) (idx : Nat) : Nat :=
  2 * (b2n (idx.testBit 2) + b2n (idx.testBit 3)) +
  b2n (idx.testBit 0) + b2n (idx.testBit 1) + k

def gpc223Mask (k bit : Nat) : Nat := lutMaskOf 4 (fun idx => (gpc223Sum k idx).testBit bit)

theorem gpc223_sound (y0 y1 x0 x1 : Bool) (k : Nat) (hk : k ≤ 1) :
    let sum := 2 * (b2n y0 + b2n y1) + b2n x0 + b2n x1 + k
    2 * (b2n y0 + b2n y1) + b2n x0 + b2n x1 + k =
      b2n (sum.testBit 0) + 2 * b2n (sum.testBit 1) + 4 * b2n (sum.testBit 2) := by
  apply nat_eq_bits3
  have h : ∀ x : Bool, b2n x ≤ 1 := fun x => by cases x <;> simp
  have := h y0; have := h y1; have := h x0; have := h x1
  omega

theorem gpc223_lut4_sound {env : NetEnv} {c0 c1 c2 : Cell}
    {x0 x1 y0 y1 s0 s1 s2 : Bit} {k : Nat} (hk : k ≤ 1)
    (hcv0 : cellValid env c0) (hsp0 : c0.spec = .lut 4 (gpc223Mask k 0) [x0, x1, y0, y1] [s0])
    (hcv1 : cellValid env c1) (hsp1 : c1.spec = .lut 4 (gpc223Mask k 1) [x0, x1, y0, y1] [s1])
    (hcv2 : cellValid env c2) (hsp2 : c2.spec = .lut 4 (gpc223Mask k 2) [x0, x1, y0, y1] [s2])
    (t : Nat) :
    2 * (b2n (evalBitAt (env t) y0) + b2n (evalBitAt (env t) y1)) +
    b2n (evalBitAt (env t) x0) + b2n (evalBitAt (env t) x1) + k =
      b2n (evalBitAt (env t) s0) + 2 * b2n (evalBitAt (env t) s1) + 4 * b2n (evalBitAt (env t) s2) := by
  rw [lut_eval_bit_mask hcv0 hsp0 (by simp) t,
      lut_eval_bit_mask hcv1 hsp1 (by simp) t,
      lut_eval_bit_mask hcv2 hsp2 (by simp) t, evalBitsNatAt_4]
  simp only [gpc223Sum, testBit_idx4_0, testBit_idx4_1, testBit_idx4_2, testBit_idx4_3]
  apply gpc223_sound _ _ _ _ k hk

/-- Weighted sum of a bit-heap represented as `(column, bit)` pairs: `∑ (col, b) ↦ b * 2^col`. -/
def bitHeapSum : List (Nat × Bool) → Nat
  | [] => 0
  | (col, b) :: rest => b2n b * 2 ^ col + bitHeapSum rest

theorem bitHeapSum_append (h1 h2 : List (Nat × Bool)) :
    bitHeapSum (h1 ++ h2) = bitHeapSum h1 + bitHeapSum h2 := by
  induction h1 with
  | nil => simp [bitHeapSum]
  | cons p rest ih =>
    rcases p with ⟨col, b⟩
    simp only [List.cons_append, bitHeapSum, ih]
    omega

theorem bitHeapSum_shift (c : Nat) (h : List (Nat × Bool)) :
    bitHeapSum (h.map (fun p => (c + p.1, p.2))) = 2 ^ c * bitHeapSum h := by
  induction h with
  | nil => simp [bitHeapSum]
  | cons p rest ih =>
    rcases p with ⟨col, b⟩
    simp only [List.map_cons, bitHeapSum, ih, Nat.pow_add]
    grind

/-- **General Bit-Heap Weight Conservation Invariant (`heapReplace_sum_eq`):**
    Replacing any weighted slice at column `c` with a weight-conserving GPC output preserves the
    total weighted bit-heap sum identically (and hence modulo `2^128` across any multi-level tree). -/
theorem heapReplace_sum_eq (c : Nat) (pre slice out post : List (Nat × Bool))
    (hGpc : bitHeapSum slice = bitHeapSum out) :
    bitHeapSum (pre ++ slice.map (fun p => (c + p.1, p.2)) ++ post) =
      bitHeapSum (pre ++ out.map (fun p => (c + p.1, p.2)) ++ post) := by
  simp only [bitHeapSum_append, bitHeapSum_shift, hGpc]

/-- Dropping all bits at columns `≥ w` (e.g., carries beyond bit 127) preserves `bitHeapSum % 2^w`. -/
theorem heapDropHigh_mod_eq (w : Nat) (h : List (Nat × Bool)) :
    bitHeapSum (h.filter (fun p => decide (p.1 < w))) % 2 ^ w = bitHeapSum h % 2 ^ w := by
  induction h with
  | nil => rfl
  | cons p rest ih =>
    rcases p with ⟨col, b⟩
    by_cases hlt : col < w
    · simp only [List.filter_cons, hlt, decide_true, ↓reduceIte, bitHeapSum]
      rw [Nat.add_mod, ih, ← Nat.add_mod]
    · simp only [List.filter_cons, hlt, decide_false, Bool.false_eq_true, ↓reduceIte, bitHeapSum]
      have hdvd : 2 ^ w ∣ 2 ^ col := Nat.pow_dvd_pow 2 (by omega)
      rcases hdvd with ⟨q, hq⟩
      have hmul : b2n b * 2 ^ col = (b2n b * q) * 2 ^ w := by rw [hq]; grind
      rw [hmul, Nat.mul_add_mod_self_right, ih]

/-! ### 5.3 CPA v7 Parallel-Prefix Carry Lookahead & Fused Final-Sum Primitives (Stage 3) -/

/-- Prefix carry operator `(G, P) ∘ c = G || (P && c)`. -/
@[simp] def gpCarry (gp : Bool × Bool) (cin : Bool) : Bool :=
  gp.1 || (gp.2 && cin)

/-- Associative 2-way prefix `(G, P)` merge `(G_hi, P_hi) ∘ (G_lo, P_lo)`. -/
@[simp] def gpMerge (hi lo : Bool × Bool) : Bool × Bool :=
  (hi.1 || (hi.2 && lo.1), hi.2 && lo.2)

/-- 3-way prefix `(G, P)` merge `(G_2, P_2) ∘ (G_1, P_1) ∘ (G_0, P_0)`. -/
@[simp] def gpMerge3 (g2 p2 g1 p1 g0 p0 : Bool) : Bool × Bool :=
  (g2 || (p2 && (g1 || (p1 && g0))), p2 && p1 && p0)

theorem gpMerge_assoc (a b c : Bool × Bool) :
    gpMerge a (gpMerge b c) = gpMerge (gpMerge a b) c := by
  rcases a with ⟨ga, pa⟩; rcases b with ⟨gb, pb⟩; rcases c with ⟨gc, pc⟩
  simp [gpMerge]; grind

theorem gpCarry_merge (hi lo : Bool × Bool) (cin : Bool) :
    gpCarry (gpMerge hi lo) cin = gpCarry hi (gpCarry lo cin) := by
  rcases hi with ⟨gh, ph⟩; rcases lo with ⟨gl, pl⟩
  simp [gpCarry, gpMerge]; grind

/-- Mutual-exclusivity invariant `!(G && P)` is preserved under prefix merge. -/
theorem gpMerge_disjoint (hi lo : Bool × Bool)
    (hHi : !(hi.1 && hi.2) = true) (hLo : !(lo.1 && lo.2) = true) :
    !((gpMerge hi lo).1 && (gpMerge hi lo).2) = true := by
  rcases hi with ⟨gh, ph⟩; rcases lo with ⟨gl, pl⟩
  cases gh <;> cases ph <;> cases gl <;> cases pl <;> simp at hHi hLo ⊢

theorem gpMerge3_sound (g2 p2 g1 p1 g0 p0 cin : Bool) :
    gpMerge3 g2 p2 g1 p1 g0 p0 = gpMerge (g2, p2) (gpMerge (g1, p1) (g0, p0)) ∧
    gpCarry (gpMerge3 g2 p2 g1 p1 g0 p0) cin =
      gpCarry (g2, p2) (gpCarry (g1, p1) (gpCarry (g0, p0) cin)) := by
  constructor
  · simp [gpMerge3, gpMerge, Bool.and_assoc]
  · rw [show gpMerge3 g2 p2 g1 p1 g0 p0 = gpMerge (g2, p2) (gpMerge (g1, p1) (g0, p0)) by
          simp [gpMerge3, gpMerge, Bool.and_assoc]]
    rw [gpCarry_merge, gpCarry_merge]

def gpMerge2GMask : Nat :=
  lutMaskOf 3 (fun idx => idx.testBit 2 || (idx.testBit 1 && idx.testBit 0))

def gpMerge2PMask : Nat :=
  lutMaskOf 2 (fun idx => idx.testBit 1 && idx.testBit 0)

theorem gpMerge2_lut_sound {env : NetEnv} {cG cP : Cell} {g0 p0 g1 p1 outG outP : Bit}
    (hcvG : cellValid env cG) (hspG : cG.spec = .lut 3 gpMerge2GMask [g0, p1, g1] [outG])
    (hcvP : cellValid env cP) (hspP : cP.spec = .lut 2 gpMerge2PMask [p0, p1] [outP])
    (t : Nat) (cin : Bool) :
    gpCarry (evalBitAt (env t) outG, evalBitAt (env t) outP) cin =
      gpCarry (evalBitAt (env t) g1, evalBitAt (env t) p1)
        (gpCarry (evalBitAt (env t) g0, evalBitAt (env t) p0) cin) := by
  rw [lut_eval_bit_mask hcvG hspG (by simp) t,
      lut_eval_bit_mask hcvP hspP (by simp) t, evalBitsNatAt_3, evalBitsNatAt_2]
  simp only [testBit_idx3_0, testBit_idx3_1, testBit_idx3_2, testBit_idx2_0, testBit_idx2_1]
  apply gpCarry_merge (evalBitAt (env t) g1, evalBitAt (env t) p1)
                      (evalBitAt (env t) g0, evalBitAt (env t) p0) cin

def gpMerge3GMask : Nat :=
  lutMaskOf 5 (fun idx =>
    idx.testBit 4 || (idx.testBit 3 && (idx.testBit 2 || (idx.testBit 1 && idx.testBit 0))))

def gpMerge3PMask : Nat :=
  lutMaskOf 3 (fun idx => idx.testBit 2 && idx.testBit 1 && idx.testBit 0)

theorem gpMerge3_lut_sound {env : NetEnv} {cG cP : Cell}
    {g0 p0 g1 p1 g2 p2 outG outP : Bit}
    (hcvG : cellValid env cG) (hspG : cG.spec = .lut 5 gpMerge3GMask [g0, p1, g1, p2, g2] [outG])
    (hcvP : cellValid env cP) (hspP : cP.spec = .lut 3 gpMerge3PMask [p0, p1, p2] [outP])
    (t : Nat) (cin : Bool) :
    gpCarry (evalBitAt (env t) outG, evalBitAt (env t) outP) cin =
      gpCarry (evalBitAt (env t) g2, evalBitAt (env t) p2)
        (gpCarry (evalBitAt (env t) g1, evalBitAt (env t) p1)
          (gpCarry (evalBitAt (env t) g0, evalBitAt (env t) p0) cin)) := by
  rw [lut_eval_bit_mask hcvG hspG (by simp) t,
      lut_eval_bit_mask hcvP hspP (by simp) t, evalBitsNatAt_5, evalBitsNatAt_3]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4,
             testBit_idx3_0, testBit_idx3_1, testBit_idx3_2]
  apply (gpMerge3_sound _ _ _ _ _ _ cin).2

/-- **1-LUT Carry-Only Spine (CPA v7):** 2-way (3-LUT) and 3-way (5-LUT) carry propagation
    producing zero dead `P[0..k]` LUTs. -/
def carrySpine2Mask : Nat :=
  lutMaskOf 3 (fun idx => idx.testBit 2 || (idx.testBit 1 && idx.testBit 0))

def carrySpine3Mask : Nat :=
  lutMaskOf 5 (fun idx =>
    idx.testBit 4 || (idx.testBit 3 && (idx.testBit 2 || (idx.testBit 1 && idx.testBit 0))))

theorem carrySpine2_lut3_sound {env : NetEnv} {c : Cell} {cin p g cout : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 3 carrySpine2Mask [cin, p, g] [cout]) (t : Nat) :
    evalBitAt (env t) cout =
      gpCarry (evalBitAt (env t) g, evalBitAt (env t) p) (evalBitAt (env t) cin) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_3]
  simp only [testBit_idx3_0, testBit_idx3_1, testBit_idx3_2, gpCarry]

theorem carrySpine3_lut5_sound {env : NetEnv} {c : Cell} {cin p1 g1 p2 g2 cout : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 carrySpine3Mask [cin, p1, g1, p2, g2] [cout]) (t : Nat) :
    evalBitAt (env t) cout =
      gpCarry (evalBitAt (env t) g2, evalBitAt (env t) p2)
        (gpCarry (evalBitAt (env t) g1, evalBitAt (env t) p1) (evalBitAt (env t) cin)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4, gpCarry]

/-- **Canonical 3-bit `(G_3, P_3)` Block Generator (6-LUT × 2).** -/
def cla3GP (a0 b0 a1 b1 a2 b2 : Bool) : Bool × Bool :=
  let g0 := a0 && b0; let p0 := a0 ^^ b0
  let g1 := a1 && b1; let p1 := a1 ^^ b1
  let g2 := a2 && b2; let p2 := a2 ^^ b2
  gpMerge3 g2 p2 g1 p1 g0 p0

theorem cla3_gp_sound (a0 b0 a1 b1 a2 b2 cin : Bool) :
    let sum3 := (b2n a0 + b2n b0) + 2 * (b2n a1 + b2n b1) + 4 * (b2n a2 + b2n b2)
    decide (sum3 + b2n cin ≥ 8) = gpCarry (cla3GP a0 b0 a1 b1 a2 b2) cin := by
  have h : ∀ (x0 y0 x1 y1 x2 y2 c : Bool),
      decide ((b2n x0 + b2n y0) + 2 * (b2n x1 + b2n y1) + 4 * (b2n x2 + b2n y2) + b2n c ≥ 8) =
        gpCarry (cla3GP x0 y0 x1 y1 x2 y2) c := by decide
  apply h

theorem cla3_gp_disjoint (a0 b0 a1 b1 a2 b2 : Bool) :
    !((cla3GP a0 b0 a1 b1 a2 b2).1 && (cla3GP a0 b0 a1 b1 a2 b2).2) = true := by
  have h : ∀ x0 y0 x1 y1 x2 y2 : Bool,
      !((cla3GP x0 y0 x1 y1 x2 y2).1 && (cla3GP x0 y0 x1 y1 x2 y2).2) = true := by decide
  apply h

def cla3GMask : Nat :=
  lutMaskOf 6 (fun idx =>
    (cla3GP (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
            (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)).1)

def cla3PMask : Nat :=
  lutMaskOf 6 (fun idx =>
    (cla3GP (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
            (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)).2)

theorem cla3_lut6_sound {env : NetEnv} {cG cP : Cell}
    {a0 b0 a1 b1 a2 b2 outG outP : Bit}
    (hcvG : cellValid env cG)
    (hspG : cG.spec = .lut 6 cla3GMask [a0, b0, a1, b1, a2, b2] [outG])
    (hcvP : cellValid env cP)
    (hspP : cP.spec = .lut 6 cla3PMask [a0, b0, a1, b1, a2, b2] [outP])
    (t : Nat) (cin : Bool) :
    let sum3 := (b2n (evalBitAt (env t) a0) + b2n (evalBitAt (env t) b0)) +
                2 * (b2n (evalBitAt (env t) a1) + b2n (evalBitAt (env t) b1)) +
                4 * (b2n (evalBitAt (env t) a2) + b2n (evalBitAt (env t) b2))
    decide (sum3 + b2n cin ≥ 8) = gpCarry (evalBitAt (env t) outG, evalBitAt (env t) outP) cin := by
  rw [lut_eval_bit_mask hcvG hspG (by simp) t,
      lut_eval_bit_mask hcvP hspP (by simp) t, evalBitsNatAt_6]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply cla3_gp_sound

/-- **Canonical 4-bit `(G_4, P_4)` Block Generator on `(2, 1, 2, 1)` Profile (6-LUT × 2).** -/
def cla4_2121_GP (a0 b0 a1 a2 b2 a3 : Bool) : Bool × Bool :=
  let g0 := a0 && b0; let p0 := a0 ^^ b0
  let g2 := a2 && b2; let p2 := a2 ^^ b2
  (a3 && (g2 || (p2 && a1 && g0)), a3 && p2 && a1 && p0)

theorem cla4_2121_gp_sound (a0 b0 a1 a2 b2 a3 cin : Bool) :
    let sum4 := (b2n a0 + b2n b0) + 2 * b2n a1 + 4 * (b2n a2 + b2n b2) + 8 * b2n a3
    decide (sum4 + b2n cin ≥ 16) = gpCarry (cla4_2121_GP a0 b0 a1 a2 b2 a3) cin := by
  have h : ∀ (x0 y0 x1 x2 y2 x3 c : Bool),
      decide ((b2n x0 + b2n y0) + 2 * b2n x1 + 4 * (b2n x2 + b2n y2) + 8 * b2n x3 + b2n c ≥ 16) =
        gpCarry (cla4_2121_GP x0 y0 x1 x2 y2 x3) c := by decide
  apply h

theorem cla4_2121_gp_disjoint (a0 b0 a1 a2 b2 a3 : Bool) :
    !((cla4_2121_GP a0 b0 a1 a2 b2 a3).1 && (cla4_2121_GP a0 b0 a1 a2 b2 a3).2) = true := by
  have h : ∀ x0 y0 x1 x2 y2 x3 : Bool,
      !((cla4_2121_GP x0 y0 x1 x2 y2 x3).1 && (cla4_2121_GP x0 y0 x1 x2 y2 x3).2) = true := by decide
  apply h

def cla4_2121_GMask : Nat :=
  lutMaskOf 6 (fun idx =>
    (cla4_2121_GP (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
                  (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)).1)

def cla4_2121_PMask : Nat :=
  lutMaskOf 6 (fun idx =>
    (cla4_2121_GP (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)
                  (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)).2)

theorem cla4_2121_lut6_sound {env : NetEnv} {cG cP : Cell}
    {a0 b0 a1 a2 b2 a3 outG outP : Bit}
    (hcvG : cellValid env cG)
    (hspG : cG.spec = .lut 6 cla4_2121_GMask [a0, b0, a1, a2, b2, a3] [outG])
    (hcvP : cellValid env cP)
    (hspP : cP.spec = .lut 6 cla4_2121_PMask [a0, b0, a1, a2, b2, a3] [outP])
    (t : Nat) (cin : Bool) :
    let sum4 := (b2n (evalBitAt (env t) a0) + b2n (evalBitAt (env t) b0)) +
                2 * b2n (evalBitAt (env t) a1) +
                4 * (b2n (evalBitAt (env t) a2) + b2n (evalBitAt (env t) b2)) +
                8 * b2n (evalBitAt (env t) a3)
    decide (sum4 + b2n cin ≥ 16) = gpCarry (evalBitAt (env t) outG, evalBitAt (env t) outP) cin := by
  rw [lut_eval_bit_mask hcvG hspG (by simp) t,
      lut_eval_bit_mask hcvP hspP (by simp) t, evalBitsNatAt_6]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  apply cla4_2121_gp_sound

/-- **Carry-Select `fin_csum` (5-LUT):** selects `s0`/`s1` directly from `(G, P, cin)`. -/
def finCsum5Mask : Nat :=
  lutMaskOf 5 (fun idx =>
    if idx.testBit 4 || (idx.testBit 3 && idx.testBit 2) then idx.testBit 1 else idx.testBit 0)

theorem finCsum_lut5_sound {env : NetEnv} {c : Cell} {s0 s1 cin p g out : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 finCsum5Mask [s0, s1, cin, p, g] [out]) (t : Nat) :
    evalBitAt (env t) out =
      if gpCarry (evalBitAt (env t) g, evalBitAt (env t) p) (evalBitAt (env t) cin)
      then evalBitAt (env t) s1 else evalBitAt (env t) s0 := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4, gpCarry]
  rfl

/-- **Fused 1-GP / `h[L]=1` 2-GP 6-LUT Final Sum (`finalSum6`):**
    Computes `p_i ^^ (G_b || (P_b && (G_a || (P_a && c_base))))` in 1 single 6-LUT. -/
def finalSum6Fn (idx : Nat) : Bool :=
  idx.testBit 0 ^^ (idx.testBit 5 || (idx.testBit 4 && (idx.testBit 3 || (idx.testBit 2 && idx.testBit 1))))

def finalSum6Mask : Nat := lutMaskOf 6 finalSum6Fn

theorem finalSum6_sound (p cBase ga pa gb pb : Bool) :
    (p ^^ gpCarry (gb, pb) (gpCarry (ga, pa) cBase)) =
      (p ^^ gpCarry (gpMerge (gb, pb) (ga, pa)) cBase) := by
  rw [gpCarry_merge]

theorem finalSum6_lut6_sound {env : NetEnv} {c : Cell} {p cBase pa ga pb gb out : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 finalSum6Mask [p, cBase, pa, ga, pb, gb] [out]) (t : Nat) :
    evalBitAt (env t) out =
      (evalBitAt (env t) p ^^
        gpCarry (gpMerge (evalBitAt (env t) gb, evalBitAt (env t) pb)
                         (evalBitAt (env t) ga, evalBitAt (env t) pa))
                (evalBitAt (env t) cBase)) := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6]
  simp only [finalSum6Fn, testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5]
  rw [gpCarry_merge]; rfl

/-- **Shared-`M2` Fused 2-GP Carry-Select (`fuse2_csum`, CPA v7):**
    Under the disjointness invariant `!(G2 && P2)` (satisfied by every canonical `(G, P)` block and
    prefix merge), pre-combining `s0G2 = (if G2 then s1 else s0)` and `qp2 = (s0 ^^ s1) && P2`
    folds the entire 2-stage `(G2, P2) ∘ (G1, P1) ∘ cBase` carry-select into ONE 5-LUT! -/
theorem fuse2Csum_eq (s0 s1 g2 p2 g1 p1 cBase : Bool)
    (hDisj : !(g2 && p2) = true) :
    let s0G2 := if g2 then s1 else s0
    let qp2  := (s0 ^^ s1) && p2
    (s0G2 ^^ (qp2 && (g1 || (p1 && cBase)))) =
      if gpCarry (gpMerge (g2, p2) (g1, p1)) cBase then s1 else s0 := by
  cases s0 <;> cases s1 <;> cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> cases cBase <;>
    simp at hDisj ⊢

def fuse2Csum5Mask : Nat :=
  lutMaskOf 5 (fun idx =>
    idx.testBit 0 ^^ (idx.testBit 1 && (idx.testBit 4 || (idx.testBit 3 && idx.testBit 2))))

theorem fuse2Csum_lut5_sound {env : NetEnv} {c : Cell} {s0G2 qp2 cBase p1 g1 out : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 5 fuse2Csum5Mask [s0G2, qp2, cBase, p1, g1] [out]) (t : Nat)
    (s0 s1 g2 p2 : Bool) (hDisj : !(g2 && p2) = true)
    (hs0G2 : evalBitAt (env t) s0G2 = if g2 then s1 else s0)
    (hqp2  : evalBitAt (env t) qp2  = ((s0 ^^ s1) && p2)) :
    evalBitAt (env t) out =
      if gpCarry (gpMerge (g2, p2) (evalBitAt (env t) g1, evalBitAt (env t) p1)) (evalBitAt (env t) cBase)
      then s1 else s0 := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_5, hs0G2, hqp2]
  simp only [testBit_idx5_0, testBit_idx5_1, testBit_idx5_2, testBit_idx5_3, testBit_idx5_4]
  apply fuse2Csum_eq s0 s1 g2 p2 _ _ _ hDisj

/-! ### 5.4 End-to-End Executable Depth Architecture (`depthOptMul64`, 4,533 LUT-6s, 10 levels) -/

/-- Unfolded sum of the first `n` 2-bit fused-top `V_j` chunks (at relative weight `4^j`). -/
def fusedTopRawSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    fusedTopRawSum a b n +
      fusedTopV (b.testBit 63) (b.testBit 62) (b.testBit 61)
                (a.testBit (2 * n)) (a.testBit (2 * n + 1)) (a.testBit (2 * n + 2)) * 4 ^ n

/-- Folded `V_j` chunk at index `j`:
    - `j = 1`: absorbs `const[65] = 1` (`V_1 + 1 ≤ 7`)
    - `j = 31`: absorbs `~s_30 = !b[61]`, `const[126] = 2`, `const[127] = 4` mod `8`
    - otherwise: `V_j`. -/
def fusedTopFoldedChunk (a b j : Nat) : Nat :=
  let v := fusedTopV (b.testBit 63) (b.testBit 62) (b.testBit 61)
                     (a.testBit (2 * j)) (a.testBit (2 * j + 1)) (a.testBit (2 * j + 2))
  if j = 1 then v + 1
  else if j = 31 then (v + b2n (!(b.testBit 61)) + 6) % 8
  else v

/-- Weighted sum of the 32 folded `V_j` chunks (placed at base offset `2^63`). -/
def fusedTopFoldedSum (a b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => fusedTopFoldedSum a b n + fusedTopFoldedChunk a b n * 4 ^ n

/-- Remaining sign-extension vector for `k = 0..n-1`:
    `∑_{k=0}^{n-1} ((!s_k) + 2) * 4^k` (placed at base offset `2^65`; the `2 * 4^k` constants absorb
    free into Depth-2 `(6;3)` GPCs). -/
def signExtRemSum (b : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => signExtRemSum b n + (b2n (!(booth4Sign b n)) + 2) * 4 ^ n

/-- Total pre-CPA bit-heap sum of the 2-Bit Fused-Top Radix-4 Booth array (Depth-10 champion). -/
def booth4FusedTopSum (a b : Nat) : Nat :=
  booth4RowsSum a b 31 +
  b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 +
  fusedTopFoldedSum a b 32 * 2 ^ 63 +
  signExtRemSum b 30 * 2 ^ 65

/-- **Final Depth Champion Executable Model (`Depth-10 2-Bit Fused-Top Booth + GPC + CPA v7`,
    4,533 LUT-6s, 10 levels).** -/
def depthOptMul64 (a b : Nat) : Nat :=
  booth4FusedTopSum a b % 2 ^ 128

private theorem fusedTopRawSum_eq (a b n : Nat) :
    b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) + 2 * fusedTopRawSum a b n =
      2 * ((b2n (b.testBit 63) * a) % 2 ^ (2 * n)) +
      ((b2n (b.testBit 62) + b2n (b.testBit 61)) * a) % 2 ^ (2 * n + 1) := by
  induction n with
  | zero =>
    simp only [fusedTopRawSum, Nat.mul_zero, Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.add_zero, Nat.pow_one]
    have h0 := mod_pow2_succ ((b2n (b.testBit 62) + b2n (b.testBit 61)) * a) 0
    simp only [Nat.pow_zero, Nat.mod_one, Nat.zero_add, Nat.mul_one, Nat.pow_one] at h0
    rw [h0, r31bBit_eq]
  | succ k ih =>
    have h4k : 4 ^ k = 2 ^ (2 * k) := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
    have hmA1 := mod_pow2_succ (b2n (b.testBit 63) * a) (2 * k)
    have hmA2 := mod_pow2_succ (b2n (b.testBit 63) * a) (2 * k + 1)
    have hmB1 := mod_pow2_succ ((b2n (b.testBit 62) + b2n (b.testBit 61)) * a) (2 * k + 1)
    have hmB2 := mod_pow2_succ ((b2n (b.testBit 62) + b2n (b.testBit 61)) * a) (2 * k + 2)
    have ha0 := r31aBit_eq (b.testBit 63) a (2 * k)
    have ha1 := r31aBit_eq (b.testBit 63) a (2 * k + 1)
    have hb1 := r31bBit_eq (b.testBit 62) (b.testBit 61) a (2 * k + 1)
    have hb2 := r31bBit_eq (b.testBit 62) (b.testBit 61) a (2 * k + 2)
    simp only [r31aBit, r31bBit, show 2 * k + 1 ≠ 0 by omega, show 2 * k + 2 ≠ 0 by omega,
               ↓reduceIte, show 2 * k + 1 - 1 = 2 * k by omega,
               show 2 * k + 2 - 1 = 2 * k + 1 by omega] at ha0 ha1 hb1 hb2
    have h2sA : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have h2sB : 2 * (k + 1) + 1 = (2 * k + 2) + 1 := by omega
    rw [h2sB, hmB2, hmB1, h2sA, hmA2, hmA1, ha0, ha1, hb1, hb2]
    simp only [fusedTopRawSum, fusedTopV, Nat.pow_succ] at ih ⊢
    rw [h4k]
    grind

private theorem signExtRemSum_add_sneg (b n : Nat) :
    booth4Sneg b n + signExtRemSum b n = 4 ^ n - 1 := by
  induction n with
  | zero => simp [booth4Sneg, signExtRemSum]
  | succ k ih =>
    simp only [booth4Sneg, signExtRemSum]
    have h4pos : 1 ≤ 4 ^ k := Nat.pow_pos (by omega)
    have h4s : 4 ^ (k + 1) = 4 * 4 ^ k := by rw [Nat.pow_succ]; omega
    cases booth4Sign b k <;> simp [b2n] <;> omega

private theorem fusedTopFoldedSum_diff (a b n : Nat) (hn : n ≤ 31) :
    fusedTopFoldedSum a b n = fusedTopRawSum a b n + (if 1 < n then 4 else 0) := by
  induction n with
  | zero => simp [fusedTopFoldedSum, fusedTopRawSum]
  | succ k ih =>
    simp only [fusedTopFoldedSum, fusedTopRawSum, fusedTopFoldedChunk, ih (by omega)]
    have hne31 : k ≠ 31 := by omega
    by_cases hk1 : k = 1
    · subst hk1; simp; omega
    · simp only [hk1, hne31, ↓reduceIte]
      split <;> split <;> omega

private theorem fusedTop_algebra_int (R S D a b b61 b62 b63 P62 P65 P128 : Int)
    (hrows : R - S * P65 = D * a)
    (hdig : D + b61 * P62 + b62 * P62 + 2 * b63 * P62 = b)
    (h128 : (2 ^ 63 : Int) * P65 = P128) :
    R + (2 * b63 + b62 + b61) * a * P62 + ((2 ^ 63 : Int) - S) * P65 = a * b + P128 := by
  grind

/-- **2-Bit Fused-Top Radix-4 Booth End-to-End Soundness (`depthOptMul64_eq`):**
    For ALL `a < 2^64`, `b < 2^64`, the 31 signed Radix-4 Booth rows + fused unsigned-top
    2-bit `V_j` chunks (with `const[65]` folded into `V_1` and `~s_30 + const[126] + const[127]`
    mod `8` folded into `V_31`) + remaining sign-extension constants sum modulo `2^128` to
    precisely `a * b`! -/
theorem depthOptMul64_eq (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    depthOptMul64 a b = a * b := by
  unfold depthOptMul64 booth4FusedTopSum
  have hDiff31 := fusedTopFoldedSum_diff a b 31 (by omega)
  simp only [show 1 < 31 by omega, ↓reduceIte] at hDiff31
  -- Relate `fusedTopFoldedSum a b 32 * 2^63` to `fusedTopRawSum a b 32 * 2^63` mod `2^128`
  have hFold32 : fusedTopFoldedSum a b 32 =
      fusedTopRawSum a b 31 + 4 +
        ((fusedTopV (b.testBit 63) (b.testBit 62) (b.testBit 61)
                    (a.testBit 62) (a.testBit 63) (a.testBit 64) +
          b2n (!(b.testBit 61)) + 6) % 8) * 4 ^ 31 := by
    change fusedTopFoldedSum a b 31 + fusedTopFoldedChunk a b 31 * 4 ^ 31 = _
    rw [hDiff31]
    simp only [fusedTopFoldedChunk, show (31 : Nat) ≠ 1 by omega, ↓reduceIte]
  have hRaw32 : fusedTopRawSum a b 32 =
      fusedTopRawSum a b 31 +
        fusedTopV (b.testBit 63) (b.testBit 62) (b.testBit 61)
                  (a.testBit 62) (a.testBit 63) (a.testBit 64) * 4 ^ 31 := rfl
  have h4_31 : 4 ^ 31 = 2 ^ 62 := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have h4_30 : 4 ^ 30 = 2 ^ 60 := by rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_mul]
  have hMod8Mul : ∀ x : Nat, ((x % 8) * 4 ^ 31 * 2 ^ 63) % 2 ^ 128 = (x * 4 ^ 31 * 2 ^ 63) % 2 ^ 128 := by
    intro x
    have hx : x = x % 8 + 8 * (x / 8) := (Nat.mod_add_div x 8).symm
    have h128 : 8 * 4 ^ 31 * 2 ^ 63 = 2 ^ 128 := by
      rw [h4_31, show (8 : Nat) = 2 ^ 3 by rfl, ← Nat.pow_add, ← Nat.pow_add]
    conv_rhs => rw [hx]
    have hrew : (x % 8 + 8 * (x / 8)) * 4 ^ 31 * 2 ^ 63 =
        (x % 8) * 4 ^ 31 * 2 ^ 63 + (x / 8) * (8 * 4 ^ 31 * 2 ^ 63) := by grind
    rw [hrew, h128, Nat.add_mul_mod_self_right]
  set v31 := fusedTopV (b.testBit 63) (b.testBit 62) (b.testBit 61)
                       (a.testBit 62) (a.testBit 63) (a.testBit 64)
  -- Replace the `% 8` inside `V_31` modulo `2^128`
  have hDropMod8 :
      (booth4RowsSum a b 31 +
       b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 +
       fusedTopFoldedSum a b 32 * 2 ^ 63 +
       signExtRemSum b 30 * 2 ^ 65) % 2 ^ 128 =
      (booth4RowsSum a b 31 +
       (b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 + fusedTopRawSum a b 32 * 2 ^ 63) +
       (1 + signExtRemSum b 31 + 2 ^ 62) * 2 ^ 65) % 2 ^ 128 := by
    have hLHS :
        booth4RowsSum a b 31 +
        b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 +
        fusedTopFoldedSum a b 32 * 2 ^ 63 +
        signExtRemSum b 30 * 2 ^ 65 =
        (booth4RowsSum a b 31 +
         b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 +
         (fusedTopRawSum a b 31 + 4) * 2 ^ 63 +
         signExtRemSum b 30 * 2 ^ 65) +
        ((v31 + b2n (!(b.testBit 61)) + 6) % 8) * 4 ^ 31 * 2 ^ 63 := by
      rw [hFold32]; grind
    have hS31 : signExtRemSum b 31 = signExtRemSum b 30 + (b2n (!(b.testBit 61)) + 2) * 4 ^ 30 := by
      change signExtRemSum b 30 + (b2n (!(booth4Sign b 30)) + 2) * 4 ^ 30 = _
      rfl
    have h4p63 : 4 * 2 ^ 63 = 2 ^ 65 := by
      rw [show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
    have h430p65 : 4 ^ 30 * 2 ^ 65 = 4 ^ 31 * 2 ^ 63 := by
      rw [h4_30, h4_31, ← Nat.pow_add]
    have h262p65 : 2 ^ 62 * 2 ^ 65 = 4 * 4 ^ 31 * 2 ^ 63 := by
      simp only [h4_31, show (4 : Nat) = 2 ^ 2 by rfl, ← Nat.pow_add]
    have hRHS :
        booth4RowsSum a b 31 +
        (b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 + fusedTopRawSum a b 32 * 2 ^ 63) +
        (1 + signExtRemSum b 31 + 2 ^ 62) * 2 ^ 65 =
        (booth4RowsSum a b 31 +
         b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 +
         (fusedTopRawSum a b 31 + 4) * 2 ^ 63 +
         signExtRemSum b 30 * 2 ^ 65) +
        (v31 + b2n (!(b.testBit 61)) + 6) * 4 ^ 31 * 2 ^ 63 := by
      rw [hRaw32, hS31]; grind
    rw [hLHS, hRHS, Nat.add_mod, hMod8Mul, ← Nat.add_mod]
  rw [hDropMod8]
  -- Evaluate the raw fused-top sum = `(2*b63 + b62 + b61) * a * 2^62`
  have hTopSum :
      b2n (r31bBit (b.testBit 62) (b.testBit 61) a 0) * 2 ^ 62 + fusedTopRawSum a b 32 * 2 ^ 63 =
        (2 * b2n (b.testBit 63) + b2n (b.testBit 62) + b2n (b.testBit 61)) * a * 2 ^ 62 := by
    have hraw := fusedTopRawSum_eq a b 32
    have hA_lt : b2n (b.testBit 63) * a < 2 ^ (2 * 32) := by
      cases b.testBit 63 <;> simp [b2n] <;> omega
    have hB_lt : (b2n (b.testBit 62) + b2n (b.testBit 61)) * a < 2 ^ (2 * 32 + 1) := by
      have h65 : 2 ^ (2 * 32 + 1) = 2 * 2 ^ 64 := by rw [Nat.pow_succ]
      cases b.testBit 62 <;> cases b.testBit 61 <;> simp [b2n] <;> omega
    rw [Nat.mod_eq_of_lt hA_lt, Nat.mod_eq_of_lt hB_lt] at hraw
    have h63 : 2 ^ 63 = 2 * 2 ^ 62 := by rw [Nat.pow_succ]
    rw [h63]
    have hscale := congrArg (fun x => x * 2 ^ 62) hraw
    grind
  rw [hTopSum]
  -- Evaluate the sign-extension sum: `1 + signExtRemSum b 31 + 2^62 = 2^63 - booth4Sneg b 31`
  have hSign31 := signExtRemSum_add_sneg b 31
  rw [h4_31] at hSign31
  have hSignInt :
      ((1 + signExtRemSum b 31 + 2 ^ 62 : Nat) : Int) = (2 ^ 63 : Int) - (booth4Sneg b 31 : Int) := by
    have h63 : 2 ^ 63 = 2 * 2 ^ 62 := by rw [Nat.pow_succ]
    omega
  -- Combine Booth rows `0..30`, unsigned top, and sign extension over `Int`
  have hrows := booth4RowsSum_signed_eq a b 31 ha
  have hdig := booth4DigitSum_eq b 31
  have hlo31 : booth4Lo b 31 = b.testBit 61 := rfl
  rw [hlo31, h4_31] at hdig
  have hbSplit : b = b % 2 ^ 62 + b2n (b.testBit 62) * 2 ^ 62 + 2 * b2n (b.testBit 63) * 2 ^ 62 := by
    have h62 := mod_pow2_succ b 62
    have h63 := mod_pow2_succ b 63
    have hmod64 : b % 2 ^ 64 = b := Nat.mod_eq_of_lt hb
    rw [show (64 : Nat) = 63 + 1 by rfl, h63, h62] at hmod64
    have hp63 : 2 ^ 63 = 2 * 2 ^ 62 := by rw [Nat.pow_succ]
    omega
  have hdigFull :
      booth4DigitSum b 31 +
      (b2n (b.testBit 61) : Int) * ((2 ^ 62 : Nat) : Int) +
      (b2n (b.testBit 62) : Int) * ((2 ^ 62 : Nat) : Int) +
      2 * (b2n (b.testBit 63) : Int) * ((2 ^ 62 : Nat) : Int) = (b : Int) := by
    have hbInt : (b : Int) = ((b % 2 ^ 62 : Nat) : Int) +
        (b2n (b.testBit 62) : Int) * ((2 ^ 62 : Nat) : Int) +
        2 * (b2n (b.testBit 63) : Int) * ((2 ^ 62 : Nat) : Int) := by
      omega
    rw [hbInt, ← hdig]
  have h128 : (2 ^ 63 : Int) * ((2 ^ 65 : Nat) : Int) = ((2 ^ 128 : Nat) : Int) := by
    have hNat : 2 ^ 63 * 2 ^ 65 = 2 ^ 128 := by rw [← Nat.pow_add]
    have := congrArg (fun x : Nat => (x : Int)) hNat
    simpa [Int.natCast_mul] using this
  have htotInt :
      ((booth4RowsSum a b 31 +
        (2 * b2n (b.testBit 63) + b2n (b.testBit 62) + b2n (b.testBit 61)) * a * 2 ^ 62 +
        (1 + signExtRemSum b 31 + 2 ^ 62) * 2 ^ 65 : Nat) : Int) =
      ((a * b + 2 ^ 128 : Nat) : Int) := by
    simp only [Int.natCast_add, Int.natCast_mul, hSignInt]
    apply fusedTop_algebra_int
      (booth4RowsSum a b 31 : Int) (booth4Sneg b 31 : Int) (booth4DigitSum b 31)
      (a : Int) (b : Int) (b2n (b.testBit 61) : Int) (b2n (b.testBit 62) : Int) (b2n (b.testBit 63) : Int)
      ((2 ^ 62 : Nat) : Int) ((2 ^ 65 : Nat) : Int) ((2 ^ 128 : Nat) : Int)
    · simpa using hrows
    · apply hdigFull
    · apply h128
  have htotNat :
      booth4RowsSum a b 31 +
      (2 * b2n (b.testBit 63) + b2n (b.testBit 62) + b2n (b.testBit 61)) * a * 2 ^ 62 +
      (1 + signExtRemSum b 31 + 2 ^ 62) * 2 ^ 65 = a * b + 2 ^ 128 :=
    Int.ofNat.inj htotInt
  rw [htotNat, Nat.add_mod_right]
  have hab : a * b < 2 ^ 128 := by
    have h1 : a * b < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul_of_lt_of_lt ha hb
    rw [← Nat.pow_add] at h1
    apply h1
  apply Nat.mod_eq_of_lt hab

theorem depthOptMul64_bv_eq (a b : BitVec 64) :
    BitVec.ofNat 128 (depthOptMul64 a.toNat b.toNat) = a.zeroExtend 128 * b.zeroExtend 128 := by
  rw [depthOptMul64_eq a.toNat b.toNat a.isLt b.isLt]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat]

/-- **Fused 1-GP 2-Column Block Sum (`fuse1_blk`, CPA v7):**
    Computes the upper bit `s_1` of a 2-column block `[(a0, b0), (a1)]` given incoming `(G, P, cin)`
    in 1 single 6-LUT! -/
def fuse1Blk2Mask : Nat :=
  lutMaskOf 6 (fun idx =>
    let a0 := idx.testBit 0; let b0 := idx.testBit 1; let a1 := idx.testBit 2
    let cin := idx.testBit 3; let p := idx.testBit 4; let g := idx.testBit 5
    let c0 := g || (p && cin)
    a1 ^^ ((a0 && b0) || ((a0 ^^ b0) && c0)))

theorem fuse1Blk2_lut6_sound {env : NetEnv} {c : Cell} {a0 b0 a1 cin p g s1 : Bit}
    (hcv : cellValid env c)
    (hsp : c.spec = .lut 6 fuse1Blk2Mask [a0, b0, a1, cin, p, g] [s1]) (t : Nat) :
    let sum2 := (b2n (evalBitAt (env t) a0) + b2n (evalBitAt (env t) b0)) +
                2 * b2n (evalBitAt (env t) a1) +
                b2n (gpCarry (evalBitAt (env t) g, evalBitAt (env t) p) (evalBitAt (env t) cin))
    evalBitAt (env t) s1 = sum2.testBit 1 := by
  rw [lut_eval_bit_mask hcv hsp (by simp) t, evalBitsNatAt_6]
  simp only [testBit_idx6_0, testBit_idx6_1, testBit_idx6_2,
             testBit_idx6_3, testBit_idx6_4, testBit_idx6_5, gpCarry]
  cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) b0 <;> cases evalBitAt (env t) a1 <;>
    cases evalBitAt (env t) cin <;> cases evalBitAt (env t) p <;> cases evalBitAt (env t) g <;>
    decide

/-! ## Section 6: Cross-Architecture Equivalence, Graphiti `≃_sync` Bridges & Concrete Kernel Proof -/

/-! ### 6.1 End-to-End Word-Level Equivalence Across All Three 64×64 Architectures -/

/-- **Master Cross-Architecture Arithmetic Equivalence (`all_three_mul64_equiv`):**
    For ALL 64-bit unsigned operands `a, b < 2^64`, the Final Size Champion (`sizeOptMul64`,
    3,091 LUT-6s, 123 levels), the Final Depth Champion (`depthOptMul64`, 4,533 LUT-6s, 10 levels),
    and the Phase-1 Lifted Baseline (`radix8BoothMul64`, `design/multiplier_base.json`) are
    provably equal to one another and to `a * b`! -/
theorem all_three_mul64_equiv (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    sizeOptMul64 a b = radix8BoothMul64 a b ∧
    depthOptMul64 a b = radix8BoothMul64 a b ∧
    sizeOptMul64 a b = depthOptMul64 a b := by
  have hBase := (radix8_booth_mul_eq a b ha hb).2
  have hSize := sizeOptMul64_eq a b ha hb
  have hDepth := depthOptMul64_eq a b ha hb
  refine ⟨by rw [hSize, hBase], by rw [hDepth, hBase], by rw [hSize, hDepth]⟩

/-- **BitVec-Level Cross-Architecture Equivalence (`all_three_mul64_bv_equiv`).** -/
theorem all_three_mul64_bv_equiv (a b : BitVec 64) :
    BitVec.ofNat 128 (sizeOptMul64 a.toNat b.toNat) =
      BitVec.ofNat 128 (radix8BoothMul64 a.toNat b.toNat) ∧
    BitVec.ofNat 128 (depthOptMul64 a.toNat b.toNat) =
      BitVec.ofNat 128 (radix8BoothMul64 a.toNat b.toNat) ∧
    BitVec.ofNat 128 (sizeOptMul64 a.toNat b.toNat) =
      a.zeroExtend 128 * b.zeroExtend 128 ∧
    BitVec.ofNat 128 (depthOptMul64 a.toNat b.toNat) =
      a.zeroExtend 128 * b.zeroExtend 128 := by
  have hEq := all_three_mul64_equiv a.toNat b.toNat a.isLt b.isLt
  refine ⟨by rw [hEq.1], by rw [hEq.2.1], sizeOptMul64_bv_eq a b, depthOptMul64_bv_eq a b⟩

/-! ### 6.2 Parametric Graphiti `≃_sync` Bridges for 64×64 Multipliers -/

/-- Flattened LSB-first bit list across a port list (unifies single-bit ports `a[0]..a[63]`
    and bus ports `a[63:0]`). -/
@[simp] def portFlatBits (ps : List Port) : List Bit :=
  ps.flatMap Port.bits

/-- 64×64 unsigned multiplier specification on bit lists `(aBits, bBits, outBits)`. -/
def mul64Spec (env : NetEnv) (t : Nat) (aBits bBits outBits : List Bit) : Prop :=
  evalBitsW env t 128 outBits =
    (evalBitsW env t 64 aBits).zeroExtend 128 * (evalBitsW env t 64 bBits).zeroExtend 128

private theorem evalBitsNatAt_append (st : Nat → Bool) (bs1 bs2 : List Bit) :
    evalBitsNatAt st (bs1 ++ bs2) = evalBitsNatAt st bs1 + 2 ^ bs1.length * evalBitsNatAt st bs2 := by
  induction bs1 with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [List.cons_append, evalBitsNatAt, List.length_cons, Nat.pow_succ, ih]
    grind

private theorem evalBitsW_eq_iff_evalBitsNatAt_eq {env1 env2 : NetEnv} {t : Nat}
    {bs1 bs2 : List Bit} (hlen : bs1.length = bs2.length) :
    evalBitsW env1 t bs1.length bs1 = evalBitsW env2 t bs1.length bs2 ↔
      evalBitsNatAt (env1 t) bs1 = evalBitsNatAt (env2 t) bs2 := by
  rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
  simp only [evalBitsWAt]
  have hlt1 : evalBitsNatAt (env1 t) bs1 < 2 ^ bs1.length := evalBitsNatAt_lt (env1 t) bs1
  have hlt2 : evalBitsNatAt (env2 t) bs2 < 2 ^ bs1.length := by
    rw [hlen]; apply evalBitsNatAt_lt (env2 t) bs2
  constructor
  · intro h
    have htn := congrArg BitVec.toNat h
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at htn
    apply htn
  · intro h
    rw [h]

private theorem nat_append_eq_iff {k x1 y1 x2 y2 : Nat}
    (hx1 : x1 < 2 ^ k) (hx2 : x2 < 2 ^ k) :
    x1 + 2 ^ k * y1 = x2 + 2 ^ k * y2 ↔ x1 = x2 ∧ y1 = y2 := by
  constructor
  · intro heq
    have hpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hm1 : (x1 + 2 ^ k * y1) % 2 ^ k = x1 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx1]
    have hm2 : (x2 + 2 ^ k * y2) % 2 ^ k = x2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx2]
    have hx : x1 = x2 := by rw [← hm1, heq, hm2]
    have hy : y1 = y2 := by
      have hmul : 2 ^ k * y1 = 2 ^ k * y2 := by omega
      apply Nat.eq_of_mul_eq_mul_left hpos hmul
    refine ⟨hx, hy⟩
  · intro ⟨hx, hy⟩
    rw [hx, hy]

private theorem portFlatBits_len_eq :
    ∀ (ps1 ps2 : List Port),
      (ps1.map fun p => (p.name, p.bits.length)) = (ps2.map fun p => (p.name, p.bits.length)) →
      (portFlatBits ps1).length = (portFlatBits ps2).length
  | [], [], _ => rfl
  | p1 :: ps1, p2 :: ps2, h => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    have htl := portFlatBits_len_eq ps1 ps2 h.2
    simp only [portFlatBits, List.flatMap_cons, List.length_append] at htl ⊢
    rw [h.1.2, htl]
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

private theorem evalBitsNatAt_portFlatBits_iff_forall2 :
    ∀ (ps1 ps2 : List Port) (env1 env2 : NetEnv),
      (ps1.map fun p => (p.name, p.bits.length)) = (ps2.map fun p => (p.name, p.bits.length)) →
      ((∀ t, evalBitsNatAt (env1 t) (portFlatBits ps1) = evalBitsNatAt (env2 t) (portFlatBits ps2)) ↔
        List.Forall₂
          (fun p1 p2 => ∀ t, evalBitsW env1 t p1.bits.length p1.bits =
                             evalBitsW env2 t p1.bits.length p2.bits)
          ps1 ps2)
  | [], [], _, _, _ => by
    constructor
    · intro _; constructor
    · intro _ _; rfl
  | p1 :: ps1, p2 :: ps2, env1, env2, hsig => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsig
    rcases hsig with ⟨⟨_, hlen⟩, htl⟩
    have ih := evalBitsNatAt_portFlatBits_iff_forall2 ps1 ps2 env1 env2 htl
    constructor
    · intro hall
      constructor
      · intro t
        rw [evalBitsW_eq_iff_evalBitsNatAt_eq hlen]
        have ht := hall t
        simp only [portFlatBits, List.flatMap_cons] at ht
        rw [evalBitsNatAt_append, evalBitsNatAt_append, ← hlen] at ht
        have hlt1 := evalBitsNatAt_lt (env1 t) p1.bits
        have hlt2 : evalBitsNatAt (env2 t) p2.bits < 2 ^ p1.bits.length := by
          rw [hlen]; apply evalBitsNatAt_lt (env2 t) p2.bits
        apply ((nat_append_eq_iff hlt1 hlt2).mp ht).1
      · apply ih.mp
        intro t
        have ht := hall t
        simp only [portFlatBits, List.flatMap_cons] at ht
        rw [evalBitsNatAt_append, evalBitsNatAt_append, ← hlen] at ht
        have hlt1 := evalBitsNatAt_lt (env1 t) p1.bits
        have hlt2 : evalBitsNatAt (env2 t) p2.bits < 2 ^ p1.bits.length := by
          rw [hlen]; apply evalBitsNatAt_lt (env2 t) p2.bits
        apply ((nat_append_eq_iff hlt1 hlt2).mp ht).2
    · intro hf2 t
      cases hf2 with
      | cons hhd htlF2 =>
        simp only [portFlatBits, List.flatMap_cons]
        rw [evalBitsNatAt_append, evalBitsNatAt_append, ← hlen]
        have h1 := (evalBitsW_eq_iff_evalBitsNatAt_eq hlen).mp (hhd t)
        have h2 := ih.mpr htlF2 t
        simp only [portFlatBits] at h2
        rw [h1, h2]
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h

private theorem split64_eq_of_flat128_eq {env1 env2 : NetEnv} {t : Nat}
    {in1 in2 : List Bit}
    (hlen1 : in1.length = 128) (hlen2 : in2.length = 128)
    (heq : evalBitsNatAt (env1 t) in1 = evalBitsNatAt (env2 t) in2) :
    evalBitsW env1 t 64 (in1.take 64) = evalBitsW env2 t 64 (in2.take 64) ∧
    evalBitsW env1 t 64 (in1.drop 64) = evalBitsW env2 t 64 (in2.drop 64) := by
  have hs1 : in1.take 64 ++ in1.drop 64 = in1 := List.take_append_drop 64 in1
  have hs2 : in2.take 64 ++ in2.drop 64 = in2 := List.take_append_drop 64 in2
  have ht1 : (in1.take 64).length = 64 := by simp [hlen1]
  have ht2 : (in2.take 64).length = 64 := by simp [hlen2]
  rw [← hs1, ← hs2, evalBitsNatAt_append, evalBitsNatAt_append, ht1, ht2] at heq
  have hlt1 : evalBitsNatAt (env1 t) (in1.take 64) < 2 ^ 64 := by
    have h0 := evalBitsNatAt_lt (env1 t) (in1.take 64)
    rw [ht1] at h0; apply h0
  have hlt2 : evalBitsNatAt (env2 t) (in2.take 64) < 2 ^ 64 := by
    have h0 := evalBitsNatAt_lt (env2 t) (in2.take 64)
    rw [ht2] at h0; apply h0
  have hpair := (nat_append_eq_iff hlt1 hlt2).mp heq
  constructor
  · simp only [evalBitsW_eq_evalBitsWAt, evalBitsWAt, hpair.1]
  · simp only [evalBitsW_eq_evalBitsWAt, evalBitsWAt, hpair.2]

/-- **Generic Graphiti `≃_sync` Bridge Theorem for 64×64 Multipliers (`mul64_syncEquiv_of_valid_spec`).** -/
theorem mul64_syncEquiv_of_valid_spec (m₁ m₂ : YosysModule)
    (hIface : m₁.sameInterface m₂ = true)
    (hInLen : (portFlatBits m₁.inputPorts).length = 128)
    (hOutLen : (portFlatBits m₁.outputPorts).length = 128)
    (hTot₁ : ∀ env₂, m₂.valid env₂ →
      ∃ env₁, m₁.valid env₁ ∧
        List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                                        evalBitsW env₂ t p₁.bits.length p₂.bits)
          m₁.inputPorts m₂.inputPorts)
    (hTot₂ : ∀ env₁, m₁.valid env₁ →
      ∃ env₂, m₂.valid env₂ ∧
        List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                                        evalBitsW env₂ t p₁.bits.length p₂.bits)
          m₁.inputPorts m₂.inputPorts)
    (hSpec₁ : ∀ env, m₁.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₁.inputPorts).take 64)
        ((portFlatBits m₁.inputPorts).drop 64)
        (portFlatBits m₁.outputPorts))
    (hSpec₂ : ∀ env, m₂.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₂.inputPorts).take 64)
        ((portFlatBits m₂.inputPorts).drop 64)
        (portFlatBits m₂.outputPorts)) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hIfaceSym : m₂.sameInterface m₁ = true := sameInterface_symm hIface
  have hSig : (m₁.inputPorts.map fun p => (p.name, p.bits.length)) =
              (m₂.inputPorts.map fun p => (p.name, p.bits.length)) ∧
              (m₁.outputPorts.map fun p => (p.name, p.bits.length)) =
              (m₂.outputPorts.map fun p => (p.name, p.bits.length)) := by
    simpa [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] using hIface
  have hInLen2 : (portFlatBits m₂.inputPorts).length = 128 := by
    rw [← portFlatBits_len_eq m₁.inputPorts m₂.inputPorts hSig.1, hInLen]
  have hOutLen2 : (portFlatBits m₂.outputPorts).length = 128 := by
    rw [← portFlatBits_len_eq m₁.outputPorts m₂.outputPorts hSig.2, hOutLen]
  constructor
  · apply toStreamModule_syncRefines m₁ m₂ hIface
    intro env₁ hv₁
    rcases hTot₂ env₁ hv₁ with ⟨env₂, hv₂, hInF2⟩
    refine ⟨env₂, hv₂, hInF2, ?_⟩
    apply (evalBitsNatAt_portFlatBits_iff_forall2 m₁.outputPorts m₂.outputPorts env₁ env₂ hSig.2).mp
    intro t
    have hInNat := (evalBitsNatAt_portFlatBits_iff_forall2 m₁.inputPorts m₂.inputPorts env₁ env₂ hSig.1).mpr hInF2 t
    have hAB := split64_eq_of_flat128_eq hInLen hInLen2 hInNat
    have hOutBV : evalBitsW env₁ t 128 (portFlatBits m₁.outputPorts) =
        evalBitsW env₂ t 128 (portFlatBits m₂.outputPorts) := by
      rw [hSpec₁ env₁ hv₁ t, hSpec₂ env₂ hv₂ t, hAB.1, hAB.2]
    have hOutBV' : evalBitsW env₁ t (portFlatBits m₁.outputPorts).length (portFlatBits m₁.outputPorts) =
        evalBitsW env₂ t (portFlatBits m₁.outputPorts).length (portFlatBits m₂.outputPorts) := by
      rw [hOutLen]; apply hOutBV
    apply (evalBitsW_eq_iff_evalBitsNatAt_eq (by omega)).mp hOutBV'
  · apply toStreamModule_syncRefines m₂ m₁ hIfaceSym
    intro env₂ hv₂
    rcases hTot₁ env₂ hv₂ with ⟨env₁, hv₁, hInF2⟩
    have hInF2Sym : List.Forall₂
        (fun p₂ p₁ => ∀ t, evalBitsW env₂ t p₂.bits.length p₂.bits =
                           evalBitsW env₁ t p₂.bits.length p₁.bits)
        m₂.inputPorts m₁.inputPorts := by
      apply (evalBitsNatAt_portFlatBits_iff_forall2 m₂.inputPorts m₁.inputPorts env₂ env₁ hSig.1.symm).mp
      intro t
      symm
      apply (evalBitsNatAt_portFlatBits_iff_forall2 m₁.inputPorts m₂.inputPorts env₁ env₂ hSig.1).mpr hInF2 t
    refine ⟨env₁, hv₁, hInF2Sym, ?_⟩
    apply (evalBitsNatAt_portFlatBits_iff_forall2 m₂.outputPorts m₁.outputPorts env₂ env₁ hSig.2.symm).mp
    intro t
    have hInNat := (evalBitsNatAt_portFlatBits_iff_forall2 m₁.inputPorts m₂.inputPorts env₁ env₂ hSig.1).mpr hInF2 t
    have hAB := split64_eq_of_flat128_eq hInLen hInLen2 hInNat
    have hOutBV : evalBitsW env₂ t 128 (portFlatBits m₂.outputPorts) =
        evalBitsW env₁ t 128 (portFlatBits m₁.outputPorts) := by
      rw [hSpec₁ env₁ hv₁ t, hSpec₂ env₂ hv₂ t, hAB.1, hAB.2]
    have hOutBV' : evalBitsW env₂ t (portFlatBits m₂.outputPorts).length (portFlatBits m₂.outputPorts) =
        evalBitsW env₁ t (portFlatBits m₂.outputPorts).length (portFlatBits m₁.outputPorts) := by
      rw [hOutLen2]; apply hOutBV
    apply (evalBitsW_eq_iff_evalBitsNatAt_eq (by omega)).mp hOutBV'

/-- **CombLogicOpt DAG Bridge (`mul64_combDag_syncEquiv_of_valid_spec`).** -/
theorem mul64_combDag_syncEquiv_of_valid_spec {d₁ d₂ : Nat} {m₁ m₂ : YosysModule}
    {topo₁ topo₂ : List Nat}
    (hPorts : m₁.ports = m₂.ports)
    (hDag₁ : CombLogicOpt.checkCombDag d₁ m₁ topo₁ = true)
    (hDag₂ : CombLogicOpt.checkCombDag d₂ m₂ topo₂ = true)
    (hInLen : (portFlatBits m₁.inputPorts).length = 128)
    (hOutLen : (portFlatBits m₁.outputPorts).length = 128)
    (hSpec₁ : ∀ env, m₁.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₁.inputPorts).take 64)
        ((portFlatBits m₁.inputPorts).drop 64)
        (portFlatBits m₁.outputPorts))
    (hSpec₂ : ∀ env, m₂.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₂.inputPorts).take 64)
        ((portFlatBits m₂.inputPorts).drop 64)
        (portFlatBits m₂.outputPorts)) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  have hIface : m₁.sameInterface m₂ = true := by
    unfold YosysModule.sameInterface; simp [hPorts]
  have hInP : m₁.inputPorts = m₂.inputPorts := by simp [YosysModule.inputPorts, hPorts]
  apply mul64_syncEquiv_of_valid_spec m₁ m₂ hIface hInLen hOutLen _ _ hSpec₁ hSpec₂
  · intro env₂ _
    have ⟨hv₁, hIn₁⟩ := checkCombDag_eval_valid hDag₁ env₂
    refine ⟨_, hv₁, ?_⟩
    rw [← hInP]
    apply List.forall₂_same.mpr
    intro p hp t
    apply hIn₁ p hp t
  · intro env₁ _
    have ⟨hv₂, hIn₂⟩ := checkCombDag_eval_valid hDag₂ env₁
    refine ⟨_, hv₂, ?_⟩
    rw [← hInP]
    apply List.forall₂_same.mpr
    intro p hp t
    symm
    apply hIn₂ p (by rw [← hInP]; apply hp) t

/-- **VerifiedLutOpt DAG Bridge (`mul64_combDagOrder_syncEquiv_of_valid_spec`).** -/
theorem mul64_combDagOrder_syncEquiv_of_valid_spec (m₁ m₂ : YosysModule)
    (ord₁ ord₂ : List Nat)
    (hIface : m₁.sameInterface m₂ = true)
    (hInEq : m₁.inputPorts = m₂.inputPorts)
    (hDag₁ : VerifiedLutOpt.checkCombDagOrder m₁ ord₁ = true)
    (hDag₂ : VerifiedLutOpt.checkCombDagOrder m₂ ord₂ = true)
    (hInLen : (portFlatBits m₁.inputPorts).length = 128)
    (hOutLen : (portFlatBits m₁.outputPorts).length = 128)
    (hSpec₁ : ∀ env, m₁.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₁.inputPorts).take 64)
        ((portFlatBits m₁.inputPorts).drop 64)
        (portFlatBits m₁.outputPorts))
    (hSpec₂ : ∀ env, m₂.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits m₂.inputPorts).take 64)
        ((portFlatBits m₂.inputPorts).drop 64)
        (portFlatBits m₂.outputPorts)) :
    m₁.toStreamModule ≃_sync m₂.toStreamModule := by
  apply mul64_syncEquiv_of_valid_spec m₁ m₂ hIface hInLen hOutLen _ _ hSpec₁ hSpec₂
  · intro env₂ _
    rcases evalCombDagOrder_valid_bits m₁ ord₁ hDag₁ env₂ with ⟨env₁, hv₁, hIn₁⟩
    refine ⟨env₁, hv₁, ?_⟩
    rw [← hInEq]
    apply List.forall₂_same.mpr
    intro p hp t
    rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
    apply evalBitsWAt_congr
    intro b hb
    apply hIn₁ p hp b hb t
  · intro env₁ _
    rcases evalCombDagOrder_valid_bits m₂ ord₂ hDag₂ env₁ with ⟨env₂, hv₂, hIn₂⟩
    refine ⟨env₂, hv₂, ?_⟩
    rw [← hInEq]
    apply List.forall₂_same.mpr
    intro p hp t
    rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
    apply evalBitsWAt_congr
    intro b hb
    symm
    apply hIn₂ p (by rw [← hInEq]; apply hp) b hb t

/-- **End-to-End 3-Phase Certified Pipeline Bridge (`mul64_three_phase_bridge`):**
    Composes Phase 1 LRAT lifting (`mRaw → mLifted`), Phase 2 algebraic 64×64 spec equivalence
    (`mArch ≃_sync mLifted`), and Phase 3 LRAT lowering (`mArch → mFinal`) into unconditional
    `mFinal.toStreamModule ≃_sync mRaw.toStreamModule`. -/
theorem mul64_three_phase_bridge
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratChecker.LratEquivCert)
    (ordLifted ordArch : List Nat)
    (hLift : LratChecker.checkLratEquiv mRaw mLifted certLift = true)
    (hLower : LratChecker.checkLratEquiv mArch mFinal certLower = true)
    (hIface : mArch.sameInterface mLifted = true)
    (hInEq : mArch.inputPorts = mLifted.inputPorts)
    (hDagArch : VerifiedLutOpt.checkCombDagOrder mArch ordArch = true)
    (hDagLifted : VerifiedLutOpt.checkCombDagOrder mLifted ordLifted = true)
    (hInLen : (portFlatBits mArch.inputPorts).length = 128)
    (hOutLen : (portFlatBits mArch.outputPorts).length = 128)
    (hSpecArch : ∀ env, mArch.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits mArch.inputPorts).take 64)
        ((portFlatBits mArch.inputPorts).drop 64)
        (portFlatBits mArch.outputPorts))
    (hSpecLifted : ∀ env, mLifted.valid env → ∀ t,
      mul64Spec env t
        ((portFlatBits mLifted.inputPorts).take 64)
        ((portFlatBits mLifted.inputPorts).drop 64)
        (portFlatBits mLifted.outputPorts)) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule := by
  have hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule :=
    mul64_combDagOrder_syncEquiv_of_valid_spec mArch mLifted ordArch ordLifted
      hIface hInEq hDagArch hDagLifted hInLen hOutLen hSpecArch hSpecLifted
  apply three_phase_lift_opt_lower_syncEquiv mRaw mLifted mArch mFinal certLift certLower
    hLift hArch hLower

/-! ### 6.3 Concrete Kernel-Checked `YosysModule` `≃_sync` Instantiation (3×3 Native 6-LUT vs Gate Array) -/

/-- Shared 6-input, 6-output single-bit port interface for the concrete 3×3 multiplier pair. -/
def mul3x3Ports : List Port :=
  [ { name := "a0", direction := .input,  bits := [.net 1] },
    { name := "a1", direction := .input,  bits := [.net 2] },
    { name := "a2", direction := .input,  bits := [.net 3] },
    { name := "b0", direction := .input,  bits := [.net 4] },
    { name := "b1", direction := .input,  bits := [.net 5] },
    { name := "b2", direction := .input,  bits := [.net 6] },
    { name := "f0", direction := .output, bits := [.net 10] },
    { name := "f1", direction := .output, bits := [.net 11] },
    { name := "f2", direction := .output, bits := [.net 12] },
    { name := "f3", direction := .output, bits := [.net 13] },
    { name := "f4", direction := .output, bits := [.net 14] },
    { name := "f5", direction := .output, bits := [.net 15] } ]

/-- Native 6-LUT truth-table mask for output bit `bit` of a 3×3 unsigned multiplier. -/
def mul3x3LutMask (bit : Nat) : Nat :=
  lutMaskOf 6 (fun idx => ((idx % 8) * (idx / 8)).testBit bit)

/-- Concrete depth-1 native 6-LUT `YosysModule` (6 native `$lut` cells, `WIDTH = 6`). -/
def mul3x3LutMod : YosysModule :=
  { name := "mul3x3_lut6"
    ports := mul3x3Ports
    cells :=
      [ { name := "lut_f0", spec := .lut 6 (mul3x3LutMask 0) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 10] },
        { name := "lut_f1", spec := .lut 6 (mul3x3LutMask 1) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 11] },
        { name := "lut_f2", spec := .lut 6 (mul3x3LutMask 2) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 12] },
        { name := "lut_f3", spec := .lut 6 (mul3x3LutMask 3) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 13] },
        { name := "lut_f4", spec := .lut 6 (mul3x3LutMask 4) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 14] },
        { name := "lut_f5", spec := .lut 6 (mul3x3LutMask 5) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 15] } ] }

/-- Concrete gate-level array 3×3 multiplier `YosysModule` (30 `$and`/`$xor`/`$or` gates). -/
def mul3x3GateMod : YosysModule :=
  { name := "mul3x3_gate"
    ports := mul3x3Ports
    cells :=
      [ -- 9 partial product AND gates
        CombLogicOpt.mkAnd1 "p00" (.net 1) (.net 4) (.net 10),
        CombLogicOpt.mkAnd1 "p10" (.net 2) (.net 4) (.net 20),
        CombLogicOpt.mkAnd1 "p20" (.net 3) (.net 4) (.net 21),
        CombLogicOpt.mkAnd1 "p01" (.net 1) (.net 5) (.net 22),
        CombLogicOpt.mkAnd1 "p11" (.net 2) (.net 5) (.net 23),
        CombLogicOpt.mkAnd1 "p21" (.net 3) (.net 5) (.net 24),
        CombLogicOpt.mkAnd1 "p02" (.net 1) (.net 6) (.net 25),
        CombLogicOpt.mkAnd1 "p12" (.net 2) (.net 6) (.net 26),
        CombLogicOpt.mkAnd1 "p22" (.net 3) (.net 6) (.net 27),
        -- Row 0 + Row 1: col 1 HA, col 2 FA, col 3 HA
        CombLogicOpt.mkXor1 "f1_xor" (.net 20) (.net 22) (.net 11),
        CombLogicOpt.mkAnd1 "c1_and" (.net 20) (.net 22) (.net 28),
        CombLogicOpt.mkXor1 "t2a"    (.net 21) (.net 23) (.net 29),
        CombLogicOpt.mkXor1 "s2a"    (.net 29) (.net 28) (.net 30),
        CombLogicOpt.mkAnd1 "g2a"    (.net 21) (.net 23) (.net 31),
        CombLogicOpt.mkAnd1 "g2b"    (.net 29) (.net 28) (.net 32),
        CombLogicOpt.mkOr1  "c2a"    (.net 31) (.net 32) (.net 33),
        CombLogicOpt.mkXor1 "s3a"    (.net 24) (.net 33) (.net 34),
        CombLogicOpt.mkAnd1 "c3a"    (.net 24) (.net 33) (.net 35),
        -- Plus Row 2: col 2 HA, col 3 FA, col 4 FA
        CombLogicOpt.mkXor1 "f2_xor" (.net 30) (.net 25) (.net 12),
        CombLogicOpt.mkAnd1 "c2b"    (.net 30) (.net 25) (.net 36),
        CombLogicOpt.mkXor1 "t3b"    (.net 34) (.net 26) (.net 37),
        CombLogicOpt.mkXor1 "f3_xor" (.net 37) (.net 36) (.net 13),
        CombLogicOpt.mkAnd1 "g3a"    (.net 34) (.net 26) (.net 38),
        CombLogicOpt.mkAnd1 "g3b"    (.net 37) (.net 36) (.net 39),
        CombLogicOpt.mkOr1  "c3b"    (.net 38) (.net 39) (.net 40),
        CombLogicOpt.mkXor1 "t4_xor" (.net 35) (.net 27) (.net 41),
        CombLogicOpt.mkXor1 "f4_xor" (.net 41) (.net 40) (.net 14),
        CombLogicOpt.mkAnd1 "g4a"    (.net 35) (.net 27) (.net 42),
        CombLogicOpt.mkAnd1 "g4b"    (.net 41) (.net 40) (.net 43),
        CombLogicOpt.mkOr1  "f5_or"  (.net 42) (.net 43) (.net 15) ] }

/-- **Live Kernel-Checked `YosysModule` `≃_sync` Equivalence (`mul3x3_lut_gate_syncEquiv`):**
    Proves directly in the Lean 4 kernel that the 6-cell depth-1 native 6-LUT multiplier
    `mul3x3LutMod` and the 30-cell gate-level array multiplier `mul3x3GateMod` are unconditionally
    `≃_sync` (`mul3x3LutMod.toStreamModule ≃_sync mul3x3GateMod.toStreamModule`). -/
theorem mul3x3_lut_gate_syncEquiv :
    mul3x3LutMod.toStreamModule ≃_sync mul3x3GateMod.toStreamModule := by
  apply CombLogicOpt.combDag_syncEquiv_exhaustive
    (d₁ := 6) (d₂ := 6) (topo₁ := [0, 1, 2, 3, 4, 5]) (topo₂ := List.range 30)
  · rfl
  · decide
  · decide
  · decide

private theorem nat_eq_bits6 (n : Nat) (hn : n < 64) :
    n = b2n (n.testBit 0) + 2 * (b2n (n.testBit 1) + 2 * (b2n (n.testBit 2) +
        2 * (b2n (n.testBit 3) + 2 * (b2n (n.testBit 4) + 2 * (b2n (n.testBit 5) + 0))))) := by
  have h : ∀ k < 64,
      k = b2n (k.testBit 0) + 2 * (b2n (k.testBit 1) + 2 * (b2n (k.testBit 2) +
          2 * (b2n (k.testBit 3) + 2 * (b2n (k.testBit 4) + 2 * (b2n (k.testBit 5) + 0))))) := by
    decide
  apply h n hn

/-- **Direct Native `$lut` Semantics Closure (`mul3x3LutMod_valid_spec`):**
    Connects `YosysModule.valid` of `mul3x3LutMod` directly via `lut_eval_bit_mask` to
    `BitVec` 3×3 unsigned multiplication! -/
theorem mul3x3LutMod_valid_spec (env : NetEnv) (hv : mul3x3LutMod.valid env) (t : Nat) :
    evalBitsW env t 6 [.net 10, .net 11, .net 12, .net 13, .net 14, .net 15] =
      (evalBitsW env t 3 [.net 1, .net 2, .net 3]).zeroExtend 6 *
      (evalBitsW env t 3 [.net 4, .net 5, .net 6]).zeroExtend 6 := by
  have hc := hv.2
  have hc0 : cellValid env { name := "lut_f0", spec := .lut 6 (mul3x3LutMask 0) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 10] } :=
    hc _ (by simp [mul3x3LutMod])
  have hc1 : cellValid env { name := "lut_f1", spec := .lut 6 (mul3x3LutMask 1) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 11] } :=
    hc _ (by simp [mul3x3LutMod])
  have hc2 : cellValid env { name := "lut_f2", spec := .lut 6 (mul3x3LutMask 2) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 12] } :=
    hc _ (by simp [mul3x3LutMod])
  have hc3 : cellValid env { name := "lut_f3", spec := .lut 6 (mul3x3LutMask 3) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 13] } :=
    hc _ (by simp [mul3x3LutMod])
  have hc4 : cellValid env { name := "lut_f4", spec := .lut 6 (mul3x3LutMask 4) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 14] } :=
    hc _ (by simp [mul3x3LutMod])
  have hc5 : cellValid env { name := "lut_f5", spec := .lut 6 (mul3x3LutMask 5) [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6] [.net 15] } :=
    hc _ (by simp [mul3x3LutMod])
  have hb0 := lut_eval_bit_mask hc0 rfl (by simp) t
  have hb1 := lut_eval_bit_mask hc1 rfl (by simp) t
  have hb2 := lut_eval_bit_mask hc2 rfl (by simp) t
  have hb3 := lut_eval_bit_mask hc3 rfl (by simp) t
  have hb4 := lut_eval_bit_mask hc4 rfl (by simp) t
  have hb5 := lut_eval_bit_mask hc5 rfl (by simp) t
  set inBits : List Bit := [.net 1, .net 2, .net 3, .net 4, .net 5, .net 6]
  set aBits  : List Bit := [.net 1, .net 2, .net 3]
  set bBits  : List Bit := [.net 4, .net 5, .net 6]
  have hsplit : evalBitsNatAt (env t) inBits =
      evalBitsNatAt (env t) aBits + 8 * evalBitsNatAt (env t) bBits := by
    have h := evalBitsNatAt_append (env t) aBits bBits
    simpa [inBits, aBits, bBits] using h
  have haLt : evalBitsNatAt (env t) aBits < 8 := by
    have h := evalBitsNatAt_lt (env t) aBits; simpa [aBits] using h
  have hbLt : evalBitsNatAt (env t) bBits < 8 := by
    have h := evalBitsNatAt_lt (env t) bBits; simpa [bBits] using h
  have hmod : evalBitsNatAt (env t) inBits % 8 = evalBitsNatAt (env t) aBits := by
    rw [hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt haLt]
  have hdiv : evalBitsNatAt (env t) inBits / 8 = evalBitsNatAt (env t) bBits := by
    rw [hsplit, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt haLt, Nat.zero_add]
  have hprodLt : evalBitsNatAt (env t) aBits * evalBitsNatAt (env t) bBits < 64 := by
    have h1 := Nat.mul_lt_mul_of_lt_of_lt haLt hbLt; omega
  have hOutNat : evalBitsNatAt (env t) [.net 10, .net 11, .net 12, .net 13, .net 14, .net 15] =
      evalBitsNatAt (env t) aBits * evalBitsNatAt (env t) bBits := by
    dsimp only [evalBitsNatAt]
    rw [hb0, hb1, hb2, hb3, hb4, hb5]
    change (if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 0 then 1 else 0) +
      2 * ((if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 1 then 1 else 0) +
      2 * ((if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 2 then 1 else 0) +
      2 * ((if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 3 then 1 else 0) +
      2 * ((if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 4 then 1 else 0) +
      2 * ((if ((evalBitsNatAt (env t) inBits % 8) * (evalBitsNatAt (env t) inBits / 8)).testBit 5 then 1 else 0) +
      2 * 0))))) = _
    rw [hmod, hdiv]
    have hbits := nat_eq_bits6 (evalBitsNatAt (env t) aBits * evalBitsNatAt (env t) bBits) hprodLt
    simp only [b2n] at hbits
    omega
  rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
  apply BitVec.eq_of_toNat_eq
  simp only [evalBitsWAt, hOutNat]
  simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt,
        Nat.mod_eq_of_lt (show evalBitsNatAt (env t) aBits < 64 by omega),
        Nat.mod_eq_of_lt (show evalBitsNatAt (env t) bBits < 64 by omega),
        Nat.mod_eq_of_lt hprodLt]

/-! ## Axiom Verification (`#print axioms` on EVERY main public theorem) -/

-- Section 1: Native `$lut` semantics
#print axioms lut_eval_bit
#print axioms lut_eval_bit_of_len
#print axioms lutMaskOf_testBit
#print axioms lut_eval_bit_mask

-- Section 2: Intrinsic information-theoretic lower bounds
#print axioms gpc_lut6_efficiency_lb
#print axioms gpc_lut6_equality_iff
#print axioms gpc_lut6_optimal_weights_classify
#print axioms lut6_depth_lb_128
#print axioms lut6_depth_ge_3_of_support_128
#print axioms sharedY_karatsuba_4state_obstruction
#print axioms gpc_ideal_depth_lb

-- Section 3: Phase-1 lifted Radix-8 Booth baseline
#print axioms booth8Digit_bounds
#print axioms booth8Digit_top_nonneg
#print axioms radix8_booth_mul_eq

-- Section 4: Final Size Champion (`SKarat-Fused 64 -> 32 -> 16`, 3,091 LUT-6s, 123 levels)
#print axioms nat_add_bit_and_carry
#print axioms nat_sub_bit_and_borrow
#print axioms or_carry_recovery
#print axioms or_borrow_recovery
#print axioms orAdd5_lut_sound
#print axioms condAdd6_lut_sound
#print axioms condAddSub6_lut_sound
#print axioms incStride4_sound
#print axioms incStride4_lut6_sound
#print axioms cmp_lt_chunk_step
#print axioms cmpLt3_lut6_sound
#print axioms cmpLt2Step_lut5_sound
#print axioms cmpLt1Step_lut3_sound
#print axioms absDiff6_lut_sound
#print axioms mulShiftCondAddStep_hi_lt
#print axioms mulBaseShiftCondAdd_eq
#print axioms mulBase_S1_top_inline
#print axioms skarat_all7_fusions_sound
#print axioms skaratFk5_lut_sound
#print axioms skaratT2k6_lut_sound
#print axioms skaratStep_eq
#print axioms sizeOptMul32_eq
#print axioms sizeOptMul64_eq
#print axioms sizeOptMul64_bv_eq

-- Section 5: Final Depth Champion (`Depth-10 2-Bit Fused-Top Booth + GPC + CPA v7`, 4,533 LUT-6s, 10 levels)
#print axioms booth4Digit_bounds
#print axioms booth4DigitSum_eq
#print axioms booth4Row_signed_eq
#print axioms booth4Sneg_lt
#print axioms booth4Pp5_lut_sound
#print axioms fusedTopV_le
#print axioms fusedTopV_lut6_sound
#print axioms fusedTopV31_lut5_sound
#print axioms foldCol2_sound
#print axioms foldCol2_lut6_sound
#print axioms gpc63_sound
#print axioms gpc63_lut6_sound
#print axioms gpc153_sound
#print axioms gpc153_lut6_sound
#print axioms gpc233_sound
#print axioms gpc233_lut5_sound
#print axioms gpc32_sound
#print axioms gpc32_lut3_sound
#print axioms gpc143_sound
#print axioms gpc143_lut5_sound
#print axioms gpc53_sound
#print axioms gpc53_lut5_sound
#print axioms gpc223_sound
#print axioms gpc223_lut4_sound
#print axioms bitHeapSum_append
#print axioms bitHeapSum_shift
#print axioms heapReplace_sum_eq
#print axioms heapDropHigh_mod_eq
#print axioms gpMerge_assoc
#print axioms gpCarry_merge
#print axioms gpMerge_disjoint
#print axioms gpMerge3_sound
#print axioms gpMerge2_lut_sound
#print axioms gpMerge3_lut_sound
#print axioms carrySpine2_lut3_sound
#print axioms carrySpine3_lut5_sound
#print axioms cla3_gp_sound
#print axioms cla3_gp_disjoint
#print axioms cla3_lut6_sound
#print axioms cla4_2121_gp_sound
#print axioms cla4_2121_gp_disjoint
#print axioms cla4_2121_lut6_sound
#print axioms finCsum_lut5_sound
#print axioms finalSum6_sound
#print axioms finalSum6_lut6_sound
#print axioms fuse2Csum_eq
#print axioms fuse2Csum_lut5_sound
#print axioms fuse1Blk2_lut6_sound
#print axioms depthOptMul64_eq
#print axioms depthOptMul64_bv_eq

-- Section 6: Cross-architecture equivalence, Graphiti `≃_sync` bridges & concrete kernel proof
#print axioms all_three_mul64_equiv
#print axioms all_three_mul64_bv_equiv
#print axioms mul64_syncEquiv_of_valid_spec
#print axioms mul64_combDag_syncEquiv_of_valid_spec
#print axioms mul64_combDagOrder_syncEquiv_of_valid_spec
#print axioms mul64_three_phase_bridge
#print axioms mul3x3_lut_gate_syncEquiv
#print axioms mul3x3LutMod_valid_spec

end Multiplier.IsolatedOpt
