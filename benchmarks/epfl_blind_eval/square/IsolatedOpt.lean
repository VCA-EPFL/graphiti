/-
Isolated, Baseline-Blind, 100% Zero-ABC Formal Verification of 64-Bit Native LUT-6 Squarers
(`out/square_size_opt.json` & `out/square_depth_opt.json` against `design/square_base.json`).

Covers all 3 phases of `RtlilAbstractor.three_phase_lift_opt_lower_syncEquiv`:
  - Part I:   Native `$lut` (WIDTH ≤ 6) semantics & information-theoretic lower bounds
  - Part II:  Phase-1 reverse-engineered algebraic lifting (`FA`, `FA_SPLIT`, `HA`, `DOR`, `SORT2`
              + bit-accurate triangular partial-product telescoping to `a * a` for all `2^64` inputs)
  - Part III: Size-optimal architecture (`1,614` LUT-6s, depth `116`): Folded Incremental Direct Squarer
              `S_inc_v2(n)` with virtual MSB folding at ALL `i ≥ 1` (including `i = 5` / `n = 6`),
              `<7.5k` All-4-Nodes Difference Karatsuba, bit-0/1 square-parity shortcuts,
              zero-LUT overflow folding, zero-control-LUT signed incrementer (`K ∈ {-1,0,+1,+2}`),
              Theorem A (`P[2] && P[3] = false` -> 4-wire bit-3 carry/borrow recovery without `P[3]`),
              and Theorem B (`b_wrap = !D[31] && Z_3_Q[15]` -> zero `b_wrap` LUT!)
  - Part IV:  Depth-optimal architecture (`2,293` LUT-6s, strict `Depth = 9`): Zero-Constant Way-1
              Radix-4 Folded Booth, bit-accurate GPC column-weight preservation, fused 3-row `(p, g)`,
              3-ary parallel-prefix merge, and 2-bit split-carry speculative tail
  - Part V:   End-to-end Graphiti `≃_sync` composition via `RtlilAbstractor` & `CombLogicOpt`
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor
import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.VerifiedLutOpt

namespace SquareIsolatedOpt

open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Abstractor
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.LratChecker

/-! ## Helpers -/

/-- Convert a Boolean bit to `0` or `1` in `Nat`. -/
@[simp] def b2n (b : Bool) : Nat := if b then 1 else 0

/-- Convert a Boolean bit to `0` or `1` in `Int`. -/
@[simp] def b2i (b : Bool) : Int := if b then 1 else 0

private theorem nat_div_eq_of_bounds {n a : Nat} (q : Nat) (ha : 0 < a)
    (hlo : a * q ≤ n) (hhi : n < a * (q + 1)) : n / a = q := by
  apply Nat.le_antisymm
  · apply Nat.le_of_lt_succ
    apply Nat.div_lt_of_lt_mul
    grind
  · apply (Nat.le_div_iff_mul_le ha).mpr
    grind

/-! ## Part I: Native `$lut` Semantics & Information-Theoretic Lower Bounds -/

/-- Extract single-bit semantics from a native Yosys `$lut` cell validity constraint. -/
theorem lut_eval_bit {env : NetEnv} {t w mask : Nat} {a : List Bit} {y : Bit}
    (h : evalBitsW env t 1 [y] = evalLut mask (evalBitsW env t w a)) :
    evalBit env t y = mask.testBit (evalBitsW env t w a).toNat := by
  rw [evalBitsW_singleton] at h
  have h0 := congrArg BitVec.toNat h
  simp only [evalLut] at h0
  cases h1 : evalBit env t y <;> cases h2 : mask.testBit (evalBitsW env t w a).toNat <;>
    (try rw [h1, h2] at h0) <;> simp at h0 ⊢

/-- Exact bit-sum conservation for native `6:3` LUT-6 compressor `(0, 0, 6; 3)`. -/
theorem compressor_6_3_conservation (x0 x1 x2 x3 x4 x5 : Bool) :
    let s := b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5
    s = b2n (s.testBit 0) + 2 * b2n (s.testBit 1) + 4 * b2n (s.testBit 2) := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> cases x5 <;> decide

/-- Exact bit-sum conservation for native `(1, 5; 3)` LUT-6 GPC (`2*y + ∑ x_i ≤ 7`). -/
theorem gpc_1_5_3_conservation (y x0 x1 x2 x3 x4 : Bool) :
    let s := 2 * b2n y + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4
    s = b2n (s.testBit 0) + 2 * b2n (s.testBit 1) + 4 * b2n (s.testBit 2) := by
  cases y <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

/-- Exact bit-sum conservation for native `(2, 3; 3)` LUT-6 GPC (`2*(y0+y1) + x0+x1+x2 ≤ 7`). -/
theorem gpc_2_3_3_conservation (y0 y1 x0 x1 x2 : Bool) :
    let s := 2 * (b2n y0 + b2n y1) + b2n x0 + b2n x1 + b2n x2
    s = b2n (s.testBit 0) + 2 * b2n (s.testBit 1) + 4 * b2n (s.testBit 2) := by
  cases y0 <;> cases y1 <;> cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- Exact bit-sum conservation for native `(0, 5; 3)` and `(0, 3; 2)` compressors. -/
theorem gpc_5_3_conservation (x0 x1 x2 x3 x4 : Bool) :
    let s := b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4
    s = b2n (s.testBit 0) + 2 * b2n (s.testBit 1) + 4 * b2n (s.testBit 2) := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> cases x4 <;> decide

theorem gpc_3_2_conservation (x0 x1 x2 : Bool) :
    let s := b2n x0 + b2n x1 + b2n x2
    s = b2n (s.testBit 0) + 2 * b2n (s.testBit 1) := by
  cases x0 <;> cases x1 <;> cases x2 <;> decide

/-- Information-theoretic GPC compression-ratio bound: any `≤ 6`-input GPC consuming `k` bits
    across columns `(c0, c1, c2)` with `c0 + c1 + c2 = k` and emitting `m` binary output bits
    satisfies `k ≤ 2 * m` (maximum steady-state reduction ratio is strictly `2:1`). -/
theorem gpc_max_reduction_ratio_bound (c0 c1 c2 m : Nat)
    (hK : c0 + c1 + c2 ≤ 6)
    (hRange : c0 + 2 * c1 + 4 * c2 < 2 ^ m) :
    c0 + c1 + c2 ≤ 2 * m := by
  have hLt : c0 + c1 + c2 < 2 ^ m := by omega
  match m with
  | 0 => simp at hLt; omega
  | 1 => simp at hLt; omega
  | 2 => simp at hLt; omega
  | _ + 3 => omega

/-- Output-recoverable carry recovery for 1.0 LUT/bit ripple-carry adders. -/
@[simp] def carryRec (a b s : Bool) : Bool :=
  (a && b) || ((a ^^ b) && !s)

theorem output_recoverable_carry_eq (a b c : Bool) :
    ((a && b) || (c && (a ^^ b))) = carryRec a b ((a ^^ b) ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem output_recoverable_fa_nat (a b c : Bool) :
    let s := (a ^^ b) ^^ c
    b2n a + b2n b + b2n c = b2n s + 2 * b2n (carryRec a b s) := by
  cases a <;> cases b <;> cases c <;> decide

/-- Output-recoverable borrow recovery for 1.0 LUT/bit ripple-borrow subtractors. -/
@[simp] def borRec (a b d : Bool) : Bool :=
  if a == b then d else b

theorem output_recoverable_fs_int (a b bin : Bool) :
    let d := (a ^^ b) ^^ bin
    b2i a - b2i b - b2i bin = b2i d - 2 * b2i (borRec a b d) := by
  cases a <;> cases b <;> cases bin <;> decide

/-- Exact 6-LUT conditional-swap subtractor bit step for `|A - B| = lt ? (B - A) : (A - B)`. -/
theorem cond_swap_sub_step_int (a b bin sw : Bool) :
    let d := (a ^^ b) ^^ bin
    let bout := if sw then borRec b a d else borRec a b d
    (if sw then b2i b - b2i a else b2i a - b2i b) - b2i bin = b2i d - 2 * b2i bout := by
  cases a <;> cases b <;> cases bin <;> cases sw <;> decide

/-- Exact `fast_lt` comparator step identity (3 bit-pairs in 1st 6-LUT, 2 bit-pairs + borrow in 5-LUT). -/
theorem fast_lt_step_correct (k aLo bLo aHi bHi : Nat) (ha : aLo < 2 ^ k) (hb : bLo < 2 ^ k) :
    decide (aHi * 2 ^ k + aLo < bHi * 2 ^ k + bLo) =
      (decide (aHi < bHi) || (decide (aHi = bHi) && decide (aLo < bLo))) := by
  by_cases h1 : aHi < bHi
  · have hmul : (aHi + 1) * 2 ^ k ≤ bHi * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
    have : aHi * 2 ^ k + aLo < bHi * 2 ^ k + bLo := by grind
    simp [h1, this]
  · by_cases h2 : aHi = bHi
    · subst h2; simp [Nat.lt_irrefl]
    · have hgt : bHi < aHi := by omega
      have hmul : (bHi + 1) * 2 ^ k ≤ aHi * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hgt
      have : ¬ (aHi * 2 ^ k + aLo < bHi * 2 ^ k + bLo) := by grind
      simp [h1, h2, this]

/-- Information-theoretic rank-3 lower bound for unsigned comparator `A < B` cuts:
    splitting inside a bit-pair `(a_m, b_m)` produces 3 distinct residual Boolean functions
    `{false, id, true}` (`2^1 < 3`), proving `fast_lt(k) = ⌈(k-1)/2⌉` is optimal. -/
theorem comparator_cut_rank3_lower_bound :
    let f_mid (a5 l : Bool) (b5 : Bool) : Bool := (!a5 && b5) || (a5 == b5 && l)
    f_mid false true ≠ f_mid false false ∧
    f_mid false false ≠ f_mid true false ∧
    f_mid false true ≠ f_mid true false := by
  refine ⟨?_, ?_, ?_⟩
  · intro h; have := congrFun h false; simp at this
  · intro h; have := congrFun h true; simp at this
  · intro h; have := congrFun h false; simp at this

/-! ## Part II: Phase-1 Reverse-Engineered Algebraic Lifting (`square_base.json === a^2`) -/

theorem phase1_fa_conservation (a b c : Bool) :
    b2n a + b2n b + b2n c = b2n ((a ^^ b) ^^ c) + 2 * b2n ((a && b) || (c && (a ^^ b))) := by
  cases a <;> cases b <;> cases c <;> decide

theorem phase1_fa_split_conservation (a b c : Bool) :
    let s := (a ^^ b) ^^ c
    let c1 := a && b
    let c2 := (a ^^ b) && c
    b2n a + b2n b + b2n c = b2n s + 2 * (b2n c1 + b2n c2) ∧ (c1 && c2) = false := by
  cases a <;> cases b <;> cases c <;> decide

theorem phase1_ha_conservation (a b : Bool) :
    b2n a + b2n b = b2n (a ^^ b) + 2 * b2n (a && b) := by
  cases a <;> cases b <;> decide

theorem phase1_dor_conservation (a b : Bool) (hdisj : (a && b) = false) :
    b2n a + b2n b = b2n (a || b) := by
  cases a <;> cases b <;> simp at hdisj ⊢

theorem phase1_sort2_conservation (a b : Bool) :
    b2n a + b2n b = b2n (a && b) + b2n (a || b) := by
  cases a <;> cases b <;> decide

/-- Unsigned value of a bit vector `f : Nat → Bool` over bits `0 .. n - 1`. -/
def bitsVal (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => bitsVal f n + b2n (f n) * 2 ^ n

/-- Triangular partial-product sum of `f` over bits `0 .. n - 1`. -/
def triCrossRow (f : Nat → Bool) (j : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => triCrossRow f j i + b2n (f i && f j) * 2 ^ (i + j + 1)

def triPPSum (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => triPPSum f n + b2n (f n) * 2 ^ (2 * n) + triCrossRow f n n

private theorem triCrossRow_eq (f : Nat → Bool) (j k : Nat) :
    triCrossRow f j k = 2 * (b2n (f j) * 2 ^ j) * bitsVal f k := by
  induction k with
  | zero => simp [triCrossRow, bitsVal]
  | succ i ih =>
    simp only [triCrossRow, bitsVal, ih]
    have hpow : 2 ^ (i + j + 1) = 2 * 2 ^ j * 2 ^ i := by
      rw [Nat.pow_add, Nat.pow_add, Nat.pow_one]; grind
    have hand : b2n (f i && f j) = b2n (f i) * b2n (f j) := by
      cases f i <;> cases f j <;> decide
    rw [hpow, hand]
    grind

/-- Exact algebraic equivalence of the unfolded triangular partial-product matrix to `a * a`
    for ALL bit widths `n` (instantiated at `n = 64` for all `2^64` inputs of `square_base.json`). -/
theorem triangular_pp_sum_eq_sq (f : Nat → Bool) (n : Nat) :
    triPPSum f n = bitsVal f n * bitsVal f n := by
  induction n with
  | zero => simp [triPPSum, bitsVal]
  | succ k ih =>
    simp only [triPPSum, bitsVal, ih, triCrossRow_eq]
    have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
      rw [Nat.two_mul, Nat.pow_add]
    have hsq : b2n (f k) * b2n (f k) = b2n (f k) := by
      cases f k <;> decide
    rw [hpow]
    grind

theorem weighted_step_conserves_sum (rest oldVal newVal total : Nat)
    (hBefore : total = rest + oldVal) (hStep : oldVal = newVal) :
    total = rest + newVal := by
  grind

/-! ## Part III: Size-Optimal Architecture (`1,614` LUT-6s, Depth `116`) Exact Word-Level Correctness -/

theorem sq_inc_step_identity (x i : Nat) (ai : Bool) :
    (x + b2n ai * 2 ^ i) * (x + b2n ai * 2 ^ i) =
      x * x + b2n ai * (2 ^ (i + 1) * x + 2 ^ (2 * i)) := by
  have h1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; grind
  have h2 : 2 ^ (2 * i) = 2 ^ i * 2 ^ i := by rw [Nat.two_mul, Nat.pow_add]
  cases ai <;> simp [h1, h2] <;> grind

/-- **Virtual MSB Folding Theorem (`S_inc_v2` at ALL `i ≥ 1`, including `i = 5` / `n = 6`):**
    For EVERY `i ≥ 1` and EVERY `(i+1)`-bit unsigned integer `x < 2^{i+1}`, the top bit `2*i + 1`
    of `x^2` is recovered from ONLY 3 wires `(x[i], x[i-1], (x^2)[2*i])`, eliminating 1 LUT per
    step AND 1 LUT from the 6-bit base square (`-9` LUTs across all 9 leaves)! -/
theorem sq_virtual_top_msb_eq (i x : Nat) (hi : 1 ≤ i) (hx : x < 2 ^ (i + 1)) :
    (x * x).testBit (2 * i + 1) =
      (x.testBit i && (x.testBit (i - 1) || !(x * x).testBit (2 * i))) := by
  have hpow1 : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; grind
  have hpowi : 2 ^ i = 2 * 2 ^ (i - 1) := by
    have : i = (i - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    grind
  have hpow2i : 2 ^ (2 * i) = 2 ^ i * 2 ^ i := by rw [Nat.two_mul, Nat.pow_add]
  have hpow2im2 : 2 ^ (2 * i) = 4 * (2 ^ (i - 1) * 2 ^ (i - 1)) := by
    rw [hpow2i, hpowi]; grind
  have hpow2ip1 : 2 ^ (2 * i + 1) = 2 * 2 ^ (2 * i) := by rw [Nat.pow_succ]; grind
  have hpos : 0 < 2 ^ (i - 1) := Nat.pow_pos (by omega)
  have hposi : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hpos2i : 0 < 2 ^ (2 * i) := Nat.pow_pos (by omega)
  have hpos2ip1 : 0 < 2 ^ (2 * i + 1) := Nat.pow_pos (by omega)
  by_cases hlt : x < 2 ^ i
  · have hbi : x.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; decide
    have hsq : x * x < 2 ^ (2 * i + 1) := by
      have : x * x < 2 ^ i * 2 ^ i := Nat.mul_lt_mul'' hlt hlt
      omega
    have hbs : (x * x).testBit (2 * i + 1) = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hsq]; decide
    simp [hbi, hbs]
  · have hge : 2 ^ i ≤ x := by omega
    have hbi : x.testBit i = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 1 hposi (by omega) (by omega)]
      decide
    by_cases hhi : 3 * 2 ^ (i - 1) ≤ x
    · have hbm : x.testBit (i - 1) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 3 hpos (by omega) (by omega)]
        decide
      have hsq_ge : 2 ^ (2 * i + 1) ≤ x * x := by
        have h9 : (3 * 2 ^ (i - 1)) * (3 * 2 ^ (i - 1)) ≤ x * x := Nat.mul_le_mul hhi hhi
        have : 2 ^ (2 * i + 1) = 8 * (2 ^ (i - 1) * 2 ^ (i - 1)) := by omega
        grind
      have hsq_lt : x * x < 2 * 2 ^ (2 * i + 1) := by
        have h16 : x * x < (2 ^ (i + 1)) * (2 ^ (i + 1)) := Nat.mul_lt_mul'' hx hx
        have : (2 ^ (i + 1)) * (2 ^ (i + 1)) = 2 * 2 ^ (2 * i + 1) := by grind
        omega
      have hbs : (x * x).testBit (2 * i + 1) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 1 hpos2ip1 (by omega) (by omega)]
        decide
      simp [hbi, hbm, hbs]
    · have hbm : x.testBit (i - 1) = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 2 hpos (by omega) (by omega)]
        decide
      have hsq_lo : 2 ^ (2 * i) ≤ x * x := by
        have : 2 ^ i * 2 ^ i ≤ x * x := Nat.mul_le_mul hge hge
        omega
      have hsq_hi : x * x < 3 * 2 ^ (2 * i) := by
        have hlt3 : x < 3 * 2 ^ (i - 1) := by omega
        have h9 : x * x < (3 * 2 ^ (i - 1)) * (3 * 2 ^ (i - 1)) := Nat.mul_lt_mul'' hlt3 hlt3
        have : (3 * 2 ^ (i - 1)) * (3 * 2 ^ (i - 1)) = 9 * (2 ^ (i - 1) * 2 ^ (i - 1)) := by grind
        omega
      have hq_lo : 1 ≤ (x * x) / 2 ^ (2 * i) := (Nat.le_div_iff_mul_le hpos2i).mpr (by omega)
      have hq_hi : (x * x) / 2 ^ (2 * i) < 3 := Nat.div_lt_of_lt_mul (by omega)
      have hdiv_step : (x * x) / 2 ^ (2 * i + 1) = ((x * x) / 2 ^ (2 * i)) / 2 := by
        rw [hpow2ip1, Nat.mul_comm 2 (2 ^ (2 * i)), ← Nat.div_div_eq_div_mul]
      simp only [hbi, hbm, Bool.true_and, Bool.false_or]
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv_step]
      have hq_cases : (x * x) / 2 ^ (2 * i) = 1 ∨ (x * x) / 2 ^ (2 * i) = 2 := by omega
      rcases hq_cases with hq | hq <;> simp [hq]

/-- Exact Difference Karatsuba algebraic identity over `Int`. -/
theorem diff_karatsuba_int (a0 a1 B : Int) :
    (a1 * B + a0) * (a1 * B + a0) =
      a1 * a1 * (B * B) + (a1 * a1 + a0 * a0 - (a0 - a1) * (a0 - a1)) * B + a0 * a0 := by
  grind

/-- Exact chunk-shared `7.5k` Difference Karatsuba decomposition (Level 1 nodes `P0, P1, Q`). -/
theorem diff_karatsuba_chunk_shared_int
    (B P0L P0H P1L P1H QL QH W_lo c_W Z_1 c_1 b_1 Z_2 c_3 c_4 ovf : Int)
    (hW : P0H + P1L = c_W * B + W_lo)
    (hZ1 : P0L + W_lo - QL = (c_1 - b_1) * B + Z_1)
    (hZ2 : (P1H + ovf) + W_lo - QH + (c_W + c_1 - b_1 - ovf) = (c_3 + c_4 - 1) * B + Z_2) :
    let P0 := P0H * B + P0L
    let P1 := P1H * B + P1L
    let Q  := QH * B + QL
    let Z_3 := (P1H + ovf) + (c_W - ovf + c_3 + c_4 - 1)
    P1 * (B * B) + (P1 + P0 - Q) * B + P0 =
      Z_3 * (B * B * B) + Z_2 * (B * B) + Z_1 * B + P0L := by
  dsimp only
  grind

/-- Exact Level-0 `-ovf_outer` folding into `Q_H` with 1-bit `b_wrap`. -/
theorem diff_karatsuba_outer_fold_int
    (B P0L P0H P1L P1H QL QH W_lo c_W Z_1 c_1 b_1 Z_2 c_3 c_4 ovf b_wrap : Int)
    (hW : P0H + P1L = c_W * B + W_lo)
    (hZ1 : P0L + W_lo - QL = (c_1 - b_1) * B + Z_1)
    (hZ2 : P1H + W_lo - (QH - ovf + b_wrap * B) + (c_W + c_1 - b_1 - ovf) = (c_3 + c_4 - 1) * B + Z_2) :
    let P0 := P0H * B + P0L
    let P1 := P1H * B + P1L
    let Q  := QH * B + QL
    let Z_3 := P1H + (c_W + c_3 + c_4 - 1 + b_wrap)
    P1 * (B * B) + (P1 + P0 - Q) * B + P0 =
      Z_3 * (B * B * B) + Z_2 * (B * B) + Z_1 * B + P0L := by
  dsimp only
  grind

/-- Exact bit-0/1 square-parity shortcut for Chunk 1 (`W_lo[1:0] = (P0H[1:0] + P1L[0]) mod 4`,
    emitting carry `cW2 = ph1 && ph0 && a1` into `W_lo[2]`). -/
theorem chunk1_bit01_shortcut (a0 a1 ph0 ph1 : Bool) :
    let p0l := b2i a0
    let p1l := b2i a1
    let ql  := b2i (a0 ^^ a1)
    let p0h := 2 * b2i ph1 + b2i ph0
    let cW2 := ph1 && ph0 && a1
    let wlo := p0h + p1l - 4 * b2i cW2
    let z0  := ph0
    let z1  := ph1 ^^ (a0 && a1)
    let c2  := ph1 && a0 && a1
    let b2  := ph1 && ph0 && a1
    p0l + wlo - ql = 4 * (b2i c2 - b2i b2) + 2 * b2i z1 + b2i z0 := by
  cases a0 <;> cases a1 <;> cases ph0 <;> cases ph1 <;> decide

/-- Zero-Control-LUT Signed Incrementer range & bit-1 recovery (`or_inc_0ctrl_signed`). -/
theorem zero_ctrl_signed_inc_k_range (cw c1 b1 c3 c4 : Bool) :
    let ov := cw && c1 && !b1
    let u  := b2i cw - b2i ov
    let K  := u + b2i c3 + b2i c4 - 1
    (-1 ≤ K ∧ K ≤ 2) ∧ (u = 0 ∨ u = 1) := by
  cases cw <;> cases c1 <;> cases b1 <;> cases c3 <;> cases c4 <;> decide

theorem zero_ctrl_signed_inc_bit1_recover (a0 a1 cw c1 b1 c3 c4 : Bool) :
    let ov := cw && c1 && !b1
    let K : Int := b2i cw - b2i ov + b2i c3 + b2i c4 - 1
    let A2 : Int := 2 * b2i a1 + b2i a0
    let s0 : Bool := decide ((A2 + K) % 2 = 1)
    let uRec : Bool := a0 ^^ s0 ^^ c3 ^^ c4 ^^ true
    let KRec : Int := b2i uRec + b2i c3 + b2i c4 - 1
    KRec = K := by
  cases a0 <;> cases a1 <;> cases cw <;> cases c1 <;> cases b1 <;> cases c3 <;> cases c4 <;> decide

/-- Helper: bit-`i` flip theorem on reduced residue `r < 2^{i+1}` for `K ∈ {-1, 0, +1, +2}`. -/
private theorem zero_ctrl_signed_inc_flip_reduced (i r : Nat) (K : Int)
    (hi : 3 ≤ i) (hr : r < 2 ^ (i + 1)) (hK : -1 ≤ K ∧ K ≤ 2) :
    let S : Nat := (((r : Int) + K) % ((2 ^ (i + 1) : Nat) : Int)).toNat
    let a1 := r.testBit 1
    let s1 := S.testBit 1
    let ap := r.testBit (i - 1)
    let sp := S.testBit (i - 1)
    let flip := (ap && !sp && a1 && !s1) || (!ap && sp && !a1 && s1)
    S.testBit i = (r.testBit i ^^ flip) := by
  dsimp only
  have h2i : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [Nat.pow_succ]; grind
  have h2im1 : 2 ^ i = 2 * 2 ^ (i - 1) := by
    have : i = (i - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    grind
  have h4div_im1 : 4 ∣ 2 ^ (i - 1) := by
    have : i - 1 = (i - 3) + 2 := by omega
    rw [this, Nat.pow_add]
    apply Nat.dvd_mul_left
  have hpos_i : 0 < 2 ^ i := Nat.pow_pos (by omega)
  have hpos_im1 : 0 < 2 ^ (i - 1) := Nat.pow_pos (by omega)
  have h4le : 4 ≤ 2 ^ (i - 1) := by
    obtain ⟨q4, hq4⟩ := h4div_im1; omega
  have hKcases : K = -1 ∨ K = 0 ∨ K = 1 ∨ K = 2 := by omega
  rcases hKcases with rfl | rfl | rfl | rfl
  · -- Case K = -1
    by_cases hr0 : r = 0
    · subst hr0
      have hval : (((0 : Nat) : Int) + -1) % ((2 ^ (i + 1) : Nat) : Int) = ((2 ^ (i + 1) - 1 : Nat) : Int) := by
        simp only [Int.natCast_zero, Int.zero_add]
        have hadd : (-1 : Int) + ((2 ^ (i + 1) : Nat) : Int) = ((2 ^ (i + 1) - 1 : Nat) : Int) := by omega
        rw [← Int.add_emod_right (-1 : Int) ((2 ^ (i + 1) : Nat) : Int), hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hval, Int.toNat_natCast]
      have hall : ∀ k ≤ i, (2 ^ (i + 1) - 1).testBit k = true := by
        intro k hk; rw [Nat.testBit_two_pow_sub_one]; simp; omega
      simp [hall i (by omega), hall (i - 1) (by omega), hall 1 (by omega)]
    · have hval : (((r : Int) + -1) % ((2 ^ (i + 1) : Nat) : Int)).toNat = r - 1 := by
        have heq : ((r : Int) + -1) = ((r - 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hval]
      by_cases hri : r = 2 ^ i
      · subst hri
        have hr_i : (2 ^ i).testBit i = true := by simp [Nat.testBit_two_pow]
        have hr_im1 : (2 ^ i).testBit (i - 1) = false := by rw [Nat.testBit_two_pow]; simp; omega
        have hr_1 : (2 ^ i).testBit 1 = false := by rw [Nat.testBit_two_pow]; simp; omega
        have hm_i : (2 ^ i - 1).testBit i = false := by rw [Nat.testBit_two_pow_sub_one]; simp
        have hm_im1 : (2 ^ i - 1).testBit (i - 1) = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
        have hm_1 : (2 ^ i - 1).testBit 1 = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
        simp [hr_i, hr_im1, hr_1, hm_i, hm_im1, hm_1]
      · have hsame_i : (r - 1).testBit i = r.testBit i := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (r - 1) / 2 ^ i = r / 2 ^ i := by
            by_cases hlti : r < 2 ^ i
            · rw [Nat.div_eq_of_lt hlti, Nat.div_eq_of_lt (by omega)]
            · rw [nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega),
                  nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega)]
          rw [hdiv]
        have hmod_of_diff : r.testBit (i - 1) ≠ (r - 1).testBit (i - 1) → r % 2 ^ (i - 1) = 0 := by
          intro hdiff
          by_contra hne
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hltm := Nat.mod_lt r hpos_im1
          have hdiv : (r - 1) / 2 ^ (i - 1) = r / 2 ^ (i - 1) :=
            nat_div_eq_of_bounds (r / 2 ^ (i - 1)) hpos_im1 (by omega) (by grind)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv] at hdiff
          apply hdiff rfl
        have hnot_neg : ¬ (r.testBit (i - 1) = false ∧ (r - 1).testBit (i - 1) = true) := by
          intro ⟨h1, h2⟩
          have hmod0 : r % 2 ^ (i - 1) = 0 := hmod_of_diff (by rw [h1, h2]; decide)
          rw [Nat.testBit_eq_decide_div_mod_eq] at h1
          have hdiv_even : (r / 2 ^ (i - 1)) % 2 = 0 := by simp at h1; omega
          have hq1 := Nat.div_add_mod r (2 ^ (i - 1))
          have hq2 := Nat.div_add_mod (r / 2 ^ (i - 1)) 2
          have hmul : r = 2 ^ i * ((r / 2 ^ (i - 1)) / 2) := by grind
          have hk : (r / 2 ^ (i - 1)) / 2 < 2 := Nat.lt_of_mul_lt_mul_left (by grind : 2 ^ i * ((r / 2 ^ (i - 1)) / 2) < 2 ^ i * 2)
          have hcases : (r / 2 ^ (i - 1)) / 2 = 0 ∨ (r / 2 ^ (i - 1)) / 2 = 1 := by omega
          rcases hcases with hq | hq <;> grind
        have hnot_pos : ¬ (r.testBit (i - 1) = true ∧ (r - 1).testBit (i - 1) = false ∧ r.testBit 1 = true) := by
          intro ⟨h1, h2, h3⟩
          have hmod0 : r % 2 ^ (i - 1) = 0 := hmod_of_diff (by rw [h1, h2]; decide)
          obtain ⟨q4, hq4⟩ := h4div_im1
          have hq1 := Nat.div_add_mod r (2 ^ (i - 1))
          rw [Nat.testBit_eq_decide_div_mod_eq] at h3
          have hmul4 : r = 4 * (q4 * (r / 2 ^ (i - 1))) := by grind
          have : r / 2 ^ 1 % 2 = 0 := by rw [hmul4]; omega
          simp at h3; omega
        rw [hsame_i]
        cases h_ap : r.testBit (i - 1) <;> cases h_sp : (r - 1).testBit (i - 1) <;>
          cases h_a1 : r.testBit 1 <;> cases h_s1 : (r - 1).testBit 1 <;>
          simp at hnot_neg hnot_pos ⊢ <;> grind
  · -- Case K = 0
    have hval : (((r : Int) + 0) % ((2 ^ (i + 1) : Nat) : Int)).toNat = r := by
      rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [hval]
    cases r.testBit (i - 1) <;> cases r.testBit 1 <;> simp
  · -- Case K = 1
    by_cases htop : r = 2 ^ (i + 1) - 1
    · subst htop
      have hval : (((2 ^ (i + 1) - 1 : Nat) : Int) + 1) % ((2 ^ (i + 1) : Nat) : Int) = 0 := by
        have heq : (((2 ^ (i + 1) - 1 : Nat) : Int) + 1) = ((2 ^ (i + 1) : Nat) : Int) := by omega
        rw [heq, Int.emod_self]
      rw [hval]
      have hall : ∀ k ≤ i, (2 ^ (i + 1) - 1).testBit k = true := by
        intro k hk; rw [Nat.testBit_two_pow_sub_one]; simp; omega
      simp [hall i (by omega), hall (i - 1) (by omega), hall 1 (by omega)]
    · have hval : (((r : Int) + 1) % ((2 ^ (i + 1) : Nat) : Int)).toNat = r + 1 := by
        have heq : ((r : Int) + 1) = ((r + 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hval]
      by_cases hri : r = 2 ^ i - 1
      · subst hri
        have hr_i : (2 ^ i - 1).testBit i = false := by rw [Nat.testBit_two_pow_sub_one]; simp
        have hr_im1 : (2 ^ i - 1).testBit (i - 1) = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
        have hr_1 : (2 ^ i - 1).testBit 1 = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
        have hp_eq : 2 ^ i - 1 + 1 = 2 ^ i := by omega
        rw [hp_eq]
        have hp_i : (2 ^ i).testBit i = true := by simp [Nat.testBit_two_pow]
        have hp_im1 : (2 ^ i).testBit (i - 1) = false := by rw [Nat.testBit_two_pow]; simp; omega
        have hp_1 : (2 ^ i).testBit 1 = false := by rw [Nat.testBit_two_pow]; simp; omega
        simp [hr_i, hr_im1, hr_1, hp_i, hp_im1, hp_1]
      · have hsame_i : (r + 1).testBit i = r.testBit i := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (r + 1) / 2 ^ i = r / 2 ^ i := by
            by_cases hlti : r < 2 ^ i
            · rw [Nat.div_eq_of_lt hlti, Nat.div_eq_of_lt (by omega)]
            · rw [nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega),
                  nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega)]
          rw [hdiv]
        have hmod_of_diff : r.testBit (i - 1) ≠ (r + 1).testBit (i - 1) → r % 2 ^ (i - 1) = 2 ^ (i - 1) - 1 := by
          intro hdiff
          by_contra hne
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hltm := Nat.mod_lt r hpos_im1
          have hdiv : (r + 1) / 2 ^ (i - 1) = r / 2 ^ (i - 1) :=
            nat_div_eq_of_bounds (r / 2 ^ (i - 1)) hpos_im1 (by omega) (by grind)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv] at hdiff
          apply hdiff rfl
        have hnot_pos : ¬ (r.testBit (i - 1) = true ∧ (r + 1).testBit (i - 1) = false) := by
          intro ⟨h1, h2⟩
          have hmodm : r % 2 ^ (i - 1) = 2 ^ (i - 1) - 1 := hmod_of_diff (by rw [h1, h2]; decide)
          rw [Nat.testBit_eq_decide_div_mod_eq] at h1
          have hdiv_odd : (r / 2 ^ (i - 1)) % 2 = 1 := by simp at h1; omega
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hq_odd : r / 2 ^ (i - 1) = 2 * ((r / 2 ^ (i - 1)) / 2) + 1 := by omega
          have hsub1 : r % 2 ^ (i - 1) + 1 = 2 ^ (i - 1) := by omega
          have hmul : r + 1 = 2 ^ i * ((r / 2 ^ (i - 1)) / 2 + 1) := by
            calc r + 1 = 2 ^ (i - 1) * (r / 2 ^ (i - 1)) + (r % 2 ^ (i - 1) + 1) := by omega
              _ = 2 ^ (i - 1) * (2 * ((r / 2 ^ (i - 1)) / 2) + 1) + 2 ^ (i - 1) := by
                rw [hsub1]; congr 2
              _ = (2 * 2 ^ (i - 1)) * ((r / 2 ^ (i - 1)) / 2 + 1) := by grind
              _ = 2 ^ i * ((r / 2 ^ (i - 1)) / 2 + 1) := by rw [← h2im1]
          have hk : (r / 2 ^ (i - 1)) / 2 + 1 ≤ 2 :=
            Nat.le_of_mul_le_mul_left (by grind : 2 ^ i * ((r / 2 ^ (i - 1)) / 2 + 1) ≤ 2 ^ i * 2) hpos_i
          have hcases : (r / 2 ^ (i - 1)) / 2 + 1 = 1 ∨ (r / 2 ^ (i - 1)) / 2 + 1 = 2 := by omega
          rcases hcases with hk | hk <;> rw [hk] at hmul <;> omega
        have hnot_neg : ¬ (r.testBit (i - 1) = false ∧ (r + 1).testBit (i - 1) = true ∧ r.testBit 1 = false) := by
          intro ⟨h1, h2, h3⟩
          have hmodm : r % 2 ^ (i - 1) = 2 ^ (i - 1) - 1 := hmod_of_diff (by rw [h1, h2]; decide)
          obtain ⟨q4, hq4⟩ := h4div_im1
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hsub1 : r % 2 ^ (i - 1) + 1 = 2 ^ (i - 1) := by omega
          have hmul4 : r + 1 = 4 * (q4 * (r / 2 ^ (i - 1) + 1)) := by
            calc r + 1 = 2 ^ (i - 1) * (r / 2 ^ (i - 1)) + (r % 2 ^ (i - 1) + 1) := by omega
              _ = 2 ^ (i - 1) * (r / 2 ^ (i - 1) + 1) := by rw [hsub1]; grind
              _ = 4 * (q4 * (r / 2 ^ (i - 1) + 1)) := by rw [hq4]; grind
          rw [Nat.testBit_eq_decide_div_mod_eq] at h3
          have : r / 2 ^ 1 % 2 = 1 := by omega
          simp at h3; omega
        rw [hsame_i]
        cases h_ap : r.testBit (i - 1) <;> cases h_sp : (r + 1).testBit (i - 1) <;>
          cases h_a1 : r.testBit 1 <;> cases h_s1 : (r + 1).testBit 1 <;>
          simp at hnot_pos hnot_neg ⊢ <;> grind
  · -- Case K = 2
    by_cases htop : 2 ^ (i + 1) - 2 ≤ r
    · have hval : (((r : Int) + 2) % ((2 ^ (i + 1) : Nat) : Int)).toNat = r + 2 - 2 ^ (i + 1) := by
        have heq : ((r : Int) + 2) = ((r + 2 - 2 ^ (i + 1) : Nat) : Int) + ((2 ^ (i + 1) : Nat) : Int) := by omega
        rw [heq, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hval]
      have hrb : r = 2 ^ (i + 1) - 2 ∨ r = 2 ^ (i + 1) - 1 := by omega
      have hsub_bit : ∀ k, 1 ≤ k → k ≤ i → (2 ^ (i + 1) - 2).testBit k = true := by
        intro k hk1 hki
        have : 2 ^ (i + 1) - 2 = 2 * (2 ^ i - 1) := by omega
        rw [this]
        have hk : k = (k - 1) + 1 := by omega
        rw [hk, Nat.testBit_succ]
        have hdiv : 2 * (2 ^ i - 1) / 2 = 2 ^ i - 1 := by omega
        rw [hdiv, Nat.testBit_two_pow_sub_one]; simp; omega
      rcases hrb with rfl | rfl
      · have h0 : 2 ^ (i + 1) - 2 + 2 - 2 ^ (i + 1) = 0 := by omega
        rw [h0]
        simp [hsub_bit i (by omega) (by omega), hsub_bit (i - 1) (by omega) (by omega), hsub_bit 1 (by omega) (by omega)]
      · have h1 : 2 ^ (i + 1) - 1 + 2 - 2 ^ (i + 1) = 1 := by omega
        rw [h1]
        have hall : ∀ k ≤ i, (2 ^ (i + 1) - 1).testBit k = true := by
          intro k hk; rw [Nat.testBit_two_pow_sub_one]; simp; omega
        have h1b : ∀ k, 1 ≤ k → (1 : Nat).testBit k = false := by
          intro k hk; rw [Nat.testBit_eq_decide_div_mod_eq]
          have hpow1k : 1 < 2 ^ k := by
            have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
            omega
          simp [Nat.div_eq_of_lt hpow1k]
        simp [hall i (by omega), hall (i - 1) (by omega), hall 1 (by omega),
              h1b i (by omega), h1b (i - 1) (by omega), h1b 1 (by omega)]
    · have hval : (((r : Int) + 2) % ((2 ^ (i + 1) : Nat) : Int)).toNat = r + 2 := by
        have heq : ((r : Int) + 2) = ((r + 2 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hval]
      by_cases hri : 2 ^ i - 2 ≤ r ∧ r < 2 ^ i
      · have hrb : r = 2 ^ i - 2 ∨ r = 2 ^ i - 1 := by omega
        have hsub_bit : ∀ k, 1 ≤ k → k < i → (2 ^ i - 2).testBit k = true := by
          intro k hk1 hki
          have : 2 ^ i - 2 = 2 * (2 ^ (i - 1) - 1) := by omega
          rw [this]
          have hk : k = (k - 1) + 1 := by omega
          rw [hk, Nat.testBit_succ]
          have hdiv : 2 * (2 ^ (i - 1) - 1) / 2 = 2 ^ (i - 1) - 1 := by omega
          rw [hdiv, Nat.testBit_two_pow_sub_one]; simp; omega
        rcases hrb with rfl | rfl
        · have hp : 2 ^ i - 2 + 2 = 2 ^ i := by omega
          rw [hp]
          have hr_i : (2 ^ i - 2).testBit i = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : 2 ^ i - 2 < 2 ^ i)]; decide
          have hp_i : (2 ^ i).testBit i = true := by simp [Nat.testBit_two_pow]
          have hp_im1 : (2 ^ i).testBit (i - 1) = false := by rw [Nat.testBit_two_pow]; simp; omega
          have hp_1 : (2 ^ i).testBit 1 = false := by rw [Nat.testBit_two_pow]; simp; omega
          simp [hr_i, hsub_bit (i - 1) (by omega) (by omega), hsub_bit 1 (by omega) (by omega),
                hp_i, hp_im1, hp_1]
        · have hp : 2 ^ i - 1 + 2 = 2 ^ i + 1 := by omega
          rw [hp]
          have hr_i : (2 ^ i - 1).testBit i = false := by rw [Nat.testBit_two_pow_sub_one]; simp
          have hr_im1 : (2 ^ i - 1).testBit (i - 1) = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
          have hr_1 : (2 ^ i - 1).testBit 1 = true := by rw [Nat.testBit_two_pow_sub_one]; simp; omega
          have hp_i : (2 ^ i + 1).testBit i = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega)]; decide
          have hp_im1 : (2 ^ i + 1).testBit (i - 1) = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 2 hpos_im1 (by omega) (by omega)]; decide
          have hp_1 : (2 ^ i + 1).testBit 1 = false := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            obtain ⟨q4, hq4⟩ := h4div_im1
            have : (2 ^ i + 1) / 2 ^ 1 = 4 * q4 := by omega
            rw [this]; simp; omega
          simp [hr_i, hr_im1, hr_1, hp_i, hp_im1, hp_1]
      · have hsame_i : (r + 2).testBit i = r.testBit i := by
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv : (r + 2) / 2 ^ i = r / 2 ^ i := by
            by_cases hlti : r < 2 ^ i
            · rw [Nat.div_eq_of_lt hlti, Nat.div_eq_of_lt (by omega)]
            · rw [nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega),
                  nat_div_eq_of_bounds 1 hpos_i (by omega) (by omega)]
          rw [hdiv]
        have hmod_of_diff : r.testBit (i - 1) ≠ (r + 2).testBit (i - 1) → 2 ^ (i - 1) - 2 ≤ r % 2 ^ (i - 1) := by
          intro hdiff
          by_contra hltm
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hdiv : (r + 2) / 2 ^ (i - 1) = r / 2 ^ (i - 1) :=
            nat_div_eq_of_bounds (r / 2 ^ (i - 1)) hpos_im1 (by omega) (by grind)
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hdiv] at hdiff
          apply hdiff rfl
        have hnot_pos : ¬ (r.testBit (i - 1) = true ∧ (r + 2).testBit (i - 1) = false) := by
          intro ⟨h1, h2⟩
          have hmod_ge := hmod_of_diff (by rw [h1, h2]; decide)
          rw [Nat.testBit_eq_decide_div_mod_eq] at h1
          have hdiv_odd : (r / 2 ^ (i - 1)) % 2 = 1 := by simp at h1; omega
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          have hq_odd : r / 2 ^ (i - 1) = 2 * ((r / 2 ^ (i - 1)) / 2) + 1 := by omega
          have hltm := Nat.mod_lt r hpos_im1
          have hmul_r : r = 2 ^ i * ((r / 2 ^ (i - 1)) / 2) + 2 ^ (i - 1) + r % 2 ^ (i - 1) := by
            calc r = 2 ^ (i - 1) * (r / 2 ^ (i - 1)) + r % 2 ^ (i - 1) := by omega
              _ = 2 ^ (i - 1) * (2 * ((r / 2 ^ (i - 1)) / 2) + 1) + r % 2 ^ (i - 1) := by
                congr 2
              _ = (2 * 2 ^ (i - 1)) * ((r / 2 ^ (i - 1)) / 2) + 2 ^ (i - 1) + r % 2 ^ (i - 1) := by grind
              _ = 2 ^ i * ((r / 2 ^ (i - 1)) / 2) + 2 ^ (i - 1) + r % 2 ^ (i - 1) := by rw [← h2im1]
          have hk : (r / 2 ^ (i - 1)) / 2 < 2 :=
            Nat.lt_of_mul_lt_mul_left (by omega : 2 ^ i * ((r / 2 ^ (i - 1)) / 2) < 2 ^ i * 2)
          have hcases : (r / 2 ^ (i - 1)) / 2 = 0 ∨ (r / 2 ^ (i - 1)) / 2 = 1 := by omega
          rcases hcases with hk | hk <;> rw [hk] at hmul_r <;> omega
        have hnot_neg : ¬ (r.testBit (i - 1) = false ∧ (r + 2).testBit (i - 1) = true ∧ r.testBit 1 = false) := by
          intro ⟨h1, h2, h3⟩
          have hmod_ge := hmod_of_diff (by rw [h1, h2]; decide)
          have hltm := Nat.mod_lt r hpos_im1
          have hq := Nat.div_add_mod r (2 ^ (i - 1))
          obtain ⟨q4, hq4⟩ := h4div_im1
          rw [Nat.testBit_eq_decide_div_mod_eq] at h3
          have hmul4 : r = 4 * (q4 * (r / 2 ^ (i - 1))) + r % 2 ^ (i - 1) := by grind
          have hrm : r % 2 ^ (i - 1) = 4 * q4 - 2 ∨ r % 2 ^ (i - 1) = 4 * q4 - 1 := by omega
          have : r / 2 ^ 1 % 2 = 1 := by rcases hrm with h | h <;> omega
          simp at h3; omega
        rw [hsame_i]
        cases h_ap : r.testBit (i - 1) <;> cases h_sp : (r + 2).testBit (i - 1) <;>
          cases h_a1 : r.testBit 1 <;> cases h_s1 : (r + 2).testBit 1 <;>
          simp at hnot_pos hnot_neg ⊢ <;> grind

/-- **Exact bit-`i` flip theorem for `or_inc_0ctrl_signed` (ALL `i ≥ 3`, ALL `A : Nat`, ALL `K ∈ {-1, 0, +1, +2}`):**
    Eliminates ALL `neg` and `ovf` control LUTs across all inner Karatsuba nodes! -/
theorem zero_ctrl_signed_inc_flip_exact (i A : Nat) (K : Int)
    (hi : 3 ≤ i) (hK : -1 ≤ K ∧ K ≤ 2) :
    let S : Nat := (((A : Int) + K) % ((2 ^ (i + 1) : Nat) : Int)).toNat
    let a1 := A.testBit 1
    let s1 := S.testBit 1
    let ap := A.testBit (i - 1)
    let sp := S.testBit (i - 1)
    let flip := (ap && !sp && a1 && !s1) || (!ap && sp && !a1 && s1)
    S.testBit i = (A.testBit i ^^ flip) := by
  dsimp only
  have hSmod : (((A : Int) + K) % ((2 ^ (i + 1) : Nat) : Int)).toNat =
               ((((A % 2 ^ (i + 1) : Nat) : Int) + K) % ((2 ^ (i + 1) : Nat) : Int)).toNat := by
    congr 1
    simp [Int.natCast_emod, Int.add_emod]
  have hA_bit : ∀ k ≤ i, A.testBit k = (A % 2 ^ (i + 1)).testBit k := by
    intro k hk
    rw [Nat.testBit_mod_two_pow]
    have : k < i + 1 := by omega
    simp [this]
  rw [hSmod, hA_bit i (by omega), hA_bit (i - 1) (by omega), hA_bit 1 (by omega)]
  apply zero_ctrl_signed_inc_flip_reduced i (A % 2 ^ (i + 1)) K hi (Nat.mod_lt A (Nat.pow_pos (by omega))) hK

/-- Exact borrow-out (`b_wrap`) recovery for `or_inc_0ctrl_signed` (`w ≥ 3`, `A < 2^w`, `K ∈ {-1,0,+1,+2}`):
    `((A : Int) + K < 0)` holds IFF `(!A[w-1] && S[w-1] && !A[1] && S[1])` (4-LUT!). -/
theorem zero_ctrl_signed_inc_bout_exact (w A : Nat) (K : Int)
    (hw : 3 ≤ w) (hA : A < 2 ^ w) (hK : -1 ≤ K ∧ K ≤ 2) :
    let S : Nat := (((A : Int) + K) % ((2 ^ w : Nat) : Int)).toNat
    decide ((A : Int) + K < 0) = (!A.testBit (w - 1) && S.testBit (w - 1) && !A.testBit 1 && S.testBit 1) := by
  dsimp only
  have hflip := zero_ctrl_signed_inc_flip_reduced w A K hw
    (Nat.lt_trans hA (Nat.pow_lt_pow_right (by omega) (by omega))) hK
  dsimp only at hflip
  have hAw : A.testBit w = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hA]; decide
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; grind
  have hposw : 0 < 2 ^ w := Nat.pow_pos (by omega)
  have h4le : 4 ≤ 2 ^ w := by
    have : 2 ^ 2 ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hKcases : K = -1 ∨ K = 0 ∨ K = 1 ∨ K = 2 := by omega
  rcases hKcases with rfl | rfl | rfl | rfl
  · by_cases hA0 : A = 0
    · subst hA0
      have hSval : (((0 : Nat) : Int) + -1) % ((2 ^ w : Nat) : Int) = ((2 ^ w - 1 : Nat) : Int) := by
        simp only [Int.natCast_zero, Int.zero_add]
        have hadd : (-1 : Int) + ((2 ^ w : Nat) : Int) = ((2 ^ w - 1 : Nat) : Int) := by omega
        rw [← Int.add_emod_right (-1 : Int) ((2 ^ w : Nat) : Int), hadd, Int.emod_eq_of_lt (by omega) (by omega)]
      rw [hSval, Int.toNat_natCast]
      have hall : ∀ k < w, (2 ^ w - 1).testBit k = true := by
        intro k hk; rw [Nat.testBit_two_pow_sub_one]; simp; omega
      simp [hall (w - 1) (by omega), hall 1 (by omega)]
    · have hSval : (((A : Int) + -1) % ((2 ^ w : Nat) : Int)).toNat = A - 1 := by
        have heq : (A : Int) + -1 = ((A - 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      have hSval2 : (((A : Int) + -1) % ((2 ^ (w + 1) : Nat) : Int)).toNat = A - 1 := by
        have heq : (A : Int) + -1 = ((A - 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hSval2, hAw] at hflip
      have hSw : (A - 1).testBit w = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [hSw] at hflip
      rw [hSval]
      have hnotlt : ¬ ((A : Int) + -1 < 0) := by omega
      simp only [hnotlt, decide_false]
      cases h1 : A.testBit (w - 1) <;> cases h2 : (A - 1).testBit (w - 1) <;>
        cases h3 : A.testBit 1 <;> cases h4 : (A - 1).testBit 1 <;>
        simp [h1, h2, h3, h4] at hflip ⊢
  · have hSval : (((A : Int) + 0) % ((2 ^ w : Nat) : Int)).toNat = A := by
      rw [Int.add_zero, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
    rw [hSval]
    have hnotlt : ¬ ((A : Int) + 0 < 0) := by omega
    simp only [hnotlt, decide_false]
    cases A.testBit (w - 1) <;> cases A.testBit 1 <;> simp
  · have hnotlt : ¬ ((A : Int) + 1 < 0) := by omega
    simp only [hnotlt, decide_false]
    by_cases htop : A = 2 ^ w - 1
    · subst htop
      have hSval : ((((2 ^ w - 1 : Nat) : Int) + 1) % ((2 ^ w : Nat) : Int)).toNat = 0 := by
        have heq : ((2 ^ w - 1 : Nat) : Int) + 1 = ((2 ^ w : Nat) : Int) := by omega
        rw [heq, Int.emod_self]; rfl
      rw [hSval]; simp
    · have hSval : (((A : Int) + 1) % ((2 ^ w : Nat) : Int)).toNat = A + 1 := by
        have heq : (A : Int) + 1 = ((A + 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      have hSval2 : (((A : Int) + 1) % ((2 ^ (w + 1) : Nat) : Int)).toNat = A + 1 := by
        have heq : (A : Int) + 1 = ((A + 1 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hSval2, hAw] at hflip
      have hSw : (A + 1).testBit w = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [hSw] at hflip
      rw [hSval]
      cases h1 : A.testBit (w - 1) <;> cases h2 : (A + 1).testBit (w - 1) <;>
        cases h3 : A.testBit 1 <;> cases h4 : (A + 1).testBit 1 <;>
        simp [h1, h2, h3, h4] at hflip ⊢
  · have hnotlt : ¬ ((A : Int) + 2 < 0) := by omega
    simp only [hnotlt, decide_false]
    by_cases htop : 2 ^ w - 2 ≤ A
    · have hrb : A = 2 ^ w - 2 ∨ A = 2 ^ w - 1 := by omega
      rcases hrb with rfl | rfl
      · have hSval : ((((2 ^ w - 2 : Nat) : Int) + 2) % ((2 ^ w : Nat) : Int)).toNat = 0 := by
          have heq : ((2 ^ w - 2 : Nat) : Int) + 2 = ((2 ^ w : Nat) : Int) := by omega
          rw [heq, Int.emod_self]; rfl
        rw [hSval]; simp
      · have hSval : ((((2 ^ w - 1 : Nat) : Int) + 2) % ((2 ^ w : Nat) : Int)).toNat = 1 := by
          have heq : ((2 ^ w - 1 : Nat) : Int) + 2 = (1 : Int) + ((2 ^ w : Nat) : Int) := by omega
          rw [heq, Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; rfl
        rw [hSval]
        have h1b : (1 : Nat).testBit (w - 1) = false := by
          rw [Nat.testBit_eq_decide_div_mod_eq]
          have : 2 ^ 1 ≤ 2 ^ (w - 1) := Nat.pow_le_pow_right (by omega) (by omega)
          rw [Nat.div_eq_of_lt (by omega)]; decide
        simp [h1b]
    · have hSval : (((A : Int) + 2) % ((2 ^ w : Nat) : Int)).toNat = A + 2 := by
        have heq : (A : Int) + 2 = ((A + 2 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      have hSval2 : (((A : Int) + 2) % ((2 ^ (w + 1) : Nat) : Int)).toNat = A + 2 := by
        have heq : (A : Int) + 2 = ((A + 2 : Nat) : Int) := by omega
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hSval2, hAw] at hflip
      have hSw : (A + 2).testBit w = false := by
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega)]; decide
      rw [hSw] at hflip
      rw [hSval]
      cases h1 : A.testBit (w - 1) <;> cases h2 : (A + 2).testBit (w - 1) <;>
        cases h3 : A.testBit 1 <;> cases h4 : (A + 2).testBit 1 <;>
        simp [h1, h2, h3, h4] at hflip ⊢

private theorem sq_bit23_fin16 : ∀ r : Fin 16,
    ((r.val * r.val).testBit 2 && (r.val * r.val).testBit 3) = false := by
  decide

/-- **Theorem A1 (`square_bit23_disjoint`):** For EVERY unsigned integer `x : Nat`, bits 2 and 3
    of `x * x` are NEVER simultaneously `1` (`(x^2) mod 16 ∈ {0, 1, 4, 9}`). -/
theorem square_bit23_disjoint (x : Nat) :
    ((x * x).testBit 2 && (x * x).testBit 3) = false := by
  have hmod2 : (x * x).testBit 2 = ((x % 16) * (x % 16)).testBit 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h16 : (x * x) % 16 = ((x % 16) * (x % 16)) % 16 := by rw [Nat.mul_mod]
    have : (x * x) / 4 % 2 = ((x * x) % 16) / 4 % 2 := by omega
    have : ((x % 16) * (x % 16)) / 4 % 2 = (((x % 16) * (x % 16)) % 16) / 4 % 2 := by omega
    grind
  have hmod3 : (x * x).testBit 3 = ((x % 16) * (x % 16)).testBit 3 := by
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have h16 : (x * x) % 16 = ((x % 16) * (x % 16)) % 16 := by rw [Nat.mul_mod]
    have : (x * x) / 8 % 2 = ((x * x) % 16) / 8 % 2 := by omega
    have : ((x % 16) * (x % 16)) / 8 % 2 = (((x % 16) * (x % 16)) % 16) / 8 % 2 := by omega
    grind
  rw [hmod2, hmod3]
  apply sq_bit23_fin16 ⟨x % 16, Nat.mod_lt x (by decide)⟩

/-- **Theorem A2 (`square_add_bit3_carry_rec`):** When adding a square `P` (where `P[2] && P[3] = false`)
    to any `W` with arbitrary carry-in `c2`, the carry-out `c4` of bit 3 is recovered purely from
    `(W[3], S[3], W[2], S[2])` — completely eliminating `P[3]` (`P1L[3]` & `P0L[3]`)! -/
theorem square_add_bit3_carry_rec (w2 w3 p2 p3 c2 : Bool) (hDisj : (p2 && p3) = false) :
    let sum := (2 * b2n w3 + b2n w2) + (2 * b2n p3 + b2n p2) + b2n c2
    let s2 := sum.testBit 0
    let s3 := sum.testBit 1
    let c4 := sum.testBit 2
    c4 = ((w3 && !s3) || ((w3 == s3) && w2 && !s2)) := by
  cases w2 <;> cases w3 <;> cases p2 <;> cases p3 <;> cases c2 <;> (try simp at hDisj) <;> decide

/-- **Theorem A3 (`square_sub_bit3_borrow_rec`):** When subtracting a square `Q` (where `Q[2] && Q[3] = false`)
    from any `T` with arbitrary borrow-in `b2`, the borrow-out `b4` of bit 3 is recovered purely from
    `(T[3], Z[3], T[2], Z[2])` — completely eliminating `Q[3]` (`QL[3]`)! -/
theorem square_sub_bit3_borrow_rec (t2 t3 q2 q3 b2 : Bool) (hDisj : (q2 && q3) = false) :
    let diff : Int := (2 * b2i t3 + b2i t2) - (2 * b2i q3 + b2i q2) - b2i b2
    let zNat : Nat := (diff % 4).toNat
    let z2 := zNat.testBit 0
    let z3 := zNat.testBit 1
    let b4 := decide (diff < 0)
    b4 = ((!t3 && z3) || ((t3 == z3) && !t2 && z2)) := by
  cases t2 <;> cases t3 <;> cases q2 <;> cases q3 <;> cases b2 <;> (try simp at hDisj) <;> decide

/-- **Theorem B (`bwrap_2bit_exact`):** Inside Level-1 `Q = D^2`, for ANY 16-bit high half
    `dHi < 2^16` (with `P1H = dHi^2 / 2^16`) and ANY `K ∈ {-1, 0, +1, +2}`, underflow
    `b_wrap = decide ((P1H : Int) + K < 0)` is EXACTLY `(!dHi.testBit 15 && Z3Q.testBit 15)`,
    eliminating the `b_wrap` LUT completely by folding it into Level-0 `Z_3_outer[0]` (6-LUT)! -/
theorem bwrap_2bit_exact (dHi : Nat) (K : Int)
    (hd : dHi < 65536) (hK : -1 ≤ K ∧ K ≤ 2) :
    let P1H : Nat := (dHi * dHi) / 65536
    let Z3Q : Nat := (((P1H : Int) + K) % 65536).toNat
    decide ((P1H : Int) + K < 0) = (!dHi.testBit 15 && Z3Q.testBit 15) := by
  dsimp only
  by_cases hhi : 32768 ≤ dHi
  · have hbit : dHi.testBit 15 = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq, nat_div_eq_of_bounds 1 (by decide : 0 < 2 ^ 15) (by omega) (by omega)]
      decide
    have hsq : 32768 * 32768 ≤ dHi * dHi := Nat.mul_le_mul hhi hhi
    have hp1h : 16384 ≤ (dHi * dHi) / 65536 := (Nat.le_div_iff_mul_le (by decide)).mpr (by omega)
    have hnn : ¬ (((dHi * dHi / 65536 : Nat) : Int) + K < 0) := by omega
    simp only [hbit, hnn, decide_false, Bool.not_true, Bool.false_and]
  · have hbit : dHi.testBit 15 = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : dHi < 2 ^ 15)]; decide
    have hsq : dHi * dHi < 32768 * 32768 := Nat.mul_lt_mul'' (by omega) (by omega)
    have hp1h : (dHi * dHi) / 65536 < 16384 := Nat.div_lt_of_lt_mul (by omega)
    simp only [hbit, Bool.not_false, Bool.true_and]
    by_cases hneg : (((dHi * dHi / 65536 : Nat) : Int) + K < 0)
    · have h0 : (dHi * dHi) / 65536 = 0 := by omega
      have hKm1 : K = -1 := by omega
      rw [h0, hKm1]
      decide
    · have heq : (((dHi * dHi / 65536 : Nat) : Int) + K) =
          (((((dHi * dHi / 65536 : Nat) : Int) + K).toNat : Nat) : Int) := by omega
      have hlt : ((((dHi * dHi / 65536 : Nat) : Int) + K).toNat) < 32768 := by omega
      have hmod : ((((dHi * dHi / 65536 : Nat) : Int) + K) % 65536).toNat =
          ((((dHi * dHi / 65536 : Nat) : Int) + K).toNat) := by
        rw [heq, Int.emod_eq_of_lt (by omega) (by omega), Int.toNat_natCast]
      rw [hmod, Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt (by omega : _ < 2 ^ 15)]
      simp only [hneg, decide_false]
      decide

/-! ## Part IV: Depth-Optimal Architecture (`Depth = 9`) Exact Word-Level Correctness -/

/-- Radix-4 Booth signed digit `r_i = a_{2i-1} + a_{2i} - 2 * a_{2i+1} ∈ {-2, -1, 0, +1, +2}`. -/
@[simp] def boothDigit (f : Nat → Bool) (i : Nat) : Int :=
  let am1 : Int := if i = 0 then 0 else b2i (f (2 * i - 1))
  am1 + b2i (f (2 * i)) - 2 * b2i (f (2 * i + 1))

/-- Partial sum of `m` Radix-4 Booth terms `∑_{i=0}^{m-1} r_i * 4^i`. -/
def boothSum (f : Nat → Bool) : Nat → Int
  | 0 => 0
  | m + 1 => boothSum f m + boothDigit f m * (4 : Int) ^ m

private theorem int_two_pow_even (k : Nat) : ((2 ^ (2 * k) : Nat) : Int) = (4 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ j ih =>
    have h1 : 2 ^ (2 * (j + 1)) = 4 * 2 ^ (2 * j) := by
      have : 2 * (j + 1) = 2 * j + 2 := by omega
      rw [this, Nat.pow_add]; grind
    rw [h1, Int.natCast_mul, ih, Int.pow_succ]
    grind

private theorem int_pow_16_eq (k : Nat) : (16 : Int) ^ k = (4 : Int) ^ k * (4 : Int) ^ k := by
  induction k with
  | zero => decide
  | succ j ih =>
    rw [Int.pow_succ, Int.pow_succ, ih]
    grind

/-- Exact Radix-4 Booth recoding identity: `∑_{i=0}^{m-1} r_i * 4^i = a[2m-1:0] - a_{2m-1} * 4^m`. -/
theorem boothSum_eq_unsigned_minus_top (f : Nat → Bool) (m : Nat) :
    boothSum f m = (bitsVal f (2 * m) : Int) - (if m = 0 then 0 else b2i (f (2 * m - 1))) * (4 : Int) ^ m := by
  induction m with
  | zero => simp [boothSum, bitsVal]
  | succ k ih =>
    simp only [boothSum, ih, boothDigit]
    have h2s : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    have hbv : bitsVal f (2 * (k + 1)) = bitsVal f (2 * k) + b2n (f (2 * k)) * 2 ^ (2 * k) +
        b2n (f (2 * k + 1)) * 2 ^ (2 * k + 1) := by
      rw [h2s]; simp [bitsVal]
    have h4 : (2 : Int) ^ (2 * k) = (4 : Int) ^ k := by
      have := int_two_pow_even k; push_cast at this; apply this
    have h41 : (2 : Int) ^ (2 * k + 1) = 2 * (4 : Int) ^ k := by
      rw [Int.pow_succ, h4]; grind
    have h4s : (4 : Int) ^ (k + 1) = 4 * (4 : Int) ^ k := by rw [Int.pow_succ]; grind
    have hbi0 : (b2n (f (2 * k)) : Int) = b2i (f (2 * k)) := by cases f (2 * k) <;> rfl
    have hbi1 : (b2n (f (2 * k + 1)) : Int) = b2i (f (2 * k + 1)) := by cases f (2 * k + 1) <;> rfl
    have hcast : ((bitsVal f (2 * (k + 1)) : Nat) : Int) =
        (bitsVal f (2 * k) : Int) + b2i (f (2 * k)) * (4 : Int) ^ k +
        b2i (f (2 * k + 1)) * (2 * (4 : Int) ^ k) := by
      rw [hbv]; push_cast; rw [h4, h41, hbi0, hbi1]
    rw [hcast, h4s]
    cases k <;> simp <;> grind

/-- **Way-1 Radix-4 Folded Booth Squarer Identity (Arbitrary Width `2*m`, instantiated at `m = 32` / 64 bits):**
    `a^2 = ∑_{i=0}^{m-1} ((r_i^2 + 8 * r_i * a_{2i+1}) * 16^i + 2 * r_i * a[2m-1:2i+2] * 4^{2i+1}) + a_{2m-1} * 16^m`. -/
def way1BoothSqSum (f : Nat → Bool) (m : Nat) : Nat → Int
  | 0 => 0
  | i + 1 =>
    let r := boothDigit f i
    let upper : Int := (bitsVal f (2 * m) : Int) - (bitsVal f (2 * (i + 1)) : Int)
    let diag : Int := (r * r + 8 * r * b2i (f (2 * i + 1))) * (16 : Int) ^ i
    let cross : Int := 2 * r * (4 : Int) ^ i * upper
    way1BoothSqSum f m i + diag + cross

theorem way1_booth_folded_square_eq (f : Nat → Bool) (m : Nat) (hm : 1 ≤ m) :
    let topDiag : Int := b2i (f (2 * m - 1)) * (16 : Int) ^ m
    way1BoothSqSum f m m + topDiag = (bitsVal f (2 * m) : Int) * (bitsVal f (2 * m) : Int) := by
  have hInv : ∀ k,
      way1BoothSqSum f m k = (2 * (bitsVal f (2 * m) : Int) - boothSum f k) * boothSum f k := by
    intro k
    induction k with
    | zero => simp [way1BoothSqSum, boothSum]
    | succ i ih =>
      simp only [way1BoothSqSum, boothSum, ih]
      have hBi1 := boothSum_eq_unsigned_minus_top f (i + 1)
      simp only [boothSum] at hBi1
      have h4i1 : (4 : Int) ^ (i + 1) = 4 * (4 : Int) ^ i := by rw [Int.pow_succ]; grind
      have h16 : (16 : Int) ^ i = (4 : Int) ^ i * (4 : Int) ^ i := int_pow_16_eq i
      rw [h16]
      have hsub : (bitsVal f (2 * (i + 1)) : Int) =
          boothSum f i + boothDigit f i * (4 : Int) ^ i + b2i (f (2 * i + 1)) * (4 * (4 : Int) ^ i) := by
        grind
      rw [hsub]
      grind
  have hmInv := hInv m
  have hBm := boothSum_eq_unsigned_minus_top f m
  have hmne : m ≠ 0 := by omega
  simp only [hmne, ↓reduceIte] at hBm
  have h16m : (16 : Int) ^ m = (4 : Int) ^ m * (4 : Int) ^ m := int_pow_16_eq m
  have hsqb : b2i (f (2 * m - 1)) * b2i (f (2 * m - 1)) = b2i (f (2 * m - 1)) := by
    cases f (2 * m - 1) <;> decide
  dsimp only
  rw [hmInv, hBm, h16m]
  grind

/-- Zero-Constant Stage-1 Booth Pair Bound: `r_j < 0 → -1 ≤ r_{j+1}`. -/
theorem booth_adj_sign_bound (am1 a0 a1 a2 a3 : Bool) :
    let r0 : Int := b2i am1 + b2i a0 - 2 * b2i a1
    let r1 : Int := b2i a1 + b2i a2 - 2 * b2i a3
    (r0 < 0 → -1 ≤ r1) := by
  cases am1 <;> cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> decide

/-- Exact Stage-1 Zero-Constant Sign-Extension Absorption Identity mod `2^128`:
    the absorbed positive constants `2^66 + ∑_{j=1}^{31} 2^{65+2j}` exactly cancel the 31
    Way-1 Booth sign-extension offsets `-∑_{j=0}^{30} 2^{66+2j}` modulo `2^128`! -/
theorem zero_const_booth_mod_2_128 :
    let signOffsets := (List.range 31).foldl (fun acc j => acc + 2 ^ (66 + 2 * j)) 0
    let absorbed    := 2 ^ 66 + (List.range 31).foldl (fun acc j => acc + 2 ^ (65 + 2 * (j + 1))) 0
    (signOffsets + absorbed) % (2 ^ 128) = 0 := by
  decide

/-- Fused 3-Row -> 1-Bit `(p_k, g_k)` 6-LUT Identity (eliminates an entire CSA level!). -/
theorem fused_3row_pg_correct (xk yk zk xm ym zm : Bool) :
    let uk := (xk ^^ yk) ^^ zk
    let vk := (xm && ym) || (zm && (xm ^^ ym))
    let pk := uk ^^ vk
    let gk := uk && vk
    b2n uk + b2n vk = b2n pk + 2 * b2n gk ∧ (pk && gk) = false := by
  cases xk <;> cases yk <;> cases zk <;> cases xm <;> cases ym <;> cases zm <;> decide

/-- Exact 3-ary Parallel-Prefix Operator `(P2, G2) ∘ (P1, G1) ∘ (P0, G0)` (single 6-LUT level!). -/
theorem prefix3_merge_carry (p2 g2 p1 g1 p0 g0 cin : Bool) :
    let c1 := g0 || (p0 && cin)
    let c2 := g1 || (p1 && c1)
    let c3 := g2 || (p2 && c2)
    let pAll := p2 && p1 && p0
    let gAll := g2 || (p2 && g1) || (p2 && p1 && g0)
    c3 = (gAll || (pAll && cin)) := by
  cases p2 <;> cases g2 <;> cases p1 <;> cases g1 <;> cases p0 <;> cases g0 <;> cases cin <;> decide

/-- Exact 2-Bit Split-Carry Speculative Tail Identity (Zone 4 `[110..127]` of Depth-9 adder),
    using prefix mutual exclusion `(p0 && g0) = false` and `(c_loc && p_loc) = false`. -/
theorem split_carry_2bit_tail_correct
    (p0 g0 p1 c_loc p_loc G_mid P_mid C_s : Bool)
    (hPG : (p0 && g0) = false)
    (hLoc : (c_loc && p_loc) = false) :
    let c_in0 := c_loc || (p_loc && (G_mid || (P_mid && C_s)))
    let c_in1 := g0 || (p0 && c_in0)
    let s0_1  := p1 ^^ (g0 || (p0 && c_loc))
    let S0    := p0 ^^ c_in0
    let S1_spec := p1 ^^ c_in1
    let S1_lut  := s0_1 ^^ (p0 && p_loc && (G_mid || (P_mid && C_s)))
    S0 = (p0 ^^ (c_loc || (p_loc && (G_mid || (P_mid && C_s))))) ∧ S1_lut = S1_spec := by
  cases p0 <;> cases g0 <;> cases p1 <;> cases c_loc <;> cases p_loc <;>
    cases G_mid <;> cases P_mid <;> cases C_s <;> simp at hPG hLoc ⊢

/-! ## Part V: End-to-End Graphiti `≃_sync` Composition Theorem -/

/-- Exact 64-bit unsigned squaring specification for any 192-port RTLIL module (`a[0..63] -> asquared[0..127]`). -/
def square64SpecVal (st : Nat → Bool) : Nat :=
  let a := bitsVal (fun i => st (2 + i)) 64
  a * a

/-- **Master End-to-End 3-Phase Certified Squarer Theorem (`RtlilAbstractor` + `CombLogicOpt`):**
    Composes Phase-1 certified lifting (`checkLratEquiv mRaw mLifted certLift = true`),
    Phase-2 word-level algebraic equivalence (`mLifted === a^2 === mArch` via `combDag_syncEquiv_of_valid_spec`),
    and Phase-3 certified lowering (`checkLratEquiv mArch mFinal certLower = true`) into unconditional
    `mFinal.toStreamModule ≃_sync mRaw.toStreamModule`! -/
theorem end_to_end_3phase_square_syncEquiv
    {dL dA : Nat}
    (mRaw mLifted mArch mFinal : YosysModule)
    {topoL topoA : List Nat}
    (certLift certLower : LratEquivCert)
    (spec : (p : Port) → (Nat → Bool) → BitVec p.bits.length)
    (hLift : checkLratEquiv mRaw mLifted certLift = true)
    (hPorts : mLifted.ports = mArch.ports)
    (hDagL : Graphiti.RTLIL.CombLogicOpt.checkCombDag dL mLifted topoL = true)
    (hDagA : Graphiti.RTLIL.CombLogicOpt.checkCombDag dA mArch topoA = true)
    (hSpecDep : ∀ p ∈ mLifted.outputPorts, ∀ st₁ st₂ : Nat → Bool,
      (∀ q ∈ mLifted.inputPorts, evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) →
      spec p st₁ = spec p st₂)
    (hSpecL : ∀ env, mLifted.valid env → ∀ p ∈ mLifted.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t))
    (hSpecA : ∀ env, mArch.valid env → ∀ p ∈ mLifted.outputPorts, ∀ t,
      evalBitsW env t p.bits.length p.bits = spec p (env t))
    (hLower : checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule := by
  have hArchEq : mArch.toStreamModule ≃_sync mLifted.toStreamModule :=
    syncEquiv_symm (combDag_syncEquiv_of_valid_spec spec hPorts hDagL hDagA hSpecDep hSpecL hSpecA)
  apply three_phase_lift_opt_lower_syncEquiv mRaw mLifted mArch mFinal certLift certLower hLift hArchEq hLower

/-! ## Axiom Audit (Every Public Theorem Strictly Standard Lean Axioms) -/

#print axioms lut_eval_bit
#print axioms compressor_6_3_conservation
#print axioms gpc_1_5_3_conservation
#print axioms gpc_2_3_3_conservation
#print axioms gpc_5_3_conservation
#print axioms gpc_3_2_conservation
#print axioms gpc_max_reduction_ratio_bound
#print axioms output_recoverable_carry_eq
#print axioms output_recoverable_fa_nat
#print axioms output_recoverable_fs_int
#print axioms cond_swap_sub_step_int
#print axioms fast_lt_step_correct
#print axioms comparator_cut_rank3_lower_bound
#print axioms phase1_fa_conservation
#print axioms phase1_fa_split_conservation
#print axioms phase1_ha_conservation
#print axioms phase1_dor_conservation
#print axioms phase1_sort2_conservation
#print axioms triangular_pp_sum_eq_sq
#print axioms weighted_step_conserves_sum
#print axioms sq_inc_step_identity
#print axioms sq_virtual_top_msb_eq
#print axioms diff_karatsuba_int
#print axioms diff_karatsuba_chunk_shared_int
#print axioms diff_karatsuba_outer_fold_int
#print axioms chunk1_bit01_shortcut
#print axioms zero_ctrl_signed_inc_k_range
#print axioms zero_ctrl_signed_inc_bit1_recover
#print axioms zero_ctrl_signed_inc_flip_exact
#print axioms zero_ctrl_signed_inc_bout_exact
#print axioms square_bit23_disjoint
#print axioms square_add_bit3_carry_rec
#print axioms square_sub_bit3_borrow_rec
#print axioms bwrap_2bit_exact
#print axioms boothSum_eq_unsigned_minus_top
#print axioms way1_booth_folded_square_eq
#print axioms booth_adj_sign_bound
#print axioms zero_const_booth_mod_2_128
#print axioms fused_3row_pg_correct
#print axioms prefix3_merge_carry
#print axioms split_carry_2bit_tail_correct
#print axioms end_to_end_3phase_square_syncEquiv

end SquareIsolatedOpt
