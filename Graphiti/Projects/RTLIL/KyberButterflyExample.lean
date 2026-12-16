/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.TimedJson
import Graphiti.Projects.RTLIL.CombStreamBridge

/-!
# End-to-End ML-KEM / Kyber (`q = 3329`) Pipelined Cooley-Tukey NTT Butterfly

Complete multi-layer hardware verification and verified RTLIL optimization of a 2-stage
pipelined 12-bit ML-KEM / Kyber Cooley-Tukey NTT butterfly (`q = 3329`):

1. **Real Yosys 0.71 RTLIL JSON Ingestion (`kyber_butterfly_base`):**
   - Synthesized from pure Verilog-2001 (`Verilog/kyber/kyber_butterfly_base.v`) via
     `read_verilog; proc; opt; write_json`.
   - Single positive-edge clock domain, zero unknown cells, zero `x/z` connections, exact
     JSON round-trip.
2. **Level-0 Number-Theoretic & Unconditional `BitVec` Ring Identities:**
   - Exact Barrett reduction (`q = 3329`, `μ = ⌊2²⁴ / 3329⌋ = 5039`):
     `∀ x < 3329 * 3329, barrett3329 x = x % 3329`.
   - Unconditional `BitVec` shift-add/CSD multiplier identities (valid even with wraparound):
     - `csd5039_bv36`: `(x <<< 12) + (x <<< 10) - (x <<< 6) - (x <<< 4) - x = x * 5039#36`
     - `shiftAdd3329_bv24`: `(q <<< 11) + (q <<< 10) + (q <<< 8) + q = q * 3329#24`
   - Full ML-KEM Cooley-Tukey specification proved directly on `kyber_butterfly_base`:
     `out_u (t + 2) ≡ a t + w t * b t (mod 3329)` and
     `out_v (t + 2) ≡ a t - w t * b t (mod 3329)`.
3. **Executable Multi-Level RTLIL Graph Rewrite (`optimizeKyberButterfly`):**
   - **Sequential retiming:** moves `t_r1` backward across the entire Barrett reduction into
     a 24-bit `prod_r1 <= w * b` register (`init = 0`), balancing Stage 1 and Stage 2.
   - **Algebraic strength reduction with zero-cost wire splicing:** replaces `* 5039` with a
     balanced 36-bit CSD add/sub tree and `* 3329` with a balanced 2-level 24-bit adder tree
     (0 shift cells, multipliers cut from 3 down to 1).
   - **100% Unconditional Cycle-Exact Wire-Level Equivalence:**
     `kyber_butterfly_base.toStreamModule ≃_sync kyber_butterfly_opt.toStreamModule` for ALL
     12-bit inputs `0..4095` on EVERY cycle `t ≥ 0` (including startup cycles 0 and 1),
     automatically transferring the ML-KEM Cooley-Tukey functional theorem to `kyber_butterfly_opt`.
4. **Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` Prefix-Stream Refinement (`CombStreamBridge`):**
   - Kernel-verified `checkSTA` proves `kyber_butterfly_base` requires `period = 57` while
     `kyber_butterfly_opt` closes STA at `period = 25` (**2.28× faster Fmax**).
   - `kyber_opt_timed_end_to_end`: any glitchy ns-scale execution of `kyber_butterfly_opt`
     samples at clock edges to exact ML-KEM Cooley-Tukey `(a ± w·b) mod 3329`.
   - `kyber_opt_prefix_refines_layer1`: native Graphiti `⊑` refinement for `CombinationalStream`.
-/

namespace Graphiti.RTLIL.KyberButterflyExample

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Timed
open Graphiti.RTLIL.CombStreamBridge

/-! ## Part 1: Real Yosys JSON Ingestion (`kyber_butterfly_base`) -/

/-- Baseline 2-stage Kyber Cooley-Tukey NTT butterfly synthesized by real Yosys 0.71
    (`read_verilog kyber_butterfly_base.v; proc; opt; write_json kyber_butterfly_base.json`). -/
def kyber_butterfly_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/kyber/kyber_butterfly_base.json" "kyber_butterfly"

/-- Check that a `YosysModule` contains zero `.unknown` cells. -/
def hasNoUnknownCells (m : YosysModule) : Bool :=
  m.cells.all fun c => match c.spec with | .unknown _ => false | _ => true

/-- Check that a bit list contains no `.x` or `.z` bits. -/
def bitsNoXZ (bs : List Bit) : Bool :=
  bs.all fun | .x | .z => false | _ => true

/-- Check that a `YosysModule` has zero `.x`/`.z` port or cell connections. -/
def hasNoXZ (m : YosysModule) : Bool :=
  m.ports.all (fun p => bitsNoXZ p.bits) &&
  m.cells.all fun c =>
    match c.spec with
    | .unary _ _ _ _ a y => bitsNoXZ a && bitsNoXZ y
    | .binary _ _ _ _ _ _ a b y => bitsNoXZ a && bitsNoXZ b && bitsNoXZ y
    | .mux _ a b s y | .pmux _ _ a b s y => bitsNoXZ a && bitsNoXZ b && bitsNoXZ s && bitsNoXZ y
    | .lut _ _ a y => bitsNoXZ a && bitsNoXZ y
    | .ff _ d q => bitsNoXZ d && bitsNoXZ q
    | .dff _ _ clk d q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ q
    | .dffe _ _ _ clk d en q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ en && bitsNoXZ q
    | .sdff _ _ _ _ clk d srst q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ srst && bitsNoXZ q
    | .sdffe _ _ _ _ _ clk d en srst q | .sdffce _ _ _ _ _ clk d en srst q =>
      bitsNoXZ clk && bitsNoXZ d && bitsNoXZ en && bitsNoXZ srst && bitsNoXZ q
    | .mem _ _ _ _ _ _ _ => true
    | .unknown _ => false

#guard kyber_butterfly_base.isSingleClockDomain == true
#guard hasNoUnknownCells kyber_butterfly_base == true
#guard hasNoXZ kyber_butterfly_base == true
#guard parseYosysModule kyber_butterfly_base.toJsonString "kyber_butterfly" == .ok kyber_butterfly_base

/-! ## Part 2: Level-0 Algebraic & Number-Theoretic Correctness (ML-KEM `q = 3329`) -/

/-- ML-KEM / Kyber prime modulus `q = 3329`. -/
abbrev kyberQ : Nat := 3329

/-- Barrett reciprocal constant `μ = ⌊2²⁴ / 3329⌋ = 5039`. -/
abbrev barrettMu : Nat := 5039

/-- Exact integer Barrett reduction modulo `3329` with shift `k = 24`, `μ = 5039`. -/
def barrett3329 (x : Nat) : Nat :=
  let q := (x * 5039) / 2 ^ 24
  let r := x - q * 3329
  if 3329 ≤ r then r - 3329 else r

/-- **Exact Barrett Reduction Theorem (ML-KEM `q = 3329`):**
    For every product `x < 3329²`, `barrett3329 x = x % 3329`. -/
theorem barrett3329_eq_mod (x : Nat) (hx : x < 3329 * 3329) :
    barrett3329 x = x % 3329 := by
  unfold barrett3329
  dsimp only
  split <;> omega

/-- Helper: left-shifting any `BitVec w` by `k` equals multiplying by `2^k` in `BitVec w`. -/
theorem bv_shiftLeft_eq_mul_pow {w : Nat} (x : BitVec w) (k : Nat) :
    x <<< k = x * BitVec.ofNat w (2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_shiftLeft, BitVec.toNat_mul, Nat.shiftLeft_eq, Nat.mul_mod_mod]

/-- **Unconditional 36-bit CSD Multiplier Identity (`* 5039`):**
    `5039 = 2¹² + 2¹⁰ - 2⁶ - 2⁴ - 1`, valid for ALL 36-bit vectors (including wraparound). -/
theorem csd5039_bv36 (x : BitVec 36) :
    (x <<< 12) + (x <<< 10) - (x <<< 6) - (x <<< 4) - x = x * 5039#36 := by
  simp only [bv_shiftLeft_eq_mul_pow]
  have h1 : x = x * 1#36 := by simp
  conv_lhs => rhs; rw [h1]
  rw [← BitVec.mul_add, ← BitVec.mul_sub, ← BitVec.mul_sub, ← BitVec.mul_sub]
  rfl

/-- Balanced-tree form of `csd5039_bv36` (minimizes combinational adder depth to 3 levels). -/
theorem csd5039_bv36_balanced (x : BitVec 36) :
    ((x <<< 12) + (x <<< 10)) - (((x <<< 6) + (x <<< 4)) + x) = x * 5039#36 := by
  simp only [bv_shiftLeft_eq_mul_pow]
  have h1 : x = x * 1#36 := by simp
  conv_lhs => rhs; rhs; rw [h1]
  rw [← BitVec.mul_add, ← BitVec.mul_add, ← BitVec.mul_add, ← BitVec.mul_sub]
  rfl

/-- **Unconditional 24-bit Shift-Add Multiplier Identity (`* 3329`):**
    `3329 = 2¹¹ + 2¹⁰ + 2⁸ + 1`, valid for ALL 24-bit vectors (including wraparound). -/
theorem shiftAdd3329_bv24 (q : BitVec 24) :
    (q <<< 11) + (q <<< 10) + (q <<< 8) + q = q * 3329#24 := by
  simp only [bv_shiftLeft_eq_mul_pow]
  have h1 : q = q * 1#24 := by simp
  conv_lhs => rhs; rw [h1]
  rw [← BitVec.mul_add, ← BitVec.mul_add, ← BitVec.mul_add]
  rfl

/-- Balanced 2-level tree form of `shiftAdd3329_bv24` (reduces adder depth from 3 to 2). -/
theorem shiftAdd3329_bv24_balanced (q : BitVec 24) :
    ((q <<< 11) + (q <<< 10)) + ((q <<< 8) + q) = q * 3329#24 := by
  simp only [bv_shiftLeft_eq_mul_pow]
  have h1 : q = q * 1#24 := by simp
  conv_lhs => rhs; rhs; rw [h1]
  rw [← BitVec.mul_add, ← BitVec.mul_add, ← BitVec.mul_add]
  rfl

/-- Pure bit-accurate `BitVec` specification of the hardware Barrett reduction datapath. -/
def barrettBV (prod : BitVec 24) : BitVec 12 :=
  let barrett_p : BitVec 36 := prod.zeroExtend 36 * 5039#36
  let qhat : BitVec 12 := barrett_p.extractLsb' 24 12
  let qmul : BitVec 24 := qhat.zeroExtend 24 * 3329#24
  let rem24 : BitVec 24 := prod - qmul
  let rem : BitVec 13 := rem24.truncate 13
  let rem_sub : BitVec 13 := rem - 3329#13
  evalMux (rem.truncate 12) (rem_sub.truncate 12) (BitVec.ofBool ((3329#13).ule rem))

/-- Pure bit-accurate `BitVec` specification of Stage-2 modular addition `u = (a + t) mod 3329`. -/
def butterflyU (a t : BitVec 12) : BitVec 12 :=
  let sum : BitVec 13 := a.zeroExtend 13 + t.zeroExtend 13
  let sum_sub : BitVec 13 := sum - 3329#13
  evalMux (sum.truncate 12) (sum_sub.truncate 12) (BitVec.ofBool ((3329#13).ule sum))

/-- Pure bit-accurate `BitVec` specification of Stage-2 modular subtraction `v = (a - t) mod 3329`. -/
def butterflyV (a t : BitVec 12) : BitVec 12 :=
  let diff_ge : BitVec 12 := a - t
  let diff_lt : BitVec 13 := (a.zeroExtend 13 + 3329#13) - t.zeroExtend 13
  evalMux (diff_lt.truncate 12) diff_ge (BitVec.ofBool (t.ule a))

@[simp] theorem barrettBV_zero : barrettBV 0#24 = 0#12 := by decide
@[simp] theorem butterflyU_zero : butterflyU 0#12 0#12 = 0#12 := by decide
@[simp] theorem butterflyV_zero : butterflyV 0#12 0#12 = 0#12 := by decide

/-- Bit-accurate hardware Barrett reduction equals `prod.toNat % 3329` for all valid products. -/
theorem barrettBV_toNat (prod : BitVec 24) (hprod : prod.toNat < 3329 * 3329) :
    (barrettBV prod).toNat = prod.toNat % 3329 := by
  have hB : barrett3329 prod.toNat = prod.toNat % 3329 := barrett3329_eq_mod prod.toNat hprod
  unfold barrettBV evalMux
  simp only [BitVec.zeroExtend, BitVec.truncate]
  have h1 : (prod.setWidth 36 * 5039#36).toNat = prod.toNat * 5039 := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  have hq : ((prod.setWidth 36 * 5039#36).extractLsb' 24 12).toNat = (prod.toNat * 5039) / 2 ^ 24 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, h1]
    omega
  have hqm : (((prod.setWidth 36 * 5039#36).extractLsb' 24 12).setWidth 24 * 3329#24).toNat =
      ((prod.toNat * 5039) / 2 ^ 24) * 3329 := by
    simp only [BitVec.toNat_mul, BitVec.toNat_setWidth, BitVec.toNat_ofNat, hq]
    omega
  have hrem24 : (prod - ((prod.setWidth 36 * 5039#36).extractLsb' 24 12).setWidth 24 * 3329#24).toNat =
      prod.toNat - ((prod.toNat * 5039) / 2 ^ 24) * 3329 := by
    rw [BitVec.toNat_sub, hqm]
    omega
  have hrem13 : ((prod - ((prod.setWidth 36 * 5039#36).extractLsb' 24 12).setWidth 24 * 3329#24).setWidth 13).toNat =
      prod.toNat - ((prod.toNat * 5039) / 2 ^ 24) * 3329 := by
    rw [BitVec.toNat_setWidth, hrem24]
    omega
  have hule : ((3329#13).ule
      ((prod - ((prod.setWidth 36 * 5039#36).extractLsb' 24 12).setWidth 24 * 3329#24).setWidth 13)) =
      decide (3329 ≤ prod.toNat - ((prod.toNat * 5039) / 2 ^ 24) * 3329) := by
    rw [BitVec.ule, hrem13]
    rfl
  rw [hule]
  by_cases hge : 3329 ≤ prod.toNat - ((prod.toNat * 5039) / 2 ^ 24) * 3329
  · simp only [hge, decide_true, BitVec.ofBool_true, BitVec.reduceBEq, ↓reduceIte]
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hrem13, BitVec.toNat_ofNat]
    unfold barrett3329 at hB
    simp only [hge, ↓reduceIte] at hB
    omega
  · simp only [hge, decide_false, BitVec.ofBool_false, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_setWidth, hrem13]
    unfold barrett3329 at hB
    simp only [hge, ↓reduceIte] at hB
    omega

/-- Stage-2 modular addition matches `(a + t) % 3329` for canonical operands `< 3329`. -/
theorem butterflyU_toNat (a t : BitVec 12) (ha : a.toNat < 3329) (ht : t.toNat < 3329) :
    (butterflyU a t).toNat = (a.toNat + t.toNat) % 3329 := by
  unfold butterflyU evalMux
  simp only [BitVec.zeroExtend, BitVec.truncate]
  have hsum : (a.setWidth 13 + t.setWidth 13).toNat = a.toNat + t.toNat := by
    rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    omega
  have hule : ((3329#13).ule (a.setWidth 13 + t.setWidth 13)) = decide (3329 ≤ a.toNat + t.toNat) := by
    rw [BitVec.ule, hsum]
    rfl
  rw [hule]
  by_cases hge : 3329 ≤ a.toNat + t.toNat
  · simp only [hge, decide_true, BitVec.ofBool_true, BitVec.reduceBEq, ↓reduceIte]
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, hsum, BitVec.toNat_ofNat]
    omega
  · simp only [hge, decide_false, BitVec.ofBool_false, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_setWidth, hsum]
    omega

/-- Stage-2 modular subtraction matches `(a + 3329 - t) % 3329` for canonical operands `< 3329`. -/
theorem butterflyV_toNat (a t : BitVec 12) (ha : a.toNat < 3329) (ht : t.toNat < 3329) :
    (butterflyV a t).toNat = (a.toNat + 3329 - t.toNat) % 3329 := by
  unfold butterflyV evalMux
  simp only [BitVec.zeroExtend, BitVec.truncate]
  have hule : t.ule a = decide (t.toNat ≤ a.toNat) := by
    rw [BitVec.ule]
  rw [hule]
  by_cases hge : t.toNat ≤ a.toNat
  · simp only [hge, decide_true, BitVec.ofBool_true, BitVec.reduceBEq, ↓reduceIte]
    rw [BitVec.toNat_sub]
    omega
  · simp only [hge, decide_false, BitVec.ofBool_false, BitVec.reduceBEq, Bool.false_eq_true, ↓reduceIte]
    rw [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_add,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

/-! ## Part 3: Zero-Cost Wire-Splicing Helpers & `kyber_butterfly_base` Functional Spec -/

/-- Zero-cost RTLIL wire splicing for constant left shift `bs <<< k` at target width `w`:
    prepends `k` `.zero` bits and pads MSBs with `.zero`, emitting 0 shift cells. -/
def shlBits (w : Nat) (bs : List Bit) (k : Nat) : List Bit :=
  (List.replicate k Bit.zero ++ bs ++ List.replicate w Bit.zero).take w

theorem length_shlBits (w : Nat) (bs : List Bit) (k : Nat) :
    (shlBits w bs k).length = w := by
  simp only [shlBits, List.length_take, List.length_append, List.length_replicate]
  omega

/-- Zero-cost wire splicing `shlBits w bs k` evaluates identically to `BitVec` left shift `<<< k`
    for ALL `env`, `t`, `w`, `bs`, `k`. -/
theorem evalBitsW_shlBits (env : NetEnv) (t w : Nat) (bs : List Bit) (k : Nat) :
    evalBitsW env t w (shlBits w bs k) = (evalBitsW env t w bs) <<< k := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBitsW_getLsbD, BitVec.getLsbD_shiftLeft, evalBitsW_getLsbD]
  have hlen : i < (shlBits w bs k).length := by rwa [length_shlBits]
  simp only [hi, decide_true, Bool.true_and, hlen, ↓reduceDIte]
  by_cases hik : i < k
  · have hnot : ¬ k ≤ i := by omega
    have hget : (shlBits w bs k)[i]'hlen = Bit.zero := by
      simp only [shlBits, List.getElem_take]
      rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
      simp
    simp [hnot, hget]
  · have hsubw : i - k < w := by omega
    by_cases hbs : i - k < bs.length
    · have hget : (shlBits w bs k)[i]'hlen = bs[i - k]'hbs := by
        simp only [shlBits, List.getElem_take]
        rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
        simp
      simp [hsubw, hbs, hget]
      omega
    · have hget : (shlBits w bs k)[i]'hlen = Bit.zero := by
        simp only [shlBits, List.getElem_take]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      simp [hsubw, hbs, hget]

/-- Evaluating a contiguous net-bit block `freshNetBits lo w` recovers `v` whenever
    each bit `lo + i` matches `v.getLsbD i`. -/
theorem evalBitsW_freshNetBits {w : Nat} (env : NetEnv) (t lo : Nat) (v : BitVec w)
    (h : ∀ i, i < w → env t (lo + i) = v.getLsbD i) :
    evalBitsW env t w (freshNetBits lo w) = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and, freshNetBits, List.length_map, List.length_range,
    ↓reduceDIte, List.getElem_map, List.getElem_range, evalBit]
  apply h i hi

/-- Slicing a contiguous bit block `[lo + off .. lo + off + w' - 1]` from `[lo .. lo + w - 1]`
    equals `BitVec.extractLsb' off w'`. -/
theorem evalBitsW_extract_freshNetBits {w : Nat} (env : NetEnv) (t lo off w' : Nat)
    (hbound : off + w' ≤ w) :
    evalBitsW env t w' (freshNetBits (lo + off) w') =
      (evalBitsW env t w (freshNetBits lo w)).extractLsb' off w' := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, evalBitsW_getLsbD]
  have h2 : off + i < w := by omega
  simp only [hi, h2, decide_true, Bool.true_and, freshNetBits, List.length_map, List.length_range,
    ↓reduceDIte, List.getElem_map, List.getElem_range, evalBit, Nat.add_assoc]

/-- Truncating the LSBs of a contiguous bit block equals `BitVec.truncate`. -/
theorem evalBitsW_truncate_freshNetBits {w : Nat} (env : NetEnv) (t lo w' : Nat) (h : w' ≤ w) :
    evalBitsW env t w' (freshNetBits lo w') =
      (evalBitsW env t w (freshNetBits lo w)).truncate w' := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.truncate, BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  have h2 : i < w := by omega
  simp only [hi, h2, decide_true, Bool.true_and, freshNetBits, List.length_map, List.length_range,
    ↓reduceDIte, List.getElem_map, List.getElem_range, evalBit]

/-- Appending a `.zero` MSB bit to a `w`-bit list equals `zeroExtend (w + 1)`. -/
theorem evalBitsW_append_zero (env : NetEnv) (t w : Nat) (bs : List Bit) (hlen : bs.length = w) :
    evalBitsW env t (w + 1) (bs ++ [Bit.zero]) = (evalBitsW env t w bs).zeroExtend (w + 1) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  have hlen1 : i < (bs ++ [Bit.zero]).length := by simp [hlen]; omega
  simp only [hi, decide_true, Bool.true_and, hlen1, ↓reduceDIte]
  by_cases hiw : i < w
  · have hiw' : i < bs.length := by omega
    simp only [hiw, decide_true, Bool.true_and, hiw', ↓reduceDIte,
      List.getElem_append_left hiw']
  · have hiEq : i = w := by omega
    subst hiEq
    simp only [Nat.lt_irrefl, decide_false, Bool.false_and]
    rw [List.getElem_append_right (by omega)]
    simp [hlen]

/-- Evaluating a `w₁`-bit list at width `w₂ ≥ w₁` equals `zeroExtend w₂`. -/
theorem evalBitsW_zeroExtend_of_le (env : NetEnv) (t w₁ w₂ : Nat) (bs : List Bit)
    (hlen : bs.length = w₁) (_hle : w₁ ≤ w₂) :
    evalBitsW env t w₂ bs = (evalBitsW env t w₁ bs).zeroExtend w₂ := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hiw : i < w₁
  · have hlt : i < bs.length := by omega
    simp only [hiw, decide_true, Bool.true_and, hlt, ↓reduceDIte]
  · have hge : ¬ i < bs.length := by omega
    simp only [hiw, decide_false, Bool.false_and, hge, ↓reduceDIte]

/-- Pure Stage-1 12×12→24-bit unsigned multiplication `w * b`. -/
@[simp] def mulWB (w b : BitVec 12) : BitVec 24 :=
  w.zeroExtend 24 * b.zeroExtend 24

/-- Cycle-exact equations of a Kyber NTT butterfly for ALL 12-bit inputs `0..4095` on EVERY cycle. -/
structure KyberIOEqs (m : YosysModule) (env : NetEnv) : Prop where
  u0 : m.portSig env "out_u" 12 0 = 0#12
  v0 : m.portSig env "out_v" 12 0 = 0#12
  u1 : m.portSig env "out_u" 12 1 = 0#12
  v1 : m.portSig env "out_v" 12 1 = 0#12
  u2 : ∀ t, m.portSig env "out_u" 12 (t + 2) =
         butterflyU (m.portSig env "a" 12 t)
           (barrettBV (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t)))
  v2 : ∀ t, m.portSig env "out_v" 12 (t + 2) =
         butterflyV (m.portSig env "a" 12 t)
           (barrettBV (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t)))

/-- Extract exact cycle-by-cycle IO behavior directly from `kyber_butterfly_base.valid env`. -/
theorem kyber_base_io_eqs (env : NetEnv) (hv : kyber_butterfly_base.valid env) :
    KyberIOEqs kyber_butterfly_base env := by
  have hu0  : evalBitsW env 0 12 (freshNetBits 39 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 39 12) 0#12 hv
  have hv0  : evalBitsW env 0 12 (freshNetBits 51 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 51 12) 0#12 hv
  have ha10 : evalBitsW env 0 12 (freshNetBits 197 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 197 12) 0#12 hv
  have ht10 : evalBitsW env 0 12 (freshNetBits 209 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 209 12) 0#12 hv
  have hMul1  := hv.cell "$kyber_butterfly_base.v:13$mul$1"
  have hMul2  := hv.cell "$kyber_butterfly_base.v:14$mul$2"
  have hMul3  := hv.cell "$kyber_butterfly_base.v:16$mul$3"
  have hSub4  := hv.cell "$kyber_butterfly_base.v:17$sub$4"
  have hSub5  := hv.cell "$kyber_butterfly_base.v:19$sub$5"
  have hGe6   := hv.cell "$kyber_butterfly_base.v:20$ge$6"
  have hMux7  := hv.cell "$kyber_butterfly_base.v:20$ternary$7"
  have hAdd8  := hv.cell "$kyber_butterfly_base.v:26$add$8"
  have hSub9  := hv.cell "$kyber_butterfly_base.v:27$sub$9"
  have hGe10  := hv.cell "$kyber_butterfly_base.v:28$ge$10"
  have hMux11 := hv.cell "$kyber_butterfly_base.v:28$ternary$11"
  have hSub12 := hv.cell "$kyber_butterfly_base.v:30$sub$12"
  have hAdd13 := hv.cell "$kyber_butterfly_base.v:31$add$13"
  have hSub14 := hv.cell "$kyber_butterfly_base.v:31$sub$14"
  have hGe15  := hv.cell "$kyber_butterfly_base.v:32$ge$15"
  have hMux16 := hv.cell "$kyber_butterfly_base.v:32$ternary$16"
  have hDffU  := hv.cell "$procdff$19"
  have hDffV  := hv.cell "$procdff$20"
  have hDffA  := hv.cell "$procdff$21"
  have hDffT  := hv.cell "$procdff$22"
  yosys_simp [kyber_butterfly_base] at hMul1 hMul2 hMul3 hSub4 hSub5 hGe6 hMux7 hAdd8 hSub9 hGe10 hMux11 hSub12 hAdd13 hSub14 hGe15 hMux16 hDffU hDffV hDffA hDffT
  -- Stage 1 Barrett equation: `t k = barrettBV (mulWB (w k) (b k))`
  have ht_eq : ∀ k, evalBitsW env k 12 (freshNetBits 185 12) =
      barrettBV (mulWB (evalBitsW env k 12 (freshNetBits 27 12))
                       (evalBitsW env k 12 (freshNetBits 15 12))) := by
    intro k
    have h1 : evalBitsW env k 24 (freshNetBits 63 24) =
        mulWB (evalBitsW env k 12 (freshNetBits 27 12))
              (evalBitsW env k 12 (freshNetBits 15 12)) := hMul1 k
    have h2 : evalBitsW env k 36 (freshNetBits 87 36) =
        (evalBitsW env k 24 (freshNetBits 63 24)).zeroExtend 36 * 5039#36 := hMul2 k
    have hqhat : evalBitsW env k 12 (freshNetBits 111 12) =
        (evalBitsW env k 36 (freshNetBits 87 36)).extractLsb' 24 12 :=
      evalBitsW_extract_freshNetBits env k 87 24 12 (by omega)
    have h3 : evalBitsW env k 24 (freshNetBits 123 24) =
        (evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 * 3329#24 := hMul3 k
    have h4 : evalBitsW env k 24 (freshNetBits 147 24) =
        evalBitsW env k 24 (freshNetBits 63 24) - evalBitsW env k 24 (freshNetBits 123 24) := hSub4 k
    have hrem : evalBitsW env k 13 (freshNetBits 147 13) =
        (evalBitsW env k 24 (freshNetBits 147 24)).truncate 13 :=
      evalBitsW_truncate_freshNetBits env k 147 13 (by omega)
    have hrem12 : evalBitsW env k 12 (freshNetBits 147 12) =
        (evalBitsW env k 13 (freshNetBits 147 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 147 12 (by omega)
    have h5 : evalBitsW env k 13 (freshNetBits 171 13) =
        evalBitsW env k 13 (freshNetBits 147 13) - 3329#13 := hSub5 k
    have h5_12 : evalBitsW env k 12 (freshNetBits 171 12) =
        (evalBitsW env k 13 (freshNetBits 171 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 171 12 (by omega)
    have h6 : evalBitsW env k 1 [.net 184] =
        BitVec.ofBool ((3329#13).ule (evalBitsW env k 13 (freshNetBits 147 13))) := hGe6 k
    have h7 : evalBitsW env k 12 (freshNetBits 185 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 147 12))
                (evalBitsW env k 12 (freshNetBits 171 12))
                (evalBitsW env k 1 [.net 184]) := hMux7 k
    unfold barrettBV
    rw [h7, hrem12, h5_12, h6, h5, hrem, h4, h3, hqhat, h2, h1]
  -- Stage 2 equations: `u_nxt k = butterflyU (a_r1 k) (t_r1 k)` and `v_nxt k = butterflyV (a_r1 k) (t_r1 k)`
  have hu_nxt : ∀ k, evalBitsW env k 12 (freshNetBits 248 12) =
      butterflyU (evalBitsW env k 12 (freshNetBits 197 12))
                 (evalBitsW env k 12 (freshNetBits 209 12)) := by
    intro k
    have ha13 : evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 197 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 197 12) (by decide)
    have ht13 : evalBitsW env k 13 (freshNetBits 209 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 209 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 209 12) (by decide)
    have h8 : evalBitsW env k 13 (freshNetBits 221 13) =
        evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) +
        evalBitsW env k 13 (freshNetBits 209 12 ++ [Bit.zero]) := hAdd8 k
    have h9 : evalBitsW env k 13 (freshNetBits 234 13) =
        evalBitsW env k 13 (freshNetBits 221 13) - 3329#13 := hSub9 k
    have h10 : evalBitsW env k 1 [.net 247] =
        BitVec.ofBool ((3329#13).ule (evalBitsW env k 13 (freshNetBits 221 13))) := hGe10 k
    have hsum12 : evalBitsW env k 12 (freshNetBits 221 12) =
        (evalBitsW env k 13 (freshNetBits 221 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 221 12 (by omega)
    have hsub12 : evalBitsW env k 12 (freshNetBits 234 12) =
        (evalBitsW env k 13 (freshNetBits 234 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 234 12 (by omega)
    have h11 : evalBitsW env k 12 (freshNetBits 248 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 221 12))
                (evalBitsW env k 12 (freshNetBits 234 12))
                (evalBitsW env k 1 [.net 247]) := hMux11 k
    unfold butterflyU
    rw [h11, hsum12, hsub12, h10, h9, h8, ha13, ht13]
  have hv_nxt : ∀ k, evalBitsW env k 12 (freshNetBits 299 12) =
      butterflyV (evalBitsW env k 12 (freshNetBits 197 12))
                 (evalBitsW env k 12 (freshNetBits 209 12)) := by
    intro k
    have ha13 : evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 197 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 197 12) (by decide)
    have ht13 : evalBitsW env k 13 (freshNetBits 209 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 209 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 209 12) (by decide)
    have h12 : evalBitsW env k 12 (freshNetBits 260 12) =
        evalBitsW env k 12 (freshNetBits 197 12) - evalBitsW env k 12 (freshNetBits 209 12) := hSub12 k
    have h13 : evalBitsW env k 13 (freshNetBits 272 13) =
        evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) + 3329#13 := hAdd13 k
    have h14 : evalBitsW env k 13 (freshNetBits 285 13) =
        evalBitsW env k 13 (freshNetBits 272 13) -
        evalBitsW env k 13 (freshNetBits 209 12 ++ [Bit.zero]) := hSub14 k
    have h14_12 : evalBitsW env k 12 (freshNetBits 285 12) =
        (evalBitsW env k 13 (freshNetBits 285 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 285 12 (by omega)
    have h15 : evalBitsW env k 1 [.net 298] =
        BitVec.ofBool ((evalBitsW env k 12 (freshNetBits 209 12)).ule
                       (evalBitsW env k 12 (freshNetBits 197 12))) := hGe15 k
    have h16 : evalBitsW env k 12 (freshNetBits 299 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 285 12))
                (evalBitsW env k 12 (freshNetBits 260 12))
                (evalBitsW env k 1 [.net 298]) := hMux16 k
    unfold butterflyV
    rw [h16, h14_12, h12, h15, h14, h13, ha13, ht13]
  have hdu : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 39 12) =
      evalBitsW env k 12 (freshNetBits 248 12) := hDffU
  have hdv : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 51 12) =
      evalBitsW env k 12 (freshNetBits 299 12) := hDffV
  have hda : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 197 12) =
      evalBitsW env k 12 (freshNetBits 3 12) := hDffA
  have hdt : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 209 12) =
      evalBitsW env k 12 (freshNetBits 185 12) := hDffT
  refine ⟨hu0, hv0, ?_, ?_, ?_, ?_⟩
  · have h := hdu 0
    rw [hu_nxt 0, ha10, ht10, butterflyU_zero] at h
    apply h
  · have h := hdv 0
    rw [hv_nxt 0, ha10, ht10, butterflyV_zero] at h
    apply h
  · intro t
    have h := hdu (t + 1)
    rw [hu_nxt (t + 1), hda t, hdt t, ht_eq t] at h
    apply h
  · intro t
    have h := hdv (t + 1)
    rw [hv_nxt (t + 1), hda t, hdt t, ht_eq t] at h
    apply h

/-- **ML-KEM Cooley-Tukey Butterfly Functional Specification (Generic over any module with `KyberIOEqs`):** -/
theorem cooley_tukey_of_io_eqs {m : YosysModule} {env : NetEnv}
    (hio : KyberIOEqs m env) (t : Nat)
    (ha : (m.portSig env "a" 12 t).toNat < 3329)
    (hb : (m.portSig env "b" 12 t).toNat < 3329)
    (hw : (m.portSig env "w" 12 t).toNat < 3329) :
    (m.portSig env "out_u" 12 (t + 2)).toNat =
      ((m.portSig env "a" 12 t).toNat + (m.portSig env "w" 12 t).toNat * (m.portSig env "b" 12 t).toNat) % 3329 ∧
    (m.portSig env "out_v" 12 (t + 2)).toNat =
      ((m.portSig env "a" 12 t).toNat + 3329 -
        ((m.portSig env "w" 12 t).toNat * (m.portSig env "b" 12 t).toNat) % 3329) % 3329 := by
  have hmul : (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t)).toNat =
      (m.portSig env "w" 12 t).toNat * (m.portSig env "b" 12 t).toNat := by
    simp only [mulWB, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have h1 : (m.portSig env "w" 12 t).toNat < 2 ^ 24 := by omega
    have h2 : (m.portSig env "b" 12 t).toNat < 2 ^ 24 := by omega
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
    have hprod : (m.portSig env "w" 12 t).toNat * (m.portSig env "b" 12 t).toNat < 3329 * 3329 :=
      Nat.mul_lt_mul'' hw hb
    apply Nat.mod_eq_of_lt
    omega
  have hprodLt : (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t)).toNat < 3329 * 3329 := by
    rw [hmul]
    apply Nat.mul_lt_mul'' hw hb
  have hbar : (barrettBV (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t))).toNat =
      ((m.portSig env "w" 12 t).toNat * (m.portSig env "b" 12 t).toNat) % 3329 := by
    rw [barrettBV_toNat _ hprodLt, hmul]
  have hbarLt : (barrettBV (mulWB (m.portSig env "w" 12 t) (m.portSig env "b" 12 t))).toNat < 3329 := by
    rw [hbar]; omega
  constructor
  · rw [hio.u2 t, butterflyU_toNat _ _ ha hbarLt, hbar, Nat.add_mod_mod]
  · rw [hio.v2 t, butterflyV_toNat _ _ ha hbarLt, hbar]

/-- **ML-KEM Cooley-Tukey Butterfly Functional Theorem directly on real Yosys JSON `kyber_butterfly_base`:** -/
theorem kyber_base_cooley_tukey (env : NetEnv) (hv : kyber_butterfly_base.valid env) (t : Nat)
    (ha : (kyber_butterfly_base.portSig env "a" 12 t).toNat < 3329)
    (hb : (kyber_butterfly_base.portSig env "b" 12 t).toNat < 3329)
    (hw : (kyber_butterfly_base.portSig env "w" 12 t).toNat < 3329) :
    (kyber_butterfly_base.portSig env "out_u" 12 (t + 2)).toNat =
      ((kyber_butterfly_base.portSig env "a" 12 t).toNat +
       (kyber_butterfly_base.portSig env "w" 12 t).toNat *
       (kyber_butterfly_base.portSig env "b" 12 t).toNat) % 3329 ∧
    (kyber_butterfly_base.portSig env "out_v" 12 (t + 2)).toNat =
      ((kyber_butterfly_base.portSig env "a" 12 t).toNat + 3329 -
       ((kyber_butterfly_base.portSig env "w" 12 t).toNat *
        (kyber_butterfly_base.portSig env "b" 12 t).toNat) % 3329) % 3329 :=
  cooley_tukey_of_io_eqs (kyber_base_io_eqs env hv) t ha hb hw

/-! ## Part 4: Multi-Level Verified RTLIL Rewrite (`optimizeKyberButterfly`) -/

/-- Substitute every occurrence of a bit in `oldBits` with the corresponding bit in `newBits`. -/
def substBits (oldBits newBits bs : List Bit) : List Bit :=
  bs.map fun b =>
    match oldBits.findIdx? (· == b) with
    | some i => newBits[i]?.getD b
    | none   => b

/-- Apply `substBits` to all input connections of a `CellSpec`. -/
def substCellSpec (oldBits newBits : List Bit) : CellSpec → CellSpec
  | .unary op aS wA wY a y => .unary op aS wA wY (substBits oldBits newBits a) y
  | .binary op aS bS wA wB wY a b y =>
    .binary op aS bS wA wB wY (substBits oldBits newBits a) (substBits oldBits newBits b) y
  | .mux w a b s y =>
    .mux w (substBits oldBits newBits a) (substBits oldBits newBits b) (substBits oldBits newBits s) y
  | .pmux w sw a b s y =>
    .pmux w sw (substBits oldBits newBits a) (substBits oldBits newBits b) (substBits oldBits newBits s) y
  | .ff w d q => .ff w (substBits oldBits newBits d) q
  | .dff w pol clk d q => .dff w pol clk (substBits oldBits newBits d) q
  | .dffe w pol enPol clk d en q =>
    .dffe w pol enPol clk (substBits oldBits newBits d) (substBits oldBits newBits en) q
  | .sdff w pol srstPol srstVal clk d srst q =>
    .sdff w pol srstPol srstVal clk (substBits oldBits newBits d) (substBits oldBits newBits srst) q
  | .sdffe w pol srstPol enPol srstVal clk d en srst q =>
    .sdffe w pol srstPol enPol srstVal clk (substBits oldBits newBits d)
      (substBits oldBits newBits en) (substBits oldBits newBits srst) q
  | .sdffce w pol srstPol enPol srstVal clk d en srst q =>
    .sdffce w pol srstPol enPol srstVal clk (substBits oldBits newBits d)
      (substBits oldBits newBits en) (substBits oldBits newBits srst) q
  | other => other

/-- Structurally recursive insertion sort (100% kernel-reducible by `rfl`). -/
def insertSorted {α : Type} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

def sortBy {α : Type} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertSorted le x (sortBy le xs)

/-- **Executable Multi-Level RTLIL Graph Optimization Pass:**
    1. **Sequential Retiming:** moves Stage-1 register `t_r1` backward across the entire Barrett
       reduction, registering `prod_r1 <= w * b` (24-bit `$dff`, `init = 0`) instead.
    2. **Algebraic CSD / Shift-Add Strength Reduction:** replaces `* 5039` with a 3-level
       36-bit CSD add/sub tree and `* 3329` with a 2-level 24-bit adder tree using zero-cost
       RTLIL wire splicing (`shlBits`, 0 shift cells).
    Cuts hardware multipliers from 3 down to 1 and balances Stage 1 / Stage 2 critical paths. -/
def optimizeKyberButterfly (m : YosysModule) : YosysModule :=
  let clkBits  := m.portBits "clk"
  let prodBits := m.netBits "prod"
  let tBits    := m.netBits "t"
  let tR1Bits  := m.netBits "t_r1"
  let baseId   := m.nextFreeBitId
  let prodR1Bits := freshNetBits baseId 24
  let pPosBits   := freshNetBits (baseId + 24) 36
  let pNeg1Bits  := freshNetBits (baseId + 60) 36
  let pNegBits   := freshNetBits (baseId + 96) 36
  let qHiBits    := freshNetBits (baseId + 132) 24
  let qLoBits    := freshNetBits (baseId + 156) 24
  let newCells := m.cells.flatMap fun c =>
    match c.spec with
    | .dff _ _ _ _ q =>
      if q == tR1Bits then
        [{ name := "$dff$prod_r1"
           spec := .dff 24 true clkBits prodBits prodR1Bits }]
      else [c]
    | .binary .mul false false 24 13 36 a b y =>
      if a == prodBits && bitsAreConst b && constBitsToNat b == 5039 then
        [ { name := "$add$csd5039_pos"
            spec := .binary .add false false 36 36 36
                      (shlBits 36 prodR1Bits 12) (shlBits 36 prodR1Bits 10) pPosBits },
          { name := "$add$csd5039_neg1"
            spec := .binary .add false false 36 36 36
                      (shlBits 36 prodR1Bits 6) (shlBits 36 prodR1Bits 4) pNeg1Bits },
          { name := "$add$csd5039_neg"
            spec := .binary .add false false 36 36 36
                      pNeg1Bits (shlBits 36 prodR1Bits 0) pNegBits },
          { name := "$sub$csd5039"
            spec := .binary .sub false false 36 36 36 pPosBits pNegBits y } ]
      else [c]
    | .binary .mul false false 12 12 24 a b y =>
      if bitsAreConst b && constBitsToNat b == 3329 then
        [ { name := "$add$q3329_hi"
            spec := .binary .add false false 24 24 24
                      (shlBits 24 a 11) (shlBits 24 a 10) qHiBits },
          { name := "$add$q3329_lo"
            spec := .binary .add false false 24 24 24
                      (shlBits 24 a 8) (shlBits 24 a 0) qLoBits },
          { name := "$add$q3329"
            spec := .binary .add false false 24 24 24 qHiBits qLoBits y } ]
      else [c]
    | .binary .sub aS bS wA wB wY a b y =>
      if a == prodBits then
        [{ c with spec := .binary .sub aS bS wA wB wY prodR1Bits b y }]
      else
        [{ c with spec := substCellSpec tR1Bits tBits c.spec }]
    | _ =>
      [{ c with spec := substCellSpec tR1Bits tBits c.spec }]
  let sortedCells := sortBy (fun c₁ c₂ => c₁.name ≤ c₂.name) newCells
  let filteredInits := m.inits.filter fun kv => !tR1Bits.contains (.net kv.1)
  let prodInits := prodR1Bits.filterMap fun | .net nid => some (nid, false) | _ => none
  let sortedInits := sortBy (fun a b => a.1 ≤ b.1) (filteredInits ++ prodInits)
  let filteredNets := m.netnames.filter fun kv => kv.1 != "t_r1"
  let extraNets : List (String × List Bit) := [
    ("prod_r1", prodR1Bits),
    ("p_pos",   pPosBits),
    ("p_neg1",  pNeg1Bits),
    ("p_neg",   pNegBits),
    ("q_hi",    qHiBits),
    ("q_lo",    qLoBits)
  ]
  let sortedNets := sortBy (fun a b => a.1 ≤ b.1) (filteredNets ++ extraNets)
  { m with
    cells    := sortedCells
    inits    := sortedInits
    netnames := sortedNets }

/-- Materialized kernel-reducible optimized Kyber butterfly netlist. -/
def kyber_butterfly_opt : YosysModule :=
  yosys_eval% (optimizeKyberButterfly kyber_butterfly_base)

set_option maxRecDepth 4096 in
/-- Definitional proof that `kyber_butterfly_opt` is the exact output of `optimizeKyberButterfly`. -/
theorem kyber_opt_eq :
    kyber_butterfly_opt = optimizeKyberButterfly kyber_butterfly_base := by
  rfl

-- Static structural & JSON round-trip verification of `kyber_butterfly_opt`:
#guard kyber_butterfly_opt.isSingleClockDomain == true
#guard hasNoUnknownCells kyber_butterfly_opt == true
#guard hasNoXZ kyber_butterfly_opt == true
#guard kyber_butterfly_base.sameInterface kyber_butterfly_opt == true
#guard parseYosysModule kyber_butterfly_opt.toJsonString "kyber_butterfly" == .ok kyber_butterfly_opt

-- Verify multiplier reduction: 3 `$mul` → 1 `$mul`, 0 shift cells!
def countMulCells (m : YosysModule) : Nat :=
  (m.cells.filter fun c => match c.spec with | .binary .mul .. => true | _ => false).length

#guard countMulCells kyber_butterfly_base == 3
#guard countMulCells kyber_butterfly_opt == 1

/-- Extract exact cycle-by-cycle IO behavior directly from `kyber_butterfly_opt.valid env`. -/
theorem kyber_opt_io_eqs (env : NetEnv) (hv : kyber_butterfly_opt.valid env) :
    KyberIOEqs kyber_butterfly_opt env := by
  have hu0  : evalBitsW env 0 12 (freshNetBits 39 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 39 12) 0#12 hv
  have hv0  : evalBitsW env 0 12 (freshNetBits 51 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 51 12) 0#12 hv
  have ha10 : evalBitsW env 0 12 (freshNetBits 197 12) = 0#12 :=
    evalBitsW_zero_of_inits (freshNetBits 197 12) 0#12 hv
  have hp10 : evalBitsW env 0 24 (freshNetBits 311 24) = 0#24 :=
    evalBitsW_zero_of_inits (freshNetBits 311 24) 0#24 hv
  have hMul1  := hv.cell "$kyber_butterfly_base.v:13$mul$1"
  have hDffP  := hv.cell "$dff$prod_r1"
  have hPos   := hv.cell "$add$csd5039_pos"
  have hNeg1  := hv.cell "$add$csd5039_neg1"
  have hNeg   := hv.cell "$add$csd5039_neg"
  have hCsd   := hv.cell "$sub$csd5039"
  have hQhi   := hv.cell "$add$q3329_hi"
  have hQlo   := hv.cell "$add$q3329_lo"
  have hQmul  := hv.cell "$add$q3329"
  have hSub4  := hv.cell "$kyber_butterfly_base.v:17$sub$4"
  have hSub5  := hv.cell "$kyber_butterfly_base.v:19$sub$5"
  have hGe6   := hv.cell "$kyber_butterfly_base.v:20$ge$6"
  have hMux7  := hv.cell "$kyber_butterfly_base.v:20$ternary$7"
  have hAdd8  := hv.cell "$kyber_butterfly_base.v:26$add$8"
  have hSub9  := hv.cell "$kyber_butterfly_base.v:27$sub$9"
  have hGe10  := hv.cell "$kyber_butterfly_base.v:28$ge$10"
  have hMux11 := hv.cell "$kyber_butterfly_base.v:28$ternary$11"
  have hSub12 := hv.cell "$kyber_butterfly_base.v:30$sub$12"
  have hAdd13 := hv.cell "$kyber_butterfly_base.v:31$add$13"
  have hSub14 := hv.cell "$kyber_butterfly_base.v:31$sub$14"
  have hGe15  := hv.cell "$kyber_butterfly_base.v:32$ge$15"
  have hMux16 := hv.cell "$kyber_butterfly_base.v:32$ternary$16"
  have hDffU  := hv.cell "$procdff$19"
  have hDffV  := hv.cell "$procdff$20"
  have hDffA  := hv.cell "$procdff$21"
  yosys_simp [kyber_butterfly_opt] at hMul1 hDffP hPos hNeg1 hNeg hCsd hQhi hQlo hQmul hSub4 hSub5 hGe6 hMux7 hAdd8 hSub9 hGe10 hMux11 hSub12 hAdd13 hSub14 hGe15 hMux16 hDffU hDffV hDffA
  -- Stage 2 CSD Barrett equation: `t k = barrettBV (prod_r1 k)` (for ALL `prod_r1 k : BitVec 24`)!
  have ht_eq : ∀ k, evalBitsW env k 12 (freshNetBits 185 12) =
      barrettBV (evalBitsW env k 24 (freshNetBits 311 24)) := by
    intro k
    have hpExt : evalBitsW env k 36 (freshNetBits 311 24) =
        (evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 :=
      evalBitsW_zeroExtend_of_le env k 24 36 (freshNetBits 311 24) (by decide) (by omega)
    have hPos' : evalBitsW env k 36 (freshNetBits 335 36) =
        ((evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 <<< 12) +
        ((evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 <<< 10) := by
      have hs12 := evalBitsW_shlBits env k 36 (freshNetBits 311 24) 12
      have hs10 := evalBitsW_shlBits env k 36 (freshNetBits 311 24) 10
      rw [hpExt] at hs12 hs10
      have hc : evalBitsW env k 36 (freshNetBits 335 36) =
          evalBitsW env k 36 (shlBits 36 (freshNetBits 311 24) 12) +
          evalBitsW env k 36 (shlBits 36 (freshNetBits 311 24) 10) := hPos k
      rw [hc, hs12, hs10]
    have hNeg1' : evalBitsW env k 36 (freshNetBits 371 36) =
        ((evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 <<< 6) +
        ((evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 <<< 4) := by
      have hs6 := evalBitsW_shlBits env k 36 (freshNetBits 311 24) 6
      have hs4 := evalBitsW_shlBits env k 36 (freshNetBits 311 24) 4
      rw [hpExt] at hs6 hs4
      have hc : evalBitsW env k 36 (freshNetBits 371 36) =
          evalBitsW env k 36 (shlBits 36 (freshNetBits 311 24) 6) +
          evalBitsW env k 36 (shlBits 36 (freshNetBits 311 24) 4) := hNeg1 k
      rw [hc, hs6, hs4]
    have hNeg' : evalBitsW env k 36 (freshNetBits 407 36) =
        evalBitsW env k 36 (freshNetBits 371 36) +
        (evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 := by
      have hs0 := evalBitsW_shlBits env k 36 (freshNetBits 311 24) 0
      rw [hpExt] at hs0
      have hc : evalBitsW env k 36 (freshNetBits 407 36) =
          evalBitsW env k 36 (freshNetBits 371 36) +
          evalBitsW env k 36 (shlBits 36 (freshNetBits 311 24) 0) := hNeg k
      simp [hc, hs0]
    have hBarP : evalBitsW env k 36 (freshNetBits 87 36) =
        (evalBitsW env k 24 (freshNetBits 311 24)).zeroExtend 36 * 5039#36 := by
      have hsub : evalBitsW env k 36 (freshNetBits 87 36) =
          evalBitsW env k 36 (freshNetBits 335 36) - evalBitsW env k 36 (freshNetBits 407 36) := hCsd k
      rw [hsub, hPos', hNeg', hNeg1', csd5039_bv36_balanced]
    have hqhat : evalBitsW env k 12 (freshNetBits 111 12) =
        (evalBitsW env k 36 (freshNetBits 87 36)).extractLsb' 24 12 :=
      evalBitsW_extract_freshNetBits env k 87 24 12 (by omega)
    have hqExt : evalBitsW env k 24 (freshNetBits 111 12) =
        (evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 :=
      evalBitsW_zeroExtend_of_le env k 12 24 (freshNetBits 111 12) (by decide) (by omega)
    have hQhi' : evalBitsW env k 24 (freshNetBits 443 24) =
        ((evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 <<< 11) +
        ((evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 <<< 10) := by
      have hs11 := evalBitsW_shlBits env k 24 (freshNetBits 111 12) 11
      have hs10 := evalBitsW_shlBits env k 24 (freshNetBits 111 12) 10
      rw [hqExt] at hs11 hs10
      have hc : evalBitsW env k 24 (freshNetBits 443 24) =
          evalBitsW env k 24 (shlBits 24 (freshNetBits 111 12) 11) +
          evalBitsW env k 24 (shlBits 24 (freshNetBits 111 12) 10) := hQhi k
      rw [hc, hs11, hs10]
    have hQlo' : evalBitsW env k 24 (freshNetBits 467 24) =
        ((evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 <<< 8) +
        (evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 := by
      have hs8 := evalBitsW_shlBits env k 24 (freshNetBits 111 12) 8
      have hs0 := evalBitsW_shlBits env k 24 (freshNetBits 111 12) 0
      rw [hqExt] at hs8 hs0
      have hc : evalBitsW env k 24 (freshNetBits 467 24) =
          evalBitsW env k 24 (shlBits 24 (freshNetBits 111 12) 8) +
          evalBitsW env k 24 (shlBits 24 (freshNetBits 111 12) 0) := hQlo k
      simp [hc, hs8, hs0]
    have hQmul' : evalBitsW env k 24 (freshNetBits 123 24) =
        (evalBitsW env k 12 (freshNetBits 111 12)).zeroExtend 24 * 3329#24 := by
      have hadd : evalBitsW env k 24 (freshNetBits 123 24) =
          evalBitsW env k 24 (freshNetBits 443 24) + evalBitsW env k 24 (freshNetBits 467 24) := hQmul k
      rw [hadd, hQhi', hQlo', shiftAdd3329_bv24_balanced]
    have h4 : evalBitsW env k 24 (freshNetBits 147 24) =
        evalBitsW env k 24 (freshNetBits 311 24) - evalBitsW env k 24 (freshNetBits 123 24) := hSub4 k
    have hrem : evalBitsW env k 13 (freshNetBits 147 13) =
        (evalBitsW env k 24 (freshNetBits 147 24)).truncate 13 :=
      evalBitsW_truncate_freshNetBits env k 147 13 (by omega)
    have hrem12 : evalBitsW env k 12 (freshNetBits 147 12) =
        (evalBitsW env k 13 (freshNetBits 147 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 147 12 (by omega)
    have h5 : evalBitsW env k 13 (freshNetBits 171 13) =
        evalBitsW env k 13 (freshNetBits 147 13) - 3329#13 := hSub5 k
    have h5_12 : evalBitsW env k 12 (freshNetBits 171 12) =
        (evalBitsW env k 13 (freshNetBits 171 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 171 12 (by omega)
    have h6 : evalBitsW env k 1 [.net 184] =
        BitVec.ofBool ((3329#13).ule (evalBitsW env k 13 (freshNetBits 147 13))) := hGe6 k
    have h7 : evalBitsW env k 12 (freshNetBits 185 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 147 12))
                (evalBitsW env k 12 (freshNetBits 171 12))
                (evalBitsW env k 1 [.net 184]) := hMux7 k
    unfold barrettBV
    rw [h7, hrem12, h5_12, h6, h5, hrem, h4, hQmul', hqhat, hBarP]
  -- Stage 2 butterfly equations (reading `t` directly instead of `t_r1`)
  have hu_nxt : ∀ k, evalBitsW env k 12 (freshNetBits 248 12) =
      butterflyU (evalBitsW env k 12 (freshNetBits 197 12))
                 (evalBitsW env k 12 (freshNetBits 185 12)) := by
    intro k
    have ha13 : evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 197 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 197 12) (by decide)
    have ht13 : evalBitsW env k 13 (freshNetBits 185 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 185 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 185 12) (by decide)
    have h8 : evalBitsW env k 13 (freshNetBits 221 13) =
        evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) +
        evalBitsW env k 13 (freshNetBits 185 12 ++ [Bit.zero]) := hAdd8 k
    have h9 : evalBitsW env k 13 (freshNetBits 234 13) =
        evalBitsW env k 13 (freshNetBits 221 13) - 3329#13 := hSub9 k
    have h10 : evalBitsW env k 1 [.net 247] =
        BitVec.ofBool ((3329#13).ule (evalBitsW env k 13 (freshNetBits 221 13))) := hGe10 k
    have hsum12 : evalBitsW env k 12 (freshNetBits 221 12) =
        (evalBitsW env k 13 (freshNetBits 221 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 221 12 (by omega)
    have hsub12 : evalBitsW env k 12 (freshNetBits 234 12) =
        (evalBitsW env k 13 (freshNetBits 234 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 234 12 (by omega)
    have h11 : evalBitsW env k 12 (freshNetBits 248 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 221 12))
                (evalBitsW env k 12 (freshNetBits 234 12))
                (evalBitsW env k 1 [.net 247]) := hMux11 k
    unfold butterflyU
    rw [h11, hsum12, hsub12, h10, h9, h8, ha13, ht13]
  have hv_nxt : ∀ k, evalBitsW env k 12 (freshNetBits 299 12) =
      butterflyV (evalBitsW env k 12 (freshNetBits 197 12))
                 (evalBitsW env k 12 (freshNetBits 185 12)) := by
    intro k
    have ha13 : evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 197 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 197 12) (by decide)
    have ht13 : evalBitsW env k 13 (freshNetBits 185 12 ++ [Bit.zero]) =
        (evalBitsW env k 12 (freshNetBits 185 12)).zeroExtend 13 :=
      evalBitsW_append_zero env k 12 (freshNetBits 185 12) (by decide)
    have h12 : evalBitsW env k 12 (freshNetBits 260 12) =
        evalBitsW env k 12 (freshNetBits 197 12) - evalBitsW env k 12 (freshNetBits 185 12) := hSub12 k
    have h13 : evalBitsW env k 13 (freshNetBits 272 13) =
        evalBitsW env k 13 (freshNetBits 197 12 ++ [Bit.zero]) + 3329#13 := hAdd13 k
    have h14 : evalBitsW env k 13 (freshNetBits 285 13) =
        evalBitsW env k 13 (freshNetBits 272 13) -
        evalBitsW env k 13 (freshNetBits 185 12 ++ [Bit.zero]) := hSub14 k
    have h14_12 : evalBitsW env k 12 (freshNetBits 285 12) =
        (evalBitsW env k 13 (freshNetBits 285 13)).truncate 12 :=
      evalBitsW_truncate_freshNetBits env k 285 12 (by omega)
    have h15 : evalBitsW env k 1 [.net 298] =
        BitVec.ofBool ((evalBitsW env k 12 (freshNetBits 185 12)).ule
                       (evalBitsW env k 12 (freshNetBits 197 12))) := hGe15 k
    have h16 : evalBitsW env k 12 (freshNetBits 299 12) =
        evalMux (evalBitsW env k 12 (freshNetBits 285 12))
                (evalBitsW env k 12 (freshNetBits 260 12))
                (evalBitsW env k 1 [.net 298]) := hMux16 k
    unfold butterflyV
    rw [h16, h14_12, h12, h15, h14, h13, ha13, ht13]
  have h1 : ∀ k, evalBitsW env k 24 (freshNetBits 63 24) =
      mulWB (evalBitsW env k 12 (freshNetBits 27 12))
            (evalBitsW env k 12 (freshNetBits 15 12)) := hMul1
  have hdp : ∀ k, evalBitsW env (k + 1) 24 (freshNetBits 311 24) =
      evalBitsW env k 24 (freshNetBits 63 24) := hDffP
  have hdu : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 39 12) =
      evalBitsW env k 12 (freshNetBits 248 12) := hDffU
  have hdv : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 51 12) =
      evalBitsW env k 12 (freshNetBits 299 12) := hDffV
  have hda : ∀ k, evalBitsW env (k + 1) 12 (freshNetBits 197 12) =
      evalBitsW env k 12 (freshNetBits 3 12) := hDffA
  refine ⟨hu0, hv0, ?_, ?_, ?_, ?_⟩
  · have h := hdu 0
    rw [hu_nxt 0, ha10, ht_eq 0, hp10, barrettBV_zero, butterflyU_zero] at h
    apply h
  · have h := hdv 0
    rw [hv_nxt 0, ha10, ht_eq 0, hp10, barrettBV_zero, butterflyV_zero] at h
    apply h
  · intro t
    have h := hdu (t + 1)
    rw [hu_nxt (t + 1), hda t, ht_eq (t + 1), hdp t, h1 t] at h
    apply h
  · intro t
    have h := hdv (t + 1)
    rw [hv_nxt (t + 1), hda t, ht_eq (t + 1), hdp t, h1 t] at h
    apply h

/-! ### Constructive Witness `NetEnv`s & 100% Unconditional Cycle-Exact Equivalence (`≃_sync`) -/

/-- Canonical delayed signal helper: `0` at cycle `0`, `f k` at cycle `k + 1`. -/
@[simp] def delay0 {w : Nat} (f : BVSignal w) : BVSignal w
  | 0     => 0#w
  | k + 1 => f k

private def srcA     (src : NetEnv) : BVSignal 12 := fun k => evalBitsW src k 12 (freshNetBits 3 12)
private def srcB     (src : NetEnv) : BVSignal 12 := fun k => evalBitsW src k 12 (freshNetBits 15 12)
private def srcW     (src : NetEnv) : BVSignal 12 := fun k => evalBitsW src k 12 (freshNetBits 27 12)
private def srcProd  (src : NetEnv) : BVSignal 24 := fun k => mulWB (srcW src k) (srcB src k)
private def srcAR1   (src : NetEnv) : BVSignal 12 := delay0 (srcA src)

-- Optimized-circuit internal wire traces
private def optPR1    (src : NetEnv) : BVSignal 24 := delay0 (srcProd src)
private def optPPos   (src : NetEnv) : BVSignal 36 := fun k =>
  ((optPR1 src k).zeroExtend 36 <<< 12) + ((optPR1 src k).zeroExtend 36 <<< 10)
private def optPNeg1  (src : NetEnv) : BVSignal 36 := fun k =>
  ((optPR1 src k).zeroExtend 36 <<< 6) + ((optPR1 src k).zeroExtend 36 <<< 4)
private def optPNeg   (src : NetEnv) : BVSignal 36 := fun k =>
  optPNeg1 src k + (optPR1 src k).zeroExtend 36
private def optBarP   (src : NetEnv) : BVSignal 36 := fun k => optPPos src k - optPNeg src k
private def optQhat   (src : NetEnv) : BVSignal 12 := fun k => (optBarP src k).extractLsb' 24 12
private def optQHi    (src : NetEnv) : BVSignal 24 := fun k =>
  ((optQhat src k).zeroExtend 24 <<< 11) + ((optQhat src k).zeroExtend 24 <<< 10)
private def optQLo    (src : NetEnv) : BVSignal 24 := fun k =>
  ((optQhat src k).zeroExtend 24 <<< 8) + (optQhat src k).zeroExtend 24
private def optQmul   (src : NetEnv) : BVSignal 24 := fun k => optQHi src k + optQLo src k
private def optRem24  (src : NetEnv) : BVSignal 24 := fun k => optPR1 src k - optQmul src k
private def optRem    (src : NetEnv) : BVSignal 13 := fun k => (optRem24 src k).truncate 13
private def optRemSub (src : NetEnv) : BVSignal 13 := fun k => optRem src k - 3329#13
private def optGe6    (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((3329#13).ule (optRem src k))
private def optT      (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((optRem src k).truncate 12) ((optRemSub src k).truncate 12) (optGe6 src k)
private def optSum    (src : NetEnv) : BVSignal 13 := fun k =>
  (srcAR1 src k).zeroExtend 13 + (optT src k).zeroExtend 13
private def optSumSub (src : NetEnv) : BVSignal 13 := fun k => optSum src k - 3329#13
private def optGe10   (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((3329#13).ule (optSum src k))
private def optUNxt   (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((optSum src k).truncate 12) ((optSumSub src k).truncate 12) (optGe10 src k)
private def optDiffGe (src : NetEnv) : BVSignal 12 := fun k => srcAR1 src k - optT src k
private def optAdd13  (src : NetEnv) : BVSignal 13 := fun k => (srcAR1 src k).zeroExtend 13 + 3329#13
private def optDiffLt (src : NetEnv) : BVSignal 13 := fun k => optAdd13 src k - (optT src k).zeroExtend 13
private def optGe15   (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((optT src k).ule (srcAR1 src k))
private def optVNxt   (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((optDiffLt src k).truncate 12) (optDiffGe src k) (optGe15 src k)
private def optOutU   (src : NetEnv) : BVSignal 12 := delay0 (optUNxt src)
private def optOutV   (src : NetEnv) : BVSignal 12 := delay0 (optVNxt src)

/-- Constructive deterministic `NetEnv` realizing `kyber_butterfly_opt` for any input traces
    taken from `src : NetEnv`. -/
def mkOptEnv (src : NetEnv) : NetEnv := fun t nid =>
  if nid < 39 then src t nid
  else if nid < 51 then (optOutU src t).getLsbD (nid - 39)
  else if nid < 63 then (optOutV src t).getLsbD (nid - 51)
  else if nid < 87 then (srcProd src t).getLsbD (nid - 63)
  else if nid < 123 then (optBarP src t).getLsbD (nid - 87)
  else if nid < 147 then (optQmul src t).getLsbD (nid - 123)
  else if nid < 171 then (optRem24 src t).getLsbD (nid - 147)
  else if nid < 184 then (optRemSub src t).getLsbD (nid - 171)
  else if nid < 185 then (optGe6 src t).getLsbD 0
  else if nid < 197 then (optT src t).getLsbD (nid - 185)
  else if nid < 209 then (srcAR1 src t).getLsbD (nid - 197)
  else if nid < 221 then false
  else if nid < 234 then (optSum src t).getLsbD (nid - 221)
  else if nid < 247 then (optSumSub src t).getLsbD (nid - 234)
  else if nid < 248 then (optGe10 src t).getLsbD 0
  else if nid < 260 then (optUNxt src t).getLsbD (nid - 248)
  else if nid < 272 then (optDiffGe src t).getLsbD (nid - 260)
  else if nid < 285 then (optAdd13 src t).getLsbD (nid - 272)
  else if nid < 298 then (optDiffLt src t).getLsbD (nid - 285)
  else if nid < 299 then (optGe15 src t).getLsbD 0
  else if nid < 311 then (optVNxt src t).getLsbD (nid - 299)
  else if nid < 335 then (optPR1 src t).getLsbD (nid - 311)
  else if nid < 371 then (optPPos src t).getLsbD (nid - 335)
  else if nid < 407 then (optPNeg1 src t).getLsbD (nid - 371)
  else if nid < 443 then (optPNeg src t).getLsbD (nid - 407)
  else if nid < 467 then (optQHi src t).getLsbD (nid - 443)
  else if nid < 491 then (optQLo src t).getLsbD (nid - 467)
  else false

-- Baseline-circuit internal wire traces
private def baseBarP   (src : NetEnv) : BVSignal 36 := fun k => (srcProd src k).zeroExtend 36 * 5039#36
private def baseQhat   (src : NetEnv) : BVSignal 12 := fun k => (baseBarP src k).extractLsb' 24 12
private def baseQmul   (src : NetEnv) : BVSignal 24 := fun k => (baseQhat src k).zeroExtend 24 * 3329#24
private def baseRem24  (src : NetEnv) : BVSignal 24 := fun k => srcProd src k - baseQmul src k
private def baseRem    (src : NetEnv) : BVSignal 13 := fun k => (baseRem24 src k).truncate 13
private def baseRemSub (src : NetEnv) : BVSignal 13 := fun k => baseRem src k - 3329#13
private def baseGe6    (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((3329#13).ule (baseRem src k))
private def baseT      (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((baseRem src k).truncate 12) ((baseRemSub src k).truncate 12) (baseGe6 src k)
private def baseTR1    (src : NetEnv) : BVSignal 12 := delay0 (baseT src)
private def baseSum    (src : NetEnv) : BVSignal 13 := fun k =>
  (srcAR1 src k).zeroExtend 13 + (baseTR1 src k).zeroExtend 13
private def baseSumSub (src : NetEnv) : BVSignal 13 := fun k => baseSum src k - 3329#13
private def baseGe10   (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((3329#13).ule (baseSum src k))
private def baseUNxt   (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((baseSum src k).truncate 12) ((baseSumSub src k).truncate 12) (baseGe10 src k)
private def baseDiffGe (src : NetEnv) : BVSignal 12 := fun k => srcAR1 src k - baseTR1 src k
private def baseAdd13  (src : NetEnv) : BVSignal 13 := fun k => (srcAR1 src k).zeroExtend 13 + 3329#13
private def baseDiffLt (src : NetEnv) : BVSignal 13 := fun k => baseAdd13 src k - (baseTR1 src k).zeroExtend 13
private def baseGe15   (src : NetEnv) : BVSignal 1  := fun k => BitVec.ofBool ((baseTR1 src k).ule (srcAR1 src k))
private def baseVNxt   (src : NetEnv) : BVSignal 12 := fun k =>
  evalMux ((baseDiffLt src k).truncate 12) (baseDiffGe src k) (baseGe15 src k)
private def baseOutU   (src : NetEnv) : BVSignal 12 := delay0 (baseUNxt src)
private def baseOutV   (src : NetEnv) : BVSignal 12 := delay0 (baseVNxt src)

/-- Constructive deterministic `NetEnv` realizing `kyber_butterfly_base` for any input traces
    taken from `src : NetEnv`. -/
def mkBaseEnv (src : NetEnv) : NetEnv := fun t nid =>
  if nid < 39 then src t nid
  else if nid < 51 then (baseOutU src t).getLsbD (nid - 39)
  else if nid < 63 then (baseOutV src t).getLsbD (nid - 51)
  else if nid < 87 then (srcProd src t).getLsbD (nid - 63)
  else if nid < 123 then (baseBarP src t).getLsbD (nid - 87)
  else if nid < 147 then (baseQmul src t).getLsbD (nid - 123)
  else if nid < 171 then (baseRem24 src t).getLsbD (nid - 147)
  else if nid < 184 then (baseRemSub src t).getLsbD (nid - 171)
  else if nid < 185 then (baseGe6 src t).getLsbD 0
  else if nid < 197 then (baseT src t).getLsbD (nid - 185)
  else if nid < 209 then (srcAR1 src t).getLsbD (nid - 197)
  else if nid < 221 then (baseTR1 src t).getLsbD (nid - 209)
  else if nid < 234 then (baseSum src t).getLsbD (nid - 221)
  else if nid < 247 then (baseSumSub src t).getLsbD (nid - 234)
  else if nid < 248 then (baseGe10 src t).getLsbD 0
  else if nid < 260 then (baseUNxt src t).getLsbD (nid - 248)
  else if nid < 272 then (baseDiffGe src t).getLsbD (nid - 260)
  else if nid < 285 then (baseAdd13 src t).getLsbD (nid - 272)
  else if nid < 298 then (baseDiffLt src t).getLsbD (nid - 285)
  else if nid < 299 then (baseGe15 src t).getLsbD 0
  else if nid < 311 then (baseVNxt src t).getLsbD (nid - 299)
  else false

/-- Helper: if two `NetEnv`s agree on all net IDs `< 39`, they agree on any bit list whose
    net IDs are all `< 39`. -/
private theorem evalBitsW_eq_of_lt39 {e₁ e₂ : NetEnv} (h : ∀ t nid, nid < 39 → e₁ t nid = e₂ t nid)
    (t w : Nat) (bs : List Bit)
    (hbs : bs.all (fun | .net id => decide (id < 39) | .zero | .one => true | _ => false) = true := by decide) :
    evalBitsW e₁ t w bs = evalBitsW e₂ t w bs := by
  simp only [List.all_eq_true] at hbs
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < bs.length
  · simp only [hlt, ↓reduceDIte]
    have hm := hbs bs[i] (List.getElem_mem hlt)
    cases hb : bs[i] with
    | zero | one => simp [evalBit]
    | x | z => simp [hb] at hm
    | net nid =>
      simp only [hb, decide_eq_true_eq] at hm
      simp [evalBit, h t nid hm]
  · simp only [hlt, ↓reduceDIte]

local macro "solve_mk_env" d:ident : tactic =>
  `(tactic| (
    unfold $d
    repeat (first
      | (rw [ite_eq_right]; swap; omega)
      | (rw [ite_eq_left]; swap; omega))
    try simp only [Nat.add_sub_cancel_left]
    try rfl
  ))

private theorem mkOptEnv_valid (src : NetEnv) : kyber_butterfly_opt.valid (mkOptEnv src) := by
  have hIn : ∀ t nid, nid < 39 → mkOptEnv src t nid = src t nid := fun t nid h => by
    simp [mkOptEnv, h]
  have hInA : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 3 12) = srcA src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have hInB : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 15 12) = srcB src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have hInW : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 27 12) = srcW src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have eOutU : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 39 12) = optOutU src t := fun t =>
    evalBitsW_freshNetBits _ t 39 _ fun i hi => by solve_mk_env mkOptEnv
  have eOutV : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 51 12) = optOutV src t := fun t =>
    evalBitsW_freshNetBits _ t 51 _ fun i hi => by solve_mk_env mkOptEnv
  have eProd : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 63 24) = srcProd src t := fun t =>
    evalBitsW_freshNetBits _ t 63 _ fun i hi => by solve_mk_env mkOptEnv
  have eBarP : ∀ t, evalBitsW (mkOptEnv src) t 36 (freshNetBits 87 36) = optBarP src t := fun t =>
    evalBitsW_freshNetBits _ t 87 _ fun i hi => by solve_mk_env mkOptEnv
  have eQhat : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 111 12) = optQhat src t := fun t => by
    rw [evalBitsW_extract_freshNetBits (w := 36) _ t 87 24 12 (by omega), eBarP t]; rfl
  have eQmul : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 123 24) = optQmul src t := fun t =>
    evalBitsW_freshNetBits _ t 123 _ fun i hi => by solve_mk_env mkOptEnv
  have eRem24 : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 147 24) = optRem24 src t := fun t =>
    evalBitsW_freshNetBits _ t 147 _ fun i hi => by solve_mk_env mkOptEnv
  have eRem : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 147 13) = optRem src t := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 24) _ t 147 13 (by omega), eRem24 t]; rfl
  have eRem12 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 147 12) = (optRem src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 147 12 (by omega), eRem t]
  have eRemSub : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 171 13) = optRemSub src t := fun t =>
    evalBitsW_freshNetBits _ t 171 _ fun i hi => by solve_mk_env mkOptEnv
  have eRemSub12 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 171 12) = (optRemSub src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 171 12 (by omega), eRemSub t]
  have eGe6 : ∀ t, evalBitsW (mkOptEnv src) t 1 [.net 184] = optGe6 src t := fun t =>
    evalBitsW_freshNetBits _ t 184 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkOptEnv
  have eT : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 185 12) = optT src t := fun t =>
    evalBitsW_freshNetBits _ t 185 _ fun i hi => by solve_mk_env mkOptEnv
  have eAR1 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 197 12) = srcAR1 src t := fun t =>
    evalBitsW_freshNetBits _ t 197 _ fun i hi => by solve_mk_env mkOptEnv
  have eSum : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 221 13) = optSum src t := fun t =>
    evalBitsW_freshNetBits _ t 221 _ fun i hi => by solve_mk_env mkOptEnv
  have eSum12 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 221 12) = (optSum src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 221 12 (by omega), eSum t]
  have eSumSub : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 234 13) = optSumSub src t := fun t =>
    evalBitsW_freshNetBits _ t 234 _ fun i hi => by solve_mk_env mkOptEnv
  have eSumSub12 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 234 12) = (optSumSub src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 234 12 (by omega), eSumSub t]
  have eGe10 : ∀ t, evalBitsW (mkOptEnv src) t 1 [.net 247] = optGe10 src t := fun t =>
    evalBitsW_freshNetBits _ t 247 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkOptEnv
  have eUNxt : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 248 12) = optUNxt src t := fun t =>
    evalBitsW_freshNetBits _ t 248 _ fun i hi => by solve_mk_env mkOptEnv
  have eDiffGe : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 260 12) = optDiffGe src t := fun t =>
    evalBitsW_freshNetBits _ t 260 _ fun i hi => by solve_mk_env mkOptEnv
  have eAdd13 : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 272 13) = optAdd13 src t := fun t =>
    evalBitsW_freshNetBits _ t 272 _ fun i hi => by solve_mk_env mkOptEnv
  have eDiffLt : ∀ t, evalBitsW (mkOptEnv src) t 13 (freshNetBits 285 13) = optDiffLt src t := fun t =>
    evalBitsW_freshNetBits _ t 285 _ fun i hi => by solve_mk_env mkOptEnv
  have eDiffLt12 : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 285 12) = (optDiffLt src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 285 12 (by omega), eDiffLt t]
  have eGe15 : ∀ t, evalBitsW (mkOptEnv src) t 1 [.net 298] = optGe15 src t := fun t =>
    evalBitsW_freshNetBits _ t 298 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkOptEnv
  have eVNxt : ∀ t, evalBitsW (mkOptEnv src) t 12 (freshNetBits 299 12) = optVNxt src t := fun t =>
    evalBitsW_freshNetBits _ t 299 _ fun i hi => by solve_mk_env mkOptEnv
  have ePR1 : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 311 24) = optPR1 src t := fun t =>
    evalBitsW_freshNetBits _ t 311 _ fun i hi => by solve_mk_env mkOptEnv
  have ePPos : ∀ t, evalBitsW (mkOptEnv src) t 36 (freshNetBits 335 36) = optPPos src t := fun t =>
    evalBitsW_freshNetBits _ t 335 _ fun i hi => by solve_mk_env mkOptEnv
  have ePNeg1 : ∀ t, evalBitsW (mkOptEnv src) t 36 (freshNetBits 371 36) = optPNeg1 src t := fun t =>
    evalBitsW_freshNetBits _ t 371 _ fun i hi => by solve_mk_env mkOptEnv
  have ePNeg : ∀ t, evalBitsW (mkOptEnv src) t 36 (freshNetBits 407 36) = optPNeg src t := fun t =>
    evalBitsW_freshNetBits _ t 407 _ fun i hi => by solve_mk_env mkOptEnv
  have eQHi : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 443 24) = optQHi src t := fun t =>
    evalBitsW_freshNetBits _ t 443 _ fun i hi => by solve_mk_env mkOptEnv
  have eQLo : ∀ t, evalBitsW (mkOptEnv src) t 24 (freshNetBits 467 24) = optQLo src t := fun t =>
    evalBitsW_freshNetBits _ t 467 _ fun i hi => by solve_mk_env mkOptEnv
  refine ⟨?_, ?_⟩
  · -- All `init` attributes at cycle 0 (`out_u`, `out_v`, `a_r1`, `prod_r1`) are `false`
    intro p hp
    have hmem : ((39 ≤ p.1 ∧ p.1 < 51) ∨ (51 ≤ p.1 ∧ p.1 < 63) ∨
                 (197 ≤ p.1 ∧ p.1 < 209) ∨ (311 ≤ p.1 ∧ p.1 < 335)) ∧ p.2 = false := by
      revert p hp; decide
    obtain ⟨hrng, hp2⟩ := hmem
    rw [hp2]
    rcases hrng with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    all_goals
      unfold mkOptEnv
      repeat (first
        | (rw [ite_eq_right]; swap; omega)
        | (rw [ite_eq_left]; swap; omega))
      simp [optOutU, optOutV, srcAR1, optPR1, delay0]
  · -- All 25 cells of `kyber_butterfly_opt`
    yosys_simp [kyber_butterfly_opt]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    -- 1. `$add$csd5039_neg`
    · intro t
      have hs0 := evalBitsW_shlBits (mkOptEnv src) t 36 (freshNetBits 311 24) 0
      rw [evalBitsW_zeroExtend_of_le _ t 24 36 (freshNetBits 311 24) (by decide) (by omega), ePR1 t] at hs0
      change evalBitsW _ t 36 (freshNetBits 407 36) =
        evalBitsW _ t 36 (freshNetBits 371 36) + evalBitsW _ t 36 (shlBits 36 (freshNetBits 311 24) 0)
      simp [ePNeg t, ePNeg1 t, hs0, optPNeg]
    -- 2. `$add$csd5039_neg1`
    · intro t
      have hs6 := evalBitsW_shlBits (mkOptEnv src) t 36 (freshNetBits 311 24) 6
      have hs4 := evalBitsW_shlBits (mkOptEnv src) t 36 (freshNetBits 311 24) 4
      rw [evalBitsW_zeroExtend_of_le _ t 24 36 (freshNetBits 311 24) (by decide) (by omega), ePR1 t] at hs6 hs4
      change evalBitsW _ t 36 (freshNetBits 371 36) =
        evalBitsW _ t 36 (shlBits 36 (freshNetBits 311 24) 6) + evalBitsW _ t 36 (shlBits 36 (freshNetBits 311 24) 4)
      rw [ePNeg1 t, hs6, hs4]; rfl
    -- 3. `$add$csd5039_pos`
    · intro t
      have hs12 := evalBitsW_shlBits (mkOptEnv src) t 36 (freshNetBits 311 24) 12
      have hs10 := evalBitsW_shlBits (mkOptEnv src) t 36 (freshNetBits 311 24) 10
      rw [evalBitsW_zeroExtend_of_le _ t 24 36 (freshNetBits 311 24) (by decide) (by omega), ePR1 t] at hs12 hs10
      change evalBitsW _ t 36 (freshNetBits 335 36) =
        evalBitsW _ t 36 (shlBits 36 (freshNetBits 311 24) 12) + evalBitsW _ t 36 (shlBits 36 (freshNetBits 311 24) 10)
      rw [ePPos t, hs12, hs10]; rfl
    -- 4. `$add$q3329`
    · intro t
      change evalBitsW _ t 24 (freshNetBits 123 24) =
        evalBitsW _ t 24 (freshNetBits 443 24) + evalBitsW _ t 24 (freshNetBits 467 24)
      rw [eQmul t, eQHi t, eQLo t]; rfl
    -- 5. `$add$q3329_hi`
    · intro t
      have hs11 := evalBitsW_shlBits (mkOptEnv src) t 24 (freshNetBits 111 12) 11
      have hs10 := evalBitsW_shlBits (mkOptEnv src) t 24 (freshNetBits 111 12) 10
      rw [evalBitsW_zeroExtend_of_le _ t 12 24 (freshNetBits 111 12) (by decide) (by omega), eQhat t] at hs11 hs10
      change evalBitsW _ t 24 (freshNetBits 443 24) =
        evalBitsW _ t 24 (shlBits 24 (freshNetBits 111 12) 11) + evalBitsW _ t 24 (shlBits 24 (freshNetBits 111 12) 10)
      rw [eQHi t, hs11, hs10]; rfl
    -- 6. `$add$q3329_lo`
    · intro t
      have hs8 := evalBitsW_shlBits (mkOptEnv src) t 24 (freshNetBits 111 12) 8
      have hs0 := evalBitsW_shlBits (mkOptEnv src) t 24 (freshNetBits 111 12) 0
      rw [evalBitsW_zeroExtend_of_le _ t 12 24 (freshNetBits 111 12) (by decide) (by omega), eQhat t] at hs8 hs0
      change evalBitsW _ t 24 (freshNetBits 467 24) =
        evalBitsW _ t 24 (shlBits 24 (freshNetBits 111 12) 8) + evalBitsW _ t 24 (shlBits 24 (freshNetBits 111 12) 0)
      simp [eQLo t, hs8, hs0, optQLo]
    -- 7. `$dff$prod_r1`
    · intro t
      change evalBitsW _ (t + 1) 24 (freshNetBits 311 24) = evalBitsW _ t 24 (freshNetBits 63 24)
      rw [ePR1 (t + 1), eProd t]; rfl
    -- 8. `$mul$1`
    · intro t
      change evalBitsW _ t 24 (freshNetBits 63 24) =
        (evalBitsW _ t 12 (freshNetBits 27 12)).zeroExtend 24 * (evalBitsW _ t 12 (freshNetBits 15 12)).zeroExtend 24
      rw [eProd t, hInW t, hInB t]; rfl
    -- 9. `$sub$4`
    · intro t
      change evalBitsW _ t 24 (freshNetBits 147 24) =
        evalBitsW _ t 24 (freshNetBits 311 24) - evalBitsW _ t 24 (freshNetBits 123 24)
      rw [eRem24 t, ePR1 t, eQmul t]; rfl
    -- 10. `$sub$5`
    · intro t
      change evalBitsW _ t 13 (freshNetBits 171 13) = evalBitsW _ t 13 (freshNetBits 147 13) - 3329#13
      rw [eRemSub t, eRem t]; rfl
    -- 11. `$ge$6`
    · intro t
      change evalBitsW _ t 1 [.net 184] = BitVec.ofBool ((3329#13).ule (evalBitsW _ t 13 (freshNetBits 147 13)))
      rw [eGe6 t, eRem t]; rfl
    -- 12. `$ternary$7`
    · intro t
      change evalBitsW _ t 12 (freshNetBits 185 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 147 12)) (evalBitsW _ t 12 (freshNetBits 171 12)) (evalBitsW _ t 1 [.net 184])
      rw [eT t, eRem12 t, eRemSub12 t, eGe6 t]; rfl
    -- 13. `$add$8`
    · intro t
      have ha13 := evalBitsW_append_zero (mkOptEnv src) t 12 (freshNetBits 197 12) (by decide)
      have ht13 := evalBitsW_append_zero (mkOptEnv src) t 12 (freshNetBits 185 12) (by decide)
      rw [eAR1 t] at ha13; rw [eT t] at ht13
      change evalBitsW _ t 13 (freshNetBits 221 13) =
        evalBitsW _ t 13 (freshNetBits 197 12 ++ [Bit.zero]) + evalBitsW _ t 13 (freshNetBits 185 12 ++ [Bit.zero])
      rw [eSum t, ha13, ht13]; rfl
    -- 14. `$sub$9`
    · intro t
      change evalBitsW _ t 13 (freshNetBits 234 13) = evalBitsW _ t 13 (freshNetBits 221 13) - 3329#13
      rw [eSumSub t, eSum t]; rfl
    -- 15. `$ge$10`
    · intro t
      change evalBitsW _ t 1 [.net 247] = BitVec.ofBool ((3329#13).ule (evalBitsW _ t 13 (freshNetBits 221 13)))
      rw [eGe10 t, eSum t]; rfl
    -- 16. `$ternary$11`
    · intro t
      change evalBitsW _ t 12 (freshNetBits 248 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 221 12)) (evalBitsW _ t 12 (freshNetBits 234 12)) (evalBitsW _ t 1 [.net 247])
      rw [eUNxt t, eSum12 t, eSumSub12 t, eGe10 t]; rfl
    -- 17. `$sub$12`
    · intro t
      change evalBitsW _ t 12 (freshNetBits 260 12) =
        evalBitsW _ t 12 (freshNetBits 197 12) - evalBitsW _ t 12 (freshNetBits 185 12)
      rw [eDiffGe t, eAR1 t, eT t]; rfl
    -- 18. `$add$13`
    · intro t
      have ha13 := evalBitsW_append_zero (mkOptEnv src) t 12 (freshNetBits 197 12) (by decide)
      rw [eAR1 t] at ha13
      change evalBitsW _ t 13 (freshNetBits 272 13) =
        evalBitsW _ t 13 (freshNetBits 197 12 ++ [Bit.zero]) + 3329#13
      rw [eAdd13 t, ha13]; rfl
    -- 19. `$sub$14`
    · intro t
      have ht13 := evalBitsW_append_zero (mkOptEnv src) t 12 (freshNetBits 185 12) (by decide)
      rw [eT t] at ht13
      change evalBitsW _ t 13 (freshNetBits 285 13) =
        evalBitsW _ t 13 (freshNetBits 272 13) - evalBitsW _ t 13 (freshNetBits 185 12 ++ [Bit.zero])
      rw [eDiffLt t, eAdd13 t, ht13]; rfl
    -- 20. `$ge$15`
    · intro t
      change evalBitsW _ t 1 [.net 298] =
        BitVec.ofBool ((evalBitsW _ t 12 (freshNetBits 185 12)).ule (evalBitsW _ t 12 (freshNetBits 197 12)))
      rw [eGe15 t, eAR1 t, eT t]; rfl
    -- 21. `$ternary$16`
    · intro t
      change evalBitsW _ t 12 (freshNetBits 299 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 285 12)) (evalBitsW _ t 12 (freshNetBits 260 12)) (evalBitsW _ t 1 [.net 298])
      rw [eVNxt t, eDiffLt12 t, eDiffGe t, eGe15 t]; rfl
    -- 22. `$procdff$19`
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 39 12) = evalBitsW _ t 12 (freshNetBits 248 12)
      rw [eOutU (t + 1), eUNxt t]; rfl
    -- 23. `$procdff$20`
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 51 12) = evalBitsW _ t 12 (freshNetBits 299 12)
      rw [eOutV (t + 1), eVNxt t]; rfl
    -- 24. `$procdff$21`
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 197 12) = evalBitsW _ t 12 (freshNetBits 3 12)
      rw [eAR1 (t + 1), hInA t]; rfl
    -- 25. `$sub$csd5039`
    · intro t
      change evalBitsW _ t 36 (freshNetBits 87 36) =
        evalBitsW _ t 36 (freshNetBits 335 36) - evalBitsW _ t 36 (freshNetBits 407 36)
      rw [eBarP t, ePPos t, ePNeg t]; rfl

private theorem mkBaseEnv_valid (src : NetEnv) : kyber_butterfly_base.valid (mkBaseEnv src) := by
  have hIn : ∀ t nid, nid < 39 → mkBaseEnv src t nid = src t nid := fun t nid h => by
    simp [mkBaseEnv, h]
  have hInA : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 3 12) = srcA src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have hInB : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 15 12) = srcB src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have hInW : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 27 12) = srcW src t := fun t =>
    evalBitsW_eq_of_lt39 hIn t 12 _
  have eOutU : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 39 12) = baseOutU src t := fun t =>
    evalBitsW_freshNetBits _ t 39 _ fun i hi => by solve_mk_env mkBaseEnv
  have eOutV : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 51 12) = baseOutV src t := fun t =>
    evalBitsW_freshNetBits _ t 51 _ fun i hi => by solve_mk_env mkBaseEnv
  have eProd : ∀ t, evalBitsW (mkBaseEnv src) t 24 (freshNetBits 63 24) = srcProd src t := fun t =>
    evalBitsW_freshNetBits _ t 63 _ fun i hi => by solve_mk_env mkBaseEnv
  have eBarP : ∀ t, evalBitsW (mkBaseEnv src) t 36 (freshNetBits 87 36) = baseBarP src t := fun t =>
    evalBitsW_freshNetBits _ t 87 _ fun i hi => by solve_mk_env mkBaseEnv
  have eQhat : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 111 12) = baseQhat src t := fun t => by
    rw [evalBitsW_extract_freshNetBits (w := 36) _ t 87 24 12 (by omega), eBarP t]; rfl
  have eQmul : ∀ t, evalBitsW (mkBaseEnv src) t 24 (freshNetBits 123 24) = baseQmul src t := fun t =>
    evalBitsW_freshNetBits _ t 123 _ fun i hi => by solve_mk_env mkBaseEnv
  have eRem24 : ∀ t, evalBitsW (mkBaseEnv src) t 24 (freshNetBits 147 24) = baseRem24 src t := fun t =>
    evalBitsW_freshNetBits _ t 147 _ fun i hi => by solve_mk_env mkBaseEnv
  have eRem : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 147 13) = baseRem src t := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 24) _ t 147 13 (by omega), eRem24 t]; rfl
  have eRem12 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 147 12) = (baseRem src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 147 12 (by omega), eRem t]
  have eRemSub : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 171 13) = baseRemSub src t := fun t =>
    evalBitsW_freshNetBits _ t 171 _ fun i hi => by solve_mk_env mkBaseEnv
  have eRemSub12 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 171 12) = (baseRemSub src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 171 12 (by omega), eRemSub t]
  have eGe6 : ∀ t, evalBitsW (mkBaseEnv src) t 1 [.net 184] = baseGe6 src t := fun t =>
    evalBitsW_freshNetBits _ t 184 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkBaseEnv
  have eT : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 185 12) = baseT src t := fun t =>
    evalBitsW_freshNetBits _ t 185 _ fun i hi => by solve_mk_env mkBaseEnv
  have eAR1 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 197 12) = srcAR1 src t := fun t =>
    evalBitsW_freshNetBits _ t 197 _ fun i hi => by solve_mk_env mkBaseEnv
  have eTR1 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 209 12) = baseTR1 src t := fun t =>
    evalBitsW_freshNetBits _ t 209 _ fun i hi => by solve_mk_env mkBaseEnv
  have eSum : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 221 13) = baseSum src t := fun t =>
    evalBitsW_freshNetBits _ t 221 _ fun i hi => by solve_mk_env mkBaseEnv
  have eSum12 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 221 12) = (baseSum src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 221 12 (by omega), eSum t]
  have eSumSub : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 234 13) = baseSumSub src t := fun t =>
    evalBitsW_freshNetBits _ t 234 _ fun i hi => by solve_mk_env mkBaseEnv
  have eSumSub12 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 234 12) = (baseSumSub src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 234 12 (by omega), eSumSub t]
  have eGe10 : ∀ t, evalBitsW (mkBaseEnv src) t 1 [.net 247] = baseGe10 src t := fun t =>
    evalBitsW_freshNetBits _ t 247 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkBaseEnv
  have eUNxt : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 248 12) = baseUNxt src t := fun t =>
    evalBitsW_freshNetBits _ t 248 _ fun i hi => by solve_mk_env mkBaseEnv
  have eDiffGe : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 260 12) = baseDiffGe src t := fun t =>
    evalBitsW_freshNetBits _ t 260 _ fun i hi => by solve_mk_env mkBaseEnv
  have eAdd13 : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 272 13) = baseAdd13 src t := fun t =>
    evalBitsW_freshNetBits _ t 272 _ fun i hi => by solve_mk_env mkBaseEnv
  have eDiffLt : ∀ t, evalBitsW (mkBaseEnv src) t 13 (freshNetBits 285 13) = baseDiffLt src t := fun t =>
    evalBitsW_freshNetBits _ t 285 _ fun i hi => by solve_mk_env mkBaseEnv
  have eDiffLt12 : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 285 12) = (baseDiffLt src t).truncate 12 := fun t => by
    rw [evalBitsW_truncate_freshNetBits (w := 13) _ t 285 12 (by omega), eDiffLt t]
  have eGe15 : ∀ t, evalBitsW (mkBaseEnv src) t 1 [.net 298] = baseGe15 src t := fun t =>
    evalBitsW_freshNetBits _ t 298 _ fun i hi => by
      have hi0 : i = 0 := by omega
      subst hi0; solve_mk_env mkBaseEnv
  have eVNxt : ∀ t, evalBitsW (mkBaseEnv src) t 12 (freshNetBits 299 12) = baseVNxt src t := fun t =>
    evalBitsW_freshNetBits _ t 299 _ fun i hi => by solve_mk_env mkBaseEnv
  refine ⟨?_, ?_⟩
  · intro p hp
    have hmem : ((39 ≤ p.1 ∧ p.1 < 51) ∨ (51 ≤ p.1 ∧ p.1 < 63) ∨
                 (197 ≤ p.1 ∧ p.1 < 209) ∨ (209 ≤ p.1 ∧ p.1 < 221)) ∧ p.2 = false := by
      revert p hp; decide
    obtain ⟨hrng, hp2⟩ := hmem
    rw [hp2]
    rcases hrng with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
    all_goals
      unfold mkBaseEnv
      repeat (first
        | (rw [ite_eq_right]; swap; omega)
        | (rw [ite_eq_left]; swap; omega))
      simp [baseOutU, baseOutV, srcAR1, baseTR1, delay0]
  · yosys_simp [kyber_butterfly_base]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t
      change evalBitsW _ t 24 (freshNetBits 63 24) =
        (evalBitsW _ t 12 (freshNetBits 27 12)).zeroExtend 24 * (evalBitsW _ t 12 (freshNetBits 15 12)).zeroExtend 24
      rw [eProd t, hInW t, hInB t]; rfl
    · intro t
      change evalBitsW _ t 36 (freshNetBits 87 36) = (evalBitsW _ t 24 (freshNetBits 63 24)).zeroExtend 36 * 5039#36
      rw [eBarP t, eProd t]; rfl
    · intro t
      change evalBitsW _ t 24 (freshNetBits 123 24) = (evalBitsW _ t 12 (freshNetBits 111 12)).zeroExtend 24 * 3329#24
      rw [eQmul t, eQhat t]; rfl
    · intro t
      change evalBitsW _ t 24 (freshNetBits 147 24) =
        evalBitsW _ t 24 (freshNetBits 63 24) - evalBitsW _ t 24 (freshNetBits 123 24)
      rw [eRem24 t, eProd t, eQmul t]; rfl
    · intro t
      change evalBitsW _ t 13 (freshNetBits 171 13) = evalBitsW _ t 13 (freshNetBits 147 13) - 3329#13
      rw [eRemSub t, eRem t]; rfl
    · intro t
      change evalBitsW _ t 1 [.net 184] = BitVec.ofBool ((3329#13).ule (evalBitsW _ t 13 (freshNetBits 147 13)))
      rw [eGe6 t, eRem t]; rfl
    · intro t
      change evalBitsW _ t 12 (freshNetBits 185 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 147 12)) (evalBitsW _ t 12 (freshNetBits 171 12)) (evalBitsW _ t 1 [.net 184])
      rw [eT t, eRem12 t, eRemSub12 t, eGe6 t]; rfl
    · intro t
      have ha13 := evalBitsW_append_zero (mkBaseEnv src) t 12 (freshNetBits 197 12) (by decide)
      have ht13 := evalBitsW_append_zero (mkBaseEnv src) t 12 (freshNetBits 209 12) (by decide)
      rw [eAR1 t] at ha13; rw [eTR1 t] at ht13
      change evalBitsW _ t 13 (freshNetBits 221 13) =
        evalBitsW _ t 13 (freshNetBits 197 12 ++ [Bit.zero]) + evalBitsW _ t 13 (freshNetBits 209 12 ++ [Bit.zero])
      rw [eSum t, ha13, ht13]; rfl
    · intro t
      change evalBitsW _ t 13 (freshNetBits 234 13) = evalBitsW _ t 13 (freshNetBits 221 13) - 3329#13
      rw [eSumSub t, eSum t]; rfl
    · intro t
      change evalBitsW _ t 1 [.net 247] = BitVec.ofBool ((3329#13).ule (evalBitsW _ t 13 (freshNetBits 221 13)))
      rw [eGe10 t, eSum t]; rfl
    · intro t
      change evalBitsW _ t 12 (freshNetBits 248 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 221 12)) (evalBitsW _ t 12 (freshNetBits 234 12)) (evalBitsW _ t 1 [.net 247])
      rw [eUNxt t, eSum12 t, eSumSub12 t, eGe10 t]; rfl
    · intro t
      change evalBitsW _ t 12 (freshNetBits 260 12) =
        evalBitsW _ t 12 (freshNetBits 197 12) - evalBitsW _ t 12 (freshNetBits 209 12)
      rw [eDiffGe t, eAR1 t, eTR1 t]; rfl
    · intro t
      have ha13 := evalBitsW_append_zero (mkBaseEnv src) t 12 (freshNetBits 197 12) (by decide)
      rw [eAR1 t] at ha13
      change evalBitsW _ t 13 (freshNetBits 272 13) =
        evalBitsW _ t 13 (freshNetBits 197 12 ++ [Bit.zero]) + 3329#13
      rw [eAdd13 t, ha13]; rfl
    · intro t
      have ht13 := evalBitsW_append_zero (mkBaseEnv src) t 12 (freshNetBits 209 12) (by decide)
      rw [eTR1 t] at ht13
      change evalBitsW _ t 13 (freshNetBits 285 13) =
        evalBitsW _ t 13 (freshNetBits 272 13) - evalBitsW _ t 13 (freshNetBits 209 12 ++ [Bit.zero])
      rw [eDiffLt t, eAdd13 t, ht13]; rfl
    · intro t
      change evalBitsW _ t 1 [.net 298] =
        BitVec.ofBool ((evalBitsW _ t 12 (freshNetBits 209 12)).ule (evalBitsW _ t 12 (freshNetBits 197 12)))
      rw [eGe15 t, eAR1 t, eTR1 t]; rfl
    · intro t
      change evalBitsW _ t 12 (freshNetBits 299 12) =
        evalMux (evalBitsW _ t 12 (freshNetBits 285 12)) (evalBitsW _ t 12 (freshNetBits 260 12)) (evalBitsW _ t 1 [.net 298])
      rw [eVNxt t, eDiffLt12 t, eDiffGe t, eGe15 t]; rfl
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 39 12) = evalBitsW _ t 12 (freshNetBits 248 12)
      rw [eOutU (t + 1), eUNxt t]; rfl
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 51 12) = evalBitsW _ t 12 (freshNetBits 299 12)
      rw [eOutV (t + 1), eVNxt t]; rfl
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 197 12) = evalBitsW _ t 12 (freshNetBits 3 12)
      rw [eAR1 (t + 1), hInA t]; rfl
    · intro t
      change evalBitsW _ (t + 1) 12 (freshNetBits 209 12) = evalBitsW _ t 12 (freshNetBits 185 12)
      rw [eTR1 (t + 1), eT t]; rfl

/-- Helper: two modules satisfying `KyberIOEqs` on environments with matching inputs
    have identical `out_u` and `out_v` on EVERY cycle `t ≥ 0` (including cycles 0 and 1). -/
private theorem io_outputs_eq_of_kyberIOEqs {m₁ m₂ : YosysModule} {e₁ e₂ : NetEnv}
    (h1 : KyberIOEqs m₁ e₁) (h2 : KyberIOEqs m₂ e₂)
    (ha : ∀ t, m₁.portSig e₁ "a" 12 t = m₂.portSig e₂ "a" 12 t)
    (hb : ∀ t, m₁.portSig e₁ "b" 12 t = m₂.portSig e₂ "b" 12 t)
    (hw : ∀ t, m₁.portSig e₁ "w" 12 t = m₂.portSig e₂ "w" 12 t) :
    (∀ t, m₁.portSig e₁ "out_u" 12 t = m₂.portSig e₂ "out_u" 12 t) ∧
    (∀ t, m₁.portSig e₁ "out_v" 12 t = m₂.portSig e₂ "out_v" 12 t) := by
  constructor
  · intro t
    match t with
    | 0 => rw [h1.u0, h2.u0]
    | 1 => rw [h1.u1, h2.u1]
    | k + 2 => rw [h1.u2 k, h2.u2 k, ha k, hb k, hw k]
  · intro t
    match t with
    | 0 => rw [h1.v0, h2.v0]
    | 1 => rw [h1.v1, h2.v1]
    | k + 2 => rw [h1.v2 k, h2.v2 k, ha k, hb k, hw k]

/-- **100% Unconditional Cycle-Exact Wire-Level Equivalence (`≃_sync`):**
    `kyber_butterfly_base` and `kyber_butterfly_opt` agree bit-for-bit on ALL ports
    for ALL 12-bit inputs `0..4095` on EVERY cycle `t ≥ 0` (including startup cycles 0 and 1). -/
theorem kyber_butterfly_equiv :
    kyber_butterfly_base.toStreamModule ≃_sync kyber_butterfly_opt.toStreamModule := by
  constructor
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    let env₂ := mkOptEnv env₁
    have hv₂ : kyber_butterfly_opt.valid env₂ := mkOptEnv_valid env₁
    have hIn : ∀ t nid, nid < 39 → env₁ t nid = env₂ t nid := by
      intro t nid h; simp [env₂, mkOptEnv, h]
    have hIO := io_outputs_eq_of_kyberIOEqs (kyber_base_io_eqs env₁ hv₁) (kyber_opt_io_eqs env₂ hv₂)
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
    refine ⟨env₂, hv₂, ?_, ?_⟩
    · yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]
      refine ⟨fun t => evalBitsW_eq_of_lt39 hIn t 12 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 12 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 1 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 12 _⟩
    · yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]
      refine ⟨fun t => by simpa [YosysModule.portSig, kyber_butterfly_base, kyber_butterfly_opt] using hIO.1 t,
              fun t => by simpa [YosysModule.portSig, kyber_butterfly_base, kyber_butterfly_opt] using hIO.2 t⟩
  · apply toStreamModule_syncRefines (hIface := by rfl)
    intro env₁ hv₁
    let env₂ := mkBaseEnv env₁
    have hv₂ : kyber_butterfly_base.valid env₂ := mkBaseEnv_valid env₁
    have hIn : ∀ t nid, nid < 39 → env₁ t nid = env₂ t nid := by
      intro t nid h; simp [env₂, mkBaseEnv, h]
    have hIO := io_outputs_eq_of_kyberIOEqs (kyber_opt_io_eqs env₁ hv₁) (kyber_base_io_eqs env₂ hv₂)
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
      (fun t => by yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]; apply evalBitsW_eq_of_lt39 hIn t 12 _ (by decide))
    refine ⟨env₂, hv₂, ?_, ?_⟩
    · yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]
      refine ⟨fun t => evalBitsW_eq_of_lt39 hIn t 12 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 12 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 1 _,
              fun t => evalBitsW_eq_of_lt39 hIn t 12 _⟩
    · yosys_simp [kyber_butterfly_base, kyber_butterfly_opt]
      refine ⟨fun t => by simpa [YosysModule.portSig, kyber_butterfly_base, kyber_butterfly_opt] using hIO.1 t,
              fun t => by simpa [YosysModule.portSig, kyber_butterfly_base, kyber_butterfly_opt] using hIO.2 t⟩

/-- **ML-KEM Cooley-Tukey Butterfly Functional Theorem transferred automatically to `kyber_butterfly_opt`:** -/
theorem kyber_opt_cooley_tukey (env : NetEnv) (hv : kyber_butterfly_opt.valid env) (t : Nat)
    (ha : (kyber_butterfly_opt.portSig env "a" 12 t).toNat < 3329)
    (hb : (kyber_butterfly_opt.portSig env "b" 12 t).toNat < 3329)
    (hw : (kyber_butterfly_opt.portSig env "w" 12 t).toNat < 3329) :
    (kyber_butterfly_opt.portSig env "out_u" 12 (t + 2)).toNat =
      ((kyber_butterfly_opt.portSig env "a" 12 t).toNat +
       (kyber_butterfly_opt.portSig env "w" 12 t).toNat *
       (kyber_butterfly_opt.portSig env "b" 12 t).toNat) % 3329 ∧
    (kyber_butterfly_opt.portSig env "out_v" 12 (t + 2)).toNat =
      ((kyber_butterfly_opt.portSig env "a" 12 t).toNat + 3329 -
       ((kyber_butterfly_opt.portSig env "w" 12 t).toNat *
        (kyber_butterfly_opt.portSig env "b" 12 t).toNat) % 3329) % 3329 :=
  cooley_tukey_of_io_eqs (kyber_opt_io_eqs env hv) t ha hb hw

/-! ## Part 5: Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` (`CombStreamBridge`) -/

/-- Realistic CMOS-style FF timing (`tSu = 2`, `tHd = 1`, `tCqMin = 1`, `tCqMax = 3`, `holdQ = 2`). -/
def kyberFFTiming : FFTiming where
  tSu    := 2
  tHd    := 1
  tCqMin := 1
  tCqMax := 3
  cq_le  := by omega

/-- Realistic per-cell delay library for Kyber NTT datapaths:
    - `$mul`: `[6, 16]` (multi-bit array/Wallace multiplier)
    - `$add` / `$sub`: `[1, 2]` (parallel-prefix carry-lookahead adder/subtractor)
    - `$ge` / `$lt`: `[1, 2]` (magnitude comparator)
    - `$mux`: `[1, 1]` (2:1 multiplexer)
    - `$not` / `$and` / `$or` / `$xor`: `[1, 1]`
    - `$dff`: `kyberFFTiming.toRegTiming` (`tSu = 2, tHd = 1, tCqMax = 3, holdQ = 2`). -/
def kyberTiming : CellTiming where
  combDelay := fun c =>
    match c.spec with
    | .binary .mul _ _ _ _ _ _ _ _ => (6, 16)
    | .binary .add _ _ _ _ _ _ _ _ => (1, 2)
    | .binary .sub _ _ _ _ _ _ _ _ => (1, 2)
    | .binary .ge  _ _ _ _ _ _ _ _ => (1, 2)
    | .binary .lt  _ _ _ _ _ _ _ _ => (1, 2)
    | .mux _ _ _ _ _               => (1, 1)
    | .unary .not _ _ _ _ _        => (1, 1)
    | .binary .and _ _ _ _ _ _ _ _ => (1, 1)
    | .binary .or  _ _ _ _ _ _ _ _ => (1, 1)
    | .binary .xor _ _ _ _ _ _ _ _ => (1, 1)
    | _                            => (1, 2)
  regTiming := fun _ => kyberFFTiming.toRegTiming

/-- Primary input timing contract (`clk` returns `none`; data inputs `a`, `b`, `w` arrive
    within 2 ticks of the prior edge and hold 1 tick past the next edge). -/
def kyberInTiming : String → Option NetTiming
  | "clk" => none
  | "a"   => some (NetTiming.ofSyncInput 1 2)
  | "b"   => some (NetTiming.ofSyncInput 1 2)
  | "w"   => some (NetTiming.ofSyncInput 1 2)
  | _     => none

/-- Automatically computed STA certificates for baseline and optimized Kyber butterflies. -/
def kyberBaseCert : STACert := sta_cert_eval% (computeSTA kyber_butterfly_base kyberTiming kyberInTiming)
def kyberOptCert  : STACert := sta_cert_eval% (computeSTA kyber_butterfly_opt  kyberTiming kyberInTiming)

/-- Computed output port timing contracts (both `out_u` and `out_v` are registered outputs). -/
def kyberBaseOutTiming (name : String) : NetTiming :=
  computePortTiming kyber_butterfly_base kyberBaseCert name

def kyberOptOutTiming (name : String) : NetTiming :=
  computePortTiming kyber_butterfly_opt kyberOptCert name

-- Observe dramatic STA tightening from retiming + CSD shift-add strength reduction:
--   Baseline Stage 1: in(2) + 3*$mul(48) + 2*$sub(4) + $mux(1) + tSu(2) = 57 ticks!
--   Opt Stage 1:      in(2) + 1*$mul(16) + tSu(2)                       = 20 ticks!
--   Opt Stage 2:      tCq(3) + 3*add/sub(6) + 2*add(4) + 2*sub(4) + mux(1) + add(2) + sub(2) + mux(1) + tSu(2) = 25 ticks!
-- Result: 57 → 25 ticks (2.28× faster Fmax!).
#guard checkSTA kyber_butterfly_base kyberTiming 25 25 kyberInTiming kyberBaseCert == false
#guard checkSTA kyber_butterfly_base kyberTiming 56 56 kyberInTiming kyberBaseCert == false
#guard checkSTA kyber_butterfly_base kyberTiming 57 57 kyberInTiming kyberBaseCert == true
#guard checkSTA kyber_butterfly_opt  kyberTiming 24 24 kyberInTiming kyberOptCert  == false
#guard checkSTA kyber_butterfly_opt  kyberTiming 25 25 kyberInTiming kyberOptCert  == true

#guard kyberOptOutTiming "out_u" == ⟨0, 3, 2⟩
#guard kyberOptOutTiming "out_v" == ⟨0, 3, 2⟩

/-- Extract a compact `(cellIdx, outEntry)` certificate (1 entry per combinational cell)
    so `sta_cert_eval%` materializes it as a kernel literal. -/
def computeCombCert (m : YosysModule) (cert : STACert) : STACert :=
  ⟨(m.cells.zipIdx).filterMap fun ⟨c, idx⟩ =>
    match c.spec.combOutput? with
    | some (wY, y) =>
      match ((y.take wY).filterMap fun | .net nid => cert.findEntry? nid | _ => none).head? with
      | some e => some (idx, e)
      | none   => none
    | none => none⟩

/-- Decidable field-wise equality on `NetEntry`. -/
def netEntryEq (a b : NetEntry) : Bool :=
  decide (a.rank = b.rank) &&
  decide (a.timing.arr0 = b.timing.arr0) &&
  decide (a.timing.arr = b.timing.arr) &&
  decide (a.timing.hold = b.timing.hold)

private theorem netEntryEq_eq {a b : NetEntry} (h : netEntryEq a b = true) : a = b := by
  cases a with | mk r1 t1 =>
  cases b with | mk r2 t2 =>
  cases t1; cases t2
  simp only [netEntryEq, Bool.and_eq_true, decide_eq_true_eq] at h
  grind

private theorem opsAllCert_mono {cert : STACert} {ops : List (Nat × List Bit)}
    {p q : NetEntry → Bool} (h : opsAllCert cert ops p = true)
    (hpq : ∀ e, p e = true → q e = true) : opsAllCert cert ops q = true := by
  simp only [opsAllCert, bitsAllCert, List.all_eq_true] at h ⊢
  intro op hop b hb
  have h1 := h op hop b hb
  cases b with
  | zero | one => rfl
  | x | z => simp at h1
  | net nid =>
    cases hf : cert.findEntry? nid with
    | none => simp [hf] at h1
    | some e =>
      simp only [hf] at h1 ⊢
      apply hpq e h1

/-- Check once per cell: for combinational cells verify BOTH the witness entry bounds
    (needed for `isCombDriven`) AND the clock bounds (needed for `checkCellSTA`);
    for non-combinational cells run `checkCellSTA`. -/
def checkCellsFast (timing : CellTiming) (firstEdge period : Nat) (cert combCert : STACert) :
    List Cell → Nat → Bool
  | [], _ => true
  | c :: cs, idx =>
    (match c.spec.combOutput? with
     | some _ =>
       match combCert.findEntry? idx with
       | some e =>
         let d := timing.combDelay c
         decide (e.timing.arr0 + 1 ≤ firstEdge) &&
         decide (e.timing.arr + 1 ≤ period) &&
         decide (d.2 ≤ e.timing.arr0) &&
         decide (d.2 ≤ e.timing.arr) &&
         opsAllCert cert c.spec.combInputs fun eIn =>
           decide (eIn.rank < e.rank) &&
           decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
           decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
           decide (e.timing.hold ≤ eIn.timing.hold + d.1)
       | none => false
     | none => checkCellSTA timing firstEdge period cert c) &&
    checkCellsFast timing firstEdge period cert combCert cs (idx + 1)

/-- Check that some combinational cell drives `nid` with matching witness entry `e`.
    Checks `netEntryEq` before scanning output bits so mismatched cells exit in O(1). -/
def anyCombCell (combCert : STACert) (nid : Nat) (e : NetEntry) :
    List Cell → Nat → Bool
  | [], _ => false
  | c :: cs, idx =>
    (match combCert.findEntry? idx with
     | some e' =>
       netEntryEq e' e &&
       match c.spec.combOutput? with
       | some (wY, y) => netInBitsW wY y nid
       | none => false
     | none => false) ||
    anyCombCell combCert nid e cs (idx + 1)

private theorem isCombDriven_of_cellsFast (timing : CellTiming) (firstEdge period : Nat)
    (cert combCert : STACert) (nid : Nat) (e : NetEntry) :
    ∀ (cs : List Cell) (idx : Nat),
      checkCellsFast timing firstEdge period cert combCert cs idx = true →
      anyCombCell combCert nid e cs idx = true →
      cs.any (fun c =>
        match c.spec.combOutput? with
        | some (wY, y) =>
          let d := timing.combDelay c
          netInBitsW wY y nid &&
          decide (d.2 ≤ e.timing.arr0) &&
          decide (d.2 ≤ e.timing.arr) &&
          opsAllCert cert c.spec.combInputs fun eIn =>
            decide (eIn.rank < e.rank) &&
            decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
            decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
            decide (e.timing.hold ≤ eIn.timing.hold + d.1)
        | none =>
          match c.spec with
          | .mem width _ _ abits _ _ rdPorts =>
            let rt := timing.regTiming c
            let d := timing.memAsyncRdDelay c
            rdPorts.any fun rp =>
              !rp.clkEnable &&
              netInBitsW width rp.dataBits nid &&
              decide (d.2 ≤ e.timing.arr0) &&
              decide (rt.tCqMax + d.2 ≤ e.timing.arr) &&
              decide (e.timing.hold ≤ rt.holdQ + d.1) &&
              bitsAllCert cert abits rp.addrBits fun eIn =>
                decide (eIn.rank < e.rank) &&
                decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
                decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
                decide (e.timing.hold ≤ eIn.timing.hold + d.1)
          | _ => false) = true
  | [], _, _, hAny => by simp [anyCombCell] at hAny
  | c :: cs, idx, hChk, hAny => by
    simp only [checkCellsFast, Bool.and_eq_true] at hChk
    simp only [anyCombCell, Bool.or_eq_true] at hAny
    simp only [List.any_cons, Bool.or_eq_true]
    rcases hAny with hThis | hRest
    · left
      cases hf : combCert.findEntry? idx with
      | none => simp [hf] at hThis
      | some e' =>
        simp only [hf, Bool.and_eq_true] at hThis
        have heq : e' = e := netEntryEq_eq hThis.1
        subst heq
        cases hco : c.spec.combOutput? with
        | none => simp [hco] at hThis
        | some wy =>
          have hbit : netInBitsW wy.1 wy.2 nid = true := by simpa [hco] using hThis.2
          have hHead := hChk.1
          simp only [hco, hf, Bool.and_eq_true] at hHead
          simp only [hbit, Bool.true_and, Bool.and_eq_true]
          refine ⟨⟨hHead.1.1.2, hHead.1.2⟩, hHead.2⟩
    · right
      apply isCombDriven_of_cellsFast timing firstEdge period cert combCert nid e cs (idx + 1) hChk.2 hRest

private theorem checkCellsSTA_of_cellsFast (timing : CellTiming) (firstEdge period : Nat)
    (cert combCert : STACert) :
    ∀ (cs : List Cell) (idx : Nat),
      checkCellsFast timing firstEdge period cert combCert cs idx = true →
      cs.all (fun c => checkCellSTA timing firstEdge period cert c) = true
  | [], _, _ => rfl
  | c :: cs, idx, hChk => by
    simp only [checkCellsFast, Bool.and_eq_true] at hChk
    simp only [List.all_cons, Bool.and_eq_true]
    refine ⟨?_, checkCellsSTA_of_cellsFast timing firstEdge period cert combCert cs (idx + 1) hChk.2⟩
    have hHead := hChk.1
    cases hco : c.spec.combOutput? with
    | none => simpa [hco] using hHead
    | some wy =>
      unfold checkCellSTA
      simp only [hco] at hHead ⊢
      cases hf : combCert.findEntry? idx with
      | none => simp [hf] at hHead
      | some e =>
        simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at hHead
        obtain ⟨⟨⟨⟨ha0, ha⟩, hd0⟩, hd⟩, hops⟩ := hHead
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨⟨by omega, by omega⟩, opsAllCert_mono hops fun eIn hIn => ?_⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hIn ⊢
        omega

/-- Cell-batched `checkSTA` witness checker: evaluates `opsAllCert` ONLY ONCE per combinational
    cell (implying both `isCombDriven` and `checkCellSTA`), achieving fast kernel `decide`
    with zero extra axioms. -/
def fastCheckSTA (m : YosysModule) (timing : CellTiming) (firstEdge period : Nat)
    (inTiming : String → Option NetTiming) (cert combCert : STACert) : Bool :=
  decide (1 ≤ firstEdge) &&
  checkCellsFast timing firstEdge period cert combCert m.cells 0 &&
  (cert.entries.all fun kv =>
    let nid := kv.1
    let e := kv.2
    decide (e.timing.arr0 + 1 ≤ firstEdge) &&
    decide (e.timing.arr + 1 ≤ period) &&
    if e.rank == 0 then
      isInputDriven m inTiming nid e || isRegDriven m timing nid e
    else
      anyCombCell combCert nid e m.cells 0) &&
  (m.inits.all fun kv =>
    match cert.findEntry? kv.1 with
    | some e => e.timing.arr0 == 0
    | none   => false)

/-- Soundness of `fastCheckSTA`: implies `TimedJson.checkSTA = true` with zero extra axioms. -/
theorem checkSTA_of_fastCheckSTA (m : YosysModule) (timing : CellTiming)
    (firstEdge period : Nat) (inTiming : String → Option NetTiming) (cert combCert : STACert)
    (h : fastCheckSTA m timing firstEdge period inTiming cert combCert = true) :
    checkSTA m timing firstEdge period inTiming cert = true := by
  simp only [fastCheckSTA, checkSTA, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨h1, hCells⟩, hEnt⟩, hInits⟩ := h
  refine ⟨⟨⟨h1, fun kv hkv => ?_⟩, ?_⟩, hInits⟩
  · have he := hEnt kv hkv
    refine ⟨he.1, ?_⟩
    by_cases hr : (kv.2.rank == 0) = true
    · simp only [hr] at he ⊢
      apply he.2
    · simp only [hr] at he ⊢
      unfold isCombDriven
      apply isCombDriven_of_cellsFast timing firstEdge period cert combCert kv.1 kv.2 m.cells 0 hCells he.2
  · have hall := checkCellsSTA_of_cellsFast timing firstEdge period cert combCert m.cells 0 hCells
    simpa [List.all_eq_true] using hall

def kyberBaseCombCert : STACert := sta_cert_eval% (computeCombCert kyber_butterfly_base kyberBaseCert)
def kyberOptCombCert  : STACert := sta_cert_eval% (computeCombCert kyber_butterfly_opt  kyberOptCert)

set_option maxRecDepth 4096 in
/-- Kernel-verified STA failure for `kyber_butterfly_base` at the optimized clock period `25`. -/
theorem kyber_base_sta_fails_at_25 :
    checkSTA kyber_butterfly_base kyberTiming 25 25 kyberInTiming kyberBaseCert = false := by
  decide

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure for `kyber_butterfly_base` at `period = 57`. -/
theorem kyber_base_sta_ok :
    checkSTA kyber_butterfly_base kyberTiming 57 57 kyberInTiming kyberBaseCert = true :=
  checkSTA_of_fastCheckSTA kyber_butterfly_base kyberTiming 57 57 kyberInTiming kyberBaseCert
    kyberBaseCombCert (by decide)

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure for `kyber_butterfly_opt` at `period = 25` (**2.28× faster Fmax**). -/
theorem kyber_opt_sta_ok :
    checkSTA kyber_butterfly_opt kyberTiming 25 25 kyberInTiming kyberOptCert = true :=
  checkSTA_of_fastCheckSTA kyber_butterfly_opt kyberTiming 25 25 kyberInTiming kyberOptCert
    kyberOptCombCert (by decide)

set_option maxRecDepth 4096 in
theorem kyber_opt_hold_ge1 : checkAllHoldGe1 kyberOptCert = true := by decide

set_option maxRecDepth 4096 in
theorem kyber_base_outputs_sta_ok :
    ∀ q ∈ kyber_butterfly_base.outputPorts,
      checkPortTiming kyberBaseCert q.bits (kyberBaseOutTiming q.name) = true := by
  decide

set_option maxRecDepth 4096 in
theorem kyber_opt_outputs_sta_ok :
    ∀ q ∈ kyber_butterfly_opt.outputPorts,
      checkPortTiming kyberOptCert q.bits (kyberOptOutTiming q.name) = true := by
  decide

/-- **End-to-End Layer 3 → Layer 1 → Level-0 ML-KEM Theorem (`kyber_butterfly_opt`):**
    For ANY clock domain `clk` with `firstEdge ≥ 25` and `period ≥ 25` (allowing arbitrary
    clock jitter!) and ANY valid glitchy ns-scale execution `nsEnv` of `kyber_butterfly_opt`:
    1. Sampling at `clk.edge k - 1` yields a valid Layer-1 execution `kyber_butterfly_opt.valid env`.
    2. Sampling directly at `clk.edge k` coincides with `samplePreEdge` on `out_u` and `out_v`.
    3. Both `out_u` and `out_v` satisfy registered output stability `⟨0, 3, 2⟩`.
    4. For every cycle `t` with canonical ML-KEM inputs `< 3329`, the sampled outputs at cycle
       `t + 2` compute the exact Cooley-Tukey NTT butterfly `(a ± w·b) mod 3329`! -/
theorem kyber_opt_timed_end_to_end
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 25 ≤ clk.firstEdge)
    (hPer   : 25 ≤ clk.period)
    (hTimed : kyber_butterfly_opt.timedValid kyberTiming clk nsEnv)
    (hIn    : SyncInputsValid kyber_butterfly_opt clk kyberInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    kyber_butterfly_opt.valid env ∧
    SyncPortTiming clk ⟨0, 3, 2⟩ (kyber_butterfly_opt.portBits "out_u") nsEnv ∧
    SyncPortTiming clk ⟨0, 3, 2⟩ (kyber_butterfly_opt.portBits "out_v") nsEnv ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_u") =
          evalBits env k (kyber_butterfly_opt.portBits "out_u")) ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_v") =
          evalBits env k (kyber_butterfly_opt.portBits "out_v")) ∧
    ∀ t,
      (kyber_butterfly_opt.portSig env "a" 12 t).toNat < 3329 →
      (kyber_butterfly_opt.portSig env "b" 12 t).toNat < 3329 →
      (kyber_butterfly_opt.portSig env "w" 12 t).toNat < 3329 →
      (kyber_butterfly_opt.portSig env "out_u" 12 (t + 2)).toNat =
        ((kyber_butterfly_opt.portSig env "a" 12 t).toNat +
         (kyber_butterfly_opt.portSig env "w" 12 t).toNat *
         (kyber_butterfly_opt.portSig env "b" 12 t).toNat) % 3329 ∧
      (kyber_butterfly_opt.portSig env "out_v" 12 (t + 2)).toNat =
        ((kyber_butterfly_opt.portSig env "a" 12 t).toNat + 3329 -
         ((kyber_butterfly_opt.portSig env "w" 12 t).toNat *
          (kyber_butterfly_opt.portSig env "b" 12 t).toNat) % 3329) % 3329 := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction kyber_butterfly_opt kyberTiming clk
    kyberInTiming kyberOptCert nsEnv kyber_opt_sta_ok hFirst hPer hTimed hIn
  have hUStab : SyncPortTiming clk ⟨0, 3, 2⟩ (kyber_butterfly_opt.portBits "out_u") nsEnv :=
    yosys_sta_output_timing hAll _ _ (by decide)
  have hVStab : SyncPortTiming clk ⟨0, 3, 2⟩ (kyber_butterfly_opt.portBits "out_v") nsEnv :=
    yosys_sta_output_timing hAll _ _ (by decide)
  have hUEdge : ∀ k, evalBits (sampleAtEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_u") =
      evalBits (samplePreEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_u") :=
    evalBits_sampleAtEdge_eq_samplePreEdge kyber_opt_sta_ok hFirst hPer
      kyber_opt_hold_ge1 hAll _ (by decide)
  have hVEdge : ∀ k, evalBits (sampleAtEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_v") =
      evalBits (samplePreEdge clk nsEnv) k (kyber_butterfly_opt.portBits "out_v") :=
    evalBits_sampleAtEdge_eq_samplePreEdge kyber_opt_sta_ok hFirst hPer
      kyber_opt_hold_ge1 hAll _ (by decide)
  refine ⟨hValid, hUStab, hVStab, hUEdge, hVEdge, fun t ha hb hw =>
    kyber_opt_cooley_tukey (samplePreEdge clk nsEnv) hValid t ha hb hw⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement (`kyber_butterfly_opt` at `period ≥ 25`):** -/
theorem kyber_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 25 ≤ clk.firstEdge) (hPer : 25 ≤ clk.period) :
    toPrefixTimedModule kyber_butterfly_opt kyberTiming clk kyberInTiming ⊑
    toLayer1PrefixSpec kyber_butterfly_opt clk kyberInTiming kyberOptOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec kyber_butterfly_opt kyberTiming clk
    kyberInTiming kyberOptCert kyberOptOutTiming kyber_opt_sta_ok hFirst hPer
    kyber_opt_outputs_sta_ok

/-- Native Graphiti `⊑` Prefix-Stream Refinement (`kyber_butterfly_base` at `period ≥ 57`). -/
theorem kyber_base_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 57 ≤ clk.firstEdge) (hPer : 57 ≤ clk.period) :
    toPrefixTimedModule kyber_butterfly_base kyberTiming clk kyberInTiming ⊑
    toLayer1PrefixSpec kyber_butterfly_base clk kyberInTiming kyberBaseOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec kyber_butterfly_base kyberTiming clk
    kyberInTiming kyberBaseCert kyberBaseOutTiming kyber_base_sta_ok hFirst hPer
    kyber_base_outputs_sta_ok

/-! ## Part 6: Axiom Audit -/

#print axioms barrett3329_eq_mod
#print axioms csd5039_bv36
#print axioms csd5039_bv36_balanced
#print axioms shiftAdd3329_bv24
#print axioms shiftAdd3329_bv24_balanced
#print axioms barrettBV_toNat
#print axioms kyber_base_cooley_tukey
#print axioms kyber_opt_eq
#print axioms kyber_butterfly_equiv
#print axioms kyber_opt_cooley_tukey
#print axioms kyber_base_sta_fails_at_25
#print axioms kyber_base_sta_ok
#print axioms kyber_opt_sta_ok
#print axioms kyber_opt_timed_end_to_end
#print axioms kyber_opt_prefix_refines_layer1
#print axioms kyber_base_prefix_refines_layer1

end Graphiti.RTLIL.KyberButterflyExample
