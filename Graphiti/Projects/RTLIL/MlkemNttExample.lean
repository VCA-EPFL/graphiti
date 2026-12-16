/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.TimedJson
import Graphiti.Projects.RTLIL.CombStreamBridge
import Graphiti.Projects.RTLIL.KyberButterflyExample

/-!
# End-to-End Verification & Cross-Stage Montgomery Optimization of Upstream Apache 2.0 ML-KEM NTT RTL

Multi-layer verification and verified RTLIL graph optimization of the real open-source
Apache 2.0 ML-KEM / Kyber ($n = 256, q = 3329$) NTT/INTT butterfly and 5-stage Montgomery
multiplier from `quannguyen247/ntt-mlkem` (`Verilog/mlkem_ntt/`):

1. **Real Upstream Apache 2.0 Verilog → Yosys 0.71 JSON Ingestion:**
   - `mlkem_modmul_base` (`ntt_mod_mul_12b.v`, 17 RTLIL cells): 5-stage pipelined unsigned
     Montgomery multiplier (`R = 2¹⁶`, `QINV = -q⁻¹ mod 2¹⁶ = 3327`, hand-coded CSD).
   - `mlkem_butterfly_base` (`ntt_butterfly.v` + `ntt_mod_mul_12b.v`, 70 RTLIL cells):
     7-stage unified Forward NTT (Cooley-Tukey) / Inverse NTT (Gentleman-Sande) / Final INTT
     Scaling butterfly with synchronous `rst_n`, `valid_i`/`valid_o`, and operand isolation.
2. **Mathlib Finite-Field (`ZMod 3329`) & Polynomial CRT Specification:**
   - `Fact (Nat.Prime 3329)` equips `ZMod 3329` with its Mathlib `Field` structure.
   - Proves FIPS 203 ML-KEM primitive root `ζ = 17` (`17^128 = -1`, `17^256 = 1`),
     Montgomery inverse `(65536 : ZMod 3329)⁻¹ = 169`, and scaling factors (`128⁻¹ = 3303`,
     `512 * R⁻¹ = 128⁻¹`, `1441 * R⁻¹ = R * 128⁻¹`).
   - Proves `ctButterfly_poly_crt` and `gsButterfly_poly_crt_inv` in `Polynomial (ZMod 3329)`
     quotient rings `Polynomial (ZMod 3329) ⧸ Ideal.span {X ^ k ± C ζ}`, plus `mlkem_poly_split_256`.
3. **Executable Verified RTLIL Optimization (`optimizeMlkemModMul` & `optimizeMlkemButterfly`):**
   - **Cross-Stage Montgomery Carry-Only Reduction** (invisible to Yosys/ABC): exploits
     `3327 * 3329 ≡ -1 (mod 2¹⁶)` across the `t_reg → (m_reg, t_reg_d1)` register boundary
     and `3329 = 13 * 2⁸ + 1` low-byte elimination to collapse `t_reg_d1[15:0]` (16 FFs) into
     a single 1-bit nonzero flag `t_nz_d1 = |t_reg[15:0]` (**-14 post-synth FFs**), replace
     four cascaded 29-bit add/sub cells with narrow 20-bit/13-bit adders, and shrink
     `t_plus_reg` from 29 bits to 13 bits.
   - **Shared Stage-6 Modular Adder:** factors `mode` mux before `ntt_mod_add` on `a_st6`,
     eliminating a duplicate modular adder (`-4` RTLIL cells).
   - **100% Unconditional Cycle-Exact `≃_sync`** on EVERY cycle `t ≥ 0` (even with uninitialized
     power-on registers and arbitrary `mode`/`rst_n` sequences!).
4. **Honest Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` (`CombStreamBridge`):**
   - Width-aware `mlkemTiming` closes STA cleanly and lifts glitchy ns-scale executions directly
     to the Mathlib `ZMod 3329` CT / GS / Scale specification.
-/

namespace Graphiti.RTLIL.MlkemNttExample

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Timed
open Graphiti.RTLIL.CombStreamBridge
open Graphiti.RTLIL.KyberButterflyExample
open Polynomial

/-! ## Part 1: Real Upstream Yosys 0.71 JSON Ingestion (`quannguyen247/ntt-mlkem`) -/

/-- Real upstream Apache 2.0 5-stage pipelined ML-KEM Montgomery multiplier (`ntt_mod_mul_12b.v`). -/
def mlkem_modmul_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/mlkem_ntt/ntt_mod_mul_12b_base.json" "ntt_mod_mul_12b"

/-- Real upstream Apache 2.0 7-stage unified ML-KEM NTT/INTT/Scale butterfly (`ntt_butterfly.v`). -/
def mlkem_butterfly_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/mlkem_ntt/ntt_butterfly_base.json" "ntt_butterfly"

#guard mlkem_modmul_base.isSingleClockDomain == true
#guard hasNoUnknownCells mlkem_modmul_base == true
#guard hasNoXZ mlkem_modmul_base == true
#guard parseYosysModule mlkem_modmul_base.toJsonString "ntt_mod_mul_12b" == .ok mlkem_modmul_base

#guard mlkem_butterfly_base.isSingleClockDomain == true
#guard hasNoUnknownCells mlkem_butterfly_base == true
#guard hasNoXZ mlkem_butterfly_base == true
#guard parseYosysModule mlkem_butterfly_base.toJsonString "ntt_butterfly" == .ok mlkem_butterfly_base

/-! ## Part 2: Mathlib Finite-Field (`ZMod 3329`) & Polynomial CRT Specification -/

/-- ML-KEM / Kyber prime modulus `q = 3329` (FIPS 203). -/
abbrev mlkemQ : Nat := 3329

/-- `3329` is prime, giving `ZMod 3329` its Mathlib `Field` instance. -/
instance mlkemQ_prime : Fact (Nat.Prime 3329) := ⟨by norm_num⟩

/-- The finite field `𝔽_3329 = ZMod 3329` of ML-KEM (FIPS 203). -/
abbrev Fq := ZMod 3329

/-- Canonical field embedding of a 12-bit hardware word into `𝔽_3329`. -/
abbrev bvToFq (x : BitVec 12) : Fq := (x.toNat : Fq)

/-- FIPS 203 ML-KEM primitive 256th root of unity `ζ = 17 ∈ 𝔽_3329`. -/
abbrev mlkemZeta : Fq := 17

/-- Montgomery radix `R = 2¹⁶` in `𝔽_3329`. -/
abbrev montR : Fq := (65536 : Fq)

/-- `ζ = 17` is a primitive 256th root of unity in `𝔽_3329`: `ζ¹²⁸ = -1` and `ζ²⁵⁶ = 1`. -/
theorem mlkem_zeta_primitive :
    mlkemZeta ^ 128 = (-1 : Fq) ∧ mlkemZeta ^ 256 = (1 : Fq) := by
  have h128 : mlkemZeta ^ 128 = (-1 : Fq) := by
    have h2   : mlkemZeta ^ 2   = (289 : Fq)  := by decide
    have h4   : mlkemZeta ^ 4   = (296 : Fq)  := by rw [show (4 : Nat) = 2 * 2 by rfl, pow_mul, h2]; decide
    have h8   : mlkemZeta ^ 8   = (1062 : Fq) := by rw [show (8 : Nat) = 4 * 2 by rfl, pow_mul, h4]; decide
    have h16  : mlkemZeta ^ 16  = (2642 : Fq) := by rw [show (16 : Nat) = 8 * 2 by rfl, pow_mul, h8]; decide
    have h32  : mlkemZeta ^ 32  = (2580 : Fq) := by rw [show (32 : Nat) = 16 * 2 by rfl, pow_mul, h16]; decide
    have h64  : mlkemZeta ^ 64  = (1729 : Fq) := by rw [show (64 : Nat) = 32 * 2 by rfl, pow_mul, h32]; decide
    rw [show (128 : Nat) = 64 * 2 by rfl, pow_mul, h64]; decide
  refine ⟨h128, ?_⟩
  rw [show (256 : Nat) = 128 * 2 by rfl, pow_mul, h128]
  norm_num

/-- `R = 2¹⁶` is invertible in `𝔽_3329` with exact inverse `R⁻¹ = 169` (since `65536 * 169 = 3327 * 3329 + 1`). -/
theorem mlkem_mont_R_inv :
    montR * (169 : Fq) = 1 ∧ montR⁻¹ = (169 : Fq) := by
  have h : montR * (169 : Fq) = 1 := by decide
  refine ⟨h, ?_⟩
  have hne : montR ≠ 0 := by decide
  apply (mul_left_cancel₀ hne)
  rw [mul_inv_cancel₀ hne, h]

/-- FIPS 203 final INTT scaling identities in `𝔽_3329`:
    - `128⁻¹ = 3303`
    - `512 * R⁻¹ = 128⁻¹` (direct Montgomery-encoded `128⁻¹`)
    - `1441 * R⁻¹ = R * 128⁻¹` (`NTT_SCALE = 1441 = R² / 128 mod 3329` in `ntt_defs.vh`). -/
theorem mlkem_scale_identities :
    (128 : Fq)⁻¹ = (3303 : Fq) ∧
    (512 : Fq) * montR⁻¹ = (128 : Fq)⁻¹ ∧
    (1441 : Fq) * montR⁻¹ = montR * (128 : Fq)⁻¹ := by
  have h128 : (128 : Fq) * (3303 : Fq) = 1 := by decide
  have hne : (128 : Fq) ≠ 0 := by decide
  have hinv : (128 : Fq)⁻¹ = (3303 : Fq) := by
    apply (mul_left_cancel₀ hne); rw [mul_inv_cancel₀ hne, h128]
  rw [mlkem_mont_R_inv.2, hinv]
  decide

/-- Algebraic Forward Cooley-Tukey butterfly in the Mathlib field `𝔽_3329`. -/
def ctButterfly (ζ a b : Fq) : Fq × Fq :=
  (a + ζ * b, a - ζ * b)

/-- Algebraic Inverse Gentleman-Sande butterfly in the Mathlib field `𝔽_3329`. -/
def gsButterfly (ζ a b : Fq) : Fq × Fq :=
  (a + b, (a - b) * ζ)

/-- **Algebraic CT / GS Invertibility in `𝔽_3329`:**
    Composing a forward Cooley-Tukey butterfly with twiddle `ζ ≠ 0` and an inverse
    Gentleman-Sande butterfly with `ζ⁻¹` yields `(2·a, 2·b)` (so 7 layers + scaling by `128⁻¹`
    is the exact identity on `𝔽_3329²⁵⁶`). -/
theorem ct_gs_inverse {ζ : Fq} (hζ : ζ ≠ 0) (a b : Fq) :
    let uv := ctButterfly ζ a b
    gsButterfly ζ⁻¹ uv.1 uv.2 = (2 * a, 2 * b) := by
  simp only [ctButterfly, gsButterfly, Prod.mk.injEq]
  constructor
  · ring
  · calc (a + ζ * b - (a - ζ * b)) * ζ⁻¹
        = (2 * b) * (ζ * ζ⁻¹) := by ring
      _ = 2 * b := by rw [mul_inv_cancel₀ hζ, mul_one]

/-- **Mathlib Polynomial CRT Forward Split (`ctButterfly_poly_crt`):**
    For any `k : Nat`, twiddle `ζ ∈ 𝔽_3329`, and polynomial `P = A + X^k · B ∈ 𝔽_3329[X]`:
    - Modulo `X^k - ζ`, `P` reduces to `A + C ζ · B` (the exact coefficient-wise `ctButterfly`
      first output `aᵢ + ζ · bᵢ`).
    - Modulo `X^k + ζ`, `P` reduces to `A - C ζ · B` (the exact coefficient-wise `ctButterfly`
      second output `aᵢ - ζ · bᵢ`). -/
theorem ctButterfly_poly_crt (k : Nat) (ζ : Fq) (A B : Polynomial Fq) :
    let P : Polynomial Fq := A + X ^ k * B
    Ideal.Quotient.mk (Ideal.span ({X ^ k - C ζ} : Set (Polynomial Fq))) P =
      Ideal.Quotient.mk (Ideal.span ({X ^ k - C ζ} : Set (Polynomial Fq))) (A + C ζ * B) ∧
    Ideal.Quotient.mk (Ideal.span ({X ^ k + C ζ} : Set (Polynomial Fq))) P =
      Ideal.Quotient.mk (Ideal.span ({X ^ k + C ζ} : Set (Polynomial Fq))) (A - C ζ * B) := by
  constructor
  · rw [Ideal.Quotient.eq]
    have hdiff : A + X ^ k * B - (A + C ζ * B) = (X ^ k - C ζ) * B := by ring
    rw [hdiff]
    apply Ideal.mul_mem_right B
    apply Ideal.subset_span
    simp
  · rw [Ideal.Quotient.eq]
    have hdiff : A + X ^ k * B - (A - C ζ * B) = (X ^ k + C ζ) * B := by ring
    rw [hdiff]
    apply Ideal.mul_mem_right B
    apply Ideal.subset_span
    simp

/-- **Mathlib Polynomial CRT Inverse Reconstruction (`gsButterfly_poly_crt_inv`):**
    Given split polynomials `P₊ = A + C ζ · B` and `P₋ = A - C ζ · B` with `ζ ≠ 0`,
    applying the Gentleman-Sande butterfly with `ζ⁻¹` and dividing by `2 ∈ 𝔽_3329`
    reconstructs `A` and `B` (and hence `P = A + X^k · B`) identically in `Polynomial 𝔽_3329`. -/
theorem gsButterfly_poly_crt_inv (k : Nat) {ζ : Fq} (hζ : ζ ≠ 0) (A B : Polynomial Fq) :
    let P_pos : Polynomial Fq := A + C ζ * B
    let P_neg : Polynomial Fq := A - C ζ * B
    let A2 : Polynomial Fq := P_pos + P_neg
    let B2 : Polynomial Fq := (P_pos - P_neg) * C ζ⁻¹
    C (2 : Fq)⁻¹ * A2 + X ^ k * (C (2 : Fq)⁻¹ * B2) = A + X ^ k * B := by
  have h2 : (2 : Fq) ≠ 0 := by decide
  have h2c : C (2 : Fq)⁻¹ * C (2 : Fq) = (1 : Polynomial Fq) := by
    rw [← map_mul, inv_mul_cancel₀ h2, map_one]
  have hzc : C ζ * C ζ⁻¹ = (1 : Polynomial Fq) := by
    rw [← map_mul, mul_inv_cancel₀ hζ, map_one]
  have hA : C (2 : Fq)⁻¹ * ((A + C ζ * B) + (A - C ζ * B)) = A := by
    have h1 : (A + C ζ * B) + (A - C ζ * B) = C (2 : Fq) * A := by
      rw [map_ofNat]; ring
    rw [h1, ← mul_assoc, h2c, one_mul]
  have hB : C (2 : Fq)⁻¹ * (((A + C ζ * B) - (A - C ζ * B)) * C ζ⁻¹) = B := by
    have h1 : ((A + C ζ * B) - (A - C ζ * B)) * C ζ⁻¹ = C (2 : Fq) * (C ζ * C ζ⁻¹) * B := by
      rw [map_ofNat]; ring
    rw [h1, hzc, mul_one, ← mul_assoc, h2c, one_mul]
  dsimp only
  rw [hA, hB]

/-- **ML-KEM Ring Factorization Step in `Polynomial 𝔽_3329`:**
    At every NTT layer, `X^(2m) - C (γ²) = (X^m - C γ) * (X^m + C γ)`, and at layer 0 of
    FIPS 203 ML-KEM, `X^256 + 1 = (X^128 - C (17^64)) * (X^128 + C (17^64))`. -/
theorem mlkem_poly_split_layer (m : Nat) (γ : Fq) :
    (X ^ (2 * m) - C (γ ^ 2) : Polynomial Fq) = (X ^ m - C γ) * (X ^ m + C γ) := by
  rw [show X ^ (2 * m) = (X ^ m) ^ 2 by rw [← pow_mul, mul_comm], map_pow]
  ring

theorem mlkem_poly_split_256 :
    (X ^ 256 + 1 : Polynomial Fq) =
      (X ^ 128 - C (mlkemZeta ^ 64)) * (X ^ 128 + C (mlkemZeta ^ 64)) := by
  have hsq : (mlkemZeta ^ 64) ^ 2 = (-1 : Fq) := by
    rw [← pow_mul, show 64 * 2 = 128 from rfl]; apply mlkem_zeta_primitive.1
  have hCneg : (C (-1 : Fq) : Polynomial Fq) = -1 := by
    apply eq_neg_of_add_eq_zero_left
    rw [← map_one C, ← map_add, neg_add_cancel, map_zero]
  have h1 : (X ^ 256 + 1 : Polynomial Fq) = X ^ (2 * 128) - (-1 : Polynomial Fq) := by ring
  rw [h1, ← hCneg, ← hsq]
  apply mlkem_poly_split_layer 128 (mlkemZeta ^ 64)

/-! ### Bit-Exact Hardware Arithmetic Definitions & Bridges to `ZMod 3329` -/

/-- Exact hardware `ntt_mod_add` (from `ntt_funcs.vh`). -/
def hwModAdd (a b : BitVec 12) : BitVec 12 :=
  let sum : BitVec 13 := a.zeroExtend 13 + b.zeroExtend 13
  if 3329#13 ≤ sum then (sum - 3329#13).truncate 12 else sum.truncate 12

/-- Exact hardware `ntt_mod_sub` (from `ntt_funcs.vh`). -/
def hwModSub (a b : BitVec 12) : BitVec 12 :=
  if b ≤ a then (a.zeroExtend 13 - b.zeroExtend 13).truncate 12
  else (a.zeroExtend 13 + 3329#13 - b.zeroExtend 13).truncate 12

/-- Stage-3 Montgomery quotient `m = (t[15:0] * 3327) mod 2¹⁶` via CSD shift-add (exact match to `ntt_mod_mul_12b.v`). -/
def hwMontM (t : BitVec 24) : BitVec 16 :=
  let t16 := t.extractLsb' 0 16
  ((t16 <<< 12) - (t16 <<< 9)) - ((t16 <<< 8) + t16)

/-- Stage-4 baseline 29-bit Montgomery sum upper 13 bits `u = (t + m * 3329)[28:16]`. -/
def hwMontU (t : BitVec 24) (m : BitVec 16) : BitVec 13 :=
  let m29 : BitVec 29 := m.zeroExtend 29
  let mq  : BitVec 29 := ((m29 <<< 12) - (m29 <<< 9)) - ((m29 <<< 8) - m29)
  (t.zeroExtend 29 + mq).extractLsb' 16 13

/-- Stage-4 optimized narrow carry-only Montgomery sum `u_opt = ((13*m + m[15:8])[19:8]) + t_hi + t_nz`. -/
def hwMontUOpt (tHi : BitVec 8) (tNz : BitVec 1) (m : BitVec 16) : BitVec 13 :=
  let m20 : BitVec 20 := m.zeroExtend 20
  let m13 : BitVec 20 := ((m20 <<< 3) + (m20 <<< 2)) + (m20 + (m.extractLsb' 8 8).zeroExtend 20)
  (m13.extractLsb' 8 12).zeroExtend 13 + tHi.zeroExtend 13 + tNz.zeroExtend 13

/-- Stage-5 canonical reduction `(u >= 3329) ? u - 3329 : u` (exact match to `ntt_mod_mul_12b.v`). -/
def hwMontReduce (u : BitVec 13) : BitVec 12 :=
  let subVal : BitVec 14 := u.zeroExtend 14 - 3329#14
  if subVal.getLsbD 13 then u.truncate 12 else subVal.truncate 12

/-- Full 5-stage unsigned Montgomery multiplication `(a * b) · R⁻¹ mod 3329`. -/
def hwMontMul (a b : BitVec 12) : BitVec 12 :=
  let t : BitVec 24 := a.zeroExtend 24 * b.zeroExtend 24
  hwMontReduce (hwMontU t (hwMontM t))

/-- Exact `Nat` identity for `hwMontM`: `(hwMontM t).toNat = (t.toNat * 3327) % 65536`. -/
theorem hwMontM_toNat (t : BitVec 24) :
    (hwMontM t).toNat = (t.toNat * 3327) % 65536 := by
  unfold hwMontM
  simp only [BitVec.extractLsb', BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft,
             BitVec.toNat_ofNat, Nat.shiftRight_zero, Nat.shiftLeft_eq]
  norm_num
  omega

/-- Exact `Nat` identity for `hwMontU`: `(hwMontU t m).toNat = (t.toNat + m.toNat * 3329) / 65536`. -/
theorem hwMontU_toNat (t : BitVec 24) (m : BitVec 16) :
    (hwMontU t m).toNat = (t.toNat + m.toNat * 3329) / 65536 := by
  have ht : t.toNat < 2 ^ 24 := t.isLt
  have hm : m.toNat < 2 ^ 16 := m.isLt
  unfold hwMontU
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
             BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
             BitVec.zeroExtend, BitVec.toNat_setWidth]
  norm_num at ht hm ⊢
  omega

/-- Exact `Nat` identity for our optimized narrow carry-only Stage-4 formula `hwMontUOpt`:
    `(hwMontUOpt tHi tNz m).toNat = (m.toNat * 3329) / 65536 + tHi.toNat + tNz.toNat`. -/
theorem hwMontUOpt_toNat (tHi : BitVec 8) (tNz : BitVec 1) (m : BitVec 16) :
    (hwMontUOpt tHi tNz m).toNat = (m.toNat * 3329) / 65536 + tHi.toNat + tNz.toNat := by
  have hh : tHi.toNat < 256 := tHi.isLt
  have hz : tNz.toNat < 2 := tNz.isLt
  have hm : m.toNat < 65536 := m.isLt
  have hm13 : (m.toNat * 8 + m.toNat * 4 + (m.toNat + m.toNat / 256 % 256)) % 1048576 / 256 =
      (m.toNat * 3329) / 65536 := by
    have h1 : m.toNat / 256 % 256 = m.toNat / 256 := by omega
    rw [h1]
    have h2 : m.toNat * 8 + m.toNat * 4 + (m.toNat + m.toNat / 256) < 1048576 := by omega
    rw [Nat.mod_eq_of_lt h2]; omega
  unfold hwMontUOpt
  simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
             BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
             BitVec.zeroExtend, BitVec.toNat_setWidth]
  norm_num at hh hz hm ⊢
  rw [hm13, Nat.mod_eq_of_lt (by omega : m.toNat * 3329 / 65536 < 4096),
      Nat.mod_eq_of_lt (by omega)]

/-- **Core Number-Theoretic Identity Enabling the Cross-Stage Carry-Only Optimization:**
    For EVERY 24-bit `t` (unconditionally, even for out-of-range inputs!), when `m = hwMontM t`,
    `t + m * 3329 ≡ 0 (mod 2¹⁶)`, so the carry out of bit 15 into bit 16 is identically
    `t[15:0] ≠ 0`, and our narrow carry-only Stage 4 matches the 29-bit baseline bit-for-bit! -/
theorem hwMontUOpt_eq_hwMontU (t : BitVec 24) :
    hwMontUOpt (t.extractLsb' 16 8) (BitVec.ofBool (t.extractLsb' 0 16 != 0#16)) (hwMontM t) =
      hwMontU t (hwMontM t) := by
  have ht : t.toNat < 2 ^ 24 := t.isLt
  apply BitVec.eq_of_toNat_eq
  rw [hwMontUOpt_toNat, hwMontU_toNat]
  have hm : (hwMontM t).toNat = (t.toNat * 3327) % 65536 := hwMontM_toNat t
  have hCong : (t.toNat + (hwMontM t).toNat * 3329) % 65536 = 0 := by
    rw [hm]
    have h1 : (t.toNat + (t.toNat * 3327 % 65536) * 3329) % 65536 =
              (t.toNat + t.toNat * 3327 * 3329) % 65536 := by
      omega
    rw [h1]
    have h2 : t.toNat + t.toNat * 3327 * 3329 = t.toNat * 169 * 65536 := by omega
    rw [h2]; omega
  have hHi : (t.extractLsb' 16 8).toNat = t.toNat / 65536 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    norm_num at ht ⊢; omega
  have hLo : (t.extractLsb' 0 16).toNat = t.toNat % 65536 := by
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero]
  rw [hHi]
  by_cases h0 : t.toNat % 65536 = 0
  · have heq : t.extractLsb' 0 16 = 0#16 := by
      apply BitVec.eq_of_toNat_eq; rw [hLo, h0]; rfl
    simp only [heq, bne_self_eq_false, BitVec.ofBool_false, show (0 : BitVec 1).toNat = 0 from rfl]
    omega
  · have hne : t.extractLsb' 0 16 ≠ 0#16 := by
      intro heq; apply h0; rw [← hLo, heq]; rfl
    have hbn : (t.extractLsb' 0 16 != 0#16) = true := bne_iff_ne.mpr hne
    rw [hbn]; simp only [BitVec.ofBool_true, show (1 : BitVec 1).toNat = 1 from rfl]
    omega

/-- **Unconditional Power-On Surjectivity (`base → opt`):**
    Even for arbitrary unrelated power-on registers `(t, m)` at cycle `t = 0`, setting
    `tNz := carry(t[15:0] + (m * 3329)[15:0])` makes `hwMontUOpt` match `hwMontU` bit-for-bit. -/
theorem hwMontU_exists_opt (t : BitVec 24) (m : BitVec 16) :
    ∃ (tHi : BitVec 8) (tNz : BitVec 1), hwMontUOpt tHi tNz m = hwMontU t m := by
  have ht : t.toNat < 2 ^ 24 := t.isLt
  have hm : m.toNat < 65536 := m.isLt
  let tHi : BitVec 8 := t.extractLsb' 16 8
  let tNz : BitVec 1 := BitVec.ofBool (decide (65536 ≤ t.toNat % 65536 + (m.toNat * 3329) % 65536))
  refine ⟨tHi, tNz, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [hwMontUOpt_toNat, hwMontU_toNat]
  have hHi : tHi.toNat = t.toNat / 65536 := by
    simp only [tHi, BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    norm_num at ht ⊢; omega
  rw [hHi]
  by_cases hc : 65536 ≤ t.toNat % 65536 + (m.toNat * 3329) % 65536
  · simp only [tNz, hc, decide_true, BitVec.ofBool_true, show (1 : BitVec 1).toNat = 1 from rfl]; omega
  · simp only [tNz, hc, decide_false, BitVec.ofBool_false, show (0 : BitVec 1).toNat = 0 from rfl]; omega

/-- **Unconditional Power-On Surjectivity (`opt → base`):**
    Conversely, for ANY arbitrary power-on `(tHi, tNz, m)` of the optimized multiplier, there exist
    power-on `(t, m')` of the baseline multiplier producing the exact same `hwMontU`. -/
theorem hwMontUOpt_exists_base (tHi : BitVec 8) (tNz : BitVec 1) (m : BitVec 16) :
    ∃ (t : BitVec 24) (m' : BitVec 16), hwMontU t m' = hwMontUOpt tHi tNz m := by
  have hh : tHi.toNat < 256 := tHi.isLt
  have hm : m.toNat < 65536 := m.isLt
  by_cases hz : tNz = 0#1
  · subst hz
    refine ⟨BitVec.ofNat 24 (tHi.toNat * 65536), m, ?_⟩
    apply BitVec.eq_of_toNat_eq
    rw [hwMontU_toNat, hwMontUOpt_toNat]
    simp only [BitVec.toNat_ofNat]
    norm_num at hh hm ⊢; omega
  · have hz1 : tNz = 1#1 := by
      have := tNz.isLt; apply BitVec.eq_of_toNat_eq
      have hne : tNz.toNat ≠ 0 := by intro h0; apply hz; apply BitVec.eq_of_toNat_eq; simp [h0]
      simp; omega
    subst hz1
    by_cases hm0 : m.toNat * 3329 % 65536 = 0
    · by_cases hhi255 : tHi.toNat < 255
      · refine ⟨BitVec.ofNat 24 ((tHi.toNat + 1) * 65536), m, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [hwMontU_toNat, hwMontUOpt_toNat]
        simp only [BitVec.toNat_ofNat]
        norm_num at hh hm hhi255 ⊢; omega
      · have hhiEq : tHi.toNat = 255 := by omega
        -- Since gcd(3329, 65536) = 1, m * 3329 % 65536 = 0 forces m = 0, so u_opt = 256.
        have hmZero : m.toNat = 0 := by omega
        refine ⟨BitVec.ofNat 24 (255 * 65536), 20#16, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [hwMontU_toNat, hwMontUOpt_toNat, hmZero, hhiEq]
        decide
    · refine ⟨BitVec.ofNat 24 (tHi.toNat * 65536 + 65535), m, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [hwMontU_toNat, hwMontUOpt_toNat]
      simp only [BitVec.toNat_ofNat]
      norm_num at hh hm ⊢; omega

/-- Hardware `ntt_mod_add` returns the unique canonical representative of `a + b` in `𝔽_3329`. -/
theorem hwModAdd_spec (a b : BitVec 12) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (hwModAdd a b).toNat < 3329 ∧ bvToFq (hwModAdd a b) = bvToFq a + bvToFq b := by
  have hNat : (hwModAdd a b).toNat = (a.toNat + b.toNat) % 3329 := by
    unfold hwModAdd; dsimp only
    have hsum : (a.zeroExtend 13 + b.zeroExtend 13).toNat = a.toNat + b.toNat := by
      simp only [BitVec.toNat_add, BitVec.zeroExtend, BitVec.toNat_setWidth]; omega
    have hle : (3329#13 ≤ a.zeroExtend 13 + b.zeroExtend 13) ↔ 3329 ≤ a.toNat + b.toNat := by
      rw [BitVec.le_def, hsum]; simp
    split_ifs with h
    · have hge := hle.mp h
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub, hsum, BitVec.toNat_ofNat]
      omega
    · have hlt : a.toNat + b.toNat < 3329 := by
        by_contra hc; apply h; apply hle.mpr; omega
      simp only [BitVec.truncate, BitVec.toNat_setWidth, hsum]
      omega
  refine ⟨by omega, ?_⟩
  simp only [bvToFq, hNat, ZMod.natCast_mod, Nat.cast_add]

/-- Hardware `ntt_mod_sub` returns the unique canonical representative of `a - b` in `𝔽_3329`. -/
theorem hwModSub_spec (a b : BitVec 12) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (hwModSub a b).toNat < 3329 ∧ bvToFq (hwModSub a b) = bvToFq a - bvToFq b := by
  have hle : (b ≤ a) ↔ b.toNat ≤ a.toNat := BitVec.le_def
  unfold hwModSub
  split_ifs with h
  · have hge := hle.mp h
    have hNat : ((a.zeroExtend 13 - b.zeroExtend 13).truncate 12).toNat = a.toNat - b.toNat := by
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub]
      omega
    refine ⟨by omega, ?_⟩
    simp only [bvToFq, hNat, Nat.cast_sub hge]
  · have hlt : a.toNat < b.toNat := by by_contra hc; apply h; apply hle.mpr; omega
    have hNat : ((a.zeroExtend 13 + 3329#13 - b.zeroExtend 13).truncate 12).toNat =
        a.toNat + 3329 - b.toNat := by
      simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_sub,
                 BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    refine ⟨by omega, ?_⟩
    simp only [bvToFq, hNat]
    have hsub : ((a.toNat + 3329 - b.toNat : Nat) : Fq) = (a.toNat : Fq) + ((3329 : Nat) : Fq) - (b.toNat : Fq) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
    rw [hsub, show ((3329 : Nat) : Fq) = 0 by decide, add_zero]

/-- **Hardware Montgomery Multiplication Matches `𝔽_3329` Multiplication (`hwMontMul_spec`):**
    For all canonical inputs `a, b < 3329`, `hwMontMul a b` is canonical (`< 3329`) and equals
    `(a : Fq) * (b : Fq) * montR⁻¹` in the Mathlib field `ZMod 3329`. -/
theorem hwMontMul_spec (a b : BitVec 12) (ha : a.toNat < 3329) (hb : b.toNat < 3329) :
    (hwMontMul a b).toNat < 3329 ∧ bvToFq (hwMontMul a b) = bvToFq a * bvToFq b * montR⁻¹ := by
  let t : BitVec 24 := a.zeroExtend 24 * b.zeroExtend 24
  have ht : t.toNat = a.toNat * b.toNat := by
    simp only [t, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth]
    have h1 : a.toNat < 2 ^ 24 := by omega
    have h2 : b.toNat < 2 ^ 24 := by omega
    have h3 : a.toNat * b.toNat < 3329 * 3329 := Nat.mul_lt_mul'' ha hb
    rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt (by omega)]
  have htLt : t.toNat < 3329 * 3329 := by rw [ht]; apply Nat.mul_lt_mul'' ha hb
  let m : BitVec 16 := hwMontM t
  have hmNat : m.toNat = (t.toNat * 3327) % 65536 := hwMontM_toNat t
  have hmLt : m.toNat < 65536 := m.isLt
  have hCong : (t.toNat + m.toNat * 3329) % 65536 = 0 := by
    rw [hmNat]
    have h1 : (t.toNat + (t.toNat * 3327 % 65536) * 3329) % 65536 =
              (t.toNat + t.toNat * 3327 * 3329) % 65536 := by omega
    rw [h1, show t.toNat + t.toNat * 3327 * 3329 = t.toNat * 169 * 65536 by omega]; omega
  let u : BitVec 13 := hwMontU t m
  have huNat : u.toNat = (t.toNat + m.toNat * 3329) / 65536 := hwMontU_toNat t m
  have huBound : u.toNat < 2 * 3329 := by omega
  have huMul : u.toNat * 65536 = t.toNat + m.toNat * 3329 := by omega
  have hRed : (hwMontReduce u).toNat = if u.toNat < 3329 then u.toNat else u.toNat - 3329 := by
    unfold hwMontReduce; dsimp only
    have hSub : (u.zeroExtend 14 - 3329#14).toNat =
        if u.toNat < 3329 then u.toNat + 16384 - 3329 else u.toNat - 3329 := by
      simp only [BitVec.toNat_sub, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      split_ifs <;> omega
    have hMsb : (u.zeroExtend 14 - 3329#14).getLsbD 13 = decide (u.toNat < 3329) := by
      rw [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq, hSub]
      by_cases hlt : u.toNat < 3329
      · simp only [hlt, ↓reduceIte, decide_true]
        have hdiv : (u.toNat + 16384 - 3329) / 2 ^ 13 = 1 := by norm_num; omega
        rw [hdiv]; rfl
      · simp only [hlt, ↓reduceIte, decide_false]
        have hdiv : (u.toNat - 3329) / 2 ^ 13 = 0 := by norm_num; omega
        rw [hdiv]; rfl
    rw [hMsb]
    by_cases hlt : u.toNat < 3329
    · simp only [hlt, decide_true, ↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth]; omega
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte, BitVec.truncate, BitVec.toNat_setWidth, hSub]; omega
  have hCan : (hwMontMul a b).toNat < 3329 := by
    change (hwMontReduce u).toNat < 3329; rw [hRed]; split_ifs <;> omega
  refine ⟨hCan, ?_⟩
  have hRedFq : (bvToFq (hwMontMul a b)) = (u.toNat : Fq) := by
    change ((hwMontReduce u).toNat : Fq) = (u.toNat : Fq)
    rw [hRed]
    split_ifs with hlt
    · rfl
    · rw [Nat.cast_sub (by omega), show ((3329 : Nat) : Fq) = 0 by decide, sub_zero]
  rw [hRedFq]
  have hFqEq : (u.toNat : Fq) * montR = bvToFq a * bvToFq b := by
    have hCast : ((u.toNat * 65536 : Nat) : Fq) = ((t.toNat + m.toNat * 3329 : Nat) : Fq) :=
      congrArg (Nat.cast : Nat → Fq) huMul
    simp only [Nat.cast_mul, Nat.cast_add, ht, show ((3329 : Nat) : Fq) = 0 by decide,
               mul_zero, add_zero] at hCast
    simpa [montR, bvToFq] using hCast
  calc (u.toNat : Fq) = ((u.toNat : Fq) * montR) * montR⁻¹ := by
          rw [mul_assoc, mlkem_mont_R_inv.2, mlkem_mont_R_inv.1, mul_one]
    _ = bvToFq a * bvToFq b * montR⁻¹ := by rw [hFqEq]

/-! ### Mathlib `ZMod 3329` Corollary for Benchmark 1 (`KyberButterflyExample`) -/

/-- The earlier Barrett-based Cooley-Tukey benchmark (`kyber_butterfly_opt`) also computes the
    exact Mathlib `ctButterfly` in `𝔽_3329 = ZMod 3329` (both canonical `< 3329` and field-equal). -/
theorem kyber_benchmark_opt_zmod (env : NetEnv) (hv : kyber_butterfly_opt.valid env) (t : Nat)
    (ha : (kyber_butterfly_opt.portSig env "a" 12 t).toNat < 3329)
    (hb : (kyber_butterfly_opt.portSig env "b" 12 t).toNat < 3329)
    (hw : (kyber_butterfly_opt.portSig env "w" 12 t).toNat < 3329) :
    (kyber_butterfly_opt.portSig env "out_u" 12 (t + 2)).toNat < 3329 ∧
    (kyber_butterfly_opt.portSig env "out_v" 12 (t + 2)).toNat < 3329 ∧
    (bvToFq (kyber_butterfly_opt.portSig env "out_u" 12 (t + 2)),
     bvToFq (kyber_butterfly_opt.portSig env "out_v" 12 (t + 2))) =
      ctButterfly (bvToFq (kyber_butterfly_opt.portSig env "w" 12 t))
                  (bvToFq (kyber_butterfly_opt.portSig env "a" 12 t))
                  (bvToFq (kyber_butterfly_opt.portSig env "b" 12 t)) := by
  obtain ⟨hu, hv'⟩ := kyber_opt_cooley_tukey env hv t ha hb hw
  refine ⟨by omega, by omega, ?_⟩
  simp only [ctButterfly, Prod.mk.injEq, bvToFq, hu, hv', ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, true_and]
  have hlt : (kyber_butterfly_opt.portSig env "w" 12 t).toNat *
      (kyber_butterfly_opt.portSig env "b" 12 t).toNat % 3329 < 3329 := Nat.mod_lt _ (by omega)
  rw [Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_mod, Nat.cast_mul,
      show ((3329 : Nat) : Fq) = 0 by decide, add_zero]

/-! ## Part 3: Reusable Bit-List & Cell-Agreement Helpers + Upstream Functional Proofs -/

/-- Decidable check that every `.net nid` in `bs` satisfies `p nid = true` (and no `.x`/`.z`). -/
def bitsAll (bs : List Bit) (p : Nat → Bool) : Bool :=
  bs.all fun | .zero | .one => true | .net nid => p nid | .x | .z => false

/-- Decidable check that every `.net nid` touched by cell `c` satisfies `p nid = true`. -/
def cellAllBits (c : Cell) (p : Nat → Bool) : Bool :=
  match c.spec with
  | .unary _ _ _ _ a y => bitsAll a p && bitsAll y p
  | .binary _ _ _ _ _ _ a b y => bitsAll a p && bitsAll b p && bitsAll y p
  | .mux _ a b s y | .pmux _ _ a b s y => bitsAll a p && bitsAll b p && bitsAll s p && bitsAll y p
  | .lut _ _ a y => bitsAll a p && bitsAll y p
  | .ff _ d q => bitsAll d p && bitsAll q p
  | .dff _ _ clk d q => bitsAll clk p && bitsAll d p && bitsAll q p
  | .dffe _ _ _ clk d en q => bitsAll clk p && bitsAll d p && bitsAll en p && bitsAll q p
  | .sdff _ _ _ _ clk d srst q => bitsAll clk p && bitsAll d p && bitsAll srst p && bitsAll q p
  | .sdffe _ _ _ _ _ clk d en srst q | .sdffce _ _ _ _ _ clk d en srst q =>
    bitsAll clk p && bitsAll d p && bitsAll en p && bitsAll srst p && bitsAll q p
  | .mem _ _ _ _ _ _ _ => false
  | .unknown _ => true

private theorem evalBit_of_agree {e₁ e₂ : NetEnv} {p : Nat → Bool}
    (h : ∀ t nid, p nid = true → e₁ t nid = e₂ t nid)
    {b : Bit} (hb : (match b with | .zero | .one => true | .net nid => p nid | .x | .z => false) = true)
    (t : Nat) :
    evalBit e₁ t b = evalBit e₂ t b := by
  cases b with
  | zero | one => rfl
  | x | z => cases hb
  | net nid => apply h t nid hb

private theorem evalBitsNat_of_agree {e₁ e₂ : NetEnv} {p : Nat → Bool}
    (h : ∀ t nid, p nid = true → e₁ t nid = e₂ t nid)
    {bs : List Bit} (hbs : bitsAll bs p = true) (t : Nat) :
    evalBitsNat e₁ t bs = evalBitsNat e₂ t bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [bitsAll, List.all_cons, Bool.and_eq_true] at hbs
    simp only [evalBitsNat, evalBit_of_agree h hbs.1 t, ih hbs.2]

private theorem evalBitsW_of_agree {e₁ e₂ : NetEnv} {p : Nat → Bool}
    (h : ∀ t nid, p nid = true → e₁ t nid = e₂ t nid)
    {w : Nat} {bs : List Bit} (hbs : bitsAll bs p = true) (t : Nat) :
    evalBitsW e₁ t w bs = evalBitsW e₂ t w bs := by
  simp only [evalBitsW, evalBitsNat_of_agree h hbs t]

private theorem cellValid_of_agree {e₁ e₂ : NetEnv} {p : Nat → Bool}
    (h : ∀ t nid, p nid = true → e₁ t nid = e₂ t nid)
    {c : Cell} (hc : cellAllBits c p = true) :
    cellValid e₁ c ↔ cellValid e₂ c := by
  rcases c with ⟨name, spec⟩
  cases spec <;> simp only [cellAllBits, Bool.and_eq_true] at hc <;>
    simp only [cellValid]
  · simp only [evalBitsW_of_agree h hc.1, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1, evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.1, evalBitsW_of_agree h hc.1.1.2,
               evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.1, evalBitsW_of_agree h hc.1.1.2,
               evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.2, evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.2, evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.1.2, evalBitsW_of_agree h hc.1.1.2,
               evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · simp only [evalBitsW_of_agree h hc.1.1.1.2, evalBitsW_of_agree h hc.1.1.2,
               evalBitsW_of_agree h hc.1.2, evalBitsW_of_agree h hc.2]
  · cases hc

/-- Helper: zero-extending `evalBitsW` from `bs.length = w₁` to any wider width `w₂ ≥ w₁`. -/
private theorem evalBitsW_zeroExtend (env : NetEnv) (t w₁ w₂ : Nat) (bs : List Bit)
    (hlen : bs.length = w₁) (_hle : w₁ ≤ w₂) :
    evalBitsW env t w₂ bs = (evalBitsW env t w₁ bs).zeroExtend w₂ := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.zeroExtend, BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  by_cases h1 : i < w₁ <;> simp [hi, h1, hlen]

/-- Helper: evaluating `bs.drop lo` (taking `w'` bits) equals `extractLsb' lo w'` of `bs`. -/
private theorem evalBitsW_drop_take (env : NetEnv) (t w lo w' : Nat) (bs : List Bit)
    (hlen : bs.length = w) (hbound : lo + w' ≤ w) :
    evalBitsW env t w' ((bs.drop lo).take w') = (evalBitsW env t w bs).extractLsb' lo w' := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, evalBitsW_getLsbD]
  have h1 : i < ((bs.drop lo).take w').length := by simp [hlen]; omega
  have h2 : lo + i < bs.length := by omega
  simp only [hi, decide_true, Bool.true_and, show decide (lo + i < w) = true by simp; omega,
             h1, h2, ↓reduceDIte, List.getElem_take, List.getElem_drop]

/-- Helper: evaluating `bs.take w'` equals `truncate w'` of `bs`. -/
private theorem evalBitsW_take (env : NetEnv) (t w w' : Nat) (bs : List Bit)
    (hbound : w' ≤ w) :
    evalBitsW env t w' (bs.take w') = (evalBitsW env t w bs).truncate w' := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.truncate, BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and, show decide (i < w) = true by simp; omega]
  by_cases hlen : i < bs.length
  · simp [hi, hlen]
  · simp [hi, hlen]

/-- Helper: evaluating a single bit `bs[k]?` as a 1-bit signal equals `BitVec.ofBool (v.getLsbD k)`. -/
private theorem evalBitsW_single_bit (env : NetEnv) (t w k : Nat) (bs : List Bit)
    (b : Bit) (hb : bs[k]? = some b) (hk : k < w) :
    evalBitsW env t 1 [b] = BitVec.ofBool ((evalBitsW env t w bs).getLsbD k) := by
  have hklen : k < bs.length := by
    by_contra h
    rw [List.getElem?_eq_none (by omega)] at hb; cases hb
  have hbk : bs[k] = b := by
    rw [List.getElem?_eq_getElem hklen] at hb; cases hb; rfl
  rw [evalBitsW_singleton, evalBitsW_getLsbD]
  simp [hk, hklen, hbk]

/-- Helper: concatenating two bit lists `lo` (length `wLo`) and `hi` (length `wHi`). -/
private theorem evalBitsW_append_split (env : NetEnv) (t wLo wHi : Nat)
    (lo hi : List Bit) (hlo : lo.length = wLo) :
    (evalBitsW env t (wLo + wHi) (lo ++ hi)).extractLsb' 0 wLo = evalBitsW env t wLo lo ∧
    (evalBitsW env t (wLo + wHi) (lo ++ hi)).extractLsb' wLo wHi = evalBitsW env t wHi hi := by
  constructor
  · apply BitVec.eq_of_getElem_eq; intro i h
    rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h,
        BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, evalBitsW_getLsbD]
    have h1 : i < (lo ++ hi).length := by simp [hlo]; omega
    have h2 : i < lo.length := by omega
    simp only [h, decide_true, Bool.true_and, Nat.zero_add,
               show decide (i < wLo + wHi) = true by simp; omega,
               h1, h2, ↓reduceDIte, List.getElem_append_left h2]
  · apply BitVec.eq_of_getElem_eq; intro i h
    rw [← BitVec.getLsbD_eq_getElem h, ← BitVec.getLsbD_eq_getElem h,
        BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, evalBitsW_getLsbD]
    simp only [h, decide_true, Bool.true_and, show decide (wLo + i < wLo + wHi) = true by simp; omega]
    by_cases hhi : i < hi.length
    · have h1 : wLo + i < (lo ++ hi).length := by simp [hlo]; omega
      simp only [h1, hhi, ↓reduceDIte, List.getElem_append_right (by omega : lo.length ≤ wLo + i),
                 hlo, Nat.add_sub_cancel_left]
    · have h1 : ¬ (wLo + i < (lo ++ hi).length) := by simp [hlo]; omega
      simp only [h1, hhi, ↓reduceDIte]

/-- Helper: `BitVec.ofNat w (constBitsToNat (constBits w n)) = BitVec.ofNat w n`. -/
def constBits (w n : Nat) : List Bit :=
  (List.range w).map fun i => if n.testBit i then .one else .zero

private theorem evalBitsW_const_3329_13 (env : NetEnv) (t : Nat) :
    evalBitsW env t 13 [.one, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .one, .zero, .one, .one, .zero] =
      3329#13 := by
  rw [evalBitsW_of_const env t 13 _ rfl]; rfl

private theorem evalBitsW_const_3329_14 (env : NetEnv) (t : Nat) :
    evalBitsW env t 14 [.one, .zero, .zero, .zero, .zero, .zero, .zero, .zero, .one, .zero, .one, .one, .zero, .zero] =
      3329#14 := by
  rw [evalBitsW_of_const env t 14 _ rfl]; rfl

/-- Helper: `evalMux a b (BitVec.ofBool c) = if c then b else a`. -/
private theorem evalMux_ofBool {w : Nat} (a b : BitVec w) (c : Bool) :
    evalMux a b (BitVec.ofBool c) = if c then b else a := by
  cases c <;> rfl

/-- Helper: `evalGe false false 1 a b = BitVec.ofBool (b ≤ a)`. -/
private theorem evalGe_unsigned {w : Nat} (a b : BitVec w) :
    evalGe false false 1 a b = BitVec.ofBool (b ≤ a) := by
  simp [evalGe, evalLe, rtlilExt, BitVec.ule, BitVec.le_def]

/-- Helper: `evalBitsW` of a 2-bit list `[b0, b1]` passed to `$reduce_or`. -/
private theorem evalReduceOr_pair (env : NetEnv) (t : Nat) (b0 b1 : Bit) :
    evalReduceOr 1 (evalBitsW env t 2 [b0, b1]) =
      BitVec.ofBool (evalBit env t b0 || evalBit env t b1) := by
  simp only [evalReduceOr, evalBitsW, evalBitsNat, BitVec.zeroExtend, BitVec.setWidth_eq]
  cases evalBit env t b0 <;> cases evalBit env t b1 <;> rfl

/-- Select list elements matching a Boolean mask (preserves relative order, zero searching). -/
def filterMask {α : Type _} : List Bool → List α → List α
  | [], _ | _, [] => []
  | true :: ms, x :: xs => x :: filterMask ms xs
  | false :: ms, _ :: xs => filterMask ms xs

/-- Build a length-`n` Boolean mask that is `false` at `excl` indices and `true` elsewhere. -/
def maskExcept (n : Nat) (excl : List Nat) : List Bool :=
  (List.range n).map fun i => !excl.contains i

private theorem mem_of_mem_filterMask {α : Type _} :
    ∀ (mask : List Bool) (xs : List α) {x : α}, x ∈ filterMask mask xs → x ∈ xs
  | [], _, _, h => by simp [filterMask] at h
  | _ :: _, [], _, h => by simp [filterMask] at h
  | true :: ms, y :: ys, x, h => by
    simp only [filterMask, List.mem_cons] at h ⊢
    rcases h with rfl | h'
    · left; rfl
    · right; apply mem_of_mem_filterMask ms ys h'
  | false :: ms, _ :: ys, x, h => by
    right; apply mem_of_mem_filterMask ms ys h

private theorem mem_filterMask_or {α : Type _} (mask : List Bool) (xs : List α)
    (hlen : mask.length = xs.length) {x : α} (hx : x ∈ xs) :
    x ∈ filterMask mask xs ∨ x ∈ filterMask (mask.map (!·)) xs := by
  induction mask generalizing xs with
  | nil => cases xs with | nil => cases hx | cons _ _ => simp at hlen
  | cons b ms ih =>
    cases xs with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases List.mem_cons.mp hx with
      | inl heq => subst heq; cases b <;> simp [filterMask]
      | inr hmem =>
        rcases ih ys hlen hmem with h1 | h2
        · left; cases b <;> simp [filterMask, h1]
        · right; cases b <;> simp [filterMask, h2]

/-- O(N) zero-string-search cell partitioning via index masks: every cell of `m₁` is either
    a shared cell in `m₂` whose bits satisfy `p`, or one of the explicitly indexed `special` cells. -/
private theorem cell_mem_mask_partition {m₁ m₂ : YosysModule} {p : Nat → Bool}
    (mask₁ mask₂ : List Bool) (special : List Cell)
    (hlen : mask₁.length = m₁.cells.length)
    (hShared : filterMask mask₁ m₁.cells = filterMask mask₂ m₂.cells)
    (hBits : (filterMask mask₁ m₁.cells).all (fun c => cellAllBits c p) = true)
    (hSpec : filterMask (mask₁.map (!·)) m₁.cells = special)
    {c : Cell} (hc : c ∈ m₁.cells) :
    (cellAllBits c p = true ∧ c ∈ m₂.cells) ∨ c ∈ special := by
  rcases mem_filterMask_or mask₁ m₁.cells hlen hc with hIn | hOut
  · left
    refine ⟨List.all_eq_true.mp hBits c hIn, ?_⟩
    rw [hShared] at hIn
    apply mem_of_mem_filterMask mask₂ m₂.cells hIn
  · right; rw [← hSpec]; apply hOut

/-- Helper: prove `List.Forall₂` port-signal agreement for two modules with identical `ports`. -/
private theorem forall2_port_agree {ps : List Port} {e₁ e₂ : NetEnv} {p : Nat → Bool}
    (hAgr : ∀ t nid, p nid = true → e₁ t nid = e₂ t nid)
    (hBits : ps.all (fun q => bitsAll q.bits p) = true) :
    List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW e₁ t p₁.bits.length p₁.bits =
                                    evalBitsW e₂ t p₁.bits.length p₂.bits) ps ps := by
  induction ps with
  | nil => constructor
  | cons q qs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hBits
    constructor
    · intro t; apply evalBitsW_of_agree hAgr hBits.1 t
    · apply ih hBits.2

private theorem portMap_sig_eq_of_portRel
    (pm : PortMap String (RelIO NetEnv)) (name : String) (w : Nat) (bs : List Bit)
    (e₁ e₂ : NetEnv) (hlen : bs.length = w)
    (hget : pm.getIO (↑name) =
      ⟨BVSignal bs.length, fun env tok env' => env' = env ∧ tok = fun t => evalBits env t bs⟩)
    (hRel : ∀ (p : InternalPort String) (v : Σ T : Type, T),
              (∃ h : (pm.getIO p).1 = v.1, (pm.getIO p).2 e₁ (h.mpr v.2) e₁) →
              (∃ h : (pm.getIO p).1 = v.1, (pm.getIO p).2 e₂ (h.mpr v.2) e₂)) :
    (fun t => evalBitsW e₂ t w bs) = (fun t => evalBitsW e₁ t w bs) := by
  subst hlen
  have hp1 : ∃ h : (pm.getIO (↑name)).1 = BVSignal bs.length,
      (pm.getIO (↑name)).2 e₁ (h.mpr (fun t => evalBits e₁ t bs)) e₁ := by
    rw [hget]; refine ⟨rfl, rfl, rfl⟩
  have hp2 := hRel (↑name) (⟨BVSignal bs.length, fun t => evalBits e₁ t bs⟩ : Σ T : Type, T) hp1
  rw [hget] at hp2
  obtain ⟨_, _, hEq⟩ := hp2
  funext t
  simpa [evalBitsW_length] using (congrFun hEq t).symm

private theorem portIn_portSig_eq (m₁ m₂ : YosysModule) (e₁ e₂ : NetEnv)
    (name : String) (w : Nat)
    (hPorts : m₁.ports = m₂.ports)
    (hlen : (m₁.portBits name).length = w)
    (hget : m₁.toStreamModule.inputs.getIO (↑name) =
      ⟨BVSignal (m₁.portBits name).length,
        fun env tok env' => env' = env ∧ tok = fun t => evalBits env t (m₁.portBits name)⟩)
    (hIn : ∀ p v, portIn m₁.toStreamModule e₁ p v → portIn m₂.toStreamModule e₂ p v) :
    m₂.portSig e₂ name w = m₁.portSig e₁ name w := by
  have hBits : m₂.portBits name = m₁.portBits name := by simp [YosysModule.portBits, hPorts]
  have hInp : m₂.toStreamModule.inputs = m₁.toStreamModule.inputs := by
    simp [YosysModule.toStreamModule, YosysModule.inputPorts, hPorts]
  change (fun t => evalBitsW e₂ t w (m₂.portBits name)) = (fun t => evalBitsW e₁ t w (m₁.portBits name))
  rw [hBits]
  apply portMap_sig_eq_of_portRel m₁.toStreamModule.inputs name w (m₁.portBits name) e₁ e₂ hlen hget
  intro p v hp
  have := hIn p v hp
  unfold portIn at this
  rw [hInp] at this
  apply this

private theorem portOut_portSig_eq (m₁ m₂ : YosysModule) (e₁ e₂ : NetEnv)
    (name : String) (w : Nat)
    (hPorts : m₁.ports = m₂.ports)
    (hlen : (m₁.portBits name).length = w)
    (hget : m₁.toStreamModule.outputs.getIO (↑name) =
      ⟨BVSignal (m₁.portBits name).length,
        fun env tok env' => env' = env ∧ tok = fun t => evalBits env t (m₁.portBits name)⟩)
    (hOut : ∀ p v, portOut m₁.toStreamModule e₁ p v → portOut m₂.toStreamModule e₂ p v) :
    m₂.portSig e₂ name w = m₁.portSig e₁ name w := by
  have hBits : m₂.portBits name = m₁.portBits name := by simp [YosysModule.portBits, hPorts]
  have hOutp : m₂.toStreamModule.outputs = m₁.toStreamModule.outputs := by
    simp [YosysModule.toStreamModule, YosysModule.outputPorts, hPorts]
  change (fun t => evalBitsW e₂ t w (m₂.portBits name)) = (fun t => evalBitsW e₁ t w (m₁.portBits name))
  rw [hBits]
  apply portMap_sig_eq_of_portRel m₁.toStreamModule.outputs name w (m₁.portBits name) e₁ e₂ hlen hget
  intro p v hp
  have := hOut p v hp
  unfold portOut at this
  rw [hOutp] at this
  apply this

/-- Reusable helper for upstream CSD Stage-3 `m_comb = hwMontM t_reg`. -/
private theorem montBase_mComb_eq (env : NetEnv) (t : Nat)
    (tReg t16 p1m p2m mComb : List Bit)
    (hT16 : t16 = tReg.take 16) (hLenT : tReg.length = 24)
    (hSub5 : evalBitsW env t 16 p1m = evalBitsW env t 16 (shlBits 16 t16 12) - evalBitsW env t 16 (shlBits 16 t16 9))
    (hAdd7 : evalBitsW env t 16 p2m = evalBitsW env t 16 (shlBits 16 t16 8) + evalBitsW env t 16 t16)
    (hSub8 : evalBitsW env t 16 mComb = evalBitsW env t 16 p1m - evalBitsW env t 16 p2m) :
    evalBitsW env t 16 mComb = hwMontM (evalBitsW env t 24 tReg) := by
  have ht16 : evalBitsW env t 16 t16 = (evalBitsW env t 24 tReg).extractLsb' 0 16 := by
    rw [hT16]; simpa using evalBitsW_drop_take env t 24 0 16 tReg hLenT (by omega)
  rw [hSub8, hSub5, hAdd7,
      evalBitsW_shlBits env t 16 t16 12,
      evalBitsW_shlBits env t 16 t16 9,
      evalBitsW_shlBits env t 16 t16 8, ht16]
  rfl

/-- Reusable helper for upstream CSD Stage-4 `u_comb (t+1) = hwMontU (t_reg_d1 t) (m_reg t)`. -/
private theorem montBase_uComb_eq (env : NetEnv) (t : Nat)
    (tRegD1 mReg p1mq p2mq mqComb tPlusComb tPlusReg tPlusLo uComb : List Bit)
    (hSplit : tPlusReg = tPlusLo ++ uComb) (hLenLo : tPlusLo.length = 16)
    (hLenM : mReg.length = 16) (hLenTD : tRegD1.length = 24)
    (hDff : evalBitsW env (t + 1) 29 tPlusReg = evalBitsW env t 29 tPlusComb)
    (hSub12 : evalBitsW env t 29 p1mq = evalBitsW env t 29 (shlBits 29 mReg 12) - evalBitsW env t 29 (shlBits 29 mReg 9))
    (hSub14 : evalBitsW env t 29 p2mq = evalBitsW env t 29 (shlBits 29 mReg 8) - evalBitsW env t 29 (shlBits 29 mReg 0))
    (hSub15 : evalBitsW env t 29 mqComb = evalBitsW env t 29 p1mq - evalBitsW env t 29 p2mq)
    (hAdd16 : evalBitsW env t 29 tPlusComb = evalBitsW env t 29 (shlBits 29 tRegD1 0) + evalBitsW env t 29 mqComb) :
    evalBitsW env (t + 1) 13 uComb = hwMontU (evalBitsW env t 24 tRegD1) (evalBitsW env t 16 mReg) := by
  have hSp := (evalBitsW_append_split env (t + 1) 16 13 tPlusLo uComb hLenLo).2
  rw [← hSp, show evalBitsW env (t + 1) (16 + 13) (tPlusLo ++ uComb) = evalBitsW env (t + 1) 29 tPlusReg by rw [hSplit]]
  rw [hDff, hAdd16, hSub15, hSub12, hSub14,
      evalBitsW_shlBits env t 29 mReg 12,
      evalBitsW_shlBits env t 29 mReg 9,
      evalBitsW_shlBits env t 29 mReg 8,
      evalBitsW_shlBits env t 29 mReg 0,
      evalBitsW_shlBits env t 29 tRegD1 0,
      evalBitsW_zeroExtend env t 16 29 mReg hLenM (by omega),
      evalBitsW_zeroExtend env t 24 29 tRegD1 hLenTD (by omega)]
  simp only [BitVec.shiftLeft_zero]
  rfl

/-- Reusable helper for upstream Stage-5 `reduced_comb = hwMontReduce u_comb`. -/
private theorem montBase_red_eq (env : NetEnv) (t : Nat)
    (uComb subVal redComb : List Bit) (signBit : Bit)
    (hLenU : uComb.length = 13) (hSign : subVal[13]? = some signBit)
    (hSub18 : evalBitsW env t 14 subVal = evalBitsW env t 14 (shlBits 14 uComb 0) - evalBitsW env t 14 (constBits 14 3329))
    (hMux19 : evalBitsW env t 12 redComb =
      evalMux (evalBitsW env t 12 (subVal.take 12)) (evalBitsW env t 12 (uComb.take 12)) (evalBitsW env t 1 [signBit])) :
    evalBitsW env t 12 redComb = hwMontReduce (evalBitsW env t 13 uComb) := by
  have hsub : evalBitsW env t 14 subVal = (evalBitsW env t 13 uComb).zeroExtend 14 - 3329#14 := by
    rw [hSub18, evalBitsW_shlBits env t 14 uComb 0, evalBitsW_zeroExtend env t 13 14 uComb hLenU (by omega),
        evalBitsW_of_const env t 14 (constBits 14 3329) rfl]
    simp only [BitVec.shiftLeft_zero]; rfl
  rw [hMux19, evalBitsW_single_bit env t 14 13 subVal signBit hSign (by omega),
      evalBitsW_take env t 14 12 subVal (by omega),
      evalBitsW_take env t 13 12 uComb (by omega),
      hsub, evalMux_ofBool]
  rfl

/-- Active-low `$sdff` with `rst_n = 1` captures `d` cleanly (direct cell match, zero `sdffSpec` unification). -/
private theorem sdff_no_reset {env : NetEnv} {name : String} {w srstVal : Nat} {clkPol : Bool}
    {clk d srst q : List Bit}
    (hCell : cellValid env ⟨name, .sdff w clkPol false srstVal clk d srst q⟩)
    (t : Nat) (hRst : evalBitsW env t 1 srst = 1#1) :
    evalBitsW env (t + 1) w q = evalBitsW env t w d := by
  have h := hCell t
  rw [h, hRst]; rfl

/-- Active-low reset, active-high enable `$sdffe` with `rst_n = 1, en = 1` captures `d` cleanly. -/
private theorem sdffe_en_no_reset {env : NetEnv} {name : String} {w srstVal : Nat} {clkPol : Bool}
    {clk d en srst q : List Bit}
    (hCell : cellValid env ⟨name, .sdffe w clkPol false true srstVal clk d en srst q⟩)
    (t : Nat) (hRst : evalBitsW env t 1 srst = 1#1) (hEn : evalBitsW env t 1 en = 1#1) :
    evalBitsW env (t + 1) w q = evalBitsW env t w d := by
  have h := hCell t
  rw [h, hRst, hEn]; rfl

/-! ### Part 3A: Upstream `ntt_mod_mul_12b` (`mlkem_modmul_base`, 17 cells) Extraction & Mathlib Spec -/

/-- Exact 5-stage pipeline equations for `mlkem_modmul_base` (17 cells). -/
theorem mlkem_modmul_base_io_eqs (env : NetEnv) (hv : mlkem_modmul_base.valid env) :
    (∀ t, evalBitsW env (t + 1) 13 (mlkem_modmul_base.netBits "u_comb") =
          hwMontU (evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg_d1"))
                  (evalBitsW env t 16 (mlkem_modmul_base.netBits "m_reg"))) ∧
    (∀ t, evalBitsW env (t + 1) 16 (mlkem_modmul_base.netBits "m_reg") =
          hwMontM (evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg"))) ∧
    (∀ t, evalBitsW env (t + 1) 24 (mlkem_modmul_base.netBits "t_reg_d1") =
          evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg")) ∧
    (∀ t, mlkem_modmul_base.portSig env "r_o" 12 (t + 5) =
          hwMontMul (mlkem_modmul_base.portSig env "a_i" 12 t)
                    (mlkem_modmul_base.portSig env "b_i" 12 t)) := by
  have hMul   := hv.cellAt 0   -- $ntt_mod_mul_12b.v:35$mul$1
  have hSub5  := hv.cellAt 1   -- $ntt_mod_mul_12b.v:44$sub$5
  have hAdd7  := hv.cellAt 2   -- $ntt_mod_mul_12b.v:45$add$7
  have hSub8  := hv.cellAt 3   -- $ntt_mod_mul_12b.v:46$sub$8
  have hSub12 := hv.cellAt 4   -- $ntt_mod_mul_12b.v:54$sub$12
  have hSub14 := hv.cellAt 5   -- $ntt_mod_mul_12b.v:55$sub$14
  have hSub15 := hv.cellAt 6   -- $ntt_mod_mul_12b.v:56$sub$15
  have hAdd16 := hv.cellAt 7   -- $ntt_mod_mul_12b.v:57$add$16
  have hSub18 := hv.cellAt 8   -- $ntt_mod_mul_12b.v:64$sub$18
  have hMux19 := hv.cellAt 9   -- $ntt_mod_mul_12b.v:65$ternary$19
  have hDff21 := hv.cellAt 10  -- $procdff$21
  have hDff22 := hv.cellAt 11  -- $procdff$22
  have hDff23 := hv.cellAt 12  -- $procdff$23
  have hDff24 := hv.cellAt 13  -- $procdff$24
  have hDff25 := hv.cellAt 14  -- $procdff$25
  have hDff26 := hv.cellAt 15  -- $procdff$26
  have hDff27 := hv.cellAt 16  -- $procdff$27
  have hMComb : ∀ t, evalBitsW env t 16 (mlkem_modmul_base.netBits "m_comb") =
      hwMontM (evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg")) := fun t =>
    montBase_mComb_eq env t (mlkem_modmul_base.netBits "t_reg") (mlkem_modmul_base.netBits "t_16")
      (mlkem_modmul_base.netBits "p1_m") (mlkem_modmul_base.netBits "p2_m")
      (mlkem_modmul_base.netBits "m_comb") rfl rfl (hSub5 t) (hAdd7 t) (hSub8 t)
  have hUCombNext : ∀ t, evalBitsW env (t + 1) 13 (mlkem_modmul_base.netBits "u_comb") =
      hwMontU (evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg_d1"))
              (evalBitsW env t 16 (mlkem_modmul_base.netBits "m_reg")) := fun t =>
    montBase_uComb_eq env t (mlkem_modmul_base.netBits "t_reg_d1") (mlkem_modmul_base.netBits "m_reg")
      (mlkem_modmul_base.netBits "p1_mq") (mlkem_modmul_base.netBits "p2_mq")
      (mlkem_modmul_base.netBits "mq_comb") (mlkem_modmul_base.netBits "t_plus_comb")
      (mlkem_modmul_base.netBits "t_plus_reg") ((mlkem_modmul_base.netBits "t_plus_reg").take 16)
      (mlkem_modmul_base.netBits "u_comb") rfl rfl rfl rfl
      (hDff22 t) (hSub12 t) (hSub14 t) (hSub15 t) (hAdd16 t)
  have hRed : ∀ t, evalBitsW env t 12 (mlkem_modmul_base.netBits "reduced_comb") =
      hwMontReduce (evalBitsW env t 13 (mlkem_modmul_base.netBits "u_comb")) := fun t =>
    montBase_red_eq env t (mlkem_modmul_base.netBits "u_comb") (mlkem_modmul_base.netBits "sub_val")
      (mlkem_modmul_base.netBits "reduced_comb") (Bit.net 333) rfl rfl (hSub18 t) (hMux19 t)
  have hMReg : ∀ t, evalBitsW env (t + 1) 16 (mlkem_modmul_base.netBits "m_reg") =
      hwMontM (evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg")) := fun t => by
    have hd : evalBitsW env (t + 1) 16 (mlkem_modmul_base.netBits "m_reg") =
              evalBitsW env t 16 (mlkem_modmul_base.netBits "m_comb") := hDff23 t
    rw [hd, hMComb t]
  have hTD1 : ∀ t, evalBitsW env (t + 1) 24 (mlkem_modmul_base.netBits "t_reg_d1") =
      evalBitsW env t 24 (mlkem_modmul_base.netBits "t_reg") := fun t => hDff24 t
  refine ⟨hUCombNext, hMReg, hTD1, ?_⟩
  intro t
  have hr : mlkem_modmul_base.portSig env "r_o" 12 (t + 5) =
      hwMontReduce (evalBitsW env (t + 4) 13 (mlkem_modmul_base.netBits "u_comb")) := by
    have hd : mlkem_modmul_base.portSig env "r_o" 12 ((t + 4) + 1) =
              evalBitsW env (t + 4) 12 (mlkem_modmul_base.netBits "reduced_comb") := hDff21 (t + 4)
    rw [show t + 5 = (t + 4) + 1 by omega, hd, hRed (t + 4)]
  have ht2 : evalBitsW env ((t + 1) + 1) 24 (mlkem_modmul_base.netBits "t_reg") =
      (mlkem_modmul_base.portSig env "a_i" 12 t).zeroExtend 24 *
      (mlkem_modmul_base.portSig env "b_i" 12 t).zeroExtend 24 := by
    have hd : evalBitsW env ((t + 1) + 1) 24 (mlkem_modmul_base.netBits "t_reg") =
              evalBitsW env (t + 1) 24 (mlkem_modmul_base.netBits "t_comb") := hDff27 (t + 1)
    have hm : evalBitsW env (t + 1) 24 (mlkem_modmul_base.netBits "t_comb") =
              (evalBitsW env (t + 1) 12 (mlkem_modmul_base.netBits "a_reg")).zeroExtend 24 *
              (evalBitsW env (t + 1) 12 (mlkem_modmul_base.netBits "b_reg")).zeroExtend 24 := hMul (t + 1)
    have ha : evalBitsW env (t + 1) 12 (mlkem_modmul_base.netBits "a_reg") =
              mlkem_modmul_base.portSig env "a_i" 12 t := hDff25 t
    have hb : evalBitsW env (t + 1) 12 (mlkem_modmul_base.netBits "b_reg") =
              mlkem_modmul_base.portSig env "b_i" 12 t := hDff26 t
    rw [hd, hm, ha, hb]
  rw [hr, show t + 4 = (t + 3) + 1 by omega, hUCombNext (t + 3),
      show t + 3 = (t + 2) + 1 by omega, hTD1 (t + 2), hMReg (t + 2),
      show t + 2 = (t + 1) + 1 by omega, ht2]
  rfl

/-- **Mathlib `ZMod 3329` Functional Theorem on Upstream `ntt_mod_mul_12b` (`mlkem_modmul_base_zmod`):**
    On every cycle `t`, for canonical inputs `< 3329`, the 5-stage pipeline output `r_o (t + 5)`
    is canonical (`< 3329`) and equals `(a_i t : 𝔽_3329) * (b_i t : 𝔽_3329) * R⁻¹`. -/
theorem mlkem_modmul_base_zmod (env : NetEnv) (hv : mlkem_modmul_base.valid env) (t : Nat)
    (ha : (mlkem_modmul_base.portSig env "a_i" 12 t).toNat < 3329)
    (hb : (mlkem_modmul_base.portSig env "b_i" 12 t).toNat < 3329) :
    (mlkem_modmul_base.portSig env "r_o" 12 (t + 5)).toNat < 3329 ∧
    bvToFq (mlkem_modmul_base.portSig env "r_o" 12 (t + 5)) =
      bvToFq (mlkem_modmul_base.portSig env "a_i" 12 t) *
      bvToFq (mlkem_modmul_base.portSig env "b_i" 12 t) * montR⁻¹ := by
  rw [(mlkem_modmul_base_io_eqs env hv).2.2.2 t]
  apply hwMontMul_spec _ _ ha hb

/-! ### Part 3B: Upstream `ntt_butterfly` (`mlkem_butterfly_base`, 70 cells) Extraction & Mathlib Spec -/

/-- Exact combinational modular-adder evaluation for any 4-cell Yosys `ntt_mod_add` block. -/
private theorem yosys_mod_add_eq (env : NetEnv) (t : Nat)
    (aBits bBits sumBits subBits yBits : List Bit) (geBit : Bit)
    (hAdd : evalBitsW env t 13 sumBits =
            (evalBitsW env t 12 aBits).zeroExtend 13 + (evalBitsW env t 12 bBits).zeroExtend 13)
    (hGe  : evalBitsW env t 1 [geBit] = evalGe false false 1 (evalBitsW env t 13 sumBits) 3329#13)
    (hSub : evalBitsW env t 13 subBits = evalBitsW env t 13 sumBits - 3329#13)
    (hMux : evalBitsW env t 12 yBits =
            evalMux ((evalBitsW env t 13 sumBits).truncate 12)
                    ((evalBitsW env t 13 subBits).truncate 12)
                    (evalBitsW env t 1 [geBit])) :
    evalBitsW env t 12 yBits = hwModAdd (evalBitsW env t 12 aBits) (evalBitsW env t 12 bBits) := by
  rw [hMux, hGe, evalGe_unsigned, evalMux_ofBool, hSub, hAdd]
  unfold hwModAdd; dsimp only
  by_cases h : 3329#13 ≤ (evalBitsW env t 12 aBits).zeroExtend 13 + (evalBitsW env t 12 bBits).zeroExtend 13
  · simp [h]
  · simp [h]

/-- Exact combinational modular-subtractor evaluation for any 5-cell Yosys `ntt_mod_sub` block. -/
private theorem yosys_mod_sub_eq (env : NetEnv) (t : Nat)
    (aBits bBits geDiffBits addQBits ltDiffBits yBits : List Bit) (geBit : Bit)
    (hGe   : evalBitsW env t 1 [geBit] = evalGe false false 1 (evalBitsW env t 12 aBits) (evalBitsW env t 12 bBits))
    (hSub1 : evalBitsW env t 13 geDiffBits =
             (evalBitsW env t 12 aBits).zeroExtend 13 - (evalBitsW env t 12 bBits).zeroExtend 13)
    (hAddQ : evalBitsW env t 13 addQBits = (evalBitsW env t 12 aBits).zeroExtend 13 + 3329#13)
    (hSub2 : evalBitsW env t 13 ltDiffBits = evalBitsW env t 13 addQBits - (evalBitsW env t 12 bBits).zeroExtend 13)
    (hMux  : evalBitsW env t 13 yBits =
             evalMux (evalBitsW env t 13 ltDiffBits) (evalBitsW env t 13 geDiffBits) (evalBitsW env t 1 [geBit])) :
    (evalBitsW env t 13 yBits).truncate 12 = hwModSub (evalBitsW env t 12 aBits) (evalBitsW env t 12 bBits) := by
  rw [hMux, hGe, evalGe_unsigned, evalMux_ofBool, hSub1, hSub2, hAddQ]
  unfold hwModSub
  by_cases h : evalBitsW env t 12 bBits ≤ evalBitsW env t 12 aBits
  · simp [h]
  · simp [h]

set_option maxHeartbeats 1600000 in
/-- **Core 7-Stage Pipeline Equations for Upstream `ntt_butterfly` (`mlkem_butterfly_base`):**
    Extracts the exact `u_mul` Montgomery invariant, Stage-6 shared-adder equivalence, and
    7-cycle end-to-end `(valid_o, out0, out1)` behavior for ALL 3 hardware modes! -/
theorem mlkem_butterfly_base_eqs (env : NetEnv) (hv : mlkem_butterfly_base.valid env) :
    (∀ t, evalBitsW env (t + 1) 13 (mlkem_butterfly_base.netBits "u_mul.u_comb") =
          hwMontU (evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg_d1"))
                  (evalBitsW env t 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))) ∧
    (∀ t, evalBitsW env (t + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") =
          hwMontM (evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg"))) ∧
    (∀ t, evalBitsW env (t + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_reg_d1") =
          evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")) ∧
    (∀ t, evalBitsW env t 12 [Bit.net 629, Bit.net 630, Bit.net 631, Bit.net 632,
                              Bit.net 633, Bit.net 634, Bit.net 635, Bit.net 636,
                              Bit.net 637, Bit.net 638, Bit.net 639, Bit.net 640] =
          hwModAdd (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st6"))
                   (evalMux (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mod_mul_out"))
                            (evalBitsW env t 12 (mlkem_butterfly_base.netBits "b_st6"))
                            (mlkem_butterfly_base.portSig env "mode" 1 t))) ∧
    (∀ t,
      (∀ k < 7, mlkem_butterfly_base.portSig env "rst_n" 1 (t + k) = 1#1) →
      mlkem_butterfly_base.portSig env "valid_i" 1 t = 1#1 →
      let a := mlkem_butterfly_base.portSig env "a_i" 12 t
      let b := mlkem_butterfly_base.portSig env "b_i" 12 t
      let z := mlkem_butterfly_base.portSig env "zeta_i" 12 t
      let sc := mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1
      let m1 := mlkem_butterfly_base.portSig env "mode" 1 (t + 1) == 1#1
      let m6 := mlkem_butterfly_base.portSig env "mode" 1 (t + 6) == 1#1
      let mulA := if sc then a else if m1 then hwModSub a b else b
      let mulR := hwMontMul mulA z
      mlkem_butterfly_base.portSig env "valid_o" 1 (t + 7) = 1#1 ∧
      mlkem_butterfly_base.portSig env "out0" 12 (t + 7) =
        (if sc then mulR else if m6 then hwModAdd a b else hwModAdd a mulR) ∧
      mlkem_butterfly_base.portSig env "out1" 12 (t + 7) =
        (if sc then 0#12 else if m6 then mulR else hwModSub a mulR)) := by
  -- Extract u_mul cells by index (zero kernel string comparisons)
  have hMul    := hv.cellAt 30  -- $flatten\u_mul.$ntt_mod_mul_12b.v:35$mul$1
  have hSub5   := hv.cellAt 31  -- $flatten\u_mul.$ntt_mod_mul_12b.v:44$sub$5
  have hAdd7   := hv.cellAt 32  -- $flatten\u_mul.$ntt_mod_mul_12b.v:45$add$7
  have hSub8   := hv.cellAt 33  -- $flatten\u_mul.$ntt_mod_mul_12b.v:46$sub$8
  have hSub12  := hv.cellAt 34  -- $flatten\u_mul.$ntt_mod_mul_12b.v:54$sub$12
  have hSub14  := hv.cellAt 35  -- $flatten\u_mul.$ntt_mod_mul_12b.v:55$sub$14
  have hSub15  := hv.cellAt 36  -- $flatten\u_mul.$ntt_mod_mul_12b.v:56$sub$15
  have hAdd16  := hv.cellAt 37  -- $flatten\u_mul.$ntt_mod_mul_12b.v:57$add$16
  have hSub18  := hv.cellAt 38  -- $flatten\u_mul.$ntt_mod_mul_12b.v:64$sub$18
  have hMux19  := hv.cellAt 39  -- $flatten\u_mul.$ntt_mod_mul_12b.v:65$ternary$19
  have hDff187 := hv.cellAt 59  -- $procdff$187
  have hDff188 := hv.cellAt 60  -- $procdff$188
  have hDff189 := hv.cellAt 61  -- $procdff$189
  have hDff190 := hv.cellAt 62  -- $procdff$190
  have hDff191 := hv.cellAt 63  -- $procdff$191
  have hDff192 := hv.cellAt 64  -- $procdff$192
  have hDff193 := hv.cellAt 65  -- $procdff$193
  -- Extract butterfly combinational cells by index
  have hMux30  := hv.cellAt 41  -- $ntt_butterfly.v:34$ternary$30
  have hMux31  := hv.cellAt 40  -- $ntt_butterfly.v:33$ternary$31
  have hMux32  := hv.cellAt 42  -- $ntt_butterfly.v:54$ternary$32
  have hMux33  := hv.cellAt 43  -- $ntt_butterfly.v:54$ternary$33
  have hMux34  := hv.cellAt 44  -- $ntt_butterfly.v:55$ternary$34
  have hGe48   := hv.cellAt 45  -- $ntt_funcs.vh:21$ge$48
  have hSub50  := hv.cellAt 47  -- $ntt_funcs.vh:22$sub$50
  have hAdd51  := hv.cellAt 49  -- $ntt_funcs.vh:24$add$51
  have hSub52  := hv.cellAt 51  -- $ntt_funcs.vh:24$sub$52
  have hMux95  := hv.cellAt 69  -- $procmux$95
  have hGe69   := hv.cellAt 46  -- $ntt_funcs.vh:21$ge$69
  have hSub71  := hv.cellAt 48  -- $ntt_funcs.vh:22$sub$71
  have hAdd72  := hv.cellAt 50  -- $ntt_funcs.vh:24$add$72
  have hSub73  := hv.cellAt 52  -- $ntt_funcs.vh:24$sub$73
  have hMux89  := hv.cellAt 67  -- $procmux$89
  have hAdd59  := hv.cellAt 53  -- $ntt_funcs.vh:7$add$59
  have hGe60   := hv.cellAt 55  -- $ntt_funcs.vh:8$ge$60
  have hSub62  := hv.cellAt 57  -- $ntt_funcs.vh:9$sub$62
  have hMux92  := hv.cellAt 68  -- $procmux$92
  have hAdd80  := hv.cellAt 54  -- $ntt_funcs.vh:7$add$80
  have hGe81   := hv.cellAt 56  -- $ntt_funcs.vh:8$ge$81
  have hSub83  := hv.cellAt 58  -- $ntt_funcs.vh:9$sub$83
  have hMux86  := hv.cellAt 66  -- $procmux$86
  have hNot236 := hv.cellAt 29  -- $auto$simple.cc:95:create_not$236
  have hOr239  := hv.cellAt 28  -- $auto$simple.cc:256:combine_resets$239
  -- Extract butterfly pipeline registers by index
  have hA1 := hv.cellAt 6   -- slice$231
  have hA2 := hv.cellAt 11  -- slice$240
  have hA3 := hv.cellAt 12  -- slice$241
  have hA4 := hv.cellAt 13  -- slice$242
  have hA5 := hv.cellAt 14  -- slice$243
  have hA6 := hv.cellAt 27  -- slice$256
  have hB1 := hv.cellAt 5   -- slice$229
  have hB2 := hv.cellAt 15  -- slice$244
  have hB3 := hv.cellAt 16  -- slice$245
  have hB4 := hv.cellAt 17  -- slice$246
  have hB5 := hv.cellAt 18  -- slice$247
  have hB6 := hv.cellAt 0   -- slice$222
  have hZ1 := hv.cellAt 4   -- slice$227
  have hV1 := hv.cellAt 3   -- slice$225
  have hV2 := hv.cellAt 19  -- slice$248
  have hV3 := hv.cellAt 20  -- slice$249
  have hV4 := hv.cellAt 21  -- slice$250
  have hV5 := hv.cellAt 22  -- slice$251
  have hV6 := hv.cellAt 1   -- slice$223
  have hVo := hv.cellAt 8   -- slice$233
  have hS1 := hv.cellAt 2   -- slice$224
  have hS2 := hv.cellAt 23  -- slice$252
  have hS3 := hv.cellAt 24  -- slice$253
  have hS4 := hv.cellAt 25  -- slice$254
  have hS5 := hv.cellAt 26  -- slice$255
  have hS6 := hv.cellAt 7   -- slice$232
  have hO0 := hv.cellAt 9   -- slice$234
  have hO1 := hv.cellAt 10  -- slice$235
  -- 1. u_mul Montgomery equations (via shared helpers)
  have hMComb : ∀ t, evalBitsW env t 16 (mlkem_butterfly_base.netBits "u_mul.m_comb") =
      hwMontM (evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")) := fun t =>
    montBase_mComb_eq env t (mlkem_butterfly_base.netBits "u_mul.t_reg") (mlkem_butterfly_base.netBits "u_mul.t_16")
      (mlkem_butterfly_base.netBits "u_mul.p1_m") (mlkem_butterfly_base.netBits "u_mul.p2_m")
      (mlkem_butterfly_base.netBits "u_mul.m_comb") rfl rfl (hSub5 t) (hAdd7 t) (hSub8 t)
  have hUCombNext : ∀ t, evalBitsW env (t + 1) 13 (mlkem_butterfly_base.netBits "u_mul.u_comb") =
      hwMontU (evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg_d1"))
              (evalBitsW env t 16 (mlkem_butterfly_base.netBits "u_mul.m_reg")) := fun t =>
    montBase_uComb_eq env t (mlkem_butterfly_base.netBits "u_mul.t_reg_d1") (mlkem_butterfly_base.netBits "u_mul.m_reg")
      (mlkem_butterfly_base.netBits "u_mul.p1_mq") (mlkem_butterfly_base.netBits "u_mul.p2_mq")
      (mlkem_butterfly_base.netBits "u_mul.mq_comb") (mlkem_butterfly_base.netBits "u_mul.t_plus_comb")
      (mlkem_butterfly_base.netBits "u_mul.t_plus_reg") ((mlkem_butterfly_base.netBits "u_mul.t_plus_reg").take 16)
      (mlkem_butterfly_base.netBits "u_mul.u_comb") rfl rfl rfl rfl
      (hDff192 t) (hSub12 t) (hSub14 t) (hSub15 t) (hAdd16 t)
  have hRed : ∀ t, evalBitsW env t 12 (mlkem_butterfly_base.netBits "u_mul.reduced_comb") =
      hwMontReduce (evalBitsW env t 13 (mlkem_butterfly_base.netBits "u_mul.u_comb")) := fun t =>
    montBase_red_eq env t (mlkem_butterfly_base.netBits "u_mul.u_comb") (mlkem_butterfly_base.netBits "u_mul.sub_val")
      (mlkem_butterfly_base.netBits "u_mul.reduced_comb") (Bit.net 556) rfl rfl (hSub18 t) (hMux19 t)
  have hMReg : ∀ t, evalBitsW env (t + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") =
      hwMontM (evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")) := fun t => by
    have hd : evalBitsW env (t + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") =
              evalBitsW env t 16 (mlkem_butterfly_base.netBits "u_mul.m_comb") := hDff190 t
    rw [hd, hMComb t]
  have hTD1 : ∀ t, evalBitsW env (t + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_reg_d1") =
      evalBitsW env t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg") := fun t => hDff191 t
  have hModMulOut : ∀ t, evalBitsW env (t + 5) 12 (mlkem_butterfly_base.netBits "mod_mul_out") =
      hwMontMul (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mul_a_in"))
                (evalBitsW env t 12 (mlkem_butterfly_base.netBits "zeta_st1")) := by
    intro t
    have hr : evalBitsW env (t + 5) 12 (mlkem_butterfly_base.netBits "mod_mul_out") =
        hwMontReduce (evalBitsW env (t + 4) 13 (mlkem_butterfly_base.netBits "u_mul.u_comb")) := by
      have hd : evalBitsW env ((t + 4) + 1) 12 (mlkem_butterfly_base.netBits "mod_mul_out") =
                evalBitsW env (t + 4) 12 (mlkem_butterfly_base.netBits "u_mul.reduced_comb") := hDff193 (t + 4)
      rw [show t + 5 = (t + 4) + 1 by omega, hd, hRed (t + 4)]
    have ht2 : evalBitsW env ((t + 1) + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_reg") =
        (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mul_a_in")).zeroExtend 24 *
        (evalBitsW env t 12 (mlkem_butterfly_base.netBits "zeta_st1")).zeroExtend 24 := by
      have hd : evalBitsW env ((t + 1) + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_reg") =
                evalBitsW env (t + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_comb") := hDff189 (t + 1)
      have hm : evalBitsW env (t + 1) 24 (mlkem_butterfly_base.netBits "u_mul.t_comb") =
                (evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "u_mul.a_reg")).zeroExtend 24 *
                (evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "u_mul.b_reg")).zeroExtend 24 := hMul (t + 1)
      have ha : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "u_mul.a_reg") =
                evalBitsW env t 12 (mlkem_butterfly_base.netBits "mul_a_in") := hDff187 t
      have hb : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "u_mul.b_reg") =
                evalBitsW env t 12 (mlkem_butterfly_base.netBits "zeta_st1") := hDff188 t
      rw [hd, hm, ha, hb]
    rw [hr, show t + 4 = (t + 3) + 1 by omega, hUCombNext (t + 3),
        show t + 3 = (t + 2) + 1 by omega, hTD1 (t + 2), hMReg (t + 2),
        show t + 2 = (t + 1) + 1 by omega, ht2]
    rfl
  -- 2. Stage-6 add_tmp & intt_add_out & mux32 equations
  have hAddTmp : ∀ t, evalBitsW env t 12 (mlkem_butterfly_base.netBits "add_tmp") =
      hwModAdd (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st6"))
               (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mod_mul_out")) := by
    intro t
    apply yosys_mod_add_eq env t _ _ (freshNetBits 745 13) (freshNetBits 773 13) _ (Bit.net 771)
    · have h1 : evalBitsW env t 13 (freshNetBits 745 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st6" ++ [.zero]) +
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "mod_mul_out" ++ [.zero]) := hAdd59 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_append_zero env t 12 _ rfl]
    · have h1 : evalBitsW env t 1 [Bit.net 771] =
          evalGe false false 1 (evalBitsW env t 13 (freshNetBits 745 13)) (evalBitsW env t 13 (constBits 13 3329)) := hGe60 t
      rw [h1, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 13 (freshNetBits 773 13) =
          evalBitsW env t 13 (freshNetBits 745 13) - evalBitsW env t 13 (constBits 13 3329) := hSub62 t
      rw [h1, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 12 (mlkem_butterfly_base.netBits "add_tmp") =
          evalMux (evalBitsW env t 12 ((freshNetBits 745 13).take 12))
                  (evalBitsW env t 12 ((freshNetBits 773 13).take 12))
                  (evalBitsW env t 1 [Bit.net 771]) := hMux92 t
      rw [h1, evalBitsW_take env t 13 12 _ (by omega), evalBitsW_take env t 13 12 _ (by omega)]
  have hInttAdd : ∀ t, evalBitsW env t 12 (mlkem_butterfly_base.netBits "intt_add_out") =
      hwModAdd (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st6"))
               (evalBitsW env t 12 (mlkem_butterfly_base.netBits "b_st6")) := by
    intro t
    apply yosys_mod_add_eq env t _ _ (freshNetBits 758 13) (freshNetBits 786 13) _ (Bit.net 772)
    · have h1 : evalBitsW env t 13 (freshNetBits 758 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st6" ++ [.zero]) +
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "b_st6" ++ [.zero]) := hAdd80 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_append_zero env t 12 _ rfl]
    · have h1 : evalBitsW env t 1 [Bit.net 772] =
          evalGe false false 1 (evalBitsW env t 13 (freshNetBits 758 13)) (evalBitsW env t 13 (constBits 13 3329)) := hGe81 t
      rw [h1, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 13 (freshNetBits 786 13) =
          evalBitsW env t 13 (freshNetBits 758 13) - evalBitsW env t 13 (constBits 13 3329) := hSub83 t
      rw [h1, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 12 (mlkem_butterfly_base.netBits "intt_add_out") =
          evalMux (evalBitsW env t 12 ((freshNetBits 758 13).take 12))
                  (evalBitsW env t 12 ((freshNetBits 786 13).take 12))
                  (evalBitsW env t 1 [Bit.net 772]) := hMux86 t
      rw [h1, evalBitsW_take env t 13 12 _ (by omega), evalBitsW_take env t 13 12 _ (by omega)]
  have hMux32Eq : ∀ t, evalBitsW env t 12 [Bit.net 629, Bit.net 630, Bit.net 631, Bit.net 632,
        Bit.net 633, Bit.net 634, Bit.net 635, Bit.net 636, Bit.net 637, Bit.net 638,
        Bit.net 639, Bit.net 640] =
      hwModAdd (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st6"))
               (evalMux (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mod_mul_out"))
                        (evalBitsW env t 12 (mlkem_butterfly_base.netBits "b_st6"))
                        (mlkem_butterfly_base.portSig env "mode" 1 t)) := by
    intro t
    have h1 : evalBitsW env t 12 [Bit.net 629, Bit.net 630, Bit.net 631, Bit.net 632,
          Bit.net 633, Bit.net 634, Bit.net 635, Bit.net 636, Bit.net 637, Bit.net 638,
          Bit.net 639, Bit.net 640] =
        evalMux (evalBitsW env t 12 (mlkem_butterfly_base.netBits "add_tmp"))
                (evalBitsW env t 12 (mlkem_butterfly_base.netBits "intt_add_out"))
                (mlkem_butterfly_base.portSig env "mode" 1 t) := hMux32 t
    rw [h1, hAddTmp t, hInttAdd t]
    simp only [evalMux]
    split_ifs <;> rfl
  -- 3. Stage-1 and Stage-6 modular subtractors
  have hSubSt1 : ∀ t, evalBitsW env t 12 [Bit.net 593, Bit.net 594, Bit.net 595, Bit.net 596,
        Bit.net 597, Bit.net 598, Bit.net 599, Bit.net 600, Bit.net 601, Bit.net 602,
        Bit.net 603, Bit.net 604] =
      hwModSub (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st1"))
               (evalBitsW env t 12 (mlkem_butterfly_base.netBits "b_st1")) := by
    intro t
    have ht12 : evalBitsW env t 12 [Bit.net 593, Bit.net 594, Bit.net 595, Bit.net 596,
        Bit.net 597, Bit.net 598, Bit.net 599, Bit.net 600, Bit.net 601, Bit.net 602,
        Bit.net 603, Bit.net 604] =
      (evalBitsW env t 13 (freshNetBits 593 12 ++ [Bit.net 824])).truncate 12 :=
      evalBitsW_take env t 13 12 (freshNetBits 593 12 ++ [Bit.net 824]) (by omega)
    rw [ht12]
    apply yosys_mod_sub_eq env t _ _ (freshNetBits 667 13) (freshNetBits 693 13) (freshNetBits 719 13)
      _ (Bit.net 665)
    · apply hGe48 t
    · have h1 : evalBitsW env t 13 (freshNetBits 667 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st1" ++ [.zero]) -
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "b_st1" ++ [.zero]) := hSub50 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_append_zero env t 12 _ rfl]
    · have h1 : evalBitsW env t 13 (freshNetBits 693 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st1" ++ [.zero]) +
          evalBitsW env t 13 (constBits 13 3329) := hAdd51 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 13 (freshNetBits 719 13) =
          evalBitsW env t 13 (freshNetBits 693 13) -
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "b_st1" ++ [.zero]) := hSub52 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl]
    · apply hMux95 t
  have hSubTmp : ∀ t, evalBitsW env t 12 (mlkem_butterfly_base.netBits "sub_tmp") =
      hwModSub (evalBitsW env t 12 (mlkem_butterfly_base.netBits "a_st6"))
               (evalBitsW env t 12 (mlkem_butterfly_base.netBits "mod_mul_out")) := by
    intro t
    have ht12 : evalBitsW env t 12 (mlkem_butterfly_base.netBits "sub_tmp") =
        (evalBitsW env t 13 (freshNetBits 653 12 ++ [Bit.net 823])).truncate 12 :=
      evalBitsW_take env t 13 12 (freshNetBits 653 12 ++ [Bit.net 823]) (by omega)
    rw [ht12]
    apply yosys_mod_sub_eq env t _ _ (freshNetBits 680 13) (freshNetBits 706 13) (freshNetBits 732 13)
      _ (Bit.net 666)
    · apply hGe69 t
    · have h1 : evalBitsW env t 13 (freshNetBits 680 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st6" ++ [.zero]) -
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "mod_mul_out" ++ [.zero]) := hSub71 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_append_zero env t 12 _ rfl]
    · have h1 : evalBitsW env t 13 (freshNetBits 706 13) =
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "a_st6" ++ [.zero]) +
          evalBitsW env t 13 (constBits 13 3329) := hAdd72 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl, evalBitsW_of_const env t 13 (constBits 13 3329) rfl]; rfl
    · have h1 : evalBitsW env t 13 (freshNetBits 732 13) =
          evalBitsW env t 13 (freshNetBits 706 13) -
          evalBitsW env t 13 (mlkem_butterfly_base.netBits "mod_mul_out" ++ [.zero]) := hSub73 t
      rw [h1, evalBitsW_append_zero env t 12 _ rfl]
    · apply hMux89 t
  refine ⟨hUCombNext, hMReg, hTD1, hMux32Eq, ?_⟩
  intro t hRst hVal
  have hr0 : evalBitsW env t 1 [Bit.net 3] = 1#1 := hRst 0 (by omega)
  have hr1 : evalBitsW env (t + 1) 1 [Bit.net 3] = 1#1 := hRst 1 (by omega)
  have hr2 : evalBitsW env (t + 2) 1 [Bit.net 3] = 1#1 := hRst 2 (by omega)
  have hr3 : evalBitsW env (t + 3) 1 [Bit.net 3] = 1#1 := hRst 3 (by omega)
  have hr4 : evalBitsW env (t + 4) 1 [Bit.net 3] = 1#1 := hRst 4 (by omega)
  have hr5 : evalBitsW env (t + 5) 1 [Bit.net 3] = 1#1 := hRst 5 (by omega)
  have hr6 : evalBitsW env (t + 6) 1 [Bit.net 3] = 1#1 := hRst 6 (by omega)
  have hVal' : evalBitsW env t 1 [Bit.net 42] = 1#1 := hVal
  have hA1' : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "a_st1") =
      mlkem_butterfly_base.portSig env "a_i" 12 t :=
    sdffe_en_no_reset hA1 t hr0 hVal'
  have hB1' : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "b_st1") =
      mlkem_butterfly_base.portSig env "b_i" 12 t :=
    sdffe_en_no_reset hB1 t hr0 hVal'
  have hZ1' : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "zeta_st1") =
      mlkem_butterfly_base.portSig env "zeta_i" 12 t :=
    sdffe_en_no_reset hZ1 t hr0 hVal'
  have hV1' : evalBitsW env (t + 1) 1 (mlkem_butterfly_base.netBits "valid_st1") = 1#1 :=
    (sdff_no_reset hV1 t hr0).trans hVal'
  have hS1' : evalBitsW env (t + 1) 1 (mlkem_butterfly_base.netBits "is_scale_st1") =
      mlkem_butterfly_base.portSig env "is_scale" 1 t :=
    sdff_no_reset hS1 t hr0
  -- Propagate stages 2..6 cleanly via `.trans` + direct `sdff_no_reset`
  have hA6' : evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "a_st6") =
      mlkem_butterfly_base.portSig env "a_i" 12 t :=
    ((((sdff_no_reset hA6 (t + 5) hr5).trans
       (sdff_no_reset hA5 (t + 4) hr4)).trans
       (sdff_no_reset hA4 (t + 3) hr3)).trans
       (sdff_no_reset hA3 (t + 2) hr2)).trans
       ((sdff_no_reset hA2 (t + 1) hr1).trans hA1')
  have hB6' : evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "b_st6") =
      mlkem_butterfly_base.portSig env "b_i" 12 t :=
    ((((sdff_no_reset hB6 (t + 5) hr5).trans
       (sdff_no_reset hB5 (t + 4) hr4)).trans
       (sdff_no_reset hB4 (t + 3) hr3)).trans
       (sdff_no_reset hB3 (t + 2) hr2)).trans
       ((sdff_no_reset hB2 (t + 1) hr1).trans hB1')
  have hV6' : evalBitsW env (t + 6) 1 (mlkem_butterfly_base.netBits "valid_st6") = 1#1 :=
    ((((sdff_no_reset hV6 (t + 5) hr5).trans
       (sdff_no_reset hV5 (t + 4) hr4)).trans
       (sdff_no_reset hV4 (t + 3) hr3)).trans
       (sdff_no_reset hV3 (t + 2) hr2)).trans
       ((sdff_no_reset hV2 (t + 1) hr1).trans hV1')
  have hS6' : evalBitsW env (t + 6) 1 (mlkem_butterfly_base.netBits "is_scale_st6") =
      mlkem_butterfly_base.portSig env "is_scale" 1 t :=
    ((((sdff_no_reset hS6 (t + 5) hr5).trans
       (sdff_no_reset hS5 (t + 4) hr4)).trans
       (sdff_no_reset hS4 (t + 3) hr3)).trans
       (sdff_no_reset hS3 (t + 2) hr2)).trans
       ((sdff_no_reset hS2 (t + 1) hr1).trans hS1')
  have hMulA1 : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "mul_a_in") =
      (if (mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1) = true
       then mlkem_butterfly_base.portSig env "a_i" 12 t
       else if (mlkem_butterfly_base.portSig env "mode" 1 (t + 1) == 1#1) = true
            then hwModSub (mlkem_butterfly_base.portSig env "a_i" 12 t)
                          (mlkem_butterfly_base.portSig env "b_i" 12 t)
            else mlkem_butterfly_base.portSig env "b_i" 12 t) := by
    have hm1 : evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "mul_a_in") =
        evalMux (evalBitsW env (t + 1) 12 (freshNetBits 569 12))
                (evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "a_st1"))
                (evalBitsW env (t + 1) 1 (mlkem_butterfly_base.netBits "is_scale_st1")) := hMux31 (t + 1)
    have hm0 : evalBitsW env (t + 1) 12 (freshNetBits 569 12) =
        evalMux (evalBitsW env (t + 1) 12 (mlkem_butterfly_base.netBits "b_st1"))
                (evalBitsW env (t + 1) 12 [Bit.net 593, Bit.net 594, Bit.net 595, Bit.net 596,
                  Bit.net 597, Bit.net 598, Bit.net 599, Bit.net 600, Bit.net 601, Bit.net 602,
                  Bit.net 603, Bit.net 604])
                (mlkem_butterfly_base.portSig env "mode" 1 (t + 1)) := hMux30 (t + 1)
    rw [hm1, hm0, hSubSt1 (t + 1), hA1', hB1', hS1']
    simp only [evalMux]
  have hMulOut6 : evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "mod_mul_out") =
      hwMontMul (if (mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1) = true
                 then mlkem_butterfly_base.portSig env "a_i" 12 t
                 else if (mlkem_butterfly_base.portSig env "mode" 1 (t + 1) == 1#1) = true
                      then hwModSub (mlkem_butterfly_base.portSig env "a_i" 12 t)
                                    (mlkem_butterfly_base.portSig env "b_i" 12 t)
                      else mlkem_butterfly_base.portSig env "b_i" 12 t)
                (mlkem_butterfly_base.portSig env "zeta_i" 12 t) := by
    have h := hModMulOut (t + 1)
    rw [show t + 1 + 5 = t + 6 by omega, hMulA1, hZ1'] at h
    apply h
  refine ⟨(sdff_no_reset hVo (t + 6) hr6).trans hV6', ?_, ?_⟩
  · have eO0 : mlkem_butterfly_base.portSig env "out0" 12 (t + 6 + 1) =
        evalBitsW env (t + 6) 12 (freshNetBits 134 12) :=
      sdff_no_reset hO0 (t + 6) hr6
    have hm3 : evalBitsW env (t + 6) 12 (freshNetBits 134 12) =
        evalMux (evalBitsW env (t + 6) 12 [Bit.net 629, Bit.net 630, Bit.net 631, Bit.net 632,
                  Bit.net 633, Bit.net 634, Bit.net 635, Bit.net 636, Bit.net 637, Bit.net 638,
                  Bit.net 639, Bit.net 640])
                (evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "mod_mul_out"))
                (evalBitsW env (t + 6) 1 (mlkem_butterfly_base.netBits "is_scale_st6")) := hMux33 (t + 6)
    rw [show t + 7 = t + 6 + 1 by omega, eO0, hm3, hMux32Eq (t + 6), hA6', hB6', hS6', hMulOut6]
    dsimp only [evalMux]
    cases mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1 <;>
      cases mlkem_butterfly_base.portSig env "mode" 1 (t + 6) == 1#1 <;> simp
  · have ho : mlkem_butterfly_base.portSig env "out1" 12 (t + 6 + 1) =
        (sdffSpec 12 (BitVec.ofNat 12 0) true).next (mlkem_butterfly_base.portSig env "out1" 12 (t + 6))
          (evalBitsW env (t + 6) 12 (freshNetBits 146 12), evalBitsW env (t + 6) 1 [Bit.net 158]) := hO1 (t + 6)
    have hm4 : evalBitsW env (t + 6) 12 (freshNetBits 146 12) =
        evalMux (evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "sub_tmp"))
                (evalBitsW env (t + 6) 12 (mlkem_butterfly_base.netBits "mod_mul_out"))
                (mlkem_butterfly_base.portSig env "mode" 1 (t + 6)) := hMux34 (t + 6)
    have hnot : evalBitsW env (t + 6) 1 [Bit.net 261] = ~~~evalBitsW env (t + 6) 1 [Bit.net 3] := hNot236 (t + 6)
    have hor : evalBitsW env (t + 6) 1 [Bit.net 158] =
        evalReduceOr 1 (evalBitsW env (t + 6) 2 [Bit.net 133, Bit.net 261]) := hOr239 (t + 6)
    have hNot0 : evalBitsW env (t + 6) 1 [Bit.net 261] = 0#1 := by
      rw [hnot, hr6]; rfl
    have hSrstEq : evalBitsW env (t + 6) 1 [Bit.net 158] =
        mlkem_butterfly_base.portSig env "is_scale" 1 t := by
      rw [hor, evalReduceOr_pair]
      have h261 : evalBit env (t + 6) (Bit.net 261) = false := by
        have h := congrArg (fun v => v.getLsbD 0) hNot0
        rw [evalBitsW_getLsbD] at h
        simpa [evalBit] using h
      have h133 : evalBit env (t + 6) (Bit.net 133) =
          (mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1) := by
        have hs6' : evalBitsW env (t + 6) 1 [Bit.net 133] =
            mlkem_butterfly_base.portSig env "is_scale" 1 t := hS6'
        have := congrArg (fun v => v == 1#1) hs6'
        rw [← this]; simp only [evalBitsW, evalBitsNat]
        cases evalBit env (t + 6) (Bit.net 133) <;> rfl
      rw [h261, Bool.or_false, h133]
      cases hsc : mlkem_butterfly_base.portSig env "is_scale" 1 t == 1#1
      · have h0 : mlkem_butterfly_base.portSig env "is_scale" 1 t = 0#1 := by
          have := (mlkem_butterfly_base.portSig env "is_scale" 1 t).isLt
          apply BitVec.eq_of_toNat_eq
          have hne : mlkem_butterfly_base.portSig env "is_scale" 1 t ≠ 1#1 := by
            intro h1; rw [h1] at hsc; cases hsc
          have : (mlkem_butterfly_base.portSig env "is_scale" 1 t).toNat ≠ 1 := by
            intro h1; apply hne; apply BitVec.eq_of_toNat_eq; simp [h1]
          simp; omega
        rw [h0]; rfl
      · have h1 : mlkem_butterfly_base.portSig env "is_scale" 1 t = 1#1 := by
          simpa using hsc
        rw [h1]; rfl
    rw [show t + 7 = t + 6 + 1 by omega, ho, hSrstEq, hm4, hSubTmp (t + 6), hA6', hMulOut6]
    dsimp only [sdffSpec, activeBit, evalMux]
    simp only [beq_true]

/-- **Unified Mathlib `ZMod 3329` Functional Theorem on Real Upstream `ntt_butterfly` (`mlkem_butterfly_base`):**
    Covers ALL 3 hardware modes on canonical `< 3329` inputs when `rst_n = 1` across the 7-cycle window:
    1. **Forward NTT (`mode = 0, is_scale = 0`):** exact Mathlib `ctButterfly (ζ · R⁻¹) a b` in `𝔽_3329`.
    2. **Inverse NTT (`mode = 1, is_scale = 0`):** exact Mathlib `gsButterfly (ζ · R⁻¹) a b` in `𝔽_3329`.
    3. **Final INTT Scaling (`is_scale = 1`):** `(a · ζ · R⁻¹, 0)` in `𝔽_3329`. -/
theorem mlkem_butterfly_base_zmod (env : NetEnv) (hv : mlkem_butterfly_base.valid env) (t : Nat)
    (hRst : ∀ k < 7, mlkem_butterfly_base.portSig env "rst_n" 1 (t + k) = 1#1)
    (hVal : mlkem_butterfly_base.portSig env "valid_i" 1 t = 1#1)
    (ha : (mlkem_butterfly_base.portSig env "a_i" 12 t).toNat < 3329)
    (hb : (mlkem_butterfly_base.portSig env "b_i" 12 t).toNat < 3329)
    (hz : (mlkem_butterfly_base.portSig env "zeta_i" 12 t).toNat < 3329) :
    let aF := bvToFq (mlkem_butterfly_base.portSig env "a_i" 12 t)
    let bF := bvToFq (mlkem_butterfly_base.portSig env "b_i" 12 t)
    let ζ  := bvToFq (mlkem_butterfly_base.portSig env "zeta_i" 12 t) * montR⁻¹
    let u  := mlkem_butterfly_base.portSig env "out0" 12 (t + 7)
    let v  := mlkem_butterfly_base.portSig env "out1" 12 (t + 7)
    mlkem_butterfly_base.portSig env "valid_o" 1 (t + 7) = 1#1 ∧
    u.toNat < 3329 ∧ v.toNat < 3329 ∧
    (mlkem_butterfly_base.portSig env "is_scale" 1 t = 0#1 →
     mlkem_butterfly_base.portSig env "mode" 1 (t + 1) = 0#1 →
     mlkem_butterfly_base.portSig env "mode" 1 (t + 6) = 0#1 →
     (bvToFq u, bvToFq v) = ctButterfly ζ aF bF) ∧
    (mlkem_butterfly_base.portSig env "is_scale" 1 t = 0#1 →
     mlkem_butterfly_base.portSig env "mode" 1 (t + 1) = 1#1 →
     mlkem_butterfly_base.portSig env "mode" 1 (t + 6) = 1#1 →
     (bvToFq u, bvToFq v) = gsButterfly ζ aF bF) ∧
    (mlkem_butterfly_base.portSig env "is_scale" 1 t = 1#1 →
     bvToFq u = aF * ζ ∧ v = 0#12) := by
  obtain ⟨hVo, hO0, hO1⟩ := (mlkem_butterfly_base_eqs env hv).2.2.2.2 t hRst hVal
  generalize mlkem_butterfly_base.portSig env "a_i" 12 t = aV at ha hO0 hO1 ⊢
  generalize mlkem_butterfly_base.portSig env "b_i" 12 t = bV at hb hO0 hO1 ⊢
  generalize mlkem_butterfly_base.portSig env "zeta_i" 12 t = zV at hz hO0 hO1 ⊢
  generalize mlkem_butterfly_base.portSig env "is_scale" 1 t = scV at hO0 hO1 ⊢
  generalize mlkem_butterfly_base.portSig env "mode" 1 (t + 1) = m1V at hO0 hO1 ⊢
  generalize mlkem_butterfly_base.portSig env "mode" 1 (t + 6) = m6V at hO0 hO1 ⊢
  have hSubCan := hwModSub_spec aV bV ha hb
  set mulR := hwMontMul
      (if (scV == 1#1) = true then aV
       else if (m1V == 1#1) = true then hwModSub aV bV else bV) zV with hMulRDef
  have hMulCan : mulR.toNat < 3329 := by
    rw [hMulRDef]
    apply (hwMontMul_spec _ zV _ hz).1
    split_ifs
    · apply ha
    · apply hSubCan.1
    · apply hb
  refine ⟨hVo, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hO0]; by_cases hsc : (scV == 1#1) = true
    · simp only [hsc, ↓reduceIte]; apply hMulCan
    · by_cases hm6 : (m6V == 1#1) = true
      · simp only [hsc, hm6]; apply (hwModAdd_spec aV bV ha hb).1
      · simp only [hsc, hm6]; apply (hwModAdd_spec aV mulR ha hMulCan).1
  · rw [hO1]; by_cases hsc : (scV == 1#1) = true
    · simp only [hsc, ↓reduceIte]; decide
    · by_cases hm6 : (m6V == 1#1) = true
      · simp only [hsc, hm6]; apply hMulCan
      · simp only [hsc, hm6]; apply (hwModSub_spec aV mulR ha hMulCan).1
  · intro hsc hm1 hm6
    have hMul := hwMontMul_spec bV zV hb hz
    have hAdd := hwModAdd_spec aV _ ha hMul.1
    have hSub := hwModSub_spec aV _ ha hMul.1
    have hMR : mulR = hwMontMul bV zV := by
      simp [hMulRDef, hsc, hm1]
    simp only [hO0, hO1, hMR, hsc, hm6, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
               ctButterfly, Prod.mk.injEq]
    rw [hAdd.2, hSub.2, hMul.2]
    constructor <;> ring
  · intro hsc hm1 hm6
    have hSub := hwModSub_spec aV bV ha hb
    have hMul := hwMontMul_spec _ zV hSub.1 hz
    have hAdd := hwModAdd_spec aV bV ha hb
    have hMR : mulR = hwMontMul (hwModSub aV bV) zV := by
      simp [hMulRDef, hsc, hm1]
    simp only [hO0, hO1, hMR, hsc, hm6, show (0#1 == 1#1) = false from rfl, beq_self_eq_true,
               Bool.false_eq_true, ↓reduceIte, gsButterfly, Prod.mk.injEq]
    rw [hAdd.2, hMul.2, hSub.2]
    constructor <;> ring
  · intro hsc
    have hMul := hwMontMul_spec aV zV ha hz
    have hMR : mulR = hwMontMul aV zV := by
      simp [hMulRDef, hsc]
    simp only [hO0, hO1, hMR, hsc, beq_self_eq_true, ↓reduceIte]
    refine ⟨?_, trivial⟩
    rw [hMul.2]; ring

/-! ## Part 4: Executable Verified RTLIL Optimization Passes (`≃_sync` Unconditional) -/

/-- **Executable Pass 1 — Cross-Stage Montgomery Carry-Only Reduction (`rewriteMontgomeryCarryOnly`):**
    Parameterized by net prefix (`""` for standalone `ntt_mod_mul_12b`, `"u_mul."` for flattened
    `ntt_butterfly`). Exploits `3327 * 3329 ≡ -1 (mod 2¹⁶)` across `t_reg → (m_reg, t_reg_d1)`
    and `3329 = 13 * 2⁸ + 1` to collapse `t_reg_d1[15:0]` (16 FFs) into a 1-bit nonzero flag
    `t_nz_d1 = |t_reg[15:0]`, replace four cascaded 29-bit add/sub cells with narrow 20-bit/13-bit
    adders, and shrink `t_plus_reg` from 29 bits to 13 bits (driving the existing `u_comb` bits). -/
def rewriteMontgomeryCarryOnly (pfx : String) (m : YosysModule) : YosysModule :=
  let clkBits      := m.portBits "clk"
  let tRegBits     := m.netBits (pfx ++ "t_reg")
  let t16Bits      := tRegBits.take 16
  let tHiBits      := tRegBits.drop 16
  let mRegBits     := m.netBits (pfx ++ "m_reg")
  let tRegD1Bits   := m.netBits (pfx ++ "t_reg_d1")
  let p1MqBits     := m.netBits (pfx ++ "p1_mq")
  let p2MqBits     := m.netBits (pfx ++ "p2_mq")
  let mqCombBits   := m.netBits (pfx ++ "mq_comb")
  let tPlusCombBits := m.netBits (pfx ++ "t_plus_comb")
  let tPlusRegBits := m.netBits (pfx ++ "t_plus_reg")
  let uCombBits    := m.netBits (pfx ++ "u_comb")
  let baseId       := m.nextFreeBitId
  let tNzCombBits  := freshNetBits baseId 1
  let tHiD1Bits    := freshNetBits (baseId + 1) 8
  let tNzD1Bits    := freshNetBits (baseId + 9) 1
  let m13HiBits    := freshNetBits (baseId + 10) 20
  let m13LoBits    := freshNetBits (baseId + 30) 20
  let m13Bits      := freshNetBits (baseId + 50) 20
  let uTmpBits     := freshNetBits (baseId + 70) 13
  let uCombOptBits := freshNetBits (baseId + 83) 13
  let newCells := m.cells.flatMap fun c =>
    match c.spec with
    | .dff _ _ _ _ q =>
      if q == tRegD1Bits then
        [ { name := pfx ++ "$reduce_or$t_nz"
            spec := .unary .reduceOr false 16 1 t16Bits tNzCombBits },
          { name := pfx ++ "$dff$t_hi_d1"
            spec := .dff 8 true clkBits tHiBits tHiD1Bits },
          { name := pfx ++ "$dff$t_nz_d1"
            spec := .dff 1 true clkBits tNzCombBits tNzD1Bits } ]
      else if q == tPlusRegBits then
        [ { name := pfx ++ "$dff$u_reg"
            spec := .dff 13 true clkBits uCombOptBits uCombBits } ]
      else [c]
    | .binary .sub false false 29 29 29 _ _ y =>
      if y == p1MqBits then
        [ { name := pfx ++ "$add$m13_hi"
            spec := .binary .add false false 20 20 20
                      (shlBits 20 mRegBits 3) (shlBits 20 mRegBits 2) m13HiBits },
          { name := pfx ++ "$add$m13_lo"
            spec := .binary .add false false 20 20 20
                      (shlBits 20 mRegBits 0) (shlBits 20 (mRegBits.drop 8) 0) m13LoBits },
          { name := pfx ++ "$add$m13"
            spec := .binary .add false false 20 20 20 m13HiBits m13LoBits m13Bits },
          { name := pfx ++ "$add$u_tmp"
            spec := .binary .add false false 13 13 13
                      (shlBits 13 (m13Bits.drop 8) 0) (shlBits 13 tHiD1Bits 0) uTmpBits },
          { name := pfx ++ "$add$u_comb_opt"
            spec := .binary .add false false 13 13 13
                      uTmpBits (shlBits 13 tNzD1Bits 0) uCombOptBits } ]
      else if y == p2MqBits || y == mqCombBits then []
      else [c]
    | .binary .add false false 29 29 29 _ _ y =>
      if y == tPlusCombBits then []
      else [c]
    | _ => [c]
  let dropNames := [pfx ++ "t_reg_d1", pfx ++ "p1_mq", pfx ++ "p2_mq", pfx ++ "mq_comb",
                    pfx ++ "t_plus_comb", pfx ++ "t_plus_reg"]
  let keptNets := m.netnames.filter fun kv => !dropNames.contains kv.1
  let extraNets : List (String × List Bit) := [
    (pfx ++ "t_nz_comb",  tNzCombBits),
    (pfx ++ "t_hi_d1",    tHiD1Bits),
    (pfx ++ "t_nz_d1",    tNzD1Bits),
    (pfx ++ "m13_hi",     m13HiBits),
    (pfx ++ "m13_lo",     m13LoBits),
    (pfx ++ "m13",        m13Bits),
    (pfx ++ "u_tmp",      uTmpBits),
    (pfx ++ "u_comb_opt", uCombOptBits)
  ]
  { m with
    cells    := sortBy (fun c₁ c₂ => c₁.name ≤ c₂.name) newCells
    netnames := sortBy (fun a b => a.1 ≤ b.1) (keptNets ++ extraNets) }

/-- **Executable Pass 2 — Stage-6 Shared Modular Adder Factoring (`shareStage6ModAdd`):**
    Factors the `mode` mux before `ntt_mod_add` on `a_st6`, collapsing the two parallel
    Stage-6 modular adders (`add_tmp` and `intt_add_out`) into a single shared adder (`-4` cells). -/
def shareStage6ModAdd (m : YosysModule) : YosysModule :=
  let modeBits     := m.portBits "mode"
  let aSt6Bits     := m.netBits "a_st6"
  let bSt6Bits     := m.netBits "b_st6"
  let modMulBits   := m.netBits "mod_mul_out"
  let addTmpBits   := m.netBits "add_tmp"
  let inttAddBits  := m.netBits "intt_add_out"
  let baseId       := m.nextFreeBitId
  let addBMuxBits  := freshNetBits baseId 12
  let shSumBits    := freshNetBits (baseId + 12) 13
  let shGeBits     := freshNetBits (baseId + 25) 1
  let shSubBits    := freshNetBits (baseId + 26) 13
  let q13Bits      := constBits 13 3329
  let dropNames : List String := [
    "$ntt_funcs.vh:7$add$59", "$ntt_funcs.vh:8$ge$60", "$ntt_funcs.vh:9$sub$62", "$procmux$92",
    "$ntt_funcs.vh:7$add$80", "$ntt_funcs.vh:8$ge$81", "$ntt_funcs.vh:9$sub$83", "$procmux$86"
  ]
  let newCells := m.cells.flatMap fun c =>
    if dropNames.contains c.name then []
    else match c.spec with
    | .mux 12 a b s y =>
      if a == addTmpBits && b == inttAddBits && s == modeBits then
        [ { name := "$mux$shared_add_b"
            spec := .mux 12 modMulBits bSt6Bits modeBits addBMuxBits },
          { name := "$add$shared_add_sum"
            spec := .binary .add false false 13 13 13
                      (aSt6Bits ++ [.zero]) (addBMuxBits ++ [.zero]) shSumBits },
          { name := "$ge$shared_add_ge"
            spec := .binary .ge false false 13 13 1 shSumBits q13Bits shGeBits },
          { name := "$sub$shared_add_sub"
            spec := .binary .sub false false 13 13 13 shSumBits q13Bits shSubBits },
          { name := "$mux$shared_add_res"
            spec := .mux 12 (shSumBits.take 12) (shSubBits.take 12) shGeBits y } ]
      else [c]
    | _ => [c]
  let keptNets := m.netnames.filter fun kv => kv.1 != "add_tmp" && kv.1 != "intt_add_out"
  let extraNets : List (String × List Bit) := [
    ("shared_add_b",   addBMuxBits),
    ("shared_add_sum", shSumBits),
    ("shared_add_ge",  shGeBits),
    ("shared_add_sub", shSubBits)
  ]
  { m with
    cells    := sortBy (fun c₁ c₂ => c₁.name ≤ c₂.name) newCells
    netnames := sortBy (fun a b => a.1 ≤ b.1) (keptNets ++ extraNets) }

/-- Full executable optimization pass on standalone `ntt_mod_mul_12b`. -/
def optimizeMlkemModMul (m : YosysModule) : YosysModule :=
  rewriteMontgomeryCarryOnly "" m

/-- Full executable optimization pass on `ntt_butterfly` (Montgomery carry-only + shared Stage-6 adder). -/
def optimizeMlkemButterfly (m : YosysModule) : YosysModule :=
  shareStage6ModAdd (rewriteMontgomeryCarryOnly "u_mul." m)

/-- Materialized kernel-reducible optimized `ntt_mod_mul_12b` netlist. -/
def mlkem_modmul_opt : YosysModule :=
  yosys_eval% (optimizeMlkemModMul mlkem_modmul_base)

/-- Materialized kernel-reducible optimized `ntt_butterfly` netlist. -/
def mlkem_butterfly_opt : YosysModule :=
  yosys_eval% (optimizeMlkemButterfly mlkem_butterfly_base)

set_option maxRecDepth 4096 in
theorem mlkem_modmul_opt_eq :
    mlkem_modmul_opt = optimizeMlkemModMul mlkem_modmul_base := by rfl

set_option maxRecDepth 4096 in
theorem mlkem_butterfly_opt_eq :
    mlkem_butterfly_opt = optimizeMlkemButterfly mlkem_butterfly_base := by rfl

#guard mlkem_modmul_opt.isSingleClockDomain == true
#guard hasNoUnknownCells mlkem_modmul_opt == true
#guard hasNoXZ mlkem_modmul_opt == true
#guard parseYosysModule mlkem_modmul_opt.toJsonString "ntt_mod_mul_12b" == .ok mlkem_modmul_opt

#guard mlkem_butterfly_opt.isSingleClockDomain == true
#guard hasNoUnknownCells mlkem_butterfly_opt == true
#guard hasNoXZ mlkem_butterfly_opt == true
#guard parseYosysModule mlkem_butterfly_opt.toJsonString "ntt_butterfly" == .ok mlkem_butterfly_opt

/-! ### Part 4A: Unconditional Bidirectional `≃_sync` on `ntt_mod_mul_12b` -/

/-- Environment witness builder for Montgomery carry-only rewrite (`base → opt`), shared between
    standalone `ntt_mod_mul_12b` (`baseId = 370`) and flattened `ntt_butterfly` (`baseId = 825`). -/
private noncomputable def mkMontOptEnv (baseId : Nat)
    (tRegBits tRegD1Bits mRegBits : List Bit) (src : NetEnv) : NetEnv :=
  let tHi0 := (hwMontU_exists_opt (evalBitsW src 0 24 tRegD1Bits) (evalBitsW src 0 16 mRegBits)).choose
  let tNz0 := (hwMontU_exists_opt (evalBitsW src 0 24 tRegD1Bits) (evalBitsW src 0 16 mRegBits)).choose_spec.choose
  let tNzComb : Nat → BitVec 1 := fun t => BitVec.ofBool ((evalBitsW src t 24 tRegBits).extractLsb' 0 16 != 0#16)
  let tHiD1 : Nat → BitVec 8 := fun t =>
    match t with | 0 => tHi0 | t' + 1 => (evalBitsW src t' 24 tRegBits).extractLsb' 16 8
  let tNzD1 : Nat → BitVec 1 := fun t =>
    match t with | 0 => tNz0 | t' + 1 => tNzComb t'
  let m20 : Nat → BitVec 20 := fun t => (evalBitsW src t 16 mRegBits).zeroExtend 20
  let m13Hi : Nat → BitVec 20 := fun t => (m20 t <<< 3) + (m20 t <<< 2)
  let m13Lo : Nat → BitVec 20 := fun t => m20 t + ((evalBitsW src t 16 mRegBits).extractLsb' 8 8).zeroExtend 20
  let m13   : Nat → BitVec 20 := fun t => m13Hi t + m13Lo t
  let uTmp  : Nat → BitVec 13 := fun t => ((m13 t).extractLsb' 8 12).zeroExtend 13 + (tHiD1 t).zeroExtend 13
  let uOpt  : Nat → BitVec 13 := fun t => uTmp t + (tNzD1 t).zeroExtend 13
  fun t nid =>
    if nid < baseId then src t nid
    else if nid < baseId + 1  then (tNzComb t).getLsbD (nid - baseId)
    else if nid < baseId + 9  then (tHiD1 t).getLsbD (nid - (baseId + 1))
    else if nid < baseId + 10 then (tNzD1 t).getLsbD (nid - (baseId + 9))
    else if nid < baseId + 30 then (m13Hi t).getLsbD (nid - (baseId + 10))
    else if nid < baseId + 50 then (m13Lo t).getLsbD (nid - (baseId + 30))
    else if nid < baseId + 70 then (m13 t).getLsbD (nid - (baseId + 50))
    else if nid < baseId + 83 then (uTmp t).getLsbD (nid - (baseId + 70))
    else if nid < baseId + 96 then (uOpt t).getLsbD (nid - (baseId + 83))
    else src t nid

/-- O(1) interval predicate for nets untouched by `mkMontBaseEnvRange baseM loOff`. -/
def montBaseKeepPred (baseM loOff nid : Nat) : Bool :=
  !(decide (baseM ≤ nid) && decide (nid < baseM + 156)) &&
  !(decide (loOff ≤ nid) && decide (nid < loOff + 16))

/-- Fast interval-based environment witness builder for Montgomery carry-only rewrite (`opt → base`),
    shared between `ntt_mod_mul_12b` (`baseM = 151, loOff = 346`) and `ntt_butterfly`
    (`baseM = 374, loOff = 807`). -/
private noncomputable def mkMontBaseEnvRange (baseM loOff : Nat)
    (tRegBits mRegBits tHiD1Bits tNzD1Bits : List Bit) (src : NetEnv) : NetEnv :=
  let hEx := hwMontUOpt_exists_base (evalBitsW src 0 8 tHiD1Bits)
               (evalBitsW src 0 1 tNzD1Bits) (evalBitsW src 0 16 mRegBits)
  let tD1_0 := hEx.choose
  let m0'   := hEx.choose_spec.choose
  let mVal : Nat → BitVec 16 := fun t => match t with | 0 => m0' | t' + 1 => evalBitsW src (t' + 1) 16 mRegBits
  let tD1  : Nat → BitVec 24 := fun t => match t with | 0 => tD1_0 | t' + 1 => evalBitsW src t' 24 tRegBits
  let m29  : Nat → BitVec 29 := fun t => (mVal t).zeroExtend 29
  let p1Mq : Nat → BitVec 29 := fun t => (m29 t <<< 12) - (m29 t <<< 9)
  let p2Mq : Nat → BitVec 29 := fun t => (m29 t <<< 8) - m29 t
  let mq   : Nat → BitVec 29 := fun t => p1Mq t - p2Mq t
  let tPlus : Nat → BitVec 29 := fun t => (tD1 t).zeroExtend 29 + mq t
  let tPlusLo : Nat → BitVec 16 := fun t => match t with | 0 => 0#16 | t' + 1 => (tPlus t').extractLsb' 0 16
  fun t nid =>
    if baseM ≤ nid && nid < baseM + 16 then (mVal t).getLsbD (nid - baseM)
    else if baseM + 16 ≤ nid && nid < baseM + 45 then (p1Mq t).getLsbD (nid - (baseM + 16))
    else if baseM + 45 ≤ nid && nid < baseM + 74 then (p2Mq t).getLsbD (nid - (baseM + 45))
    else if baseM + 74 ≤ nid && nid < baseM + 103 then (mq t).getLsbD (nid - (baseM + 74))
    else if baseM + 103 ≤ nid && nid < baseM + 127 then (tD1 t).getLsbD (nid - (baseM + 103))
    else if baseM + 127 ≤ nid && nid < baseM + 156 then (tPlus t).getLsbD (nid - (baseM + 127))
    else if loOff ≤ nid && nid < loOff + 16 then (tPlusLo t).getLsbD (nid - loOff)
    else src t nid

private theorem ite_true_of {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by simp [h]

private theorem ite_false_of {α : Sort _} {P : Prop} [Decidable P] {a b : α} (h : ¬P) :
    (if P then a else b) = b := by simp [h]

private theorem ite_band_true {α : Sort _} {P Q : Prop} [Decidable P] [Decidable Q] {a b : α}
    (hP : P) (hQ : Q) : (if (decide P && decide Q) = true then a else b) = a := by simp [hP, hQ]

private theorem ite_band_false {α : Sort _} {P Q : Prop} [Decidable P] [Decidable Q] {a b : α}
    (h : ¬(P ∧ Q)) : (if (decide P && decide Q) = true then a else b) = b := by simp [h]

/-- One-shot evaluation and agreement lemma for `mkMontBaseEnvRange`. -/
private theorem mkMontBaseEnvRange_evals (baseM loOff : Nat) (hSep : baseM + 156 ≤ loOff)
    (tRegBits mRegBits tHiD1Bits tNzD1Bits : List Bit) (src : NetEnv) :
    let e := mkMontBaseEnvRange baseM loOff tRegBits mRegBits tHiD1Bits tNzD1Bits src
    (∀ t nid, montBaseKeepPred baseM loOff nid = true → e t nid = src t nid) ∧
    (∀ t, evalBitsW e t 16 (freshNetBits baseM 16) =
          match t with
          | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 tHiD1Bits)
                   (evalBitsW src 0 1 tNzD1Bits) (evalBitsW src 0 16 mRegBits)).choose_spec.choose
          | t' + 1 => evalBitsW src (t' + 1) 16 mRegBits) ∧
    (∀ t, evalBitsW e t 29 (freshNetBits (baseM + 16) 29) =
          ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 12) -
          ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 9)) ∧
    (∀ t, evalBitsW e t 29 (freshNetBits (baseM + 45) 29) =
          ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 8) -
          (evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29) ∧
    (∀ t, evalBitsW e t 29 (freshNetBits (baseM + 74) 29) =
          evalBitsW e t 29 (freshNetBits (baseM + 16) 29) -
          evalBitsW e t 29 (freshNetBits (baseM + 45) 29)) ∧
    (∀ t, evalBitsW e t 24 (freshNetBits (baseM + 103) 24) =
          match t with
          | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 tHiD1Bits)
                   (evalBitsW src 0 1 tNzD1Bits) (evalBitsW src 0 16 mRegBits)).choose
          | t' + 1 => evalBitsW src t' 24 tRegBits) ∧
    (∀ t, evalBitsW e t 29 (freshNetBits (baseM + 127) 29) =
          (evalBitsW e t 24 (freshNetBits (baseM + 103) 24)).zeroExtend 29 +
          evalBitsW e t 29 (freshNetBits (baseM + 74) 29)) ∧
    (∀ t, evalBitsW e (t + 1) 16 (freshNetBits loOff 16) =
          (evalBitsW e t 29 (freshNetBits (baseM + 127) 29)).extractLsb' 0 16) := by
  intro e
  have hAgr : ∀ t nid, montBaseKeepPred baseM loOff nid = true → e t nid = src t nid := by
    intro t nid hk
    simp only [montBaseKeepPred, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not] at hk
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega)]
  have eM : ∀ t, evalBitsW e t 16 (freshNetBits baseM 16) =
      match t with
      | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 tHiD1Bits)
               (evalBitsW src 0 1 tNzD1Bits) (evalBitsW src 0 16 mRegBits)).choose_spec.choose
      | t' + 1 => evalBitsW src (t' + 1) 16 mRegBits := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_true (by omega) (by omega), show baseM + i - baseM = i by omega]
  have eP1 : ∀ t, evalBitsW e t 29 (freshNetBits (baseM + 16) 29) =
      ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 12) -
      ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 9) := by
    intro t; rw [eM t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show baseM + 16 + i - (baseM + 16) = i by omega]
  have eP2 : ∀ t, evalBitsW e t 29 (freshNetBits (baseM + 45) 29) =
      ((evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 <<< 8) -
      (evalBitsW e t 16 (freshNetBits baseM 16)).zeroExtend 29 := by
    intro t; rw [eM t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show baseM + 45 + i - (baseM + 45) = i by omega]
  have eMQ : ∀ t, evalBitsW e t 29 (freshNetBits (baseM + 74) 29) =
      evalBitsW e t 29 (freshNetBits (baseM + 16) 29) -
      evalBitsW e t 29 (freshNetBits (baseM + 45) 29) := by
    intro t; rw [eP1 t, eP2 t, eM t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_true (by omega) (by omega), show baseM + 74 + i - (baseM + 74) = i by omega]
  have eTD1 : ∀ t, evalBitsW e t 24 (freshNetBits (baseM + 103) 24) =
      match t with
      | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 tHiD1Bits)
               (evalBitsW src 0 1 tNzD1Bits) (evalBitsW src 0 16 mRegBits)).choose
      | t' + 1 => evalBitsW src t' 24 tRegBits := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show baseM + 103 + i - (baseM + 103) = i by omega]
  have eTP : ∀ t, evalBitsW e t 29 (freshNetBits (baseM + 127) 29) =
      (evalBitsW e t 24 (freshNetBits (baseM + 103) 24)).zeroExtend 29 +
      evalBitsW e t 29 (freshNetBits (baseM + 74) 29) := by
    intro t; rw [eTD1 t, eMQ t, eP1 t, eP2 t, eM t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show baseM + 127 + i - (baseM + 127) = i by omega]
  have eTPLo : ∀ t, evalBitsW e (t + 1) 16 (freshNetBits loOff 16) =
      (evalBitsW e t 29 (freshNetBits (baseM + 127) 29)).extractLsb' 0 16 := by
    intro t; rw [eTP t, eTD1 t, eMQ t, eP1 t, eP2 t, eM t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontBaseEnvRange]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_true (by omega) (by omega), show loOff + i - loOff = i by omega]
  refine ⟨hAgr, eM, eP1, eP2, eMQ, eTD1, eTP, eTPLo⟩

/-- Extract `hwMontUOpt` from any valid `mlkem_modmul_opt` or `mlkem_butterfly_opt` Montgomery Stage-4 cells. -/
private theorem montOpt_uComb_eq (env : NetEnv) (t : Nat)
    (tRegBits mRegBits tNzCombBits tHiD1Bits tNzD1Bits m13HiBits m13LoBits m13Bits uTmpBits uCombOptBits uCombBits : List Bit)
    (hLenT : tRegBits.length = 24) (hLenM : mRegBits.length = 16)
    (hLenHi : tHiD1Bits.length = 8) (hLenNz : tNzD1Bits.length = 1)
    (hLenM13 : m13Bits.length = 20)
    (hNzC  : evalBitsW env t 1 tNzCombBits = evalReduceOr 1 (evalBitsW env t 16 (tRegBits.take 16)))
    (hHi   : evalBitsW env (t + 1) 8 tHiD1Bits = evalBitsW env t 8 (tRegBits.drop 16))
    (hNz   : evalBitsW env (t + 1) 1 tNzD1Bits = evalBitsW env t 1 tNzCombBits)
    (hM13H : evalBitsW env t 20 m13HiBits =
             evalBitsW env t 20 (shlBits 20 mRegBits 3) + evalBitsW env t 20 (shlBits 20 mRegBits 2))
    (hM13L : evalBitsW env t 20 m13LoBits =
             evalBitsW env t 20 (shlBits 20 mRegBits 0) + evalBitsW env t 20 (shlBits 20 (mRegBits.drop 8) 0))
    (hM13  : evalBitsW env t 20 m13Bits = evalBitsW env t 20 m13HiBits + evalBitsW env t 20 m13LoBits)
    (hUTmp : evalBitsW env t 13 uTmpBits =
             evalBitsW env t 13 (shlBits 13 (m13Bits.drop 8) 0) + evalBitsW env t 13 (shlBits 13 tHiD1Bits 0))
    (hUOpt : evalBitsW env t 13 uCombOptBits =
             evalBitsW env t 13 uTmpBits + evalBitsW env t 13 (shlBits 13 tNzD1Bits 0))
    (hUReg : evalBitsW env (t + 1) 13 uCombBits = evalBitsW env t 13 uCombOptBits) :
    evalBitsW env (t + 1) 8 tHiD1Bits = (evalBitsW env t 24 tRegBits).extractLsb' 16 8 ∧
    evalBitsW env (t + 1) 1 tNzD1Bits = BitVec.ofBool ((evalBitsW env t 24 tRegBits).extractLsb' 0 16 != 0#16) ∧
    evalBitsW env (t + 1) 13 uCombBits =
      hwMontUOpt (evalBitsW env t 8 tHiD1Bits) (evalBitsW env t 1 tNzD1Bits) (evalBitsW env t 16 mRegBits) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hHi]
    have h := evalBitsW_drop_take env t 24 16 8 tRegBits hLenT (by omega)
    rw [List.take_of_length_le (by simp [hLenT])] at h; apply h
  · rw [hNz, hNzC, evalReduceOr]
    have h := evalBitsW_drop_take env t 24 0 16 tRegBits hLenT (by omega)
    simp only [List.drop_zero] at h
    rw [h]; simp [BitVec.zeroExtend, BitVec.setWidth_eq]
  · have hMHi := evalBitsW_drop_take env t 16 8 8 mRegBits hLenM (by omega)
    rw [List.take_of_length_le (by simp [hLenM])] at hMHi
    have hM13Hi := evalBitsW_drop_take env t 20 8 12 m13Bits hLenM13 (by omega)
    rw [List.take_of_length_le (by simp [hLenM13])] at hM13Hi
    have hM13DropLen : (m13Bits.drop 8).length = 12 := by simp [hLenM13]
    have hMDropLen : (mRegBits.drop 8).length = 8 := by simp [hLenM]
    rw [hUReg, hUOpt, hUTmp,
        evalBitsW_shlBits env t 13 (m13Bits.drop 8) 0,
        evalBitsW_shlBits env t 13 tHiD1Bits 0,
        evalBitsW_shlBits env t 13 tNzD1Bits 0,
        evalBitsW_zeroExtend env t 12 13 (m13Bits.drop 8) hM13DropLen (by omega),
        evalBitsW_zeroExtend env t 8 13 tHiD1Bits hLenHi (by omega),
        evalBitsW_zeroExtend env t 1 13 tNzD1Bits hLenNz (by omega),
        hM13Hi, hM13, hM13H, hM13L,
        evalBitsW_shlBits env t 20 mRegBits 3,
        evalBitsW_shlBits env t 20 mRegBits 2,
        evalBitsW_shlBits env t 20 mRegBits 0,
        evalBitsW_shlBits env t 20 (mRegBits.drop 8) 0,
        evalBitsW_zeroExtend env t 16 20 mRegBits hLenM (by omega),
        evalBitsW_zeroExtend env t 8 20 (mRegBits.drop 8) hMDropLen (by omega),
        hMHi]
    simp only [BitVec.shiftLeft_zero]
    rfl

/-- Prove validity of the 9 new Montgomery carry-only cells on `mkMontOptEnv`. -/
private theorem mkMontOptEnv_newCells_valid (baseId : Nat)
    (tRegBits tRegD1Bits mRegBits uCombBits : List Bit) (src : NetEnv)
    (hLenT : tRegBits.length = 24) (hLenM : mRegBits.length = 16)
    (hLT_T : bitsAll tRegBits (fun nid => decide (nid < baseId)) = true)
    (hLT_M : bitsAll mRegBits (fun nid => decide (nid < baseId)) = true)
    (hLT_U : bitsAll uCombBits (fun nid => decide (nid < baseId)) = true)
    (hUNext : ∀ t, evalBitsW src (t + 1) 13 uCombBits =
                   hwMontU (evalBitsW src t 24 tRegD1Bits) (evalBitsW src t 16 mRegBits))
    (hMNext : ∀ t, evalBitsW src (t + 1) 16 mRegBits = hwMontM (evalBitsW src t 24 tRegBits))
    (hDNext : ∀ t, evalBitsW src (t + 1) 24 tRegD1Bits = evalBitsW src t 24 tRegBits) :
    let e := mkMontOptEnv baseId tRegBits tRegD1Bits mRegBits src
    let tNzCombBits  := freshNetBits baseId 1
    let tHiD1Bits    := freshNetBits (baseId + 1) 8
    let tNzD1Bits    := freshNetBits (baseId + 9) 1
    let m13HiBits    := freshNetBits (baseId + 10) 20
    let m13LoBits    := freshNetBits (baseId + 30) 20
    let m13Bits      := freshNetBits (baseId + 50) 20
    let uTmpBits     := freshNetBits (baseId + 70) 13
    let uCombOptBits := freshNetBits (baseId + 83) 13
    (∀ t, evalBitsW e t 1 tNzCombBits = evalReduceOr 1 (evalBitsW e t 16 (tRegBits.take 16))) ∧
    (∀ t, evalBitsW e (t + 1) 8 tHiD1Bits = evalBitsW e t 8 (tRegBits.drop 16)) ∧
    (∀ t, evalBitsW e (t + 1) 1 tNzD1Bits = evalBitsW e t 1 tNzCombBits) ∧
    (∀ t, evalBitsW e t 20 m13HiBits =
          evalBitsW e t 20 (shlBits 20 mRegBits 3) + evalBitsW e t 20 (shlBits 20 mRegBits 2)) ∧
    (∀ t, evalBitsW e t 20 m13LoBits =
          evalBitsW e t 20 (shlBits 20 mRegBits 0) + evalBitsW e t 20 (shlBits 20 (mRegBits.drop 8) 0)) ∧
    (∀ t, evalBitsW e t 20 m13Bits = evalBitsW e t 20 m13HiBits + evalBitsW e t 20 m13LoBits) ∧
    (∀ t, evalBitsW e t 13 uTmpBits =
          evalBitsW e t 13 (shlBits 13 (m13Bits.drop 8) 0) + evalBitsW e t 13 (shlBits 13 tHiD1Bits 0)) ∧
    (∀ t, evalBitsW e t 13 uCombOptBits =
          evalBitsW e t 13 uTmpBits + evalBitsW e t 13 (shlBits 13 tNzD1Bits 0)) ∧
    (∀ t, evalBitsW e (t + 1) 13 uCombBits = evalBitsW e t 13 uCombOptBits) := by
  intro e tNzCombBits tHiD1Bits tNzD1Bits m13HiBits m13LoBits m13Bits uTmpBits uCombOptBits
  have hAgr : ∀ t nid, decide (nid < baseId) = true → e t nid = src t nid := by
    intro t nid hlt; simp only [decide_eq_true_eq] at hlt; simp [e, mkMontOptEnv, hlt]
  have hEqT : ∀ t, evalBitsW e t 24 tRegBits = evalBitsW src t 24 tRegBits :=
    fun t => evalBitsW_of_agree hAgr hLT_T t
  have hEqM : ∀ t, evalBitsW e t 16 mRegBits = evalBitsW src t 16 mRegBits :=
    fun t => evalBitsW_of_agree hAgr hLT_M t
  have hEqU : ∀ t, evalBitsW e t 13 uCombBits = evalBitsW src t 13 uCombBits :=
    fun t => evalBitsW_of_agree hAgr hLT_U t
  have hNzC_v : ∀ t, evalBitsW e t 1 tNzCombBits =
      BitVec.ofBool ((evalBitsW src t 24 tRegBits).extractLsb' 0 16 != 0#16) := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_true_of (by omega), show baseId + i - baseId = i by omega]
  have hHi_v : ∀ t, evalBitsW e t 8 tHiD1Bits =
      match t with
      | 0 => (hwMontU_exists_opt (evalBitsW src 0 24 tRegD1Bits) (evalBitsW src 0 16 mRegBits)).choose
      | t' + 1 => (evalBitsW src t' 24 tRegBits).extractLsb' 16 8 := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId + 1 + i - (baseId + 1) = i by omega]
  have hNz_v : ∀ t, evalBitsW e t 1 tNzD1Bits =
      match t with
      | 0 => (hwMontU_exists_opt (evalBitsW src 0 24 tRegD1Bits) (evalBitsW src 0 16 mRegBits)).choose_spec.choose
      | t' + 1 => BitVec.ofBool ((evalBitsW src t' 24 tRegBits).extractLsb' 0 16 != 0#16) := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId + 9 + i - (baseId + 9) = i by omega]
  have hM13H_v : ∀ t, evalBitsW e t 20 m13HiBits =
      ((evalBitsW src t 16 mRegBits).zeroExtend 20 <<< 3) +
      ((evalBitsW src t 16 mRegBits).zeroExtend 20 <<< 2) := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_true_of (by omega), show baseId + 10 + i - (baseId + 10) = i by omega]
  have hM13L_v : ∀ t, evalBitsW e t 20 m13LoBits =
      (evalBitsW src t 16 mRegBits).zeroExtend 20 +
      ((evalBitsW src t 16 mRegBits).extractLsb' 8 8).zeroExtend 20 := by
    intro t; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_false_of (by omega), ite_true_of (by omega), show baseId + 30 + i - (baseId + 30) = i by omega]
  have hM13_v : ∀ t, evalBitsW e t 20 m13Bits =
      evalBitsW e t 20 m13HiBits + evalBitsW e t 20 m13LoBits := by
    intro t; rw [hM13H_v t, hM13L_v t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId + 50 + i - (baseId + 50) = i by omega]
  have hUTmp_v : ∀ t, evalBitsW e t 13 uTmpBits =
      ((evalBitsW e t 20 m13Bits).extractLsb' 8 12).zeroExtend 13 +
      (evalBitsW e t 8 tHiD1Bits).zeroExtend 13 := by
    intro t; rw [hM13_v t, hM13H_v t, hM13L_v t, hHi_v t]; apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId + 70 + i - (baseId + 70) = i by omega]
  have hUOpt_v : ∀ t, evalBitsW e t 13 uCombOptBits =
      evalBitsW e t 13 uTmpBits + (evalBitsW e t 1 tNzD1Bits).zeroExtend 13 := by
    intro t; rw [hUTmp_v t, hM13_v t, hM13H_v t, hM13L_v t, hHi_v t, hNz_v t]
    apply evalBitsW_freshNetBits; intro i hi
    dsimp only [e, mkMontOptEnv]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_true_of (by omega), show baseId + 83 + i - (baseId + 83) = i by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_, hM13_v, ?_, ?_, ?_⟩
  · intro t; rw [hNzC_v t, evalReduceOr]
    have h := evalBitsW_drop_take e t 24 0 16 tRegBits hLenT (by omega)
    simp only [List.drop_zero] at h
    rw [h, hEqT t]; simp [BitVec.zeroExtend, BitVec.setWidth_eq]
  · intro t; rw [hHi_v (t + 1)]
    have h := evalBitsW_drop_take e t 24 16 8 tRegBits hLenT (by omega)
    rw [List.take_of_length_le (by simp [hLenT])] at h; rw [h, hEqT t]
  · intro t; rw [hNz_v (t + 1), hNzC_v t]
  · intro t
    rw [hM13H_v t, evalBitsW_shlBits, evalBitsW_shlBits,
        evalBitsW_zeroExtend e t 16 20 mRegBits hLenM (by omega), hEqM t]
  · intro t
    rw [hM13L_v t, evalBitsW_shlBits, evalBitsW_shlBits,
        evalBitsW_zeroExtend e t 16 20 mRegBits hLenM (by omega),
        evalBitsW_zeroExtend e t 8 20 (mRegBits.drop 8) (by simp [hLenM]) (by omega)]
    have hMHi := evalBitsW_drop_take e t 16 8 8 mRegBits hLenM (by omega)
    rw [List.take_of_length_le (by simp [hLenM])] at hMHi
    rw [hMHi, hEqM t]; simp [BitVec.shiftLeft_zero]
  · intro t
    rw [hUTmp_v t, evalBitsW_shlBits, evalBitsW_shlBits,
        evalBitsW_zeroExtend e t 12 13 (m13Bits.drop 8) (by simp [m13Bits, freshNetBits]) (by omega),
        evalBitsW_zeroExtend e t 8 13 tHiD1Bits (by simp [tHiD1Bits, freshNetBits]) (by omega)]
    have hM13Hi := evalBitsW_drop_take e t 20 8 12 m13Bits (by simp [m13Bits, freshNetBits]) (by omega)
    rw [List.take_of_length_le (by simp [m13Bits, freshNetBits])] at hM13Hi
    rw [hM13Hi]; simp [BitVec.shiftLeft_zero]
  · intro t
    rw [hUOpt_v t, evalBitsW_shlBits,
        evalBitsW_zeroExtend e t 1 13 tNzD1Bits (by simp [tNzD1Bits, freshNetBits]) (by omega)]
    simp [BitVec.shiftLeft_zero]
  · intro t; rw [hEqU (t + 1), hUNext t, hUOpt_v t, hUTmp_v t, hM13_v t, hM13H_v t, hM13L_v t, hHi_v t, hNz_v t]
    cases t with
    | zero =>
      symm
      apply (hwMontU_exists_opt (evalBitsW src 0 24 tRegD1Bits) (evalBitsW src 0 16 mRegBits)).choose_spec.choose_spec
    | succ t' =>
      rw [hDNext t', hMNext t']
      symm
      apply hwMontUOpt_eq_hwMontU (evalBitsW src t' 24 tRegBits)

/-- Structural cell-validity adapters: prove bit-list equality purely on `List Bit` by `rfl`
    without ever unfolding `evalBitsW` or `BitVec` arithmetic inside `change`/`isDefEq`. -/
private theorem valid_bin_eq {env : NetEnv} {op : BinaryOp} {wA wB wY : Nat}
    {name : String} {aRaw bRaw yRaw : List Bit} (a b y : List Bit)
    (ha : aRaw = a := by rfl) (hb : bRaw = b := by rfl) (hy : yRaw = y := by rfl)
    (h : ∀ t, evalBitsW env t wY y =
              evalBinaryOp op false false wY (evalBitsW env t wA a) (evalBitsW env t wB b)) :
    cellValid env ⟨name, .binary op false false wA wB wY aRaw bRaw yRaw⟩ := by
  subst ha hb hy; apply h

private theorem valid_mux_eq {env : NetEnv} {w : Nat}
    {name : String} {aRaw bRaw sRaw yRaw : List Bit} (a b s y : List Bit)
    (ha : aRaw = a := by rfl) (hb : bRaw = b := by rfl)
    (hs : sRaw = s := by rfl) (hy : yRaw = y := by rfl)
    (h : ∀ t, evalBitsW env t w y =
              evalMux (evalBitsW env t w a) (evalBitsW env t w b) (evalBitsW env t 1 s)) :
    cellValid env ⟨name, .mux w aRaw bRaw sRaw yRaw⟩ := by
  subst ha hb hs hy; apply h

private theorem valid_dff_eq {env : NetEnv} {w : Nat} {clkPol : Bool}
    {name : String} {clk dRaw qRaw : List Bit} (d q : List Bit)
    (hd : dRaw = d := by rfl) (hq : qRaw = q := by rfl)
    (h : ∀ t, evalBitsW env (t + 1) w q = evalBitsW env t w d) :
    cellValid env ⟨name, .dff w clkPol clk dRaw qRaw⟩ := by
  subst hd hq; apply h

#guard mlkem_modmul_base.nextFreeBitId == 370

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
/-- **Unconditional Bidirectional Cycle-Exact Wire Equivalence on Real Upstream `ntt_mod_mul_12b`:**
    `mlkem_modmul_base.toStreamModule ≃_sync mlkem_modmul_opt.toStreamModule`
    for ALL 12-bit inputs `0..4095` on EVERY cycle `t ≥ 0` (even with uninitialized power-on registers!). -/
theorem mlkem_modmul_equiv :
    mlkem_modmul_base.toStreamModule ≃_sync mlkem_modmul_opt.toStreamModule := by
  constructor
  · -- Direction 1: `base → opt`
    apply toStreamModule_syncRefines (hIface := by rfl)
    intro src hv
    obtain ⟨hUNext, hMNext, hDNext, _⟩ := mlkem_modmul_base_io_eqs src hv
    let baseId : Nat := 370
    let e := mkMontOptEnv baseId (mlkem_modmul_base.netBits "t_reg")
               (mlkem_modmul_base.netBits "t_reg_d1") (mlkem_modmul_base.netBits "m_reg") src
    have hAgr : ∀ t nid, decide (nid < baseId) = true → e t nid = src t nid := by
      intro t nid hlt; simp only [decide_eq_true_eq] at hlt; simp [e, mkMontOptEnv, hlt]
    have hNew := mkMontOptEnv_newCells_valid baseId
      (mlkem_modmul_base.netBits "t_reg") (mlkem_modmul_base.netBits "t_reg_d1")
      (mlkem_modmul_base.netBits "m_reg") (mlkem_modmul_base.netBits "u_comb") src
      rfl rfl (by decide) (by decide) (by decide) hUNext hMNext hDNext
    let m1 := maskExcept 20 [0, 1, 2, 3, 4, 5, 6, 7, 19]
    let m2 := maskExcept 17 [4, 5, 6, 7, 11, 13]
    let newCells : List Cell := [
      mlkem_modmul_opt.cells[0], mlkem_modmul_opt.cells[1], mlkem_modmul_opt.cells[2],
      mlkem_modmul_opt.cells[3], mlkem_modmul_opt.cells[4], mlkem_modmul_opt.cells[5],
      mlkem_modmul_opt.cells[6], mlkem_modmul_opt.cells[7], mlkem_modmul_opt.cells[19]
    ]
    have hValid : mlkem_modmul_opt.valid e := by
      refine ⟨(by intro p hp; cases hp), ?_⟩
      intro c hc
      rcases cell_mem_mask_partition (m₂ := mlkem_modmul_base) (p := fun nid => decide (nid < baseId)) m1 m2 newCells
          rfl rfl (by decide) rfl hc with ⟨hBits, hInBase⟩ | hSpec
      · rw [cellValid_of_agree hAgr hBits]; apply hv.2 c hInBase
      · simp only [newCells, List.mem_cons, List.not_mem_nil, or_false] at hSpec
        rcases hSpec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro t; simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
            BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew.2.2.2.2.2.1 t
        · intro t; simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
            BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew.2.2.2.1 t
        · intro t; simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
            BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew.2.2.2.2.1 t
        · intro t; simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
            BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew.2.2.2.2.2.2.2.1 t
        · intro t; simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
            BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew.2.2.2.2.2.2.1 t
        · apply hNew.2.1
        · apply hNew.2.2.1
        · apply hNew.2.2.2.2.2.2.2.2
        · apply hNew.1
    refine ⟨e, hValid, ?_, ?_⟩
    · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)
    · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)
  · -- Direction 2: `opt → base`
    apply toStreamModule_syncRefines (hIface := by rfl)
    intro src hv
    have hSub5  := hv.cellAt 9   -- $ntt_mod_mul_12b.v:44$sub$5
    have hAdd7  := hv.cellAt 10  -- $ntt_mod_mul_12b.v:45$add$7
    have hSub8  := hv.cellAt 11  -- $ntt_mod_mul_12b.v:46$sub$8
    have hDff23 := hv.cellAt 15  -- $procdff$23
    have hNzC   := hv.cellAt 19  -- $reduce_or$t_nz
    have hHiD   := hv.cellAt 5   -- $dff$t_hi_d1
    have hNzD   := hv.cellAt 6   -- $dff$t_nz_d1
    have hM13H  := hv.cellAt 1   -- $add$m13_hi
    have hM13L  := hv.cellAt 2   -- $add$m13_lo
    have hM13   := hv.cellAt 0   -- $add$m13
    have hUTmp  := hv.cellAt 4   -- $add$u_tmp
    have hUOpt  := hv.cellAt 3   -- $add$u_comb_opt
    have hUReg  := hv.cellAt 7   -- $dff$u_reg
    have hMNextSrc : ∀ t, evalBitsW src (t + 1) 16 (mlkem_modmul_base.netBits "m_reg") =
        hwMontM (evalBitsW src t 24 (mlkem_modmul_base.netBits "t_reg")) := fun t => by
      have hm := montBase_mComb_eq src t (mlkem_modmul_base.netBits "t_reg")
        (mlkem_modmul_base.netBits "t_16") (mlkem_modmul_base.netBits "p1_m")
        (mlkem_modmul_base.netBits "p2_m") (mlkem_modmul_base.netBits "m_comb")
        rfl rfl (hSub5 t) (hAdd7 t) (hSub8 t)
      have hd : evalBitsW src (t + 1) 16 (mlkem_modmul_base.netBits "m_reg") =
                evalBitsW src t 16 (mlkem_modmul_base.netBits "m_comb") := hDff23 t
      rw [hd, hm]
    have hOptU : ∀ t,
        evalBitsW src (t + 1) 8 (mlkem_modmul_opt.netBits "t_hi_d1") =
          (evalBitsW src t 24 (mlkem_modmul_base.netBits "t_reg")).extractLsb' 16 8 ∧
        evalBitsW src (t + 1) 1 (mlkem_modmul_opt.netBits "t_nz_d1") =
          BitVec.ofBool ((evalBitsW src t 24 (mlkem_modmul_base.netBits "t_reg")).extractLsb' 0 16 != 0#16) ∧
        evalBitsW src (t + 1) 13 (mlkem_modmul_base.netBits "u_comb") =
          hwMontUOpt (evalBitsW src t 8 (mlkem_modmul_opt.netBits "t_hi_d1"))
                     (evalBitsW src t 1 (mlkem_modmul_opt.netBits "t_nz_d1"))
                     (evalBitsW src t 16 (mlkem_modmul_base.netBits "m_reg")) := by
      intro t
      apply montOpt_uComb_eq src t (mlkem_modmul_base.netBits "t_reg")
        (mlkem_modmul_base.netBits "m_reg") (mlkem_modmul_opt.netBits "t_nz_comb")
        (mlkem_modmul_opt.netBits "t_hi_d1") (mlkem_modmul_opt.netBits "t_nz_d1")
        (mlkem_modmul_opt.netBits "m13_hi") (mlkem_modmul_opt.netBits "m13_lo")
        (mlkem_modmul_opt.netBits "m13") (mlkem_modmul_opt.netBits "u_tmp")
        (mlkem_modmul_opt.netBits "u_comb_opt") (mlkem_modmul_base.netBits "u_comb")
        rfl rfl rfl rfl rfl (hNzC t) (hHiD t) (hNzD t) (hM13H t) (hM13L t) (hM13 t) (hUTmp t) (hUOpt t) (hUReg t)
    let tPlusLo := freshNetBits 346 16
    let e := mkMontBaseEnvRange 151 346
      (mlkem_modmul_base.netBits "t_reg") (mlkem_modmul_base.netBits "m_reg")
      (mlkem_modmul_opt.netBits "t_hi_d1") (mlkem_modmul_opt.netBits "t_nz_d1") src
    obtain ⟨hAgr, eM, eP1, eP2, eMQ, eTD1, eTP, eTPLo⟩ :=
      mkMontBaseEnvRange_evals 151 346 (by omega)
        (mlkem_modmul_base.netBits "t_reg") (mlkem_modmul_base.netBits "m_reg")
        (mlkem_modmul_opt.netBits "t_hi_d1") (mlkem_modmul_opt.netBits "t_nz_d1") src
    let keepPred : Nat → Bool := montBaseKeepPred 151 346
    let m1 := maskExcept 17 [4, 5, 6, 7, 11, 12, 13]
    let m2 := maskExcept 20 [0, 1, 2, 3, 4, 5, 6, 7, 15, 19]
    let oldCells : List Cell := [
      mlkem_modmul_base.cells[4], mlkem_modmul_base.cells[5], mlkem_modmul_base.cells[6],
      mlkem_modmul_base.cells[7], mlkem_modmul_base.cells[11], mlkem_modmul_base.cells[12],
      mlkem_modmul_base.cells[13]
    ]
    have hValid : mlkem_modmul_base.valid e := by
      refine ⟨(by intro p hp; cases hp), ?_⟩
      intro c hc
      rcases cell_mem_mask_partition (m₂ := mlkem_modmul_opt) (p := keepPred) m1 m2 oldCells
          rfl rfl (by decide) rfl hc with ⟨hBits, hInOpt⟩ | hSpec
      · rw [cellValid_of_agree hAgr hBits]; apply hv.2 c hInOpt
      · simp only [oldCells, List.mem_cons, List.not_mem_nil, or_false] at hSpec
        rcases hSpec with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · intro t
          simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                     BitVec.zeroExtend, BitVec.setWidth_eq]
          change evalBitsW e t 29 (freshNetBits (151 + 16) 29) =
                 evalBitsW e t 29 (shlBits 29 (freshNetBits 151 16) 12) -
                 evalBitsW e t 29 (shlBits 29 (freshNetBits 151 16) 9)
          rw [evalBitsW_shlBits, evalBitsW_shlBits,
              evalBitsW_zeroExtend e t 16 29 (freshNetBits 151 16) rfl (by omega)]
          apply eP1 t
        · intro t
          simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                     BitVec.zeroExtend, BitVec.setWidth_eq]
          change evalBitsW e t 29 (freshNetBits (151 + 45) 29) =
                 evalBitsW e t 29 (shlBits 29 (freshNetBits 151 16) 8) -
                 evalBitsW e t 29 (shlBits 29 (freshNetBits 151 16) 0)
          rw [evalBitsW_shlBits, evalBitsW_shlBits,
              evalBitsW_zeroExtend e t 16 29 (freshNetBits 151 16) rfl (by omega)]
          simp only [BitVec.shiftLeft_zero]; apply eP2 t
        · intro t
          simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                     BitVec.zeroExtend, BitVec.setWidth_eq]
          change evalBitsW e t 29 (freshNetBits (151 + 74) 29) =
                 evalBitsW e t 29 (freshNetBits (151 + 16) 29) -
                 evalBitsW e t 29 (freshNetBits (151 + 45) 29)
          apply eMQ t
        · intro t
          simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                     BitVec.zeroExtend, BitVec.setWidth_eq]
          change evalBitsW e t 29 (freshNetBits (151 + 127) 29) =
                 evalBitsW e t 29 (shlBits 29 (freshNetBits (151 + 103) 24) 0) +
                 evalBitsW e t 29 (freshNetBits (151 + 74) 29)
          rw [evalBitsW_shlBits,
              evalBitsW_zeroExtend e t 24 29 (freshNetBits (151 + 103) 24) rfl (by omega)]
          simp only [BitVec.shiftLeft_zero]; apply eTP t
        · intro t
          change evalBitsW e (t + 1) 29 (mlkem_modmul_base.netBits "t_plus_reg") =
                 evalBitsW e t 29 (freshNetBits (151 + 127) 29)
          have hSp := evalBitsW_append_split e (t + 1) 16 13 tPlusLo (mlkem_modmul_base.netBits "u_comb") rfl
          have hEq29 : evalBitsW e (t + 1) 29 (mlkem_modmul_base.netBits "t_plus_reg") =
              evalBitsW e (t + 1) (16 + 13) (tPlusLo ++ mlkem_modmul_base.netBits "u_comb") := rfl
          have hHiEq : evalBitsW e (t + 1) 13 (mlkem_modmul_base.netBits "u_comb") =
              (evalBitsW e t 29 (freshNetBits (151 + 127) 29)).extractLsb' 16 13 := by
            rw [evalBitsW_of_agree hAgr (by decide), (hOptU t).2.2, eTP t, eMQ t, eP1 t, eP2 t]
            change hwMontUOpt _ _ _ = hwMontU (evalBitsW e t 24 (freshNetBits (151 + 103) 24))
                                              (evalBitsW e t 16 (freshNetBits 151 16))
            rw [eTD1 t, eM t]
            cases t with
            | zero =>
              symm
              apply (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_modmul_opt.netBits "t_hi_d1"))
                       (evalBitsW src 0 1 (mlkem_modmul_opt.netBits "t_nz_d1"))
                       (evalBitsW src 0 16 (mlkem_modmul_base.netBits "m_reg"))).choose_spec.choose_spec
            | succ t' =>
              dsimp only
              rw [(hOptU t').1, (hOptU t').2.1, hMNextSrc t']
              apply hwMontUOpt_eq_hwMontU (evalBitsW src t' 24 (mlkem_modmul_base.netBits "t_reg"))
          apply BitVec.eq_of_getElem_eq; intro i hi
          rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, hEq29]
          by_cases h16 : i < 16
          · have h1 := congrArg (fun v => v.getLsbD i) hSp.1
            have h2 := congrArg (fun v => v.getLsbD i) (eTPLo t)
            simp only [BitVec.getLsbD_extractLsb', h16, decide_true, Bool.true_and, Nat.zero_add] at h1 h2
            apply h1.trans h2
          · have h1 := congrArg (fun v => v.getLsbD (i - 16)) hSp.2
            have h2 := congrArg (fun v => v.getLsbD (i - 16)) hHiEq
            simp only [BitVec.getLsbD_extractLsb', show i - 16 < 13 by omega, decide_true,
                       Bool.true_and, show 16 + (i - 16) = i by omega] at h1 h2
            apply h1.trans h2
        · intro t
          change evalBitsW e (t + 1) 16 (freshNetBits 151 16) =
                 evalBitsW e t 16 (mlkem_modmul_base.netBits "m_comb")
          rw [eM (t + 1), evalBitsW_of_agree hAgr (by decide)]; apply hDff23 t
        · intro t
          change evalBitsW e (t + 1) 24 (freshNetBits (151 + 103) 24) =
                 evalBitsW e t 24 (mlkem_modmul_base.netBits "t_reg")
          rw [eTD1 (t + 1), evalBitsW_of_agree hAgr (by decide)]
    refine ⟨e, hValid, ?_, ?_⟩
    · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)
    · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)

/-- Automatic transfer of the Mathlib `ZMod 3329` spec to `mlkem_modmul_opt` via `≃_sync`. -/
theorem mlkem_modmul_opt_zmod (env : NetEnv) (hv : mlkem_modmul_opt.valid env) (t : Nat)
    (ha : (mlkem_modmul_opt.portSig env "a_i" 12 t).toNat < 3329)
    (hb : (mlkem_modmul_opt.portSig env "b_i" 12 t).toNat < 3329) :
    (mlkem_modmul_opt.portSig env "r_o" 12 (t + 5)).toNat < 3329 ∧
    bvToFq (mlkem_modmul_opt.portSig env "r_o" 12 (t + 5)) =
      bvToFq (mlkem_modmul_opt.portSig env "a_i" 12 t) *
      bvToFq (mlkem_modmul_opt.portSig env "b_i" 12 t) * montR⁻¹ := by
  obtain ⟨eB, hvBS, hIn, hOut⟩ := mlkem_modmul_equiv.2.2 env (syncValid_toStreamModule.mpr hv)
  have hvB : mlkem_modmul_base.valid eB := syncValid_toStreamModule.mp hvBS
  have hA : mlkem_modmul_base.portSig eB "a_i" 12 = mlkem_modmul_opt.portSig env "a_i" 12 :=
    portIn_portSig_eq mlkem_modmul_opt mlkem_modmul_base env eB "a_i" 12 rfl rfl rfl hIn
  have hB : mlkem_modmul_base.portSig eB "b_i" 12 = mlkem_modmul_opt.portSig env "b_i" 12 :=
    portIn_portSig_eq mlkem_modmul_opt mlkem_modmul_base env eB "b_i" 12 rfl rfl rfl hIn
  have hR : mlkem_modmul_base.portSig eB "r_o" 12 = mlkem_modmul_opt.portSig env "r_o" 12 :=
    portOut_portSig_eq mlkem_modmul_opt mlkem_modmul_base env eB "r_o" 12 rfl rfl rfl hOut
  rw [← hA] at ha; rw [← hB] at hb; rw [← hA, ← hB, ← hR]
  apply mlkem_modmul_base_zmod eB hvB t ha hb

/-! ### Part 4B: Unconditional Bidirectional `≃_sync` on Full Upstream `ntt_butterfly` (70 → 68 cells) -/

#guard mlkem_butterfly_base.nextFreeBitId == 825
#guard mlkem_butterfly_opt.netBits "shared_add_b" == freshNetBits 921 12

private theorem bf_dir1_partition {c : Cell} (hc : c ∈ mlkem_butterfly_opt.cells) :
    (cellAllBits c (fun nid => decide (nid < 825)) = true ∧ c ∈ mlkem_butterfly_base.cells) ∨
    c ∈ [ mlkem_butterfly_opt.cells[0], mlkem_butterfly_opt.cells[37], mlkem_butterfly_opt.cells[38],
          mlkem_butterfly_opt.cells[39], mlkem_butterfly_opt.cells[59], mlkem_butterfly_opt.cells[60],
          mlkem_butterfly_opt.cells[61], mlkem_butterfly_opt.cells[62], mlkem_butterfly_opt.cells[63],
          mlkem_butterfly_opt.cells[64], mlkem_butterfly_opt.cells[65], mlkem_butterfly_opt.cells[66],
          mlkem_butterfly_opt.cells[67], mlkem_butterfly_opt.cells[68] ] :=
  cell_mem_mask_partition (m₂ := mlkem_butterfly_base) (p := fun nid => decide (nid < 825))
    (maskExcept 69 [0, 37, 38, 39, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68])
    (maskExcept 70 [34, 35, 36, 37, 42, 53, 54, 55, 56, 57, 58, 63, 64, 66, 68]) _
    rfl rfl (by decide) rfl hc

private def bfDir2KeepPred (nid : Nat) : Bool :=
  (!(decide (605 ≤ nid) && decide (nid < 629)) &&
   !(decide (745 ≤ nid) && decide (nid < 799))) &&
  montBaseKeepPred 374 807 nid

private theorem bf_dir2_partition {c : Cell} (hc : c ∈ mlkem_butterfly_base.cells) :
    (cellAllBits c bfDir2KeepPred = true ∧ c ∈ mlkem_butterfly_opt.cells) ∨
    c ∈ [ mlkem_butterfly_base.cells[34], mlkem_butterfly_base.cells[35],
          mlkem_butterfly_base.cells[36], mlkem_butterfly_base.cells[37],
          mlkem_butterfly_base.cells[42], mlkem_butterfly_base.cells[53],
          mlkem_butterfly_base.cells[54], mlkem_butterfly_base.cells[55],
          mlkem_butterfly_base.cells[56], mlkem_butterfly_base.cells[57],
          mlkem_butterfly_base.cells[58], mlkem_butterfly_base.cells[62],
          mlkem_butterfly_base.cells[63], mlkem_butterfly_base.cells[64],
          mlkem_butterfly_base.cells[66], mlkem_butterfly_base.cells[68] ] :=
  cell_mem_mask_partition (m₂ := mlkem_butterfly_opt) (p := bfDir2KeepPred)
    (maskExcept 70 [34, 35, 36, 37, 42, 53, 54, 55, 56, 57, 58, 62, 63, 64, 66, 68])
    (maskExcept 69 [0, 37, 38, 39, 55, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68]) _
    rfl rfl (by decide) rfl hc

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem mlkem_butterfly_refines_opt :
    mlkem_butterfly_base.toStreamModule ⊑_sync mlkem_butterfly_opt.toStreamModule := by
  apply toStreamModule_syncRefines (hIface := by rfl)
  intro src hv
  obtain ⟨hUNext, hMNext, hDNext, hMux32Eq, _⟩ := mlkem_butterfly_base_eqs src hv
  let baseId1 : Nat := 825
  let baseId2 : Nat := 921
  let e1 := mkMontOptEnv baseId1 (mlkem_butterfly_base.netBits "u_mul.t_reg")
              (mlkem_butterfly_base.netBits "u_mul.t_reg_d1")
              (mlkem_butterfly_base.netBits "u_mul.m_reg") src
  -- Stage-6 fresh nets at `921 .. 959`
  let addBMux : Nat → BitVec 12 := fun t =>
    evalMux (evalBitsW src t 12 (freshNetBits 641 12))
            (evalBitsW src t 12 (freshNetBits 80 12))
            (evalBitsW src t 1 [Bit.net 4])
  let shSum : Nat → BitVec 13 := fun t =>
    (evalBitsW src t 12 (freshNetBits 249 12)).zeroExtend 13 + (addBMux t).zeroExtend 13
  let shGe  : Nat → BitVec 1  := fun t => evalGe false false 1 (shSum t) 3329#13
  let shSub : Nat → BitVec 13 := fun t => shSum t - 3329#13
  let e : NetEnv := fun t nid =>
    if nid < baseId2 then e1 t nid
    else if nid < baseId2 + 12 then (addBMux t).getLsbD (nid - baseId2)
    else if nid < baseId2 + 25 then (shSum t).getLsbD (nid - (baseId2 + 12))
    else if nid < baseId2 + 26 then (shGe t).getLsbD (nid - (baseId2 + 25))
    else if nid < baseId2 + 39 then (shSub t).getLsbD (nid - (baseId2 + 26))
    else e1 t nid
  have hAgr1 : ∀ t nid, decide (nid < baseId1) = true → e t nid = src t nid := by
    intro t nid hlt; simp only [decide_eq_true_eq] at hlt
    simp [e, e1, mkMontOptEnv, hlt, show nid < baseId2 by omega]
  have hAgr2 : ∀ t nid, decide (nid < baseId2) = true → e t nid = e1 t nid := by
    intro t nid hlt; simp only [decide_eq_true_eq] at hlt; simp [e, hlt]
  have hNew1 := mkMontOptEnv_newCells_valid baseId1
    (mlkem_butterfly_base.netBits "u_mul.t_reg") (mlkem_butterfly_base.netBits "u_mul.t_reg_d1")
    (mlkem_butterfly_base.netBits "u_mul.m_reg") (mlkem_butterfly_base.netBits "u_mul.u_comb") src
    rfl rfl (by decide) (by decide) (by decide) hUNext hMNext hDNext
  have hShB_v : ∀ t, evalBitsW e t 12 (freshNetBits baseId2 12) = addBMux t := by
    intro t; apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_false_of (by omega), ite_true_of (by omega), show baseId2 + i - baseId2 = i by omega]
  have hShSum_v : ∀ t, evalBitsW e t 13 (freshNetBits (baseId2 + 12) 13) = shSum t := by
    intro t; apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId2 + 12 + i - (baseId2 + 12) = i by omega]
  have hShGe_v : ∀ t, evalBitsW e t 1 (freshNetBits (baseId2 + 25) 1) = shGe t := by
    intro t; apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_true_of (by omega),
        show baseId2 + 25 + i - (baseId2 + 25) = i by omega]
  have hShSub_v0 : ∀ t, evalBitsW e t 13 (freshNetBits (baseId2 + 26) 13) = shSub t := by
    intro t; apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega), ite_false_of (by omega),
        ite_true_of (by omega), show baseId2 + 26 + i - (baseId2 + 26) = i by omega]
  -- Abstract `e` as an opaque `NetEnv` so `whnf`/`change` never unfolds its definition inside `hValid`
  have hExE : ∃ e' : NetEnv,
      (∀ t nid, decide (nid < baseId1) = true → e' t nid = src t nid) ∧
      (∀ t nid, decide (nid < baseId2) = true → e' t nid = e1 t nid) ∧
      (∀ t, evalBitsW e' t 12 (freshNetBits baseId2 12) = addBMux t) ∧
      (∀ t, evalBitsW e' t 13 (freshNetBits (baseId2 + 12) 13) = shSum t) ∧
      (∀ t, evalBitsW e' t 1 (freshNetBits (baseId2 + 25) 1) = shGe t) ∧
      (∀ t, evalBitsW e' t 13 (freshNetBits (baseId2 + 26) 13) = shSub t) :=
    ⟨e, hAgr1, hAgr2, hShB_v, hShSum_v, hShGe_v, hShSub_v0⟩
  clear hAgr1 hAgr2 hShB_v hShSum_v hShGe_v hShSub_v0 e
  obtain ⟨e, hAgr1, hAgr2, hShB_v, hShSum_v, hShGe_v, hShSub_v⟩ := hExE
  have hValid : mlkem_butterfly_opt.valid e := by
    refine ⟨(by intro p hp; cases hp), ?_⟩
    intro c hc
    rcases bf_dir1_partition hc with ⟨hBits, hInBase⟩ | hSpec
    · rw [cellValid_of_agree hAgr1 hBits]; apply hv.2 c hInBase
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSpec
      rcases hSpec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 0: $add$shared_add_sum
        apply valid_bin_eq (freshNetBits 249 12 ++ [.zero])
          (freshNetBits baseId2 12 ++ [.zero]) (freshNetBits (baseId2 + 12) 13)
        intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [hShSum_v t, evalBitsW_append_zero e t 12 _ rfl, evalBitsW_append_zero e t 12 _ rfl,
            hShB_v t, evalBitsW_of_agree hAgr1 (by decide)]
      · -- 37: $ge$shared_add_ge
        apply valid_bin_eq (freshNetBits (baseId2 + 12) 13)
          (constBits 13 3329) (freshNetBits (baseId2 + 25) 1)
        intro t
        dsimp only [evalBinaryOp]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, hShSum_v t]
        apply hShGe_v t
      · -- 38: $mux$shared_add_b
        apply valid_mux_eq (freshNetBits 641 12) (freshNetBits 80 12)
          [Bit.net 4] (freshNetBits baseId2 12)
        intro t
        rw [hShB_v t, evalBitsW_of_agree hAgr1 (by decide), evalBitsW_of_agree hAgr1 (by decide),
            evalBitsW_of_agree hAgr1 (by decide)]
      · -- 39: $mux$shared_add_res
        apply valid_mux_eq ((freshNetBits (baseId2 + 12) 13).take 12)
          ((freshNetBits (baseId2 + 26) 13).take 12)
          (freshNetBits (baseId2 + 25) 1) (freshNetBits 629 12)
        intro t
        have hM32 : evalBitsW src t 12 (freshNetBits 629 12) =
            hwModAdd (evalBitsW src t 12 (freshNetBits 249 12)) (addBMux t) := hMux32Eq t
        rw [evalBitsW_of_agree hAgr1 (by decide),
            evalBitsW_take e t 13 12 _ (by omega), evalBitsW_take e t 13 12 _ (by omega),
            hShSum_v t, hShSub_v t, hShGe_v t, hM32]
        simp only [shGe, shSub, shSum, evalGe_unsigned, evalMux_ofBool, hwModAdd, decide_eq_true_eq]
      · -- 59: $sub$shared_add_sub
        apply valid_bin_eq (freshNetBits (baseId2 + 12) 13)
          (constBits 13 3329) (freshNetBits (baseId2 + 26) 13)
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, hShSum_v t]
        apply hShSub_v t
      · -- 60: u_mul.$add$m13
        rw [cellValid_of_agree hAgr2 (by decide)]; intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew1.2.2.2.2.2.1 t
      · -- 61: u_mul.$add$m13_hi
        rw [cellValid_of_agree hAgr2 (by decide)]; intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew1.2.2.2.1 t
      · -- 62: u_mul.$add$m13_lo
        rw [cellValid_of_agree hAgr2 (by decide)]; intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew1.2.2.2.2.1 t
      · -- 63: u_mul.$add$u_comb_opt
        rw [cellValid_of_agree hAgr2 (by decide)]; intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew1.2.2.2.2.2.2.2.1 t
      · -- 64: u_mul.$add$u_tmp
        rw [cellValid_of_agree hAgr2 (by decide)]; intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]; apply hNew1.2.2.2.2.2.2.1 t
      · -- 65: u_mul.$dff$t_hi_d1
        rw [cellValid_of_agree hAgr2 (by decide)]; apply hNew1.2.1
      · -- 66: u_mul.$dff$t_nz_d1
        rw [cellValid_of_agree hAgr2 (by decide)]; apply hNew1.2.2.1
      · -- 67: u_mul.$dff$u_reg
        rw [cellValid_of_agree hAgr2 (by decide)]; apply hNew1.2.2.2.2.2.2.2.2
      · -- 68: u_mul.$reduce_or$t_nz
        rw [cellValid_of_agree hAgr2 (by decide)]; apply hNew1.1
  refine ⟨e, hValid, ?_, ?_⟩
  · apply forall2_port_agree (fun t nid h => (hAgr1 t nid h).symm) (by decide)
  · apply forall2_port_agree (fun t nid h => (hAgr1 t nid h).symm) (by decide)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4096 in
private theorem mlkem_butterfly_opt_refines_base :
    mlkem_butterfly_opt.toStreamModule ⊑_sync mlkem_butterfly_base.toStreamModule := by
  apply toStreamModule_syncRefines (hIface := by rfl)
  intro src hv
  have hSub5   := hv.cellAt 32  -- $flatten\u_mul.$ntt_mod_mul_12b.v:44$sub$5
  have hAdd7   := hv.cellAt 33  -- $flatten\u_mul.$ntt_mod_mul_12b.v:45$add$7
  have hSub8   := hv.cellAt 34  -- $flatten\u_mul.$ntt_mod_mul_12b.v:46$sub$8
  have hDff190 := hv.cellAt 55  -- $procdff$190
  have hNzC    := hv.cellAt 68  -- u_mul.$reduce_or$t_nz
  have hHiD    := hv.cellAt 65  -- u_mul.$dff$t_hi_d1
  have hNzD    := hv.cellAt 66  -- u_mul.$dff$t_nz_d1
  have hM13H   := hv.cellAt 61  -- u_mul.$add$m13_hi
  have hM13L   := hv.cellAt 62  -- u_mul.$add$m13_lo
  have hM13    := hv.cellAt 60  -- u_mul.$add$m13
  have hUTmp   := hv.cellAt 64  -- u_mul.$add$u_tmp
  have hUOpt   := hv.cellAt 63  -- u_mul.$add$u_comb_opt
  have hUReg   := hv.cellAt 67  -- u_mul.$dff$u_reg
  have hShB    := hv.cellAt 38  -- $mux$shared_add_b
  have hShSum  := hv.cellAt 0   -- $add$shared_add_sum
  have hShGe   := hv.cellAt 37  -- $ge$shared_add_ge
  have hShSub  := hv.cellAt 59  -- $sub$shared_add_sub
  have hShRes  := hv.cellAt 39  -- $mux$shared_add_res
  have hMNextSrc : ∀ t, evalBitsW src (t + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") =
      hwMontM (evalBitsW src t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")) := fun t => by
    have hm := montBase_mComb_eq src t (mlkem_butterfly_base.netBits "u_mul.t_reg")
      (mlkem_butterfly_base.netBits "u_mul.t_16") (mlkem_butterfly_base.netBits "u_mul.p1_m")
      (mlkem_butterfly_base.netBits "u_mul.p2_m") (mlkem_butterfly_base.netBits "u_mul.m_comb")
      rfl rfl (hSub5 t) (hAdd7 t) (hSub8 t)
    have hd : evalBitsW src (t + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") =
              evalBitsW src t 16 (mlkem_butterfly_base.netBits "u_mul.m_comb") := hDff190 t
    rw [hd, hm]
  have hOptU : ∀ t,
      evalBitsW src (t + 1) 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1") =
        (evalBitsW src t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")).extractLsb' 16 8 ∧
      evalBitsW src (t + 1) 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1") =
        BitVec.ofBool ((evalBitsW src t 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")).extractLsb' 0 16 != 0#16) ∧
      evalBitsW src (t + 1) 13 (mlkem_butterfly_base.netBits "u_mul.u_comb") =
        hwMontUOpt (evalBitsW src t 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
                   (evalBitsW src t 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
                   (evalBitsW src t 16 (mlkem_butterfly_base.netBits "u_mul.m_reg")) := by
    intro t
    apply montOpt_uComb_eq src t (mlkem_butterfly_base.netBits "u_mul.t_reg")
      (mlkem_butterfly_base.netBits "u_mul.m_reg") (mlkem_butterfly_opt.netBits "u_mul.t_nz_comb")
      (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1") (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1")
      (mlkem_butterfly_opt.netBits "u_mul.m13_hi") (mlkem_butterfly_opt.netBits "u_mul.m13_lo")
      (mlkem_butterfly_opt.netBits "u_mul.m13") (mlkem_butterfly_opt.netBits "u_mul.u_tmp")
      (mlkem_butterfly_opt.netBits "u_mul.u_comb_opt") (mlkem_butterfly_base.netBits "u_mul.u_comb")
      rfl rfl rfl rfl rfl (hNzC t) (hHiD t) (hNzD t) (hM13H t) (hM13L t) (hM13 t) (hUTmp t) (hUOpt t) (hUReg t)
  have hSrcMuxOut : ∀ t, evalBitsW src t 12 (freshNetBits 629 12) =
      evalMux (hwModAdd (evalBitsW src t 12 (freshNetBits 249 12))
                        (evalBitsW src t 12 (freshNetBits 641 12)))
              (hwModAdd (evalBitsW src t 12 (freshNetBits 249 12))
                        (evalBitsW src t 12 (freshNetBits 80 12)))
              (evalBitsW src t 1 [Bit.net 4]) := by
    intro t
    have hMod := yosys_mod_add_eq src t (freshNetBits 249 12)
      (freshNetBits 921 12) (freshNetBits 933 13) (freshNetBits 947 13)
      (freshNetBits 629 12) (Bit.net 946)
      (by
        have h1 : evalBitsW src t 13 (freshNetBits 933 13) =
            evalBitsW src t 13 (freshNetBits 249 12 ++ [.zero]) +
            evalBitsW src t 13 (freshNetBits 921 12 ++ [.zero]) := hShSum t
        rw [h1, evalBitsW_append_zero src t 12 _ rfl, evalBitsW_append_zero src t 12 _ rfl])
      (by
        have h1 : evalBitsW src t 1 [Bit.net 946] =
            evalGe false false 1 (evalBitsW src t 13 (freshNetBits 933 13))
                                 (evalBitsW src t 13 (constBits 13 3329)) := hShGe t
        rw [h1, evalBitsW_of_const src t 13 (constBits 13 3329) rfl]; rfl)
      (by
        have h1 : evalBitsW src t 13 (freshNetBits 947 13) =
            evalBitsW src t 13 (freshNetBits 933 13) -
            evalBitsW src t 13 (constBits 13 3329) := hShSub t
        rw [h1, evalBitsW_of_const src t 13 (constBits 13 3329) rfl]; rfl)
      (by
        have h1 : evalBitsW src t 12 (freshNetBits 629 12) =
            evalMux (evalBitsW src t 12 ((freshNetBits 933 13).take 12))
                    (evalBitsW src t 12 ((freshNetBits 947 13).take 12))
                    (evalBitsW src t 1 [Bit.net 946]) := hShRes t
        rw [h1, evalBitsW_take src t 13 12 _ (by omega), evalBitsW_take src t 13 12 _ (by omega)])
    have hb : evalBitsW src t 12 (freshNetBits 921 12) =
        evalMux (evalBitsW src t 12 (freshNetBits 641 12))
                (evalBitsW src t 12 (freshNetBits 80 12))
                (evalBitsW src t 1 [Bit.net 4]) := hShB t
    rw [hMod, hb]; simp only [evalMux]; split_ifs <;> rfl
  -- Reconstruct both Montgomery Stage-4 (`374..529, 807..822`) and Stage-6 (`605..628, 745..798`) via O(1) intervals
  let tPlusLo := freshNetBits 807 16
  let eMont := mkMontBaseEnvRange 374 807
    (mlkem_butterfly_base.netBits "u_mul.t_reg") (mlkem_butterfly_base.netBits "u_mul.m_reg")
    (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1") (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1") src
  obtain ⟨hAgrMont, eMontM, eMontP1, eMontP2, eMontMQ, eMontTD1, eMontTP, eMontTPLo⟩ :=
    mkMontBaseEnvRange_evals 374 807 (by omega)
      (mlkem_butterfly_base.netBits "u_mul.t_reg") (mlkem_butterfly_base.netBits "u_mul.m_reg")
      (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1") (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1") src
  let sumA : Nat → BitVec 13 := fun t =>
    (evalBitsW src t 12 (freshNetBits 249 12)).zeroExtend 13 +
    (evalBitsW src t 12 (freshNetBits 641 12)).zeroExtend 13
  let geA  : Nat → BitVec 1  := fun t => evalGe false false 1 (sumA t) 3329#13
  let subA : Nat → BitVec 13 := fun t => sumA t - 3329#13
  let resA : Nat → BitVec 12 := fun t => hwModAdd (evalBitsW src t 12 (freshNetBits 249 12))
                                                  (evalBitsW src t 12 (freshNetBits 641 12))
  let sumB : Nat → BitVec 13 := fun t =>
    (evalBitsW src t 12 (freshNetBits 249 12)).zeroExtend 13 +
    (evalBitsW src t 12 (freshNetBits 80 12)).zeroExtend 13
  let geB  : Nat → BitVec 1  := fun t => evalGe false false 1 (sumB t) 3329#13
  let subB : Nat → BitVec 13 := fun t => sumB t - 3329#13
  let resB : Nat → BitVec 12 := fun t => hwModAdd (evalBitsW src t 12 (freshNetBits 249 12))
                                                  (evalBitsW src t 12 (freshNetBits 80 12))
  let bSumA := freshNetBits 745 13; let bSumB := freshNetBits 758 13
  let bGeA  := freshNetBits 771 1;  let bGeB  := freshNetBits 772 1
  let bSubA := freshNetBits 773 13; let bSubB := freshNetBits 786 13
  let bResA := freshNetBits 605 12; let bResB := freshNetBits 617 12
  let e : NetEnv := fun t nid =>
    if 605 ≤ nid && nid < 617 then (resA t).getLsbD (nid - 605)
    else if 617 ≤ nid && nid < 629 then (resB t).getLsbD (nid - 617)
    else if 745 ≤ nid && nid < 758 then (sumA t).getLsbD (nid - 745)
    else if 758 ≤ nid && nid < 771 then (sumB t).getLsbD (nid - 758)
    else if 771 ≤ nid && nid < 772 then (geA t).getLsbD (nid - 771)
    else if 772 ≤ nid && nid < 773 then (geB t).getLsbD (nid - 772)
    else if 773 ≤ nid && nid < 786 then (subA t).getLsbD (nid - 773)
    else if 786 ≤ nid && nid < 799 then (subB t).getLsbD (nid - 786)
    else eMont t nid
  let st6Keep : Nat → Bool := fun nid =>
    !(decide (605 ≤ nid) && decide (nid < 629)) &&
    !(decide (745 ≤ nid) && decide (nid < 799))
  have hAgrSt6 : ∀ t nid, st6Keep nid = true → e t nid = eMont t nid := by
    intro t nid hk
    simp only [st6Keep, Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
               decide_eq_false_iff_not] at hk
    dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega)]
  have hAgr : ∀ t nid, bfDir2KeepPred nid = true → e t nid = src t nid := by
    intro t nid hk
    simp only [bfDir2KeepPred, Bool.and_eq_true] at hk
    have hst : st6Keep nid = true := by
      simp only [st6Keep, Bool.and_eq_true]; refine ⟨hk.1.1, hk.1.2⟩
    rw [hAgrSt6 t nid hst]; apply hAgrMont t nid hk.2
  have eEqMont : ∀ a : List Bit, bitsAll a st6Keep = true →
      ∀ t w, evalBitsW e t w a = evalBitsW eMont t w a :=
    fun a ha t w => evalBitsW_of_agree hAgrSt6 ha t
  have eM : ∀ t, evalBitsW e t 16 (freshNetBits 374 16) =
      match t with
      | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
               (evalBitsW src 0 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
               (evalBitsW src 0 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))).choose_spec.choose
      | t' + 1 => evalBitsW src (t' + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg") := fun t => by
    rw [eEqMont _ (by decide)]; apply eMontM t
  have eP1 : ∀ t, evalBitsW e t 29 (freshNetBits (374 + 16) 29) =
      ((evalBitsW e t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 12) -
      ((evalBitsW e t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 9) := fun t => by
    rw [eEqMont _ (by decide), eEqMont _ (by decide)]; apply eMontP1 t
  have eP2 : ∀ t, evalBitsW e t 29 (freshNetBits (374 + 45) 29) =
      ((evalBitsW e t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 8) -
      (evalBitsW e t 16 (freshNetBits 374 16)).zeroExtend 29 := fun t => by
    rw [eEqMont _ (by decide), eEqMont _ (by decide)]; apply eMontP2 t
  have eMQ : ∀ t, evalBitsW e t 29 (freshNetBits (374 + 74) 29) =
      evalBitsW e t 29 (freshNetBits (374 + 16) 29) -
      evalBitsW e t 29 (freshNetBits (374 + 45) 29) := fun t => by
    rw [eEqMont _ (by decide), eEqMont _ (by decide), eEqMont _ (by decide)]; apply eMontMQ t
  have eTD1 : ∀ t, evalBitsW e t 24 (freshNetBits (374 + 103) 24) =
      match t with
      | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
               (evalBitsW src 0 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
               (evalBitsW src 0 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))).choose
      | t' + 1 => evalBitsW src t' 24 (mlkem_butterfly_base.netBits "u_mul.t_reg") := fun t => by
    rw [eEqMont _ (by decide)]; apply eMontTD1 t
  have eTP : ∀ t, evalBitsW e t 29 (freshNetBits (374 + 127) 29) =
      (evalBitsW e t 24 (freshNetBits (374 + 103) 24)).zeroExtend 29 +
      evalBitsW e t 29 (freshNetBits (374 + 74) 29) := fun t => by
    rw [eEqMont _ (by decide), eEqMont _ (by decide), eEqMont _ (by decide)]; apply eMontTP t
  have eTPLo : ∀ t, evalBitsW e (t + 1) 16 tPlusLo =
      (evalBitsW e t 29 (freshNetBits (374 + 127) 29)).extractLsb' 0 16 := fun t => by
    rw [eEqMont _ (by decide), eEqMont _ (by decide)]; apply eMontTPLo t
  have eResA : ∀ t, evalBitsW e t 12 bResA = resA t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_true (by omega) (by omega), show 605 + i - 605 = i by omega]
  have eResB : ∀ t, evalBitsW e t 12 bResB = resB t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_true (by omega) (by omega), show 617 + i - 617 = i by omega]
  have eSumA : ∀ t, evalBitsW e t 13 bSumA = sumA t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show 745 + i - 745 = i by omega]
  have eSumB : ∀ t, evalBitsW e t 13 bSumB = sumB t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_true (by omega) (by omega), show 758 + i - 758 = i by omega]
  have eGeA : ∀ t, evalBitsW e t 1 bGeA = geA t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_true (by omega) (by omega), show 771 + i - 771 = i by omega]
  have eGeB : ∀ t, evalBitsW e t 1 bGeB = geB t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_true (by omega) (by omega),
        show 772 + i - 772 = i by omega]
  have eSubA : ∀ t, evalBitsW e t 13 bSubA = subA t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_true (by omega) (by omega), show 773 + i - 773 = i by omega]
  have eSubB0 : ∀ t, evalBitsW e t 13 bSubB = subB t := fun t => by
    apply evalBitsW_freshNetBits; intro i hi; dsimp only [e]
    rw [ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_false (by omega), ite_band_false (by omega),
        ite_band_false (by omega), ite_band_true (by omega) (by omega), show 786 + i - 786 = i by omega]
  -- Abstract `e` as an opaque `NetEnv` so `whnf`/`change` never unfolds its definition inside `hValid`
  have hExE : ∃ e' : NetEnv,
      (∀ t nid, bfDir2KeepPred nid = true → e' t nid = src t nid) ∧
      (∀ t, evalBitsW e' t 16 (freshNetBits 374 16) =
          match t with
          | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
                   (evalBitsW src 0 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
                   (evalBitsW src 0 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))).choose_spec.choose
          | t' + 1 => evalBitsW src (t' + 1) 16 (mlkem_butterfly_base.netBits "u_mul.m_reg")) ∧
      (∀ t, evalBitsW e' t 29 (freshNetBits (374 + 16) 29) =
          ((evalBitsW e' t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 12) -
          ((evalBitsW e' t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 9)) ∧
      (∀ t, evalBitsW e' t 29 (freshNetBits (374 + 45) 29) =
          ((evalBitsW e' t 16 (freshNetBits 374 16)).zeroExtend 29 <<< 8) -
          (evalBitsW e' t 16 (freshNetBits 374 16)).zeroExtend 29) ∧
      (∀ t, evalBitsW e' t 29 (freshNetBits (374 + 74) 29) =
          evalBitsW e' t 29 (freshNetBits (374 + 16) 29) -
          evalBitsW e' t 29 (freshNetBits (374 + 45) 29)) ∧
      (∀ t, evalBitsW e' t 24 (freshNetBits (374 + 103) 24) =
          match t with
          | 0 => (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
                   (evalBitsW src 0 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
                   (evalBitsW src 0 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))).choose
          | t' + 1 => evalBitsW src t' 24 (mlkem_butterfly_base.netBits "u_mul.t_reg")) ∧
      (∀ t, evalBitsW e' t 29 (freshNetBits (374 + 127) 29) =
          (evalBitsW e' t 24 (freshNetBits (374 + 103) 24)).zeroExtend 29 +
          evalBitsW e' t 29 (freshNetBits (374 + 74) 29)) ∧
      (∀ t, evalBitsW e' (t + 1) 16 tPlusLo =
          (evalBitsW e' t 29 (freshNetBits (374 + 127) 29)).extractLsb' 0 16) ∧
      (∀ t, evalBitsW e' t 12 bResA = resA t) ∧
      (∀ t, evalBitsW e' t 12 bResB = resB t) ∧
      (∀ t, evalBitsW e' t 13 bSumA = sumA t) ∧
      (∀ t, evalBitsW e' t 13 bSumB = sumB t) ∧
      (∀ t, evalBitsW e' t 1 bGeA = geA t) ∧
      (∀ t, evalBitsW e' t 1 bGeB = geB t) ∧
      (∀ t, evalBitsW e' t 13 bSubA = subA t) ∧
      (∀ t, evalBitsW e' t 13 bSubB = subB t) :=
    ⟨e, hAgr, eM, eP1, eP2, eMQ, eTD1, eTP, eTPLo, eResA, eResB, eSumA, eSumB, eGeA, eGeB, eSubA, eSubB0⟩
  clear hAgrSt6 hAgr eEqMont eM eP1 eP2 eMQ eTD1 eTP eTPLo eResA eResB eSumA eSumB eGeA eGeB eSubA eSubB0 e
  obtain ⟨e, hAgr, eM, eP1, eP2, eMQ, eTD1, eTP, eTPLo, eResA, eResB, eSumA, eSumB, eGeA, eGeB, eSubA, eSubB⟩ := hExE
  have hValid : mlkem_butterfly_base.valid e := by
    refine ⟨(by intro p hp; cases hp), ?_⟩
    intro c hc
    rcases bf_dir2_partition hc with ⟨hBits, hInOpt⟩ | hSpec
    · rw [cellValid_of_agree hAgr hBits]; apply hv.2 c hInOpt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hSpec
      rcases hSpec with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · -- 34: $sub$12
        apply valid_bin_eq (shlBits 29 (freshNetBits 374 16) 12)
          (shlBits 29 (freshNetBits 374 16) 9) (freshNetBits (374 + 16) 29)
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_shlBits, evalBitsW_shlBits,
            evalBitsW_zeroExtend e t 16 29 (freshNetBits 374 16) rfl (by omega)]
        apply eP1 t
      · -- 35: $sub$14
        apply valid_bin_eq (shlBits 29 (freshNetBits 374 16) 8)
          (shlBits 29 (freshNetBits 374 16) 0) (freshNetBits (374 + 45) 29)
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_shlBits, evalBitsW_shlBits,
            evalBitsW_zeroExtend e t 16 29 (freshNetBits 374 16) rfl (by omega)]
        simp only [BitVec.shiftLeft_zero]; apply eP2 t
      · -- 36: $sub$15
        apply valid_bin_eq (freshNetBits (374 + 16) 29)
          (freshNetBits (374 + 45) 29) (freshNetBits (374 + 74) 29)
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        apply eMQ t
      · -- 37: $add$16
        apply valid_bin_eq (shlBits 29 (freshNetBits (374 + 103) 24) 0)
          (freshNetBits (374 + 74) 29) (freshNetBits (374 + 127) 29)
        intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_shlBits,
            evalBitsW_zeroExtend e t 24 29 (freshNetBits (374 + 103) 24) rfl (by omega)]
        simp only [BitVec.shiftLeft_zero]; apply eTP t
      · -- 42: $ternary$32
        apply valid_mux_eq bResA bResB [Bit.net 4] (freshNetBits 629 12)
        intro t
        rw [eResA t, eResB t, evalBitsW_of_agree hAgr (by decide), evalBitsW_of_agree hAgr (by decide)]
        apply hSrcMuxOut t
      · -- 53: $add$59
        apply valid_bin_eq (freshNetBits 249 12 ++ [.zero])
          (freshNetBits 641 12 ++ [.zero]) bSumA
        intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [eSumA t, evalBitsW_append_zero e t 12 _ rfl, evalBitsW_append_zero e t 12 _ rfl,
            evalBitsW_of_agree hAgr (by decide), evalBitsW_of_agree hAgr (by decide)]
      · -- 54: $add$80
        apply valid_bin_eq (freshNetBits 249 12 ++ [.zero])
          (freshNetBits 80 12 ++ [.zero]) bSumB
        intro t
        simp only [evalBinaryOp, evalAdd, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [eSumB t, evalBitsW_append_zero e t 12 _ rfl, evalBitsW_append_zero e t 12 _ rfl,
            evalBitsW_of_agree hAgr (by decide), evalBitsW_of_agree hAgr (by decide)]
      · -- 55: $ge$60
        apply valid_bin_eq bSumA (constBits 13 3329) bGeA
        intro t
        dsimp only [evalBinaryOp]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, eSumA t]; apply eGeA t
      · -- 56: $ge$81
        apply valid_bin_eq bSumB (constBits 13 3329) bGeB
        intro t
        dsimp only [evalBinaryOp]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, eSumB t]; apply eGeB t
      · -- 57: $sub$62
        apply valid_bin_eq bSumA (constBits 13 3329) bSubA
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, eSumA t]; apply eSubA t
      · -- 58: $sub$83
        apply valid_bin_eq bSumB (constBits 13 3329) bSubB
        intro t
        simp only [evalBinaryOp, evalSub, rtlilExt, Bool.false_eq_true, ↓reduceIte,
                   BitVec.zeroExtend, BitVec.setWidth_eq]
        rw [evalBitsW_of_const e t 13 (constBits 13 3329) rfl, eSumB t]; apply eSubB t
      · -- 62: $procdff$190
        apply valid_dff_eq (mlkem_butterfly_base.netBits "u_mul.m_comb") (freshNetBits 374 16)
        intro t
        rw [eM (t + 1), evalBitsW_of_agree hAgr (by decide)]; apply hDff190 t
      · -- 63: $procdff$191
        apply valid_dff_eq (mlkem_butterfly_base.netBits "u_mul.t_reg") (freshNetBits (374 + 103) 24)
        intro t
        rw [eTD1 (t + 1), evalBitsW_of_agree hAgr (by decide)]
      · -- 64: $procdff$192
        apply valid_dff_eq (freshNetBits (374 + 127) 29) (mlkem_butterfly_base.netBits "u_mul.t_plus_reg")
        intro t
        have hSp := evalBitsW_append_split e (t + 1) 16 13 tPlusLo (mlkem_butterfly_base.netBits "u_mul.u_comb") rfl
        have hEq29 : evalBitsW e (t + 1) 29 (mlkem_butterfly_base.netBits "u_mul.t_plus_reg") =
            evalBitsW e (t + 1) (16 + 13) (tPlusLo ++ mlkem_butterfly_base.netBits "u_mul.u_comb") := rfl
        have hHiEq : evalBitsW e (t + 1) 13 (mlkem_butterfly_base.netBits "u_mul.u_comb") =
            (evalBitsW e t 29 (freshNetBits (374 + 127) 29)).extractLsb' 16 13 := by
          rw [evalBitsW_of_agree hAgr (by decide), (hOptU t).2.2, eTP t, eMQ t, eP1 t, eP2 t]
          change hwMontUOpt _ _ _ = hwMontU (evalBitsW e t 24 (freshNetBits (374 + 103) 24))
                                            (evalBitsW e t 16 (freshNetBits 374 16))
          rw [eTD1 t, eM t]
          cases t with
          | zero =>
            symm
            apply (hwMontUOpt_exists_base (evalBitsW src 0 8 (mlkem_butterfly_opt.netBits "u_mul.t_hi_d1"))
                     (evalBitsW src 0 1 (mlkem_butterfly_opt.netBits "u_mul.t_nz_d1"))
                     (evalBitsW src 0 16 (mlkem_butterfly_base.netBits "u_mul.m_reg"))).choose_spec.choose_spec
          | succ t' =>
            dsimp only
            rw [(hOptU t').1, (hOptU t').2.1, hMNextSrc t']
            apply hwMontUOpt_eq_hwMontU (evalBitsW src t' 24 (mlkem_butterfly_base.netBits "u_mul.t_reg"))
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, hEq29]
        by_cases h16 : i < 16
        · have h1 := congrArg (fun v => v.getLsbD i) hSp.1
          have h2 := congrArg (fun v => v.getLsbD i) (eTPLo t)
          simp only [BitVec.getLsbD_extractLsb', h16, decide_true, Bool.true_and, Nat.zero_add] at h1 h2
          apply h1.trans h2
        · have h1 := congrArg (fun v => v.getLsbD (i - 16)) hSp.2
          have h2 := congrArg (fun v => v.getLsbD (i - 16)) hHiEq
          simp only [BitVec.getLsbD_extractLsb', show i - 16 < 13 by omega, decide_true,
                     Bool.true_and, show 16 + (i - 16) = i by omega] at h1 h2
          apply h1.trans h2
      · -- 66: $procmux$86
        apply valid_mux_eq (bSumB.take 12) (bSubB.take 12) bGeB bResB
        intro t
        rw [evalBitsW_take e t 13 12 _ (by omega), evalBitsW_take e t 13 12 _ (by omega),
            eSumB t, eSubB t, eGeB t, eResB t]
        simp only [geB, subB, resB, sumB, evalGe_unsigned, evalMux_ofBool, hwModAdd, decide_eq_true_eq]
      · -- 68: $procmux$92
        apply valid_mux_eq (bSumA.take 12) (bSubA.take 12) bGeA bResA
        intro t
        rw [evalBitsW_take e t 13 12 _ (by omega), evalBitsW_take e t 13 12 _ (by omega),
            eSumA t, eSubA t, eGeA t, eResA t]
        simp only [geA, subA, resA, sumA, evalGe_unsigned, evalMux_ofBool, hwModAdd, decide_eq_true_eq]
  refine ⟨e, hValid, ?_, ?_⟩
  · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)
  · apply forall2_port_agree (fun t nid h => (hAgr t nid h).symm) (by decide)

/-- **Unconditional Bidirectional Cycle-Exact Wire Equivalence on Real Upstream `ntt_butterfly`:**
    `mlkem_butterfly_base.toStreamModule ≃_sync mlkem_butterfly_opt.toStreamModule`
    for ALL inputs, ALL modes, and EVERY cycle `t ≥ 0` (ZERO assumptions on `rst_n` or `mode`!). -/
theorem mlkem_butterfly_equiv :
    mlkem_butterfly_base.toStreamModule ≃_sync mlkem_butterfly_opt.toStreamModule :=
  ⟨mlkem_butterfly_refines_opt, mlkem_butterfly_opt_refines_base⟩

/-- **Automatic Mathlib `ZMod 3329` Spec Transfer to `mlkem_butterfly_opt` (All 3 Hardware Modes):** -/
theorem mlkem_butterfly_opt_zmod (env : NetEnv) (hv : mlkem_butterfly_opt.valid env) (t : Nat)
    (hRst : ∀ k < 7, mlkem_butterfly_opt.portSig env "rst_n" 1 (t + k) = 1#1)
    (hVal : mlkem_butterfly_opt.portSig env "valid_i" 1 t = 1#1)
    (ha : (mlkem_butterfly_opt.portSig env "a_i" 12 t).toNat < 3329)
    (hb : (mlkem_butterfly_opt.portSig env "b_i" 12 t).toNat < 3329)
    (hz : (mlkem_butterfly_opt.portSig env "zeta_i" 12 t).toNat < 3329) :
    let aF := bvToFq (mlkem_butterfly_opt.portSig env "a_i" 12 t)
    let bF := bvToFq (mlkem_butterfly_opt.portSig env "b_i" 12 t)
    let ζ  := bvToFq (mlkem_butterfly_opt.portSig env "zeta_i" 12 t) * montR⁻¹
    let u  := mlkem_butterfly_opt.portSig env "out0" 12 (t + 7)
    let v  := mlkem_butterfly_opt.portSig env "out1" 12 (t + 7)
    mlkem_butterfly_opt.portSig env "valid_o" 1 (t + 7) = 1#1 ∧
    u.toNat < 3329 ∧ v.toNat < 3329 ∧
    (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 0#1 →
     mlkem_butterfly_opt.portSig env "mode" 1 (t + 1) = 0#1 →
     mlkem_butterfly_opt.portSig env "mode" 1 (t + 6) = 0#1 →
     (bvToFq u, bvToFq v) = ctButterfly ζ aF bF) ∧
    (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 0#1 →
     mlkem_butterfly_opt.portSig env "mode" 1 (t + 1) = 1#1 →
     mlkem_butterfly_opt.portSig env "mode" 1 (t + 6) = 1#1 →
     (bvToFq u, bvToFq v) = gsButterfly ζ aF bF) ∧
    (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 1#1 →
     bvToFq u = aF * ζ ∧ v = 0#12) := by
  obtain ⟨eB, hvBS, hIn, hOut⟩ := mlkem_butterfly_equiv.2.2 env (syncValid_toStreamModule.mpr hv)
  have hvB : mlkem_butterfly_base.valid eB := syncValid_toStreamModule.mp hvBS
  have hR := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "rst_n" 1 rfl rfl rfl hIn
  have hM := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "mode" 1 rfl rfl rfl hIn
  have hS := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "is_scale" 1 rfl rfl rfl hIn
  have hA := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "a_i" 12 rfl rfl rfl hIn
  have hB := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "b_i" 12 rfl rfl rfl hIn
  have hZ := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "zeta_i" 12 rfl rfl rfl hIn
  have hVi := portIn_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "valid_i" 1 rfl rfl rfl hIn
  have hVo := portOut_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "valid_o" 1 rfl rfl rfl hOut
  have hO0 := portOut_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "out0" 12 rfl rfl rfl hOut
  have hO1 := portOut_portSig_eq mlkem_butterfly_opt mlkem_butterfly_base env eB "out1" 12 rfl rfl rfl hOut
  rw [← hR] at hRst; rw [← hVi] at hVal; rw [← hA] at ha; rw [← hB] at hb; rw [← hZ] at hz
  rw [← hM, ← hS, ← hA, ← hB, ← hZ, ← hVo, ← hO0, ← hO1]
  apply mlkem_butterfly_base_zmod eB hvB t hRst hVal ha hb hz

/-- **End-to-End Hardware-to-Mathlib Polynomial CRT Theorem (`mlkem_butterfly_opt_poly_crt`):**
    Streaming the `k` coefficient pairs `(aᵢ, bᵢ)` of a polynomial `P = A + X^k · B ∈ 𝔽_3329[X]`
    through `mlkem_butterfly_opt` in Forward NTT mode (`mode = 0, is_scale = 0`) with Montgomery
    twiddle `z` (`ζ = z · R⁻¹`) yields the exact quotient-ring polynomials
    `P mod (X^k - C ζ)` and `P mod (X^k + C ζ)` in Mathlib's `Polynomial (ZMod 3329)`! -/
theorem mlkem_butterfly_opt_poly_crt (env : NetEnv) (hv : mlkem_butterfly_opt.valid env)
    (t₀ k : Nat) (z : BitVec 12) (hz : z.toNat < 3329)
    (hRst : ∀ j < k + 7, mlkem_butterfly_opt.portSig env "rst_n" 1 (t₀ + j) = 1#1)
    (hVal : ∀ i < k, mlkem_butterfly_opt.portSig env "valid_i" 1 (t₀ + i) = 1#1)
    (hSc  : ∀ i < k, mlkem_butterfly_opt.portSig env "is_scale" 1 (t₀ + i) = 0#1)
    (hMod : ∀ j < k + 7, mlkem_butterfly_opt.portSig env "mode" 1 (t₀ + j) = 0#1)
    (hZet : ∀ i < k, mlkem_butterfly_opt.portSig env "zeta_i" 12 (t₀ + i) = z)
    (hA   : ∀ i < k, (mlkem_butterfly_opt.portSig env "a_i" 12 (t₀ + i)).toNat < 3329)
    (hB   : ∀ i < k, (mlkem_butterfly_opt.portSig env "b_i" 12 (t₀ + i)).toNat < 3329) :
    let ζ : Fq := bvToFq z * montR⁻¹
    let A : Polynomial Fq := ∑ i ∈ Finset.range k, C (bvToFq (mlkem_butterfly_opt.portSig env "a_i" 12 (t₀ + i))) * X ^ i
    let B : Polynomial Fq := ∑ i ∈ Finset.range k, C (bvToFq (mlkem_butterfly_opt.portSig env "b_i" 12 (t₀ + i))) * X ^ i
    let U : Polynomial Fq := ∑ i ∈ Finset.range k, C (bvToFq (mlkem_butterfly_opt.portSig env "out0" 12 (t₀ + i + 7))) * X ^ i
    let V : Polynomial Fq := ∑ i ∈ Finset.range k, C (bvToFq (mlkem_butterfly_opt.portSig env "out1" 12 (t₀ + i + 7))) * X ^ i
    let P : Polynomial Fq := A + X ^ k * B
    Ideal.Quotient.mk (Ideal.span ({X ^ k - C ζ} : Set (Polynomial Fq))) P =
      Ideal.Quotient.mk (Ideal.span ({X ^ k - C ζ} : Set (Polynomial Fq))) U ∧
    Ideal.Quotient.mk (Ideal.span ({X ^ k + C ζ} : Set (Polynomial Fq))) P =
      Ideal.Quotient.mk (Ideal.span ({X ^ k + C ζ} : Set (Polynomial Fq))) V := by
  intro ζ A B U V P
  have hStep : ∀ i ∈ Finset.range k,
      bvToFq (mlkem_butterfly_opt.portSig env "out0" 12 (t₀ + i + 7)) =
        bvToFq (mlkem_butterfly_opt.portSig env "a_i" 12 (t₀ + i)) +
        ζ * bvToFq (mlkem_butterfly_opt.portSig env "b_i" 12 (t₀ + i)) ∧
      bvToFq (mlkem_butterfly_opt.portSig env "out1" 12 (t₀ + i + 7)) =
        bvToFq (mlkem_butterfly_opt.portSig env "a_i" 12 (t₀ + i)) -
        ζ * bvToFq (mlkem_butterfly_opt.portSig env "b_i" 12 (t₀ + i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have hZ := mlkem_butterfly_opt_zmod env hv (t₀ + i)
      (fun j hj => by rw [show t₀ + i + j = t₀ + (i + j) by omega]; apply hRst (i + j) (by omega))
      (hVal i hi) (hA i hi) (hB i hi) (by rw [hZet i hi]; apply hz)
    have hCT := hZ.2.2.2.1 (hSc i hi)
      (by rw [show t₀ + i + 1 = t₀ + (i + 1) by omega]; apply hMod (i + 1) (by omega))
      (by rw [show t₀ + i + 6 = t₀ + (i + 6) by omega]; apply hMod (i + 6) (by omega))
    simp only [ctButterfly, Prod.mk.injEq, hZet i hi] at hCT
    apply hCT
  have hU : U = A + C ζ * B := by
    simp only [U, A, B, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [(hStep i hi).1, map_add, map_mul]; ring
  have hV : V = A - C ζ * B := by
    simp only [V, A, B, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i hi
    rw [(hStep i hi).2, map_sub, map_mul]; ring
  rw [hU, hV]
  apply ctButterfly_poly_crt k ζ A B

/-! ## Part 5: Honest Width-Aware Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` -/

/-- Flip-flop timing parameters matching our synchronous standard-cell model. -/
def mlkemFFTiming : FFTiming where
  tSu    := 2
  tHd    := 1
  tCqMin := 1
  tCqMax := 3
  cq_le  := by omega

/-- Honest bit-width-aware cell timing model:
    - `$mul` (12×12): `[8, 22]` (matches Stage 2 being the balanced 54-level critical path)
    - `$add` / `$sub`: width-scaled (`≤ 14b: [1,3]`, `≤ 20b: [2,4]`, `> 20b: [3,6]`)
    - `$ge`: `[1, 3]`, `$reduce_or`: `[1, 2]`, `$mux` / `$not`: `[1, 1]`. -/
def mlkemTiming : CellTiming where
  combDelay := fun c =>
    match c.spec with
    | .binary .mul _ _ _ _ _ _ _ _  => (8, 22)
    | .binary .add _ _ _ _ wY _ _ _ => if wY ≤ 14 then (1, 3) else if wY ≤ 20 then (2, 4) else (3, 6)
    | .binary .sub _ _ _ _ wY _ _ _ => if wY ≤ 14 then (1, 3) else if wY ≤ 20 then (2, 4) else (3, 6)
    | .binary .ge  _ _ _ _ _ _ _ _  => (1, 3)
    | .unary .reduceOr _ _ _ _ _    => (1, 2)
    | .unary .not _ _ _ _ _         => (1, 1)
    | .mux _ _ _ _ _                => (1, 1)
    | _                             => (1, 2)
  regTiming := fun _ => mlkemFFTiming.toRegTiming

def mlkemInTiming : String → Option NetTiming
  | "clk" => none
  | _     => some (NetTiming.ofSyncInput 1 2)

def mlkemModMulOptCert     : STACert := sta_cert_eval% (computeSTA mlkem_modmul_opt mlkemTiming mlkemInTiming)
def mlkemModMulOptCombCert : STACert := sta_cert_eval% (computeCombCert mlkem_modmul_opt mlkemModMulOptCert)
def mlkemButterflyOptCert     : STACert := sta_cert_eval% (computeSTA mlkem_butterfly_opt mlkemTiming mlkemInTiming)
def mlkemButterflyOptCombCert : STACert := sta_cert_eval% (computeCombCert mlkem_butterfly_opt mlkemButterflyOptCert)

def mlkemButterflyOptOutTiming (name : String) : NetTiming :=
  computePortTiming mlkem_butterfly_opt mlkemButterflyOptCert name

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure for `mlkem_modmul_opt` at `period = 27` (Stage 2 `12×12 $mul` critical path). -/
theorem mlkem_modmul_opt_sta_ok :
    checkSTA mlkem_modmul_opt mlkemTiming 27 27 mlkemInTiming mlkemModMulOptCert = true :=
  checkSTA_of_fastCheckSTA mlkem_modmul_opt mlkemTiming 27 27 mlkemInTiming
    mlkemModMulOptCert mlkemModMulOptCombCert (by decide)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 8192 in
/-- Kernel-verified STA closure for the full 68-cell `mlkem_butterfly_opt` at `period = 27`. -/
theorem mlkem_butterfly_opt_sta_ok :
    checkSTA mlkem_butterfly_opt mlkemTiming 27 27 mlkemInTiming mlkemButterflyOptCert = true :=
  checkSTA_of_fastCheckSTA mlkem_butterfly_opt mlkemTiming 27 27 mlkemInTiming
    mlkemButterflyOptCert mlkemButterflyOptCombCert (by decide)

set_option maxRecDepth 4096 in
theorem mlkem_butterfly_opt_hold_ge1 : checkAllHoldGe1 mlkemButterflyOptCert = true := by decide

set_option maxRecDepth 4096 in
theorem mlkem_butterfly_opt_outputs_sta_ok :
    ∀ q ∈ mlkem_butterfly_opt.outputPorts,
      checkPortTiming mlkemButterflyOptCert q.bits (mlkemButterflyOptOutTiming q.name) = true := by
  decide

set_option maxRecDepth 4096 in
/-- **End-to-End Layer 3 → Layer 1 → Mathlib `ZMod 3329` Theorem on Real Upstream ML-KEM Butterfly (`mlkem_butterfly_opt`):**
    For ANY clock domain `clk` with `firstEdge ≥ 27`, `period ≥ 27` (allowing arbitrary clock jitter!)
    and ANY valid glitchy ns-scale execution `nsEnv` of `mlkem_butterfly_opt`:
    1. Sampling at `clk.edge k - 1` produces a valid Layer-1 execution `mlkem_butterfly_opt.valid env`.
    2. Sampling directly at `clk.edge k` coincides with `samplePreEdge` on `valid_o`, `out0`, `out1`.
    3. Every valid 7-cycle transaction computes the exact Mathlib `ZMod 3329` Forward CT,
       Inverse GS, or Final INTT Scaling specification! -/
theorem mlkem_butterfly_opt_timed_zmod
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 27 ≤ clk.firstEdge)
    (hPer   : 27 ≤ clk.period)
    (hTimed : mlkem_butterfly_opt.timedValid mlkemTiming clk nsEnv)
    (hIn    : SyncInputsValid mlkem_butterfly_opt clk mlkemInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    mlkem_butterfly_opt.valid env ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (mlkem_butterfly_opt.portBits "valid_o") =
          evalBits env k (mlkem_butterfly_opt.portBits "valid_o")) ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (mlkem_butterfly_opt.portBits "out0") =
          evalBits env k (mlkem_butterfly_opt.portBits "out0")) ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (mlkem_butterfly_opt.portBits "out1") =
          evalBits env k (mlkem_butterfly_opt.portBits "out1")) ∧
    ∀ t,
      (∀ k < 7, mlkem_butterfly_opt.portSig env "rst_n" 1 (t + k) = 1#1) →
      mlkem_butterfly_opt.portSig env "valid_i" 1 t = 1#1 →
      (mlkem_butterfly_opt.portSig env "a_i" 12 t).toNat < 3329 →
      (mlkem_butterfly_opt.portSig env "b_i" 12 t).toNat < 3329 →
      (mlkem_butterfly_opt.portSig env "zeta_i" 12 t).toNat < 3329 →
      let aF := bvToFq (mlkem_butterfly_opt.portSig env "a_i" 12 t)
      let bF := bvToFq (mlkem_butterfly_opt.portSig env "b_i" 12 t)
      let ζ  := bvToFq (mlkem_butterfly_opt.portSig env "zeta_i" 12 t) * montR⁻¹
      let u  := mlkem_butterfly_opt.portSig env "out0" 12 (t + 7)
      let v  := mlkem_butterfly_opt.portSig env "out1" 12 (t + 7)
      mlkem_butterfly_opt.portSig env "valid_o" 1 (t + 7) = 1#1 ∧
      u.toNat < 3329 ∧ v.toNat < 3329 ∧
      (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 0#1 →
       mlkem_butterfly_opt.portSig env "mode" 1 (t + 1) = 0#1 →
       mlkem_butterfly_opt.portSig env "mode" 1 (t + 6) = 0#1 →
       (bvToFq u, bvToFq v) = ctButterfly ζ aF bF) ∧
      (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 0#1 →
       mlkem_butterfly_opt.portSig env "mode" 1 (t + 1) = 1#1 →
       mlkem_butterfly_opt.portSig env "mode" 1 (t + 6) = 1#1 →
       (bvToFq u, bvToFq v) = gsButterfly ζ aF bF) ∧
      (mlkem_butterfly_opt.portSig env "is_scale" 1 t = 1#1 →
       bvToFq u = aF * ζ ∧ v = 0#12) := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction mlkem_butterfly_opt mlkemTiming clk
    mlkemInTiming mlkemButterflyOptCert nsEnv mlkem_butterfly_opt_sta_ok hFirst hPer hTimed hIn
  refine ⟨hValid,
          evalBits_sampleAtEdge_eq_samplePreEdge mlkem_butterfly_opt_sta_ok hFirst hPer
            mlkem_butterfly_opt_hold_ge1 hAll _ (by decide),
          evalBits_sampleAtEdge_eq_samplePreEdge mlkem_butterfly_opt_sta_ok hFirst hPer
            mlkem_butterfly_opt_hold_ge1 hAll _ (by decide),
          evalBits_sampleAtEdge_eq_samplePreEdge mlkem_butterfly_opt_sta_ok hFirst hPer
            mlkem_butterfly_opt_hold_ge1 hAll _ (by decide),
          fun t hRst hVal ha hb hz =>
            mlkem_butterfly_opt_zmod (samplePreEdge clk nsEnv) hValid t hRst hVal ha hb hz⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement (`mlkem_butterfly_opt` at `period ≥ 27`):** -/
theorem mlkem_butterfly_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 27 ≤ clk.firstEdge) (hPer : 27 ≤ clk.period) :
    toPrefixTimedModule mlkem_butterfly_opt mlkemTiming clk mlkemInTiming ⊑
    toLayer1PrefixSpec mlkem_butterfly_opt clk mlkemInTiming mlkemButterflyOptOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec mlkem_butterfly_opt mlkemTiming clk
    mlkemInTiming mlkemButterflyOptCert mlkemButterflyOptOutTiming mlkem_butterfly_opt_sta_ok
    hFirst hPer mlkem_butterfly_opt_outputs_sta_ok

/-! ## Part 6: Axiom Audit -/

#print axioms mlkem_zeta_primitive
#print axioms mlkem_mont_R_inv
#print axioms mlkem_scale_identities
#print axioms ct_gs_inverse
#print axioms ctButterfly_poly_crt
#print axioms gsButterfly_poly_crt_inv
#print axioms mlkem_poly_split_256
#print axioms hwMontUOpt_eq_hwMontU
#print axioms hwMontMul_spec
#print axioms kyber_benchmark_opt_zmod
#print axioms mlkem_modmul_base_zmod
#print axioms mlkem_butterfly_base_zmod
#print axioms mlkem_modmul_equiv
#print axioms mlkem_modmul_opt_zmod
#print axioms mlkem_butterfly_equiv
#print axioms mlkem_butterfly_opt_zmod
#print axioms mlkem_butterfly_opt_poly_crt
#print axioms mlkem_modmul_opt_sta_ok
#print axioms mlkem_butterfly_opt_sta_ok
#print axioms mlkem_butterfly_opt_timed_zmod
#print axioms mlkem_butterfly_opt_prefix_refines_layer1

end Graphiti.RTLIL.MlkemNttExample
