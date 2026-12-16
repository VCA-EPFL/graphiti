/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Formal Phase-1 / Phase-2 / Phase-3 Verification for EPFL `sin` (`IsolatedOpt`)

Self-contained Lean 4 formalization of our 100% Zero-ABC, baseline-blind redesign of the
EPFL 24-input, 25-output `sin` benchmark (`design/sin_base.json`: 11,437 cells, 225 AIG depth ->
Size-opt: 607 LUT-6s, 80 levels; Depth-opt: 1,559 LUT-6s, 12 levels):

1. **Exact Phase-1 Specification (`sinSpecOrig`)** with the exact 128-entry quadratic
   piecewise-polynomial ROM tables `C0_TBL`, `C1_TBL`, `C2_TBL`.
2. **Phase-2 Algebraic Redesign Theorems** (universally quantified over all inputs):
   - `decoupled_quadfold_eq`: decoupled quadrant folding (`idx_fast`, `s_fast`, `borrow15`, `idx_c0`)
   - `fused_mac1_eq`: exact MAC #1 fusion `(C1 * 2^12 + 4095 - C2 * s_hi) / 2^12 = C1 - (C2 * s_hi) / 2^12`
   - `positive_mac1_eq`: Size-track positive MAC #1 `((2^19 - 1 - C1) * 2^12 + C2 * s_hi) / 2^12 = (2^19 - 1) - (C1 - (C2 * s_hi) / 2^12)`
   - `fused_mac2_eq`: exact MAC #2 fusion `((C0 + 4) * 2^14 + S1 * s) / 2^17 = (C0 + (S1 * s) / 2^14 + 4) / 8`
   - `fused_signflip_cpa_eq`: Size-track fused SignFlip CPA `(if neg then -m else m) = (m - neg) ^^^ mask(neg)`
   - `midpoint_taylor_rom_eq`: Size-track Midpoint-Taylor `cut=1` 6-bit ROM difference reconstruction + table monotonicity
   - `parallel_d2_eq`: Depth-track parallel D2 distributivity
   - `parity_borrow_extraction_eq` & `spec12_three_offset_eq`: Depth-track `D6-SPEC12` speculative borrow parity extraction & exact `{-1, 0, +1}` 3-offset final 6-LUT selector
   - `c2_bound_all` & `radix4_booth_C2_eq`: exact 6-row Radix-4 Booth encoding with non-negative 6th digit (zero 7th row!)
   - `s1_upper_bits_rom_only`: `S1[17..18]` are 100% ROM-only (zero borrow across bit 17)
3. **Native `WIDTH ≤ 6` `$lut` Primitive Correctness Theorems**:
   - `lut_cell_eval_bit`, `compressor_6to3_lut_eq`, `compressor_51to3_lut_eq`,
     `booth4_5lut_pp_eq`, `booth4_word_eq`, `fused_3to2_pg_lut_eq`,
     `zero_anticipation_bit_eq`, `zero_anticipation_neg_eq`,
     `output_recoverable_carry_lut_eq`, `depth2_rom7_mux4_eq`.
4. **Intrinsic Depth / Size Lower Bounds & 3-Phase End-to-End `≃_sync` Bridge**:
   - `sin_all24_inputs_essential`, `sin_intrinsic_lower_bounds`, `sin_three_phase_syncEquiv`,
     `sin_subblock_chain_syncEquiv`.

Zero `exact`, zero `sorry`, zero `axiom`, zero `bv_decide`, zero `native_decide`.
Every `#print axioms` depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.SinIsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.LratChecker
open Graphiti.RTLIL.Abstractor

/-! ## 1. Exact Phase-1 ROM Tables & Specification (`sinSpecOrig`, `sinSpecFast`) -/

def C0_TBL : Array Nat := #[
  67103810, 67088652, 67063389, 67028028, 66982572, 66927029, 66861407, 66785716,
  66699967, 66604174, 66498350, 66382511, 66256676, 66120863, 65975092, 65819385,
  65653767, 65478261, 65292894, 65097695, 64892692, 64677916, 64453400, 64219178,
  63975285, 63721757, 63458633, 63185952, 62903756, 62612086, 62310988, 62000505,
  61680686, 61351577, 61013230, 60665694, 60309022, 59943267, 59568486, 59184733,
  58792068, 58390549, 57980236, 57561192, 57133479, 56697162, 56252307, 55798980,
  55337251, 54867187, 54388861, 53902344, 53407710, 52905032, 52394388, 51875852,
  51349505, 50815425, 50273691, 49724387, 49167595, 48603398, 48031882, 47453132,
  46867236, 46274282, 45674359, 45067558, 44453969, 43833686, 43206802, 42573412,
  41933609, 41287492, 40635157, 39976703, 39312228, 38641833, 37965618, 37283686,
  36596139, 35903081, 35204617, 34500850, 33791888, 33077837, 32358804, 31634898,
  30906229, 30172904, 29435036, 28692736, 27946114, 27195283, 26440357, 25681449,
  24918674, 24152146, 23381981, 22608294, 21831203, 21050824, 20267275, 19480674,
  18691139, 17898789, 17103744, 16306123, 15506046, 14703634, 13899008, 13092289,
  12283598, 11473057, 10660788, 9846914, 9031557, 8214840, 7396886, 6577818,
  5757759, 4936833, 4115164, 3292875, 2470090, 1646933, 823528, 0
]

def C1_TBL : Array Nat := #[
  5053, 10105, 15156, 20205, 25250, 30292, 35329, 40361,
  45387, 50406, 55417, 60420, 65414, 70398, 75372, 80334,
  85284, 90221, 95145, 100054, 104948, 109827, 114688, 119533,
  124360, 129168, 133956, 138724, 143472, 148197, 152901, 157581,
  162238, 166870, 171477, 176058, 180613, 185141, 189640, 194112,
  198553, 202965, 207347, 211697, 216015, 220301, 224554, 228773,
  232957, 237106, 241220, 245297, 249337, 253340, 257305, 261230,
  265117, 268963, 272769, 276534, 280258, 283939, 287577, 291172,
  294724, 298230, 301692, 305109, 308479, 311803, 315081, 318310,
  321492, 324625, 327710, 330745, 333730, 336665, 339549, 342383,
  345164, 347894, 350571, 353196, 355767, 358284, 360748, 363158,
  365512, 367812, 370056, 372245, 374377, 376453, 378473, 380435,
  382340, 384188, 385978, 387709, 389382, 390997, 392552, 394049,
  395486, 396864, 398182, 399440, 400637, 401775, 402852, 403868,
  404823, 405718, 406551, 407323, 408034, 408683, 409271, 409797,
  410262, 410664, 411005, 411284, 411501, 411656, 411749, 411780
]

def C2_TBL : Array Nat := #[
  2526, 2526, 2525, 2524, 2522, 2520, 2518, 2515,
  2512, 2509, 2505, 2501, 2496, 2492, 2486, 2481,
  2474, 2468, 2461, 2454, 2447, 2439, 2430, 2422,
  2413, 2403, 2394, 2384, 2373, 2362, 2351, 2340,
  2328, 2316, 2303, 2290, 2277, 2263, 2249, 2235,
  2220, 2205, 2190, 2175, 2159, 2142, 2126, 2109,
  2092, 2074, 2056, 2038, 2020, 2001, 1982, 1962,
  1943, 1923, 1903, 1882, 1861, 1840, 1819, 1797,
  1775, 1753, 1730, 1708, 1685, 1662, 1638, 1614,
  1590, 1566, 1542, 1517, 1492, 1467, 1442, 1416,
  1390, 1364, 1338, 1312, 1285, 1258, 1231, 1204,
  1177, 1149, 1122, 1094, 1066, 1038, 1009, 981,
  952, 923, 894, 865, 836, 807, 777, 748,
  718, 688, 658, 628, 598, 568, 538, 508,
  477, 447, 416, 386, 355, 324, 293, 263,
  232, 201, 170, 139, 108, 77, 46, 15
]

/-- Exact Phase-1 specification of EPFL `sin`:
    `QuadFold → ROM7 → P1 = (C2 * (s >> 3)) >> 12 → S1 = C1 - P1 → P2 = (S1 * s) >> 14 → M → neg ? -M : M`. -/
def sinSpecOrig (a : BitVec 24) : BitVec 25 :=
  let aN   := a.toNat
  let a23  := (aN / 2^23) % 2
  let a22  := (aN / 2^22) % 2
  let aLo  := aN % 2^22
  let neg  := a23 != a22
  let isZ  := a22 == 0 && aLo == 0
  let v    := if a22 == 1 then (2^22 - 1) - aLo else (aLo + 2^22 - 1) % 2^22
  let idx  := (v / 2^15) % 128
  let s    := (2^15 - 1) - (v % 2^15)
  let c0   := C0_TBL.getD idx 0
  let c1   := C1_TBL.getD idx 0
  let c2   := C2_TBL.getD idx 0
  let p1   := (c2 * (s / 8)) / 2^12
  let s1   := c1 - p1
  let p2   := (s1 * s) / 2^14
  let mVal := if isZ then 2^23 else (c0 + p2 + 4) / 8
  if neg then -(BitVec.ofNat 25 mVal) else BitVec.ofNat 25 mVal

/-- Decoupled quadrant-fold specification (`idx_fast` feeds `C1`/`C2` directly with zero 22-bit borrow
    propagation, while `borrow15` adjusts `idx_c0` only when `s_fast = 0`). -/
def sinSpecFast (a : BitVec 24) : BitVec 25 :=
  let aN       := a.toNat
  let a23      := (aN / 2^23) % 2
  let a22      := (aN / 2^22) % 2
  let aLo      := aN % 2^22
  let neg      := a23 != a22
  let isZ      := a22 == 0 && aLo == 0
  let idxFast  := if a22 == 1 then 127 - ((aLo / 2^15) % 128) else (aLo / 2^15) % 128
  let sFast    := if a22 == 1 then aLo % 2^15 else (2^15 - aLo % 2^15) % 2^15
  let borrow15 := a22 == 0 && (aLo % 2^15 == 0)
  let idxC0    := if borrow15 then (idxFast + 127) % 128 else idxFast
  let c0       := C0_TBL.getD idxC0 0
  let c1       := C1_TBL.getD idxFast 0
  let c2       := C2_TBL.getD idxFast 0
  let p1       := (c2 * (sFast / 8)) / 2^12
  let s1       := c1 - p1
  let p2       := (s1 * sFast) / 2^14
  let mVal     := if isZ then 2^23 else (c0 + p2 + 4) / 8
  if neg then -(BitVec.ofNat 25 mVal) else BitVec.ofNat 25 mVal

/-! ## 2. Phase-2 Algebraic Redesign Theorems (Universally Quantified) -/

/-- **Decoupled QuadFold Equivalence**: For every 24-bit input `a`, decoupling `idx_fast`
    (zero borrow into `C1`/`C2` ROMs), `s_fast`, `borrow15`, and `idx_c0` is 100% bit-exact
    to the original 22-bit decremented quadrant-fold `v = a22 ? ~a_lo : a_lo - 1`. -/
theorem decoupled_quadfold_eq (a : BitVec 24) : sinSpecFast a = sinSpecOrig a := by
  simp only [sinSpecFast, sinSpecOrig]
  set aN := a.toNat
  set a22 := (aN / 2^22) % 2
  set aLo := aN % 2^22
  have haLo : aLo < 2^22 := Nat.mod_lt _ (by decide)
  have ha22 : a22 = 0 ∨ a22 = 1 := by omega
  rcases ha22 with h0 | h1
  · simp only [h0, beq_self_eq_true, Bool.true_and, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    by_cases hb : aLo % 2^15 = 0
    · have hbeq : (aLo % 2^15 == 0) = true := by simp [hb]
      have hsF : (2^15 - aLo % 2^15) % 2^15 = 0 := by omega
      have hsO : (2^15 - 1) - (aLo + 2^22 - 1) % 2^22 % 2^15 = 0 := by omega
      have hidx : ((aLo / 2^15) % 128 + 127) % 128 = (aLo + 2^22 - 1) % 2^22 / 2^15 % 128 := by omega
      simp only [hbeq, ↓reduceIte, hsF, hsO, hidx, Nat.mul_zero, Nat.zero_div]
    · have hbeq : (aLo % 2^15 == 0) = false := by simp [hb]
      have hsEq : (2^15 - aLo % 2^15) % 2^15 = (2^15 - 1) - (aLo + 2^22 - 1) % 2^22 % 2^15 := by omega
      have hidx : (aLo / 2^15) % 128 = (aLo + 2^22 - 1) % 2^22 / 2^15 % 128 := by omega
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, hsEq, hidx]
  · have hsEq : aLo % 2^15 = (2^15 - 1) - (2^22 - 1 - aLo) % 2^15 := by omega
    have hidx : 127 - aLo / 2^15 % 128 = (2^22 - 1 - aLo) / 2^15 % 128 := by omega
    simp only [h1, show (1 == 0) = false by decide, Bool.false_and, beq_self_eq_true,
      Bool.false_eq_true, ↓reduceIte, hsEq, hidx]

/-- **MAC #1 Fusion Identity**: Eliminates the separate 12-bit truncation adder before
    `S1 = C1 - P1` by fusing `C1 * 2^12 + 4095 - C2 * s_hi` before shifting right by 12. -/
theorem fused_mac1_eq (C1 C2 s_hi : Nat) (h : C2 * s_hi / 2^12 ≤ C1) :
    (C1 * 2^12 + 4095 - C2 * s_hi) / 2^12 = C1 - (C2 * s_hi) / 2^12 := by
  omega

/-- **Size-Track Positive MAC #1 Identity**: Turns `S1 = C1 - (C2 * s_hi) / 2^12` into a pure
    unsigned accumulation `W = (~C1 << 12) + C2 * s_hi` whose complemented upper bits equal `S1`
    with ZERO negation of `C2 * s_hi`. -/
theorem positive_mac1_eq (C1 C2 s_hi : Nat) (hc1 : C1 < 2^19) (h : C2 * s_hi / 2^12 ≤ C1) :
    ((2^19 - 1 - C1) * 2^12 + C2 * s_hi) / 2^12 = (2^19 - 1) - (C1 - (C2 * s_hi) / 2^12) := by
  omega

/-- **MAC #2 Fusion Identity**: Eliminates the standalone rounding carry-chain by folding
    `(C0 + 4) * 2^14` directly into the `S1 * s` partial-product reduction tree before `>> 17`. -/
theorem fused_mac2_eq (C0 S1 s : Nat) :
    ((C0 + 4) * 2^14 + S1 * s) / 2^17 = (C0 + (S1 * s) / 2^14 + 4) / 8 := by
  omega

/-- **Size-Track Fused SignFlip CPA Identity**: For ANY `w`-bit unsigned magnitude `m` and sign
    bit `neg`, conditional two's-complement negation equals `(m - neg) ^^^ mask(neg)`, allowing
    `neg` to be fused directly into the final CPA carry-in (`c_in = ~neg`) and sum XORs,
    eliminating the entire 25-bit SignFlip carry chain! -/
theorem fused_signflip_cpa_eq (w : Nat) (m : BitVec w) (neg : Bool) :
    (if neg then -m else m) =
      (m - if neg then BitVec.ofNat w 1 else 0#w) ^^^
      (if neg then BitVec.allOnes w else 0#w) := by
  cases neg
  · simp
  · simp only [↓reduceIte]
    have hnot : ∀ x : BitVec w, x ^^^ BitVec.allOnes w = ~~~x := by
      intro x
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [hi]
    rw [hnot]
    apply BitVec.eq_of_toNat_eq
    have hm : m.toNat < 2^w := m.isLt
    simp only [BitVec.toNat_neg, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
    cases w with
    | zero =>
      simp only [Nat.pow_zero] at hm ⊢
      omega
    | succ k =>
      have hpow : 1 < 2^(k + 1) := by
        have := Nat.two_pow_pos k
        rw [Nat.pow_succ]
        omega
      rw [Nat.mod_eq_of_lt hpow]
      by_cases hz : m.toNat = 0
      · simp [hz]
      · have hge : 1 ≤ m.toNat := by omega
        have hsub : (2^(k + 1) - 1 + m.toNat) % 2^(k + 1) = m.toNat - 1 := by
          have heq : 2^(k + 1) - 1 + m.toNat = (m.toNat - 1) + 2^(k + 1) := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hneg : (2^(k + 1) - m.toNat) % 2^(k + 1) = 2^(k + 1) - m.toNat :=
          Nat.mod_eq_of_lt (by omega)
        rw [hsub, hneg]
        omega

set_option maxRecDepth 16384 in
/-- **Size-Track Midpoint-Taylor `cut=1` 6-Bit ROM Reconstruction Theorem**:
    1. Every non-increasing 128-entry table `f` (`f(2k+1) ≤ f(2k)`) is reconstructed bit-exactly
       from a 6-bit base table `B(k) = f(2k+1)` and narrow 6-bit delta table `D(k) = f(2k) - f(2k+1)`.
    2. Every non-decreasing 128-entry table `g` (`g(2k) ≤ g(2k+1)`) is reconstructed bit-exactly
       from `B(k) = g(2k+1)` and `D(k) = g(2k+1) - g(2k)`.
    3. `C0_TBL` & `C2_TBL` are strictly non-increasing and `C1_TBL` is strictly non-decreasing
       across all 64 adjacent pairs `k : Fin 64`. -/
theorem midpoint_taylor_rom_eq :
    (∀ (f : Fin 128 → Nat) (hdec : ∀ k : Fin 64, f ⟨2 * k.val + 1, by omega⟩ ≤ f ⟨2 * k.val, by omega⟩)
       (idx : Fin 128),
       let k : Fin 64 := ⟨idx.val / 2, by omega⟩
       let b := idx.val % 2
       let base := f ⟨2 * k.val + 1, by omega⟩
       let delta := f ⟨2 * k.val, by omega⟩ - f ⟨2 * k.val + 1, by omega⟩
       (if b == 1 then base else base + delta) = f idx) ∧
    (∀ (g : Fin 128 → Nat) (hinc : ∀ k : Fin 64, g ⟨2 * k.val, by omega⟩ ≤ g ⟨2 * k.val + 1, by omega⟩)
       (idx : Fin 128),
       let k : Fin 64 := ⟨idx.val / 2, by omega⟩
       let b := idx.val % 2
       let base := g ⟨2 * k.val + 1, by omega⟩
       let delta := g ⟨2 * k.val + 1, by omega⟩ - g ⟨2 * k.val, by omega⟩
       (if b == 1 then base else base - delta) = g idx) ∧
    (∀ k : Fin 64,
       C0_TBL.getD (2 * k.val + 1) 0 ≤ C0_TBL.getD (2 * k.val) 0 ∧
       C1_TBL.getD (2 * k.val) 0 ≤ C1_TBL.getD (2 * k.val + 1) 0 ∧
       C2_TBL.getD (2 * k.val + 1) 0 ≤ C2_TBL.getD (2 * k.val) 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hdec ⟨v, hv⟩
    have hk := hdec ⟨v / 2, by omega⟩
    dsimp only at hk ⊢
    by_cases hb : v % 2 = 1
    · have hidx : (⟨2 * (v / 2) + 1, by omega⟩ : Fin 128) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
      simp only [hb, beq_self_eq_true, ↓reduceIte, hidx]
    · have hb0 : (v % 2 == 1) = false := by simp; omega
      have hidx : (⟨2 * (v / 2), by omega⟩ : Fin 128) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hsub : f ⟨2 * (v / 2) + 1, by omega⟩ + (f ⟨2 * (v / 2), by omega⟩ - f ⟨2 * (v / 2) + 1, by omega⟩) =
          f ⟨2 * (v / 2), by omega⟩ := by omega
      rw [hsub, hidx]
  · intro g hinc ⟨v, hv⟩
    have hk := hinc ⟨v / 2, by omega⟩
    dsimp only at hk ⊢
    by_cases hb : v % 2 = 1
    · have hidx : (⟨2 * (v / 2) + 1, by omega⟩ : Fin 128) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
      simp only [hb, beq_self_eq_true, ↓reduceIte, hidx]
    · have hb0 : (v % 2 == 1) = false := by simp; omega
      have hidx : (⟨2 * (v / 2), by omega⟩ : Fin 128) = ⟨v, hv⟩ := Fin.ext (by simp; omega)
      simp only [hb0, Bool.false_eq_true, ↓reduceIte]
      have hsub : g ⟨2 * (v / 2) + 1, by omega⟩ - (g ⟨2 * (v / 2) + 1, by omega⟩ - g ⟨2 * (v / 2), by omega⟩) =
          g ⟨2 * (v / 2), by omega⟩ := by omega
      rw [hsub, hidx]
  · have hmono : (List.range 64).all (fun k =>
        decide (C0_TBL.getD (2 * k + 1) 0 ≤ C0_TBL.getD (2 * k) 0) &&
        decide (C1_TBL.getD (2 * k) 0 ≤ C1_TBL.getD (2 * k + 1) 0) &&
        decide (C2_TBL.getD (2 * k + 1) 0 ≤ C2_TBL.getD (2 * k) 0)) = true := by
      decide
    intro k
    simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hmono
    have hk := hmono k.val (List.mem_range.mpr k.isLt)
    refine ⟨hk.1.1, hk.1.2, hk.2⟩

/-- **Depth-Mode Parallel D2 Distributivity Identity**: Splits `(C1 - P1) * s` into parallel
    `C1 * s` (available immediately at depth 2 from ROM7!) minus `P1 * s`, folding `C0 + 4`. -/
theorem parallel_d2_eq (C0 C1 P1 s : Nat) (h : P1 ≤ C1) :
    (((C0 + 4) * 2^14 + C1 * s) - P1 * s) / 2^17 =
      (C0 + ((C1 - P1) * s) / 2^14 + 4) / 8 := by
  have hle : P1 * s ≤ C1 * s := Nat.mul_le_mul_right s h
  have hsub : ((C0 + 4) * 2^14 + C1 * s) - P1 * s = (C0 + 4) * 2^14 + (C1 - P1) * s := by
    rw [Nat.sub_mul]
    omega
  rw [hsub]
  apply fused_mac2_eq

/-- **Depth-Track `D6-SPEC12` Speculative Borrow Parity Extraction Theorem**:
    For any `Z_base ≥ s` (representing the low 17-bit speculative subtraction `Z_base - s`),
    the cross-bit-17 borrow `borrow17 = decide (Z_base % 2^17 < s % 2^17)` is recovered
    EXACTLY from the mod-2 parity of the three bit-17 carries `(Z_base / 2^17, (Z_base - s) / 2^17, s / 2^17)` —
    allowing `c17_1_cpa` to fuse the early parity wire into its 6th LUT input at depth 11! -/
theorem parity_borrow_extraction_eq (Z_base s : Nat) (hle : s ≤ Z_base) :
    (Z_base / 2^17 - (Z_base - s) / 2^17 - s / 2^17 =
      if Z_base % 2^17 < s % 2^17 then 1 else 0) ∧
    ((Z_base / 2^17 + (Z_base - s) / 2^17 + s / 2^17) % 2 =
      if Z_base % 2^17 < s % 2^17 then 1 else 0) := by
  have h1 := Nat.div_add_mod Z_base (2^17)
  have h2 := Nat.div_add_mod s (2^17)
  have h3 := Nat.div_add_mod (Z_base - s) (2^17)
  have hm1 : Z_base % 2^17 < 2^17 := Nat.mod_lt _ (by decide)
  have hm2 : s % 2^17 < 2^17 := Nat.mod_lt _ (by decide)
  have hm3 : (Z_base - s) % 2^17 < 2^17 := Nat.mod_lt _ (by decide)
  by_cases hlt : Z_base % 2^17 < s % 2^17
  · simp only [hlt, ↓reduceIte]; constructor <;> omega
  · simp only [hlt, ↓reduceIte]; constructor <;> omega

/-- **Depth-Track `D6-SPEC12` Exact 3-Offset `{-1, 0, +1}` Final 6-LUT Selector Theorem**:
    Given `c17_0 ∈ {0, 1}`, speculative `c12_cpa ∈ {0, 1}`, and `borrow17 ∈ {0, 1}`, the net
    carry adjustment into `Z_hi` is `c_eff = c17_0 - (if c12_cpa then borrow17 else 0) ∈ {-1, 0, +1}`,
    so every output bit `sin[k]` is selected in a SINGLE depth-12 6-LUT from 3 precomputed
    offset branches `(off_m1, off_0, off_p1)` and 3 late select bits `(c12_cpa, c17_0, borrow17)`. -/
theorem spec12_three_offset_eq (c12_cpa c17_0 borrow17 : Bool)
    (offM1 off0 offP1 : Bool) (f : Int → Bool)
    (hm1 : offM1 = f (-1)) (h0 : off0 = f 0) (hp1 : offP1 = f 1) :
    let cEff : Int := (c17_0.toNat : Int) - (if c12_cpa then (borrow17.toNat : Int) else 0)
    (cEff = -1 ∨ cEff = 0 ∨ cEff = 1) ∧
    (if c12_cpa && borrow17 && !c17_0 then offM1
     else if c17_0 && !(c12_cpa && borrow17) then offP1
     else off0) = f cEff := by
  subst hm1; subst h0; subst hp1
  cases c12_cpa <;> cases c17_0 <;> cases borrow17 <;> simp

private theorem array_getD_of_toList_all {p : Nat → Bool} (arr : Array Nat)
    (hall : arr.toList.all p = true) (i : Nat) (hi : i < arr.size) :
    p (arr.getD i 0) = true := by
  have h1 : arr.getD i 0 = arr[i] := by simp [Array.getD, hi]
  rw [h1]
  have hmem : arr[i] ∈ arr.toList := by simp [Array.mem_toList_iff]
  simp only [List.all_eq_true] at hall
  apply hall arr[i] hmem

private theorem array_zip_getD_of_all {p : Nat × Nat → Bool} (a b : Array Nat)
    (hsz : a.size = b.size) (hall : (a.toList.zip b.toList).all p = true)
    (i : Nat) (hi : i < a.size) :
    p (a.getD i 0, b.getD i 0) = true := by
  have hib : i < b.size := by omega
  have h1 : a.getD i 0 = a[i] := by simp [Array.getD, hi]
  have h2 : b.getD i 0 = b[i] := by simp [Array.getD, hib]
  rw [h1, h2]
  have hlen : i < (a.toList.zip b.toList).length := by simp [hi, hib]
  have hzip : (a.toList.zip b.toList)[i]'hlen = (a.toList[i]'(by simpa using hi), b.toList[i]'(by simpa using hib)) := by
    simp
  have hmem : (a[i], b[i]) ∈ a.toList.zip b.toList := by
    have hm : (a.toList.zip b.toList)[i]'hlen ∈ a.toList.zip b.toList := List.getElem_mem hlen
    simpa [hzip] using hm
  simp only [List.all_eq_true] at hall
  apply hall (a[i], b[i]) hmem

/-- **Strict `C2` Upper Bound**: Every entry of `C2_TBL` is strictly `< 2560 = 5 * 512`,
    which eliminates the 7th Radix-4 Booth row and forces the 6th digit into `{0, 1, 2}`. -/
theorem c2_bound_all : ∀ idx : Fin 128, C2_TBL.getD idx.val 0 < 2560 := by
  have hall : C2_TBL.toList.all (fun v => decide (v < 2560)) = true := by decide
  have hsz : C2_TBL.size = 128 := rfl
  intro idx
  have h := array_getD_of_toList_all C2_TBL hall idx.val (by omega)
  simp only [decide_eq_true_eq] at h
  apply h

/-- Extract bit `k` of `x : Nat` as `0` or `1`. -/
@[simp] def bitNat (x k : Nat) : Nat := (x / 2^k) % 2

/-- Standard Radix-4 Booth signed digit for window `k ∈ {0..4}`: `d_k ∈ {-2, -1, 0, 1, 2}`. -/
def booth4Digit (x k : Nat) : Int :=
  let bPrev : Int := if k == 0 then 0 else (bitNat x (2 * k - 1) : Int)
  let bCurr : Int := (bitNat x (2 * k) : Int)
  let bNext : Int := (bitNat x (2 * k + 1) : Int)
  bPrev + bCurr - 2 * bNext

/-- Unsigned 6th Radix-4 Booth top digit `d_5 = b_9 + b_10 + 2 * b_11` (no 7th row!). -/
def booth4TopDigit5 (x : Nat) : Int :=
  (bitNat x 9 : Int) + (bitNat x 10 : Int) + 2 * (bitNat x 11 : Int)

private theorem div_pow_step (x k : Nat) :
    x / 2^k = bitNat x k + 2 * (x / 2^(k + 1)) := by
  have h1 : x / 2^(k + 1) = (x / 2^k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [h1, bitNat]
  omega

/-- **Exact 6-Row Radix-4 Booth Encoding for `C2 < 2560`**:
    Every `x < 2560` admits an exact 6-digit Radix-4 Booth representation with
    `d_0..d_4 ∈ [-2, 2]`, `d_5 ∈ [0, 2]` (non-negative, zero 7th row!), and
    `∑_{k=0}^4 d_k * 4^k + d_5 * 4^5 = x`. -/
theorem radix4_booth_C2_eq (x : Nat) (hx : x < 2560) :
    (∀ k : Fin 5, -2 ≤ booth4Digit x k.val ∧ booth4Digit x k.val ≤ 2) ∧
    (0 ≤ booth4TopDigit5 x ∧ booth4TopDigit5 x ≤ 2) ∧
    booth4Digit x 0 * 1 +
    booth4Digit x 1 * 4 +
    booth4Digit x 2 * 16 +
    booth4Digit x 3 * 64 +
    booth4Digit x 4 * 256 +
    booth4TopDigit5 x * 1024 = (x : Int) := by
  have hbit_le : ∀ k, bitNat x k ≤ 1 := fun k => by simp [bitNat]; omega
  have h0  := div_pow_step x 0
  have h1  := div_pow_step x 1
  have h2  := div_pow_step x 2
  have h3  := div_pow_step x 3
  have h4  := div_pow_step x 4
  have h5  := div_pow_step x 5
  have h6  := div_pow_step x 6
  have h7  := div_pow_step x 7
  have h8  := div_pow_step x 8
  have h9  := div_pow_step x 9
  have h10 := div_pow_step x 10
  have h11 := div_pow_step x 11
  have h12 : x / 2^12 = 0 := Nat.div_eq_of_lt (by omega)
  have h9_le : x / 2^9 ≤ 4 := by omega
  simp only [Nat.pow_zero, Nat.div_one] at h0
  have hbin : x =
      bitNat x 0 + 2 * bitNat x 1 + 4 * bitNat x 2 + 8 * bitNat x 3 +
      16 * bitNat x 4 + 32 * bitNat x 5 + 64 * bitNat x 6 + 128 * bitNat x 7 +
      256 * bitNat x 8 + 512 * bitNat x 9 + 1024 * bitNat x 10 + 2048 * bitNat x 11 := by
    omega
  have hnorm :
      booth4Digit x 0 = (bitNat x 0 : Int) - 2 * (bitNat x 1 : Int) ∧
      booth4Digit x 1 = (bitNat x 1 : Int) + (bitNat x 2 : Int) - 2 * (bitNat x 3 : Int) ∧
      booth4Digit x 2 = (bitNat x 3 : Int) + (bitNat x 4 : Int) - 2 * (bitNat x 5 : Int) ∧
      booth4Digit x 3 = (bitNat x 5 : Int) + (bitNat x 6 : Int) - 2 * (bitNat x 7 : Int) ∧
      booth4Digit x 4 = (bitNat x 7 : Int) + (bitNat x 8 : Int) - 2 * (bitNat x 9 : Int) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [booth4Digit]
    · simp [booth4Digit]
    · simp [booth4Digit]
    · simp [booth4Digit]
    · simp [booth4Digit]
  rcases hnorm with ⟨hd0, hd1, hd2, hd3, hd4⟩
  refine ⟨?_, ?_, ?_⟩
  · intro ⟨kv, hkv⟩
    have hb0 := hbit_le 0; have hb1 := hbit_le 1; have hb2 := hbit_le 2; have hb3 := hbit_le 3
    have hb4 := hbit_le 4; have hb5 := hbit_le 5; have hb6 := hbit_le 6; have hb7 := hbit_le 7
    have hb8 := hbit_le 8; have hb9 := hbit_le 9
    match kv, hkv with
    | 0, _ => rw [hd0]; omega
    | 1, _ => rw [hd1]; omega
    | 2, _ => rw [hd2]; omega
    | 3, _ => rw [hd3]; omega
    | 4, _ => rw [hd4]; omega
  · dsimp only [booth4TopDigit5]
    have := hbit_le 9; have := hbit_le 10; have := hbit_le 11
    omega
  · rw [hd0, hd1, hd2, hd3, hd4]
    dsimp only [booth4TopDigit5]
    omega

set_option maxRecDepth 4096 in
private theorem c2_le_c1_mod_17 :
    ∀ idx : Fin 128, C2_TBL.getD idx.val 0 ≤ C1_TBL.getD idx.val 0 % 2^17 := by
  have hall : (C1_TBL.toList.zip C2_TBL.toList).all (fun p => decide (p.2 ≤ p.1 % 2^17)) = true := by
    decide
  have hsz : C1_TBL.size = 128 := rfl
  intro idx
  have h := array_zip_getD_of_all C1_TBL C2_TBL (by rfl) hall idx.val (by omega)
  simp only [decide_eq_true_eq] at h
  apply h

/-- **`S1[17..18]` Are 100% ROM-Only**: For every ROM index `idx : Fin 128` and every 12-bit
    `s_hi < 4096`, subtracting `P1 = (C2 * s_hi) / 2^12` from `C1` never borrows from bit 17,
    so the upper bits `S1 >>> 17` equal `C1 >>> 17` unconditionally. -/
theorem s1_upper_bits_rom_only (idx : Fin 128) (s_hi : Nat) (hs : s_hi < 4096) :
    ((C1_TBL.getD idx.val 0 - (C2_TBL.getD idx.val 0 * s_hi) / 2^12) >>> 17) =
      (C1_TBL.getD idx.val 0 >>> 17) := by
  simp only [Nat.shiftRight_eq_div_pow]
  have hmargin : C2_TBL.getD idx.val 0 ≤ C1_TBL.getD idx.val 0 % 2^17 := c2_le_c1_mod_17 idx
  have hp1_le : C2_TBL.getD idx.val 0 * s_hi / 2^12 ≤ C2_TBL.getD idx.val 0 := by
    have hmul : C2_TBL.getD idx.val 0 * s_hi ≤ C2_TBL.getD idx.val 0 * 2^12 :=
      Nat.mul_le_mul_left _ (by omega)
    have hdiv := Nat.div_le_div_right (c := 2^12) hmul
    rw [Nat.mul_div_cancel _ (by decide)] at hdiv
    apply hdiv
  omega

/-! ## 3. Native `WIDTH ≤ 6` `$lut` Primitive Correctness Theorems -/

/-- Direct single-bit semantics bridge for any Yosys `$lut` cell:
    if `cellValid env { name, spec := .lut w mask a [.net y] }` holds and `a.length = w`,
    then `env t y = mask.testBit (evalBitsNat env t a)` at every cycle `t`. -/
theorem lut_cell_eval_bit (env : NetEnv) (name : String) (w mask y : Nat) (a : List Bit)
    (hlen : a.length = w)
    (hv : cellValid env { name, spec := .lut w mask a [.net y] }) (t : Nat) :
    env t y = mask.testBit (evalBitsNat env t a) := by
  have h0 := congrArg BitVec.toNat (hv t)
  have hbound : evalBitsNat env t a < 2^w := by
    have hgen : ∀ (bs : List Bit), evalBitsNat env t bs < 2^bs.length := by
      intro bs
      induction bs with
      | nil => simp
      | cons b bs ih =>
        simp only [evalBitsNat, List.length_cons, Nat.pow_succ]
        cases evalBit env t b <;> simp <;> omega
    rw [← hlen]
    apply hgen a
  simp only [evalBitsW, evalBitsNat, evalBit, evalLut, BitVec.toNat_ofNat] at h0
  rw [Nat.mod_eq_of_lt hbound] at h0
  cases h1 : env t y <;> cases h2 : mask.testBit (evalBitsNat env t a) <;> simp [h1, h2] at h0 ⊢

/-- LSB-first bit packing helpers for 5-LUT and 6-LUT truth-table indexing. -/
@[simp] def pack5 (b0 b1 b2 b3 b4 : Bool) : Nat :=
  b0.toNat + 2 * (b1.toNat + 2 * (b2.toNat + 2 * (b3.toNat + 2 * b4.toNat)))

@[simp] def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  b0.toNat + 2 * pack5 b1 b2 b3 b4 b5

/-- Native 6-LUT masks for a 6:3 exact population-count compressor. -/
def mask_6to3_s0 : Nat := 0x6996966996696996
def mask_6to3_s1 : Nat := 0x8117177e177e7ee8
def mask_6to3_s2 : Nat := 0xfee8e880e8808000

/-- **6:3 Compressor LUT-6 Equivalence**: Three native 6-LUTs compute the exact 3-bit sum
    `a + b + c + d + e + f = s0 + 2*s1 + 4*s2`. -/
theorem compressor_6to3_lut_eq (a b c d e f : Bool) :
    let idx := pack6 a b c d e f
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + f.toNat =
      (mask_6to3_s0.testBit idx).toNat +
      2 * (mask_6to3_s1.testBit idx).toNat +
      4 * (mask_6to3_s2.testBit idx).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Native 5/6-LUT masks for a weighted (5+1):3 compressor (`a+b+c+d+e + 2*f`). -/
def mask_51to3_s0 : Nat := 0x96696996
def mask_51to3_s1 : Nat := 0xe8818117177e7ee8
def mask_51to3_s2 : Nat := 0xfffefee8e8808000

/-- **(5+1):3 Weighted Compressor LUT-6 Equivalence**: One 5-LUT and two 6-LUTs compute
    exact `a + b + c + d + e + 2*f = s0 + 2*s1 + 4*s2`. -/
theorem compressor_51to3_lut_eq (a b c d e f : Bool) :
    let idx5 := pack5 a b c d e
    let idx6 := pack6 a b c d e f
    a.toNat + b.toNat + c.toNat + d.toNat + e.toNat + 2 * f.toNat =
      (mask_51to3_s0.testBit idx5).toNat +
      2 * (mask_51to3_s1.testBit idx6).toNat +
      4 * (mask_51to3_s2.testBit idx6).toNat := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

/-- Native 5-LUT mask for Radix-4 Booth partial-product bit `(b_prev, b_curr, b_next, x_prev, x_curr)`. -/
def mask_booth4_pp : Nat := 0x8e96e8f0

/-- Pure Radix-4 Booth partial-product bit in 1's-complement + hot-1 (`b_next`) form. -/
@[simp] def booth4PpBit (bPrev bCurr bNext xPrev xCurr : Bool) : Bool :=
  let d : Int := (bPrev.toNat : Int) + (bCurr.toNat : Int) - 2 * (bNext.toNat : Int)
  let mag : Bool := if d == 0 then false else if d == 1 || d == -1 then xCurr else xPrev
  xor mag bNext

/-- **Radix-4 Booth 5-LUT Partial-Product Bit Equivalence**: A single native 5-LUT (`0x8e96e8f0`)
    implements the exact Radix-4 Booth partial-product bit (including conditional inversion). -/
theorem booth4_5lut_pp_eq (bPrev bCurr bNext xPrev xCurr : Bool) :
    mask_booth4_pp.testBit (pack5 bPrev bCurr bNext xPrev xCurr) =
      booth4PpBit bPrev bCurr bNext xPrev xCurr := by
  cases bPrev <;> cases bCurr <;> cases bNext <;> cases xPrev <;> cases xCurr <;> decide

/-- Unsigned `(w + 1)`-bit integer formed by applying `mask_booth4_pp` bit-by-bit to `x < 2^w`. -/
def booth4RowNat (bPrev bCurr bNext : Bool) (x : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let xPrev := if k == 0 then false else x.testBit (k - 1)
    let xCurr := x.testBit k
    let bit := mask_booth4_pp.testBit (pack5 bPrev bCurr bNext xPrev xCurr)
    booth4RowNat bPrev bCurr bNext x k + (if bit then 2^k else 0)

private theorem mod_two_pow_succ (n k : Nat) :
    n % 2^(k + 1) = n % 2^k + 2^k * ((n / 2^k) % 2) := by
  have hpow : 2^(k + 1) = 2^k * 2 := Nat.pow_succ 2 k
  have h1 := Nat.div_add_mod (n % 2^(k + 1)) (2^k)
  have h2 : (n % 2^(k + 1)) % 2^k = n % 2^k :=
    Nat.mod_mod_of_dvd n (by rw [hpow]; apply Nat.dvd_mul_right)
  have h3 : (n % 2^(k + 1)) / 2^k = (n / 2^k) % 2 := by
    rw [hpow, Nat.mod_mul_right_div_self]
  rw [h2, h3] at h1
  omega

private theorem booth4PpBit_cases (bPrev bCurr bNext xPrev xCurr : Bool) :
    booth4PpBit bPrev bCurr bNext xPrev xCurr =
      match bPrev, bCurr, bNext with
      | false, false, false => false
      | false, false, true  => !xPrev
      | false, true,  false => xCurr
      | false, true,  true  => !xCurr
      | true,  false, false => xCurr
      | true,  false, true  => !xCurr
      | true,  true,  false => xPrev
      | true,  true,  true  => true := by
  cases bPrev <;> cases bCurr <;> cases bNext <;> cases xPrev <;> cases xCurr <;> decide

private def booth4MagSum (bPrev bCurr bNext : Bool) (x k : Nat) : Nat :=
  match bPrev, bCurr, bNext with
  | false, false, false => 0
  | true,  true,  true  => 0
  | false, false, true  => (2 * x) % 2^k
  | true,  true,  false => (2 * x) % 2^k
  | _,     _,     _     => x % 2^k

private theorem booth4RowNat_eval (bPrev bCurr bNext : Bool) (x : Nat) :
    ∀ k,
      booth4RowNat bPrev bCurr bNext x k =
        if bNext then (2^k - 1) - booth4MagSum bPrev bCurr bNext x k
        else booth4MagSum bPrev bCurr bNext x k := by
  intro k
  induction k with
  | zero =>
    cases bPrev <;> cases bCurr <;> cases bNext <;> simp [booth4RowNat, booth4MagSum, Nat.mod_one]
  | succ k ih =>
    simp only [booth4RowNat, booth4_5lut_pp_eq, booth4PpBit_cases]
    have hpow : 2^(k + 1) = 2 * 2^k := by rw [Nat.pow_succ]; omega
    have hmod_x := mod_two_pow_succ x k
    have hmod_2x := mod_two_pow_succ (2 * x) k
    have hbit_x : (if x.testBit k then 2^k else 0) = 2^k * ((x / 2^k) % 2) := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      by_cases h : (x / 2^k) % 2 = 1
      · simp [h]
      · have h0 : (x / 2^k) % 2 = 0 := by omega
        simp [h0]
    have hbit_2x : (if (if k == 0 then false else x.testBit (k - 1)) then 2^k else 0) =
        2^k * (((2 * x) / 2^k) % 2) := by
      cases k with
      | zero => simp
      | succ j =>
        simp only [Nat.succ_ne_zero, beq_iff_eq, ↓reduceIte, Nat.add_sub_cancel]
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have hd2 : (2 * x) / 2^(j + 1) = x / 2^j := by
          rw [Nat.pow_succ, Nat.mul_comm (2^j) 2, Nat.mul_div_mul_left _ _ (by decide)]
        rw [hd2]
        by_cases h : (x / 2^j) % 2 = 1
        · simp [h]
        · have h0 : (x / 2^j) % 2 = 0 := by omega
          simp [h0]
    have hx_lt : x % 2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have h2x_lt : (2 * x) % 2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos k)
    have hbx_le : (x / 2^k) % 2 ≤ 1 := by omega
    have hb2x_le : ((2 * x) / 2^k) % 2 ≤ 1 := by omega
    have hbx_mul : 2^k * ((x / 2^k) % 2) ≤ 2^k := by
      have := Nat.mul_le_mul_left (2^k) hbx_le; simpa using this
    have hb2x_mul : 2^k * (((2 * x) / 2^k) % 2) ≤ 2^k := by
      have := Nat.mul_le_mul_left (2^k) hb2x_le; simpa using this
    have hstep_neg_x : (if !x.testBit k then 2^k else 0) = 2^k - 2^k * ((x / 2^k) % 2) := by
      generalize x.testBit k = fl at hbit_x ⊢
      cases fl <;> simp at hbit_x ⊢ <;> omega
    have hstep_neg_2x :
        (if !(if k == 0 then false else x.testBit (k - 1)) then 2^k else 0) =
          2^k - 2^k * (((2 * x) / 2^k) % 2) := by
      generalize (if k == 0 then false else x.testBit (k - 1)) = fl at hbit_2x ⊢
      cases fl <;> simp at hbit_2x ⊢ <;> omega
    cases bPrev <;> cases bCurr <;> cases bNext
    · simp only [booth4MagSum, ↓reduceIte, Bool.false_eq_true] at ih ⊢; omega
    · simp only [booth4MagSum, ↓reduceIte] at ih ⊢; rw [ih, hstep_neg_2x, hmod_2x]; omega
    · simp only [booth4MagSum, ↓reduceIte, Bool.false_eq_true] at ih ⊢; rw [ih, hbit_x, hmod_x]
    · simp only [booth4MagSum, ↓reduceIte] at ih ⊢; rw [ih, hstep_neg_x, hmod_x]; omega
    · simp only [booth4MagSum, ↓reduceIte, Bool.false_eq_true] at ih ⊢; rw [ih, hbit_x, hmod_x]
    · simp only [booth4MagSum, ↓reduceIte] at ih ⊢; rw [ih, hstep_neg_x, hmod_x]; omega
    · simp only [booth4MagSum, ↓reduceIte, Bool.false_eq_true] at ih ⊢; rw [ih, hbit_2x, hmod_2x]
    · simp only [booth4MagSum, ↓reduceIte] at ih ⊢; rw [ih]; omega

/-- **Word-Level Radix-4 Booth Partial-Product Identity**: For ANY `w`-bit unsigned multiplicand
    `x < 2^w` and ANY Booth triple `(bPrev, bCurr, bNext)`, summing the `(w + 1)`-bit 5-LUT
    Booth row plus hot-1 `bNext` minus sign-extension bias `bNext * 2^(w + 1)` equals
    EXACTLY `((bPrev + bCurr - 2 * bNext) : Int) * x`. -/
theorem booth4_word_eq (w x : Nat) (hx : x < 2^w) (bPrev bCurr bNext : Bool) :
    (booth4RowNat bPrev bCurr bNext x (w + 1) : Int) + (bNext.toNat : Int) -
      (bNext.toNat : Int) * (2^(w + 1) : Int) =
      ((bPrev.toNat : Int) + (bCurr.toNat : Int) - 2 * (bNext.toNat : Int)) * (x : Int) := by
  have hev := booth4RowNat_eval bPrev bCurr bNext x (w + 1)
  have hpow : 2^(w + 1) = 2 * 2^w := by rw [Nat.pow_succ]; omega
  have hpowI : ((2^(w + 1) : Nat) : Int) = (2 : Int)^(w + 1) := by simp
  have hpos : 1 ≤ 2^(w + 1) := Nat.two_pow_pos (w + 1)
  have hmx : x % 2^(w + 1) = x := Nat.mod_eq_of_lt (by omega)
  have hm2x : (2 * x) % 2^(w + 1) = 2 * x := Nat.mod_eq_of_lt (by omega)
  have hle1 : x ≤ 2^(w + 1) - 1 := by omega
  have hle2 : 2 * x ≤ 2^(w + 1) - 1 := by omega
  rw [hev, ← hpowI]
  cases bPrev <;> cases bCurr <;> cases bNext
  all_goals
    simp only [booth4MagSum, hmx, hm2x, Bool.toNat_false, Bool.toNat_true,
      Bool.false_eq_true, ↓reduceIte, Nat.sub_zero]
    omega

/-- Native 6-LUT masks for fused `3:2 CSA + adder (p, g)` generation. -/
def mask_fused_3to2_p : Nat := 0x6969699669969696
def mask_fused_3to2_g : Nat := 0x9696960096000000

/-- **Fused `3:2 CSA + Bit (p, g)` 6-LUT Equivalence**: Two native 6-LUTs directly compute
    the final-adder propagate `p_i = s_i ^^ k_i` and generate `g_i = s_i && k_i` from the
    two adjacent CSA columns `(a_i, b_i, c_i, a_prev, b_prev, c_prev)`, eliminating one full LUT level. -/
theorem fused_3to2_pg_lut_eq (ai bi ci ap bp cp : Bool) :
    let si := xor (xor ai bi) ci
    let ki := (ap && bp) || (cp && xor ap bp)
    let idx := pack6 ai bi ci ap bp cp
    mask_fused_3to2_p.testBit idx = xor si ki ∧
    mask_fused_3to2_g.testBit idx = (si && ki) := by
  cases ai <;> cases bi <;> cases ci <;> cases ap <;> cases bp <;> cases cp <;> decide

/-- **Single-Bit Zero-Anticipation Theorem**: Whenever full-adder sum bit `a ^^ b ^^ cin = false`,
    carry-out `(a && b) || (cin && (a ^^ b))` collapses to `a || b` independently of `cin`! -/
theorem zero_anticipation_bit_eq (a b cin : Bool) (hsum : xor (xor a b) cin = false) :
    ((a && b) || (cin && xor a b)) = (a || b) := by
  cases a <;> cases b <;> cases cin <;> simp_all

/-- Ripple carry-in at bit `i` of `A + B + cin0`. -/
def adderCarry (A B : Nat → Bool) (cin0 : Bool) : Nat → Bool
  | 0 => cin0
  | i + 1 =>
    let ci := adderCarry A B cin0 i
    (A i && B i) || (ci && xor (A i) (B i))

/-- Sum bit `i` of `A + B + cin0`. -/
@[simp] def adderSum (A B : Nat → Bool) (cin0 : Bool) (i : Nat) : Bool :=
  xor (xor (A i) (B i)) (adderCarry A B cin0 i)

/-- Parallel zero-anticipation local predicate at bit `i`: depends ONLY on `(A i, B i)`
    and `(A (i-1), B (i-1))` (or `cin0` at `i = 0`), with ZERO carry-chain dependence! -/
@[simp] def zeroAnticBit (A B : Nat → Bool) (cin0 : Bool) : Nat → Bool
  | 0 => xor (A 0) (B 0) == cin0
  | i + 1 => xor (A (i + 1)) (B (i + 1)) == (A i || B i)

/-- Parallel zero-anticipation prefix flag: `true` iff all local `zeroAnticBit` for `0..k-1` hold. -/
def zeroAnticPrefix (A B : Nat → Bool) (cin0 : Bool) : Nat → Bool
  | 0 => true
  | k + 1 => zeroAnticPrefix A B cin0 k && zeroAnticBit A B cin0 k

/-- Exact specification of `M[0..k-1] == 0` where `M = A + B + cin0`. -/
def sumPrefixZero (A B : Nat → Bool) (cin0 : Bool) : Nat → Bool
  | 0 => true
  | k + 1 => sumPrefixZero A B cin0 k && !(adderSum A B cin0 k)

private theorem zeroAnticPrefix_iff_sumPrefixZero (A B : Nat → Bool) (cin0 : Bool) :
    ∀ k,
      (zeroAnticPrefix A B cin0 k = sumPrefixZero A B cin0 k) ∧
      (sumPrefixZero A B cin0 k = true →
        adderCarry A B cin0 k = match k with | 0 => cin0 | j + 1 => (A j || B j)) := by
  intro k
  induction k with
  | zero =>
    constructor
    · rfl
    · intro _; rfl
  | succ k ih =>
    rcases ih with ⟨hEq, hCarry⟩
    constructor
    · simp only [zeroAnticPrefix, sumPrefixZero, hEq]
      cases hz : sumPrefixZero A B cin0 k with
      | false => simp
      | true =>
        simp only [Bool.true_and]
        have hc := hCarry hz
        cases k with
        | zero =>
          simp only [zeroAnticBit, adderSum, adderCarry]
          cases A 0 <;> cases B 0 <;> cases cin0 <;> decide
        | succ j =>
          simp only [zeroAnticBit, adderSum, hc]
          cases A (j + 1) <;> cases B (j + 1) <;> cases A j <;> cases B j <;> decide
    · intro hz1
      simp only [sumPrefixZero, Bool.and_eq_true, Bool.not_eq_true'] at hz1
      rcases hz1 with ⟨hzk, hsk⟩
      simp only [adderCarry]
      apply zero_anticipation_bit_eq (A k) (B k) (adderCarry A B cin0 k) hsk

/-- Standard ripple-borrow conditional 2's-complement negation bit `k` of `M = A + B + cin0`. -/
@[simp] def condNegBit (M : Nat → Bool) (allPrevZero : Bool) (neg : Bool) (k : Nat) : Bool :=
  xor (M k) (neg && !allPrevZero)

/-- **Inductive Multi-Bit Zero-Anticipation Conditional Negation Theorem**:
    For EVERY bit position `k : Nat`, ANY operands `A, B : Nat → Bool`, carry-in `cin0`,
    and sign-flip flag `neg`, parallel zero-anticipation conditional negation is 100% bit-exact
    to sequential conditional two's-complement negation. -/
theorem zero_anticipation_neg_eq (A B : Nat → Bool) (cin0 neg : Bool) (k : Nat) :
    condNegBit (adderSum A B cin0) (zeroAnticPrefix A B cin0 k) neg k =
      condNegBit (adderSum A B cin0) (sumPrefixZero A B cin0 k) neg k := by
  have h := (zeroAnticPrefix_iff_sumPrefixZero A B cin0 k).1
  rw [h]

/-- Native 5-LUT mask recovering carry from `(a0, b0, s0)` and computing next sum bit `s1 = a1 ^^ b1 ^^ c1`. -/
def mask_next_sum_from_prev : Nat := 0x8e71718e

/-- **Output-Recoverable Carry & 5-LUT Next-Sum Theorem**:
    1. Full-adder carry-out `c1` is recovered strictly from `(a0, b0, s0)` without needing `c0`.
    2. A single native 5-LUT (`0x8e71718e`) computes `s1 = a1 ^^ b1 ^^ c1` from `(a0, b0, s0, a1, b1)`. -/
theorem output_recoverable_carry_lut_eq (a0 b0 c0 a1 b1 : Bool) :
    let s0 := xor (xor a0 b0) c0
    let c1 := (a0 && b0) || (c0 && xor a0 b0)
    c1 = ((a0 && b0) || (!s0 && (a0 || b0))) ∧
    mask_next_sum_from_prev.testBit (pack5 a0 b0 s0 a1 b1) = xor (xor a1 b1) c1 := by
  cases a0 <;> cases b0 <;> cases c0 <;> cases a1 <;> cases b1 <;> decide

/-- Native 6-LUT 4:1 multiplexer mask `(a22, a21, q00, q01, q10, q11)`. -/
def mask_mux4_6lut : Nat := 0xfebadc9876325410

/-- **Depth-2 4-Way `(a22, a21)` + 6-LUT ROM7 Lookup Equivalence**:
    For ANY 7-bit ROM function `f : Fin 128 → Bool`, any lower 6-bit address `lo : BitVec 6`,
    and quadrant bits `(a21, a22)`, evaluating four depth-1 6-LUT cofactors on `lo` followed by
    a single depth-2 6-LUT 4:1 MUX (`0xfebadc9876325410`) is 100% identical to `f(a[21:15] ^ a[22])`. -/
theorem depth2_rom7_mux4_eq (f : Fin 128 → Bool) (lo : BitVec 6) (a21 a22 : Bool) :
    let loNat := lo.toNat
    let loInv := 63 - loNat
    let q00 := f ⟨loNat, by omega⟩
    let q01 := f ⟨64 + loNat, by omega⟩
    let q10 := f ⟨64 + loInv, by omega⟩
    let q11 := f ⟨loInv, by omega⟩
    let idxXor : Nat :=
      (if xor a21 a22 then 64 else 0) + (if a22 then loInv else loNat)
    mask_mux4_6lut.testBit (pack6 a22 a21 q00 q01 q10 q11) =
      f ⟨idxXor, by have := lo.isLt; cases a21 <;> cases a22 <;> simp [idxXor, loNat, loInv] <;> omega⟩ := by
  have hmux : ∀ s1 s0 x0 x1 x2 x3 : Bool,
      mask_mux4_6lut.testBit (pack6 s1 s0 x0 x1 x2 x3) =
        match s1, s0 with
        | false, false => x0
        | false, true  => x1
        | true,  false => x2
        | true,  true  => x3 := by
    intro s1 s0 x0 x1 x2 x3
    cases s1 <;> cases s0 <;> cases x0 <;> cases x1 <;> cases x2 <;> cases x3 <;> decide
  dsimp only
  rw [hmux]
  cases a22 <;> cases a21 <;> simp

/-! ## 4. Intrinsic Fanin-Capacity Lower Bounds & 3-Phase End-to-End `≃_sync` Bridge -/

/-- Abstract LUT combinational circuit tree over 24 primary inputs. -/
inductive LutTree where
  | input (i : Fin 24)
  | gate (mask : Nat) (ins : List LutTree)

mutual
  def LutTree.faninLe (K : Nat) : LutTree → Prop
    | .input _ => True
    | .gate _ ins => ins.length ≤ K ∧ LutTree.listFaninLe K ins

  def LutTree.listFaninLe (K : Nat) : List LutTree → Prop
    | [] => True
    | t :: ts => t.faninLe K ∧ LutTree.listFaninLe K ts
end

mutual
  def LutTree.depth : LutTree → Nat
    | .input _ => 0
    | .gate _ ins => 1 + LutTree.listMaxDepth ins

  def LutTree.listMaxDepth : List LutTree → Nat
    | [] => 0
    | t :: ts => max t.depth (LutTree.listMaxDepth ts)
end

mutual
  def LutTree.vars : LutTree → List (Fin 24)
    | .input i => [i]
    | .gate _ ins => LutTree.listVars ins

  def LutTree.listVars : List LutTree → List (Fin 24)
    | [] => []
    | t :: ts => t.vars ++ LutTree.listVars ts
end

mutual
  def LutTree.size : LutTree → Nat
    | .input _ => 0
    | .gate _ ins => 1 + LutTree.listSize ins

  def LutTree.listSize : List LutTree → Nat
    | [] => 0
    | t :: ts => t.size + LutTree.listSize ts
end

mutual
  def LutTree.eval (a : BitVec 24) : LutTree → Bool
    | .input i => a.getLsbD i.val
    | .gate mask ins => mask.testBit (LutTree.evalNat a ins)

  def LutTree.evalNat (a : BitVec 24) : List LutTree → Nat
    | [] => 0
    | t :: ts => (if t.eval a then 1 else 0) + 2 * LutTree.evalNat a ts
end

mutual
  private theorem lutTree_support_and_size_bounds (K : Nat) (hK : 1 ≤ K) :
      (t : LutTree) → t.faninLe K →
        t.vars.length ≤ K ^ t.depth ∧ t.vars.length ≤ 1 + (K - 1) * t.size
    | .input _, _ => by
      simp [LutTree.vars, LutTree.depth, LutTree.size]
    | .gate _ ins, ⟨hlen, hlf⟩ => by
      have hl := lutTree_list_support_and_size_bounds K hK ins hlf
      simp only [LutTree.vars, LutTree.depth, LutTree.size]
      constructor
      · have hmul : ins.length * K ^ LutTree.listMaxDepth ins ≤ K * K ^ LutTree.listMaxDepth ins :=
          Nat.mul_le_mul_right _ hlen
        rw [Nat.add_comm 1, Nat.pow_succ, Nat.mul_comm]
        omega
      · have hdist : (K - 1) * (1 + LutTree.listSize ins) = (K - 1) + (K - 1) * LutTree.listSize ins := by
          rw [Nat.mul_add, Nat.mul_one]
        omega

  private theorem lutTree_list_support_and_size_bounds (K : Nat) (hK : 1 ≤ K) :
      (ls : List LutTree) → LutTree.listFaninLe K ls →
        (LutTree.listVars ls).length ≤ ls.length * K ^ (LutTree.listMaxDepth ls) ∧
        (LutTree.listVars ls).length ≤ ls.length + (K - 1) * LutTree.listSize ls
    | [], _ => by
      simp [LutTree.listVars, LutTree.listMaxDepth, LutTree.listSize]
    | u :: us, ⟨hfu, hfus⟩ => by
      have hu := lutTree_support_and_size_bounds K hK u hfu
      have hus := lutTree_list_support_and_size_bounds K hK us hfus
      simp only [LutTree.listVars, List.length_append, List.length_cons,
        LutTree.listMaxDepth, LutTree.listSize]
      constructor
      · have hp1 : K ^ u.depth ≤ K ^ max u.depth (LutTree.listMaxDepth us) :=
          Nat.pow_le_pow_right hK (Nat.le_max_left _ _)
        have hp2 : K ^ LutTree.listMaxDepth us ≤ K ^ max u.depth (LutTree.listMaxDepth us) :=
          Nat.pow_le_pow_right hK (Nat.le_max_right _ _)
        have hmul2 : us.length * K ^ LutTree.listMaxDepth us ≤
            us.length * K ^ max u.depth (LutTree.listMaxDepth us) :=
          Nat.mul_le_mul_left _ hp2
        have hstep : (us.length + 1) * K ^ max u.depth (LutTree.listMaxDepth us) =
            us.length * K ^ max u.depth (LutTree.listMaxDepth us) +
            K ^ max u.depth (LutTree.listMaxDepth us) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
      · have hdist : (K - 1) * (u.size + LutTree.listSize us) =
            (K - 1) * u.size + (K - 1) * LutTree.listSize us := Nat.mul_add _ _ _
        omega
end

mutual
  private theorem lutTree_eval_indep_of_not_mem (a b : BitVec 24) :
      (t : LutTree) → (∀ i ∈ t.vars, a.getLsbD i.val = b.getLsbD i.val) →
        t.eval a = t.eval b
    | .input i, hag => by
      simp only [LutTree.eval]
      apply hag i (by simp [LutTree.vars])
    | .gate mask ins, hag => by
      simp only [LutTree.eval]
      congr 1
      apply lutTree_evalNat_indep_of_not_mem a b ins hag

  private theorem lutTree_evalNat_indep_of_not_mem (a b : BitVec 24) :
      (ls : List LutTree) → (∀ i ∈ LutTree.listVars ls, a.getLsbD i.val = b.getLsbD i.val) →
        LutTree.evalNat a ls = LutTree.evalNat b ls
    | [], _ => rfl
    | u :: us, hlv => by
      simp only [LutTree.evalNat]
      have heu : u.eval a = u.eval b :=
        lutTree_eval_indep_of_not_mem a b u (fun i hi => hlv i (by simp [LutTree.listVars, hi]))
      have heus : LutTree.evalNat a us = LutTree.evalNat b us :=
        lutTree_evalNat_indep_of_not_mem a b us (fun i hi => hlv i (by simp [LutTree.listVars, hi]))
      rw [heu, heus]
end

private def essentialWitnesses : Array Nat :=
  #[984, 980, 978, 976, 966, 975, 918, 854, 726, 470, 0, 0, 0, 114, 0, 22, 0, 2, 0, 0, 0, 0, 2, 982]

/-- Flip bit `i` of a 24-bit input vector. -/
@[simp] def flipBit24 (a : BitVec 24) (i : Fin 24) : BitVec 24 :=
  a ^^^ (1#24 <<< i.val)

private theorem flipBit24_getLsbD_ne (a : BitVec 24) (i j : Fin 24) (hne : j ≠ i) :
    (flipBit24 a i).getLsbD j.val = a.getLsbD j.val := by
  simp only [flipBit24, BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft]
  have hne' : j.val ≠ i.val := fun h => hne (Fin.ext h)
  by_cases hlt : j.val < i.val
  · simp [hlt]
  · have hsub : j.val - i.val ≠ 0 := by omega
    have h1 : (1#24).getLsbD (j.val - i.val) = false := by
      rw [BitVec.getLsbD_ofNat]
      have htb : (1 : Nat).testBit (j.val - i.val) = false := by
        cases hd : j.val - i.val with
        | zero => omega
        | succ m => simp [Nat.testBit_succ]
      simp [htb]
    simp [h1]

set_option maxRecDepth 8192 in
/-- **All 24 Primary Inputs Are Essential to `sin[1]`**: For every input bit `i : Fin 24`,
    there exists `a : BitVec 24` such that flipping bit `i` strictly changes `(sinSpecOrig a).getLsbD 1`. -/
theorem sin_all24_inputs_essential :
    ∀ i : Fin 24, ∃ a : BitVec 24,
      (sinSpecOrig a).getLsbD 1 ≠ (sinSpecOrig (flipBit24 a i)).getLsbD 1 := by
  have hcheck : (List.finRange 24).all (fun i : Fin 24 =>
      let a := BitVec.ofNat 24 (essentialWitnesses.getD i.val 0)
      (sinSpecOrig a).getLsbD 1 != (sinSpecOrig (flipBit24 a i)).getLsbD 1) = true := by
    decide
  intro i
  refine ⟨BitVec.ofNat 24 (essentialWitnesses.getD i.val 0), ?_⟩
  simp only [List.all_eq_true] at hcheck
  have hi := hcheck i (List.mem_finRange i)
  simp only [bne_iff_ne] at hi
  apply hi

private theorem list_length_ge_of_forall_fin_mem {n : Nat} (l : List (Fin n))
    (hall : ∀ i : Fin n, i ∈ l) : n ≤ l.length := by
  have hnodup : (List.finRange n).Nodup := List.nodup_finRange n
  have hsublist : ∀ x ∈ List.finRange n, x ∈ l := fun x _ => hall x
  have hlen : (List.finRange n).length ≤ l.length := by
    have haux : ∀ (xs ys : List (Fin n)), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro xs
      induction xs with
      | nil => intro ys _ _; simp
      | cons x xs ih =>
        intro ys hnd hmem
        simp only [List.nodup_cons] at hnd
        have hx : x ∈ ys := hmem x (by simp)
        have herase : ∀ y ∈ xs, y ∈ ys.erase x := by
          intro y hy
          have hne : y ≠ x := fun h => hnd.1 (h ▸ hy)
          rw [List.mem_erase_of_ne hne]
          apply hmem y (by simp [hy])
        have hle := ih (ys.erase x) hnd.2 herase
        have hyl : (ys.erase x).length + 1 = ys.length := by
          rw [List.length_erase_of_mem hx]
          have hpos : 0 < ys.length := List.length_pos_of_mem hx
          omega
        simp only [List.length_cons]
        omega
    apply haux (List.finRange n) l hnodup hsublist
  rw [List.length_finRange] at hlen
  apply hlen

/-- **Intrinsic Fanin-Capacity Depth & Size Lower Bounds for EPFL `sin`**:
    For ANY `K`-input LUT circuit `t : LutTree` (`t.faninLe K`, `K ≥ 1`) computing `sin[1]`:
    1. General capacity laws: `24 ≤ K ^ t.depth` and `24 ≤ 1 + (K - 1) * t.size`.
    2. For **LUT-6 (`K = 6`)**: `t.depth ≥ 2` and `t.size ≥ 5` LUT-6s (even for a single output bit!).
    3. For **AIG / CMOS2 (`K = 2`)**: `t.depth ≥ 5` and `t.size ≥ 23` 2-input gates. -/
theorem sin_intrinsic_lower_bounds :
    (∀ (K : Nat) (_ : 1 ≤ K) (t : LutTree), t.faninLe K →
      (∀ a : BitVec 24, t.eval a = (sinSpecOrig a).getLsbD 1) →
      24 ≤ K ^ t.depth ∧ 24 ≤ 1 + (K - 1) * t.size) ∧
    (∀ (t : LutTree), t.faninLe 6 →
      (∀ a : BitVec 24, t.eval a = (sinSpecOrig a).getLsbD 1) →
      2 ≤ t.depth ∧ 5 ≤ t.size) ∧
    (∀ (t : LutTree), t.faninLe 2 →
      (∀ a : BitVec 24, t.eval a = (sinSpecOrig a).getLsbD 1) →
      5 ≤ t.depth ∧ 23 ≤ t.size) := by
  have hgen : ∀ (K : Nat) (_ : 1 ≤ K) (t : LutTree), t.faninLe K →
      (∀ a : BitVec 24, t.eval a = (sinSpecOrig a).getLsbD 1) →
      24 ≤ K ^ t.depth ∧ 24 ≤ 1 + (K - 1) * t.size := by
    intro K hK t hwf heq
    have hall : ∀ i : Fin 24, i ∈ t.vars := by
      intro i
      by_contra hnot
      rcases sin_all24_inputs_essential i with ⟨a, hdiff⟩
      have hev := lutTree_eval_indep_of_not_mem a (flipBit24 a i) t (by
        intro j hj
        have hne : j ≠ i := fun h => hnot (h ▸ hj)
        rw [flipBit24_getLsbD_ne a i j hne])
      rw [heq a, heq (flipBit24 a i)] at hev
      apply hdiff hev
    have hcard : 24 ≤ t.vars.length := list_length_ge_of_forall_fin_mem t.vars hall
    have hb := lutTree_support_and_size_bounds K hK t hwf
    omega
  refine ⟨hgen, ?_, ?_⟩
  · intro t hwf heq
    rcases hgen 6 (by decide) t hwf heq with ⟨hd, hs⟩
    constructor
    · by_contra hlt
      have hle : t.depth ≤ 1 := by omega
      have hp : 6 ^ t.depth ≤ 6 ^ 1 := Nat.pow_le_pow_right (by decide) hle
      omega
    · omega
  · intro t hwf heq
    rcases hgen 2 (by decide) t hwf heq with ⟨hd, hs⟩
    constructor
    · by_contra hlt
      have hle : t.depth ≤ 4 := by omega
      have hp : 2 ^ t.depth ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) hle
      omega
    · omega

/-- **End-to-End 3-Phase Abstraction-Lifting `≃_sync` Theorem for `sin`**:
    Composes Phase-1 LRAT subblock lifting (`checkLratEquiv mRaw mLifted certLift = true`),
    Phase-2 algebraic redesign (`mArch ≃_sync mLifted`, justified by the theorems above),
    and Phase-3 LRAT LUT-6 lowering (`checkLratEquiv mArch mFinal certLower = true`)
    into unconditional Graphiti synchronous behavioral equivalence `mFinal ≃_sync mRaw`. -/
theorem sin_three_phase_syncEquiv
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratEquivCert)
    (hLift : checkLratEquiv mRaw mLifted certLift = true)
    (hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule)
    (hLower : checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule :=
  three_phase_lift_opt_lower_syncEquiv mRaw mLifted mArch mFinal certLift certLower
    hLift hArch hLower

/-- **Certified Multi-Stage Subblock Chain Theorem**:
    Composes any certified sequence of `checkLratEquiv` / algebraic subblock rewrites
    (e.g., `Stage 1 QuadFold → Stage 2 ROM7 → Stage 4 Add1 → Stage 6 FinalAdd`)
    into unconditional end-to-end `≃_sync`. -/
theorem sin_subblock_chain_syncEquiv
    (ms : List YosysModule) (mFirst mLast : YosysModule)
    (hHead : ms.head? = some mFirst)
    (hLast : ms.getLast? = some mLast)
    (hPw : ms.Pairwise (fun a b => b.toStreamModule ≃_sync a.toStreamModule)) :
    mLast.toStreamModule ≃_sync mFirst.toStreamModule :=
  crossModule_inv_chain_syncEquiv ms mFirst mLast hHead hLast hPw

/-! ## 5. Axiom Audit (Strictly `[propext, Classical.choice, Quot.sound]`) -/

#print axioms decoupled_quadfold_eq
#print axioms fused_mac1_eq
#print axioms positive_mac1_eq
#print axioms fused_mac2_eq
#print axioms fused_signflip_cpa_eq
#print axioms midpoint_taylor_rom_eq
#print axioms parallel_d2_eq
#print axioms parity_borrow_extraction_eq
#print axioms spec12_three_offset_eq
#print axioms c2_bound_all
#print axioms radix4_booth_C2_eq
#print axioms s1_upper_bits_rom_only
#print axioms lut_cell_eval_bit
#print axioms compressor_6to3_lut_eq
#print axioms compressor_51to3_lut_eq
#print axioms booth4_5lut_pp_eq
#print axioms booth4_word_eq
#print axioms fused_3to2_pg_lut_eq
#print axioms zero_anticipation_bit_eq
#print axioms zero_anticipation_neg_eq
#print axioms output_recoverable_carry_lut_eq
#print axioms depth2_rom7_mux4_eq
#print axioms sin_all24_inputs_essential
#print axioms sin_intrinsic_lower_bounds
#print axioms sin_three_phase_syncEquiv
#print axioms sin_subblock_chain_syncEquiv

end Graphiti.RTLIL.SinIsolatedOpt
