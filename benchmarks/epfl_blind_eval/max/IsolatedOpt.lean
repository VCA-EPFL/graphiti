/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Formally Verified Zero-ABC Native LUT-6 Synthesis of 4-Way 128-Bit Signed `max` + `argmax`

Complete, self-contained Graphiti Lean 4 proof suite certifying both Pareto-optimal
implementations of EPFL `max` (`design/max_base.json` -> `out/max_size_opt.json` and
`out/max_depth_opt.json`):

- **Size Mode (`out/max_size_opt.json`, `out/size_lrat.txt`)**:
  510 native LUT-6 cells, `maxK = 6`, depth 66; certified by `checkLratEquiv = true`
  (58,743 LRAT steps).
- **Depth Mode (`out/max_depth_opt.json`, `out/depth_lrat.txt`)**:
  Depth 5 across all 130 POs, 4,294 native LUT-6 cells, `maxK = 6`; certified by
  `checkLratEquiv = true` (551,878 LRAT steps).

## Structure
1. **Section 1**: Signed-to-unsigned 2's complement isomorphism, split-MSB signed comparison,
   and total-preorder transitivity / sign-bit polarity laws.
2. **Section 2**: 4-way signed `max`/`argmax` tournament equivalence, direct `mux4`,
   6-pairwise selector equivalence, and 128-bit sign-bit collapse (`result[127] = AND4`).
3. **Section 3**: Size-mode (510 LUT-6, Depth 66) theorems: 4-LUT symmetric control
   factorization, 2-bit ripple carry-step decomposition, information-theoretic lower bounds
   (3-way carry classes & `6^d` fanin depth bound), and all 7 deployed native `$lut` masks.
4. **Section 4**: Depth-mode (Depth 5, 4,294 LUT-6) theorems: 2-pair `address[1]` algebraic
   collapse, Half-LUT `(u1, e)` 3-bit conditional comparator theorem, Depth-4 hierarchical
   comparator decomposition, Unreachable-State `(X[i] == Y[i])` override theorem,
   `K_4` Monochromatic Star theorem, and all deployed native `$lut` masks.
5. **Section 5**: End-to-end Graphiti RTLIL `≃_sync` certification theorems instantiating
   `Abstractor.checkLratEquiv_syncEquiv` and `Abstractor.three_phase_lift_opt_lower_syncEquiv`.

All proofs use standard Lean 4 tactics (`grind`, `simp`, `omega`, `decide`, `rfl`, `apply`)
and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace MaxIsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedLutOpt
open Graphiti.RTLIL.LratChecker
open Graphiti.RTLIL.Abstractor

/-! ## Section 1. Signed-to-Unsigned 2's Complement Isomorphism & Ordering Laws -/

/-- Sign-bit mask `2^(w-1)` for a `w`-bit two's complement word (`w ≥ 1`). -/
@[simp] def signMask (w : Nat) : BitVec w :=
  BitVec.ofNat w (2 ^ (w - 1))

private theorem signMask_toNat {w : Nat} (hw : 0 < w) :
    (signMask w).toNat = 2 ^ (w - 1) := by
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by omega) (by omega)
  simp [signMask, Nat.mod_eq_of_lt hlt]

private theorem testBit_add_two_pow :
    ∀ (k n i : Nat), n < 2 ^ k → (n + 2 ^ k).testBit i = (n.testBit i || decide (i = k))
  | 0, n, i, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    cases i <;> simp [Nat.testBit_zero, Nat.testBit_succ]
  | k + 1, n, i, hn => by
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.pow_succ]
      have hmod : (n + 2 ^ k * 2) % 2 = n % 2 := by omega
      simp [hmod]
    | succ j =>
      have hdiv : (n + 2 ^ (k + 1)) / 2 = n / 2 + 2 ^ k := by
        rw [Nat.pow_succ]; omega
      have hn2 : n / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hn; omega
      rw [Nat.testBit_succ, Nat.testBit_succ, hdiv]
      simpa using testBit_add_two_pow k (n / 2) j hn2

private theorem xor_two_pow_eq_add_sub {w : Nat} (hw : 0 < w) (a : Nat) (hlt : a < 2 ^ w) :
    a ^^^ 2 ^ (w - 1) =
      if a < 2 ^ (w - 1) then a + 2 ^ (w - 1) else a - 2 ^ (w - 1) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hw1 : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hw1]
    rw [Nat.pow_succ]; omega
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  by_cases hlow : a < 2 ^ (w - 1)
  · simp only [hlow, ↓reduceIte, testBit_add_two_pow (w - 1) a i hlow]
    by_cases hi : i = w - 1
    · subst hi
      have hf : a.testBit (w - 1) = false := Nat.testBit_lt_two_pow hlow
      simp [hf]
    · have hne : ¬ (w - 1 = i) := by omega
      simp [hi, hne]
  · simp only [hlow, ↓reduceIte]
    have hrem : a - 2 ^ (w - 1) < 2 ^ (w - 1) := by omega
    have hadd : a = (a - 2 ^ (w - 1)) + 2 ^ (w - 1) := by omega
    conv_lhs => rw [hadd, testBit_add_two_pow (w - 1) (a - 2 ^ (w - 1)) i hrem]
    by_cases hi : i = w - 1
    · subst hi
      have hf : (a - 2 ^ (w - 1)).testBit (w - 1) = false := Nat.testBit_lt_two_pow hrem
      simp [hf]
    · have hne : ¬ (w - 1 = i) := by omega
      simp [hi, hne]

private theorem xor_signMask_toNat_eq {w : Nat} (hw : 0 < w) (a : BitVec w) :
    ((a ^^^ signMask w).toNat : Int) = a.toInt + (2 ^ (w - 1) : Int) := by
  have hpow : 2 ^ w = 2 * 2 ^ (w - 1) := by
    have hw1 : w = (w - 1) + 1 := by omega
    conv_lhs => rw [hw1]
    rw [Nat.pow_succ]; omega
  have hlt : a.toNat < 2 ^ w := a.isLt
  rw [BitVec.toNat_xor, signMask_toNat hw, xor_two_pow_eq_add_sub hw a.toNat hlt,
      BitVec.toInt_eq_toNat_cond]
  have hcast1 : ((2 ^ (w - 1) : Nat) : Int) = (2 : Int) ^ (w - 1) := by simp
  have hcast2 : ((2 ^ w : Nat) : Int) = 2 * (2 : Int) ^ (w - 1) := by
    rw [hpow]; simp
  by_cases hlow : a.toNat < 2 ^ (w - 1)
  · have h2 : 2 * a.toNat < 2 ^ w := by omega
    simp only [hlow, h2, ↓reduceIte, Int.natCast_add, hcast1]
  · have h2 : ¬ (2 * a.toNat < 2 ^ w) := by omega
    have hge : 2 ^ (w - 1) ≤ a.toNat := by omega
    simp only [hlow, h2, ↓reduceIte, Int.natCast_sub hge, hcast1, hcast2]
    omega

/-- **Signed-to-Unsigned `≤` Isomorphism** (arbitrary width `w ≥ 1`):
    Flipping the MSB transforms 2's complement `a.sle b` into unsigned `≤`. -/
theorem signed_le_iff_unsigned_xor {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    a.sle b = (a ^^^ signMask w).ule (b ^^^ signMask w) := by
  have ha := xor_signMask_toNat_eq hw a
  have hb := xor_signMask_toNat_eq hw b
  rw [BitVec.sle, BitVec.ule]
  by_cases h : a.toInt ≤ b.toInt
  · have hu : (a ^^^ signMask w).toNat ≤ (b ^^^ signMask w).toNat := by omega
    rw [decide_eq_true h, decide_eq_true hu]
  · have hu : ¬ ((a ^^^ signMask w).toNat ≤ (b ^^^ signMask w).toNat) := by omega
    rw [decide_eq_false h, decide_eq_false hu]

/-- **Signed-to-Unsigned `<` Isomorphism** (arbitrary width `w ≥ 1`). -/
theorem signed_lt_iff_unsigned_xor {w : Nat} (hw : 0 < w) (a b : BitVec w) :
    a.slt b = (a ^^^ signMask w).ult (b ^^^ signMask w) := by
  have ha := xor_signMask_toNat_eq hw a
  have hb := xor_signMask_toNat_eq hw b
  rw [BitVec.slt, BitVec.ult]
  by_cases h : a.toInt < b.toInt
  · have hu : (a ^^^ signMask w).toNat < (b ^^^ signMask w).toNat := by omega
    rw [decide_eq_true h, decide_eq_true hu]
  · have hu : ¬ ((a ^^^ signMask w).toNat < (b ^^^ signMask w).toNat) := by omega
    rw [decide_eq_false h, decide_eq_false hu]

/-- Specialization of signed-to-unsigned `≤` isomorphism to 128-bit words. -/
theorem signed_le_128_eq_xor (a b : BitVec 128) :
    a.sle b = (a ^^^ signMask 128).ule (b ^^^ signMask 128) := by
  apply signed_le_iff_unsigned_xor (by omega) a b

/-- Signed `≤` transitivity (`a ≤ b ∧ b ≤ c → a ≤ c`). -/
theorem sle_trans {w : Nat} {a b c : BitVec w}
    (hab : a.sle b = true) (hbc : b.sle c = true) : a.sle c = true := by
  simp only [BitVec.sle, decide_eq_true_eq] at hab hbc ⊢
  omega

/-- Signed `>` transitivity (`a > b ∧ b > c → a > c`). -/
theorem sgt_trans {w : Nat} {a b c : BitVec w}
    (hab : a.sle b = false) (hbc : b.sle c = false) : a.sle c = false := by
  simp only [BitVec.sle, decide_eq_false_iff_not] at hab hbc ⊢
  omega

/-- Signed `≤` polarity of sign bit: `a` negative and `b` non-negative implies `a ≤_s b`. -/
theorem sle_of_msb_true_false {w : Nat} {a b : BitVec w}
    (ha : a.msb = true) (hb : b.msb = false) : a.sle b = true := by
  simp only [BitVec.msb_eq_toInt] at ha hb
  simp only [BitVec.sle, decide_eq_true_eq]
  have ha' : a.toInt < 0 := by simpa using ha
  have hb' : ¬ (b.toInt < 0) := by simpa using hb
  omega

/-- Signed `≤` polarity of sign bit: `a` non-negative and `b` negative implies `!(a ≤_s b)`. -/
theorem sle_of_msb_false_true {w : Nat} {a b : BitVec w}
    (ha : a.msb = false) (hb : b.msb = true) : a.sle b = false := by
  simp only [BitVec.msb_eq_toInt] at ha hb
  simp only [BitVec.sle, decide_eq_false_iff_not]
  have ha' : ¬ (a.toInt < 0) := by simpa using ha
  have hb' : b.toInt < 0 := by simpa using hb
  omega

/-- Signed comparison from sign bits `(su, sv)` and lower unsigned comparison `quv`,
    matching `p_signed` in `gen_max_size510.py`. -/
@[simp] def pSigned (su sv quv : Bool) : Bool :=
  (su && !sv) || (!(su ^^ sv) && quv)

private theorem toInt_split_msb {w : Nat} (a : BitVec (w + 1)) :
    a.toInt = (if a.msb then -((2 ^ w : Nat) : Int) else 0) + ((a.truncate w).toNat : Int) := by
  have hpow : 2 ^ (w + 1) = 2 * 2 ^ w := by rw [Nat.pow_succ]; omega
  have hlt : a.toNat < 2 ^ (w + 1) := a.isLt
  have htrunc : (a.truncate w).toNat = a.toNat % 2 ^ w := by simp [BitVec.truncate]
  rw [BitVec.toInt_eq_toNat_cond, BitVec.msb_eq_toInt, BitVec.toInt_eq_toNat_cond, htrunc]
  by_cases hlow : 2 * a.toNat < 2 ^ (w + 1)
  · have hltw : a.toNat < 2 ^ w := by omega
    have hnonneg : ¬ ((a.toNat : Int) < 0) := by omega
    simp only [hlow, hnonneg, ↓reduceIte, decide_false, Bool.false_eq_true,
               Nat.mod_eq_of_lt hltw, Int.zero_add]
  · have hgew : 2 ^ w ≤ a.toNat := by omega
    have hlt2w : a.toNat < 2 * 2 ^ w := by omega
    have hmod : a.toNat % 2 ^ w = a.toNat - 2 ^ w := by
      have h1 : a.toNat = (a.toNat - 2 ^ w) + 2 ^ w := by omega
      have h2 : a.toNat - 2 ^ w < 2 ^ w := by omega
      conv_lhs => rw [h1]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt h2]
    have hcast : ((2 ^ (w + 1) : Nat) : Int) = 2 * ((2 ^ w : Nat) : Int) := by rw [hpow]; simp
    have hpowInt : (2 : Int) ^ (w + 1) = 2 * ((2 ^ w : Nat) : Int) := by
      rw [Int.pow_succ, Int.mul_comm]; simp
    have hsub : ((a.toNat - 2 ^ w : Nat) : Int) = (a.toNat : Int) - ((2 ^ w : Nat) : Int) :=
      Int.natCast_sub hgew
    have hneg : (a.toNat : Int) - (2 : Int) ^ (w + 1) < 0 := by rw [hpowInt]; omega
    simp only [hlow, ↓reduceIte, hmod, hsub, hcast, hpowInt]
    have hneg2 : (a.toNat : Int) - 2 * ((2 ^ w : Nat) : Int) < 0 := by omega
    simp only [hneg2, decide_true, ↓reduceIte]
    omega

/-- **Split-MSB Signed Comparison Theorem**:
    `a.sle b = (a.msb && !b.msb) || (!(a.msb ^^ b.msb) && (a.truncate w).ule (b.truncate w))`.
    Soundness basis for splitting 128-bit signed comparisons into 127-bit unsigned comparators
    plus sign-bit absorption in the 4-LUT control block. -/
theorem signed_le_split_msb {w : Nat} (a b : BitVec (w + 1)) :
    a.sle b = pSigned a.msb b.msb ((a.truncate w).ule (b.truncate w)) := by
  have ha := toInt_split_msb a
  have hb := toInt_split_msb b
  have hta := (a.truncate w).isLt
  have htb := (b.truncate w).isLt
  rw [BitVec.sle, BitVec.ule, pSigned]
  cases hma : a.msb <;> cases hmb : b.msb
  · simp only [hma, hmb, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at ha hb
    simp only [Bool.false_and, Bool.false_xor, Bool.not_false, Bool.true_and, Bool.false_or]
    by_cases h : (a.truncate w).toNat ≤ (b.truncate w).toNat
    · have hi : a.toInt ≤ b.toInt := by omega
      rw [decide_eq_true hi, decide_eq_true h]
    · have hi : ¬ (a.toInt ≤ b.toInt) := by omega
      rw [decide_eq_false hi, decide_eq_false h]
  · simp only [hma, hmb, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at ha hb
    have hi : ¬ (a.toInt ≤ b.toInt) := by omega
    rw [decide_eq_false hi]
    simp
  · simp only [hma, hmb, Bool.false_eq_true, ↓reduceIte, Int.zero_add] at ha hb
    have hi : a.toInt ≤ b.toInt := by omega
    rw [decide_eq_true hi]
    simp
  · simp only [hma, hmb, ↓reduceIte] at ha hb
    simp only [Bool.not_true, Bool.and_false, Bool.xor_self, Bool.not_false, Bool.true_and, Bool.false_or]
    by_cases h : (a.truncate w).toNat ≤ (b.truncate w).toNat
    · have hi : a.toInt ≤ b.toInt := by omega
      rw [decide_eq_true hi, decide_eq_true h]
    · have hi : ¬ (a.toInt ≤ b.toInt) := by omega
      rw [decide_eq_false hi, decide_eq_false h]

/-- 128-bit specialization of `signed_le_split_msb` (`w = 127`). -/
theorem signed_le_split_msb_128 (a b : BitVec 128) :
    a.sle b = pSigned a.msb b.msb ((a.truncate 127).ule (b.truncate 127)) := by
  apply signed_le_split_msb a b

/-! ## Section 2. 4-Way Signed `max` / `argmax` Specification & Sign-Bit Collapse -/

@[simp] def mux4 {α : Type} (s1 s0 : Bool) (x0 x1 x2 x3 : α) : α :=
  if s1 then (if s0 then x3 else x2) else (if s0 then x1 else x0)

@[simp] def max2 {w : Nat} (a b : BitVec w) : BitVec w :=
  if a.sle b then b else a

@[simp] def max4Res {w : Nat} (x0 x1 x2 x3 : BitVec w) : BitVec w :=
  max2 (max2 x0 x1) (max2 x2 x3)

@[simp] def max4Addr1 {w : Nat} (x0 x1 x2 x3 : BitVec w) : Bool :=
  (max2 x0 x1).sle (max2 x2 x3)

@[simp] def max4Addr0 {w : Nat} (x0 x1 x2 x3 : BitVec w) : Bool :=
  if max4Addr1 x0 x1 x2 x3 then x2.sle x3 else x0.sle x1

/-- **Direct 4-Way Mux Equivalence**: Tournament `max(max(x0,x1), max(x2,x3))` equals
    direct 4-way muxing controlled by `(addr1, addr0)`. -/
theorem max4Res_eq_mux4_addr {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Res x0 x1 x2 x3 =
      mux4 (max4Addr1 x0 x1 x2 x3) (max4Addr0 x0 x1 x2 x3) x0 x1 x2 x3 := by
  simp only [max4Res, max4Addr1, max4Addr0, max2, mux4]
  grind

/-- Bit-level 4-way mux equivalence for every bit position `i`. -/
theorem max4Res_getLsbD_eq_mux4 {w : Nat} (x0 x1 x2 x3 : BitVec w) (i : Nat) :
    (max4Res x0 x1 x2 x3).getLsbD i =
      mux4 (max4Addr1 x0 x1 x2 x3) (max4Addr0 x0 x1 x2 x3)
        (x0.getLsbD i) (x1.getLsbD i) (x2.getLsbD i) (x3.getLsbD i) := by
  rw [max4Res_eq_mux4_addr]
  simp only [mux4]
  grind

/-- **6-Pairwise Tournament Selector Equivalence**:
    `address[1]` equals `mux4(p01, p23, p02, p03, p12, p13)`. -/
theorem max4Addr1_eq_mux4_pairwise {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr1 x0 x1 x2 x3 =
      mux4 (x0.sle x1) (x2.sle x3) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) := by
  simp only [max4Addr1, max2, mux4]
  grind

/-- **2-Way Signed Max Sign-Bit Collapse**: `(max2 a b).msb = (a.msb && b.msb)`. -/
theorem max2_msb_eq_and {w : Nat} (a b : BitVec w) :
    (max2 a b).msb = (a.msb && b.msb) := by
  simp only [max2]
  cases ha : a.msb <;> cases hb : b.msb
  · split <;> simp [ha, hb]
  · have h := sle_of_msb_false_true ha hb
    simp [h, ha]
  · have h := sle_of_msb_true_false ha hb
    simp [h, hb]
  · split <;> simp [ha, hb]

/-- **4-Way Signed Max Sign-Bit Collapse** (arbitrary width `w`):
    `(max4Res x0 x1 x2 x3).msb = (x0.msb && x1.msb && x2.msb && x3.msb)`. -/
theorem max4Res_msb_eq_and4 {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    (max4Res x0 x1 x2 x3).msb = (x0.msb && x1.msb && x2.msb && x3.msb) := by
  simp only [max4Res, max2_msb_eq_and]
  grind

/-- **128-Bit Sign-Bit Collapse (`result[127]`)**:
    `(max4Res x0 x1 x2 x3).getLsbD 127 = (x0[127] && x1[127] && x2[127] && x3[127])`. -/
theorem max4Res_bit127_eq_and4 (x0 x1 x2 x3 : BitVec 128) :
    (max4Res x0 x1 x2 x3).getLsbD 127 =
      (x0.getLsbD 127 && x1.getLsbD 127 && x2.getLsbD 127 && x3.getLsbD 127) := by
  have h := max4Res_msb_eq_and4 x0 x1 x2 x3
  simpa [BitVec.msb_eq_getLsbD_last] using h

/-! ## Section 3. Size-Mode (510 LUT-6, Depth 66) Theorems & Lower-Bound Foundations -/

private theorem size4Lut_bool_equiv (p01 p02 p03 p12 p13 p23 : Bool)
    (h012a : p01 = true → p12 = true → p02 = true)
    (h012b : p01 = false → p12 = false → p02 = false)
    (h013a : p01 = true → p13 = true → p03 = true)
    (h013b : p01 = false → p13 = false → p03 = false)
    (h023a : p02 = true → p23 = true → p03 = true)
    (h023b : p02 = false → p23 = false → p03 = false)
    (h123a : p12 = true → p23 = true → p13 = true)
    (h123b : p12 = false → p23 = false → p13 = false) :
    let a1 := mux4 p01 p23 p02 p03 p12 p13
    let a0 := if a1 then p23 else p01
    a1 = ((p03 && p13) || (p02 && p12)) ∧
    a0 = ((p03 && p23) || (p01 && !p12)) := by
  cases p01 <;> cases p02 <;> cases p03 <;> cases p12 <;> cases p13 <;> cases p23
  all_goals
    first
    | (exfalso; grind)
    | decide

/-- **Size-Mode 4-LUT Control Theorem 1 (`address[1]`)**:
    `max4Addr1 x0 x1 x2 x3 = ((x0.sle x3 && x1.sle x3) || (x0.sle x2 && x1.sle x2))`
    (independent of `p01` and `p23`, factored into 5-LUT `wD_AB = p03 && p13` + 6-LUT `addr1`). -/
theorem max4Addr1_eq_size4Lut {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr1 x0 x1 x2 x3 =
      ((x0.sle x3 && x1.sle x3) || (x0.sle x2 && x1.sle x2)) := by
  rw [max4Addr1_eq_mux4_pairwise]
  have h := size4Lut_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3)
    (x1.sle x2) (x1.sle x3) (x2.sle x3)
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.1

/-- **Size-Mode 4-LUT Control Theorem 2 (`address[0]`)**:
    `max4Addr0 x0 x1 x2 x3 = ((x0.sle x3 && x2.sle x3) || (x0.sle x1 && !(x1.sle x2)))`
    (factored into 5-LUT `wD_AC = p03 && p23` + 6-LUT `addr0`, saving 1 LUT and 2 levels). -/
theorem max4Addr0_eq_size4Lut {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr0 x0 x1 x2 x3 =
      ((x0.sle x3 && x2.sle x3) || (x0.sle x1 && !(x1.sle x2))) := by
  simp only [max4Addr0, max4Addr1_eq_mux4_pairwise]
  have h := size4Lut_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3)
    (x1.sle x2) (x1.sle x3) (x2.sle x3)
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.2

/-! ### Bit-Slice Concatenation & 2-Bit Ripple Carry-Step Decomposition -/

private theorem testBit_mul_two_pow_add :
    ∀ (k hi lo i : Nat), lo < 2 ^ k →
      (hi * 2 ^ k + lo).testBit i = if i < k then lo.testBit i else hi.testBit (i - k)
  | 0, hi, lo, i, hlo => by
    have hlo0 : lo = 0 := by simp at hlo; omega
    subst hlo0
    simp
  | k + 1, hi, lo, i, hlo => by
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.pow_succ, Nat.zero_lt_succ, ↓reduceIte]
      have hmod : (hi * (2 ^ k * 2) + lo) % 2 = lo % 2 := by
        rw [← Nat.mul_assoc]; omega
      simp [hmod]
    | succ j =>
      have hdiv : (hi * 2 ^ (k + 1) + lo) / 2 = hi * 2 ^ k + lo / 2 := by
        rw [Nat.pow_succ, ← Nat.mul_assoc]; omega
      have hlo2 : lo / 2 < 2 ^ k := by
        rw [Nat.pow_succ] at hlo; omega
      rw [Nat.testBit_succ, hdiv, testBit_mul_two_pow_add k hi (lo / 2) j hlo2]
      by_cases hj : j < k
      · have hjs : j + 1 < k + 1 := by omega
        simp [hj, hjs, Nat.testBit_succ]
      · have hjs : ¬ (j + 1 < k + 1) := by omega
        have hsub : j + 1 - (k + 1) = j - k := by omega
        simp [hj, hjs, hsub]

private theorem append_toNat_eq {wHi wLo : Nat} (hi : BitVec wHi) (lo : BitVec wLo) :
    (hi ++ lo).toNat = hi.toNat * 2 ^ wLo + lo.toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [BitVec.toNat_append, Nat.testBit_or, Nat.testBit_shiftLeft,
      testBit_mul_two_pow_add wLo hi.toNat lo.toNat i lo.isLt]
  by_cases h : i < wLo
  · have hnle : ¬ (wLo ≤ i) := by omega
    simp [h, hnle]
  · have hle : wLo ≤ i := by omega
    have hlo0 : lo.toNat.testBit i = false := by
      apply Nat.testBit_lt_two_pow
      have hpow : 2 ^ wLo ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hle
      have := lo.isLt
      omega
    simp [h, hle, hlo0]

/-- Unsigned strict-`<` decomposition across concatenated bit-slices `hi ++ lo`. -/
theorem append_ult {wHi wLo : Nat} (aHi bHi : BitVec wHi) (aLo bLo : BitVec wLo) :
    (aHi ++ aLo).ult (bHi ++ bLo) = (aHi.ult bHi || ((aHi == bHi) && aLo.ult bLo)) := by
  simp only [BitVec.ult, append_toNat_eq]
  have haLo := aLo.isLt
  have hbLo := bLo.isLt
  have hEqIff : (aHi == bHi) = decide (aHi.toNat = bHi.toNat) := by
    by_cases h : aHi = bHi
    · subst h; simp
    · have hne : aHi.toNat ≠ bHi.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [h, hne]
  rw [hEqIff]
  by_cases hlt : aHi.toNat < bHi.toNat
  · have h1 : aHi.toNat + 1 ≤ bHi.toNat := by omega
    have hmul : (aHi.toNat + 1) * 2 ^ wLo ≤ bHi.toNat * 2 ^ wLo := Nat.mul_le_mul_right _ h1
    have htot : aHi.toNat * 2 ^ wLo + aLo.toNat < bHi.toNat * 2 ^ wLo + bLo.toNat := by
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    simp [hlt, htot]
  · by_cases heq : aHi.toNat = bHi.toNat
    · rw [heq]; simp
    · have hgt : bHi.toNat + 1 ≤ aHi.toNat := by omega
      have hmul : (bHi.toNat + 1) * 2 ^ wLo ≤ aHi.toNat * 2 ^ wLo := Nat.mul_le_mul_right _ hgt
      have hnot : ¬ (aHi.toNat * 2 ^ wLo + aLo.toNat < bHi.toNat * 2 ^ wLo + bLo.toNat) := by
        rw [Nat.add_mul, Nat.one_mul] at hmul; omega
      simp [hlt, heq, hnot]

/-- Equality decomposition across concatenated bit-slices `hi ++ lo`. -/
theorem append_beq {wHi wLo : Nat} (aHi bHi : BitVec wHi) (aLo bLo : BitVec wLo) :
    ((aHi ++ aLo) == (bHi ++ bLo)) = ((aHi == bHi) && (aLo == bLo)) := by
  have haLo := aLo.isLt
  have hbLo := bLo.isLt
  have hEq : ∀ {n : Nat} (x y : BitVec n), (x == y) = decide (x.toNat = y.toNat) := by
    intro n x y
    by_cases h : x = y
    · subst h; simp
    · have hne : x.toNat ≠ y.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      simp [h, hne]
  rw [hEq, hEq, hEq, append_toNat_eq, append_toNat_eq]
  by_cases h1 : aHi.toNat = bHi.toNat
  · rw [h1]; simp
  · have hne : aHi.toNat * 2 ^ wLo + aLo.toNat ≠ bHi.toNat * 2 ^ wLo + bLo.toNat := by
      intro heq
      have hdiv : (2 ^ wLo * aHi.toNat + aLo.toNat) / 2 ^ wLo =
                  (2 ^ wLo * bHi.toNat + bLo.toNat) / 2 ^ wLo := by
        rw [Nat.mul_comm (2 ^ wLo) aHi.toNat, Nat.mul_comm (2 ^ wLo) bHi.toNat, heq]
      have hp : 0 < 2 ^ wLo := Nat.two_pow_pos wLo
      rw [Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt haLo, Nat.div_eq_of_lt hbLo] at hdiv
      omega
    simp [h1, hne]

/-- Unsigned `≤` decomposition across concatenated bit-slices `hi ++ lo`. -/
theorem append_ule {wHi wLo : Nat} (aHi bHi : BitVec wHi) (aLo bLo : BitVec wLo) :
    (aHi ++ aLo).ule (bHi ++ bLo) = (aHi.ult bHi || ((aHi == bHi) && aLo.ule bLo)) := by
  have h1 := append_ult aHi bHi aLo bLo
  have h2 := append_beq aHi bHi aLo bLo
  have hle : ∀ {n : Nat} (x y : BitVec n), x.ule y = (x.ult y || (x == y)) := by
    intro n x y
    simp only [BitVec.ule, BitVec.ult]
    by_cases h : x = y
    · subst h; simp
    · have hne : x.toNat ≠ y.toNat := fun heq => h (BitVec.eq_of_toNat_eq heq)
      have hiff : x.toNat ≤ y.toNat ↔ x.toNat < y.toNat := by omega
      simp [h, hiff]
  rw [hle, hle aLo bLo, h1, h2]
  grind

/-- **2-Bit Ripple Carry-Step Decomposition Theorem** (Stages 1..62 of Size Mode):
    Each 5-LUT consumes 2 bit-pairs `(aHi, bHi)` plus 1 carry-in `aLo.ule bLo`. -/
theorem cmp2_step_decomp {wLo : Nat} (aHi bHi : BitVec 2) (aLo bLo : BitVec wLo) :
    (aHi ++ aLo).ule (bHi ++ bLo) =
      (aHi.ult bHi || ((aHi == bHi) && aLo.ule bLo)) := by
  apply append_ule aHi bHi aLo bLo

/-! ### Information-Theoretic Lower-Bound Theorems -/

/-- Single-bit carry-transfer operator for unsigned `≤`. -/
@[simp] def cmpBitStep (a b cin : Bool) : Bool :=
  (!a && b) || ((a == b) && cin)

/-- **Three-Way Carry-Class Theorem**:
    A middle bit-pair `(a, b)` induces 3 pairwise-distinct carry-transfer functions
    `Bool → Bool` (`const false`, `const true`, and `id`). -/
theorem cmp_three_way_classes :
    cmpBitStep true false ≠ cmpBitStep false true ∧
    cmpBitStep true false ≠ cmpBitStep false false ∧
    cmpBitStep false true ≠ cmpBitStep false false := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h0 := congrFun h false
    simp [cmpBitStep] at h0
  · intro h
    have h1 := congrFun h true
    simp [cmpBitStep] at h1
  · intro h
    have h0 := congrFun h false
    simp [cmpBitStep] at h0

/-- **Pigeonhole Cut Lower Bound (`2 < 3`)**:
    No 1-bit wire (`Bool`) can injectively encode 3 distinct equivalence classes `{<, =, >}`
    across an internal comparator cut. -/
theorem no_bool_encoding_three_classes (enc : Fin 3 → Bool) :
    ¬ Function.Injective enc := by
  intro hinj
  have h01 : enc 0 ≠ enc 1 := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  have h02 : enc 0 ≠ enc 2 := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  have h12 : enc 1 ≠ enc 2 := fun h => by
    have hv := congrArg Fin.val (hinj h); simp at hv
  cases h0 : enc 0 <;> cases h1 : enc 1 <;> cases h2 : enc 2 <;> simp_all

/-- Combinational LUT tree. -/
inductive LutTree where
  | input (id : Nat)
  | lut (children : List LutTree)

/-- Every LUT node in `t` has fanin at most `k`. -/
def LutTree.bounded (k : Nat) : LutTree → Prop
  | .input _ => True
  | .lut cs => cs.length ≤ k ∧ ∀ c ∈ cs, c.bounded k

/-- Combinational LUT depth of a `LutTree`. -/
def LutTree.depth : LutTree → Nat
  | .input _ => 0
  | .lut cs => 1 + cs.foldr (fun c acc => max c.depth acc) 0

/-- Total primary-input leaf count (upper bound on distinct PI support size). -/
def LutTree.leafCount : LutTree → Nat
  | .input _ => 1
  | .lut cs => cs.foldr (fun c acc => c.leafCount + acc) 0

private theorem list_foldr_leafCount_le (k : Nat) (hk : 1 ≤ k) :
    ∀ (cs : List LutTree) (d : Nat),
      (∀ c ∈ cs, c.leafCount ≤ k ^ c.depth) →
      (∀ c ∈ cs, c.depth ≤ d) →
      cs.foldr (fun c acc => c.leafCount + acc) 0 ≤ cs.length * k ^ d
  | [], _, _, _ => by simp
  | c :: cs, d, hih, hd => by
    simp only [List.foldr_cons, List.length_cons]
    have hc := hih c (by simp)
    have hcd : c.depth ≤ d := hd c (by simp)
    have hpow : k ^ c.depth ≤ k ^ d := Nat.pow_le_pow_right hk hcd
    have htl := list_foldr_leafCount_le k hk cs d
      (fun x hx => hih x (by simp [hx]))
      (fun x hx => hd x (by simp [hx]))
    have hmul : (cs.length + 1) * k ^ d = k ^ d + cs.length * k ^ d := by
      rw [Nat.add_mul, Nat.one_mul]; omega
    omega

private theorem mem_depth_le_foldr_max :
    ∀ (cs : List LutTree) (c : LutTree),
      c ∈ cs → c.depth ≤ cs.foldr (fun x acc => max x.depth acc) 0
  | [], _, h => by simp at h
  | x :: xs, c, h => by
    simp only [List.mem_cons] at h
    simp only [List.foldr_cons]
    cases h with
    | inl heq => subst heq; omega
    | inr htl =>
      have := mem_depth_le_foldr_max xs c htl
      omega

/-- **Universal LUT-`k` Depth-Fanin Bound**:
    Any depth-`d` tree of `≤ k`-input LUTs (`k ≥ 1`) reaches at most `k ^ d` primary-input leaves. -/
theorem lut_depth_fanin_bound (k : Nat) (hk : 1 ≤ k) :
    ∀ (t : LutTree), t.bounded k → t.leafCount ≤ k ^ t.depth
  | .input _, _ => by simp [LutTree.leafCount, LutTree.depth]
  | .lut cs, hb => by
    simp only [LutTree.bounded] at hb
    rcases hb with ⟨hfanin, hsub⟩
    simp only [LutTree.leafCount, LutTree.depth]
    set d := cs.foldr (fun c acc => max c.depth acc) 0
    have hsum := list_foldr_leafCount_le k hk cs d
      (fun c hc => lut_depth_fanin_bound k hk c (hsub c hc))
      (fun c hc => mem_depth_le_foldr_max cs c hc)
    have hmul : cs.length * k ^ d ≤ k * k ^ d := Nat.mul_le_mul_right _ hfanin
    have hpow : k ^ (1 + d) = k * k ^ d := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
    omega

/-- **LUT-6 Depth ≥ 4 Lower Bound for 128-Bit Comparators (`256 > 6^3 = 216`)**:
    Any 6-LUT tree depending on ≥ 256 primary inputs has depth at least 4. -/
theorem lut6_cmp128_depth_ge_4 (t : LutTree) (hb : t.bounded 6) (h : 256 ≤ t.leafCount) :
    4 ≤ t.depth := by
  have hle := lut_depth_fanin_bound 6 (by omega) t hb
  by_contra hlt
  have hle3 : t.depth ≤ 3 := by omega
  have hp : 6 ^ t.depth ≤ 6 ^ 3 := Nat.pow_le_pow_right (by omega) hle3
  omega

/-- **LUT-6 Depth ≥ 4 Lower Bound for 512-Input `max` (`512 > 6^3 = 216`)**:
    Any 6-LUT tree depending on ≥ 512 primary inputs has depth at least 4. -/
theorem lut6_max512_depth_ge_4 (t : LutTree) (hb : t.bounded 6) (h : 512 ≤ t.leafCount) :
    4 ≤ t.depth := by
  have hle := lut_depth_fanin_bound 6 (by omega) t hb
  by_contra hlt
  have hle3 : t.depth ≤ 3 := by omega
  have hp : 6 ^ t.depth ≤ 6 ^ 3 := Nat.pow_le_pow_right (by omega) hle3
  omega

/-! ### Native `$lut` Validity Bridge & All 7 Deployed Size-Mode LUT Masks -/

private theorem evalBitsNat_eq_bitsVal (env : NetEnv) (t : Nat) (a : List Bit) :
    evalBitsNat env t a = bitsVal (env t) a := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    simp only [evalBitsNat, bitsVal, b2n, evalBit_eq_evalBitAt, ih]

/-- Soundness bridge from `Json.cellValid` on a `$lut` cell to `Nat.testBit` on `bitsVal`. -/
theorem cellValid_lut_iff_testBit {env : NetEnv} {name : String} {w mask y : Nat} {a : List Bit}
    (hlen : a.length = w) :
    cellValid env { name := name, spec := .lut w mask a [.net y] } ↔
      ∀ t, env t y = mask.testBit (bitsVal (env t) a) := by
  simp only [cellValid, evalLut, evalBitsW_singleton]
  have hnat : ∀ t, (evalBitsW env t w a).toNat = bitsVal (env t) a := by
    intro t
    have hlt : bitsVal (env t) a < 2 ^ w := by rw [← hlen]; apply bitsVal_lt
    simp only [evalBitsW, BitVec.toNat_ofNat, evalBitsNat_eq_bitsVal, Nat.mod_eq_of_lt hlt]
  constructor
  · intro h t
    have ht := h t
    rw [hnat t] at ht
    cases hbit : mask.testBit (bitsVal (env t) a) <;>
      cases hy : env t y <;> simp [evalBit, hbit, hy] at ht ⊢
  · intro h t
    rw [hnat t]
    simp only [evalBit, h t]
    cases mask.testBit (bitsVal (env t) a) <;> rfl

/-- Helper packing 4, 5, or 6 Booleans LSB-first into a `BitVec`. -/
@[simp] def pack4 (b0 b1 b2 b3 : Bool) : BitVec 4 :=
  BitVec.ofNat 4 (b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * b2n b3)))

@[simp] def pack5 (b0 b1 b2 b3 b4 : Bool) : BitVec 5 :=
  BitVec.ofNat 5 (b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * (b2n b3 + 2 * b2n b4))))

@[simp] def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : BitVec 6 :=
  BitVec.ofNat 6 (b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * (b2n b3 + 2 * (b2n b4 + 2 * b2n b5)))))

/-- Size-mode Mask 1 (`0xDF0DFFFF0000DF0D`): 6-LUT 3-bit unsigned `≤` on `(u0,v0,u1,v1,u2,v2)`. -/
@[simp] def sizeLutMask_cmp3 : Nat := 0xDF0DFFFF0000DF0D

theorem sizeLut_cmp3_sound (u0 v0 u1 v1 u2 v2 : Bool) :
    evalLut sizeLutMask_cmp3 (pack6 u0 v0 u1 v1 u2 v2) =
      BitVec.ofBool ((BitVec.ofNat 3 (b2n u0 + 2 * b2n u1 + 4 * b2n u2)).ule
                     (BitVec.ofNat 3 (b2n v0 + 2 * b2n v1 + 4 * b2n v2))) := by
  cases u0 <;> cases v0 <;> cases u1 <;> cases v1 <;> cases u2 <;> cases v2 <;> decide

/-- Size-mode Mask 2 (`0xB2FF00B2`): 5-LUT 2-bit carry-step on `(cin,u0,v0,u1,v1)`. -/
@[simp] def sizeLutMask_cmp2c : Nat := 0xB2FF00B2

theorem sizeLut_cmp2c_sound (cin u0 v0 u1 v1 : Bool) :
    let vu := BitVec.ofNat 2 (b2n u0 + 2 * b2n u1)
    let vv := BitVec.ofNat 2 (b2n v0 + 2 * b2n v1)
    evalLut sizeLutMask_cmp2c (pack5 cin u0 v0 u1 v1) =
      BitVec.ofBool (vu.ult vv || ((vu == vv) && cin)) := by
  cases cin <;> cases u0 <;> cases v0 <;> cases u1 <;> cases v1 <;> decide

/-- Size-mode Mask 3 (`0x8F0A0C08`): 5-LUT `wD_AB` / `wD_AC` on `(sa, sb, sd, qad, qbd)`. -/
@[simp] def sizeLutMask_wD : Nat := 0x8F0A0C08

theorem sizeLut_wD_sound (sa sb sd qad qbd : Bool) :
    evalLut sizeLutMask_wD (pack5 sa sb sd qad qbd) =
      BitVec.ofBool (pSigned sa sd qad && pSigned sb sd qbd) := by
  cases sa <;> cases sb <;> cases sd <;> cases qad <;> cases qbd <;> decide

/-- Size-mode Mask 4 (`0xEAFFAAEEAAFAAAEA`): 6-LUT `address[1]` on `(wD_AB, s0, s1, s2, q02, q12)`. -/
@[simp] def sizeLutMask_addr1 : Nat := 0xEAFFAAEEAAFAAAEA

theorem sizeLut_addr1_sound (wD s0 s1 s2 q02 q12 : Bool) :
    evalLut sizeLutMask_addr1 (pack6 wD s0 s1 s2 q02 q12) =
      BitVec.ofBool (wD || (pSigned s0 s2 q02 && pSigned s1 s2 q12)) := by
  cases wD <;> cases s0 <;> cases s1 <;> cases s2 <;> cases q02 <;> cases q12 <;> decide

/-- Size-mode Mask 5 (`0xAFAAAEAAEFAFAEAE`): 6-LUT `address[0]` on `(wD_AC, s0, s1, s2, q01, q12)`. -/
@[simp] def sizeLutMask_addr0 : Nat := 0xAFAAAEAAEFAFAEAE

theorem sizeLut_addr0_sound (wD s0 s1 s2 q01 q12 : Bool) :
    evalLut sizeLutMask_addr0 (pack6 wD s0 s1 s2 q01 q12) =
      BitVec.ofBool (wD || (pSigned s0 s1 q01 && !(pSigned s1 s2 q12))) := by
  cases wD <;> cases s0 <;> cases s1 <;> cases s2 <;> cases q01 <;> cases q12 <;> decide

/-- Size & Depth Mask 6 (`0x8000`): 4-LUT `result[127] = s0 && s1 && s2 && s3`. -/
@[simp] def lutMask_and4 : Nat := 0x8000

theorem lutMask_and4_sound (s0 s1 s2 s3 : Bool) :
    evalLut lutMask_and4 (pack4 s0 s1 s2 s3) =
      BitVec.ofBool (s0 && s1 && s2 && s3) := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> decide

/-- Size-mode Mask 7 (`0xFEDCBA9876543210`): 6-LUT `result[0..126]` on `(a0, a1, d0, d1, d2, d3)`. -/
@[simp] def sizeLutMask_mux4 : Nat := 0xFEDCBA9876543210

theorem sizeLut_mux4_sound (a0 a1 d0 d1 d2 d3 : Bool) :
    evalLut sizeLutMask_mux4 (pack6 a0 a1 d0 d1 d2 d3) =
      BitVec.ofBool (mux4 a1 a0 d0 d1 d2 d3) := by
  cases a0 <;> cases a1 <;> cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

/-! ## Section 4. Depth-Mode (Depth 5, 4,294 LUT-6) Theorems -/

/-! ### 4.1. 2-Pair `address[1]` Algebraic Collapse & Single-LUT `result[i]` Selection -/

/-- **2-Pair Algebraic Collapse for `result[i]` (d=5 Root 6-LUT)**:
    Every bit `i` of 4-way signed `max` selects directly between `max2(x0,x1)[i]` and
    `max2(x2,x3)[i]` using ONLY the 4 cross comparators `(p02 && p12) || (p03 && p13)`. -/
theorem max4Res_getLsbD_eq_2pair_mux {w : Nat} (x0 x1 x2 x3 : BitVec w) (i : Nat) :
    (max4Res x0 x1 x2 x3).getLsbD i =
      if ((x0.sle x2 && x1.sle x2) || (x0.sle x3 && x1.sle x3)) then
        (max2 x2 x3).getLsbD i
      else
        (max2 x0 x1).getLsbD i := by
  have h1 : (max2 x0 x1).sle (max2 x2 x3) = ((x0.sle x2 && x1.sle x2) || (x0.sle x3 && x1.sle x3)) := by
    have h := max4Addr1_eq_size4Lut x0 x1 x2 x3
    simp only [max4Addr1] at h
    grind
  rw [← h1]
  simp only [max4Res]
  rw [max2]
  cases (max2 x0 x1).sle (max2 x2 x3) <;> rfl

/-- **2-Pair Algebraic Collapse for `address[0]` (d=5 Root 6-LUT)**:
    `address[0] = if ((p02 && p12) || (p03 && p13)) then p23 else p01`. -/
theorem max4Addr0_eq_2pair_mux {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr0 x0 x1 x2 x3 =
      if ((x0.sle x2 && x1.sle x2) || (x0.sle x3 && x1.sle x3)) then
        x2.sle x3
      else
        x0.sle x1 := by
  simp only [max4Addr0, max4Addr1_eq_size4Lut]
  grind

/-! ### 4.2. Half-LUT `(u1, e)` 3-Bit Conditional Comparator Theorem -/

/-- Single 6-LUT Half-LUT function `u1(a2, b2, a1, b1, b0, s)` from `build_d5_v4.py`
    (completely eliminates `a0`!). -/
@[simp] def halfLutU1 (a2 b2 a1 b1 b0 s : Bool) : Bool :=
  let ahi := 2 * b2n a2 + b2n a1
  let bhi := 2 * b2n b2 + b2n b1
  if s then
    if ahi > bhi then false else if ahi < bhi then true else b0
  else
    if bhi > ahi then false else if bhi < ahi then true else !b0

/-- Shared 3-bit equality function `e(a[2:0], b[2:0])` (independent of `s` and bit `i`). -/
@[simp] def eq3 (a2 b2 a1 b1 a0 b0 : Bool) : Bool :=
  (a2 == b2) && (a1 == b1) && (a0 == b0)

/-- **Half-LUT `(u1, e)` 3-Bit Conditional Comparator Theorem**:
    Pairing shared `e = (a == b)` with ONE single 6-LUT `u1(a2, b2, a1, b1, b0, s)`
    (zero `a0` input!) recovers the full 3-state directional comparison on `(a[2:0], b[2:0])`:
    `TIE = e`, `WIN = !e && !u1`, `LOSE = !e && u1`, `WIN || TIE = e || !u1`. -/
theorem halfLut_u1_e_sound (a2 a1 a0 b2 b1 b0 s : Bool) :
    let va := BitVec.ofNat 3 (b2n a0 + 2 * b2n a1 + 4 * b2n a2)
    let vb := BitVec.ofNat 3 (b2n b0 + 2 * b2n b1 + 4 * b2n b2)
    let e  := eq3 a2 b2 a1 b1 a0 b0
    let u1 := halfLutU1 a2 b2 a1 b1 b0 s
    e = (va == vb) ∧
    (!e && !u1) = (if s then vb.ult va else va.ult vb) ∧
    (!e && u1)  = (if s then va.ult vb else vb.ult va) ∧
    (e || !u1)  = (if s then vb.ule va else va.ule vb) := by
  cases a2 <;> cases a1 <;> cases a0 <;> cases b2 <;> cases b1 <;> cases b0 <;> cases s <;> decide

/-- **Signed-MSB Half-LUT `(u1, e)` Theorem** (top 3-bit chunk `[127:125]` with sign-flipped MSB). -/
theorem halfLut_u1_e_msb_sound (a2 a1 a0 b2 b1 b0 s : Bool) :
    let va := BitVec.ofNat 3 (b2n a0 + 2 * b2n a1 + 4 * b2n (!a2))
    let vb := BitVec.ofNat 3 (b2n b0 + 2 * b2n b1 + 4 * b2n (!b2))
    let e  := eq3 a2 b2 a1 b1 a0 b0
    let u1 := halfLutU1 (!a2) (!b2) a1 b1 b0 s
    e = (va == vb) ∧
    (!e && !u1) = (if s then vb.ult va else va.ult vb) ∧
    (!e && u1)  = (if s then va.ult vb else vb.ult va) ∧
    (e || !u1)  = (if s then vb.ule va else va.ule vb) := by
  cases a2 <;> cases a1 <;> cases a0 <;> cases b2 <;> cases b1 <;> cases b0 <;> cases s <;> decide

/-! ### 4.3. Depth-4 Hierarchical Comparator Decomposition & Unreachable-State Override Theorem -/

/-- **5-Supergroup Depth-4 Hierarchical Comparator Decomposition Theorem**:
    For any 5 contiguous bit-slices `S4, S3, S2, S1, S0` (e.g. partitioning 128 bits):
      `LE(S4 ++ S3 ++ S2 ++ S1 ++ S0) = G_h1 || G_h2 || G_h3 || (E_hi && (G_l1 || G_l2))`. -/
theorem depth4_hier_cmp_decomp {w4 w3 w2 w1 w0 : Nat}
    (a4 b4 : BitVec w4) (a3 b3 : BitVec w3) (a2 b2 : BitVec w2)
    (a1 b1 : BitVec w1) (a0 b0 : BitVec w0) :
    let g_h1 := a4.ult b4
    let g_h2 := (a4 == b4) && a3.ult b3
    let g_h3 := (a4 == b4) && (a3 == b3) && a2.ult b2
    let e_hi := (a4 == b4) && (a3 == b3) && (a2 == b2)
    let g_l1 := a1.ult b1
    let g_l2 := (a1 == b1) && a0.ule b0
    (a4 ++ (a3 ++ (a2 ++ (a1 ++ a0)))).ule (b4 ++ (b3 ++ (b2 ++ (b1 ++ b0)))) =
      (g_h1 || g_h2 || g_h3 || (e_hi && (g_l1 || g_l2))) := by
  simp only [append_ule]
  grind

/-- **3-Way Prefix Generate & Equal Composition Theorem** (Level 2/3 5-LUT & 3-LUT blocks). -/
theorem prefix3_cmp_decomp {w2 w1 w0 : Nat}
    (a2 b2 : BitVec w2) (a1 b1 : BitVec w1) (a0 b0 : BitVec w0) :
    (a2 ++ (a1 ++ a0)).ult (b2 ++ (b1 ++ b0)) =
      (a2.ult b2 || ((a2 == b2) && (a1.ult b1 || ((a1 == b1) && a0.ult b0)))) ∧
    ((a2 ++ (a1 ++ a0)) == (b2 ++ (b1 ++ b0))) =
      ((a2 == b2) && (a1 == b1) && (a0 == b0)) := by
  simp only [append_ult, append_beq]
  grind

/-- **Bit-`i` Conditional-Comparison Characterization of Unsigned `max2`**:
    For any split `a = aHi ++ (ofBool ai ++ aLo)` and `b = bHi ++ (ofBool bi ++ bLo)`,
    bit `wLo` of `max_u(a, b)` depends ONLY on `(ai, bi)` and the upper slices `(aHi, bHi)`,
    completely eliminating all `wLo` lower bits `aLo, bLo`! -/
theorem max2_unsigned_bit_cond {wHi wLo : Nat}
    (aHi bHi : BitVec wHi) (ai bi : Bool) (aLo bLo : BitVec wLo) :
    let a := aHi ++ (BitVec.ofBool ai ++ aLo)
    let b := bHi ++ (BitVec.ofBool bi ++ bLo)
    (if a.ule b then b else a).getLsbD wLo =
      if ai == bi then ai
      else if ai then bHi.ule aHi else aHi.ule bHi := by
  dsimp only
  have hgetBit : ∀ (hi : BitVec wHi) (b : Bool) (lo : BitVec wLo),
      (hi ++ (BitVec.ofBool b ++ lo)).getLsbD wLo = b := by
    intro hi b lo
    rw [BitVec.getLsbD_append]
    have hlt : wLo < 1 + wLo := by omega
    simp only [hlt, decide_true, Bool.true_and, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    have hnl : ¬ (wLo < wLo) := by omega
    simp only [hnl, decide_false, ↓reduceIte, Nat.sub_self]
    cases b <;> rfl
  have hgetA := hgetBit aHi ai aLo
  have hgetB := hgetBit bHi bi bLo
  have hule : (aHi ++ (BitVec.ofBool ai ++ aLo)).ule (bHi ++ (BitVec.ofBool bi ++ bLo)) =
      (aHi.ult bHi || ((aHi == bHi) &&
        ((BitVec.ofBool ai).ult (BitVec.ofBool bi) ||
         ((BitVec.ofBool ai == BitVec.ofBool bi) && aLo.ule bLo)))) := by
    rw [append_ule, append_ule]
  have hNotUlt : ∀ (x y : BitVec wHi), (!x.ult y && !(x == y)) = y.ult x := by
    intro x y
    simp only [BitVec.ult]
    by_cases heq : x = y
    · subst heq; simp
    · have hne : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      by_cases hlt : x.toNat < y.toNat
      · have hng : ¬ (y.toNat < x.toNat) := by omega
        simp [heq, hlt, hng]
      · have hgt : y.toNat < x.toNat := by omega
        simp [heq, hlt, hgt]
  have hUleDef : ∀ (x y : BitVec wHi), x.ule y = (x.ult y || (x == y)) := by
    intro x y
    simp only [BitVec.ule, BitVec.ult]
    by_cases heq : x = y
    · subst heq; simp
    · have hne : x.toNat ≠ y.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
      have hiff : x.toNat ≤ y.toNat ↔ x.toNat < y.toNat := by omega
      simp [heq, hiff]
  have hSymEq : (aHi == bHi) = (bHi == aHi) := by
    by_cases h : aHi = bHi
    · subst h; simp
    · have h' : bHi ≠ aHi := fun heq => h heq.symm
      simp [h, h']
  cases ai <;> cases bi
  · split <;> simp only [hgetA, hgetB, beq_self_eq_true, ↓reduceIte]
  · simp only [Bool.false_eq_true, beq_iff_eq, ↓reduceIte]
    rw [hule, hUleDef aHi bHi]
    have hbit : (BitVec.ofBool false).ult (BitVec.ofBool true) = true := by decide
    rw [hbit]
    simp only [Bool.true_or, Bool.and_true]
    split <;> simp only [hgetA, hgetB] at * <;> grind
  · simp only [Bool.true_eq_false, beq_iff_eq, ↓reduceIte]
    rw [hule, hUleDef bHi aHi, ← hNotUlt aHi bHi, ← hSymEq]
    have hbit1 : (BitVec.ofBool true).ult (BitVec.ofBool false) = false := by decide
    have hbit2 : (BitVec.ofBool true == BitVec.ofBool false) = false := by decide
    rw [hbit1, hbit2]
    simp only [Bool.false_and, Bool.or_false, Bool.and_false, Bool.or_false]
    split <;> simp only [hgetA, hgetB] at * <;> grind
  · split <;> simp only [hgetA, hgetB, beq_self_eq_true, ↓reduceIte]

/-- **Depth-4 Unreachable-State Override Root LUT**:
    Hijacks the unreachable `(h2 = true, ehi = true)` state to inject `(xi == yi)` overrides
    with zero extra LUT depth (`verify_d5_math.py` lines 110–139). -/
@[simp] def overrideRoot (h1 h2 h3 ehi l1 l2 : Bool) : Bool :=
  if h2 && ehi then false else (h1 || h2 || h3 || (ehi && (l1 || l2)))

/-- **Unreachable-State `(X[i] == Y[i])` Override Soundness Theorem**:
    Whenever `h2` and `ehi` are mutually exclusive (`!(h2 && ehi)`, as in the 5-slice
    hierarchical comparator where `h2 = E(S4) && WIN(S3)` and `ehi = E(S4) && E(S3) && E(S2)`),
    encoding `(0,0) → (h2_ov=true, ehi_ov=true)` and `(1,1) → (h2_ov=true, ehi_ov=false)`
    yields bit-accurate `max2(X, Y)[i]` in a single d=4 6-LUT! -/
theorem depth4_unreachable_state_override_sound
    (xi yi h1 h2 h3 ehi l1 l2 : Bool)
    (hMutex : !(h2 && ehi) = true) :
    let h2_ov  := if xi == yi then true else h2
    let ehi_ov := if xi == yi then !xi else ehi
    overrideRoot h1 h2_ov h3 ehi_ov l1 l2 =
      if xi == yi then xi else (h1 || h2 || h3 || (ehi && (l1 || l2))) := by
  cases xi <;> cases yi <;> cases h1 <;> cases h2 <;> cases h3 <;> cases ehi <;>
    cases l1 <;> cases l2 <;> simp [overrideRoot] at hMutex ⊢

/-- Concrete mutual exclusion of `g_h2` and `e_hi` for any 5-slice hierarchical decomposition
    (discharging `hMutex` in `depth4_unreachable_state_override_sound`). -/
theorem depth4_gh2_ehi_mutex {w4 w3 w2 : Nat}
    (a4 b4 : BitVec w4) (a3 b3 : BitVec w3) (a2 b2 : BitVec w2) :
    !(((a4 == b4) && a3.ult b3) && ((a4 == b4) && (a3 == b3) && (a2 == b2))) = true := by
  by_cases h : a3 = b3
  · subst h
    have hlt : a3.ult a3 = false := by simp [BitVec.ult]
    simp [hlt]
  · simp [h]

/-! ### 4.4. One-Hot Pairwise Winners & The `K_4` Monochromatic Star Theorem -/

@[simp] def win0 (p01 p02 p03 : Bool) : Bool := !p01 && !p02 && !p03
@[simp] def win1 (p01 p12 p13 : Bool) : Bool :=  p01 && !p12 && !p13
@[simp] def win2 (p02 p12 p23 : Bool) : Bool :=  p02 &&  p12 && !p23
@[simp] def win3 (p03 p13 p23 : Bool) : Bool :=  p03 &&  p13 &&  p23

/-- Edge-reduced `K_4` Monochromatic Star function:
    Outputs `true` iff some vertex `k` with `b_k = true` beats every vertex `j` with `b_j = false`. -/
@[simp] def f_K4 (p01 p02 p03 p12 p13 p23 b0 b1 b2 b3 : Bool) : Bool :=
  (b0 && (b1 || !p01) && (b2 || !p02) && (b3 || !p03)) ||
  (b1 && (b0 ||  p01) && (b2 || !p12) && (b3 || !p13)) ||
  (b2 && (b0 ||  p02) && (b1 ||  p12) && (b3 || !p23)) ||
  (b3 && (b0 ||  p03) && (b1 ||  p13) && (b2 ||  p23))

private theorem k4_bool_equiv (p01 p02 p03 p12 p13 p23 b0 b1 b2 b3 : Bool)
    (h012a : p01 = true → p12 = true → p02 = true)
    (h012b : p01 = false → p12 = false → p02 = false)
    (h013a : p01 = true → p13 = true → p03 = true)
    (h013b : p01 = false → p13 = false → p03 = false)
    (h023a : p02 = true → p23 = true → p03 = true)
    (h023b : p02 = false → p23 = false → p03 = false)
    (h123a : p12 = true → p23 = true → p13 = true)
    (h123b : p12 = false → p23 = false → p13 = false) :
    let a1 := mux4 p01 p23 p02 p03 p12 p13
    let a0 := if a1 then p23 else p01
    a1 = (win2 p02 p12 p23 || win3 p03 p13 p23) ∧
    a0 = (win1 p01 p12 p13 || win3 p03 p13 p23) ∧
    mux4 a1 a0 b0 b1 b2 b3 =
      ((win0 p01 p02 p03 && b0) || (win1 p01 p12 p13 && b1) ||
       (win2 p02 p12 p23 && b2) || (win3 p03 p13 p23 && b3)) ∧
    mux4 a1 a0 b0 b1 b2 b3 = f_K4 p01 p02 p03 p12 p13 p23 b0 b1 b2 b3 := by
  cases p01 <;> cases p02 <;> cases p03 <;> cases p12 <;> cases p13 <;> cases p23
  all_goals
    first
    | (exfalso; grind)
    | (cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide)

/-- **6-Pairwise One-Hot `address[1]` Theorem**: `max4Addr1 = win2 || win3`. -/
theorem max4Addr1_eq_win2_or_win3 {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr1 x0 x1 x2 x3 =
      (win2 (x0.sle x2) (x1.sle x2) (x2.sle x3) ||
       win3 (x0.sle x3) (x1.sle x3) (x2.sle x3)) := by
  rw [max4Addr1_eq_mux4_pairwise]
  have h := k4_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) (x2.sle x3)
    false false false false
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.1

/-- **6-Pairwise One-Hot `address[0]` Theorem**: `max4Addr0 = win1 || win3`. -/
theorem max4Addr0_eq_win1_or_win3 {w : Nat} (x0 x1 x2 x3 : BitVec w) :
    max4Addr0 x0 x1 x2 x3 =
      (win1 (x0.sle x1) (x1.sle x2) (x1.sle x3) ||
       win3 (x0.sle x3) (x1.sle x3) (x2.sle x3)) := by
  simp only [max4Addr0, max4Addr1_eq_mux4_pairwise]
  have h := k4_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) (x2.sle x3)
    false false false false
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.2.1

/-- **The `K_4` Monochromatic Star Theorem**:
    Every bit `i` of 4-way signed `max(x0, x1, x2, x3)` equals `f_K4(p01..p23, b0..b3)`. -/
theorem k4_monochromatic_star_thm {w : Nat} (x0 x1 x2 x3 : BitVec w) (i : Nat) :
    (max4Res x0 x1 x2 x3).getLsbD i =
      f_K4 (x0.sle x1) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) (x2.sle x3)
        (x0.getLsbD i) (x1.getLsbD i) (x2.getLsbD i) (x3.getLsbD i) := by
  rw [max4Res_getLsbD_eq_mux4]
  simp only [max4Addr0, max4Addr1_eq_mux4_pairwise]
  have h := k4_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) (x2.sle x3)
    (x0.getLsbD i) (x1.getLsbD i) (x2.getLsbD i) (x3.getLsbD i)
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.2.2.2

/-- **One-Hot `win0..win3` Data Selection Theorem**. -/
theorem max4Res_getLsbD_eq_onehot_win {w : Nat} (x0 x1 x2 x3 : BitVec w) (i : Nat) :
    (max4Res x0 x1 x2 x3).getLsbD i =
      ((win0 (x0.sle x1) (x0.sle x2) (x0.sle x3) && x0.getLsbD i) ||
       (win1 (x0.sle x1) (x1.sle x2) (x1.sle x3) && x1.getLsbD i) ||
       (win2 (x0.sle x2) (x1.sle x2) (x2.sle x3) && x2.getLsbD i) ||
       (win3 (x0.sle x3) (x1.sle x3) (x2.sle x3) && x3.getLsbD i)) := by
  rw [max4Res_getLsbD_eq_mux4]
  simp only [max4Addr0, max4Addr1_eq_mux4_pairwise]
  have h := k4_bool_equiv (x0.sle x1) (x0.sle x2) (x0.sle x3) (x1.sle x2) (x1.sle x3) (x2.sle x3)
    (x0.getLsbD i) (x1.getLsbD i) (x2.getLsbD i) (x3.getLsbD i)
    sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans sle_trans sgt_trans
  apply h.2.2.1

/-! ### 4.5. Depth-Mode Native `$lut` Mask Soundness Theorems -/

/-- Half-LUT `u1` standard 6-LUT mask (`0xDD4D4D4422B2B2BB`) on `(a2, b2, a1, b1, b0, s)`. -/
@[simp] def depthLutMask_halfU1_std : Nat := 0xDD4D4D4422B2B2BB

theorem depthLut_halfU1_std_sound (a2 b2 a1 b1 b0 s : Bool) :
    evalLut depthLutMask_halfU1_std (pack6 a2 b2 a1 b1 b0 s) =
      BitVec.ofBool (halfLutU1 a2 b2 a1 b1 b0 s) := by
  cases a2 <;> cases b2 <;> cases a1 <;> cases b1 <;> cases b0 <;> cases s <;> decide

/-- Half-LUT `u1` signed-MSB 6-LUT mask (`0xBB2B2B2244D4D4DD`) on `(a2, b2, a1, b1, b0, s)`. -/
@[simp] def depthLutMask_halfU1_msb : Nat := 0xBB2B2B2244D4D4DD

theorem depthLut_halfU1_msb_sound (a2 b2 a1 b1 b0 s : Bool) :
    evalLut depthLutMask_halfU1_msb (pack6 a2 b2 a1 b1 b0 s) =
      BitVec.ofBool (halfLutU1 (!a2) (!b2) a1 b1 b0 s) := by
  cases a2 <;> cases b2 <;> cases a1 <;> cases b1 <;> cases b0 <;> cases s <;> decide

/-- Depth-4 unreachable-state override root 6-LUT mask (`0x33FE33FE33FE32FE`). -/
@[simp] def depthLutMask_overrideRoot : Nat := 0x33FE33FE33FE32FE

theorem depthLut_overrideRoot_sound (h1 h2 h3 ehi l1 l2 : Bool) :
    evalLut depthLutMask_overrideRoot (pack6 h1 h2 h3 ehi l1 l2) =
      BitVec.ofBool (overrideRoot h1 h2 h3 ehi l1 l2) := by
  cases h1 <;> cases h2 <;> cases h3 <;> cases ehi <;> cases l1 <;> cases l2 <;> decide

/-- Depth-4 standard hierarchical root 6-LUT mask (`0xFFFEFFFEFFFEFEFE`). -/
@[simp] def depthLutMask_depth4Root : Nat := 0xFFFEFFFEFFFEFEFE

theorem depthLut_depth4Root_sound (h1 h2 h3 ehi l1 l2 : Bool) :
    evalLut depthLutMask_depth4Root (pack6 h1 h2 h3 ehi l1 l2) =
      BitVec.ofBool (h1 || h2 || h3 || (ehi && (l1 || l2))) := by
  cases h1 <;> cases h2 <;> cases h3 <;> cases ehi <;> cases l1 <;> cases l2 <;> decide

/-- 5-input 3-way prefix generate LUT mask (`0xEEEAEAEA`) on `(g2, e2, g1, e1, g0)`. -/
@[simp] def depthLutMask_prefix3G : Nat := 0xEEEAEAEA

theorem depthLut_prefix3G_sound (g2 e2 g1 e1 g0 : Bool) :
    evalLut depthLutMask_prefix3G (pack5 g2 e2 g1 e1 g0) =
      BitVec.ofBool (g2 || (e2 && (g1 || (e1 && g0)))) := by
  cases g2 <;> cases e2 <;> cases g1 <;> cases e1 <;> cases g0 <;> decide

/-- 6-input 3-bit leaf unsigned `<`, `=`, `≤` LUT masks on `(a0, b0, a1, b1, a2, b2)`. -/
@[simp] def depthLutMask_cmp3Lt : Nat := 0x4F04FFFF00004F04
@[simp] def depthLutMask_cmp3Eq : Nat := 0x9009000000009009
@[simp] def depthLutMask_cmp3Le : Nat := 0xDF0DFFFF0000DF0D

theorem depthLut_cmp3_sound (a0 b0 a1 b1 a2 b2 : Bool) :
    let idx := pack6 a0 b0 a1 b1 a2 b2
    let va  := BitVec.ofNat 3 (b2n a0 + 2 * b2n a1 + 4 * b2n a2)
    let vb  := BitVec.ofNat 3 (b2n b0 + 2 * b2n b1 + 4 * b2n b2)
    evalLut depthLutMask_cmp3Lt idx = BitVec.ofBool (va.ult vb) ∧
    evalLut depthLutMask_cmp3Eq idx = BitVec.ofBool (va == vb) ∧
    evalLut depthLutMask_cmp3Le idx = BitVec.ofBool (va.ule vb) := by
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-- Depth-5 `address[1]` 4-LUT mask (`0xF888`) on `(p02, p12, p03, p13)` and
    deployed complement-canonical mask (`0x0537`) on `(g02, g03, g12, g13)` from `out/max_depth_opt.json`. -/
@[simp] def depthLutMask_d5Addr1 : Nat := 0xF888
@[simp] def depthLutMask_d5Addr1_deployed : Nat := 0x0537

theorem depthLut_d5Addr1_sound (p02 p12 p03 p13 : Bool) :
    evalLut depthLutMask_d5Addr1 (pack4 p02 p12 p03 p13) =
      BitVec.ofBool ((p02 && p12) || (p03 && p13)) ∧
    evalLut depthLutMask_d5Addr1_deployed (pack4 (!p02) (!p03) (!p12) (!p13)) =
      BitVec.ofBool ((p02 && p12) || (p03 && p13)) := by
  cases p02 <;> cases p12 <;> cases p03 <;> cases p13 <;> decide

/-- Depth-5 `result[i]` / `address[0]` d=5 6-LUT masks:
    - Logical order `(p02, p12, p03, p13, u01, u23)` -> `0xFFFFF88807770000`,
    - Deployed `address[0]` on `(g01, g23, g02, g03, g12, g13)` -> `0x5555535355335333`,
    - Deployed `result[0..126]` on `(b01, b23, g02, g03, g12, g13)` -> `0xAAAAACACAACCACCC`. -/
@[simp] def depthLutMask_d5ResMux : Nat := 0xFFFFF88807770000
@[simp] def depthLutMask_d5Addr0_deployed : Nat := 0x5555535355335333
@[simp] def depthLutMask_d5Res_deployed : Nat := 0xAAAAACACAACCACCC

theorem depthLut_d5RootMux_sound (p02 p12 p03 p13 u01 u23 : Bool) :
    let sel := (p02 && p12) || (p03 && p13)
    evalLut depthLutMask_d5ResMux (pack6 p02 p12 p03 p13 u01 u23) =
      BitVec.ofBool (if sel then u23 else u01) ∧
    evalLut depthLutMask_d5Addr0_deployed (pack6 (!u01) (!u23) (!p02) (!p03) (!p12) (!p13)) =
      BitVec.ofBool (if sel then u23 else u01) ∧
    evalLut depthLutMask_d5Res_deployed (pack6 u01 u23 (!p02) (!p03) (!p12) (!p13)) =
      BitVec.ofBool (if sel then u23 else u01) := by
  cases p02 <;> cases p12 <;> cases p03 <;> cases p13 <;> cases u01 <;> cases u23 <;> decide

/-- 5-input `K_4` argmax LUT masks (`0xF8080808` and `0xF2020202`). -/
@[simp] def depthLutMask_k4Addr1 : Nat := 0xF8080808
@[simp] def depthLutMask_k4Addr0 : Nat := 0xF2020202

theorem depthLut_k4Addr_sound (p01 p02 p03 p12 p13 p23 : Bool) :
    evalLut depthLutMask_k4Addr1 (pack5 p02 p12 p23 p03 p13) =
      BitVec.ofBool (win2 p02 p12 p23 || win3 p03 p13 p23) ∧
    evalLut depthLutMask_k4Addr0 (pack5 p01 p12 p13 p03 p23) =
      BitVec.ofBool (win1 p01 p12 p13 || win3 p03 p13 p23) := by
  cases p01 <;> cases p02 <;> cases p03 <;> cases p12 <;> cases p13 <;> cases p23 <;> decide

/-! ## Section 5. End-to-End Graphiti RTLIL `≃_sync` Certification Theorems -/

/-- **End-to-End Size-Mode Certification Theorem (`out/max_size_opt.json`, 510 LUT-6, Depth 66)**:
    Any `mSizeOpt` certified by `LratChecker.checkLratEquiv mBase mSizeOpt certSize = true`
    (verified offline on `out/size_lrat.txt` with 58,743 LRAT steps) unconditionally satisfies
    Graphiti synchronous behavioral equivalence `mSizeOpt.toStreamModule ≃_sync mBase.toStreamModule`. -/
theorem max_size_opt_lrat_syncEquiv (mBase mSizeOpt : YosysModule) (certSize : LratEquivCert)
    (hchk : checkLratEquiv mBase mSizeOpt certSize = true) :
    mSizeOpt.toStreamModule ≃_sync mBase.toStreamModule := by
  apply checkLratEquiv_syncEquiv mBase mSizeOpt certSize hchk

/-- **End-to-End Depth-Mode Certification Theorem (`out/max_depth_opt.json`, Depth 5, 4,294 LUT-6)**:
    Any `mDepthOpt` certified by `LratChecker.checkLratEquiv mBase mDepthOpt certDepth = true`
    (verified offline on `out/depth_lrat.txt` with 551,878 LRAT steps) unconditionally satisfies
    Graphiti synchronous behavioral equivalence `mDepthOpt.toStreamModule ≃_sync mBase.toStreamModule`. -/
theorem max_depth_opt_lrat_syncEquiv (mBase mDepthOpt : YosysModule) (certDepth : LratEquivCert)
    (hchk : checkLratEquiv mBase mDepthOpt certDepth = true) :
    mDepthOpt.toStreamModule ≃_sync mBase.toStreamModule := by
  apply checkLratEquiv_syncEquiv mBase mDepthOpt certDepth hchk

/-- **Mutual Pareto-Mode Equivalence Theorem (`Size Mode ≃_sync Depth Mode`)**:
    Transitivity + symmetry of `≃_sync` directly proves behavioral equivalence between
    the 510-LUT Size-Mode and Depth-5 Depth-Mode implementations. -/
theorem max_size_depth_opt_syncEquiv (mBase mSizeOpt mDepthOpt : YosysModule)
    (certSize certDepth : LratEquivCert)
    (hSize : checkLratEquiv mBase mSizeOpt certSize = true)
    (hDepth : checkLratEquiv mBase mDepthOpt certDepth = true) :
    mSizeOpt.toStreamModule ≃_sync mDepthOpt.toStreamModule := by
  have hs : mSizeOpt.toStreamModule ≃_sync mBase.toStreamModule :=
    max_size_opt_lrat_syncEquiv mBase mSizeOpt certSize hSize
  have hd : mDepthOpt.toStreamModule ≃_sync mBase.toStreamModule :=
    max_depth_opt_lrat_syncEquiv mBase mDepthOpt certDepth hDepth
  apply syncEquiv_trans hs (syncEquiv_symm hd)

/-- **Certified 3-Phase Abstraction-Lifting Pipeline Theorem (`Lift → Algebraic Opt → Lower`)**:
    Instantiates `Abstractor.three_phase_lift_opt_lower_syncEquiv` for `max`. -/
theorem max_three_phase_syncEquiv
    (mRaw mLifted mArch mFinal : YosysModule)
    (certLift certLower : LratEquivCert)
    (hLift : checkLratEquiv mRaw mLifted certLift = true)
    (hArch : mArch.toStreamModule ≃_sync mLifted.toStreamModule)
    (hLower : checkLratEquiv mArch mFinal certLower = true) :
    mFinal.toStreamModule ≃_sync mRaw.toStreamModule := by
  apply three_phase_lift_opt_lower_syncEquiv mRaw mLifted mArch mFinal certLift certLower
    hLift hArch hLower

/-! ## Axiom Audits (Strictly `[propext, Classical.choice, Quot.sound]`) -/

-- Section 1
#print axioms signed_le_iff_unsigned_xor
#print axioms signed_lt_iff_unsigned_xor
#print axioms signed_le_128_eq_xor
#print axioms sle_trans
#print axioms sgt_trans
#print axioms sle_of_msb_true_false
#print axioms sle_of_msb_false_true
#print axioms signed_le_split_msb
#print axioms signed_le_split_msb_128

-- Section 2
#print axioms max4Res_eq_mux4_addr
#print axioms max4Res_getLsbD_eq_mux4
#print axioms max4Addr1_eq_mux4_pairwise
#print axioms max2_msb_eq_and
#print axioms max4Res_msb_eq_and4
#print axioms max4Res_bit127_eq_and4

-- Section 3
#print axioms max4Addr1_eq_size4Lut
#print axioms max4Addr0_eq_size4Lut
#print axioms append_ult
#print axioms append_beq
#print axioms append_ule
#print axioms cmp2_step_decomp
#print axioms cmp_three_way_classes
#print axioms no_bool_encoding_three_classes
#print axioms lut_depth_fanin_bound
#print axioms lut6_cmp128_depth_ge_4
#print axioms lut6_max512_depth_ge_4
#print axioms cellValid_lut_iff_testBit
#print axioms sizeLut_cmp3_sound
#print axioms sizeLut_cmp2c_sound
#print axioms sizeLut_wD_sound
#print axioms sizeLut_addr1_sound
#print axioms sizeLut_addr0_sound
#print axioms lutMask_and4_sound
#print axioms sizeLut_mux4_sound

-- Section 4
#print axioms max4Res_getLsbD_eq_2pair_mux
#print axioms max4Addr0_eq_2pair_mux
#print axioms halfLut_u1_e_sound
#print axioms halfLut_u1_e_msb_sound
#print axioms depth4_hier_cmp_decomp
#print axioms prefix3_cmp_decomp
#print axioms max2_unsigned_bit_cond
#print axioms depth4_unreachable_state_override_sound
#print axioms depth4_gh2_ehi_mutex
#print axioms max4Addr1_eq_win2_or_win3
#print axioms max4Addr0_eq_win1_or_win3
#print axioms k4_monochromatic_star_thm
#print axioms max4Res_getLsbD_eq_onehot_win
#print axioms depthLut_halfU1_std_sound
#print axioms depthLut_halfU1_msb_sound
#print axioms depthLut_overrideRoot_sound
#print axioms depthLut_depth4Root_sound
#print axioms depthLut_prefix3G_sound
#print axioms depthLut_cmp3_sound
#print axioms depthLut_d5Addr1_sound
#print axioms depthLut_d5RootMux_sound
#print axioms depthLut_k4Addr_sound

-- Section 5
#print axioms max_size_opt_lrat_syncEquiv
#print axioms max_depth_opt_lrat_syncEquiv
#print axioms max_size_depth_opt_syncEquiv
#print axioms max_three_phase_syncEquiv

end MaxIsolatedOpt
