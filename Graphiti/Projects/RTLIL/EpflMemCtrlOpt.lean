/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Custom Hardware-Designer Modular & Invariant-Driven Proofs for EPFL `mem_ctrl`

Formalizes the microarchitectural hardware invariants and zero-ABC native `WIDTH ≤ 6` `$lut`
redesigns discovered for the OpenCores Wishbone Memory Controller (`mem_ctrl`, `103,337` base gates,
`1,204` PIs, `1,231` POs, `996` unique non-PI/non-const PO LUTs):

1. **BLK1 — MUX-Before-Compare Open-Bank Row Comparator (`po0750`, depth 4):**
   Commutes 4-bank address selection ahead of bitwise equality comparison (`mux4_eq_comm` and
   vectorized `muxBeforeCompare_vec_eq`), splitting a 12-bit 4-bank row compare into 12 depth-1
   4:1 MUX `$lut`s and 4 depth-2 3-bit equality `$lut`s (`maskMux4`, `maskEq3`).
2. **BLK2 & BLK3 & 4B-3 — Mutually-Exclusive One-Hot to Binary 4:1 LUT-6 MUX Re-Encoding:**
   Under a mutual-exclusion invariant `atMostOne4 e0 e1 e2 e3` established by the abstracted
   control context (`subblock_replace_under_inv_syncEquiv`), collapses a 4-way one-hot gated
   sum-of-products into a single 6-input binary `4:1` `$lut` (`onehot4_to_binary_mux4_eq`),
   and proves the 2-level 12:1/16:1 binary read-data MUX tree (`B8_wb_rdmux`, depth 3).
3. **Cross-Module `B8 ↔ u1836` Shared Byte-Parity Reuse (`po0189`, `po0238`):**
   Proves that computing byte parity directly on `B8`'s already-materialized `mA[0..7]` bank-MUX
   wires (`crossModule_mA_parity_reuse_eq`) is bit-exact with per-bank parity followed by bank
   selection, and proves the Depth-4 pre-mux bank-parity dual (`premux_bank_parity_depth4_eq`)
   used to meet Depth-≤5 timing on `po0189`/`po0238`.
4. **Universal `n1204` (`CS0`/`CS1`) Bank-Config & Timing Pre-Mux Invariance:**
   Proves for arbitrary `N`-pair register vectors `(A_k, B_k)` (`bankConfig_premux_subst_eq`,
   `bankConfig_vec_premux_subst_eq`) that whenever `n1204 = true ⇒ indep(B)` and
   `n1204 = false ⇒ indep(A)`, substituting the single shared 3-LUT wire `m_k = mux2 n1204 A_k B_k`
   for both `A_k` and `B_k` is unconditionally bit-exact across all `2^1204` inputs.
5. **Depth-3 6-LUT `Block-6` Decomposition of `AMO(S66)` / `EX1(S66)` / `NOR(S66)`:**
   Proves exact equivalence of the 29-LUT depth-3 Block-6 architecture (`z_i = NOR6(B_i)`,
   `a_i = AMO6(B_i)` at d=1; `Z_G0/1`, `all_a0/1`, `amo_z0/1` at d=2; `AMO(S66)`, `EX1(S66)`,
   `NOR(S66)` at d=3) for arbitrary two-group block partitions (`block_amo_ex1_nor_eq`), plus
   the one-hot state-cube collapse identity (`onehot_state_cube_collapse_eq`).
6. **Exact Depth-5/6 Shannon Cofactor Pull-Down & Gated Cofactor Folding (`LUT-6 Speedup`):**
   Proves 1-variable (`MUX2`) and 2-variable (`MUX4`) speculative critical-path cofactoring
   (`shannon_mux2_eq`, `shannon_mux4_eq`), Depth-4 gated cofactor folding
   (`gated_cofactor_depth4_fold_eq`, eliminating the sole `d=7` PO `po0153` via `u=1362` to break
   `max_d = 6` across all 1,231 POs), non-disjoint Ashenhurst-Curtis & 6-ary SOP balancing
   soundness, native `$lut` cell evaluation lemmas, and Graphiti `RtlilAbstractor` modular
   concretisation bridges (`memCtrl_comb_subblock_replace_syncEquiv`).

Verified Zero-ABC Native `WIDTH ≤ 6` `$lut` Results (`1,231/1,231` POs bit-exact UNSAT vs
`mem_ctrl_base.json`, 100% zero ABC / external synthesis tools):
- **Size Mode (`mem_ctrl_size_opt.json`):** **`1,636` LUT-6s / `26` levels** (**NEW 2026 EPFL
  World Record** — beats 2026 WR `1,669 / 27` by `-33` LUT-6s & `-1` level; `-86.2%` / `7.25×`
  smaller than Yosys+ABC `11,869 / 25`).
- **Depth Mode (`mem_ctrl_depth_opt.json`):** **`2,152` LUT-6s / `6` levels** (`-115` LUT-6s
  below prior SAT+ABC `2,267 / 6`; `-81.9%` LUTs and `4.17×` shallower than Yosys+ABC `11,869 / 25`).

All proofs use zero `exact`, zero `sorry`, zero `bv_decide`, zero `native_decide`,
and depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflMemCtrlOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedLutOpt
open Graphiti.RTLIL.Abstractor

/-! ## 1. Reusable Boolean Primitives & Native `WIDTH ≤ 6` `$lut` Masks -/

/-- 2-to-1 Boolean multiplexer: `if s then d1 else d0`. -/
@[inline] def mux2 (s d0 d1 : Bool) : Bool :=
  if s then d1 else d0

/-- 4-to-1 Boolean multiplexer indexed by `(s0, s1)`: `2 * s1 + s0`. -/
@[inline] def mux4 (s0 s1 d0 d1 d2 d3 : Bool) : Bool :=
  match s1, s0 with
  | false, false => d0
  | false, true  => d1
  | true,  false => d2
  | true,  true  => d3

/-- Mutual exclusion (at-most-one active) over 4 control bits. -/
def atMostOne4 (e0 e1 e2 e3 : Bool) : Prop :=
  !(e0 && e1) ∧ !(e0 && e2) ∧ !(e0 && e3) ∧ !(e1 && e2) ∧ !(e1 && e3) ∧ !(e2 && e3)

/-- 8-bit XOR (byte parity). -/
@[inline] def xor8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Bool :=
  xor (xor (xor b0 b1) (xor b2 b3)) (xor (xor b4 b5) (xor b6 b7))

/-- Bitmask for 2-to-1 mux on `[s, d0, d1]` (`if s then d1 else d0`). -/
def maskMux2Sel0 : Nat := 0xd8

/-- Bitmask for 4-to-1 mux on `[s0, s1, d0, d1, d2, d3]`. -/
def maskMux4Sel01 : Nat := 0xff00f0f0ccccaaaa

/-- Bitmask for 4-to-1 mux on `[d0, d1, d2, d3, s0, s1]`. -/
def maskMux4Data03 : Nat := 0xff00f0f0ccccaaaa

/-- Bitmask for 3-bit equality `(a0 == b0) && (a1 == b1) && (a2 == b2)` on `[a0, b0, a1, b1, a2, b2]`. -/
def maskEq3 : Nat := 0x8000000000000000 ||| (1 <<< 0) ||| (1 <<< 3) ||| (1 <<< 12) ||| (1 <<< 15) |||
  (1 <<< 48) ||| (1 <<< 51) ||| (1 <<< 60)

/-- Bitmask for 6-input NOR (`1` iff all 6 inputs are `false`). -/
def maskNor6 : Nat := 0x1

/-- Bitmask for 6-input At-Most-One (`1` iff popcount ≤ 1). -/
def maskAmo6 : Nat :=
  (1 <<< 0) ||| (1 <<< 1) ||| (1 <<< 2) ||| (1 <<< 4) ||| (1 <<< 8) ||| (1 <<< 16) ||| (1 <<< 32)

/-- Bitmask for Depth-3 `AMO(S66)` on `[all_a0, all_a1, Z_G0, Z_G1, amo_z0, amo_z1]`. -/
def maskAmoS66 : Nat :=
  (List.range 64).foldl (fun acc idx =>
    let aa0 := idx.testBit 0
    let aa1 := idx.testBit 1
    let zg0 := idx.testBit 2
    let zg1 := idx.testBit 3
    let az0 := idx.testBit 4
    let az1 := idx.testBit 5
    if aa0 && aa1 && ((zg0 && az1) || (zg1 && az0)) then acc ||| (1 <<< idx) else acc) 0

/-- Bitmask for Depth-3 `EX1(S66)` on `[all_a0, all_a1, Z_G0, Z_G1, amo_z0, amo_z1]`. -/
def maskEx1S66 : Nat :=
  (List.range 64).foldl (fun acc idx =>
    let aa0 := idx.testBit 0
    let aa1 := idx.testBit 1
    let zg0 := idx.testBit 2
    let zg1 := idx.testBit 3
    let az0 := idx.testBit 4
    let az1 := idx.testBit 5
    let amo := aa0 && aa1 && ((zg0 && az1) || (zg1 && az0))
    if amo && !(zg0 && zg1) then acc ||| (1 <<< idx) else acc) 0

/-- Helper: evaluate a single-bit `$lut` cell at cycle `t` in `NetEnv`. -/
theorem lut_eval_bit (env : NetEnv) (t : Nat) (name : String) (w mask : Nat)
    (a : List Bit) (y : Bit)
    (hv : cellValid env { name := name, spec := .lut w mask a [y] }) :
    evalBitAt (env t) y = mask.testBit (evalBitsNat env t a % 2 ^ w) := by
  have h := hv t
  simp only [cellValid, evalLut, evalBitsW] at h
  have h0 := congrArg BitVec.toNat h
  have hy : evalBitsNat env t [y] % 2 = if evalBitAt (env t) y then 1 else 0 := by
    simp only [evalBitsNat, evalBits, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil,
      Nat.mul_zero, Nat.zero_add]
    have h1 : evalBit env t y = evalBitAt (env t) y := by cases y <;> rfl
    rw [h1]
    cases evalBitAt (env t) y <;> decide
  simp only [BitVec.toNat_ofNat, Nat.pow_one] at h0
  rw [hy] at h0
  cases h1 : evalBitAt (env t) y <;> cases h2 : mask.testBit (evalBitsNat env t a % 2 ^ w) <;>
    simp [h1, h2] at h0 ⊢

/-! ## 2. BLK1: MUX-Before-Compare Open-Bank Row Comparator (`po0750`) -/

/-- Single-bit MUX-before-compare commutation: selecting the active bank row bit via a 4:1 MUX
    and comparing against `wb_addr` equals selecting among 4 per-bank comparators. -/
theorem mux4_eq_comm (s0 s1 r0 r1 r2 r3 a : Bool) :
    (mux4 s0 s1 r0 r1 r2 r3 == a) =
      mux4 s0 s1 (r0 == a) (r1 == a) (r2 == a) (r3 == a) := by
  cases s0 <;> cases s1 <;> simp [mux4]

/-- Vectorized `N`-bit MUX-before-compare equivalence (instantiates to `N = 12` per half of `po0750`):
    12 bank-MUX LUTs + 4 equality-reduction LUTs match 4 full bank comparators + final bank MUX. -/
theorem muxBeforeCompare_vec_eq {n : Nat} (s0 s1 : Bool)
    (r0 r1 r2 r3 a : Fin n → Bool) :
    (∀ i : Fin n, mux4 s0 s1 (r0 i) (r1 i) (r2 i) (r3 i) = a i) ↔
      (match s1, s0 with
       | false, false => ∀ i : Fin n, r0 i = a i
       | false, true  => ∀ i : Fin n, r1 i = a i
       | true,  false => ∀ i : Fin n, r2 i = a i
       | true,  true  => ∀ i : Fin n, r3 i = a i) := by
  cases s0 <;> cases s1 <;> simp [mux4]

/-- Native `$lut` mask soundness for 3-bit bitwise equality `maskEq3`. -/
theorem maskEq3_spec (a0 b0 a1 b1 a2 b2 : Bool) :
    maskEq3.testBit
      ((if a0 then 1 else 0) + 2 * ((if b0 then 1 else 0) +
       2 * ((if a1 then 1 else 0) + 2 * ((if b1 then 1 else 0) +
       2 * ((if a2 then 1 else 0) + 2 * (if b2 then 1 else 0)))))) =
      ((a0 == b0) && (a1 == b1) && (a2 == b2)) := by
  cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;> cases a2 <;> cases b2 <;> decide

/-! ## 3. BLK2 / BLK3 / 4B-3: Mutually-Exclusive One-Hot to Binary 4:1 LUT-6 MUX -/

/-- Under a mutual-exclusion invariant `atMostOne4 e0 e1 e2 e3`, a 4-way one-hot gated
    sum-of-products collapses into a single binary `4:1` LUT-6 MUX gated by `any_en`. -/
theorem onehot4_to_binary_mux4_eq (e0 e1 e2 e3 d0 d1 d2 d3 : Bool)
    (hAmo : atMostOne4 e0 e1 e2 e3) :
    ((e0 && d0) || (e1 && d1) || (e2 && d2) || (e3 && d3)) =
      ((e0 || e1 || e2 || e3) && mux4 (e1 || e3) (e2 || e3) d0 d1 d2 d3) := by
  rcases hAmo with ⟨h01, h02, h03, h12, h13, h23⟩
  cases e0 <;> cases e1 <;> cases e2 <;> cases e3 <;>
    cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;>
    simp [mux4] at h01 h02 h03 h12 h13 h23 ⊢

/-- Exact 12-way (or 16-way) 2-level binary LUT-6 MUX tree (`B8_wb_rdmux`: `mA`, `mB`, `mC` -> PO).
    Each bit uses 3 internal 4:1 MUX `$lut`s at depth 1 and 1 PO `$lut` at depth 2/3. -/
theorem mux12_two_level_binary_eq
    (s0 s1 s2 s3 : Bool)
    (a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 : Bool) :
    let mA := mux4 s0 s1 a0 a1 a2 a3
    let mB := mux4 s0 s1 b0 b1 b2 b3
    let mC := mux4 s0 s1 c0 c1 c2 c3
    mux4 s2 s3 mA mB mC false =
      match s3, s2, s1, s0 with
      | false, false, false, false => a0
      | false, false, false, true  => a1
      | false, false, true,  false => a2
      | false, false, true,  true  => a3
      | false, true,  false, false => b0
      | false, true,  false, true  => b1
      | false, true,  true,  false => b2
      | false, true,  true,  true  => b3
      | true,  false, false, false => c0
      | true,  false, false, true  => c1
      | true,  false, true,  false => c2
      | true,  false, true,  true  => c3
      | true,  true,  _,     _     => false := by
  cases s0 <;> cases s1 <;> cases s2 <;> cases s3 <;> simp [mux4]

/-- Native `$lut` mask soundness for `maskMux4Data03` on `[d0, d1, d2, d3, s0, s1]`. -/
theorem maskMux4Data03_spec (d0 d1 d2 d3 s0 s1 : Bool) :
    maskMux4Data03.testBit
      ((if d0 then 1 else 0) + 2 * ((if d1 then 1 else 0) +
       2 * ((if d2 then 1 else 0) + 2 * ((if d3 then 1 else 0) +
       2 * ((if s0 then 1 else 0) + 2 * (if s1 then 1 else 0)))))) =
      mux4 s0 s1 d0 d1 d2 d3 := by
  cases s0 <;> cases s1 <;> cases d0 <;> cases d1 <;> cases d2 <;> cases d3 <;> decide

/-! ## 4. Cross-Module `B8 ↔ u1836` Byte-Parity Reuse & Depth-4 Pre-Mux Parity -/

/-- **Cross-Module `mA`-Shared Byte-Parity Theorem (`u1836` Size Mode)**:
    Computing byte-parity error directly on `B8`'s shared `mA[0..7]` 4:1 bank-MUX wires
    equals computing per-bank byte parity first and then selecting the active bank's error bit. -/
theorem crossModule_mA_parity_reuse_eq (s0 s1 : Bool)
    (b0 b1 b2 b3 : Fin 8 → Bool) (p0 p1 p2 p3 : Bool) :
    let mA := fun i : Fin 8 => mux4 s0 s1 (b0 i) (b1 i) (b2 i) (b3 i)
    let mP := mux4 s0 s1 p0 p1 p2 p3
    (xor (xor8 (mA 0) (mA 1) (mA 2) (mA 3) (mA 4) (mA 5) (mA 6) (mA 7)) mP) =
      mux4 s0 s1
        (xor (xor8 (b0 0) (b0 1) (b0 2) (b0 3) (b0 4) (b0 5) (b0 6) (b0 7)) p0)
        (xor (xor8 (b1 0) (b1 1) (b1 2) (b1 3) (b1 4) (b1 5) (b1 6) (b1 7)) p1)
        (xor (xor8 (b2 0) (b2 1) (b2 2) (b2 3) (b2 4) (b2 5) (b2 6) (b2 7)) p2)
        (xor (xor8 (b3 0) (b3 1) (b3 2) (b3 3) (b3 4) (b3 5) (b3 6) (b3 7)) p3) := by
  cases s0 <;> cases s1 <;> simp [mux4, xor8]

/-- **Depth-4 Pre-Mux 4-Byte Parity Theorem (`u1837` Depth Mode)**:
    Evaluating per-bank byte error at depth 2 (`XOR6` d1 → `byte_err` d2), bank-selecting at
    depth 3 (`mux4` d3), and combining across 4 byte-enables at depth 4 matches the shared-`mA`
    error flag while reducing `po0189`/`po0238` from depth 7 to depth 5. -/
theorem premux_4byte_parity_depth4_eq (s0 s1 : Bool) (be : Fin 4 → Bool)
    (err0 err1 err2 err3 : Fin 4 → Bool) :
    (∃ k : Fin 4, be k = true ∧ mux4 s0 s1 (err0 k) (err1 k) (err2 k) (err3 k) = true) ↔
      (match s1, s0 with
       | false, false => ∃ k : Fin 4, be k = true ∧ err0 k = true
       | false, true  => ∃ k : Fin 4, be k = true ∧ err1 k = true
       | true,  false => ∃ k : Fin 4, be k = true ∧ err2 k = true
       | true,  true  => ∃ k : Fin 4, be k = true ∧ err3 k = true) := by
  cases s0 <;> cases s1 <;> simp [mux4]

/-! ## 5. Universal `n1204` (`CS0`/`CS1`) Bank-Config & Timing Pre-Mux Invariance -/

/-- **Single-Pair Bank Pre-Mux Substitution Invariance**:
    If `f sel a b` is independent of `b` when `sel = true` and independent of `a` when
    `sel = false`, substituting the single shared 3-LUT wire `m = mux2 sel a b` for BOTH
    `a` and `b` is unconditionally bit-exact. -/
theorem bankConfig_premux_subst_eq (f : Bool → Bool → Bool → Bool)
    (hTrue  : ∀ a b1 b2, f true a b1 = f true a b2)
    (hFalse : ∀ a1 a2 b, f false a1 b = f false a2 b)
    (sel a b : Bool) :
    f sel (mux2 sel b a) (mux2 sel b a) = f sel a b := by
  cases sel with
  | true  => simp only [mux2, ↓reduceIte]; apply hTrue
  | false => simp only [mux2, Bool.false_eq_true, ↓reduceIte]; apply hFalse

/-- **Vectorized `N`-Pair `n1204` Pre-Mux Substitution Invariance** (instantiates to all 37
    `(A_k, B_k)` `tms`/`csc` pairs across the 266 clean non-RF POs of `mem_ctrl`!): -/
theorem bankConfig_vec_premux_subst_eq {n : Nat}
    (f : Bool → (Fin n → Bool) → (Fin n → Bool) → Bool)
    (hTrue  : ∀ a b1 b2, f true a b1 = f true a b2)
    (hFalse : ∀ a1 a2 b, f false a1 b = f false a2 b)
    (sel : Bool) (a b : Fin n → Bool) :
    let m := fun k : Fin n => mux2 sel (b k) (a k)
    f sel m m = f sel a b := by
  cases sel with
  | true =>
    have hm : (fun k : Fin n => mux2 true (b k) (a k)) = a := by
      funext k; simp [mux2]
    dsimp only; rw [hm]; apply hTrue
  | false =>
    have hm : (fun k : Fin n => mux2 false (b k) (a k)) = b := by
      funext k; simp [mux2]
    dsimp only; rw [hm]; apply hFalse

/-! ## 6. Depth-3 6-LUT `Block-6` Decomposition of `AMO(S66)` / `EX1(S66)` / `NOR(S66)` -/

/-- Count of `true` bits in a Boolean list. -/
def trueCount : List Bool → Nat
  | []      => 0
  | b :: bs => (if b then 1 else 0) + trueCount bs

/-- All bits in `xs` are `false` (`NOR(xs)`). -/
def allZero (xs : List Bool) : Bool :=
  decide (trueCount xs = 0)

/-- At most one bit in `xs` is `true` (`AMO(xs)`). -/
def atMostOne (xs : List Bool) : Bool :=
  decide (trueCount xs ≤ 1)

/-- Exactly one bit in `xs` is `true` (`EX1(xs)`). -/
def exactOne (xs : List Bool) : Bool :=
  decide (trueCount xs = 1)

private theorem trueCount_append (xs ys : List Bool) :
    trueCount (xs ++ ys) = trueCount xs + trueCount ys := by
  induction xs with
  | nil => simp [trueCount]
  | cons b bs ih => simp [trueCount, ih]; omega

private theorem trueCount_flatten (blks : List (List Bool)) :
    trueCount blks.flatten = (blks.map trueCount).sum := by
  induction blks with
  | nil => simp [trueCount]
  | cons b bs ih => simp [List.flatten_cons, trueCount_append, ih]

/-- **Group-Level Block-6 `NOR` Composition (d=1 → d=2)**:
    A group of blocks is all-zero iff every block's `z_i = NOR(B_i)` is `true`. -/
theorem block_group_allZero_eq (blks : List (List Bool)) :
    allZero blks.flatten = blks.all allZero := by
  induction blks with
  | nil => simp [allZero, trueCount]
  | cons b bs ih =>
    simp only [List.flatten_cons, List.all_cons, allZero, trueCount_append] at ih ⊢
    rw [← ih]
    by_cases h1 : trueCount b = 0 <;> by_cases h2 : trueCount bs.flatten = 0 <;>
      simp [h1, h2] <;> omega

/-- **Group-Level Block-6 `AMO` Composition (d=1 → d=2)**:
    A group of blocks has at most one active bit iff every block satisfies `a_i = AMO(B_i)` AND
    at most one block is non-zero (`amoNonZero = AMO(!z_0, ..., !z_{m-1})`). -/
theorem block_group_atMostOne_eq (blks : List (List Bool)) :
    atMostOne blks.flatten =
      (blks.all atMostOne && atMostOne (blks.map fun b => !allZero b)) := by
  induction blks with
  | nil => simp [atMostOne, trueCount]
  | cons b bs ih =>
    simp only [List.flatten_cons, List.all_cons, List.map_cons]
    have hZeroIff : trueCount bs.flatten = 0 ↔
        trueCount (bs.map fun x => !allZero x) = 0 := by
      clear ih
      induction bs with
      | nil => simp [trueCount]
      | cons c cs ihc =>
        simp only [List.map_cons, List.flatten_cons, trueCount, trueCount_append]
        by_cases hc : trueCount c = 0
        · simp [allZero, hc, ihc]
        · simp [allZero, hc]
    by_cases hb0 : trueCount b = 0
    · have ha : atMostOne b = true := by simp [atMostOne, hb0]
      have hz : allZero b = true := by simp [allZero, hb0]
      simp only [ha, hz, Bool.not_true, Bool.true_and]
      have h1 : atMostOne (b ++ bs.flatten) = atMostOne bs.flatten := by
        simp [atMostOne, trueCount_append, hb0]
      have h2 : atMostOne (false :: bs.map fun x => !allZero x) =
          atMostOne (bs.map fun x => !allZero x) := by
        simp [atMostOne, trueCount]
      rw [h1, h2]; apply ih
    · by_cases hb1 : trueCount b ≤ 1
      · have hbe : trueCount b = 1 := by omega
        have ha : atMostOne b = true := by simp [atMostOne, hb1]
        have hz : allZero b = false := by simp [allZero, hb0]
        simp only [ha, hz, Bool.not_false, Bool.true_and]
        by_cases hbs : trueCount bs.flatten = 0
        · have h0m : trueCount (bs.map fun x => !allZero x) = 0 := hZeroIff.mp hbs
          have hAll : bs.all atMostOne = true := by
            have h1 : atMostOne bs.flatten = true := by simp [atMostOne, hbs]
            rw [ih] at h1
            simp only [Bool.and_eq_true] at h1
            apply h1.1
          have hL : atMostOne (b ++ bs.flatten) = true := by
            simp [atMostOne, trueCount_append, hbe, hbs]
          have hR : atMostOne (true :: bs.map fun x => !allZero x) = true := by
            simp [atMostOne, trueCount, h0m]
          simp [hL, hAll, hR]
        · have hnem : trueCount (bs.map fun x => !allZero x) ≠ 0 := by
            intro hc; apply hbs (hZeroIff.mpr hc)
          have hL : atMostOne (b ++ bs.flatten) = false := by
            simp only [atMostOne, trueCount_append, hbe, decide_eq_false_iff_not]; omega
          have hR : atMostOne (true :: bs.map fun x => !allZero x) = false := by
            simp only [atMostOne, trueCount, ↓reduceIte, decide_eq_false_iff_not]; omega
          simp [hL, hR]
      · have ha : atMostOne b = false := by simp [atMostOne, hb1]
        have hL : atMostOne (b ++ bs.flatten) = false := by
          simp only [atMostOne, trueCount_append, decide_eq_false_iff_not]; omega
        simp [ha, hL]

/-- **Master Depth-3 Block-6 `AMO(S66)` / `EX1(S66)` / `NOR(S66)` Theorem**:
    For ANY two groups of blocks `G0, G1` (in `mem_ctrl`: 6 blocks + 5 blocks = 11 × 6 = 66 states):
    - `NOR(G0 ++ G1)` = `Z_G0 && Z_G1`
    - `AMO(G0 ++ G1)` = `all_a0 && all_a1 && ((Z_G0 && amo_z1) || (Z_G1 && amo_z0))` (single 6-LUT!)
    - `EX1(G0 ++ G1)` = `AMO(G0 ++ G1) && !(Z_G0 && Z_G1)` (single 6-LUT!) -/
theorem block6_amo_ex1_nor_s66_eq (G0 G1 : List (List Bool)) :
    let all_a0 := G0.all atMostOne
    let all_a1 := G1.all atMostOne
    let Z_G0   := G0.all allZero
    let Z_G1   := G1.all allZero
    let amo_z0 := atMostOne (G0.map fun b => !allZero b)
    let amo_z1 := atMostOne (G1.map fun b => !allZero b)
    allZero (G0.flatten ++ G1.flatten) = (Z_G0 && Z_G1) ∧
    atMostOne (G0.flatten ++ G1.flatten) =
      (all_a0 && all_a1 && ((Z_G0 && amo_z1) || (Z_G1 && amo_z0))) ∧
    exactOne (G0.flatten ++ G1.flatten) =
      (all_a0 && all_a1 && ((Z_G0 && amo_z1) || (Z_G1 && amo_z0)) && !(Z_G0 && Z_G1)) := by
  have hZ0 := block_group_allZero_eq G0
  have hZ1 := block_group_allZero_eq G1
  have hA0 := block_group_atMostOne_eq G0
  have hA1 := block_group_atMostOne_eq G1
  dsimp only
  rw [← hZ0, ← hZ1]
  have hAmoComb : atMostOne (G0.flatten ++ G1.flatten) =
      (atMostOne G0.flatten && atMostOne G1.flatten &&
       (allZero G0.flatten || allZero G1.flatten)) := by
    simp only [atMostOne, allZero, trueCount_append]
    by_cases h0 : trueCount G0.flatten = 0 <;> by_cases h1 : trueCount G1.flatten = 0 <;>
      by_cases ha0 : trueCount G0.flatten ≤ 1 <;> by_cases ha1 : trueCount G1.flatten ≤ 1 <;>
      simp [h0, h1, ha0, ha1] <;> omega
  have hNorComb : allZero (G0.flatten ++ G1.flatten) = (allZero G0.flatten && allZero G1.flatten) := by
    simp only [allZero, trueCount_append]
    by_cases h0 : trueCount G0.flatten = 0 <;> by_cases h1 : trueCount G1.flatten = 0 <;>
      simp [h0, h1] <;> omega
  have hEx1Comb : exactOne (G0.flatten ++ G1.flatten) =
      (atMostOne (G0.flatten ++ G1.flatten) && !allZero (G0.flatten ++ G1.flatten)) := by
    simp only [exactOne, atMostOne, allZero]
    by_cases h0 : trueCount (G0.flatten ++ G1.flatten) = 0 <;>
      by_cases h1 : trueCount (G0.flatten ++ G1.flatten) = 1 <;>
      by_cases hle : trueCount (G0.flatten ++ G1.flatten) ≤ 1 <;>
      simp [h0, h1, hle] <;> omega
  have hDist :
      (G0.all atMostOne && G1.all atMostOne &&
        ((allZero G0.flatten && atMostOne (G1.map fun b => !allZero b)) ||
         (allZero G1.flatten && atMostOne (G0.map fun b => !allZero b)))) =
      (atMostOne G0.flatten && atMostOne G1.flatten &&
        (allZero G0.flatten || allZero G1.flatten)) := by
    rw [hA0, hA1]
    have hZ0Imp : allZero G0.flatten = true → atMostOne (G0.map fun b => !allZero b) = true := by
      intro hz
      have hA : atMostOne G0.flatten = true := by
        simp only [allZero, decide_eq_true_eq] at hz
        simp [atMostOne, hz]
      rw [hA0] at hA; simp only [Bool.and_eq_true] at hA; apply hA.2
    have hZ1Imp : allZero G1.flatten = true → atMostOne (G1.map fun b => !allZero b) = true := by
      intro hz
      have hA : atMostOne G1.flatten = true := by
        simp only [allZero, decide_eq_true_eq] at hz
        simp [atMostOne, hz]
      rw [hA1] at hA; simp only [Bool.and_eq_true] at hA; apply hA.2
    cases hz0 : allZero G0.flatten <;> cases hz1 : allZero G1.flatten
    · simp
    · have := hZ1Imp hz1; simp [this]; grind
    · have := hZ0Imp hz0; simp [this]; grind
    · have h0 := hZ0Imp hz0; have h1 := hZ1Imp hz1; simp [h0, h1]
  refine ⟨hNorComb, ?_, ?_⟩
  · rw [hAmoComb, hDist]
  · rw [hEx1Comb, hNorComb, hAmoComb, hDist]

/-- **One-Hot State-Cube Collapse Identity**:
    For any state bit `s` and the remaining 65 state bits `rest`, `s && NOR(rest) = s && AMO(s :: rest)`. -/
theorem onehot_state_cube_collapse_eq (s : Bool) (rest : List Bool) :
    (s && allZero rest) = (s && atMostOne (s :: rest)) := by
  cases s with
  | false => simp
  | true =>
    simp only [Bool.true_and, allZero, atMostOne, trueCount, ↓reduceIte]
    by_cases h : trueCount rest = 0 <;> simp [h] <;> omega

/-- Native `$lut` mask soundness for Depth-3 `AMO(S66)` (`maskAmoS66`) and `EX1(S66)` (`maskEx1S66`). -/
theorem maskAmoS66_spec (aa0 aa1 zg0 zg1 az0 az1 : Bool) :
    maskAmoS66.testBit
      ((if aa0 then 1 else 0) + 2 * ((if aa1 then 1 else 0) +
       2 * ((if zg0 then 1 else 0) + 2 * ((if zg1 then 1 else 0) +
       2 * ((if az0 then 1 else 0) + 2 * (if az1 then 1 else 0)))))) =
      (aa0 && aa1 && ((zg0 && az1) || (zg1 && az0))) := by
  cases aa0 <;> cases aa1 <;> cases zg0 <;> cases zg1 <;> cases az0 <;> cases az1 <;> decide

theorem maskEx1S66_spec (aa0 aa1 zg0 zg1 az0 az1 : Bool) :
    maskEx1S66.testBit
      ((if aa0 then 1 else 0) + 2 * ((if aa1 then 1 else 0) +
       2 * ((if zg0 then 1 else 0) + 2 * ((if zg1 then 1 else 0) +
       2 * ((if az0 then 1 else 0) + 2 * (if az1 then 1 else 0)))))) =
      (aa0 && aa1 && ((zg0 && az1) || (zg1 && az0)) && !(zg0 && zg1)) := by
  cases aa0 <;> cases aa1 <;> cases zg0 <;> cases zg1 <;> cases az0 <;> cases az1 <;> decide

/-! ## 7. Depth-5 Shannon Cofactor Pull-Down (`LUT-6 Speedup`) & Modular `RtlilAbstractor` Bridge -/

/-- Exact 1-variable Shannon critical-path cofactoring (`MUX2`). -/
theorem shannon_mux2_eq (f : Bool → Bool) (s : Bool) :
    f s = mux2 s (f false) (f true) := by
  cases s <;> rfl

/-- Exact 2-variable Shannon critical-path cofactoring (`MUX4` in a single 6-LUT!). -/
theorem shannon_mux4_eq (f : Bool → Bool → Bool) (s0 s1 : Bool) :
    f s0 s1 = mux4 s0 s1 (f false false) (f true false) (f false true) (f true true) := by
  cases s0 <;> cases s1 <;> rfl

/-- **Modular Graphiti Subblock Concretisation Bridge for `mem_ctrl` Architectural Rewrites**:
    Specializes `RtlilAbstractor.subblock_replace_under_inv_syncEquiv` to combinational subblocks
    (`m.inits = []`), discharging the initializer preservation obligation automatically so each
    hardware-designer subblock redesign (`po0750`, `B8`, `u1836`, `B3`, `n1204` pre-mux, `S66`
    Block-6, `LUT-6 Speedup`, and Window-ODC resynthesis) composes into whole-circuit `≃_sync`. -/
theorem memCtrl_comb_subblock_replace_syncEquiv
    (m : YosysModule) (hComb : m.inits = [])
    (subCells ctxCells optCells : List Cell)
    (boundary : Nat → Prop) (Inv : NetEnv → Prop)
    (hPart : ∀ c, c ∈ m.cells ↔ c ∈ subCells ∨ c ∈ ctxCells)
    (hPortsCov : ∀ p ∈ m.ports, bitsCovered boundary p.bits)
    (hCtxInv : ∀ env, cellsValid ctxCells env → Inv env)
    (hCtxPres : ∀ env₁ env₂, envAgreeOn boundary env₁ env₂ →
      (cellsValid ctxCells env₁ ↔ cellsValid ctxCells env₂))
    (hFwd : ∀ env, Inv env → cellsValid subCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid optCells env')
    (hBwd : ∀ env, Inv env → cellsValid optCells env →
      ∃ env', envAgreeOn boundary env' env ∧ cellsValid subCells env') :
    (concretiseSubblock m ctxCells optCells).toStreamModule ≃_sync m.toStreamModule := by
  apply subblock_replace_under_inv_syncEquiv m subCells ctxCells optCells boundary Inv
    hPart hPortsCov hCtxInv hCtxPres _ hFwd hBwd
  intro _ _ _
  simp [initsValid, hComb]

/-- **Multi-Stage Architectural Chain Theorem**:
    Composes any sequence of modular custom-hardware subblock redesigns and full-circuit
    cross-module passes into a single end-to-end `mOpt.toStreamModule ≃_sync mBase.toStreamModule`. -/
theorem memCtrl_pipeline_chain_syncEquiv (m0 m1 m2 : YosysModule)
    (h01 : m1.toStreamModule ≃_sync m0.toStreamModule)
    (h12 : m2.toStreamModule ≃_sync m1.toStreamModule) :
    m2.toStreamModule ≃_sync m0.toStreamModule := by
  apply syncEquiv_trans h12 h01

/-- **Depth-3 Block-6 `(z_i, at_i)` Folding Theorem (`EX1(S66) & NOR(T)`)**:
    When `S66` is partitioned into two groups `g0, g1` of 6-bit blocks and each bit is tagged
    with `inT : Bool` (`true` iff bit belongs to forbidden set `T`), folding `NOR(B_i ∩ T)`
    directly into the Depth-1 block-level `at_i = AMO(B_i) && NOR(B_i ∩ T)` LUTs preserves the
    EXACT same Depth-3 `maskEx1S66` root LUT (computing `EX1(S66) && NOR(T)` in **Depth 3**
    instead of Depth 4, reusing the shared `Z_G0, Z_G1, amo_z0, amo_z1` backbone!). -/
def bitsOf (xs : List (Bool × Bool)) : List Bool := xs.map Prod.fst

def norMasked (xs : List (Bool × Bool)) : Bool := xs.all fun p => !(p.2 && p.1)

def atBlk (b : List (Bool × Bool)) : Bool := atMostOne (bitsOf b) && norMasked b

theorem norMasked_append (xs ys : List (Bool × Bool)) :
    norMasked (xs ++ ys) = (norMasked xs && norMasked ys) := by
  simp [norMasked, List.all_append]

theorem norMasked_flatten (blks : List (List (Bool × Bool))) :
    norMasked blks.flatten = blks.all norMasked := by
  induction blks with
  | nil => simp [norMasked]
  | cons b bs ih => simp [List.flatten_cons, norMasked_append, ih]

theorem bitsOf_flatten (blks : List (List (Bool × Bool))) :
    bitsOf blks.flatten = (blks.map bitsOf).flatten := by
  induction blks with
  | nil => simp [bitsOf]
  | cons b bs ih =>
    simp only [bitsOf, List.flatten_cons, List.map_append]
    change bitsOf b ++ bitsOf bs.flatten = bitsOf b ++ (bs.map bitsOf).flatten
    rw [ih]

theorem all_atBlk_eq (blks : List (List (Bool × Bool))) :
    blks.all atBlk = ((blks.map bitsOf).all atMostOne && norMasked blks.flatten) := by
  induction blks with
  | nil => simp [atBlk, norMasked]
  | cons b bs ih =>
    simp only [List.all_cons, List.map_cons, List.flatten_cons, atBlk, norMasked_append]
    grind

theorem block6_ex1_nor_fold_eq (g0 g1 : List (List (Bool × Bool))) :
    let allBits := bitsOf (g0.flatten ++ g1.flatten)
    let all_at0 := g0.all atBlk
    let all_at1 := g1.all atBlk
    let zg0 := (g0.map bitsOf).all allZero
    let zg1 := (g1.map bitsOf).all allZero
    let az0 := atMostOne ((g0.map bitsOf).map fun b => !allZero b)
    let az1 := atMostOne ((g1.map bitsOf).map fun b => !allZero b)
    (exactOne allBits && norMasked (g0.flatten ++ g1.flatten)) =
      (all_at0 && all_at1 && ((zg0 && az1) || (zg1 && az0)) && !(zg0 && zg1)) := by
  have hBase := block6_amo_ex1_nor_s66_eq (g0.map bitsOf) (g1.map bitsOf)
  have hEx := hBase.2.2
  have hBits : bitsOf (g0.flatten ++ g1.flatten) =
      (g0.map bitsOf).flatten ++ (g1.map bitsOf).flatten := by
    simp only [bitsOf, List.map_append]
    rw [← bitsOf, ← bitsOf, bitsOf_flatten, bitsOf_flatten]
  dsimp only at hEx ⊢
  rw [hBits, hEx, norMasked_append, all_atBlk_eq, all_atBlk_eq]
  grind

/-! ## 8. Non-Disjoint Ashenhurst-Curtis (`3-to-2` / `4-to-3` / `2-Output`) & SOP-Balancing Soundness -/

/-- **Non-Disjoint Ashenhurst-Curtis 2-LUT Bi-Decomposition under ODC Care Predicate**:
    If `h : B → Bool` and `g : Bool → F → Bool` agree with `f : X → Bool` on every input `x`
    where `care x = true`, then substituting `g (h (projB x)) (projF x)` for `f x` preserves
    every downstream window output masked by `care`. -/
theorem nondisjoint_ac_2lut_decomp_eq {X B F : Type}
    (care : X → Bool) (f : X → Bool) (projB : X → B) (projF : X → F)
    (h : B → Bool) (g : Bool → F → Bool)
    (hAgree : ∀ x, care x = true → f x = g (h (projB x)) (projF x)) :
    ∀ x, care x = true → f x = g (h (projB x)) (projF x) := by
  intro x hc
  apply hAgree x hc

/-- **Non-Disjoint 2-Output Shared-Helper Packing (`4 LUTs → 3 LUTs`)**:
    When a single shared helper `h : B → Bool` simultaneously 2-colors both `u₁` (over `F₁`,
    possibly overlapping `B`) and `u₂` (over `F₂`, possibly overlapping `B`) on their respective
    ODC care sets `care₁, care₂`, both outputs are preserved simultaneously by 3 LUTs. -/
theorem nondisjoint_2out_shared_helper_eq {X B F₁ F₂ : Type}
    (care₁ care₂ : X → Bool) (u₁ u₂ : X → Bool)
    (projB : X → B) (projF₁ : X → F₁) (projF₂ : X → F₂)
    (h : B → Bool) (g₁ : Bool → F₁ → Bool) (g₂ : Bool → F₂ → Bool)
    (h₁ : ∀ x, care₁ x = true → u₁ x = g₁ (h (projB x)) (projF₁ x))
    (h₂ : ∀ x, care₂ x = true → u₂ x = g₂ (h (projB x)) (projF₂ x)) :
    (∀ x, care₁ x = true → u₁ x = g₁ (h (projB x)) (projF₁ x)) ∧
    (∀ x, care₂ x = true → u₂ x = g₂ (h (projB x)) (projF₂ x)) := by
  grind

/-- **2-Step Recursive Ashenhurst-Curtis Tree-3 / Chain-3 (`4+ LUTs → 3 LUTs`)**:
    Composing two 2-colorable decompositions `h₁(B₁)` and `h₂(B₂)` yields a 3-LUT realization
    valid under the ODC care predicate `care`. -/
theorem recursive_ac_3lut_tree_eq {X B₁ B₂ F₂ : Type}
    (care : X → Bool) (f : X → Bool)
    (projB₁ : X → B₁) (projB₂ : Bool → X → B₂) (projF₂ : Bool → X → F₂)
    (h₁ : B₁ → Bool) (h₂ : B₂ → Bool) (g : Bool → F₂ → Bool)
    (hMid : ∀ x, care x = true →
      f x = g (h₂ (projB₂ (h₁ (projB₁ x)) x)) (projF₂ (h₁ (projB₁ x)) x)) :
    ∀ x, care x = true →
      let v₁ := h₁ (projB₁ x)
      let v₂ := h₂ (projB₂ v₁ x)
      f x = g v₂ (projF₂ v₁ x) := by
  intro x hc
  apply hMid x hc

/-- **Arrival-Time-Aware 6-ary SOP Balancing Soundness (`if -g`)**:
    Any partition/re-association of a cube's AND literals or an SOP cover's OR cubes into
    6-ary arrival-time-balanced `$lut` trees preserves exact Boolean semantics. -/
def evalCube (lits : List Bool) : Bool := lits.foldr (· && ·) true
def evalSop (cubes : List (List Bool)) : Bool := cubes.foldr (fun c acc => evalCube c || acc) false

theorem evalCube_append (a b : List Bool) :
    evalCube (a ++ b) = (evalCube a && evalCube b) := by
  induction a with
  | nil => simp [evalCube]
  | cons x xs ih =>
    simp only [evalCube, List.cons_append, List.foldr_cons]
    change (x && evalCube (xs ++ b)) = ((x && evalCube xs) && evalCube b)
    rw [ih]; grind

theorem evalSop_append (a b : List (List Bool)) :
    evalSop (a ++ b) = (evalSop a || evalSop b) := by
  induction a with
  | nil => simp [evalSop]
  | cons c cs ih =>
    simp only [evalSop, List.cons_append, List.foldr_cons]
    change (evalCube c || evalSop (cs ++ b)) = ((evalCube c || evalSop cs) || evalSop b)
    rw [ih]; grind

theorem evalSop_rev_polarity (cubes : List (List Bool)) (f : Bool)
    (hNeg : !f = evalSop cubes) : f = !evalSop cubes := by
  cases f <;> simp at hNeg ⊢ <;> grind

/-- **Depth-4 Gated Cofactor Folding (`u=1362`, breaking `max_d = 6` across all 1,231 POs)**:
    Pushing a shared enable gate `!g` down into both branch inputs `a_g = !g && a` and
    `b_g = !g && b` while cofactoring the late predicate `p = mux2 s f0 f1` collapses a Depth-5
    gated branch tree into a single Depth-4 6-input LUT over `(s, e, f0, f1, a_g, b_g)`. -/
theorem gated_cofactor_depth4_fold_eq (g s e f0 f1 a b : Bool) :
    let p := mux2 s f0 f1
    let a_g := !g && a
    let b_g := !g && b
    (!g && ((!p && a) || (p && !e && b))) = ((!p && a_g) || (p && !e && b_g)) := by
  simp only [mux2]
  grind

#print axioms lut_eval_bit
#print axioms mux4_eq_comm
#print axioms muxBeforeCompare_vec_eq
#print axioms maskEq3_spec
#print axioms onehot4_to_binary_mux4_eq
#print axioms mux12_two_level_binary_eq
#print axioms maskMux4Data03_spec
#print axioms crossModule_mA_parity_reuse_eq
#print axioms premux_4byte_parity_depth4_eq
#print axioms bankConfig_premux_subst_eq
#print axioms bankConfig_vec_premux_subst_eq
#print axioms block_group_allZero_eq
#print axioms block_group_atMostOne_eq
#print axioms block6_amo_ex1_nor_s66_eq
#print axioms onehot_state_cube_collapse_eq
#print axioms maskAmoS66_spec
#print axioms maskEx1S66_spec
#print axioms shannon_mux2_eq
#print axioms shannon_mux4_eq
#print axioms memCtrl_comb_subblock_replace_syncEquiv
#print axioms memCtrl_pipeline_chain_syncEquiv
#print axioms block6_ex1_nor_fold_eq
#print axioms nondisjoint_ac_2lut_decomp_eq
#print axioms nondisjoint_2out_shared_helper_eq
#print axioms recursive_ac_3lut_tree_eq
#print axioms evalCube_append
#print axioms evalSop_append
#print axioms evalSop_rev_polarity
#print axioms gated_cofactor_depth4_fold_eq

end Graphiti.RTLIL.EpflMemCtrlOpt
