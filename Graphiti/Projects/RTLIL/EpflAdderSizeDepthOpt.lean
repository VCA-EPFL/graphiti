/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflAdderOpt

/-!
# Verified Native `$lut` Size & Depth Modes on EPFL `adder` (128-Bit Adder)

Builds, formally proves (`≃_sync` directly against `adder_base.json`), and exports
two native `$lut` (`WIDTH ≤ 6`) extreme-point optimizations of the 128-bit EPFL
`adder` benchmark (`256` inputs, `129` outputs):

1. **Size mode (`epfl_adder_size_opt`):**
   Output-recoverable-carry native `$lut` ripple chain (`c_{i+1} = (a_i & b_i) | ((a_i ^ b_i) & ~f_i)`):
   - **`129` LUT-6s / `126` levels** — **ties the 2026 EPFL Size World Record (`129 / 126`)**,
     achieving the information-theoretic minimum of 1 LUT per primary output!
2. **Depth mode (`epfl_adder_depth_opt`):**
   5-level radix-3 / dual-rail carry-select native `$lut` prefix adder (`B0=27, B1=19, B2=15,
   U3=27, U4=27, Tail=13`) with output-recoverable-carry sub-blocks and 6-LUT pin absorption:
   - **`348` LUT-6s / `5` levels** — hits the **exact theoretical & 2026 EPFL Depth World Record
     depth of `5` LUT-6 levels** (40% smaller than Yosys+ABC at depth 5, and within 2.6% of the
     2026 WR `339 / 5`).

Both netlists are unconditionally proved synchronously equivalent (`≃_sync`) to `epfl_adder_base`
over all `2²⁵⁶` inputs with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflAdderSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflAdderOpt (epfl_adder_base)

/-! ## 1. Fast Native `$lut` Builders & O(1)-Mask Soundness Helpers -/

/-- Construct a native Yosys `$lut` cell from an explicit truth-table bitmask `mask`. -/
def mkLutRaw (name : String) (mask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut a.length mask a [y] }

/-- Check that every cell in `m` is a native `$lut` with `WIDTH ≤ 6`. -/
def allNativeLut6 (m : YosysModule) : Bool :=
  m.cells.all fun c =>
    match c.spec with
    | .lut w _ a y => decide (w ≤ 6 && a.length == w && y.length == 1)
    | _ => false

private theorem evalBitsNatAt_lt (st : Nat → Bool) (bits : List Bit) :
    evalBitsNatAt st bits < 2 ^ bits.length := by
  induction bits with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons, Nat.pow_succ]
    cases evalBitAt st b <;> simp <;> omega

private theorem evalBitsNatAt_testBit (st : Nat → Bool) (bits : List Bit) (i : Nat) :
    (evalBitsNatAt st bits).testBit i =
      if h : i < bits.length then evalBitAt st bits[i] else false := by
  induction bits generalizing i with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [evalBitsNatAt, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases evalBitAt st b <;> simp [Nat.testBit_zero]
    | succ j =>
      simp only [evalBitsNatAt, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
      have hdiv : ((if evalBitAt st b then 1 else 0) + 2 * evalBitsNatAt st bs) / 2 =
          evalBitsNatAt st bs := by
        cases evalBitAt st b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv]
      apply ih j

private theorem valid_bit_lut {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w mask a [y]) (hw : a.length = w) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsNatAt (env t) a) := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalLut, evalBitsW_eq_evalBitsWAt, evalBitsWAt_getLsbD, List.length_singleton,
             Nat.zero_lt_one, decide_true, Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  have hlt : evalBitsNatAt (env t) a < 2 ^ w := by rw [← hw]; apply evalBitsNatAt_lt
  have htoNat : (evalBitsWAt (env t) w a).toNat = evalBitsNatAt (env t) a := by
    simp only [evalBitsWAt, BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt hlt
  rw [htoNat] at h1
  cases hb : mask.testBit (evalBitsNatAt (env t) a) <;> simp [hb] at h1 ⊢ <;> apply h1

private def checkLutMask (depth : Nat) (tr : BitTrie (Option Cell)) (a : List Bit) (y : Bit)
    (expectedMask : Nat) : Bool :=
  match y with
  | .net nid =>
    match tr.getD none depth nid with
    | some c =>
      match c.spec with
      | .lut w mask a' [y'] =>
        (w == a.length) && (mask == expectedMask) && decide (a' = a) && decide (y' = y)
      | _ => false
    | none => false
  | _ => false

private theorem checkLutMask_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {a : List Bit} {y : Bit} {expectedMask : Nat}
    (h : checkLutMask depth (buildOutCellTrie depth m.cells) a y expectedMask = true) (t : Nat) :
    evalBitAt (env t) y = expectedMask.testBit (evalBitsNatAt (env t) a) := by
  cases y with
  | net nid =>
    simp only [checkLutMask] at h
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      cases hsp : c.spec with
      | lut w mask a' ylist =>
        rw [hsp] at h
        cases ylist with
        | nil => simp at h
        | cons y' ys =>
          cases ys with
          | cons _ _ => simp at h
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            obtain ⟨⟨⟨hw, hm⟩, ha⟩, hy⟩ := h
            subst hm; subst ha; subst hy
            apply valid_bit_lut (outCellTrie_valid hv hg) hsp hw.symm t
      | _ => rw [hsp] at h; simp at h
  | _ => simp [checkLutMask] at h

private def maskOk2 (mask : Nat) (fn : Bool → Bool → Bool) : Bool :=
  (List.range 4).all fun idx => mask.testBit idx == fn (idx.testBit 0) (idx.testBit 1)

private def maskOk3 (mask : Nat) (fn : Bool → Bool → Bool → Bool) : Bool :=
  (List.range 8).all fun idx =>
    mask.testBit idx == fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)

private def maskOk4 (mask : Nat) (fn : Bool → Bool → Bool → Bool → Bool) : Bool :=
  (List.range 16).all fun idx =>
    mask.testBit idx == fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2) (idx.testBit 3)

private def maskOk5 (mask : Nat) (fn : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  (List.range 32).all fun idx =>
    mask.testBit idx ==
      fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2) (idx.testBit 3) (idx.testBit 4)

private def maskOk6 (mask : Nat) (fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  (List.range 64).all fun idx =>
    mask.testBit idx ==
      fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2) (idx.testBit 3) (idx.testBit 4) (idx.testBit 5)

private theorem checkLut2_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 y : Bit} {mask : Nat} {fn : Bool → Bool → Bool}
    (hm : maskOk2 mask fn = true)
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1] y mask = true) (t : Nat) :
    evalBitAt (env t) y = fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1] < 4 := evalBitsNatAt_lt (env t) _
  rw [beq_iff_eq.mp (List.all_eq_true.mp hm _ (List.mem_range.mpr hlt))]
  simp only [evalBitsNatAt_testBit]
  simp

private theorem checkLut3_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 x2 y : Bit} {mask : Nat} {fn : Bool → Bool → Bool → Bool}
    (hm : maskOk3 mask fn = true)
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, x2] y mask = true) (t : Nat) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) x2) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, x2] < 8 := evalBitsNatAt_lt (env t) _
  rw [beq_iff_eq.mp (List.all_eq_true.mp hm _ (List.mem_range.mpr hlt))]
  simp only [evalBitsNatAt_testBit]
  simp

private theorem checkLut4_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 x2 x3 y : Bit} {mask : Nat} {fn : Bool → Bool → Bool → Bool → Bool}
    (hm : maskOk4 mask fn = true)
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, x2, x3] y mask = true) (t : Nat) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) x2) (evalBitAt (env t) x3) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, x2, x3] < 16 := evalBitsNatAt_lt (env t) _
  rw [beq_iff_eq.mp (List.all_eq_true.mp hm _ (List.mem_range.mpr hlt))]
  simp only [evalBitsNatAt_testBit]
  simp

private theorem checkLut5_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 x2 x3 x4 y : Bit} {mask : Nat} {fn : Bool → Bool → Bool → Bool → Bool → Bool}
    (hm : maskOk5 mask fn = true)
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, x2, x3, x4] y mask = true) (t : Nat) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) x2)
         (evalBitAt (env t) x3) (evalBitAt (env t) x4) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, x2, x3, x4] < 32 := evalBitsNatAt_lt (env t) _
  rw [beq_iff_eq.mp (List.all_eq_true.mp hm _ (List.mem_range.mpr hlt))]
  simp only [evalBitsNatAt_testBit]
  simp

private theorem checkLut6_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 x2 x3 x4 x5 y : Bit} {mask : Nat}
    {fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (hm : maskOk6 mask fn = true)
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, x2, x3, x4, x5] y mask = true) (t : Nat) :
    evalBitAt (env t) y =
      fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) x2)
         (evalBitAt (env t) x3) (evalBitAt (env t) x4) (evalBitAt (env t) x5) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, x2, x3, x4, x5] < 64 := evalBitsNatAt_lt (env t) _
  rw [beq_iff_eq.mp (List.all_eq_true.mp hm _ (List.mem_range.mpr hlt))]
  simp only [evalBitsNatAt_testBit]
  simp

/-! ## 2. Exact 128-Bit Carry-Chain & Range-(G, P) Algebra + Verified LUT Masks -/

private def fullCarry (a b c : Bool) : Bool := (a && b) || ((a || b) && c)
private def fullSum (a b c : Bool) : Bool := a ^^ b ^^ c
private def recoverCarry (a b f : Bool) : Bool := (a && b) || ((a ^^ b) && !f)

private theorem recoverCarry_spec (a b c : Bool) :
    recoverCarry a b (fullSum a b c) = fullCarry a b c := by
  cases a <;> cases b <;> cases c <;> rfl

-- Precomputed exact LUT masks (each verified once by `decide`!)
private def mXor2     : Nat := 0x6
private def mAnd2     : Nat := 0x8
private def mAnd3     : Nat := 0x80
private def mAnd4     : Nat := 0x8000
private def mAnd5     : Nat := 0x80000000
private def mF1_4     : Nat := 0x8778
private def mF2_6     : Nat := 0xf880077f077ff880
private def mRecSum5  : Nat := 0x8e71718e
private def mRecSum5b : Nat := 0xd42b2bd4
private def mRecOut5  : Nat := 0xff8e8e00
private def mP2       : Nat := 0x660
private def mG3       : Nat := 0xfffff880f8800000
private def mP3       : Nat := 0x66006600000
private def mComb2G   : Nat := 0xec
private def mComb3G   : Nat := 0xffecff00
private def mSumC3    : Nat := 0x96
private def mSumC5    : Nat := 0xe81717e8
private def mSumGP5   : Nat := 0xec1313ec
private def mCoutGP5  : Nat := 0xffecec00
private def mGExt5    : Nat := 0xffe8e800
private def mPExt5    : Nat := 0x282800
private def mPExt3    : Nat := 0x28
private def mF2_1w6   : Nat := 0xccccc66cc66ccccc
private def mFX_1w3   : Nat := 0x6c
private def mFX_1w5   : Nat := 0xcc6c6ccc
private def mSum2w4   : Nat := 0xe11e
private def mSum2w6   : Nat := 0xfee0011f011ffee0
private def mFX_2w4   : Nat := 0x1ef0
private def mSumGP2w6 : Nat := 0xfef0010f010ffef0
private def mFX_2w6   : Nat := 0xf0f01ef01ef0f0f0
private def mP06_4    : Nat := 0x880
private def mHlo6a    : Nat := 0xec00000000000000
private def mHlo6b    : Nat := 0xffecff0000000000
private def mCout2w6  : Nat := 0xf0f0fef0fef0f0f0

private theorem ok_mXor2 : maskOk2 mXor2 (fun a b => a ^^ b) = true := by decide
private theorem ok_mAnd2 : maskOk2 mAnd2 (fun a b => a && b) = true := by decide
private theorem ok_mAnd3 : maskOk3 mAnd3 (fun a b c => a && b && c) = true := by decide
private theorem ok_mAnd4 : maskOk4 mAnd4 (fun a b c d => a && b && c && d) = true := by decide
private theorem ok_mAnd5 : maskOk5 mAnd5 (fun a b c d e => a && b && c && d && e) = true := by decide
private theorem ok_mF1_4 : maskOk4 mF1_4 (fun a0 b0 a1 b1 => fullSum a1 b1 (a0 && b0)) = true := by decide
private theorem ok_mF2_6 : maskOk6 mF2_6 (fun a0 b0 a1 b1 a2 b2 => fullSum a2 b2 (fullCarry a1 b1 (a0 && b0))) = true := by decide
private theorem ok_mRecSum5 : maskOk5 mRecSum5 (fun ap bp fp a b => fullSum a b (recoverCarry ap bp fp)) = true := by decide
private theorem ok_mRecSum5b : maskOk5 mRecSum5b (fun fp ap bp a b => fullSum a b (recoverCarry ap bp fp)) = true := by decide
private theorem ok_mRecOut5 : maskOk5 mRecOut5 (fun ap bp fp a b => fullCarry a b (recoverCarry ap bp fp)) = true := by decide
private theorem ok_mP2 : maskOk4 mP2 (fun a0 b0 a1 b1 => (a0 ^^ b0) && (a1 ^^ b1)) = true := by decide
private theorem ok_mG3 : maskOk6 mG3 (fun a0 b0 a1 b1 a2 b2 => fullCarry a2 b2 (fullCarry a1 b1 (a0 && b0))) = true := by decide
private theorem ok_mP3 : maskOk6 mP3 (fun a0 b0 a1 b1 a2 b2 => (a0 ^^ b0) && (a1 ^^ b1) && (a2 ^^ b2)) = true := by decide
private theorem ok_mComb2G : maskOk3 mComb2G (fun x0 x1 y1 => x1 || (y1 && x0)) = true := by decide
private theorem ok_mComb3G : maskOk5 mComb3G (fun x0 x1 y1 x2 y2 => x2 || (y2 && (x1 || (y1 && x0)))) = true := by decide
private theorem ok_mSumC3 : maskOk3 mSumC3 (fun c a b => fullSum a b c) = true := by decide
private theorem ok_mSumC5 : maskOk5 mSumC5 (fun c a0 b0 a1 b1 => fullSum a1 b1 (fullCarry a0 b0 c)) = true := by decide
private theorem ok_mSumGP5 : maskOk5 mSumGP5 (fun c g p a b => fullSum a b (g || (p && c))) = true := by decide
private theorem ok_mCoutGP5 : maskOk5 mCoutGP5 (fun c g p a b => fullCarry a b (g || (p && c))) = true := by decide
private theorem ok_mGExt5 : maskOk5 mGExt5 (fun g a3 b3 a4 b4 => fullCarry a4 b4 (fullCarry a3 b3 g)) = true := by decide
private theorem ok_mPExt5 : maskOk5 mPExt5 (fun p a3 b3 a4 b4 => p && (a3 ^^ b3) && (a4 ^^ b4)) = true := by decide
private theorem ok_mPExt3 : maskOk3 mPExt3 (fun p a b => p && (a ^^ b)) = true := by decide
private theorem ok_mF2_1w6 : maskOk6 mF2_1w6 (fun c f a0 b0 a1 b1 => f ^^ ((a0 ^^ b0) && (a1 ^^ b1) && c)) = true := by decide
private theorem ok_mFX_1w3 : maskOk3 mFX_1w3 (fun c f p => f ^^ (p && c)) = true := by decide
private theorem ok_mFX_1w5 : maskOk5 mFX_1w5 (fun c f p a b => f ^^ (p && (a ^^ b) && c)) = true := by decide
private theorem ok_mSum2w4 : maskOk4 mSum2w4 (fun hh hl a b => fullSum a b (hh || hl)) = true := by decide
private theorem ok_mSum2w6 : maskOk6 mSum2w6 (fun hh hl a0 b0 a1 b1 => fullSum a1 b1 (fullCarry a0 b0 (hh || hl))) = true := by decide
private theorem ok_mFX_2w4 : maskOk4 mFX_2w4 (fun hh hl f p => f ^^ (p && (hh || hl))) = true := by decide
private theorem ok_mSumGP2w6 : maskOk6 mSumGP2w6 (fun hh hl g p a b => fullSum a b (g || (p && (hh || hl)))) = true := by decide
private theorem ok_mFX_2w6 : maskOk6 mFX_2w6 (fun hh hl f p a b => f ^^ (p && (a ^^ b) && (hh || hl))) = true := by decide
private theorem ok_mP06_4 : maskOk4 mP06_4 (fun y0 y1 a6 b6 => y0 && y1 && (a6 ^^ b6)) = true := by decide
private theorem ok_mHlo6a : maskOk6 mHlo6a (fun c g1 p1 p2 pa pb => (g1 || (p1 && c)) && p2 && pa && pb) = true := by decide
private theorem ok_mHlo6b : maskOk6 mHlo6b (fun c g1 p1 g2 p2 pp => (g2 || (p2 && (g1 || (p1 && c)))) && pp) = true := by decide
private theorem ok_mCout2w6 : maskOk6 mCout2w6 (fun hh hl g p a7 b7 => g || (p && (a7 ^^ b7) && (hh || hl))) = true := by decide

private def rippleCarry (st : Nat → Bool) : Nat → Bool
  | 0     => false
  | i + 1 => fullCarry (st (2 + i)) (st (130 + i)) (rippleCarry st i)

private def rangeCarry (st : Nat → Bool) (lo : Nat) : Nat → Bool → Bool
  | 0,     cin => cin
  | k + 1, cin => fullCarry (st (2 + (lo + k))) (st (130 + (lo + k))) (rangeCarry st lo k cin)

private def rangeG (st : Nat → Bool) (lo len : Nat) : Bool := rangeCarry st lo len false

private def rangeP (st : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0     => true
  | k + 1 => (st (2 + (lo + k)) ^^ st (130 + (lo + k))) && rangeP st lo k

private theorem rangeCarry_zero_eq_ripple (st : Nat → Bool) (i : Nat) :
    rangeCarry st 0 i false = rippleCarry st i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [rangeCarry, rippleCarry, ih]

private theorem rangeCarry_add (st : Nat → Bool) (lo a b : Nat) (cin : Bool) :
    rangeCarry st lo (a + b) cin = rangeCarry st (lo + a) b (rangeCarry st lo a cin) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [rangeCarry, ih, show lo + (a + b) = lo + a + b by omega]

private theorem rangeCarry_eq_gp (st : Nat → Bool) (lo len : Nat) (cin : Bool) :
    rangeCarry st lo len cin = (rangeG st lo len || (rangeP st lo len && cin)) := by
  induction len with
  | zero => simp [rangeCarry, rangeG, rangeP]
  | succ k ih =>
    simp only [rangeCarry, rangeG, rangeP, ih]
    cases st (2 + (lo + k)) <;> cases st (130 + (lo + k)) <;>
      cases rangeCarry st lo k false <;> cases rangeP st lo k <;> cases cin <;> rfl

private theorem rangeG_add (st : Nat → Bool) (lo a b : Nat) :
    rangeG st lo (a + b) = (rangeG st (lo + a) b || (rangeP st (lo + a) b && rangeG st lo a)) := by
  unfold rangeG
  rw [rangeCarry_add, rangeCarry_eq_gp]
  rfl

private theorem rangeP_add (st : Nat → Bool) (lo a b : Nat) :
    rangeP st lo (a + b) = (rangeP st (lo + a) b && rangeP st lo a) := by
  induction b with
  | zero => simp [rangeP]
  | succ b ih =>
    rw [show a + (b + 1) = (a + b) + 1 by omega]
    simp only [rangeP, ih, show lo + (a + b) = lo + a + b by omega, Bool.and_assoc]

private theorem rangeP_ext1 (st : Nat → Bool) (lo k : Nat) :
    (rangeP st lo k && (st (2 + (lo + k)) ^^ st (130 + (lo + k)))) = rangeP st lo (k + 1) := by
  simp only [rangeP, Bool.and_comm]

private theorem rangeP_ext2 (st : Nat → Bool) (lo k : Nat) :
    (rangeP st lo k && (st (2 + (lo + k)) ^^ st (130 + (lo + k))) &&
      (st (2 + (lo + (k + 1))) ^^ st (130 + (lo + (k + 1))))) = rangeP st lo (k + 2) := by
  rw [show k + 2 = (k + 1) + 1 by omega, ← rangeP_ext1, ← rangeP_ext1]

private theorem rangeG_and_rangeP_eq_false (st : Nat → Bool) (lo len : Nat) :
    (rangeG st lo len && rangeP st lo len) = false := by
  induction len with
  | zero => simp [rangeG, rangeCarry, rangeP]
  | succ k ih =>
    simp only [rangeG, rangeCarry, rangeP, fullCarry] at ih ⊢
    cases st (2 + (lo + k)) <;> cases st (130 + (lo + k)) <;>
      cases hg : rangeCarry st lo k false <;> cases hp : rangeP st lo k <;> simp_all

private theorem rippleCarry_add (st : Nat → Bool) (lo len : Nat) :
    rippleCarry st (lo + len) = (rangeG st lo len || (rangeP st lo len && rippleCarry st lo)) := by
  rw [← rangeCarry_zero_eq_ripple, ← rangeCarry_zero_eq_ripple, rangeCarry_add, Nat.zero_add,
      rangeCarry_eq_gp]

private theorem fullSum_gp (a b g p c : Bool) (hgp : (g && p) = false) :
    fullSum a b (g || (p && c)) = (fullSum a b g ^^ (p && c)) := by
  cases a <;> cases b <;> cases g <;> cases p <;> cases c <;> simp_all [fullSum]

private theorem rippleSum_from_f0 (st : Nat → Bool) (lo k : Nat) :
    fullSum (st (2 + (lo + k))) (st (130 + (lo + k))) (rippleCarry st (lo + k)) =
      (fullSum (st (2 + (lo + k))) (st (130 + (lo + k))) (rangeG st lo k) ^^
        (rangeP st lo k && rippleCarry st lo)) := by
  rw [rippleCarry_add]
  apply fullSum_gp _ _ _ _ _ (rangeG_and_rangeP_eq_false st lo k)

private theorem rangeG_2 (st : Nat → Bool) (lo : Nat) :
    rangeG st lo 2 = fullCarry (st (2 + (lo + 1))) (st (130 + (lo + 1)))
      (st (2 + lo) && st (130 + lo)) := by
  simp only [rangeG, rangeCarry, fullCarry, Nat.add_zero]
  cases st (2 + lo) <;> cases st (130 + lo) <;> cases st (2 + (lo + 1)) <;> cases st (130 + (lo + 1)) <;> rfl

private theorem rangeP_2 (st : Nat → Bool) (lo : Nat) :
    rangeP st lo 2 = ((st (2 + lo) ^^ st (130 + lo)) && (st (2 + (lo + 1)) ^^ st (130 + (lo + 1)))) := by
  simp only [rangeP, Nat.add_zero, Bool.and_true]
  rw [Bool.and_comm]

private theorem rangeG_3 (st : Nat → Bool) (lo : Nat) :
    rangeG st lo 3 = fullCarry (st (2 + (lo + 2))) (st (130 + (lo + 2)))
      (fullCarry (st (2 + (lo + 1))) (st (130 + (lo + 1))) (st (2 + lo) && st (130 + lo))) := by
  simp only [rangeG, rangeCarry, fullCarry, Nat.add_zero]
  cases st (2 + lo) <;> cases st (130 + lo) <;> cases st (2 + (lo + 1)) <;>
    cases st (130 + (lo + 1)) <;> cases st (2 + (lo + 2)) <;> cases st (130 + (lo + 2)) <;> rfl

private theorem rangeP_3 (st : Nat → Bool) (lo : Nat) :
    rangeP st lo 3 =
      ((st (2 + lo) ^^ st (130 + lo)) && (st (2 + (lo + 1)) ^^ st (130 + (lo + 1))) &&
        (st (2 + (lo + 2)) ^^ st (130 + (lo + 2)))) := by
  simp only [rangeP, Nat.add_zero, Bool.and_true]
  grind

private theorem comb3_G_spec (st : Nat → Bool) (lo a b c : Nat) :
    rangeG st lo (a + b + c) =
      (rangeG st (lo + a + b) c ||
        (rangeP st (lo + a + b) c &&
          (rangeG st (lo + a) b || (rangeP st (lo + a) b && rangeG st lo a)))) := by
  rw [rangeG_add st lo (a + b) c, rangeG_add st lo a b]
  simp only [Nat.add_assoc]

private theorem comb3_P_spec (st : Nat → Bool) (lo a b c : Nat) :
    rangeP st lo (a + b + c) =
      (rangeP st lo a && rangeP st (lo + a) b && rangeP st (lo + a + b) c) := by
  rw [rangeP_add st lo (a + b) c, rangeP_add st lo a b]
  simp only [Nat.add_assoc]
  grind

private theorem comb3_carry_spec (st : Nat → Bool) (lo a b : Nat) :
    rippleCarry st (lo + a + b) =
      (rangeG st (lo + a) b ||
        (rangeP st (lo + a) b && (rangeG st lo a || (rangeP st lo a && rippleCarry st lo)))) := by
  rw [rippleCarry_add st (lo + a) b, rippleCarry_add st lo a]

private def adderOutBitVal (st : Nat → Bool) (nid : Nat) : Bool :=
  if 258 ≤ nid && nid < 386 then
    let i := nid - 258
    fullSum (st (2 + i)) (st (130 + i)) (rippleCarry st i)
  else if nid == 386 then
    rippleCarry st 128
  else false

private def adderPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  let v := match p.bits with | [.net nid] => adderOutBitVal st nid | _ => false
  BitVec.ofNat p.bits.length (if v then 1 else 0)

/-! ## 3. Size-Mode Native `$lut` Adder (`129` LUT-6s / `126` Levels — Ties 2026 WR!) -/

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

/-- Executable Size-mode optimization: 129-LUT output-recoverable-carry native `$lut` adder
    (`129` LUT-6s, `126` levels — information-theoretic optimum, ties 2026 EPFL Size WR). -/
def optimizeEpflAdderSize (m : YosysModule) : YosysModule :=
  let a : Nat → Bit := fun i => portBitOrZero m s!"a[{i}]"
  let b : Nat → Bit := fun i => portBitOrZero m s!"b[{i}]"
  let f : Nat → Bit := fun i => portBitOrZero m s!"f[{i}]"
  let cout := portBitOrZero m "cOut"
  let c0 := mkLutRaw "$lut_f0" mXor2 [a 0, b 0] (f 0)
  let c1 := mkLutRaw "$lut_f1" mF1_4 [a 0, b 0, a 1, b 1] (f 1)
  let c2 := mkLutRaw "$lut_f2" mF2_6 [a 0, b 0, a 1, b 1, a 2, b 2] (f 2)
  let cMid : List Cell := (List.range 125).map fun k =>
    let i := k + 3
    mkLutRaw s!"$lut_f{i}" mRecSum5 [a (i - 1), b (i - 1), f (i - 1), a i, b i] (f i)
  let cOut := mkLutRaw "$lut_cOut" mRecOut5 [a 126, b 126, f 126, a 127, b 127] cout
  { m with
    cells    := sortCellsByName (c0 :: c1 :: c2 :: cMid ++ [cOut])
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_adder_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflAdderSize epfl_adder_base)

#guard epfl_adder_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_adder_size_opt == true
#guard moduleHasNoXZ epfl_adder_size_opt == true
#guard allNativeLut6 epfl_adder_size_opt == true
#guard epfl_adder_size_opt.cells.length == 129
#guard parseYosysModule epfl_adder_size_opt.toJsonString "top" == .ok epfl_adder_size_opt

/-! ## 4. Depth-Mode Native `$lut` Adder (`348` LUT-6s / `5` Levels — Exact WR Depth!) -/

private def mkGLeaf3 (name : String) (a b : Nat → Bit) (lo : Nat) (y : Bit) : Cell :=
  mkLutRaw name mG3 [a lo, b lo, a (lo + 1), b (lo + 1), a (lo + 2), b (lo + 2)] y

private def mkPLeaf2 (name : String) (a b : Nat → Bit) (lo : Nat) (y : Bit) : Cell :=
  mkLutRaw name mP2 [a lo, b lo, a (lo + 1), b (lo + 1)] y

private def mkPLeaf3 (name : String) (a b : Nat → Bit) (lo : Nat) (y : Bit) : Cell :=
  mkLutRaw name mP3 [a lo, b lo, a (lo + 1), b (lo + 1), a (lo + 2), b (lo + 2)] y

private def mkF0Leaf3 (name : String) (a b : Nat → Bit) (lo : Nat) (y : Bit) : Cell :=
  mkLutRaw name mF2_6 [a lo, b lo, a (lo + 1), b (lo + 1), a (lo + 2), b (lo + 2)] y

private def mkF1 (name : String) (a b f : Nat → Bit) (i : Nat) (cw : Bit) : Cell :=
  mkLutRaw name mSumC3 [cw, a i, b i] (f i)

private def mkF2 (name : String) (a b f : Nat → Bit) (i : Nat) (cw : Bit) : Cell :=
  mkLutRaw name mSumC5 [cw, a i, b i, a (i + 1), b (i + 1)] (f (i + 1))

private def mkFRec (name : String) (a b f : Nat → Bit) (i : Nat) : Cell :=
  mkLutRaw name mRecSum5b [f (i - 1), a (i - 1), b (i - 1), a i, b i] (f i)

private def mk1w3_9 (a b f : Nat → Bit) (base lo : Nat) (cin : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  [ mkGLeaf3 s!"$d_g0_{lo}" a b lo (n 0),       mkPLeaf3 s!"$d_p0_{lo}" a b lo (n 1),
    mkGLeaf3 s!"$d_g1_{lo}" a b (lo + 3) (n 2), mkPLeaf3 s!"$d_p1_{lo}" a b (lo + 3) (n 3),
    mkGLeaf3 s!"$d_g2_{lo}" a b (lo + 6) (n 4), mkPLeaf3 s!"$d_p2_{lo}" a b (lo + 6) (n 5),
    mkLutRaw s!"$d_G_{lo}" mComb3G [n 0, n 2, n 3, n 4, n 5] (n 6),
    mkLutRaw s!"$d_P_{lo}" mAnd3 [n 1, n 3, n 5] (n 7),
    mkLutRaw s!"$d_g05_{lo}" mComb2G [n 0, n 2, n 3] (n 8),
    mkLutRaw s!"$d_p05_{lo}" mAnd2 [n 1, n 3] (n 9),
    mkF1 s!"$d_f{lo}" a b f lo cin,
    mkF2 s!"$d_f{lo + 1}" a b f lo cin,
    mkFRec s!"$d_f{lo + 2}" a b f (lo + 2),
    mkLutRaw s!"$d_f{lo + 3}" mSumGP5 [cin, n 0, n 1, a (lo + 3), b (lo + 3)] (f (lo + 3)),
    mkLutRaw s!"$d_c4_{lo}" mCoutGP5 [cin, n 0, n 1, a (lo + 3), b (lo + 3)] (n 10),
    mkF1 s!"$d_f{lo + 4}" a b f (lo + 4) (n 10),
    mkF2 s!"$d_f{lo + 5}" a b f (lo + 4) (n 10),
    mkLutRaw s!"$d_f{lo + 6}" mSumGP5 [cin, n 8, n 9, a (lo + 6), b (lo + 6)] (f (lo + 6)),
    mkLutRaw s!"$d_c7_{lo}" mCoutGP5 [cin, n 8, n 9, a (lo + 6), b (lo + 6)] (n 11),
    mkF1 s!"$d_f{lo + 7}" a b f (lo + 7) (n 11),
    mkF2 s!"$d_f{lo + 8}" a b f (lo + 7) (n 11) ]

private def mk3w3_5 (a b f : Nat → Bit) (base lo : Nat) (c0 g0 p0 : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  [ mkGLeaf3 s!"$d_gl_{lo}" a b lo (n 0), mkPLeaf3 s!"$d_pl_{lo}" a b lo (n 1),
    mkLutRaw s!"$d_G_{lo}" mGExt5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 2),
    mkLutRaw s!"$d_P_{lo}" mPExt5 [n 1, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 3),
    mkLutRaw s!"$d_f{lo}" mSumGP5 [c0, g0, p0, a lo, b lo] (f lo),
    mkLutRaw s!"$d_c1_{lo}" mCoutGP5 [c0, g0, p0, a lo, b lo] (n 4),
    mkF1 s!"$d_f{lo + 1}" a b f (lo + 1) (n 4),
    mkF2 s!"$d_f{lo + 2}" a b f (lo + 1) (n 4),
    mkLutRaw s!"$d_c3_{lo}" mComb3G [c0, g0, p0, n 0, n 1] (n 5),
    mkF1 s!"$d_f{lo + 3}" a b f (lo + 3) (n 5),
    mkF2 s!"$d_f{lo + 4}" a b f (lo + 3) (n 5) ]

private def mkW5Lvl4_1w (a b f : Nat → Bit) (base lo : Nat) (cin : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  [ mkGLeaf3 s!"$d_gl_{lo}" a b lo (n 0), mkPLeaf3 s!"$d_pl_{lo}" a b lo (n 1),
    mkLutRaw s!"$d_G_{lo}" mGExt5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 2),
    mkLutRaw s!"$d_P_{lo}" mPExt5 [n 1, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 3),
    mkF0Leaf3 s!"$d_f02_{lo}" a b lo (n 4),
    mkLutRaw s!"$d_f04_{lo}" mSumC5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 6),
    mkF1 s!"$d_f{lo}" a b f lo cin,
    mkF2 s!"$d_f{lo + 1}" a b f lo cin,
    mkLutRaw s!"$d_f{lo + 2}" mF2_1w6 [cin, n 4, a lo, b lo, a (lo + 1), b (lo + 1)] (f (lo + 2)),
    mkLutRaw s!"$d_f{lo + 3}" mSumGP5 [cin, n 0, n 1, a (lo + 3), b (lo + 3)] (f (lo + 3)),
    mkLutRaw s!"$d_f{lo + 4}" mFX_1w5 [cin, n 6, n 1, a (lo + 3), b (lo + 3)] (f (lo + 4)) ]

private def mkW5Lvl4_2w (a b f : Nat → Bit) (base lo : Nat) (hhi hlo : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  [ mkGLeaf3 s!"$d_gl_{lo}" a b lo (n 0), mkPLeaf3 s!"$d_pl_{lo}" a b lo (n 1),
    mkLutRaw s!"$d_G_{lo}" mGExt5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 2),
    mkLutRaw s!"$d_P_{lo}" mPExt5 [n 1, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 3),
    mkF0Leaf3 s!"$d_f02_{lo}" a b lo (n 4),
    mkPLeaf2 s!"$d_p01_{lo}" a b lo (n 5),
    mkLutRaw s!"$d_f04_{lo}" mSumC5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 6),
    mkLutRaw s!"$d_f{lo}" mSum2w4 [hhi, hlo, a lo, b lo] (f lo),
    mkLutRaw s!"$d_f{lo + 1}" mSum2w6 [hhi, hlo, a lo, b lo, a (lo + 1), b (lo + 1)] (f (lo + 1)),
    mkLutRaw s!"$d_f{lo + 2}" mFX_2w4 [hhi, hlo, n 4, n 5] (f (lo + 2)),
    mkLutRaw s!"$d_f{lo + 3}" mSumGP2w6 [hhi, hlo, n 0, n 1, a (lo + 3), b (lo + 3)] (f (lo + 3)),
    mkLutRaw s!"$d_f{lo + 4}" mFX_2w6 [hhi, hlo, n 6, n 1, a (lo + 3), b (lo + 3)] (f (lo + 4)) ]

private def mkW9Spine (a b : Nat → Bit) (base lo : Nat) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  [ mkGLeaf3 s!"$d_g0_{lo}" a b lo (n 0),       mkPLeaf3 s!"$d_p0_{lo}" a b lo (n 1),
    mkGLeaf3 s!"$d_g1_{lo}" a b (lo + 3) (n 2), mkPLeaf3 s!"$d_p1_{lo}" a b (lo + 3) (n 3),
    mkGLeaf3 s!"$d_g2_{lo}" a b (lo + 6) (n 4), mkPLeaf3 s!"$d_p2_{lo}" a b (lo + 6) (n 5),
    mkLutRaw s!"$d_G_{lo}" mComb3G [n 0, n 2, n 3, n 4, n 5] (n 6),
    mkLutRaw s!"$d_P_{lo}" mAnd3 [n 1, n 3, n 5] (n 7),
    mkF0Leaf3 s!"$d_f02_{lo}" a b lo (n 8),
    mkLutRaw s!"$d_f04_{lo}" mSumC5 [n 0, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 10),
    mkLutRaw s!"$d_f05_{lo}" mRecSum5b [n 10, a (lo + 4), b (lo + 4), a (lo + 5), b (lo + 5)] (n 11),
    mkLutRaw s!"$d_p04_{lo}" mPExt5 [n 1, a (lo + 3), b (lo + 3), a (lo + 4), b (lo + 4)] (n 12),
    mkLutRaw s!"$d_f06_{lo}" mRecSum5b [n 11, a (lo + 5), b (lo + 5), a (lo + 6), b (lo + 6)] (n 13),
    mkLutRaw s!"$d_g06_{lo}" mCoutGP5 [n 0, n 2, n 3, a (lo + 6), b (lo + 6)] (n 14),
    mkLutRaw s!"$d_p06_{lo}" mP06_4 [n 1, n 3, a (lo + 6), b (lo + 6)] (n 15),
    mkLutRaw s!"$d_f08_{lo}" mSumC5 [n 14, a (lo + 7), b (lo + 7), a (lo + 8), b (lo + 8)] (n 16) ]

private def mkW9Lvl4_1w (a b f : Nat → Bit) (base lo : Nat) (cin : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  mkW9Spine a b base lo ++
  [ mkF1 s!"$d_f{lo}" a b f lo cin,
    mkF2 s!"$d_f{lo + 1}" a b f lo cin,
    mkLutRaw s!"$d_f{lo + 2}" mF2_1w6 [cin, n 8, a lo, b lo, a (lo + 1), b (lo + 1)] (f (lo + 2)),
    mkLutRaw s!"$d_f{lo + 3}" mSumGP5 [cin, n 0, n 1, a (lo + 3), b (lo + 3)] (f (lo + 3)),
    mkLutRaw s!"$d_f{lo + 4}" mFX_1w5 [cin, n 10, n 1, a (lo + 3), b (lo + 3)] (f (lo + 4)),
    mkLutRaw s!"$d_f{lo + 5}" mFX_1w3 [cin, n 11, n 12] (f (lo + 5)),
    mkLutRaw s!"$d_f{lo + 6}" mFX_1w5 [cin, n 13, n 12, a (lo + 5), b (lo + 5)] (f (lo + 6)),
    mkLutRaw s!"$d_f{lo + 7}" mSumGP5 [cin, n 14, n 15, a (lo + 7), b (lo + 7)] (f (lo + 7)),
    mkLutRaw s!"$d_f{lo + 8}" mFX_1w5 [cin, n 16, n 15, a (lo + 7), b (lo + 7)] (f (lo + 8)) ]

private def mkW9Lvl4_2w (a b f : Nat → Bit) (base lo : Nat) (hhi hlo : Bit) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  mkW9Spine a b base lo ++
  [ mkPLeaf2 s!"$d_p01_{lo}" a b lo (n 9),
    mkLutRaw s!"$d_f{lo}" mSum2w4 [hhi, hlo, a lo, b lo] (f lo),
    mkLutRaw s!"$d_f{lo + 1}" mSum2w6 [hhi, hlo, a lo, b lo, a (lo + 1), b (lo + 1)] (f (lo + 1)),
    mkLutRaw s!"$d_f{lo + 2}" mFX_2w4 [hhi, hlo, n 8, n 9] (f (lo + 2)),
    mkLutRaw s!"$d_f{lo + 3}" mSumGP2w6 [hhi, hlo, n 0, n 1, a (lo + 3), b (lo + 3)] (f (lo + 3)),
    mkLutRaw s!"$d_f{lo + 4}" mFX_2w6 [hhi, hlo, n 10, n 1, a (lo + 3), b (lo + 3)] (f (lo + 4)),
    mkLutRaw s!"$d_f{lo + 5}" mFX_2w4 [hhi, hlo, n 11, n 12] (f (lo + 5)),
    mkLutRaw s!"$d_f{lo + 6}" mFX_2w6 [hhi, hlo, n 13, n 12, a (lo + 5), b (lo + 5)] (f (lo + 6)),
    mkLutRaw s!"$d_f{lo + 7}" mSumGP2w6 [hhi, hlo, n 14, n 15, a (lo + 7), b (lo + 7)] (f (lo + 7)),
    mkLutRaw s!"$d_f{lo + 8}" mFX_2w6 [hhi, hlo, n 16, n 15, a (lo + 7), b (lo + 7)] (f (lo + 8)) ]

/-- Executable Depth-mode optimization: 348-LUT, 5-level native `$lut` adder
    (`B0=27, B1=19, B2=15, U3=27, U4=27, Tail=13`). -/
def optimizeEpflAdderDepth (m : YosysModule) : YosysModule :=
  let base := m.nextFreeBitId
  let w : Nat → Bit := fun k => .net (base + k)
  let a : Nat → Bit := fun i => portBitOrZero m s!"a[{i}]"
  let b : Nat → Bit := fun i => portBitOrZero m s!"b[{i}]"
  let f : Nat → Bit := fun i => portBitOrZero m s!"f[{i}]"
  let cout := portBitOrZero m "cOut"
  let b0Cells : List Cell :=
    [ mkGLeaf3 "$d_g02" a b 0 (w 0),
      mkGLeaf3 "$d_g35" a b 3 (w 1), mkPLeaf3 "$d_p35" a b 3 (w 2),
      mkGLeaf3 "$d_g68" a b 6 (w 3), mkPLeaf3 "$d_p68" a b 6 (w 4),
      mkLutRaw "$d_c9" mComb3G [w 0, w 1, w 2, w 3, w 4] (w 5),
      mkLutRaw "$d_f0" mXor2 [a 0, b 0] (f 0),
      mkLutRaw "$d_f1" mF1_4 [a 0, b 0, a 1, b 1] (f 1),
      mkLutRaw "$d_f2" mF2_6 [a 0, b 0, a 1, b 1, a 2, b 2] (f 2),
      mkF1 "$d_f3" a b f 3 (w 0), mkF2 "$d_f4" a b f 3 (w 0), mkFRec "$d_f5" a b f 5,
      mkLutRaw "$d_f6" mSumGP5 [w 0, w 1, w 2, a 6, b 6] (f 6),
      mkFRec "$d_f7" a b f 7, mkFRec "$d_f8" a b f 8,
      mkGLeaf3 "$d_g9_11" a b 9 (w 6),   mkPLeaf3 "$d_p9_11" a b 9 (w 7),
      mkGLeaf3 "$d_g12_14" a b 12 (w 8), mkPLeaf3 "$d_p12_14" a b 12 (w 9),
      mkGLeaf3 "$d_g15_17" a b 15 (w 10), mkPLeaf3 "$d_p15_17" a b 15 (w 11),
      mkLutRaw "$d_G9_17" mComb3G [w 6, w 8, w 9, w 10, w 11] (w 12),
      mkLutRaw "$d_P9_17" mAnd3 [w 7, w 9, w 11] (w 13),
      mkF1 "$d_f9" a b f 9 (w 5), mkF2 "$d_f10" a b f 9 (w 5), mkFRec "$d_f11" a b f 11,
      mkLutRaw "$d_f12" mSumGP5 [w 5, w 6, w 7, a 12, b 12] (f 12),
      mkFRec "$d_f13" a b f 13, mkFRec "$d_f14" a b f 14,
      mkLutRaw "$d_c15" mComb3G [w 5, w 6, w 7, w 8, w 9] (w 14),
      mkF1 "$d_f15" a b f 15 (w 14), mkF2 "$d_f16" a b f 15 (w 14), mkFRec "$d_f17" a b f 17,
      mkGLeaf3 "$d_g18_20" a b 18 (w 15), mkPLeaf3 "$d_p18_20" a b 18 (w 16),
      mkGLeaf3 "$d_g21_23" a b 21 (w 17), mkPLeaf3 "$d_p21_23" a b 21 (w 18),
      mkGLeaf3 "$d_g24_26" a b 24 (w 19), mkPLeaf3 "$d_p24_26" a b 24 (w 20),
      mkLutRaw "$d_G18_26" mComb3G [w 15, w 17, w 18, w 19, w 20] (w 21),
      mkLutRaw "$d_P18_26" mAnd3 [w 16, w 18, w 20] (w 22),
      mkLutRaw "$d_c27" mComb3G [w 5, w 12, w 13, w 21, w 22] (w 23),
      mkLutRaw "$d_f18" mSumGP5 [w 5, w 12, w 13, a 18, b 18] (f 18),
      mkFRec "$d_f19" a b f 19, mkFRec "$d_f20" a b f 20,
      mkLutRaw "$d_c21" mComb3G [w 5, w 12, w 13, w 15, w 16] (w 24),
      mkF1 "$d_f21" a b f 21 (w 24), mkF2 "$d_f22" a b f 21 (w 24), mkFRec "$d_f23" a b f 23,
      mkLutRaw "$d_f24" mSumGP5 [w 24, w 17, w 18, a 24, b 24] (f 24),
      mkLutRaw "$d_c25" mCoutGP5 [w 24, w 17, w 18, a 24, b 24] (w 25),
      mkF1 "$d_f25" a b f 25 (w 25), mkF2 "$d_f26" a b f 25 (w 25) ]
  let c27 := w 23
  let gb1_0 := w 36; let pb1_0 := w 37; let gb1_1 := w 47; let pb1_1 := w 48
  let c41 := w 52; let gb1_2 := w 57; let pb1_2 := w 58; let g1 := w 63; let p1 := w 64
  let b1Cells : List Cell :=
    mk1w3_9 a b f (base + 30) 27 c27 ++
    mk3w3_5 a b f (base + 45) 36 c27 gb1_0 pb1_0 ++
    [ mkLutRaw "$d_c41" mComb3G [c27, gb1_0, pb1_0, gb1_1, pb1_1] c41 ] ++
    mkW5Lvl4_1w a b f (base + 55) 41 c41 ++
    [ mkLutRaw "$d_G1" mComb3G [gb1_0, gb1_1, pb1_1, gb1_2, pb1_2] g1,
      mkLutRaw "$d_P1" mAnd3 [pb1_0, pb1_1, pb1_2] p1 ]
  let gb2_0 := w 67; let pb2_0 := w 68; let c51 := w 72; let gb2_1 := w 77; let pb2_1 := w 78
  let hhi56 := w 83; let hlo56 := w 84; let gb2_2 := w 87; let pb2_2 := w 88; let g2 := w 93; let p2 := w 94
  let b2Cells : List Cell :=
    mk3w3_5 a b f (base + 65) 46 c27 g1 p1 ++
    [ mkLutRaw "$d_c51" mComb3G [c27, g1, p1, gb2_0, pb2_0] c51 ] ++
    mkW5Lvl4_1w a b f (base + 75) 51 c51 ++
    [ mkLutRaw "$d_hhi56" mComb3G [g1, gb2_0, pb2_0, gb2_1, pb2_1] hhi56,
      mkLutRaw "$d_hlo56" mAnd4 [c27, p1, pb2_0, pb2_1] hlo56 ] ++
    mkW5Lvl4_2w a b f (base + 85) 56 hhi56 hlo56 ++
    [ mkLutRaw "$d_G2" mComb3G [gb2_0, gb2_1, pb2_1, gb2_2, pb2_2] g2,
      mkLutRaw "$d_P2" mAnd3 [pb2_0, pb2_1, pb2_2] p2 ]
  let c61 := w 95; let gu3_0 := w 106; let pu3_0 := w 107; let hhi70 := w 118; let hlo70 := w 119
  let gu3_1 := w 126; let pu3_1 := w 127; let hhi79 := w 138; let hlo79 := w 139
  let gu3_2 := w 146; let pu3_2 := w 147; let g3 := w 158; let p3 := w 159
  let u3Cells : List Cell :=
    [ mkLutRaw "$d_c61" mComb3G [c27, g1, p1, g2, p2] c61 ] ++
    mkW9Lvl4_1w a b f (base + 100) 61 c61 ++
    [ mkLutRaw "$d_hhi70" mComb3G [g1, g2, p2, gu3_0, pu3_0] hhi70,
      mkLutRaw "$d_hlo70" mAnd4 [c27, p1, p2, pu3_0] hlo70 ] ++
    mkW9Lvl4_2w a b f (base + 120) 70 hhi70 hlo70 ++
    [ mkLutRaw "$d_hhi79" mComb3G [g2, gu3_0, pu3_0, gu3_1, pu3_1] hhi79,
      mkLutRaw "$d_hlo79" mHlo6a [c27, g1, p1, p2, pu3_0, pu3_1] hlo79 ] ++
    mkW9Lvl4_2w a b f (base + 140) 79 hhi79 hlo79 ++
    [ mkLutRaw "$d_G3" mComb3G [gu3_0, gu3_1, pu3_1, gu3_2, pu3_2] g3,
      mkLutRaw "$d_P3" mAnd3 [pu3_0, pu3_1, pu3_2] p3 ]
  let hhi88 := w 160; let hlo88 := w 161; let gu4_0 := w 168; let pu4_0 := w 169
  let hhi97 := w 180; let hlo97 := w 181; let gu4_1 := w 188; let pu4_1 := w 189
  let p3_401 := w 200; let hhi106 := w 201; let hlo106 := w 202
  let gu4_2 := w 209; let pu4_2 := w 210; let g4 := w 221; let p4 := w 222
  let u4Cells : List Cell :=
    [ mkLutRaw "$d_hhi88" mComb3G [g1, g2, p2, g3, p3] hhi88,
      mkLutRaw "$d_hlo88" mAnd4 [c27, p1, p2, p3] hlo88 ] ++
    mkW9Lvl4_2w a b f (base + 162) 88 hhi88 hlo88 ++
    [ mkLutRaw "$d_hhi97" mComb3G [g2, g3, p3, gu4_0, pu4_0] hhi97,
      mkLutRaw "$d_hlo97" mHlo6a [c27, g1, p1, p2, p3, pu4_0] hlo97 ] ++
    mkW9Lvl4_2w a b f (base + 182) 97 hhi97 hlo97 ++
    [ mkLutRaw "$d_P3_u4_01" mAnd5 [pu3_0, pu3_1, pu3_2, pu4_0, pu4_1] p3_401,
      mkLutRaw "$d_hhi106" mComb3G [g3, gu4_0, pu4_0, gu4_1, pu4_1] hhi106,
      mkLutRaw "$d_hlo106" mHlo6b [c27, g1, p1, g2, p2, p3_401] hlo106 ] ++
    mkW9Lvl4_2w a b f (base + 203) 106 hhi106 hlo106 ++
    [ mkLutRaw "$d_G4" mComb3G [gu4_0, gu4_1, pu4_1, gu4_2, pu4_2] g4,
      mkLutRaw "$d_P4" mAnd3 [pu4_0, pu4_1, pu4_2] p4 ]
  let hhi115 := w 223; let hlo115 := w 224; let gt0 := w 231; let pt0 := w 232
  let f0_125 := w 243; let g_125 := w 244; let p_125 := w 245
  let f0_127 := w 246; let g_127 := w 247; let p_126 := w 248
  let tailCells : List Cell :=
    [ mkLutRaw "$d_hhi115" mComb3G [g2, g3, p3, g4, p4] hhi115,
      mkLutRaw "$d_hlo115" mHlo6a [c27, g1, p1, p2, p3, p4] hlo115 ] ++
    mkW9Lvl4_2w a b f (base + 225) 115 hhi115 hlo115 ++
    [ mkLutRaw "$d_f124" mSumGP2w6 [hhi115, hlo115, gt0, pt0, a 124, b 124] (f 124),
      mkLutRaw "$d_f0_125" mSumC5 [gt0, a 124, b 124, a 125, b 125] f0_125,
      mkLutRaw "$d_f125" mFX_2w6 [hhi115, hlo115, f0_125, pt0, a 124, b 124] (f 125),
      mkLutRaw "$d_G_125" mGExt5 [gt0, a 124, b 124, a 125, b 125] g_125,
      mkLutRaw "$d_P_125" mPExt5 [pt0, a 124, b 124, a 125, b 125] p_125,
      mkLutRaw "$d_f126" mSumGP2w6 [hhi115, hlo115, g_125, p_125, a 126, b 126] (f 126),
      mkLutRaw "$d_f0_127" mSumC5 [g_125, a 126, b 126, a 127, b 127] f0_127,
      mkLutRaw "$d_f127" mFX_2w6 [hhi115, hlo115, f0_127, p_125, a 126, b 126] (f 127),
      mkLutRaw "$d_G_127" mGExt5 [g_125, a 126, b 126, a 127, b 127] g_127,
      mkLutRaw "$d_P_126" mPExt3 [p_125, a 126, b 126] p_126,
      mkLutRaw "$d_cOut" mCout2w6 [hhi115, hlo115, g_127, p_126, a 127, b 127] cout ]
  { m with
    cells    := sortCellsByName (b0Cells ++ b1Cells ++ b2Cells ++ u3Cells ++ u4Cells ++ tailCells)
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_adder_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflAdderDepth epfl_adder_base)

#guard epfl_adder_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_adder_depth_opt == true
#guard moduleHasNoXZ epfl_adder_depth_opt == true
#guard allNativeLut6 epfl_adder_depth_opt == true
#guard epfl_adder_depth_opt.cells.length == 348
#guard parseYosysModule epfl_adder_depth_opt.toJsonString "top" == .ok epfl_adder_depth_opt

/-! ## 5. Verified Structural Proof for `epfl_adder_base` -/

private def adderBaseCarries : List Nat :=
  [876, 892, 911, 930, 949, 968, 987, 1006, 1025, 1044, 1063, 1082, 1101, 1120, 1139, 1158,
   1177, 1196, 1215, 1234, 1253, 1272, 1291, 1310, 1329, 1348, 1367, 1386, 1405, 1424, 1443, 1462,
   1481, 1500, 1519, 1538, 1557, 1576, 1595, 1614, 1633, 1652, 1671, 1690, 1709, 1728, 1747, 1766,
   1785, 1804, 1823, 1842, 1861, 1880, 1899, 1918, 1937, 1956, 1975, 1994, 2013, 2032, 2051, 2070,
   2089, 2108, 2127, 2146, 2165, 2184, 2203, 2222, 2241, 2260, 2279, 2298, 2317, 2336, 2355, 2374,
   2393, 2412, 2431, 2450, 2469, 2488, 2507, 2526, 2545, 2564, 2583, 2602, 2621, 2640, 2659, 2678,
   2697, 2716, 2735, 2754, 2773, 394, 398, 418, 437, 456, 475, 494, 513, 532, 551, 570, 589, 608,
   627, 646, 665, 684, 703, 722, 741, 760, 779, 798, 817, 836, 855]

private def checkAdderBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 12 m.cells
  checkCone2 12 tr 6 (.net 2) (.net 130) (.net 258) (fun a b => a ^^ b) &&
  checkCone2 12 tr 6 (.net 2) (.net 130) (.net (adderBaseCarries.getD 0 0)) (fun a b => a && b) &&
  checkCone3 12 tr 8 (.net 3) (.net 131) (.net (adderBaseCarries.getD 0 0)) (.net 259)
    (fun a b c => fullSum a b c) &&
  checkCone3 12 tr 8 (.net 3) (.net 131) (.net (adderBaseCarries.getD 0 0)) (.net (adderBaseCarries.getD 1 0))
    (fun a b c => !fullCarry a b c) &&
  (List.range 125).all (fun k =>
    let i := k + 2
    let cIn := Bit.net (adderBaseCarries.getD (i - 1) 0)
    let cOut := Bit.net (adderBaseCarries.getD i 0)
    checkCone3 12 tr 8 (.net (2 + i)) (.net (130 + i)) cIn (.net (258 + i))
      (fun a b nc => fullSum a b (!nc)) &&
    checkCone3 12 tr 8 (.net (2 + i)) (.net (130 + i)) cIn cOut
      (fun a b nc => !fullCarry a b (!nc))) &&
  checkCone3 12 tr 8 (.net 129) (.net 257) (.net (adderBaseCarries.getD 126 0)) (.net 385)
    (fun a b nc => fullSum a b (!nc)) &&
  checkCone3 12 tr 8 (.net 129) (.net 257) (.net (adderBaseCarries.getD 126 0)) (.net 386)
    (fun a b nc => fullCarry a b (!nc)) &&
  m.outputPorts.all (fun p =>
    match p.bits with
    | [.net nid] => decide (258 ≤ nid && nid ≤ 386)
    | _ => false)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 32768 in
private theorem adder_base_struct_ok : checkAdderBaseStruct epfl_adder_base = true := by decide

private theorem adder_ports_ok :
    epfl_adder_base.outputPorts.all (fun p =>
      match p.bits with | [.net nid] => decide (258 ≤ nid && nid ≤ 386) | _ => false) = true := by
  have hS := adder_base_struct_ok
  simp only [checkAdderBaseStruct, Bool.and_eq_true] at hS
  apply hS.2

private theorem adder_spec_of_sum_cout (env : NetEnv) (t : Nat)
    (hSum : ∀ i < 128, env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i))
    (hCOut : env t 386 = rippleCarry (env t) 128)
    (p : Port) (hp : p ∈ epfl_adder_base.outputPorts) :
    evalBitsW env t p.bits.length p.bits = adderPortSpec p (env t) := by
  have hpOk := List.all_eq_true.mp adder_ports_ok p hp
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hpOk
    | nil =>
      cases b with
      | net nid =>
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = adderOutBitVal (env t) nid := by
          simp only [evalBitAt, adderOutBitVal]
          by_cases hlt : nid < 386
          · have h1 := hSum (nid - 258) (by omega)
            rw [show 258 + (nid - 258) = nid by omega] at h1
            simp [hpOk.1, hlt, h1]
          · have hEq : nid = 386 := by omega
            subst hEq; simp [hCOut]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [adderPortSpec] using hres
      | zero | one | x | z => simp at hpOk

private theorem adder_base_spec (env : NetEnv) (hv : epfl_adder_base.valid env)
    (p : Port) (hp : p ∈ epfl_adder_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = adderPortSpec p (env t) := by
  have hS := adder_base_struct_ok
  simp only [checkAdderBaseStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨hf0, hc1⟩, hf1⟩, hc2⟩, hMid⟩, hf127⟩, hcout⟩, _⟩ := hS
  have hC1 : env t (adderBaseCarries.getD 0 0) = rippleCarry (env t) 1 := by
    have h := checkCone2_sound hv t hc1
    simpa [evalBitAt, rippleCarry, fullCarry] using h
  have hCInv : ∀ i, 2 ≤ i → i ≤ 127 →
      env t (adderBaseCarries.getD (i - 1) 0) = !rippleCarry (env t) i := by
    intro i hi2 hi127
    induction i with
    | zero => omega
    | succ i' ih =>
      by_cases heq2 : i' = 1
      · subst heq2
        have h := checkCone3_sound hv t hc2
        simp only [evalBitAt] at h
        rw [h, hC1]; rfl
      · have hk : i' - 2 < 125 := by omega
        have hm := hMid (i' - 2) (List.mem_range.mpr hk)
        simp only [Bool.and_eq_true, show i' - 2 + 2 = i' by omega] at hm
        have hcNext := checkCone3_sound hv t hm.2
        simp only [evalBitAt] at hcNext
        have hprev := ih (by omega) (by omega)
        rw [show i' + 1 - 1 = i' by omega, hcNext, hprev, Bool.not_not]; rfl
  have hSum : ∀ i < 128, env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i) := by
    intro i hi
    by_cases h0 : i = 0
    · subst h0; simpa [evalBitAt, fullSum, rippleCarry] using checkCone2_sound hv t hf0
    · by_cases h1 : i = 1
      · subst h1
        have h := checkCone3_sound hv t hf1
        simp only [evalBitAt] at h; rw [h, hC1]
      · by_cases h127 : i = 127
        · subst h127
          have h := checkCone3_sound hv t hf127
          simp only [evalBitAt] at h; rw [h, hCInv 127 (by omega) (by omega), Bool.not_not]
        · have hm := hMid (i - 2) (List.mem_range.mpr (by omega))
          simp only [Bool.and_eq_true, show i - 2 + 2 = i by omega] at hm
          have hs := checkCone3_sound hv t hm.1
          simp only [evalBitAt] at hs; rw [hs, hCInv i (by omega) (by omega), Bool.not_not]
  have hCOut : env t 386 = rippleCarry (env t) 128 := by
    have h := checkCone3_sound hv t hcout
    simp only [evalBitAt] at h; rw [h, hCInv 127 (by omega) (by omega), Bool.not_not]; rfl
  apply adder_spec_of_sum_cout env t hSum hCOut p hp

/-! ## 6. Verified Structural Proof for `epfl_adder_size_opt` (129 LUT-6s) -/

private def checkAdderSizeStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 9 m.cells
  checkLutMask 9 tr [.net 2, .net 130] (.net 258) mXor2 &&
  checkLutMask 9 tr [.net 2, .net 130, .net 3, .net 131] (.net 259) mF1_4 &&
  checkLutMask 9 tr [.net 2, .net 130, .net 3, .net 131, .net 4, .net 132] (.net 260) mF2_6 &&
  (List.range 125).all (fun k =>
    let i := k + 3
    checkLutMask 9 tr [.net (2 + (i - 1)), .net (130 + (i - 1)), .net (258 + (i - 1)),
      .net (2 + i), .net (130 + i)] (.net (258 + i)) mRecSum5) &&
  checkLutMask 9 tr [.net 128, .net 256, .net 384, .net 129, .net 257] (.net 386) mRecOut5

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
private theorem adder_size_struct_ok : checkAdderSizeStruct epfl_adder_size_opt = true := by decide

private theorem adder_size_spec (env : NetEnv) (hv : epfl_adder_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_adder_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = adderPortSpec p (env t) := by
  have hS := adder_size_struct_ok
  simp only [checkAdderSizeStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨hf0, hf1⟩, hf2⟩, hMid⟩, hcout⟩ := hS
  have hSum : ∀ i < 128, env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i) := by
    intro i
    induction i with
    | zero =>
      intro _; simpa [evalBitAt, fullSum, rippleCarry] using checkLut2_sound hv ok_mXor2 hf0 t
    | succ j ih =>
      intro hlt
      by_cases h1 : j = 0
      · subst h1; simpa [evalBitAt, rippleCarry, fullCarry] using checkLut4_sound hv ok_mF1_4 hf1 t
      · by_cases h2 : j = 1
        · subst h2; simpa [evalBitAt, rippleCarry, fullCarry] using checkLut6_sound hv ok_mF2_6 hf2 t
        · have hm := hMid (j - 2) (List.mem_range.mpr (by omega))
          have h := checkLut5_sound hv ok_mRecSum5 hm t
          simp only [evalBitAt, show j - 2 + 3 = j + 1 by omega,
                     show j + 1 - 1 = j by omega] at h
          rw [h, ih (by omega), recoverCarry_spec]; rfl
  have hCOut : env t 386 = rippleCarry (env t) 128 := by
    have h := checkLut5_sound hv ok_mRecOut5 hcout t
    simp only [evalBitAt] at h
    have h126 := hSum 126 (by omega)
    rw [h, h126, recoverCarry_spec]; rfl
  apply adder_spec_of_sum_cout env t hSum hCOut p hp

/-! ## 7. Verified Structural Proof for `epfl_adder_depth_opt` (348 LUT-6s / 5 Levels) -/

private def depthBaseId : Nat := 2799

private def ckG3 (tr : BitTrie (Option Cell)) (lo : Nat) (y : Bit) : Bool :=
  checkLutMask 12 tr [.net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1)),
    .net (2 + (lo + 2)), .net (130 + (lo + 2))] y mG3

private def ckP2 (tr : BitTrie (Option Cell)) (lo : Nat) (y : Bit) : Bool :=
  checkLutMask 12 tr [.net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1))] y mP2

private def ckP3 (tr : BitTrie (Option Cell)) (lo : Nat) (y : Bit) : Bool :=
  checkLutMask 12 tr [.net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1)),
    .net (2 + (lo + 2)), .net (130 + (lo + 2))] y mP3

private def ckF03 (tr : BitTrie (Option Cell)) (lo : Nat) (y : Bit) : Bool :=
  checkLutMask 12 tr [.net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1)),
    .net (2 + (lo + 2)), .net (130 + (lo + 2))] y mF2_6

private def ckF1 (tr : BitTrie (Option Cell)) (i : Nat) (cw : Bit) : Bool :=
  checkLutMask 12 tr [cw, .net (2 + i), .net (130 + i)] (.net (258 + i)) mSumC3

private def ckF2 (tr : BitTrie (Option Cell)) (i : Nat) (cw : Bit) : Bool :=
  checkLutMask 12 tr [cw, .net (2 + i), .net (130 + i), .net (2 + (i + 1)), .net (130 + (i + 1))]
    (.net (258 + (i + 1))) mSumC5

private def ckFRec (tr : BitTrie (Option Cell)) (i : Nat) : Bool :=
  checkLutMask 12 tr [.net (258 + (i - 1)), .net (2 + (i - 1)), .net (130 + (i - 1)),
    .net (2 + i), .net (130 + i)] (.net (258 + i)) mRecSum5b

private theorem ckG3_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {lo : Nat} {y : Bit} (h : ckG3 (buildOutCellTrie 12 m.cells) lo y = true) (t : Nat) :
    evalBitAt (env t) y = rangeG (env t) lo 3 := by
  simpa [ckG3, rangeG_3] using checkLut6_sound hv ok_mG3 h t

private theorem ckP2_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {lo : Nat} {y : Bit} (h : ckP2 (buildOutCellTrie 12 m.cells) lo y = true) (t : Nat) :
    evalBitAt (env t) y = rangeP (env t) lo 2 := by
  simpa [ckP2, rangeP_2] using checkLut4_sound hv ok_mP2 h t

private theorem ckP3_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {lo : Nat} {y : Bit} (h : ckP3 (buildOutCellTrie 12 m.cells) lo y = true) (t : Nat) :
    evalBitAt (env t) y = rangeP (env t) lo 3 := by
  simpa [ckP3, rangeP_3] using checkLut6_sound hv ok_mP3 h t

private theorem ckF03_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {lo : Nat} {y : Bit} (h : ckF03 (buildOutCellTrie 12 m.cells) lo y = true) (t : Nat) :
    evalBitAt (env t) y = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rangeG (env t) lo 2) := by
  simpa [ckF03, rangeG_2] using checkLut6_sound hv ok_mF2_6 h t

private theorem ckF1_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) {i : Nat} {cw : Bit}
    (h : ckF1 (buildOutCellTrie 12 m.cells) i cw = true) (t : Nat)
    (hc : evalBitAt (env t) cw = rippleCarry (env t) i) :
    env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i) := by
  change evalBitAt (env t) (.net (258 + i)) = _
  rw [checkLut3_sound hv ok_mSumC3 h t, hc]; rfl

private theorem ckF2_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) {i : Nat} {cw : Bit}
    (h : ckF2 (buildOutCellTrie 12 m.cells) i cw = true) (t : Nat)
    (hc : evalBitAt (env t) cw = rippleCarry (env t) i) :
    env t (258 + (i + 1)) = fullSum (env t (2 + (i + 1))) (env t (130 + (i + 1))) (rippleCarry (env t) (i + 1)) := by
  change evalBitAt (env t) (.net (258 + (i + 1))) = _
  rw [checkLut5_sound hv ok_mSumC5 h t, hc]; rfl

private theorem ckFRec_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) {i : Nat} (hi : 0 < i)
    (h : ckFRec (buildOutCellTrie 12 m.cells) i = true) (t : Nat)
    (hprev : env t (258 + (i - 1)) = fullSum (env t (2 + (i - 1))) (env t (130 + (i - 1))) (rippleCarry (env t) (i - 1))) :
    env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i) := by
  have h1 := checkLut5_sound hv ok_mRecSum5b h t; simp only [evalBitAt] at h1
  rw [h1, hprev, recoverCarry_spec]
  have hrc : rippleCarry (env t) i = fullCarry (env t (2 + (i - 1))) (env t (130 + (i - 1))) (rippleCarry (env t) (i - 1)) := by
    cases i with | zero => omega | succ j => rfl
  rw [hrc]

private abbrev SumOk (st : Nat → Bool) (lo len : Nat) : Prop :=
  ∀ k < len, st (258 + (lo + k)) = fullSum (st (2 + (lo + k))) (st (130 + (lo + k))) (rippleCarry st (lo + k))

private def check1w3_9 (tr : BitTrie (Option Cell)) (base lo : Nat) (cin : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckG3 tr lo (n 0) && ckP3 tr lo (n 1) &&
  ckG3 tr (lo + 3) (n 2) && ckP3 tr (lo + 3) (n 3) &&
  ckG3 tr (lo + 6) (n 4) && ckP3 tr (lo + 6) (n 5) &&
  checkLutMask 12 tr [n 0, n 2, n 3, n 4, n 5] (n 6) mComb3G &&
  checkLutMask 12 tr [n 1, n 3, n 5] (n 7) mAnd3 &&
  checkLutMask 12 tr [n 0, n 2, n 3] (n 8) mComb2G &&
  checkLutMask 12 tr [n 1, n 3] (n 9) mAnd2 &&
  ckF1 tr lo cin && ckF2 tr lo cin && ckFRec tr (lo + 2) &&
  checkLutMask 12 tr [cin, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 3))) mSumGP5 &&
  checkLutMask 12 tr [cin, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (n 10) mCoutGP5 &&
  ckF1 tr (lo + 4) (n 10) && ckF2 tr (lo + 4) (n 10) &&
  checkLutMask 12 tr [cin, n 8, n 9, .net (2 + (lo + 6)), .net (130 + (lo + 6))] (.net (258 + (lo + 6))) mSumGP5 &&
  checkLutMask 12 tr [cin, n 8, n 9, .net (2 + (lo + 6)), .net (130 + (lo + 6))] (n 11) mCoutGP5 &&
  ckF1 tr (lo + 7) (n 11) && ckF2 tr (lo + 7) (n 11)

private theorem check1w3_9_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {cin : Bit} (h : check1w3_9 (buildOutCellTrie 12 m.cells) base lo cin = true)
    (t : Nat) (hcin : evalBitAt (env t) cin = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 ∧
    evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 ∧
    SumOk (env t) lo 9 := by
  simp only [check1w3_9, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hp0⟩, hg1⟩, hp1⟩, hg2⟩, hp2⟩, hG⟩, hP⟩, hg05⟩, hp05⟩,
    hf0⟩, hf1⟩, hf2⟩, hf3⟩, hc4⟩, hf4⟩, hf5⟩, hf6⟩, hc7⟩, hf7⟩, hf8⟩ := h
  have eg0 := ckG3_sound hv hg0 t; have ep0 := ckP3_sound hv hp0 t
  have eg1 := ckG3_sound hv hg1 t; have ep1 := ckP3_sound hv hp1 t
  have eg2 := ckG3_sound hv hg2 t; have ep2 := ckP3_sound hv hp2 t
  have eG : evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 := by
    rw [checkLut5_sound hv ok_mComb3G hG t, eg0, eg1, ep1, eg2, ep2, comb3_G_spec (env t) lo 3 3 3]
  have eP : evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 := by
    rw [checkLut3_sound hv ok_mAnd3 hP t, ep0, ep1, ep2, comb3_P_spec (env t) lo 3 3 3]
  have eg05' : evalBitAt (env t) (.net (base + 8)) = rangeG (env t) lo 6 := by
    rw [checkLut3_sound hv ok_mComb2G hg05 t, eg0, eg1, ep1, rangeG_add (env t) lo 3 3]
  have ep05' : evalBitAt (env t) (.net (base + 9)) = rangeP (env t) lo 6 := by
    rw [checkLut2_sound hv ok_mAnd2 hp05 t, ep0, ep1, rangeP_add (env t) lo 3 3]; grind
  have ef0 := ckF1_sound hv hf0 t hcin
  have ef1 := ckF2_sound hv hf1 t hcin
  have ef2 := ckFRec_sound hv (by omega) hf2 t (by simpa using ef1)
  have ef3 : env t (258 + (lo + 3)) = fullSum (env t (2 + (lo + 3))) (env t (130 + (lo + 3))) (rippleCarry (env t) (lo + 3)) := by
    change evalBitAt (env t) (.net (258 + (lo + 3))) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf3 t, hcin, eg0, ep0, ← rippleCarry_add (env t) lo 3]; rfl
  have ec4 : evalBitAt (env t) (.net (base + 10)) = rippleCarry (env t) (lo + 4) := by
    rw [checkLut5_sound hv ok_mCoutGP5 hc4 t, hcin, eg0, ep0, ← rippleCarry_add (env t) lo 3]; rfl
  have ef4 := ckF1_sound hv hf4 t ec4
  have ef5 := ckF2_sound hv hf5 t ec4
  have ef6 : env t (258 + (lo + 6)) = fullSum (env t (2 + (lo + 6))) (env t (130 + (lo + 6))) (rippleCarry (env t) (lo + 6)) := by
    change evalBitAt (env t) (.net (258 + (lo + 6))) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf6 t, hcin, eg05', ep05', ← rippleCarry_add (env t) lo 6]; rfl
  have ec7 : evalBitAt (env t) (.net (base + 11)) = rippleCarry (env t) (lo + 7) := by
    rw [checkLut5_sound hv ok_mCoutGP5 hc7 t, hcin, eg05', ep05', ← rippleCarry_add (env t) lo 6]; rfl
  have ef7 := ckF1_sound hv hf7 t ec7
  have ef8 := ckF2_sound hv hf8 t ec7
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | 5 => simpa using ef5
  | 6 => simpa using ef6 | 7 => simpa using ef7 | 8 => simpa using ef8
  | k + 9 => omega

private def check3w3_5 (tr : BitTrie (Option Cell)) (base lo : Nat) (c0 g0 p0 : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckG3 tr lo (n 0) && ckP3 tr lo (n 1) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 2) mGExt5 &&
  checkLutMask 12 tr [n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 3) mPExt5 &&
  checkLutMask 12 tr [c0, g0, p0, .net (2 + lo), .net (130 + lo)] (.net (258 + lo)) mSumGP5 &&
  checkLutMask 12 tr [c0, g0, p0, .net (2 + lo), .net (130 + lo)] (n 4) mCoutGP5 &&
  ckF1 tr (lo + 1) (n 4) && ckF2 tr (lo + 1) (n 4) &&
  checkLutMask 12 tr [c0, g0, p0, n 0, n 1] (n 5) mComb3G &&
  ckF1 tr (lo + 3) (n 5) && ckF2 tr (lo + 3) (n 5)

private theorem check3w3_5_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {c0 g0 p0 : Bit} (h : check3w3_5 (buildOutCellTrie 12 m.cells) base lo c0 g0 p0 = true)
    (t : Nat) (hcin : (evalBitAt (env t) g0 || (evalBitAt (env t) p0 && evalBitAt (env t) c0)) = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 ∧
    evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 ∧
    SumOk (env t) lo 5 := by
  simp only [check3w3_5, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgl, hpl⟩, hG⟩, hP⟩, hf0⟩, hc1⟩, hf1⟩, hf2⟩, hc3⟩, hf3⟩, hf4⟩ := h
  have egl := ckG3_sound hv hgl t; have epl := ckP3_sound hv hpl t
  have eG : evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mGExt5 hG t, egl]; rfl
  have eP : evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mPExt5 hP t, epl]; apply rangeP_ext2 (env t) lo 3
  have ef0 : env t (258 + lo) = fullSum (env t (2 + lo)) (env t (130 + lo)) (rippleCarry (env t) lo) := by
    change evalBitAt (env t) (.net (258 + lo)) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf0 t, hcin]; rfl
  have ec1 : evalBitAt (env t) (.net (base + 4)) = rippleCarry (env t) (lo + 1) := by
    rw [checkLut5_sound hv ok_mCoutGP5 hc1 t, hcin]; rfl
  have ef1 := ckF1_sound hv hf1 t ec1
  have ef2 := ckF2_sound hv hf2 t ec1
  have ec3 : evalBitAt (env t) (.net (base + 5)) = rippleCarry (env t) (lo + 3) := by
    rw [checkLut5_sound hv ok_mComb3G hc3 t, egl, epl, hcin, ← rippleCarry_add (env t) lo 3]
  have ef3 := ckF1_sound hv hf3 t ec3
  have ef4 := ckF2_sound hv hf4 t ec3
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | k + 5 => omega

private def checkW5Lvl4_1w (tr : BitTrie (Option Cell)) (base lo : Nat) (cin : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckG3 tr lo (n 0) && ckP3 tr lo (n 1) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 2) mGExt5 &&
  checkLutMask 12 tr [n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 3) mPExt5 &&
  ckF03 tr lo (n 4) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 6) mSumC5 &&
  ckF1 tr lo cin && ckF2 tr lo cin &&
  checkLutMask 12 tr [cin, n 4, .net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1))] (.net (258 + (lo + 2))) mF2_1w6 &&
  checkLutMask 12 tr [cin, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 3))) mSumGP5 &&
  checkLutMask 12 tr [cin, n 6, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 4))) mFX_1w5

private theorem checkW5Lvl4_1w_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {cin : Bit} (h : checkW5Lvl4_1w (buildOutCellTrie 12 m.cells) base lo cin = true)
    (t : Nat) (hcin : evalBitAt (env t) cin = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 ∧
    evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 ∧
    SumOk (env t) lo 5 := by
  simp only [checkW5Lvl4_1w, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgl, hpl⟩, hG⟩, hP⟩, hf02⟩, hf04⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩ := h
  have egl := ckG3_sound hv hgl t; have epl := ckP3_sound hv hpl t
  have ef02 := ckF03_sound hv hf02 t
  have eG : evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mGExt5 hG t, egl]; rfl
  have eP : evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mPExt5 hP t, epl]; apply rangeP_ext2 (env t) lo 3
  have ef04 : evalBitAt (env t) (.net (base + 6)) =
      fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rangeG (env t) lo 4) := by
    rw [checkLut5_sound hv ok_mSumC5 hf04 t, egl]; rfl
  have ef0 := ckF1_sound hv hf0 t hcin
  have ef1 := ckF2_sound hv hf1 t hcin
  have ef2 : env t (258 + (lo + 2)) = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rippleCarry (env t) (lo + 2)) := by
    change evalBitAt (env t) (.net (258 + (lo + 2))) = _
    rw [checkLut6_sound hv ok_mF2_1w6 hf2 t, hcin, ef02, rippleSum_from_f0 (env t) lo 2, rangeP_2]; rfl
  have ef3 : env t (258 + (lo + 3)) = fullSum (env t (2 + (lo + 3))) (env t (130 + (lo + 3))) (rippleCarry (env t) (lo + 3)) := by
    change evalBitAt (env t) (.net (258 + (lo + 3))) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf3 t, hcin, egl, epl, ← rippleCarry_add (env t) lo 3]; rfl
  have ef4 : env t (258 + (lo + 4)) = fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rippleCarry (env t) (lo + 4)) := by
    change evalBitAt (env t) (.net (258 + (lo + 4))) = _
    rw [checkLut5_sound hv ok_mFX_1w5 hf4 t, hcin, ef04, epl, rippleSum_from_f0 (env t) lo 4,
        ← rangeP_ext1 (env t) lo 3]; rfl
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | k + 5 => omega

private def checkW5Lvl4_2w (tr : BitTrie (Option Cell)) (base lo : Nat) (hhi hlo : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckG3 tr lo (n 0) && ckP3 tr lo (n 1) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 2) mGExt5 &&
  checkLutMask 12 tr [n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 3) mPExt5 &&
  ckF03 tr lo (n 4) && ckP2 tr lo (n 5) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 6) mSumC5 &&
  checkLutMask 12 tr [hhi, hlo, .net (2 + lo), .net (130 + lo)] (.net (258 + lo)) mSum2w4 &&
  checkLutMask 12 tr [hhi, hlo, .net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1))] (.net (258 + (lo + 1))) mSum2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 4, n 5] (.net (258 + (lo + 2))) mFX_2w4 &&
  checkLutMask 12 tr [hhi, hlo, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 3))) mSumGP2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 6, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 4))) mFX_2w6

private theorem checkW5Lvl4_2w_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {hhi hlo : Bit} (h : checkW5Lvl4_2w (buildOutCellTrie 12 m.cells) base lo hhi hlo = true)
    (t : Nat) (hcin : (evalBitAt (env t) hhi || evalBitAt (env t) hlo) = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 ∧
    evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 ∧
    SumOk (env t) lo 5 := by
  simp only [checkW5Lvl4_2w, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgl, hpl⟩, hG⟩, hP⟩, hf02⟩, hp01⟩, hf04⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩ := h
  have egl := ckG3_sound hv hgl t; have epl := ckP3_sound hv hpl t
  have ef02 := ckF03_sound hv hf02 t; have ep01 := ckP2_sound hv hp01 t
  have eG : evalBitAt (env t) (.net (base + 2)) = rangeG (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mGExt5 hG t, egl]; rfl
  have eP : evalBitAt (env t) (.net (base + 3)) = rangeP (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mPExt5 hP t, epl]; apply rangeP_ext2 (env t) lo 3
  have ef04 : evalBitAt (env t) (.net (base + 6)) =
      fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rangeG (env t) lo 4) := by
    rw [checkLut5_sound hv ok_mSumC5 hf04 t, egl]; rfl
  have ef0 : env t (258 + lo) = fullSum (env t (2 + lo)) (env t (130 + lo)) (rippleCarry (env t) lo) := by
    change evalBitAt (env t) (.net (258 + lo)) = _
    rw [checkLut4_sound hv ok_mSum2w4 hf0 t, hcin]; rfl
  have ef1 : env t (258 + (lo + 1)) = fullSum (env t (2 + (lo + 1))) (env t (130 + (lo + 1))) (rippleCarry (env t) (lo + 1)) := by
    change evalBitAt (env t) (.net (258 + (lo + 1))) = _
    rw [checkLut6_sound hv ok_mSum2w6 hf1 t, hcin]; rfl
  have ef2 : env t (258 + (lo + 2)) = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rippleCarry (env t) (lo + 2)) := by
    change evalBitAt (env t) (.net (258 + (lo + 2))) = _
    rw [checkLut4_sound hv ok_mFX_2w4 hf2 t, hcin, ef02, ep01, rippleSum_from_f0 (env t) lo 2]
  have ef3 : env t (258 + (lo + 3)) = fullSum (env t (2 + (lo + 3))) (env t (130 + (lo + 3))) (rippleCarry (env t) (lo + 3)) := by
    change evalBitAt (env t) (.net (258 + (lo + 3))) = _
    rw [checkLut6_sound hv ok_mSumGP2w6 hf3 t, hcin, egl, epl, ← rippleCarry_add (env t) lo 3]; rfl
  have ef4 : env t (258 + (lo + 4)) = fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rippleCarry (env t) (lo + 4)) := by
    change evalBitAt (env t) (.net (258 + (lo + 4))) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf4 t, hcin, ef04, epl, rippleSum_from_f0 (env t) lo 4,
        ← rangeP_ext1 (env t) lo 3]; rfl
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | k + 5 => omega

private def checkW9Spine (tr : BitTrie (Option Cell)) (base lo : Nat) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckG3 tr lo (n 0) && ckP3 tr lo (n 1) &&
  ckG3 tr (lo + 3) (n 2) && ckP3 tr (lo + 3) (n 3) &&
  ckG3 tr (lo + 6) (n 4) && ckP3 tr (lo + 6) (n 5) &&
  checkLutMask 12 tr [n 0, n 2, n 3, n 4, n 5] (n 6) mComb3G &&
  checkLutMask 12 tr [n 1, n 3, n 5] (n 7) mAnd3 &&
  ckF03 tr lo (n 8) &&
  checkLutMask 12 tr [n 0, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 10) mSumC5 &&
  checkLutMask 12 tr [n 10, .net (2 + (lo + 4)), .net (130 + (lo + 4)), .net (2 + (lo + 5)), .net (130 + (lo + 5))] (n 11) mRecSum5b &&
  checkLutMask 12 tr [n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3)), .net (2 + (lo + 4)), .net (130 + (lo + 4))] (n 12) mPExt5 &&
  checkLutMask 12 tr [n 11, .net (2 + (lo + 5)), .net (130 + (lo + 5)), .net (2 + (lo + 6)), .net (130 + (lo + 6))] (n 13) mRecSum5b &&
  checkLutMask 12 tr [n 0, n 2, n 3, .net (2 + (lo + 6)), .net (130 + (lo + 6))] (n 14) mCoutGP5 &&
  checkLutMask 12 tr [n 1, n 3, .net (2 + (lo + 6)), .net (130 + (lo + 6))] (n 15) mP06_4 &&
  checkLutMask 12 tr [n 14, .net (2 + (lo + 7)), .net (130 + (lo + 7)), .net (2 + (lo + 8)), .net (130 + (lo + 8))] (n 16) mSumC5

private theorem checkW9Spine_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} (h : checkW9Spine (buildOutCellTrie 12 m.cells) base lo = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 0)) = rangeG (env t) lo 3 ∧
    evalBitAt (env t) (.net (base + 1)) = rangeP (env t) lo 3 ∧
    evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 ∧
    evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 ∧
    evalBitAt (env t) (.net (base + 8)) = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rangeG (env t) lo 2) ∧
    evalBitAt (env t) (.net (base + 10)) = fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rangeG (env t) lo 4) ∧
    evalBitAt (env t) (.net (base + 11)) = fullSum (env t (2 + (lo + 5))) (env t (130 + (lo + 5))) (rangeG (env t) lo 5) ∧
    evalBitAt (env t) (.net (base + 12)) = rangeP (env t) lo 5 ∧
    evalBitAt (env t) (.net (base + 13)) = fullSum (env t (2 + (lo + 6))) (env t (130 + (lo + 6))) (rangeG (env t) lo 6) ∧
    evalBitAt (env t) (.net (base + 14)) = rangeG (env t) lo 7 ∧
    evalBitAt (env t) (.net (base + 15)) = rangeP (env t) lo 7 ∧
    evalBitAt (env t) (.net (base + 16)) = fullSum (env t (2 + (lo + 8))) (env t (130 + (lo + 8))) (rangeG (env t) lo 8) := by
  simp only [checkW9Spine, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hg0, hp0⟩, hg1⟩, hp1⟩, hg2⟩, hp2⟩, hG⟩, hP⟩, hf02⟩,
    hf04⟩, hf05⟩, hp04⟩, hf06⟩, hg06⟩, hp06⟩, hf08⟩ := h
  have eg0 := ckG3_sound hv hg0 t; have ep0 := ckP3_sound hv hp0 t
  have eg1 := ckG3_sound hv hg1 t; have ep1 := ckP3_sound hv hp1 t
  have eg2 := ckG3_sound hv hg2 t; have ep2 := ckP3_sound hv hp2 t
  have eG : evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 := by
    rw [checkLut5_sound hv ok_mComb3G hG t, eg0, eg1, ep1, eg2, ep2, comb3_G_spec (env t) lo 3 3 3]
  have eP : evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 := by
    rw [checkLut3_sound hv ok_mAnd3 hP t, ep0, ep1, ep2, comb3_P_spec (env t) lo 3 3 3]
  have ef02 := ckF03_sound hv hf02 t
  have ef04 : evalBitAt (env t) (.net (base + 10)) =
      fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rangeG (env t) lo 4) := by
    rw [checkLut5_sound hv ok_mSumC5 hf04 t, eg0]; rfl
  have ef05 : evalBitAt (env t) (.net (base + 11)) =
      fullSum (env t (2 + (lo + 5))) (env t (130 + (lo + 5))) (rangeG (env t) lo 5) := by
    rw [checkLut5_sound hv ok_mRecSum5b hf05 t, ef04]; simp only [evalBitAt]; rw [recoverCarry_spec]; rfl
  have ep04 : evalBitAt (env t) (.net (base + 12)) = rangeP (env t) lo 5 := by
    rw [checkLut5_sound hv ok_mPExt5 hp04 t, ep0]; apply rangeP_ext2 (env t) lo 3
  have ef06 : evalBitAt (env t) (.net (base + 13)) =
      fullSum (env t (2 + (lo + 6))) (env t (130 + (lo + 6))) (rangeG (env t) lo 6) := by
    rw [checkLut5_sound hv ok_mRecSum5b hf06 t, ef05]; simp only [evalBitAt]; rw [recoverCarry_spec]; rfl
  have eg06 : evalBitAt (env t) (.net (base + 14)) = rangeG (env t) lo 7 := by
    have h6 := rangeG_add (env t) lo 3 3
    rw [checkLut5_sound hv ok_mCoutGP5 hg06 t, eg0, eg1, ep1, ← h6]; rfl
  have ep06 : evalBitAt (env t) (.net (base + 15)) = rangeP (env t) lo 7 := by
    rw [checkLut4_sound hv ok_mP06_4 hp06 t, ep0, ep1,
        Bool.and_comm (rangeP (env t) lo 3), ← rangeP_add (env t) lo 3 3]
    apply rangeP_ext1 (env t) lo 6
  have ef08 : evalBitAt (env t) (.net (base + 16)) =
      fullSum (env t (2 + (lo + 8))) (env t (130 + (lo + 8))) (rangeG (env t) lo 8) := by
    rw [checkLut5_sound hv ok_mSumC5 hf08 t, eg06]; rfl
  refine ⟨eg0, ep0, eG, eP, ef02, ef04, ef05, ep04, ef06, eg06, ep06, ef08⟩

private def checkW9Lvl4_1w (tr : BitTrie (Option Cell)) (base lo : Nat) (cin : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  checkW9Spine tr base lo &&
  ckF1 tr lo cin && ckF2 tr lo cin &&
  checkLutMask 12 tr [cin, n 8, .net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1))] (.net (258 + (lo + 2))) mF2_1w6 &&
  checkLutMask 12 tr [cin, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 3))) mSumGP5 &&
  checkLutMask 12 tr [cin, n 10, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 4))) mFX_1w5 &&
  checkLutMask 12 tr [cin, n 11, n 12] (.net (258 + (lo + 5))) mFX_1w3 &&
  checkLutMask 12 tr [cin, n 13, n 12, .net (2 + (lo + 5)), .net (130 + (lo + 5))] (.net (258 + (lo + 6))) mFX_1w5 &&
  checkLutMask 12 tr [cin, n 14, n 15, .net (2 + (lo + 7)), .net (130 + (lo + 7))] (.net (258 + (lo + 7))) mSumGP5 &&
  checkLutMask 12 tr [cin, n 16, n 15, .net (2 + (lo + 7)), .net (130 + (lo + 7))] (.net (258 + (lo + 8))) mFX_1w5

private theorem checkW9Lvl4_1w_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {cin : Bit} (h : checkW9Lvl4_1w (buildOutCellTrie 12 m.cells) base lo cin = true)
    (t : Nat) (hcin : evalBitAt (env t) cin = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 ∧
    evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 ∧
    SumOk (env t) lo 9 := by
  simp only [checkW9Lvl4_1w, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hSp, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩ := h
  obtain ⟨eg0, ep0, eG, eP, ef02, ef04, ef05, ep04, ef06, eg06, ep06, ef08⟩ := checkW9Spine_sound hv hSp t
  have ef0 := ckF1_sound hv hf0 t hcin
  have ef1 := ckF2_sound hv hf1 t hcin
  have ef2 : env t (258 + (lo + 2)) = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rippleCarry (env t) (lo + 2)) := by
    change evalBitAt (env t) (.net (258 + (lo + 2))) = _
    rw [checkLut6_sound hv ok_mF2_1w6 hf2 t, hcin, ef02, rippleSum_from_f0 (env t) lo 2, rangeP_2]; rfl
  have ef3 : env t (258 + (lo + 3)) = fullSum (env t (2 + (lo + 3))) (env t (130 + (lo + 3))) (rippleCarry (env t) (lo + 3)) := by
    change evalBitAt (env t) (.net (258 + (lo + 3))) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf3 t, hcin, eg0, ep0, ← rippleCarry_add (env t) lo 3]; rfl
  have ef4 : env t (258 + (lo + 4)) = fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rippleCarry (env t) (lo + 4)) := by
    change evalBitAt (env t) (.net (258 + (lo + 4))) = _
    rw [checkLut5_sound hv ok_mFX_1w5 hf4 t, hcin, ef04, ep0, rippleSum_from_f0 (env t) lo 4,
        ← rangeP_ext1 (env t) lo 3]; rfl
  have ef5 : env t (258 + (lo + 5)) = fullSum (env t (2 + (lo + 5))) (env t (130 + (lo + 5))) (rippleCarry (env t) (lo + 5)) := by
    change evalBitAt (env t) (.net (258 + (lo + 5))) = _
    rw [checkLut3_sound hv ok_mFX_1w3 hf5 t, hcin, ef05, ep04, rippleSum_from_f0 (env t) lo 5]
  have ef6 : env t (258 + (lo + 6)) = fullSum (env t (2 + (lo + 6))) (env t (130 + (lo + 6))) (rippleCarry (env t) (lo + 6)) := by
    change evalBitAt (env t) (.net (258 + (lo + 6))) = _
    rw [checkLut5_sound hv ok_mFX_1w5 hf6 t, hcin, ef06, ep04, rippleSum_from_f0 (env t) lo 6,
        ← rangeP_ext1 (env t) lo 5]; rfl
  have ef7 : env t (258 + (lo + 7)) = fullSum (env t (2 + (lo + 7))) (env t (130 + (lo + 7))) (rippleCarry (env t) (lo + 7)) := by
    change evalBitAt (env t) (.net (258 + (lo + 7))) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf7 t, hcin, eg06, ep06, ← rippleCarry_add (env t) lo 7]; rfl
  have ef8 : env t (258 + (lo + 8)) = fullSum (env t (2 + (lo + 8))) (env t (130 + (lo + 8))) (rippleCarry (env t) (lo + 8)) := by
    change evalBitAt (env t) (.net (258 + (lo + 8))) = _
    rw [checkLut5_sound hv ok_mFX_1w5 hf8 t, hcin, ef08, ep06, rippleSum_from_f0 (env t) lo 8,
        ← rangeP_ext1 (env t) lo 7]; rfl
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | 5 => simpa using ef5
  | 6 => simpa using ef6 | 7 => simpa using ef7 | 8 => simpa using ef8
  | k + 9 => omega

private def checkW9Lvl4_2w (tr : BitTrie (Option Cell)) (base lo : Nat) (hhi hlo : Bit) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  checkW9Spine tr base lo && ckP2 tr lo (n 9) &&
  checkLutMask 12 tr [hhi, hlo, .net (2 + lo), .net (130 + lo)] (.net (258 + lo)) mSum2w4 &&
  checkLutMask 12 tr [hhi, hlo, .net (2 + lo), .net (130 + lo), .net (2 + (lo + 1)), .net (130 + (lo + 1))] (.net (258 + (lo + 1))) mSum2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 8, n 9] (.net (258 + (lo + 2))) mFX_2w4 &&
  checkLutMask 12 tr [hhi, hlo, n 0, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 3))) mSumGP2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 10, n 1, .net (2 + (lo + 3)), .net (130 + (lo + 3))] (.net (258 + (lo + 4))) mFX_2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 11, n 12] (.net (258 + (lo + 5))) mFX_2w4 &&
  checkLutMask 12 tr [hhi, hlo, n 13, n 12, .net (2 + (lo + 5)), .net (130 + (lo + 5))] (.net (258 + (lo + 6))) mFX_2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 14, n 15, .net (2 + (lo + 7)), .net (130 + (lo + 7))] (.net (258 + (lo + 7))) mSumGP2w6 &&
  checkLutMask 12 tr [hhi, hlo, n 16, n 15, .net (2 + (lo + 7)), .net (130 + (lo + 7))] (.net (258 + (lo + 8))) mFX_2w6

private theorem checkW9Lvl4_2w_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo : Nat} {hhi hlo : Bit} (h : checkW9Lvl4_2w (buildOutCellTrie 12 m.cells) base lo hhi hlo = true)
    (t : Nat) (hcin : (evalBitAt (env t) hhi || evalBitAt (env t) hlo) = rippleCarry (env t) lo) :
    evalBitAt (env t) (.net (base + 6)) = rangeG (env t) lo 9 ∧
    evalBitAt (env t) (.net (base + 7)) = rangeP (env t) lo 9 ∧
    SumOk (env t) lo 9 := by
  simp only [checkW9Lvl4_2w, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hSp, hp01⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩ := h
  obtain ⟨eg0, ep0, eG, eP, ef02, ef04, ef05, ep04, ef06, eg06, ep06, ef08⟩ := checkW9Spine_sound hv hSp t
  have ep01 := ckP2_sound hv hp01 t
  have ef0 : env t (258 + lo) = fullSum (env t (2 + lo)) (env t (130 + lo)) (rippleCarry (env t) lo) := by
    change evalBitAt (env t) (.net (258 + lo)) = _
    rw [checkLut4_sound hv ok_mSum2w4 hf0 t, hcin]; rfl
  have ef1 : env t (258 + (lo + 1)) = fullSum (env t (2 + (lo + 1))) (env t (130 + (lo + 1))) (rippleCarry (env t) (lo + 1)) := by
    change evalBitAt (env t) (.net (258 + (lo + 1))) = _
    rw [checkLut6_sound hv ok_mSum2w6 hf1 t, hcin]; rfl
  have ef2 : env t (258 + (lo + 2)) = fullSum (env t (2 + (lo + 2))) (env t (130 + (lo + 2))) (rippleCarry (env t) (lo + 2)) := by
    change evalBitAt (env t) (.net (258 + (lo + 2))) = _
    rw [checkLut4_sound hv ok_mFX_2w4 hf2 t, hcin, ef02, ep01, rippleSum_from_f0 (env t) lo 2]
  have ef3 : env t (258 + (lo + 3)) = fullSum (env t (2 + (lo + 3))) (env t (130 + (lo + 3))) (rippleCarry (env t) (lo + 3)) := by
    change evalBitAt (env t) (.net (258 + (lo + 3))) = _
    rw [checkLut6_sound hv ok_mSumGP2w6 hf3 t, hcin, eg0, ep0, ← rippleCarry_add (env t) lo 3]; rfl
  have ef4 : env t (258 + (lo + 4)) = fullSum (env t (2 + (lo + 4))) (env t (130 + (lo + 4))) (rippleCarry (env t) (lo + 4)) := by
    change evalBitAt (env t) (.net (258 + (lo + 4))) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf4 t, hcin, ef04, ep0, rippleSum_from_f0 (env t) lo 4,
        ← rangeP_ext1 (env t) lo 3]; rfl
  have ef5 : env t (258 + (lo + 5)) = fullSum (env t (2 + (lo + 5))) (env t (130 + (lo + 5))) (rippleCarry (env t) (lo + 5)) := by
    change evalBitAt (env t) (.net (258 + (lo + 5))) = _
    rw [checkLut4_sound hv ok_mFX_2w4 hf5 t, hcin, ef05, ep04, rippleSum_from_f0 (env t) lo 5]
  have ef6 : env t (258 + (lo + 6)) = fullSum (env t (2 + (lo + 6))) (env t (130 + (lo + 6))) (rippleCarry (env t) (lo + 6)) := by
    change evalBitAt (env t) (.net (258 + (lo + 6))) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf6 t, hcin, ef06, ep04, rippleSum_from_f0 (env t) lo 6,
        ← rangeP_ext1 (env t) lo 5]; rfl
  have ef7 : env t (258 + (lo + 7)) = fullSum (env t (2 + (lo + 7))) (env t (130 + (lo + 7))) (rippleCarry (env t) (lo + 7)) := by
    change evalBitAt (env t) (.net (258 + (lo + 7))) = _
    rw [checkLut6_sound hv ok_mSumGP2w6 hf7 t, hcin, eg06, ep06, ← rippleCarry_add (env t) lo 7]; rfl
  have ef8 : env t (258 + (lo + 8)) = fullSum (env t (2 + (lo + 8))) (env t (130 + (lo + 8))) (rippleCarry (env t) (lo + 8)) := by
    change evalBitAt (env t) (.net (258 + (lo + 8))) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf8 t, hcin, ef08, ep06, rippleSum_from_f0 (env t) lo 8,
        ← rangeP_ext1 (env t) lo 7]; rfl
  refine ⟨eG, eP, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0 | 1 => simpa using ef1 | 2 => simpa using ef2
  | 3 => simpa using ef3 | 4 => simpa using ef4 | 5 => simpa using ef5
  | 6 => simpa using ef6 | 7 => simpa using ef7 | 8 => simpa using ef8
  | k + 9 => omega

private def checkB0 (tr : BitTrie (Option Cell)) (base : Nat) : Bool :=
  let w : Nat → Bit := fun k => .net (base + k)
  ckG3 tr 0 (w 0) &&
  ckG3 tr 3 (w 1) && ckP3 tr 3 (w 2) &&
  ckG3 tr 6 (w 3) && ckP3 tr 6 (w 4) &&
  checkLutMask 12 tr [w 0, w 1, w 2, w 3, w 4] (w 5) mComb3G &&
  checkLutMask 12 tr [.net 2, .net 130] (.net 258) mXor2 &&
  checkLutMask 12 tr [.net 2, .net 130, .net 3, .net 131] (.net 259) mF1_4 &&
  checkLutMask 12 tr [.net 2, .net 130, .net 3, .net 131, .net 4, .net 132] (.net 260) mF2_6 &&
  ckF1 tr 3 (w 0) && ckF2 tr 3 (w 0) && ckFRec tr 5 &&
  checkLutMask 12 tr [w 0, w 1, w 2, .net 8, .net 136] (.net 264) mSumGP5 &&
  ckFRec tr 7 && ckFRec tr 8 &&
  ckG3 tr 9 (w 6) && ckP3 tr 9 (w 7) &&
  ckG3 tr 12 (w 8) && ckP3 tr 12 (w 9) &&
  ckG3 tr 15 (w 10) && ckP3 tr 15 (w 11) &&
  checkLutMask 12 tr [w 6, w 8, w 9, w 10, w 11] (w 12) mComb3G &&
  checkLutMask 12 tr [w 7, w 9, w 11] (w 13) mAnd3 &&
  ckF1 tr 9 (w 5) && ckF2 tr 9 (w 5) && ckFRec tr 11 &&
  checkLutMask 12 tr [w 5, w 6, w 7, .net 14, .net 142] (.net 270) mSumGP5 &&
  ckFRec tr 13 && ckFRec tr 14 &&
  checkLutMask 12 tr [w 5, w 6, w 7, w 8, w 9] (w 14) mComb3G &&
  ckF1 tr 15 (w 14) && ckF2 tr 15 (w 14) && ckFRec tr 17 &&
  ckG3 tr 18 (w 15) && ckP3 tr 18 (w 16) &&
  ckG3 tr 21 (w 17) && ckP3 tr 21 (w 18) &&
  ckG3 tr 24 (w 19) && ckP3 tr 24 (w 20) &&
  checkLutMask 12 tr [w 15, w 17, w 18, w 19, w 20] (w 21) mComb3G &&
  checkLutMask 12 tr [w 16, w 18, w 20] (w 22) mAnd3 &&
  checkLutMask 12 tr [w 5, w 12, w 13, w 21, w 22] (w 23) mComb3G &&
  checkLutMask 12 tr [w 5, w 12, w 13, .net 20, .net 148] (.net 276) mSumGP5 &&
  ckFRec tr 19 && ckFRec tr 20 &&
  checkLutMask 12 tr [w 5, w 12, w 13, w 15, w 16] (w 24) mComb3G &&
  ckF1 tr 21 (w 24) && ckF2 tr 21 (w 24) && ckFRec tr 23 &&
  checkLutMask 12 tr [w 24, w 17, w 18, .net 26, .net 154] (.net 282) mSumGP5 &&
  checkLutMask 12 tr [w 24, w 17, w 18, .net 26, .net 154] (w 25) mCoutGP5 &&
  ckF1 tr 25 (w 25) && ckF2 tr 25 (w 25)

private theorem checkB0_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base : Nat} (h : checkB0 (buildOutCellTrie 12 m.cells) base = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 23)) = rippleCarry (env t) 27 ∧ SumOk (env t) 0 27 := by
  simp only [checkB0, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hg02, hg35⟩, hp35⟩, hg68⟩, hp68⟩, hc9⟩, hf0⟩, hf1⟩, hf2⟩, hf3⟩, hf4⟩, hf5⟩, hf6⟩, hf7⟩, hf8⟩,
    hg9⟩, hp9⟩, hg12⟩, hp12⟩, hg15⟩, hp15⟩, hG9⟩, hP9⟩, hf9⟩, hf10⟩, hf11⟩, hf12⟩, hf13⟩, hf14⟩, hc15⟩,
    hf15⟩, hf16⟩, hf17⟩, hg18⟩, hp18⟩, hg21⟩, hp21⟩, hg24⟩, hp24⟩, hG18⟩, hP18⟩, hc27⟩, hf18⟩,
    hf19⟩, hf20⟩, hc21⟩, hf21⟩, hf22⟩, hf23⟩, hf24⟩, hc25⟩, hf25⟩, hf26⟩ := h
  have eg02 : evalBitAt (env t) (.net (base + 0)) = rippleCarry (env t) 3 := by
    rw [ckG3_sound hv hg02 t]; apply rangeCarry_zero_eq_ripple
  have eg35 := ckG3_sound hv hg35 t; have ep35 := ckP3_sound hv hp35 t
  have eg68 := ckG3_sound hv hg68 t; have ep68 := ckP3_sound hv hp68 t
  have ec9 : evalBitAt (env t) (.net (base + 5)) = rippleCarry (env t) 9 := by
    rw [checkLut5_sound hv ok_mComb3G hc9 t, eg02, eg35, ep35, eg68, ep68, ← comb3_carry_spec (env t) 3 3 3]
  have ef0 : env t 258 = fullSum (env t 2) (env t 130) (rippleCarry (env t) 0) := by
    simpa [evalBitAt, fullSum, rippleCarry] using checkLut2_sound hv ok_mXor2 hf0 t
  have ef1 : env t 259 = fullSum (env t 3) (env t 131) (rippleCarry (env t) 1) := by
    simpa [evalBitAt, rippleCarry, fullCarry] using checkLut4_sound hv ok_mF1_4 hf1 t
  have ef2 : env t 260 = fullSum (env t 4) (env t 132) (rippleCarry (env t) 2) := by
    simpa [evalBitAt, rippleCarry, fullCarry] using checkLut6_sound hv ok_mF2_6 hf2 t
  have ef3 := ckF1_sound hv hf3 t eg02
  have ef4 := ckF2_sound hv hf4 t eg02
  have ef5 := ckFRec_sound hv (by omega) hf5 t (by simpa using ef4)
  have ef6 : env t 264 = fullSum (env t 8) (env t 136) (rippleCarry (env t) 6) := by
    change evalBitAt (env t) (.net 264) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf6 t, eg02, eg35, ep35, ← rippleCarry_add (env t) 3 3]; rfl
  have ef7 := ckFRec_sound hv (by omega) hf7 t (by simpa using ef6)
  have ef8 := ckFRec_sound hv (by omega) hf8 t (by simpa using ef7)
  have eg9 := ckG3_sound hv hg9 t; have ep9 := ckP3_sound hv hp9 t
  have eg12 := ckG3_sound hv hg12 t; have ep12 := ckP3_sound hv hp12 t
  have eg15 := ckG3_sound hv hg15 t; have ep15 := ckP3_sound hv hp15 t
  have eG9 : evalBitAt (env t) (.net (base + 12)) = rangeG (env t) 9 9 := by
    rw [checkLut5_sound hv ok_mComb3G hG9 t, eg9, eg12, ep12, eg15, ep15, comb3_G_spec (env t) 9 3 3 3]
  have eP9 : evalBitAt (env t) (.net (base + 13)) = rangeP (env t) 9 9 := by
    rw [checkLut3_sound hv ok_mAnd3 hP9 t, ep9, ep12, ep15, comb3_P_spec (env t) 9 3 3 3]
  have ef9 := ckF1_sound hv hf9 t ec9
  have ef10 := ckF2_sound hv hf10 t ec9
  have ef11 := ckFRec_sound hv (by omega) hf11 t (by simpa using ef10)
  have ef12 : env t 270 = fullSum (env t 14) (env t 142) (rippleCarry (env t) 12) := by
    change evalBitAt (env t) (.net 270) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf12 t, ec9, eg9, ep9, ← rippleCarry_add (env t) 9 3]; rfl
  have ef13 := ckFRec_sound hv (by omega) hf13 t (by simpa using ef12)
  have ef14 := ckFRec_sound hv (by omega) hf14 t (by simpa using ef13)
  have ec15 : evalBitAt (env t) (.net (base + 14)) = rippleCarry (env t) 15 := by
    rw [checkLut5_sound hv ok_mComb3G hc15 t, ec9, eg9, ep9, eg12, ep12, ← comb3_carry_spec (env t) 9 3 3]
  have ef15 := ckF1_sound hv hf15 t ec15
  have ef16 := ckF2_sound hv hf16 t ec15
  have ef17 := ckFRec_sound hv (by omega) hf17 t (by simpa using ef16)
  have eg18 := ckG3_sound hv hg18 t; have ep18 := ckP3_sound hv hp18 t
  have eg21 := ckG3_sound hv hg21 t; have ep21 := ckP3_sound hv hp21 t
  have eg24 := ckG3_sound hv hg24 t; have ep24 := ckP3_sound hv hp24 t
  have eG18 : evalBitAt (env t) (.net (base + 21)) = rangeG (env t) 18 9 := by
    rw [checkLut5_sound hv ok_mComb3G hG18 t, eg18, eg21, ep21, eg24, ep24, comb3_G_spec (env t) 18 3 3 3]
  have eP18 : evalBitAt (env t) (.net (base + 22)) = rangeP (env t) 18 9 := by
    rw [checkLut3_sound hv ok_mAnd3 hP18 t, ep18, ep21, ep24, comb3_P_spec (env t) 18 3 3 3]
  have ec27 : evalBitAt (env t) (.net (base + 23)) = rippleCarry (env t) 27 := by
    rw [checkLut5_sound hv ok_mComb3G hc27 t, ec9, eG9, eP9, eG18, eP18, ← comb3_carry_spec (env t) 9 9 9]
  have ef18 : env t 276 = fullSum (env t 20) (env t 148) (rippleCarry (env t) 18) := by
    change evalBitAt (env t) (.net 276) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf18 t, ec9, eG9, eP9, ← rippleCarry_add (env t) 9 9]; rfl
  have ef19 := ckFRec_sound hv (by omega) hf19 t (by simpa using ef18)
  have ef20 := ckFRec_sound hv (by omega) hf20 t (by simpa using ef19)
  have ec21 : evalBitAt (env t) (.net (base + 24)) = rippleCarry (env t) 21 := by
    rw [checkLut5_sound hv ok_mComb3G hc21 t, ec9, eG9, eP9, eg18, ep18, ← comb3_carry_spec (env t) 9 9 3]
  have ef21 := ckF1_sound hv hf21 t ec21
  have ef22 := ckF2_sound hv hf22 t ec21
  have ef23 := ckFRec_sound hv (by omega) hf23 t (by simpa using ef22)
  have ef24 : env t 282 = fullSum (env t 26) (env t 154) (rippleCarry (env t) 24) := by
    change evalBitAt (env t) (.net 282) = _
    rw [checkLut5_sound hv ok_mSumGP5 hf24 t, ec21, eg21, ep21, ← rippleCarry_add (env t) 21 3]; rfl
  have ec25 : evalBitAt (env t) (.net (base + 25)) = rippleCarry (env t) 25 := by
    rw [checkLut5_sound hv ok_mCoutGP5 hc25 t, ec21, eg21, ep21, ← rippleCarry_add (env t) 21 3]; rfl
  have ef25 := ckF1_sound hv hf25 t ec25
  have ef26 := ckF2_sound hv hf26 t ec25
  refine ⟨ec27, fun k hk => ?_⟩
  match k with
  | 0 => simpa using ef0   | 1 => simpa using ef1   | 2 => simpa using ef2
  | 3 => simpa using ef3   | 4 => simpa using ef4   | 5 => simpa using ef5
  | 6 => simpa using ef6   | 7 => simpa using ef7   | 8 => simpa using ef8
  | 9 => simpa using ef9   | 10 => simpa using ef10 | 11 => simpa using ef11
  | 12 => simpa using ef12 | 13 => simpa using ef13 | 14 => simpa using ef14
  | 15 => simpa using ef15 | 16 => simpa using ef16 | 17 => simpa using ef17
  | 18 => simpa using ef18 | 19 => simpa using ef19 | 20 => simpa using ef20
  | 21 => simpa using ef21 | 22 => simpa using ef22 | 23 => simpa using ef23
  | 24 => simpa using ef24 | 25 => simpa using ef25 | 26 => simpa using ef26
  | k + 27 => omega

private def checkAdderDepthStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 12 m.cells
  let base := depthBaseId
  let w : Nat → Bit := fun k => .net (base + k)
  let c27 := w 23
  let gb1_0 := w 36; let pb1_0 := w 37; let gb1_1 := w 47; let pb1_1 := w 48
  let c41 := w 52; let gb1_2 := w 57; let pb1_2 := w 58; let g1 := w 63; let p1 := w 64
  let gb2_0 := w 67; let pb2_0 := w 68; let c51 := w 72; let gb2_1 := w 77; let pb2_1 := w 78
  let hhi56 := w 83; let hlo56 := w 84; let gb2_2 := w 87; let pb2_2 := w 88; let g2 := w 93; let p2 := w 94
  let c61 := w 95; let gu3_0 := w 106; let pu3_0 := w 107; let hhi70 := w 118; let hlo70 := w 119
  let gu3_1 := w 126; let pu3_1 := w 127; let hhi79 := w 138; let hlo79 := w 139
  let gu3_2 := w 146; let pu3_2 := w 147; let g3 := w 158; let p3 := w 159
  let hhi88 := w 160; let hlo88 := w 161; let gu4_0 := w 168; let pu4_0 := w 169
  let hhi97 := w 180; let hlo97 := w 181; let gu4_1 := w 188; let pu4_1 := w 189
  let p3_401 := w 200; let hhi106 := w 201; let hlo106 := w 202
  let gu4_2 := w 209; let pu4_2 := w 210; let g4 := w 221; let p4 := w 222
  let hhi115 := w 223; let hlo115 := w 224; let gt0 := w 231; let pt0 := w 232
  let f0_125 := w 243; let g_125 := w 244; let p_125 := w 245
  let f0_127 := w 246; let g_127 := w 247; let p_126 := w 248
  checkB0 tr base &&
  check1w3_9 tr (base + 30) 27 c27 &&
  check3w3_5 tr (base + 45) 36 c27 gb1_0 pb1_0 &&
  checkLutMask 12 tr [c27, gb1_0, pb1_0, gb1_1, pb1_1] c41 mComb3G &&
  checkW5Lvl4_1w tr (base + 55) 41 c41 &&
  checkLutMask 12 tr [gb1_0, gb1_1, pb1_1, gb1_2, pb1_2] g1 mComb3G &&
  checkLutMask 12 tr [pb1_0, pb1_1, pb1_2] p1 mAnd3 &&
  check3w3_5 tr (base + 65) 46 c27 g1 p1 &&
  checkLutMask 12 tr [c27, g1, p1, gb2_0, pb2_0] c51 mComb3G &&
  checkW5Lvl4_1w tr (base + 75) 51 c51 &&
  checkLutMask 12 tr [g1, gb2_0, pb2_0, gb2_1, pb2_1] hhi56 mComb3G &&
  checkLutMask 12 tr [c27, p1, pb2_0, pb2_1] hlo56 mAnd4 &&
  checkW5Lvl4_2w tr (base + 85) 56 hhi56 hlo56 &&
  checkLutMask 12 tr [gb2_0, gb2_1, pb2_1, gb2_2, pb2_2] g2 mComb3G &&
  checkLutMask 12 tr [pb2_0, pb2_1, pb2_2] p2 mAnd3 &&
  checkLutMask 12 tr [c27, g1, p1, g2, p2] c61 mComb3G &&
  checkW9Lvl4_1w tr (base + 100) 61 c61 &&
  checkLutMask 12 tr [g1, g2, p2, gu3_0, pu3_0] hhi70 mComb3G &&
  checkLutMask 12 tr [c27, p1, p2, pu3_0] hlo70 mAnd4 &&
  checkW9Lvl4_2w tr (base + 120) 70 hhi70 hlo70 &&
  checkLutMask 12 tr [g2, gu3_0, pu3_0, gu3_1, pu3_1] hhi79 mComb3G &&
  checkLutMask 12 tr [c27, g1, p1, p2, pu3_0, pu3_1] hlo79 mHlo6a &&
  checkW9Lvl4_2w tr (base + 140) 79 hhi79 hlo79 &&
  checkLutMask 12 tr [gu3_0, gu3_1, pu3_1, gu3_2, pu3_2] g3 mComb3G &&
  checkLutMask 12 tr [pu3_0, pu3_1, pu3_2] p3 mAnd3 &&
  checkLutMask 12 tr [g1, g2, p2, g3, p3] hhi88 mComb3G &&
  checkLutMask 12 tr [c27, p1, p2, p3] hlo88 mAnd4 &&
  checkW9Lvl4_2w tr (base + 162) 88 hhi88 hlo88 &&
  checkLutMask 12 tr [g2, g3, p3, gu4_0, pu4_0] hhi97 mComb3G &&
  checkLutMask 12 tr [c27, g1, p1, p2, p3, pu4_0] hlo97 mHlo6a &&
  checkW9Lvl4_2w tr (base + 182) 97 hhi97 hlo97 &&
  checkLutMask 12 tr [pu3_0, pu3_1, pu3_2, pu4_0, pu4_1] p3_401 mAnd5 &&
  checkLutMask 12 tr [g3, gu4_0, pu4_0, gu4_1, pu4_1] hhi106 mComb3G &&
  checkLutMask 12 tr [c27, g1, p1, g2, p2, p3_401] hlo106 mHlo6b &&
  checkW9Lvl4_2w tr (base + 203) 106 hhi106 hlo106 &&
  checkLutMask 12 tr [gu4_0, gu4_1, pu4_1, gu4_2, pu4_2] g4 mComb3G &&
  checkLutMask 12 tr [pu4_0, pu4_1, pu4_2] p4 mAnd3 &&
  checkLutMask 12 tr [g2, g3, p3, g4, p4] hhi115 mComb3G &&
  checkLutMask 12 tr [c27, g1, p1, p2, p3, p4] hlo115 mHlo6a &&
  checkW9Lvl4_2w tr (base + 225) 115 hhi115 hlo115 &&
  checkLutMask 12 tr [hhi115, hlo115, gt0, pt0, .net 126, .net 254] (.net 382) mSumGP2w6 &&
  checkLutMask 12 tr [gt0, .net 126, .net 254, .net 127, .net 255] f0_125 mSumC5 &&
  checkLutMask 12 tr [hhi115, hlo115, f0_125, pt0, .net 126, .net 254] (.net 383) mFX_2w6 &&
  checkLutMask 12 tr [gt0, .net 126, .net 254, .net 127, .net 255] g_125 mGExt5 &&
  checkLutMask 12 tr [pt0, .net 126, .net 254, .net 127, .net 255] p_125 mPExt5 &&
  checkLutMask 12 tr [hhi115, hlo115, g_125, p_125, .net 128, .net 256] (.net 384) mSumGP2w6 &&
  checkLutMask 12 tr [g_125, .net 128, .net 256, .net 129, .net 257] f0_127 mSumC5 &&
  checkLutMask 12 tr [hhi115, hlo115, f0_127, p_125, .net 128, .net 256] (.net 385) mFX_2w6 &&
  checkLutMask 12 tr [g_125, .net 128, .net 256, .net 129, .net 257] g_127 mGExt5 &&
  checkLutMask 12 tr [p_125, .net 128, .net 256] p_126 mPExt3 &&
  checkLutMask 12 tr [hhi115, hlo115, g_127, p_126, .net 129, .net 257] (.net 386) mCout2w6

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem adder_depth_struct_ok : checkAdderDepthStruct epfl_adder_depth_opt = true := by decide

private theorem sumOk_join {st : Nat → Bool} {lo a b : Nat}
    (h1 : SumOk st lo a) (h2 : SumOk st (lo + a) b) : SumOk st lo (a + b) := by
  intro k hk
  by_cases hlt : k < a
  · apply h1 k hlt
  · have h := h2 (k - a) (by omega)
    simpa [show lo + a + (k - a) = lo + k by omega] using h

private theorem hhi_hlo_chain4 (c g1 p1 g2 p2 g3 p3 : Bool) :
    ((g3 || (p3 && (g2 || (p2 && g1)))) || (c && p1 && p2 && p3)) =
      (g3 || (p3 && (g2 || (p2 && (g1 || (p1 && c)))))) := by
  grind

private theorem hhi_hlo_chain5 (c g1 p1 g2 p2 g3 p3 g4 p4 : Bool) :
    ((g4 || (p4 && (g3 || (p3 && g2)))) || ((g1 || (p1 && c)) && p2 && p3 && p4)) =
      (g4 || (p4 && (g3 || (p3 && (g2 || (p2 && (g1 || (p1 && c)))))))) := by
  grind

private theorem hhi_hlo_chain6 (c g1 p1 g2 p2 g3 p3 g4 p4 g5 p5 : Bool) :
    ((g5 || (p5 && (g4 || (p4 && g3)))) ||
      ((g2 || (p2 && (g1 || (p1 && c)))) && (p3 && p4 && p5))) =
      (g5 || (p5 && (g4 || (p4 && (g3 || (p3 && (g2 || (p2 && (g1 || (p1 && c)))))))))) := by
  grind

private theorem adder_depth_spec (env : NetEnv) (hv : epfl_adder_depth_opt.valid env)
    (p : Port) (hp : p ∈ epfl_adder_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = adderPortSpec p (env t) := by
  have hS := adder_depth_struct_ok
  simp only [checkAdderDepthStruct, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hB0, hB1_0⟩, hB1_1⟩, hc41⟩, hB1_2⟩, hG1⟩, hP1⟩,
    hB2_0⟩, hc51⟩, hB2_1⟩, hhhi56⟩, hhlo56⟩, hB2_2⟩, hG2⟩, hP2⟩,
    hc61⟩, hU3_0⟩, hhhi70⟩, hhlo70⟩, hU3_1⟩, hhhi79⟩, hhlo79⟩, hU3_2⟩, hG3⟩, hP3⟩,
    hhhi88⟩, hhlo88⟩, hU4_0⟩, hhhi97⟩, hhlo97⟩, hU4_1⟩, hp3_401⟩, hhhi106⟩, hhlo106⟩, hU4_2⟩, hG4⟩, hP4⟩,
    hhhi115⟩, hhlo115⟩, hT0⟩, hf124⟩, hf0_125⟩, hf125⟩, hg125⟩, hp125⟩,
    hf126⟩, hf0_127⟩, hf127⟩, hg127⟩, hp126⟩, hcout⟩ := hS
  obtain ⟨ec27, sB0⟩ := checkB0_sound hv hB0 t
  obtain ⟨egb1_0, epb1_0, sB1_0⟩ := check1w3_9_sound hv hB1_0 t ec27
  have hc36 : (evalBitAt (env t) (.net (depthBaseId + 36)) ||
      (evalBitAt (env t) (.net (depthBaseId + 37)) && evalBitAt (env t) (.net (depthBaseId + 23)))) =
      rippleCarry (env t) 36 := by
    rw [egb1_0, epb1_0, ec27, ← rippleCarry_add (env t) 27 9]
  obtain ⟨egb1_1, epb1_1, sB1_1⟩ := check3w3_5_sound hv hB1_1 t hc36
  have ec41 : evalBitAt (env t) (.net (depthBaseId + 52)) = rippleCarry (env t) 41 := by
    rw [checkLut5_sound hv ok_mComb3G hc41 t, ec27, egb1_0, epb1_0, egb1_1, epb1_1, ← comb3_carry_spec (env t) 27 9 5]
  obtain ⟨egb1_2, epb1_2, sB1_2⟩ := checkW5Lvl4_1w_sound hv hB1_2 t ec41
  have eG1 : evalBitAt (env t) (.net (depthBaseId + 63)) = rangeG (env t) 27 19 := by
    rw [checkLut5_sound hv ok_mComb3G hG1 t, egb1_0, egb1_1, epb1_1, egb1_2, epb1_2, comb3_G_spec (env t) 27 9 5 5]
  have eP1 : evalBitAt (env t) (.net (depthBaseId + 64)) = rangeP (env t) 27 19 := by
    rw [checkLut3_sound hv ok_mAnd3 hP1 t, epb1_0, epb1_1, epb1_2, comb3_P_spec (env t) 27 9 5 5]
  have hc46 : (evalBitAt (env t) (.net (depthBaseId + 63)) ||
      (evalBitAt (env t) (.net (depthBaseId + 64)) && evalBitAt (env t) (.net (depthBaseId + 23)))) =
      rippleCarry (env t) 46 := by
    rw [eG1, eP1, ec27, ← rippleCarry_add (env t) 27 19]
  obtain ⟨egb2_0, epb2_0, sB2_0⟩ := check3w3_5_sound hv hB2_0 t hc46
  have ec51 : evalBitAt (env t) (.net (depthBaseId + 72)) = rippleCarry (env t) 51 := by
    rw [checkLut5_sound hv ok_mComb3G hc51 t, ec27, eG1, eP1, egb2_0, epb2_0, ← comb3_carry_spec (env t) 27 19 5]
  obtain ⟨egb2_1, epb2_1, sB2_1⟩ := checkW5Lvl4_1w_sound hv hB2_1 t ec51
  have ec56 : (evalBitAt (env t) (.net (depthBaseId + 83)) || evalBitAt (env t) (.net (depthBaseId + 84))) =
      rippleCarry (env t) 56 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi56 t, checkLut4_sound hv ok_mAnd4 hhlo56 t,
        ec27, eG1, eP1, egb2_0, epb2_0, egb2_1, epb2_1, hhi_hlo_chain4,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 5, ← rippleCarry_add (env t) 51 5]
  obtain ⟨egb2_2, epb2_2, sB2_2⟩ := checkW5Lvl4_2w_sound hv hB2_2 t ec56
  have eG2 : evalBitAt (env t) (.net (depthBaseId + 93)) = rangeG (env t) 46 15 := by
    rw [checkLut5_sound hv ok_mComb3G hG2 t, egb2_0, egb2_1, epb2_1, egb2_2, epb2_2, comb3_G_spec (env t) 46 5 5 5]
  have eP2 : evalBitAt (env t) (.net (depthBaseId + 94)) = rangeP (env t) 46 15 := by
    rw [checkLut3_sound hv ok_mAnd3 hP2 t, epb2_0, epb2_1, epb2_2, comb3_P_spec (env t) 46 5 5 5]
  have ec61 : evalBitAt (env t) (.net (depthBaseId + 95)) = rippleCarry (env t) 61 := by
    rw [checkLut5_sound hv ok_mComb3G hc61 t, ec27, eG1, eP1, eG2, eP2, ← comb3_carry_spec (env t) 27 19 15]
  obtain ⟨egu3_0, epu3_0, sU3_0⟩ := checkW9Lvl4_1w_sound hv hU3_0 t ec61
  have ec70 : (evalBitAt (env t) (.net (depthBaseId + 118)) || evalBitAt (env t) (.net (depthBaseId + 119))) =
      rippleCarry (env t) 70 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi70 t, checkLut4_sound hv ok_mAnd4 hhlo70 t,
        ec27, eG1, eP1, eG2, eP2, egu3_0, epu3_0, hhi_hlo_chain4,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15, ← rippleCarry_add (env t) 61 9]
  obtain ⟨egu3_1, epu3_1, sU3_1⟩ := checkW9Lvl4_2w_sound hv hU3_1 t ec70
  have ec79 : (evalBitAt (env t) (.net (depthBaseId + 138)) || evalBitAt (env t) (.net (depthBaseId + 139))) =
      rippleCarry (env t) 79 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi79 t, checkLut6_sound hv ok_mHlo6a hhlo79 t,
        ec27, eG1, eP1, eG2, eP2, egu3_0, epu3_0, egu3_1, epu3_1, hhi_hlo_chain5,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15,
        ← rippleCarry_add (env t) 61 9, ← rippleCarry_add (env t) 70 9]
  obtain ⟨egu3_2, epu3_2, sU3_2⟩ := checkW9Lvl4_2w_sound hv hU3_2 t ec79
  have eG3 : evalBitAt (env t) (.net (depthBaseId + 158)) = rangeG (env t) 61 27 := by
    rw [checkLut5_sound hv ok_mComb3G hG3 t, egu3_0, egu3_1, epu3_1, egu3_2, epu3_2, comb3_G_spec (env t) 61 9 9 9]
  have eP3 : evalBitAt (env t) (.net (depthBaseId + 159)) = rangeP (env t) 61 27 := by
    rw [checkLut3_sound hv ok_mAnd3 hP3 t, epu3_0, epu3_1, epu3_2, comb3_P_spec (env t) 61 9 9 9]
  have ec88 : (evalBitAt (env t) (.net (depthBaseId + 160)) || evalBitAt (env t) (.net (depthBaseId + 161))) =
      rippleCarry (env t) 88 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi88 t, checkLut4_sound hv ok_mAnd4 hhlo88 t,
        ec27, eG1, eP1, eG2, eP2, eG3, eP3, hhi_hlo_chain4,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15, ← rippleCarry_add (env t) 61 27]
  obtain ⟨egu4_0, epu4_0, sU4_0⟩ := checkW9Lvl4_2w_sound hv hU4_0 t ec88
  have ec97 : (evalBitAt (env t) (.net (depthBaseId + 180)) || evalBitAt (env t) (.net (depthBaseId + 181))) =
      rippleCarry (env t) 97 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi97 t, checkLut6_sound hv ok_mHlo6a hhlo97 t,
        ec27, eG1, eP1, eG2, eP2, eG3, eP3, egu4_0, epu4_0, hhi_hlo_chain5,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15,
        ← rippleCarry_add (env t) 61 27, ← rippleCarry_add (env t) 88 9]
  obtain ⟨egu4_1, epu4_1, sU4_1⟩ := checkW9Lvl4_2w_sound hv hU4_1 t ec97
  have ep3_401 : evalBitAt (env t) (.net (depthBaseId + 200)) =
      (rangeP (env t) 61 27 && rangeP (env t) 88 9 && rangeP (env t) 97 9) := by
    rw [checkLut5_sound hv ok_mAnd5 hp3_401 t, epu3_0, epu3_1, epu3_2, epu4_0, epu4_1,
        comb3_P_spec (env t) 61 9 9 9]
  have ec106 : (evalBitAt (env t) (.net (depthBaseId + 201)) || evalBitAt (env t) (.net (depthBaseId + 202))) =
      rippleCarry (env t) 106 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi106 t, checkLut6_sound hv ok_mHlo6b hhlo106 t,
        ec27, eG1, eP1, eG2, eP2, eG3, egu4_0, epu4_0, egu4_1, epu4_1, ep3_401, hhi_hlo_chain6,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15,
        ← rippleCarry_add (env t) 61 27, ← rippleCarry_add (env t) 88 9, ← rippleCarry_add (env t) 97 9]
  obtain ⟨egu4_2, epu4_2, sU4_2⟩ := checkW9Lvl4_2w_sound hv hU4_2 t ec106
  have eG4 : evalBitAt (env t) (.net (depthBaseId + 221)) = rangeG (env t) 88 27 := by
    rw [checkLut5_sound hv ok_mComb3G hG4 t, egu4_0, egu4_1, epu4_1, egu4_2, epu4_2, comb3_G_spec (env t) 88 9 9 9]
  have eP4 : evalBitAt (env t) (.net (depthBaseId + 222)) = rangeP (env t) 88 27 := by
    rw [checkLut3_sound hv ok_mAnd3 hP4 t, epu4_0, epu4_1, epu4_2, comb3_P_spec (env t) 88 9 9 9]
  have ec115 : (evalBitAt (env t) (.net (depthBaseId + 223)) || evalBitAt (env t) (.net (depthBaseId + 224))) =
      rippleCarry (env t) 115 := by
    rw [checkLut5_sound hv ok_mComb3G hhhi115 t, checkLut6_sound hv ok_mHlo6a hhlo115 t,
        ec27, eG1, eP1, eG2, eP2, eG3, eP3, eG4, eP4, hhi_hlo_chain5,
        ← rippleCarry_add (env t) 27 19, ← rippleCarry_add (env t) 46 15,
        ← rippleCarry_add (env t) 61 27, ← rippleCarry_add (env t) 88 27]
  obtain ⟨egt0, ept0, sT0⟩ := checkW9Lvl4_2w_sound hv hT0 t ec115
  have ef124 : env t 382 = fullSum (env t 126) (env t 254) (rippleCarry (env t) 124) := by
    change evalBitAt (env t) (.net 382) = _
    rw [checkLut6_sound hv ok_mSumGP2w6 hf124 t, ec115, egt0, ept0, ← rippleCarry_add (env t) 115 9]; rfl
  have ef0_125 : evalBitAt (env t) (.net (depthBaseId + 243)) =
      fullSum (env t 127) (env t 255) (rangeG (env t) 115 10) := by
    rw [checkLut5_sound hv ok_mSumC5 hf0_125 t, egt0]; rfl
  have ef125 : env t 383 = fullSum (env t 127) (env t 255) (rippleCarry (env t) 125) := by
    change evalBitAt (env t) (.net 383) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf125 t, ec115, ef0_125, ept0, rippleSum_from_f0 (env t) 115 10,
        ← rangeP_ext1 (env t) 115 9]; rfl
  have eg125 : evalBitAt (env t) (.net (depthBaseId + 244)) = rangeG (env t) 115 11 := by
    rw [checkLut5_sound hv ok_mGExt5 hg125 t, egt0]; rfl
  have ep125 : evalBitAt (env t) (.net (depthBaseId + 245)) = rangeP (env t) 115 11 := by
    rw [checkLut5_sound hv ok_mPExt5 hp125 t, ept0]; apply rangeP_ext2 (env t) 115 9
  have ef126 : env t 384 = fullSum (env t 128) (env t 256) (rippleCarry (env t) 126) := by
    change evalBitAt (env t) (.net 384) = _
    rw [checkLut6_sound hv ok_mSumGP2w6 hf126 t, ec115, eg125, ep125, ← rippleCarry_add (env t) 115 11]; rfl
  have ef0_127 : evalBitAt (env t) (.net (depthBaseId + 246)) =
      fullSum (env t 129) (env t 257) (rangeG (env t) 115 12) := by
    rw [checkLut5_sound hv ok_mSumC5 hf0_127 t, eg125]; rfl
  have ef127 : env t 385 = fullSum (env t 129) (env t 257) (rippleCarry (env t) 127) := by
    change evalBitAt (env t) (.net 385) = _
    rw [checkLut6_sound hv ok_mFX_2w6 hf127 t, ec115, ef0_127, ep125, rippleSum_from_f0 (env t) 115 12,
        ← rangeP_ext1 (env t) 115 11]; rfl
  have eg127 : evalBitAt (env t) (.net (depthBaseId + 247)) = rangeG (env t) 115 13 := by
    rw [checkLut5_sound hv ok_mGExt5 hg127 t, eg125]; rfl
  have ep126 : evalBitAt (env t) (.net (depthBaseId + 248)) = rangeP (env t) 115 12 := by
    rw [checkLut3_sound hv ok_mPExt3 hp126 t, ep125]; apply rangeP_ext1 (env t) 115 11
  have hCOut : env t 386 = rippleCarry (env t) 128 := by
    change evalBitAt (env t) (.net 386) = _
    rw [checkLut6_sound hv ok_mCout2w6 hcout t, ec115, eg127, ep126, rippleCarry_add (env t) 115 13,
        ← rangeP_ext1 (env t) 115 12]; rfl
  have sTail4 : SumOk (env t) 124 4 := by
    intro k hk
    match k with
    | 0 => simpa using ef124 | 1 => simpa using ef125
    | 2 => simpa using ef126 | 3 => simpa using ef127 | k + 4 => omega
  have sAll : SumOk (env t) 0 128 :=
    sumOk_join (sumOk_join (sumOk_join (sumOk_join (sumOk_join (sumOk_join
      (sumOk_join (sumOk_join (sumOk_join (sumOk_join (sumOk_join (sumOk_join
        (sumOk_join (sumOk_join sB0 sB1_0) sB1_1) sB1_2)
        sB2_0) sB2_1) sB2_2)
        sU3_0) sU3_1) sU3_2)
        sU4_0) sU4_1) sU4_2)
        sT0) sTail4
  have hSum : ∀ i < 128, env t (258 + i) = fullSum (env t (2 + i)) (env t (130 + i)) (rippleCarry (env t) i) := by
    intro i hi; simpa using sAll i hi
  apply adder_spec_of_sum_cout env t hSum hCOut p hp

/-! ## 8. End-to-End Unconditional `≃_sync` Theorems -/

set_option maxRecDepth 65536 in
private def adder_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_adder_base)

set_option maxRecDepth 65536 in
private def adder_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_adder_size_opt)

set_option maxRecDepth 65536 in
private def adder_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_adder_depth_opt)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
private theorem adder_base_dag_ok : checkCombDag 12 epfl_adder_base adder_base_topo = true := by decide

set_option maxHeartbeats 400000 in
set_option maxRecDepth 65536 in
private theorem adder_size_dag_ok : checkCombDag 9 epfl_adder_size_opt adder_size_topo = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
private theorem adder_depth_dag_ok : checkCombDag 12 epfl_adder_depth_opt adder_depth_topo = true := by decide

private theorem adder_size_ports_eq : epfl_adder_base.ports = epfl_adder_size_opt.ports := by rfl
private theorem adder_depth_ports_eq : epfl_adder_base.ports = epfl_adder_depth_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem adder_inputs_present :
    (List.range 256).all (fun i => epfl_adder_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem adder_spec_dep (p : Port) (hp : p ∈ epfl_adder_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_adder_base.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    adderPortSpec p st₁ = adderPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp adder_inputs_present
  have hbit : ∀ i < 256, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hCarry : ∀ n ≤ 128, rippleCarry st₁ n = rippleCarry st₂ n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rippleCarry, fullCarry]
      have hb : st₁ (130 + n) = st₂ (130 + n) := by
        simpa [show 2 + (128 + n) = 130 + n by omega] using hbit (128 + n) (by omega)
      rw [hbit n (by omega), hb, ih (by omega)]
  clear hAll hIn
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [adderPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [adderPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [adderPortSpec]
      | nil =>
        simp only [adderPortSpec, adderOutBitVal]
        by_cases h1 : 258 ≤ nid ∧ nid < 386
        · have ha := hbit (nid - 258) (by omega)
          have hb : st₁ (130 + (nid - 258)) = st₂ (130 + (nid - 258)) := by
            simpa [show 2 + (128 + (nid - 258)) = 130 + (nid - 258) by omega] using
              hbit (128 + (nid - 258)) (by omega)
          have hc := hCarry (nid - 258) (by omega)
          simp [h1.1, h1.2, ha, hb, hc]
        · by_cases h2 : nid = 386
          · subst h2; simp [hCarry 128 (by omega)]
          · simp [h1, h2]

/-- **Size-Mode Main Theorem (`epfl_adder_size_syncEquiv`):**
    The real 2,541-cell EPFL `adder` benchmark and our 129-LUT / 126-level native `$lut`
    output-recoverable-carry adder (tying the 2026 EPFL Size World Record) are unconditionally
    synchronously equivalent (`≃_sync`) over all `2²⁵⁶` inputs. -/
theorem epfl_adder_size_syncEquiv :
    epfl_adder_base.toStreamModule ≃_sync epfl_adder_size_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec adderPortSpec adder_size_ports_eq adder_base_dag_ok adder_size_dag_ok
    adder_spec_dep adder_base_spec adder_size_spec

/-- **Depth-Mode Main Theorem (`epfl_adder_depth_syncEquiv`):**
    The real 2,541-cell EPFL `adder` benchmark and our 348-LUT / 5-level native `$lut`
    prefix/carry-select adder (matching the exact 2026 EPFL Depth World Record of 5 levels)
    are unconditionally synchronously equivalent (`≃_sync`) over all `2²⁵⁶` inputs. -/
theorem epfl_adder_depth_syncEquiv :
    epfl_adder_base.toStreamModule ≃_sync epfl_adder_depth_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec adderPortSpec adder_depth_ports_eq adder_base_dag_ok adder_depth_dag_ok
    adder_spec_dep adder_base_spec adder_depth_spec

#print axioms epfl_adder_size_syncEquiv
#print axioms epfl_adder_depth_syncEquiv

end Graphiti.RTLIL.EpflAdderSizeDepthOpt
