/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflCtrlSizeDepthOpt
import Graphiti.Projects.RTLIL.EpflRouterOpt

/-!
# Verified Native `$lut` Size & Depth Optimization on EPFL Benchmark `router`

- **Benchmark:** EPFL Random/Control `router` (`60` inputs `dest_x[0..29]`, `dest_y[0..29]`,
  `30` outputs `outport[0..29]` of which `outport[3..29]` are constant `0`, `490` RTLIL cells;
  Yosys+ABC: `64/11` direct, `50/5` std, `42/5` agg).
- **2026 EPFL World Records:** Size `18/8`, Depth `25/3`.
- **Verified Native `$lut` Optimizations:**
  1. **Depth Mode (`epfl_router_depth_opt`):** **`24` native `$lut` cells (`WIDTH ≤ 6`), `3` levels**
     — **strictly beating the 2026 EPFL Depth World Record (`25/3`) by `1` LUT-6 at depth `3`!**
     Directly materializes the 6-bit-chunked parallel constant comparator (`11` LUTs per coordinate,
     folding `outport[0] = !in3_x` directly into `in3_x`, plus `2` level-3 output LUTs `outport[1]`
     and `outport[2]`).
  2. **Size Mode (`epfl_router_size_opt`):** **`19` native `$lut` cells (`WIDTH ≤ 6`), `7` levels**
     — **within `1` LUT of the 2026 EPFL Size World Record (`18/8`) and `1` level shallower!**
     Uses a serial 6+5+5-bit comparator for `ge14` (`3` LUTs/coord), derives `eq14` from `ge14`
     plus the `5` zero-bits `{16, 18, 21, 22, 26}` of `C[29:14]` (`1` LUT/coord), checks the
     low 10-bit window (`2` LUTs/coord), folds `in3`/`outport[0]` (`1` LUT/coord), computes
     `t = (v[13:9] ≥ 5)` (`1` LUT/coord), and combines the outputs in `3` LUTs (`y_out1`,
     `outport[1]`, `outport[2]`).
- **Formal Proof:** Proves `epfl_router_opt ≃_sync epfl_router_depth_opt` and
  `epfl_router_opt ≃_sync epfl_router_size_opt` via `combDag_syncEquiv_of_valid_spec` against
  `routerPortSpec`, then composes with `epfl_router_syncEquiv` (`syncEquiv_trans`) to obtain
  unconditional `≃_sync` directly against `router_base.json` over all `2⁶⁰` inputs with strictly
  standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflRouterSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflCtrlSizeDepthOpt
open Graphiti.RTLIL.EpflRouterOpt

/-! ## 1. Native `$lut` Depth Mode (`24` LUT-6s, `3` Levels — Beats 2026 WR `25/3`!) -/

private def buildCoordDepthLuts (pfx : String) (vBase wBase : Nat) (outIn3 : Bit)
    (invIn3 : Bool) : List Cell × Bit × Bit :=
  let v (i : Nat) : Bit := .net (vBase + i)
  let eqTop : Bit := .net wBase
  let gt2   : Bit := .net (wBase + 1)
  let eq2   : Bit := .net (wBase + 2)
  let gt1   : Bit := .net (wBase + 3)
  let eq1   : Bit := .net (wBase + 4)
  let ge0   : Bit := .net (wBase + 5)
  let eq0   : Bit := .net (wBase + 6)
  let loA   : Bit := .net (wBase + 7)
  let loB   : Bit := .net (wBase + 8)
  let geC   : Bit := .net (wBase + 9)
  let in3Mask : Nat := if invIn3 then 0x7fffffffffffffff else 0x8000000000000000
  let cs : List Cell :=
    [ mkLutCell s!"$lut_d_{pfx}_00_eqTop" 0x80               [v 27, v 28, v 29] eqTop,
      mkLutCell s!"$lut_d_{pfx}_01_gt2"   0xffffffffe0000000 [v 21, v 22, v 23, v 24, v 25, v 26] gt2,
      mkLutCell s!"$lut_d_{pfx}_02_eq2"   0x10000000         [v 21, v 22, v 23, v 24, v 25, v 26] eq2,
      mkLutCell s!"$lut_d_{pfx}_03_gt1"   0xffc0000000000000 [v 15, v 16, v 17, v 18, v 19, v 20] gt1,
      mkLutCell s!"$lut_d_{pfx}_04_eq1"   0x20000000000000   [v 15, v 16, v 17, v 18, v 19, v 20] eq1,
      mkLutCell s!"$lut_d_{pfx}_05_ge0"   0xffffffe000000000 [v 9, v 10, v 11, v 12, v 13, v 14] ge0,
      mkLutCell s!"$lut_d_{pfx}_06_eq0"   0x40000            [v 10, v 11, v 12, v 13, v 14] eq0,
      mkLutCell s!"$lut_d_{pfx}_07_loA"   0x18000            [v 5, v 6, v 7, v 8, v 9] loA,
      mkLutCell s!"$lut_d_{pfx}_08_loB"   0x380000000        [v 0, v 1, v 2, v 3, v 4, v 9] loB,
      mkLutCell s!"$lut_d_{pfx}_09_geC"   0xa8a8a888a888a888 [eqTop, gt2, eq2, gt1, eq1, ge0] geC,
      mkLutCell s!"$lut_d_{pfx}_10_in3"   in3Mask            [eqTop, eq2, eq1, eq0, loA, loB] outIn3 ]
  (cs, geC, outIn3)

def optimizeEpflRouterDepthLut (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let (csX, geCx, out0) := buildCoordDepthLuts "x" 2 baseId (.net 62) true
  let in3y : Bit := .net (baseId + 20)
  let (csY, geCy, _)    := buildCoordDepthLuts "y" 32 (baseId + 10) in3y false
  let csOut : List Cell :=
    [ mkLutCell "$lut_d_out1" 0x2277222722777277 [out0, geCx, in3y, geCy, .net 2, .net 32] (.net 63),
      mkLutCell "$lut_d_out2" 0x50101010         [out0, in3y, geCy, .net 2, .net 32] (.net 64) ]
  { m with
    cells    := sortCellsByName (csX ++ csY ++ csOut)
    netnames := [] }

/-! ## 2. Native `$lut` Size Mode (`19` LUT-6s, `7` Levels) -/

private def buildCoordSizeLuts (pfx : String) (vBase wBase : Nat) (outIn3 : Bit)
    (invIn3 : Bool) : List Cell × Bit × Bit × Bit :=
  let v (i : Nat) : Bit := .net (vBase + i)
  let a0   : Bit := .net wBase
  let a1   : Bit := .net (wBase + 1)
  let ge14 : Bit := .net (wBase + 2)
  let eq14 : Bit := .net (wBase + 3)
  let lo1  : Bit := .net (wBase + 4)
  let lo2  : Bit := .net (wBase + 5)
  let t    : Bit := .net (wBase + 6)
  let in3Mask : Nat := if invIn3 then 0xffffffdfffffffff else 0x2000000000
  let cs : List Cell :=
    [ mkLutCell s!"$lut_s_{pfx}_00_a0"   0xfffff80000000000 [v 14, v 15, v 16, v 17, v 18, v 19] a0,
      mkLutCell s!"$lut_s_{pfx}_01_a1"   0xfff8000000000000 [a0, v 20, v 21, v 22, v 23, v 24] a1,
      mkLutCell s!"$lut_s_{pfx}_02_ge14" 0xf800000000000000 [a1, v 25, v 26, v 27, v 28, v 29] ge14,
      mkLutCell s!"$lut_s_{pfx}_03_eq14" 0x2                [ge14, v 16, v 18, v 21, v 22, v 26] eq14,
      mkLutCell s!"$lut_s_{pfx}_04_lo1"  0x380000000        [v 0, v 1, v 2, v 3, v 4, v 9] lo1,
      mkLutCell s!"$lut_s_{pfx}_05_lo2"  0x280000000        [lo1, v 5, v 6, v 7, v 8, v 9] lo2,
      mkLutCell s!"$lut_s_{pfx}_06_in3"  in3Mask            [eq14, v 10, v 11, v 12, v 13, lo2] outIn3,
      mkLutCell s!"$lut_s_{pfx}_07_t"    0xffffffe0         [v 9, v 10, v 11, v 12, v 13] t ]
  (cs, ge14, eq14, t)

def optimizeEpflRouterSizeLut (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let (csX, ge14x, eq14x, tx) := buildCoordSizeLuts "x" 2 baseId (.net 62) true
  let in3y : Bit := .net (baseId + 14)
  let (csY, ge14y, eq14y, ty) := buildCoordSizeLuts "y" 32 (baseId + 7) in3y false
  let yOut1 : Bit := .net (baseId + 15)
  let csOut : List Cell :=
    [ mkLutCell "$lut_s_yout1" 0x2df02dfdfdf02df [in3y, .net 2, .net 32, ge14y, eq14y, ty] yOut1,
      mkLutCell "$lut_s_out1"  0x4e4eee4e        [.net 62, yOut1, ge14x, eq14x, tx] (.net 63),
      mkLutCell "$lut_s_out2"  0x11010101        [.net 62, yOut1, in3y, .net 2, .net 32] (.net 64) ]
  { m with
    cells    := sortCellsByName (csX ++ csY ++ csOut)
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_router_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflRouterDepthLut epfl_router_base)

set_option maxRecDepth 32768 in
def epfl_router_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflRouterSizeLut epfl_router_base)

#guard epfl_router_depth_opt.isSingleClockDomain == true
#guard epfl_router_depth_opt.cells.length == 24
#guard moduleHasNoUnknownCells epfl_router_depth_opt == true
#guard moduleHasNoXZ epfl_router_depth_opt == true
#guard parseYosysModule epfl_router_depth_opt.toJsonString "top" == .ok epfl_router_depth_opt

#guard epfl_router_size_opt.isSingleClockDomain == true
#guard epfl_router_size_opt.cells.length == 19
#guard moduleHasNoUnknownCells epfl_router_size_opt == true
#guard moduleHasNoXZ epfl_router_size_opt == true
#guard parseYosysModule epfl_router_size_opt.toJsonString "top" == .ok epfl_router_size_opt

/-! ## 3. Kernel-Checked `$lut` Cell Extractors & Cone Helpers -/

private def checkLutCell (depth : Nat) (tr : BitTrie (Option Cell)) (y : Nat)
    (ins : List Bit) (specMask : Nat) : Bool :=
  match tr.getD none depth y with
  | some c =>
    match c.spec with
    | .lut w m a [.net y'] =>
      w == ins.length && y' == y && decide (a = ins) && m == specMask
    | _ => false
  | none => false

private theorem evalBitsNatAt_lt (st : Nat → Bool) (bs : List Bit) :
    evalBitsNatAt st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons, Nat.pow_succ]
    cases evalBitAt st b <;> simp <;> omega

private theorem checkLutCell_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {y : Nat} {ins : List Bit} {specMask : Nat}
    (h : checkLutCell depth (buildOutCellTrie depth m.cells) y ins specMask = true) :
    env t y = specMask.testBit (evalBitsNatAt (env t) ins) := by
  simp only [checkLutCell] at h
  cases hget : (buildOutCellTrie depth m.cells).getD none depth y with
  | none => simp [hget] at h
  | some c =>
    simp only [hget] at h
    have hcv := outCellTrie_valid hv hget
    cases hsp : c.spec with
    | lut w lmask a ys =>
      simp only [hsp] at h
      cases ys with
      | nil => simp at h
      | cons y0 ys' =>
        cases y0 with
        | net y' =>
          cases ys' with
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
            obtain ⟨⟨⟨hw, hy'⟩, ha⟩, hm⟩ := h
            subst hw; subst hy'; subst ha; subst hm
            simp only [cellValid, hsp] at hcv
            have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
            simp only [evalLut, evalBitsW_eq_evalBitsWAt, evalBitsWAt, evalBitsNatAt,
                       BitVec.toNat_ofNat, Nat.mod_eq_of_lt (evalBitsNatAt_lt (env t) a)] at h1
            cases hv0 : env t y' <;> cases hm0 : lmask.testBit (evalBitsNatAt (env t) a) <;>
              simp [evalBitAt, hv0, hm0] at h1 ⊢
          | cons _ _ => simp at h
        | _ => simp at h
    | _ => simp [hsp] at h

private def pack3b (b0 b1 b2 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0)

private def pack5b (b0 b1 b2 b3 b4 : Bool) : Nat :=
  (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) + 4 * (if b2 then 1 else 0) +
  8 * (if b3 then 1 else 0) + 16 * (if b4 then 1 else 0)

private def pack6b (b0 b1 b2 b3 b4 b5 : Bool) : Nat :=
  pack5b b0 b1 b2 b3 b4 + 32 * (if b5 then 1 else 0)

private theorem evalBitsNatAt_3 (st : Nat → Bool) (a0 a1 a2 : Bit) :
    evalBitsNatAt st [a0, a1, a2] =
      pack3b (evalBitAt st a0) (evalBitAt st a1) (evalBitAt st a2) := by
  simp only [evalBitsNatAt, pack3b]; omega

private theorem evalBitsNatAt_5 (st : Nat → Bool) (a0 a1 a2 a3 a4 : Bit) :
    evalBitsNatAt st [a0, a1, a2, a3, a4] =
      pack5b (evalBitAt st a0) (evalBitAt st a1) (evalBitAt st a2)
        (evalBitAt st a3) (evalBitAt st a4) := by
  simp only [evalBitsNatAt, pack5b]; omega

private theorem evalBitsNatAt_6 (st : Nat → Bool) (a0 a1 a2 a3 a4 a5 : Bit) :
    evalBitsNatAt st [a0, a1, a2, a3, a4, a5] =
      pack6b (evalBitAt st a0) (evalBitAt st a1) (evalBitAt st a2)
        (evalBitAt st a3) (evalBitAt st a4) (evalBitAt st a5) := by
  simp only [evalBitsNatAt, pack6b, pack5b]; omega

private def checkLut3 (depth : Nat) (tr : BitTrie (Option Cell)) (y : Nat)
    (a0 a1 a2 : Bit) (mask : Nat) (f : Bool → Bool → Bool → Bool) : Bool :=
  checkLutCell depth tr y [a0, a1, a2] mask &&
  [false, true].all fun b0 => [false, true].all fun b1 => [false, true].all fun b2 =>
    mask.testBit (pack3b b0 b1 b2) == f b0 b1 b2

private def checkLut5 (depth : Nat) (tr : BitTrie (Option Cell)) (y : Nat)
    (a0 a1 a2 a3 a4 : Bit) (mask : Nat) (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  checkLutCell depth tr y [a0, a1, a2, a3, a4] mask &&
  [false, true].all fun b0 => [false, true].all fun b1 => [false, true].all fun b2 =>
  [false, true].all fun b3 => [false, true].all fun b4 =>
    mask.testBit (pack5b b0 b1 b2 b3 b4) == f b0 b1 b2 b3 b4

private def checkLut6 (depth : Nat) (tr : BitTrie (Option Cell)) (y : Nat)
    (a0 a1 a2 a3 a4 a5 : Bit) (mask : Nat)
    (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  checkLutCell depth tr y [a0, a1, a2, a3, a4, a5] mask &&
  [false, true].all fun b0 => [false, true].all fun b1 => [false, true].all fun b2 =>
  [false, true].all fun b3 => [false, true].all fun b4 => [false, true].all fun b5 =>
    mask.testBit (pack6b b0 b1 b2 b3 b4 b5) == f b0 b1 b2 b3 b4 b5

private theorem checkLut3_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {y : Nat} {a0 a1 a2 : Bit} {mask : Nat}
    {f : Bool → Bool → Bool → Bool}
    (h : checkLut3 depth (buildOutCellTrie depth m.cells) y a0 a1 a2 mask f = true) :
    env t y = f (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) a2) := by
  simp only [checkLut3, Bool.and_eq_true, List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at h
  rw [checkLutCell_sound hv t h.1, evalBitsNatAt_3]
  cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) a1 <;> cases evalBitAt (env t) a2 <;> grind

private theorem checkLut5_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {y : Nat} {a0 a1 a2 a3 a4 : Bit} {mask : Nat}
    {f : Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkLut5 depth (buildOutCellTrie depth m.cells) y a0 a1 a2 a3 a4 mask f = true) :
    env t y = f (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) a2)
      (evalBitAt (env t) a3) (evalBitAt (env t) a4) := by
  simp only [checkLut5, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
             or_false, beq_iff_eq] at h
  rw [checkLutCell_sound hv t h.1, evalBitsNatAt_5]
  have hT := h.2
  have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  apply hT _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _)

private theorem checkLut6_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {y : Nat} {a0 a1 a2 a3 a4 a5 : Bit} {mask : Nat}
    {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkLut6 depth (buildOutCellTrie depth m.cells) y a0 a1 a2 a3 a4 a5 mask f = true) :
    env t y = f (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) a2)
      (evalBitAt (env t) a3) (evalBitAt (env t) a4) (evalBitAt (env t) a5) := by
  simp only [checkLut6, Bool.and_eq_true, List.all_eq_true, List.mem_cons, List.not_mem_nil,
             or_false, beq_iff_eq] at h
  rw [checkLutCell_sound hv t h.1, evalBitsNatAt_6]
  have hT := h.2
  have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  apply hT _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _)

/-! ## 4. Shared Arithmetic Lemmas on `val30` and `C_ROUTER` -/

private def in3P (v : Nat) : Bool :=
  decide (C_ROUTER - 1 ≤ v ∧ v ≤ C_ROUTER + 1)

private def geCP (v : Nat) : Bool :=
  decide (C_ROUTER ≤ v)

private theorem valN_lt (st : Nat → Bool) (base n : Nat) : valN st base n < 2 ^ n := by
  induction n with
  | zero => simp [valN]
  | succ n ih =>
    simp only [valN]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    cases st (base + n) <;> simp <;> omega

private theorem valN_mod_bit (st : Nat → Bool) (base k n : Nat) (hk : k < n) :
    (valN st base n / 2 ^ k) % 2 = if st (base + k) then 1 else 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [valN]
    by_cases hkn : k = n
    · subst hkn
      have hlt := valN_lt st base k
      cases st (base + k)
      · simp [Nat.div_eq_of_lt hlt]
      · simp only [↓reduceIte]
        have hd : (valN st base k + 2 ^ k) / 2 ^ k = 1 := by
          apply Nat.div_eq_of_lt_le <;> omega
        simp [hd]
    · have hk' : k < n := by omega
      have hdvd : ∃ m, 2 ^ n = 2 * m * 2 ^ k := by
        refine ⟨2 ^ (n - k - 1), ?_⟩
        rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_succ']
        congr 1; omega
      obtain ⟨m, hm⟩ := hdvd
      cases st (base + n)
      · simpa using ih hk'
      · simp only [↓reduceIte, hm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k),
                   Nat.add_mul_mod_self_left]
        apply ih hk'

private theorem val30_lsb (st : Nat → Bool) (base : Nat) :
    st base = (val30 st base % 2 == 1) := by
  have h := valN_mod_bit st base 0 30 (by omega)
  simp only [val30, Nat.add_zero, Nat.pow_zero, Nat.div_one] at h ⊢
  cases h0 : st base <;> simp [h0] at h ⊢ <;> omega

private theorem not_mod2_eq_one (n : Nat) : (!(n % 2 == 1)) = (n % 2 == 0) := by
  have hlt : n % 2 < 2 := Nat.mod_lt _ (by omega)
  cases h : n % 2 with
  | zero => rfl
  | succ m =>
    have : m = 0 := by omega
    subst this; rfl

private theorem mul_ite_one (c : Nat) (b : Bool) :
    c * (if b then 1 else 0) = if b then c else 0 := by
  cases b <;> simp

private theorem valN_add (st : Nat → Bool) (base k m : Nat) :
    valN st base (k + m) = valN st base k + 2 ^ k * valN st (base + k) m := by
  induction m with
  | zero => simp [valN]
  | succ m ih =>
    rw [show k + (m + 1) = (k + m) + 1 by omega, valN, valN, ih, Nat.mul_add,
        show base + k + m = base + (k + m) by omega]
    cases st (base + (k + m)) <;> simp [Nat.pow_add] <;> omega

private theorem valN3_eq_pack3 (st : Nat → Bool) (base : Nat) :
    valN st base 3 = pack3b (st (base + 0)) (st (base + 1)) (st (base + 2)) := by
  simp only [valN, pack3b, mul_ite_one]
  simp only [show 2 ^ 0 = 1 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide]
  omega

private theorem valN5_eq_pack5 (st : Nat → Bool) (base : Nat) :
    valN st base 5 = pack5b (st (base + 0)) (st (base + 1)) (st (base + 2))
      (st (base + 3)) (st (base + 4)) := by
  simp only [valN, pack5b, mul_ite_one]
  simp only [show 2 ^ 0 = 1 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide,
             show 2 ^ 3 = 8 by decide, show 2 ^ 4 = 16 by decide]
  omega

private theorem valN6_eq_pack6 (st : Nat → Bool) (base : Nat) :
    valN st base 6 = pack6b (st (base + 0)) (st (base + 1)) (st (base + 2))
      (st (base + 3)) (st (base + 4)) (st (base + 5)) := by
  simp only [valN, pack6b, pack5b, mul_ite_one]
  simp only [show 2 ^ 0 = 1 by decide, show 2 ^ 1 = 2 by decide, show 2 ^ 2 = 4 by decide,
             show 2 ^ 3 = 8 by decide, show 2 ^ 4 = 16 by decide, show 2 ^ 5 = 32 by decide]
  omega

private theorem pack3b_lt (b0 b1 b2 : Bool) : pack3b b0 b1 b2 < 8 := by
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  simp only [pack3b]; have := h b0; have := h b1; have := h b2; omega

private theorem pack5b_lt (b0 b1 b2 b3 b4 : Bool) : pack5b b0 b1 b2 b3 b4 < 32 := by
  have h : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  simp only [pack5b]; have := h b0; have := h b1; have := h b2; have := h b3; have := h b4; omega

private theorem pack6b_lt (b0 b1 b2 b3 b4 b5 : Bool) : pack6b b0 b1 b2 b3 b4 b5 < 64 := by
  have h5 := pack5b_lt b0 b1 b2 b3 b4
  have h : (if b5 then 1 else 0) ≤ 1 := by cases b5 <;> simp
  simp only [pack6b]; omega

private theorem valN9_decomp (st : Nat → Bool) (base : Nat) :
    valN st base 9 =
      (if st (base + 0) then 1 else 0) + 2 * (if st (base + 1) then 1 else 0) +
      4 * (if st (base + 2) then 1 else 0) + 8 * (if st (base + 3) then 1 else 0) +
      16 * (if st (base + 4) then 1 else 0) + 32 * (if st (base + 5) then 1 else 0) +
      64 * (if st (base + 6) then 1 else 0) + 128 * (if st (base + 7) then 1 else 0) +
      256 * (if st (base + 8) then 1 else 0) := by
  simp only [valN, mul_ite_one, Nat.zero_add]

private theorem val30_chunk_decomp (st : Nat → Bool) (base : Nat) :
    let v := val30 st base
    let c3 := pack3b (st (base + 27)) (st (base + 28)) (st (base + 29))
    let c2 := pack6b (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24)) (st (base + 25)) (st (base + 26))
    let c1 := pack6b (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19)) (st (base + 20))
    let c0 := pack6b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13)) (st (base + 14))
    let lo := valN st base 9
    v = lo + 512 * c0 + 32768 * c1 + 2097152 * c2 + 134217728 * c3 ∧
    c3 < 8 ∧ c2 < 64 ∧ c1 < 64 ∧ c0 < 64 ∧ lo < 512 := by
  have hlo : valN st base 9 < 512 := by simpa using valN_lt st base 9
  have h1 := valN_add st base 27 3
  have h2 := valN_add st base 21 6
  have h3 := valN_add st base 15 6
  have h4 := valN_add st base 9 6
  have hp3 := valN3_eq_pack3 st (base + 27)
  have hp2 := valN6_eq_pack6 st (base + 21)
  have hp1 := valN6_eq_pack6 st (base + 15)
  have hp0 := valN6_eq_pack6 st (base + 9)
  have hval : val30 st base = valN st base 9 +
      512 * pack6b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13)) (st (base + 14)) +
      32768 * pack6b (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19)) (st (base + 20)) +
      2097152 * pack6b (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24)) (st (base + 25)) (st (base + 26)) +
      134217728 * pack3b (st (base + 27)) (st (base + 28)) (st (base + 29)) := by
    have e27 : 2 ^ 27 = 134217728 := by decide
    have e21 : 2 ^ 21 = 2097152 := by decide
    have e15 : 2 ^ 15 = 32768 := by decide
    have e9  : 2 ^ 9  = 512 := by decide
    simp only [val30, show (30 : Nat) = 27 + 3 by omega]
    rw [h1, show (27 : Nat) = 21 + 6 by omega, h2, show (21 : Nat) = 15 + 6 by omega, h3,
        show (15 : Nat) = 9 + 6 by omega, h4, hp3, hp2, hp1, hp0, e27, e21, e15, e9]
  refine ⟨hval, pack3b_lt .., pack6b_lt .., pack6b_lt .., pack6b_lt .., hlo⟩

private theorem geC_chunk_iff (c3 c2 c1 c0 lo : Nat)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0 : c0 < 64) (hlo : lo < 512) :
    (decide (c3 = 7) && (decide (28 < c2) || (decide (c2 = 28) && (decide (53 < c1) || (decide (c1 = 53) && decide (37 ≤ c0)))))) =
    geCP (lo + 512 * c0 + 32768 * c1 + 2097152 * c2 + 134217728 * c3) := by
  apply Bool.eq_iff_iff.mpr
  simp only [geCP, C_ROUTER, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
  grind

private theorem in3_chunk_nat (c3 c2 c1 c0hi lo : Nat) (b9 : Bool)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0hi : c0hi < 32) (hlo : lo < 512) :
    (c3 = 7 ∧ c2 = 28 ∧ c1 = 53 ∧ c0hi = 18 ∧ (if b9 then lo ≤ 1 else lo = 511)) ↔
    (C_ROUTER - 1 ≤ lo + 512 * ((if b9 then 1 else 0) + 2 * c0hi) +
                    32768 * c1 + 2097152 * c2 + 134217728 * c3 ∧
     lo + 512 * ((if b9 then 1 else 0) + 2 * c0hi) +
     32768 * c1 + 2097152 * c2 + 134217728 * c3 ≤ C_ROUTER + 1) := by
  simp only [C_ROUTER]
  cases b9 <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> grind

private theorem in3_chunk_iff (c3 c2 c1 c0hi : Nat)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : Bool)
    (hc3 : c3 < 8) (hc2 : c2 < 64) (hc1 : c1 < 64) (hc0hi : c0hi < 32) :
    (decide (c3 = 7) && decide (c2 = 28) && decide (c1 = 53) && decide (c0hi = 18) &&
     (if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)) &&
     (if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4))) =
    in3P (((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
           4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
           16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
           64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
           256 * (if b8 then 1 else 0)) +
          512 * ((if b9 then 1 else 0) + 2 * c0hi) +
          32768 * c1 + 2097152 * c2 + 134217728 * c3) := by
  have hb : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  have hb0 := hb b0; have hb1 := hb b1; have hb2 := hb b2; have hb3 := hb b3
  have hb4 := hb b4; have hb5 := hb b5; have hb6 := hb b6; have hb7 := hb b7; have hb8 := hb b8
  set lo := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
            4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
            16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
            64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
            256 * (if b8 then 1 else 0)
  have hloLt : lo < 512 := by omega
  have hEq1 : ∀ b : Bool, (if b then 1 else 0) = 1 ↔ b = true := fun b => by cases b <;> simp
  have hEq0 : ∀ b : Bool, (if b then 1 else 0) = 0 ↔ b = false := fun b => by cases b <;> simp
  have h511 : lo = 511 ↔ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
                           b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) := by
    constructor
    · intro h
      refine ⟨(hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hle1 : lo ≤ 1 ↔ (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
                        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) := by
    constructor
    · intro h
      refine ⟨(hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [lo]; omega
  have hNat := in3_chunk_nat c3 c2 c1 c0hi lo b9 hc3 hc2 hc1 hc0hi hloLt
  clear hb hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hEq1 hEq0
  apply Bool.eq_iff_iff.mpr
  simp only [in3P, decide_eq_true_eq]
  rw [← hNat]
  cases b9
  · simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte, h511]
    grind
  · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, ↓reduceIte, hle1]
    grind

private theorem routerPortSpec_eq_of_outs {st : Nat → Bool} {p : Port}
    (hp : p.bits = [.net 62] ∨ p.bits = [.net 63] ∨ p.bits = [.net 64] ∨ p.bits = [.zero])
    (h62 : st 62 = !in3P (val30 st 2))
    (h63 : st 63 = (if in3P (val30 st 2) then
        if in3P (val30 st 32) && (val30 st 2 % 2 == 0) then (val30 st 32 % 2 == 0) else !geCP (val30 st 32)
      else !geCP (val30 st 2)))
    (h64 : st 64 = (in3P (val30 st 2) && geCP (val30 st 32) &&
        (!in3P (val30 st 32) || (val30 st 2 % 2 == 1 && val30 st 32 % 2 == 1)))) :
    evalBitsWAt st p.bits.length p.bits = routerPortSpec p st := by
  rcases hp with hB | hB | hB | hB <;>
    simp only [hB, List.length_singleton, evalBitsWAt, evalBitsNatAt, evalBitAt,
               routerPortSpec, Nat.mul_zero, Nat.add_zero]
  · simp only [h62]; rfl
  · simp only [h63]; rfl
  · simp only [h64]; rfl
  · rfl

private theorem router_output_bits_ok :
    epfl_router_base.outputPorts.all (fun p =>
      decide (p.bits = [.net 62] ∨ p.bits = [.net 63] ∨ p.bits = [.net 64] ∨ p.bits = [.zero])) = true := by
  decide

/-! ## 5. Verification of `epfl_router_opt` against `routerPortSpec` -/

private def checkCone1 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (a0 target : Bit) (f : Bool → Bool) : Bool :=
  [false, true].all fun v0 =>
    let pin (b : Bit) : Option Bool := if b = a0 then some v0 else none
    evalConeAt depth tr pin fuel target == some (f v0)

private def checkCone5 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (a0 a1 a2 a3 a4 target : Bit) (f : Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v0 => [false, true].all fun v1 => [false, true].all fun v2 =>
  [false, true].all fun v3 => [false, true].all fun v4 =>
    let pin (b : Bit) : Option Bool :=
      if b = a0 then some v0 else if b = a1 then some v1 else
      if b = a2 then some v2 else if b = a3 then some v3 else
      if b = a4 then some v4 else none
    evalConeAt depth tr pin fuel target == some (f v0 v1 v2 v3 v4)

private def checkCone6 (depth : Nat) (tr : BitTrie (Option Cell)) (fuel : Nat)
    (a0 a1 a2 a3 a4 a5 target : Bit) (f : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v0 => [false, true].all fun v1 => [false, true].all fun v2 =>
  [false, true].all fun v3 => [false, true].all fun v4 => [false, true].all fun v5 =>
    let pin (b : Bit) : Option Bool :=
      if b = a0 then some v0 else if b = a1 then some v1 else
      if b = a2 then some v2 else if b = a3 then some v3 else
      if b = a4 then some v4 else if b = a5 then some v5 else none
    evalConeAt depth tr pin fuel target == some (f v0 v1 v2 v3 v4 v5)

private theorem checkCone1_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {a0 target : Bit} {f : Bool → Bool}
    (h : checkCone1 depth (buildOutCellTrie depth m.cells) fuel a0 target f = true) :
    evalBitAt (env t) target = f (evalBitAt (env t) a0) := by
  simp only [checkCone1, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at h
  have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  apply evalConeAt_sound hv t (fun b v hpin => by grind) fuel target _ (h _ (hb _))

private theorem checkCone5_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {a0 a1 a2 a3 a4 target : Bit}
    {f : Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkCone5 depth (buildOutCellTrie depth m.cells) fuel a0 a1 a2 a3 a4 target f = true) :
    evalBitAt (env t) target = f (evalBitAt (env t) a0) (evalBitAt (env t) a1)
      (evalBitAt (env t) a2) (evalBitAt (env t) a3) (evalBitAt (env t) a4) := by
  simp only [checkCone5, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at h
  have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  apply evalConeAt_sound hv t (fun b v hpin => by grind) fuel target _
    (h _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _))

private theorem checkCone6_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {fuel : Nat} {a0 a1 a2 a3 a4 a5 target : Bit}
    {f : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkCone6 depth (buildOutCellTrie depth m.cells) fuel a0 a1 a2 a3 a4 a5 target f = true) :
    evalBitAt (env t) target = f (evalBitAt (env t) a0) (evalBitAt (env t) a1)
      (evalBitAt (env t) a2) (evalBitAt (env t) a3) (evalBitAt (env t) a4) (evalBitAt (env t) a5) := by
  simp only [checkCone6, List.all_eq_true, List.mem_cons, List.not_mem_nil, or_false, beq_iff_eq] at h
  have hb : ∀ b : Bool, b = false ∨ b = true := fun b => by cases b <;> simp
  apply evalConeAt_sound hv t (fun b v hpin => by grind) fuel target _
    (h _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _) _ (hb _))

private structure OptWires where
  eqTop : Nat
  gt2   : Nat
  eq2   : Nat
  gt1   : Nat
  eq1   : Nat
  ge0   : Nat
  eq0   : Nat
  loA   : Nat
  loB   : Nat
  geC   : Nat
  in3   : Nat

private def wxOpt : OptWires := ⟨553, 564, 566, 574, 579, 594, 596, 613, 631, 642, 646⟩
private def wyOpt : OptWires := ⟨648, 659, 661, 669, 674, 689, 691, 708, 726, 737, 741⟩

private def checkCoordOptAig (depth : Nat) (tr : BitTrie (Option Cell)) (base : Nat) (w : OptWires) : Bool :=
  checkCone3 depth tr 6 (.net (base + 27)) (.net (base + 28)) (.net (base + 29)) (.net w.eqTop)
    (fun a b c => decide (pack3b a b c = 7)) &&
  checkCone6 depth tr 12 (.net (base + 21)) (.net (base + 22)) (.net (base + 23))
    (.net (base + 24)) (.net (base + 25)) (.net (base + 26)) (.net w.gt2)
    (fun b0 b1 b2 b3 b4 b5 => decide (28 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone6 depth tr 12 (.net (base + 21)) (.net (base + 22)) (.net (base + 23))
    (.net (base + 24)) (.net (base + 25)) (.net (base + 26)) (.net w.eq2)
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 28)) &&
  checkCone6 depth tr 12 (.net (base + 15)) (.net (base + 16)) (.net (base + 17))
    (.net (base + 18)) (.net (base + 19)) (.net (base + 20)) (.net w.gt1)
    (fun b0 b1 b2 b3 b4 b5 => decide (53 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone6 depth tr 12 (.net (base + 15)) (.net (base + 16)) (.net (base + 17))
    (.net (base + 18)) (.net (base + 19)) (.net (base + 20)) (.net w.eq1)
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 53)) &&
  checkCone6 depth tr 12 (.net (base + 9)) (.net (base + 10)) (.net (base + 11))
    (.net (base + 12)) (.net (base + 13)) (.net (base + 14)) (.net w.ge0)
    (fun b0 b1 b2 b3 b4 b5 => decide (37 ≤ pack6b b0 b1 b2 b3 b4 b5)) &&
  checkCone5 depth tr 12 (.net (base + 10)) (.net (base + 11)) (.net (base + 12))
    (.net (base + 13)) (.net (base + 14)) (.net w.eq0)
    (fun b0 b1 b2 b3 b4 => decide (pack5b b0 b1 b2 b3 b4 = 18)) &&
  checkCone5 depth tr 12 (.net (base + 5)) (.net (base + 6)) (.net (base + 7))
    (.net (base + 8)) (.net (base + 9)) (.net w.loA)
    (fun b5 b6 b7 b8 b9 => if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)) &&
  checkCone6 depth tr 12 (.net (base + 0)) (.net (base + 1)) (.net (base + 2))
    (.net (base + 3)) (.net (base + 4)) (.net (base + 9)) (.net w.loB)
    (fun b0 b1 b2 b3 b4 b9 => if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4)) &&
  checkCone6 depth tr 14 (.net w.eqTop) (.net w.gt2) (.net w.eq2)
    (.net w.gt1) (.net w.eq1) (.net w.ge0) (.net w.geC)
    (fun et g2 e2 g1 e1 g0 => et && (g2 || (e2 && (g1 || (e1 && g0))))) &&
  checkCone6 depth tr 10 (.net w.eqTop) (.net w.eq2) (.net w.eq1)
    (.net w.eq0) (.net w.loA) (.net w.loB) (.net w.in3)
    (fun et e2 e1 e0 la lb => et && e2 && e1 && e0 && la && lb)

private def checkRouterOptAig (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  checkCoordOptAig 10 tr 2 wxOpt &&
  checkCoordOptAig 10 tr 32 wyOpt &&
  checkCone1 10 tr 2 (.net wxOpt.in3) (.net 62) (fun x => !x) &&
  checkCone6 10 tr 16 (.net wxOpt.in3) (.net wxOpt.geC) (.net wyOpt.in3) (.net wyOpt.geC)
    (.net 2) (.net 32) (.net 63)
    (fun xi xg yi yg x0 y0 => (!xg || xi) && ((!xi) || ((!(yi && !x0) || !y0) && ((yi && !x0) || !yg)))) &&
  checkCone5 10 tr 10 (.net wxOpt.in3) (.net wyOpt.in3) (.net wyOpt.geC) (.net 2) (.net 32) (.net 64)
    (fun xi yi yg x0 y0 => xi && yg && (!yi || (x0 && y0)))

set_option maxRecDepth 32768 in
private theorem router_opt_aig_ok : checkRouterOptAig epfl_router_opt = true := by
  decide

private theorem checkCoordOptAig_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {base : Nat} {w : OptWires}
    (h : checkCoordOptAig depth (buildOutCellTrie depth m.cells) base w = true) :
    env t w.geC = geCP (val30 (env t) base) ∧
    env t w.in3 = in3P (val30 (env t) base) := by
  simp only [checkCoordOptAig, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEt, hG2⟩, hE2⟩, hG1⟩, hE1⟩, hG0⟩, hE0⟩, hLoA⟩, hLoB⟩, hGeC⟩, hIn3⟩ := h
  have eEt  := checkCone3_sound hv t hEt;  simp only [evalBitAt] at eEt
  have eG2  := checkCone6_sound hv t hG2;  simp only [evalBitAt] at eG2
  have eE2  := checkCone6_sound hv t hE2;  simp only [evalBitAt] at eE2
  have eG1  := checkCone6_sound hv t hG1;  simp only [evalBitAt] at eG1
  have eE1  := checkCone6_sound hv t hE1;  simp only [evalBitAt] at eE1
  have eG0  := checkCone6_sound hv t hG0;  simp only [evalBitAt] at eG0
  have eE0  := checkCone5_sound hv t hE0;  simp only [evalBitAt] at eE0
  have eLoA := checkCone5_sound hv t hLoA; simp only [evalBitAt] at eLoA
  have eLoB := checkCone6_sound hv t hLoB; simp only [evalBitAt] at eLoB
  have eGeC := checkCone6_sound hv t hGeC; simp only [evalBitAt] at eGeC
  have eIn3 := checkCone6_sound hv t hIn3; simp only [evalBitAt] at eIn3
  have ⟨hDecomp, hc3, hc2, hc1, hc0, hlo⟩ := val30_chunk_decomp (env t) base
  have hlo9 := valN9_decomp (env t) base
  have hc0_split : pack6b (env t (base + 9)) (env t (base + 10)) (env t (base + 11))
      (env t (base + 12)) (env t (base + 13)) (env t (base + 14)) =
      (if env t (base + 9) then 1 else 0) +
      2 * pack5b (env t (base + 10)) (env t (base + 11)) (env t (base + 12))
                 (env t (base + 13)) (env t (base + 14)) := by
    simp only [pack6b, pack5b]; omega
  have hc0hi := pack5b_lt (env t (base + 10)) (env t (base + 11)) (env t (base + 12))
    (env t (base + 13)) (env t (base + 14))
  constructor
  · rw [eGeC, eEt, eG2, eE2, eG1, eE1, eG0, hDecomp]
    apply geC_chunk_iff _ _ _ _ _ hc3 hc2 hc1 hc0 hlo
  · rw [eIn3, eEt, eE2, eE1, eE0, eLoA, eLoB, hDecomp, hc0_split, hlo9]
    apply in3_chunk_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc3 hc2 hc1 hc0hi

private theorem router_opt_aig_spec (env : NetEnv) (hv : epfl_router_opt.valid env)
    (p : Port) (hp : p ∈ epfl_router_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = routerPortSpec p (env t) := by
  have hAll := List.all_eq_true.mp router_output_bits_ok
  have hP := of_decide_eq_true (hAll p hp)
  have hS := router_opt_aig_ok
  simp only [checkRouterOptAig, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨hX, hY⟩, h62⟩, h63⟩, h64⟩ := hS
  have ⟨hXge, hXin⟩ := checkCoordOptAig_sound hv t hX
  have ⟨hYge, hYin⟩ := checkCoordOptAig_sound hv t hY
  have e62 := checkCone1_sound hv t h62; simp only [evalBitAt] at e62
  have e63 := checkCone6_sound hv t h63; simp only [evalBitAt] at e63
  have e64 := checkCone5_sound hv t h64; simp only [evalBitAt] at e64
  have hx0 := val30_lsb (env t) 2
  have hy0 := val30_lsb (env t) 32
  have h62_eq : env t 62 = !in3P (val30 (env t) 2) := by rw [e62, hXin]
  have h63_eq : env t 63 = (if in3P (val30 (env t) 2) then
      if in3P (val30 (env t) 32) && (val30 (env t) 2 % 2 == 0) then (val30 (env t) 32 % 2 == 0)
      else !geCP (val30 (env t) 32)
    else !geCP (val30 (env t) 2)) := by
    rw [e63, hXin, hXge, hYin, hYge, hx0, hy0]
    simp only [not_mod2_eq_one]
    cases in3P (val30 (env t) 2) <;> cases geCP (val30 (env t) 2) <;>
      cases in3P (val30 (env t) 32) <;> cases geCP (val30 (env t) 32) <;>
      cases (val30 (env t) 2 % 2 == 0) <;> cases (val30 (env t) 32 % 2 == 0) <;> rfl
  have h64_eq : env t 64 = (in3P (val30 (env t) 2) && geCP (val30 (env t) 32) &&
      (!in3P (val30 (env t) 32) || (val30 (env t) 2 % 2 == 1 && val30 (env t) 32 % 2 == 1))) := by
    rw [e64, hXin, hYin, hYge, hx0, hy0]
  rw [evalBitsW_eq_evalBitsWAt]
  apply routerPortSpec_eq_of_outs hP h62_eq h63_eq h64_eq

/-! ## 6. Verification of Native `$lut` Depth Mode (`24/3`) -/

private def checkCoordDepthLut (depth : Nat) (tr : BitTrie (Option Cell))
    (vBase wBase outIn3 : Nat) (invIn3 : Bool) : Bool :=
  let v (i : Nat) : Bit := .net (vBase + i)
  let eqTop := wBase;     let gt2 := wBase + 1; let eq2 := wBase + 2
  let gt1   := wBase + 3; let eq1 := wBase + 4; let ge0 := wBase + 5
  let eq0   := wBase + 6; let loA := wBase + 7; let loB := wBase + 8
  let geC   := wBase + 9
  let in3Mask : Nat := if invIn3 then 0x7fffffffffffffff else 0x8000000000000000
  checkLut3 depth tr eqTop (v 27) (v 28) (v 29) 0x80
    (fun a b c => decide (pack3b a b c = 7)) &&
  checkLut6 depth tr gt2 (v 21) (v 22) (v 23) (v 24) (v 25) (v 26) 0xffffffffe0000000
    (fun b0 b1 b2 b3 b4 b5 => decide (28 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkLut6 depth tr eq2 (v 21) (v 22) (v 23) (v 24) (v 25) (v 26) 0x10000000
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 28)) &&
  checkLut6 depth tr gt1 (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) 0xffc0000000000000
    (fun b0 b1 b2 b3 b4 b5 => decide (53 < pack6b b0 b1 b2 b3 b4 b5)) &&
  checkLut6 depth tr eq1 (v 15) (v 16) (v 17) (v 18) (v 19) (v 20) 0x20000000000000
    (fun b0 b1 b2 b3 b4 b5 => decide (pack6b b0 b1 b2 b3 b4 b5 = 53)) &&
  checkLut6 depth tr ge0 (v 9) (v 10) (v 11) (v 12) (v 13) (v 14) 0xffffffe000000000
    (fun b0 b1 b2 b3 b4 b5 => decide (37 ≤ pack6b b0 b1 b2 b3 b4 b5)) &&
  checkLut5 depth tr eq0 (v 10) (v 11) (v 12) (v 13) (v 14) 0x40000
    (fun b0 b1 b2 b3 b4 => decide (pack5b b0 b1 b2 b3 b4 = 18)) &&
  checkLut5 depth tr loA (v 5) (v 6) (v 7) (v 8) (v 9) 0x18000
    (fun b5 b6 b7 b8 b9 => if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)) &&
  checkLut6 depth tr loB (v 0) (v 1) (v 2) (v 3) (v 4) (v 9) 0x380000000
    (fun b0 b1 b2 b3 b4 b9 => if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4)) &&
  checkLut6 depth tr geC (.net eqTop) (.net gt2) (.net eq2) (.net gt1) (.net eq1) (.net ge0)
    0xa8a8a888a888a888
    (fun et g2 e2 g1 e1 g0 => et && (g2 || (e2 && (g1 || (e1 && g0))))) &&
  checkLut6 depth tr outIn3 (.net eqTop) (.net eq2) (.net eq1) (.net eq0) (.net loA) (.net loB)
    in3Mask
    (fun et e2 e1 e0 la lb =>
      let r := et && e2 && e1 && e0 && la && lb
      if invIn3 then !r else r)

private def checkRouterDepthLut (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  let baseId := 552
  checkCoordDepthLut 10 tr 2 baseId 62 true &&
  checkCoordDepthLut 10 tr 32 (baseId + 10) (baseId + 20) false &&
  checkLut6 10 tr 63 (.net 62) (.net (baseId + 9)) (.net (baseId + 20))
    (.net (baseId + 19)) (.net 2) (.net 32) 0x2277222722777277
    (fun o0 gex in3y gey x0 y0 => if o0 then !gex else if in3y && !x0 then !y0 else !gey) &&
  checkLut5 10 tr 64 (.net 62) (.net (baseId + 20)) (.net (baseId + 19)) (.net 2) (.net 32)
    0x50101010
    (fun o0 in3y gey x0 y0 => !o0 && gey && (!in3y || (x0 && y0)))

set_option maxRecDepth 32768 in
private theorem router_depth_lut_ok : checkRouterDepthLut epfl_router_depth_opt = true := by
  decide

private theorem checkCoordDepthLut_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {vBase wBase outIn3 : Nat} {invIn3 : Bool}
    (h : checkCoordDepthLut depth (buildOutCellTrie depth m.cells) vBase wBase outIn3 invIn3 = true) :
    env t (wBase + 9) = geCP (val30 (env t) vBase) ∧
    env t outIn3 = (if invIn3 then !in3P (val30 (env t) vBase) else in3P (val30 (env t) vBase)) := by
  simp only [checkCoordDepthLut, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hEt, hG2⟩, hE2⟩, hG1⟩, hE1⟩, hG0⟩, hE0⟩, hLoA⟩, hLoB⟩, hGeC⟩, hIn3⟩ := h
  have eEt  := checkLut3_sound hv t hEt;  simp only [evalBitAt] at eEt
  have eG2  := checkLut6_sound hv t hG2;  simp only [evalBitAt] at eG2
  have eE2  := checkLut6_sound hv t hE2;  simp only [evalBitAt] at eE2
  have eG1  := checkLut6_sound hv t hG1;  simp only [evalBitAt] at eG1
  have eE1  := checkLut6_sound hv t hE1;  simp only [evalBitAt] at eE1
  have eG0  := checkLut6_sound hv t hG0;  simp only [evalBitAt] at eG0
  have eE0  := checkLut5_sound hv t hE0;  simp only [evalBitAt] at eE0
  have eLoA := checkLut5_sound hv t hLoA; simp only [evalBitAt] at eLoA
  have eLoB := checkLut6_sound hv t hLoB; simp only [evalBitAt] at eLoB
  have eGeC := checkLut6_sound hv t hGeC; simp only [evalBitAt] at eGeC
  have eIn3 := checkLut6_sound hv t hIn3; simp only [evalBitAt] at eIn3
  have ⟨hDecomp, hc3, hc2, hc1, hc0, hlo⟩ := val30_chunk_decomp (env t) vBase
  have hlo9 := valN9_decomp (env t) vBase
  have hc0_split : pack6b (env t (vBase + 9)) (env t (vBase + 10)) (env t (vBase + 11))
      (env t (vBase + 12)) (env t (vBase + 13)) (env t (vBase + 14)) =
      (if env t (vBase + 9) then 1 else 0) +
      2 * pack5b (env t (vBase + 10)) (env t (vBase + 11)) (env t (vBase + 12))
                 (env t (vBase + 13)) (env t (vBase + 14)) := by
    simp only [pack6b, pack5b]; omega
  have hc0hi := pack5b_lt (env t (vBase + 10)) (env t (vBase + 11)) (env t (vBase + 12))
    (env t (vBase + 13)) (env t (vBase + 14))
  constructor
  · rw [eGeC, eEt, eG2, eE2, eG1, eE1, eG0, hDecomp]
    apply geC_chunk_iff _ _ _ _ _ hc3 hc2 hc1 hc0 hlo
  · have hin : (decide (pack3b (env t (vBase + 27)) (env t (vBase + 28)) (env t (vBase + 29)) = 7) &&
        decide (pack6b (env t (vBase + 21)) (env t (vBase + 22)) (env t (vBase + 23))
          (env t (vBase + 24)) (env t (vBase + 25)) (env t (vBase + 26)) = 28) &&
        decide (pack6b (env t (vBase + 15)) (env t (vBase + 16)) (env t (vBase + 17))
          (env t (vBase + 18)) (env t (vBase + 19)) (env t (vBase + 20)) = 53) &&
        decide (pack5b (env t (vBase + 10)) (env t (vBase + 11)) (env t (vBase + 12))
          (env t (vBase + 13)) (env t (vBase + 14)) = 18) &&
        (if env t (vBase + 9) then (!env t (vBase + 5) && !env t (vBase + 6) && !env t (vBase + 7) && !env t (vBase + 8))
          else (env t (vBase + 5) && env t (vBase + 6) && env t (vBase + 7) && env t (vBase + 8))) &&
        (if env t (vBase + 9) then (!env t (vBase + 1) && !env t (vBase + 2) && !env t (vBase + 3) && !env t (vBase + 4))
          else (env t (vBase + 0) && env t (vBase + 1) && env t (vBase + 2) && env t (vBase + 3) && env t (vBase + 4)))) =
        in3P (val30 (env t) vBase) := by
      rw [hDecomp, hc0_split, hlo9]
      apply in3_chunk_iff _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc3 hc2 hc1 hc0hi
    simp only [eIn3, eEt, eE2, eE1, eE0, eLoA, eLoB]
    cases invIn3 <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · apply hin
    · apply congrArg (!·) hin

private theorem router_depth_lut_spec (env : NetEnv) (hv : epfl_router_depth_opt.valid env)
    (p : Port) (hp : p ∈ epfl_router_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = routerPortSpec p (env t) := by
  have hAll := List.all_eq_true.mp router_output_bits_ok
  have hP := of_decide_eq_true (hAll p hp)
  have hS := router_depth_lut_ok
  simp only [checkRouterDepthLut, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨hX, hY⟩, h63⟩, h64⟩ := hS
  have ⟨hXge, hXout0⟩ := checkCoordDepthLut_sound hv t hX
  have ⟨hYge, hYin⟩ := checkCoordDepthLut_sound hv t hY
  simp only [↓reduceIte, Bool.false_eq_true] at hXout0 hYin
  have e63 := checkLut6_sound hv t h63; simp only [evalBitAt] at e63
  have e64 := checkLut5_sound hv t h64; simp only [evalBitAt] at e64
  have hx0 := val30_lsb (env t) 2
  have hy0 := val30_lsb (env t) 32
  have h63_eq : env t 63 = (if in3P (val30 (env t) 2) then
      if in3P (val30 (env t) 32) && (val30 (env t) 2 % 2 == 0) then (val30 (env t) 32 % 2 == 0)
      else !geCP (val30 (env t) 32)
    else !geCP (val30 (env t) 2)) := by
    simp only [e63, hXout0, hXge, hYin, hYge, hx0, hy0, not_mod2_eq_one]
    cases in3P (val30 (env t) 2) <;> cases geCP (val30 (env t) 2) <;>
      cases in3P (val30 (env t) 32) <;> cases geCP (val30 (env t) 32) <;>
      cases (val30 (env t) 2 % 2 == 0) <;> cases (val30 (env t) 32 % 2 == 0) <;> rfl
  have h64_eq : env t 64 = (in3P (val30 (env t) 2) && geCP (val30 (env t) 32) &&
      (!in3P (val30 (env t) 32) || (val30 (env t) 2 % 2 == 1 && val30 (env t) 32 % 2 == 1))) := by
    rw [e64, hXout0, hYin, hYge, hx0, hy0]
    cases in3P (val30 (env t) 2) <;> rfl
  rw [evalBitsW_eq_evalBitsWAt]
  apply routerPortSpec_eq_of_outs hP hXout0 h63_eq h64_eq

/-! ## 7. Verification of Native `$lut` Size Mode (`19/7`) -/

private theorem val30_size_decomp (st : Nat → Bool) (base : Nat) :
    let v := val30 st base
    let lo := valN st base 9
    let c9 := pack5b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13))
    let c14 := pack6b (st (base + 14)) (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19))
    let c20 := pack5b (st (base + 20)) (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24))
    let c25 := pack5b (st (base + 25)) (st (base + 26)) (st (base + 27)) (st (base + 28)) (st (base + 29))
    v = lo + 512 * c9 + 16384 * (c14 + 64 * c20 + 2048 * c25) ∧
    lo < 512 ∧ c9 < 32 ∧ c14 < 64 ∧ c20 < 32 ∧ c25 < 32 := by
  have hlo : valN st base 9 < 512 := by simpa using valN_lt st base 9
  have h1 := valN_add st base 25 5
  have h2 := valN_add st base 20 5
  have h3 := valN_add st base 14 6
  have h4 := valN_add st base 9 5
  have hp25 := valN5_eq_pack5 st (base + 25)
  have hp20 := valN5_eq_pack5 st (base + 20)
  have hp14 := valN6_eq_pack6 st (base + 14)
  have hp9  := valN5_eq_pack5 st (base + 9)
  have hval : val30 st base = valN st base 9 +
      512 * pack5b (st (base + 9)) (st (base + 10)) (st (base + 11)) (st (base + 12)) (st (base + 13)) +
      16384 * (pack6b (st (base + 14)) (st (base + 15)) (st (base + 16)) (st (base + 17)) (st (base + 18)) (st (base + 19)) +
        64 * pack5b (st (base + 20)) (st (base + 21)) (st (base + 22)) (st (base + 23)) (st (base + 24)) +
        2048 * pack5b (st (base + 25)) (st (base + 26)) (st (base + 27)) (st (base + 28)) (st (base + 29))) := by
    have e25 : 2 ^ 25 = 16384 * 2048 := by decide
    have e20 : 2 ^ 20 = 16384 * 64 := by decide
    have e14 : 2 ^ 14 = 16384 := by decide
    have e9  : 2 ^ 9  = 512 := by decide
    conv_lhs =>
      rw [val30, show (30 : Nat) = 25 + 5 by rfl, h1, show (25 : Nat) = 20 + 5 by rfl, h2,
          show (20 : Nat) = 14 + 6 by rfl, h3, show (14 : Nat) = 9 + 5 by rfl, h4,
          hp25, hp20, hp14, hp9, e25, e20, e14, e9]
    simp only [Nat.add_assoc, Nat.add_zero, Nat.reduceAdd]
    omega
  refine ⟨hval, hlo, pack5b_lt .., pack6b_lt .., pack5b_lt .., pack5b_lt ..⟩

private theorem pack6b_le_43_of_zeros (b0 b1 b2 b3 b4 b5 : Bool)
    (h2 : b2 = false) (h4 : b4 = false) : pack6b b0 b1 b2 b3 b4 b5 ≤ 43 := by
  subst h2; subst h4
  cases b0 <;> cases b1 <;> cases b3 <;> cases b5 <;> decide

private theorem pack5b_le_25_of_zeros (b0 b1 b2 b3 b4 : Bool)
    (h1 : b1 = false) (h2 : b2 = false) : pack5b b0 b1 b2 b3 b4 ≤ 25 := by
  subst h1; subst h2
  cases b0 <;> cases b3 <;> cases b4 <;> decide

private theorem pack5b_le_29_of_zero (b0 b1 b2 b3 b4 : Bool)
    (h1 : b1 = false) : pack5b b0 b1 b2 b3 b4 ≤ 29 := by
  subst h1
  cases b0 <;> cases b2 <;> cases b3 <;> cases b4 <;> decide

private theorem eq14_zero_bits_iff (b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 : Bool) :
    let c14 := pack6b b14 b15 b16 b17 b18 b19
    let c20 := pack5b b20 b21 b22 b23 b24
    let c25 := pack5b b25 b26 b27 b28 b29
    let v16 := c14 + 64 * c20 + 2048 * c25
    (decide (61035 ≤ v16) && !b16 && !b18 && !b21 && !b22 && !b26) = decide (v16 = 61035) := by
  dsimp only
  have hc14 := pack6b_lt b14 b15 b16 b17 b18 b19
  have hc20 := pack5b_lt b20 b21 b22 b23 b24
  have hc25 := pack5b_lt b25 b26 b27 b28 b29
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨hge, h16⟩, h18⟩, h21⟩, h22⟩, h26⟩
    have h1 := pack6b_le_43_of_zeros b14 b15 b16 b17 b18 b19 h16 h18
    have h2 := pack5b_le_25_of_zeros b20 b21 b22 b23 b24 h21 h22
    have h3 := pack5b_le_29_of_zero b25 b26 b27 b28 b29 h26
    omega
  · intro heq
    have h14 : pack6b b14 b15 b16 b17 b18 b19 = 43 := by omega
    have h20 : pack5b b20 b21 b22 b23 b24 = 25 := by omega
    have h25 : pack5b b25 b26 b27 b28 b29 = 29 := by omega
    have hz14 : b16 = false ∧ b18 = false := by
      cases b14 <;> cases b15 <;> cases b16 <;> cases b17 <;> cases b18 <;> cases b19 <;>
        simp [pack6b, pack5b] at h14 ⊢
    have hz20 : b21 = false ∧ b22 = false := by
      cases b20 <;> cases b21 <;> cases b22 <;> cases b23 <;> cases b24 <;>
        simp [pack5b] at h20 ⊢
    have hz25 : b26 = false := by
      cases b25 <;> cases b26 <;> cases b27 <;> cases b28 <;> cases b29 <;>
        simp [pack5b] at h25 ⊢
    grind

private theorem size_in3_iff (v16 : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 : Bool) :
    (decide (v16 = 61035) && !b10 && b11 && !b12 && !b13 &&
     ((if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4)) &&
      (if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8)))) =
    in3P (((if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
           4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
           16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
           64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
           256 * (if b8 then 1 else 0)) +
          512 * pack5b b9 b10 b11 b12 b13 + 16384 * v16) := by
  have hb : ∀ b : Bool, (if b then 1 else 0) ≤ 1 := fun b => by cases b <;> simp
  have hb0 := hb b0; have hb1 := hb b1; have hb2 := hb b2; have hb3 := hb b3
  have hb4 := hb b4; have hb5 := hb b5; have hb6 := hb b6; have hb7 := hb b7; have hb8 := hb b8
  set lo := (if b0 then 1 else 0) + 2 * (if b1 then 1 else 0) +
            4 * (if b2 then 1 else 0) + 8 * (if b3 then 1 else 0) +
            16 * (if b4 then 1 else 0) + 32 * (if b5 then 1 else 0) +
            64 * (if b6 then 1 else 0) + 128 * (if b7 then 1 else 0) +
            256 * (if b8 then 1 else 0)
  have hloLt : lo < 512 := by omega
  have hEq1 : ∀ b : Bool, (if b then 1 else 0) = 1 ↔ b = true := fun b => by cases b <;> simp
  have hEq0 : ∀ b : Bool, (if b then 1 else 0) = 0 ↔ b = false := fun b => by cases b <;> simp
  have h511 : lo = 511 ↔ (b0 = true ∧ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true ∧
                           b5 = true ∧ b6 = true ∧ b7 = true ∧ b8 = true) := by
    constructor
    · intro h
      refine ⟨(hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega),
              (hEq1 _).mp (by omega), (hEq1 _).mp (by omega), (hEq1 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; rfl
  have hle1 : lo ≤ 1 ↔ (b1 = false ∧ b2 = false ∧ b3 = false ∧ b4 = false ∧
                        b5 = false ∧ b6 = false ∧ b7 = false ∧ b8 = false) := by
    constructor
    · intro h
      refine ⟨(hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega), (hEq0 _).mp (by omega),
              (hEq0 _).mp (by omega), (hEq0 _).mp (by omega)⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩; simp [lo]; omega
  clear hb hb0 hb1 hb2 hb3 hb4 hb5 hb6 hb7 hb8 hEq1 hEq0
  apply Bool.eq_iff_iff.mpr
  simp only [in3P, C_ROUTER, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, pack5b]
  cases b9 <;> cases b10 <;> cases b11 <;> cases b12 <;> cases b13 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Bool.not_eq_true',
               h511, hle1] <;> grind

private def checkCoordSizeLut (depth : Nat) (tr : BitTrie (Option Cell))
    (vBase wBase outIn3 : Nat) (invIn3 : Bool) : Bool :=
  let v (i : Nat) : Bit := .net (vBase + i)
  let a0   := wBase;     let a1   := wBase + 1; let ge14 := wBase + 2
  let eq14 := wBase + 3; let lo1  := wBase + 4; let lo2  := wBase + 5
  let tW   := wBase + 6
  let in3Mask : Nat := if invIn3 then 0xffffffdfffffffff else 0x2000000000
  checkLut6 depth tr a0 (v 14) (v 15) (v 16) (v 17) (v 18) (v 19) 0xfffff80000000000
    (fun b0 b1 b2 b3 b4 b5 => decide (43 ≤ pack6b b0 b1 b2 b3 b4 b5)) &&
  checkLut6 depth tr a1 (.net a0) (v 20) (v 21) (v 22) (v 23) (v 24) 0xfff8000000000000
    (fun a b0 b1 b2 b3 b4 => decide (25 < pack5b b0 b1 b2 b3 b4) || (decide (pack5b b0 b1 b2 b3 b4 = 25) && a)) &&
  checkLut6 depth tr ge14 (.net a1) (v 25) (v 26) (v 27) (v 28) (v 29) 0xf800000000000000
    (fun a b0 b1 b2 b3 b4 => decide (29 < pack5b b0 b1 b2 b3 b4) || (decide (pack5b b0 b1 b2 b3 b4 = 29) && a)) &&
  checkLut6 depth tr eq14 (.net ge14) (v 16) (v 18) (v 21) (v 22) (v 26) 0x2
    (fun g b16 b18 b21 b22 b26 => g && !b16 && !b18 && !b21 && !b22 && !b26) &&
  checkLut6 depth tr lo1 (v 0) (v 1) (v 2) (v 3) (v 4) (v 9) 0x380000000
    (fun b0 b1 b2 b3 b4 b9 => if b9 then (!b1 && !b2 && !b3 && !b4) else (b0 && b1 && b2 && b3 && b4)) &&
  checkLut6 depth tr lo2 (.net lo1) (v 5) (v 6) (v 7) (v 8) (v 9) 0x280000000
    (fun l1 b5 b6 b7 b8 b9 => l1 && (if b9 then (!b5 && !b6 && !b7 && !b8) else (b5 && b6 && b7 && b8))) &&
  checkLut6 depth tr outIn3 (.net eq14) (v 10) (v 11) (v 12) (v 13) (.net lo2) in3Mask
    (fun e b10 b11 b12 b13 l2 =>
      let r := e && !b10 && b11 && !b12 && !b13 && l2
      if invIn3 then !r else r) &&
  checkLut5 depth tr tW (v 9) (v 10) (v 11) (v 12) (v 13) 0xffffffe0
    (fun b0 b1 b2 b3 b4 => decide (5 ≤ pack5b b0 b1 b2 b3 b4))

private def checkRouterSizeLut (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  let baseId := 552
  let ge14x := baseId + 2;  let eq14x := baseId + 3;  let tx := baseId + 6
  let ge14y := baseId + 9;  let eq14y := baseId + 10; let ty := baseId + 13
  let in3y  := baseId + 14; let yOut1 := baseId + 15
  checkCoordSizeLut 10 tr 2 baseId 62 true &&
  checkCoordSizeLut 10 tr 32 (baseId + 7) in3y false &&
  checkLut6 10 tr yOut1 (.net in3y) (.net 2) (.net 32) (.net ge14y) (.net eq14y) (.net ty)
    0x2df02dfdfdf02df
    (fun i3y x0 y0 g14 e14 t => if i3y && !x0 then !y0 else !(g14 && (!e14 || t))) &&
  checkLut5 10 tr 63 (.net 62) (.net yOut1) (.net ge14x) (.net eq14x) (.net tx)
    0x4e4eee4e
    (fun o0 yo1 g14 e14 t => if o0 then !(g14 && (!e14 || t)) else yo1) &&
  checkLut5 10 tr 64 (.net 62) (.net yOut1) (.net in3y) (.net 2) (.net 32)
    0x11010101
    (fun o0 yo1 i3y x0 y0 => !o0 && !yo1 && (!i3y || (x0 && y0)))

set_option maxRecDepth 32768 in
private theorem router_size_lut_ok : checkRouterSizeLut epfl_router_size_opt = true := by
  decide

private theorem checkCoordSizeLut_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {vBase wBase outIn3 : Nat} {invIn3 : Bool}
    (h : checkCoordSizeLut depth (buildOutCellTrie depth m.cells) vBase wBase outIn3 invIn3 = true) :
    (env t (wBase + 2) && (!(env t (wBase + 3)) || env t (wBase + 6))) = geCP (val30 (env t) vBase) ∧
    env t outIn3 = (if invIn3 then !in3P (val30 (env t) vBase) else in3P (val30 (env t) vBase)) := by
  simp only [checkCoordSizeLut, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hA0, hA1⟩, hGe14⟩, hEq14⟩, hLo1⟩, hLo2⟩, hIn3⟩, hT⟩ := h
  have eA0   := checkLut6_sound hv t hA0;   simp only [evalBitAt] at eA0
  have eA1   := checkLut6_sound hv t hA1;   simp only [evalBitAt] at eA1
  have eGe14 := checkLut6_sound hv t hGe14; simp only [evalBitAt] at eGe14
  have eEq14 := checkLut6_sound hv t hEq14; simp only [evalBitAt] at eEq14
  have eLo1  := checkLut6_sound hv t hLo1;  simp only [evalBitAt] at eLo1
  have eLo2  := checkLut6_sound hv t hLo2;  simp only [evalBitAt] at eLo2
  have eIn3  := checkLut6_sound hv t hIn3;  simp only [evalBitAt] at eIn3
  have eT    := checkLut5_sound hv t hT;    simp only [evalBitAt] at eT
  have ⟨hDecomp, hlo, hc9, hc14, hc20, hc25⟩ := val30_size_decomp (env t) vBase
  have hlo9 := valN9_decomp (env t) vBase
  set c9 := pack5b (env t (vBase + 9)) (env t (vBase + 10)) (env t (vBase + 11))
              (env t (vBase + 12)) (env t (vBase + 13))
  set c14 := pack6b (env t (vBase + 14)) (env t (vBase + 15)) (env t (vBase + 16))
               (env t (vBase + 17)) (env t (vBase + 18)) (env t (vBase + 19))
  set c20 := pack5b (env t (vBase + 20)) (env t (vBase + 21)) (env t (vBase + 22))
               (env t (vBase + 23)) (env t (vBase + 24))
  set c25 := pack5b (env t (vBase + 25)) (env t (vBase + 26)) (env t (vBase + 27))
               (env t (vBase + 28)) (env t (vBase + 29))
  set v16 := c14 + 64 * c20 + 2048 * c25
  have hGe14_eq : env t (wBase + 2) = decide (61035 ≤ v16) := by
    rw [eGe14, eA1, eA0]
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    grind
  have hEq14_eq : env t (wBase + 3) = decide (v16 = 61035) := by
    rw [eEq14, hGe14_eq]
    apply eq14_zero_bits_iff
  constructor
  · rw [hGe14_eq, hEq14_eq, eT, hDecomp]
    apply Bool.eq_iff_iff.mpr
    simp only [geCP, C_ROUTER, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
               decide_eq_true_eq, decide_eq_false_iff_not]
    grind
  · have hin : (decide (v16 = 61035) && !env t (vBase + 10) && env t (vBase + 11) &&
        !env t (vBase + 12) && !env t (vBase + 13) &&
        ((if env t (vBase + 9) then (!env t (vBase + 1) && !env t (vBase + 2) && !env t (vBase + 3) && !env t (vBase + 4))
          else (env t (vBase + 0) && env t (vBase + 1) && env t (vBase + 2) && env t (vBase + 3) && env t (vBase + 4))) &&
         (if env t (vBase + 9) then (!env t (vBase + 5) && !env t (vBase + 6) && !env t (vBase + 7) && !env t (vBase + 8))
          else (env t (vBase + 5) && env t (vBase + 6) && env t (vBase + 7) && env t (vBase + 8))))) =
        in3P (val30 (env t) vBase) := by
      rw [hDecomp, hlo9]
      apply size_in3_iff
    simp only [eIn3, hEq14_eq, eLo2, eLo1]
    by_cases hb9 : env t (vBase + 9) = true <;> cases invIn3 <;>
      simp only [hb9, Bool.false_eq_true, ↓reduceIte] at hin ⊢ <;>
      simp only [hin]

private theorem router_size_lut_spec (env : NetEnv) (hv : epfl_router_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_router_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = routerPortSpec p (env t) := by
  have hAll := List.all_eq_true.mp router_output_bits_ok
  have hP := of_decide_eq_true (hAll p hp)
  have hS := router_size_lut_ok
  simp only [checkRouterSizeLut, Bool.and_eq_true] at hS
  obtain ⟨⟨⟨⟨hX, hY⟩, hYo1⟩, h63⟩, h64⟩ := hS
  have ⟨hXge, hXout0⟩ := checkCoordSizeLut_sound hv t hX
  have ⟨hYge, hYin⟩ := checkCoordSizeLut_sound hv t hY
  simp only [↓reduceIte, Bool.false_eq_true] at hXout0 hYin
  have eYo1 := checkLut6_sound hv t hYo1; simp only [evalBitAt] at eYo1
  have e63  := checkLut5_sound hv t h63;  simp only [evalBitAt] at e63
  have e64  := checkLut5_sound hv t h64;  simp only [evalBitAt] at e64
  have hx0 := val30_lsb (env t) 2
  have hy0 := val30_lsb (env t) 32
  have hYo1_eq : env t (552 + 15) = (if in3P (val30 (env t) 32) && (val30 (env t) 2 % 2 == 0)
      then (val30 (env t) 32 % 2 == 0) else !geCP (val30 (env t) 32)) := by
    simp only [eYo1, hYin, hYge, hx0, hy0, not_mod2_eq_one, Bool.and_eq_true]
  have h63_eq : env t 63 = (if in3P (val30 (env t) 2) then
      if in3P (val30 (env t) 32) && (val30 (env t) 2 % 2 == 0) then (val30 (env t) 32 % 2 == 0)
      else !geCP (val30 (env t) 32)
    else !geCP (val30 (env t) 2)) := by
    simp only [e63, hXout0, hXge, hYo1_eq]
    cases in3P (val30 (env t) 2) <;> rfl
  have h64_eq : env t 64 = (in3P (val30 (env t) 2) && geCP (val30 (env t) 32) &&
      (!in3P (val30 (env t) 32) || (val30 (env t) 2 % 2 == 1 && val30 (env t) 32 % 2 == 1))) := by
    have hnx : (val30 (env t) 2 % 2 == 0) = !(val30 (env t) 2 % 2 == 1) := (not_mod2_eq_one _).symm
    have hny : (val30 (env t) 32 % 2 == 0) = !(val30 (env t) 32 % 2 == 1) := (not_mod2_eq_one _).symm
    simp only [e64, hXout0, hYo1_eq, hYin, hx0, hy0, hnx, hny]
    cases in3P (val30 (env t) 2) <;> cases geCP (val30 (env t) 32) <;>
      cases in3P (val30 (env t) 32) <;> cases (val30 (env t) 2 % 2 == 1) <;>
      cases (val30 (env t) 32 % 2 == 1) <;> rfl
  rw [evalBitsW_eq_evalBitsWAt]
  apply routerPortSpec_eq_of_outs hP hXout0 h63_eq h64_eq

/-! ## 8. End-to-End Unconditional `≃_sync` Theorems against `epfl_router_base` -/

set_option maxRecDepth 32768 in
private def router_opt_aig_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_router_opt)

set_option maxRecDepth 32768 in
private def router_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_router_depth_opt)

set_option maxRecDepth 32768 in
private def router_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_router_size_opt)

set_option maxRecDepth 32768 in
private theorem router_opt_aig_dag_ok : checkCombDag 10 epfl_router_opt router_opt_aig_topo = true := by
  decide

set_option maxRecDepth 32768 in
private theorem router_depth_dag_ok : checkCombDag 10 epfl_router_depth_opt router_depth_topo = true := by
  decide

set_option maxRecDepth 32768 in
private theorem router_size_dag_ok : checkCombDag 10 epfl_router_size_opt router_size_topo = true := by
  decide

private theorem router_opt_depth_ports_eq : epfl_router_opt.ports = epfl_router_depth_opt.ports := by rfl
private theorem router_opt_size_ports_eq : epfl_router_opt.ports = epfl_router_size_opt.ports := by rfl

private theorem router_inputs_present :
    (List.range 60).all (fun i =>
      epfl_router_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem valN_congr {st₁ st₂ : Nat → Bool} {base n : Nat}
    (h : ∀ i < n, st₁ (base + i) = st₂ (base + i)) :
    valN st₁ base n = valN st₂ base n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [valN, ih (fun i hi => h i (by omega)), h n (by omega)]

private theorem router_spec_dep (p : Port) (_ : p ∈ epfl_router_opt.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_router_opt.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    routerPortSpec p st₁ = routerPortSpec p st₂ := by
  have hAll := List.all_eq_true.mp router_inputs_present
  have hbit : ∀ i < 60, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hvx : val30 st₁ 2 = val30 st₂ 2 := valN_congr (fun i hi => hbit i (by omega))
  have hvy : val30 st₁ 32 = val30 st₂ 32 :=
    valN_congr (fun i hi => by simpa [show 2 + (30 + i) = 32 + i by omega] using hbit (30 + i) (by omega))
  simp only [routerPortSpec, hvx, hvy]

/-- **Main Theorem (`epfl_router_depth_syncEquiv`):**
    The real EPFL `router` benchmark (`490` cells, `64/11` direct / `42/5` agg LUT-6, `25/3` 2026
    Depth WR) and our native `$lut` Depth-mode netlist (**`24` LUT-6s, `3` levels**) are
    unconditionally synchronously equivalent (`≃_sync`) over all `2⁶⁰` inputs. -/
theorem epfl_router_depth_syncEquiv :
    epfl_router_base.toStreamModule ≃_sync epfl_router_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_router_syncEquiv
    (combDag_syncEquiv_of_valid_spec routerPortSpec router_opt_depth_ports_eq
      router_opt_aig_dag_ok router_depth_dag_ok router_spec_dep
      router_opt_aig_spec router_depth_lut_spec)

/-- **Main Theorem (`epfl_router_size_syncEquiv`):**
    The real EPFL `router` benchmark (`490` cells, `64/11` direct / `42/5` agg LUT-6, `18/8` 2026
    Size WR) and our native `$lut` Size-mode netlist (**`19` LUT-6s, `7` levels**) are
    unconditionally synchronously equivalent (`≃_sync`) over all `2⁶⁰` inputs. -/
theorem epfl_router_size_syncEquiv :
    epfl_router_base.toStreamModule ≃_sync epfl_router_size_opt.toStreamModule :=
  syncEquiv_trans epfl_router_syncEquiv
    (combDag_syncEquiv_of_valid_spec routerPortSpec router_opt_size_ports_eq
      router_opt_aig_dag_ok router_size_dag_ok router_spec_dep
      router_opt_aig_spec router_size_lut_spec)

#print axioms epfl_router_size_syncEquiv
#print axioms epfl_router_depth_syncEquiv

end Graphiti.RTLIL.EpflRouterSizeDepthOpt
