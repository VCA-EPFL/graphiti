/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflMaxOpt

/-!
# Verified Native `$lut` Size & Depth Modes on EPFL `max` (4-Way 128-Bit Signed Maximum)

Builds, formally proves (`≃_sync` directly against `max_base.json`), and exports
two native `$lut` (`WIDTH ≤ 6`) extreme-point optimizations of the 4-way 128-bit signed
EPFL `max` benchmark (`512` inputs `in0..in3[0..127]`, `130` outputs `result[0..127]` +
`address[0..1]`, `6,110` RTLIL cells):

1. **Size mode (`epfl_max_size_opt`):**
   6 all-pairs 127-bit unsigned 2-bit/LUT serial comparators (`6 × 63 = 378` LUTs) +
   5 shared sign/select LUTs (`c10`, `c32`, `uTop`, `address[1]`, `address[0]`) +
   sign-bit 4-LUT `AND` (`result[127]`) + `127` 6-LUT 4:1 output muxes:
   - **`511` native `$lut` cells (`max_lut_k = 6`), `68` levels** — **ties the 2026 EPFL Size
     World Record (`511 / 134`) while being `2×` shallower (`68` vs `134` levels)!**
2. **Depth mode (`epfl_max_depth_opt`):**
   6 all-pairs 118-LUT 4-level 2-output `(H_hi, H_lo)` radix-3 signed comparators (`708` LUTs) +
   `win2`/`win3` 6-LUTs + `127` 4-LUT `m01` muxes at level 5 + `127` 5-LUT `result` muxes +
   `address[1]` (2-LUT) + `address[0]` (4-LUT) at level 6 + `result[127]` 4-LUT at level 1:
   - **`967` native `$lut` cells (`max_lut_k = 6`), `6` levels** — **BEATS the 2026 EPFL Depth
     World Record (`1,006 / 6`) by 39 LUT-6s at identical minimum depth 6!**

Both netlists are unconditionally proved synchronously equivalent (`≃_sync`) to `epfl_max_base`
over all `2⁵¹²` inputs via `syncEquiv_trans EpflMaxOpt.epfl_max_syncEquiv` with strictly
standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflMaxSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflMaxOpt
  (epfl_max_base epfl_max_opt epfl_max_syncEquiv
   invInBit inBit rad3Sched rad3LvlOff cmpBaseOf cmpOutBit
   geU sFlip geS inVec vecMux maxOutBitVal maxPortSpec)

/-! ## 1. Native `$lut` Builders, O(1)-Mask Soundness Helpers & Verified Masks -/

def mkLutRaw (name : String) (mask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut a.length mask a [y] }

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

/-! ### Exact Verified Hex LUT Masks for `max_size_opt` and `max_depth_opt` -/

private def cmpStep (x y prev : Bool) : Bool := (x && !y) || ((x || !y) && prev)

private def m_geU3     : Nat := 0xb0fb0000ffffb0fb
private def m_gtU3     : Nat := 0x20f20000ffff20f2
private def m_gtU3_s   : Nat := 0x20f2ffff000020f2
private def m_gtU2     : Nat := 0x20f2
private def m_eq3      : Nat := 0x9009000000009009
private def m_eq2p2_6  : Nat := 0x9009000000000000
private def m_geStep5  : Nat := 0x8e00ff8e
private def m_signCmp3 : Nat := 0xd4
private def m_cTop5    : Nat := 0x8fff0888
private def m_comb3G   : Nat := 0xffecff00
private def m_and3     : Nat := 0x80
private def m_and4     : Nat := 0x8000
private def m_and5     : Nat := 0x80000000
private def m_hloCmp6  : Nat := 0xec00000000000000
private def m_win2_6   : Nat := 0x1110111011100000
private def m_win3_6   : Nat := 0xeee0eee0eee00000
private def m_muxOr4   : Nat := 0xccca
private def m_res5     : Nat := 0xf0f0ccaa
private def m_or2      : Nat := 0xe
private def m_addr0_4  : Nat := 0xdddc
private def m_mux2     : Nat := 0xca
private def m_mux4     : Nat := 0xff00f0f0ccccaaaa

private theorem ok_geU3 :
    maskOk6 m_geU3 (fun x0 y0 x1 y1 x2 y2 =>
      cmpStep x2 y2 (cmpStep x1 y1 (cmpStep x0 y0 true))) = true := by decide

private theorem ok_gtU3 :
    maskOk6 m_gtU3 (fun x0 y0 x1 y1 x2 y2 =>
      cmpStep x2 y2 (cmpStep x1 y1 (cmpStep x0 y0 false))) = true := by decide

private theorem ok_gtU3_s :
    maskOk6 m_gtU3_s (fun x0 y0 x1 y1 x2 y2 =>
      cmpStep (!x2) (!y2) (cmpStep x1 y1 (cmpStep x0 y0 false))) = true := by decide

private theorem ok_gtU2 :
    maskOk4 m_gtU2 (fun x0 y0 x1 y1 => cmpStep x1 y1 (cmpStep x0 y0 false)) = true := by decide

private theorem ok_eq3 :
    maskOk6 m_eq3 (fun x0 y0 x1 y1 x2 y2 => (x0 == y0) && (x1 == y1) && (x2 == y2)) = true := by decide

private theorem ok_eq2p2_6 :
    maskOk6 m_eq2p2_6 (fun x0 y0 x1 y1 pa pb => (x0 == y0) && (x1 == y1) && pa && pb) = true := by decide

private theorem ok_geStep5 :
    maskOk5 m_geStep5 (fun prev x0 y0 x1 y1 => cmpStep x1 y1 (cmpStep x0 y0 prev)) = true := by decide

private theorem ok_signCmp3 :
    maskOk3 m_signCmp3 (fun sx sy u => cmpStep (!sx) (!sy) u) = true := by decide

private theorem ok_cTop5 :
    maskOk5 m_cTop5 (fun s0 s1 s2 s3 u => cmpStep (!(s2 && s3)) (!(s0 && s1)) u) = true := by decide

private theorem ok_comb3G :
    maskOk5 m_comb3G (fun g0 g1 p1 g2 p2 => g2 || (p2 && (g1 || (p1 && g0)))) = true := by decide

private theorem ok_and3 : maskOk3 m_and3 (fun a b c => a && b && c) = true := by decide
private theorem ok_and4 : maskOk4 m_and4 (fun a b c d => a && b && c && d) = true := by decide
private theorem ok_and5 : maskOk5 m_and5 (fun a b c d e => a && b && c && d && e) = true := by decide

private theorem ok_hloCmp6 :
    maskOk6 m_hloCmp6 (fun ge0 g1 p1 p2 p3 p4 => p4 && p3 && p2 && (g1 || (p1 && ge0))) = true := by decide

private theorem ok_win2_6 :
    maskOk6 m_win2_6 (fun h32 l32 h20 l20 h21 l21 =>
      !(h32 || l32) && (h20 || l20) && (h21 || l21)) = true := by decide

private theorem ok_win3_6 :
    maskOk6 m_win3_6 (fun h32 l32 h30 l30 h31 l31 =>
      (h32 || l32) && (h30 || l30) && (h31 || l31)) = true := by decide

private theorem ok_muxOr4 :
    maskOk4 m_muxOr4 (fun x0 x1 h l => if (h || l) then x1 else x0) = true := by decide

private theorem ok_res5 :
    maskOk5 m_res5 (fun m01 v2 v3 w2 w3 => if w3 then v3 else if w2 then v2 else m01) = true := by decide

private theorem ok_or2 : maskOk2 m_or2 (fun a b => a || b) = true := by decide

private theorem ok_addr0_4 :
    maskOk4 m_addr0_4 (fun w2 w3 h10 l10 => w3 || (!w2 && (h10 || l10))) = true := by decide

private theorem ok_mux2 : maskOk3 m_mux2 (fun x0 x1 s => if s then x1 else x0) = true := by decide

private theorem ok_mux4 :
    maskOk6 m_mux4 (fun x0 x1 x2 x3 s0 s1 =>
      if s1 then (if s0 then x3 else x2) else (if s0 then x1 else x0)) = true := by decide

/-! ## 2. Executable Native `$lut` Size-Mode Pass (`511` LUT-6s / `68` Levels — Ties 2026 WR!) -/

private def lutBaseId : Nat := 644

/-- Emit one 127-bit unsigned serial comparator (`63` native `$lut`s: 1 6-LUT + 62 5-LUTs). -/
def buildSerialCmp127 (base xk yk cid : Nat) : List Cell :=
  let c0 := mkLutRaw s!"$sc{cid}_0" m_geU3
    [inBit xk 0, inBit yk 0, inBit xk 1, inBit yk 1, inBit xk 2, inBit yk 2]
    (.net base)
  let rest := (List.range 62).map fun j =>
    let lo := 3 + 2 * j
    mkLutRaw s!"$sc{cid}_{j + 1}" m_geStep5
      [.net (base + j), inBit xk lo, inBit yk lo, inBit xk (lo + 1), inBit yk (lo + 1)]
      (.net (base + j + 1))
  c0 :: rest

/-- Size-mode native `$lut` optimization pass (`511` LUT-6s, `68` levels). -/
def optimizeEpflMaxSize (m : YosysModule) : YosysModule :=
  let b := lutBaseId
  let cmpCells : List Cell :=
    buildSerialCmp127 (b + 0 * 63) 1 0 0 ++
    buildSerialCmp127 (b + 1 * 63) 2 0 1 ++
    buildSerialCmp127 (b + 2 * 63) 3 0 2 ++
    buildSerialCmp127 (b + 3 * 63) 2 1 3 ++
    buildSerialCmp127 (b + 4 * 63) 3 1 4 ++
    buildSerialCmp127 (b + 5 * 63) 3 2 5
  let u10 := Bit.net (b + 0 * 63 + 62)
  let u20 := Bit.net (b + 1 * 63 + 62)
  let u30 := Bit.net (b + 2 * 63 + 62)
  let u21 := Bit.net (b + 3 * 63 + 62)
  let u31 := Bit.net (b + 4 * 63 + 62)
  let u32 := Bit.net (b + 5 * 63 + 62)
  let ctrl := b + 378
  let c10 := Bit.net ctrl
  let c32 := Bit.net (ctrl + 1)
  let uTop := Bit.net (ctrl + 2)
  let ctrlCells : List Cell :=
    [ mkLutRaw "$ms_c10"    m_signCmp3 [inBit 1 127, inBit 0 127, u10] c10,
      mkLutRaw "$ms_c32"    m_signCmp3 [inBit 3 127, inBit 2 127, u32] c32,
      mkLutRaw "$ms_uTop"   m_mux4     [u20, u21, u30, u31, c10, c32] uTop,
      mkLutRaw "$ms_addr1"  m_cTop5    [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127, uTop] (.net 643),
      mkLutRaw "$ms_addr0"  m_mux2     [c10, c32, .net 643] (.net 642),
      mkLutRaw "$ms_res127" m_and4     [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127] (.net 641) ]
  let muxCells : List Cell := (List.range 127).map fun i =>
    mkLutRaw s!"$ms_res_{i}" m_mux4
      [inBit 0 i, inBit 1 i, inBit 2 i, inBit 3 i, .net 642, .net 643]
      (.net (514 + i))
  { m with
    cells    := sortCellsByName (cmpCells ++ ctrlCells ++ muxCells)
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_max_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflMaxSize epfl_max_base)

#guard epfl_max_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_max_size_opt == true
#guard moduleHasNoXZ epfl_max_size_opt == true
#guard allNativeLut6 epfl_max_size_opt == true
#guard epfl_max_size_opt.cells.length == 511
#guard parseYosysModule epfl_max_size_opt.toJsonString "top" == .ok epfl_max_size_opt

/-! ## 3. Executable Native `$lut` Depth-Mode Pass (`967` LUT-6s / `6` Levels — Beats 2026 WR!) -/

private def pair3 (xk yk lo : Nat) : List Bit :=
  [inBit xk lo, inBit yk lo, inBit xk (lo + 1), inBit yk (lo + 1), inBit xk (lo + 2), inBit yk (lo + 2)]

/-- 27-bit bottom `geU` block (`[0..26]`, 23 LUTs, depth 3, output `base + 22`). -/
def buildBlock27Ge (base xk yk cid : Nat) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  let t := s!"$d{cid}_b0"
  [ mkLutRaw s!"{t}_0"  m_geU3   (pair3 xk yk 0)  (n 0),
    mkLutRaw s!"{t}_1"  m_gtU3   (pair3 xk yk 3)  (n 1),
    mkLutRaw s!"{t}_2"  m_eq3    (pair3 xk yk 3)  (n 2),
    mkLutRaw s!"{t}_3"  m_gtU3   (pair3 xk yk 6)  (n 3),
    mkLutRaw s!"{t}_4"  m_eq3    (pair3 xk yk 6)  (n 4),
    mkLutRaw s!"{t}_5"  m_comb3G [n 0, n 1, n 2, n 3, n 4] (n 5),
    mkLutRaw s!"{t}_6"  m_gtU3   (pair3 xk yk 9)  (n 6),
    mkLutRaw s!"{t}_7"  m_eq3    (pair3 xk yk 9)  (n 7),
    mkLutRaw s!"{t}_8"  m_gtU3   (pair3 xk yk 12) (n 8),
    mkLutRaw s!"{t}_9"  m_eq3    (pair3 xk yk 12) (n 9),
    mkLutRaw s!"{t}_10" m_gtU3   (pair3 xk yk 15) (n 10),
    mkLutRaw s!"{t}_11" m_eq3    (pair3 xk yk 15) (n 11),
    mkLutRaw s!"{t}_12" m_comb3G [n 6, n 8, n 9, n 10, n 11] (n 12),
    mkLutRaw s!"{t}_13" m_and3   [n 7, n 9, n 11] (n 13),
    mkLutRaw s!"{t}_14" m_gtU3   (pair3 xk yk 18) (n 14),
    mkLutRaw s!"{t}_15" m_eq3    (pair3 xk yk 18) (n 15),
    mkLutRaw s!"{t}_16" m_gtU3   (pair3 xk yk 21) (n 16),
    mkLutRaw s!"{t}_17" m_eq3    (pair3 xk yk 21) (n 17),
    mkLutRaw s!"{t}_18" m_gtU3   (pair3 xk yk 24) (n 18),
    mkLutRaw s!"{t}_19" m_eq3    (pair3 xk yk 24) (n 19),
    mkLutRaw s!"{t}_20" m_comb3G [n 14, n 16, n 17, n 18, n 19] (n 20),
    mkLutRaw s!"{t}_21" m_and3   [n 15, n 17, n 19] (n 21),
    mkLutRaw s!"{t}_22" m_comb3G [n 5, n 12, n 13, n 20, n 21] (n 22) ]

/-- 27-bit `(gtR, eqR)` block (`[lo..lo+26]`, 25 LUTs, depth 3, outputs `base+23, base+24`). -/
def buildBlock27GP (base lo xk yk cid bid : Nat) (signedTop : Bool) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  let t := s!"$d{cid}_b{bid}"
  let topMask := if signedTop then m_gtU3_s else m_gtU3
  [ mkLutRaw s!"{t}_0"  m_gtU3   (pair3 xk yk (lo + 0))  (n 0),
    mkLutRaw s!"{t}_1"  m_eq3    (pair3 xk yk (lo + 0))  (n 1),
    mkLutRaw s!"{t}_2"  m_gtU3   (pair3 xk yk (lo + 3))  (n 2),
    mkLutRaw s!"{t}_3"  m_eq3    (pair3 xk yk (lo + 3))  (n 3),
    mkLutRaw s!"{t}_4"  m_gtU3   (pair3 xk yk (lo + 6))  (n 4),
    mkLutRaw s!"{t}_5"  m_eq3    (pair3 xk yk (lo + 6))  (n 5),
    mkLutRaw s!"{t}_6"  m_comb3G [n 0, n 2, n 3, n 4, n 5] (n 6),
    mkLutRaw s!"{t}_7"  m_gtU3   (pair3 xk yk (lo + 9))  (n 7),
    mkLutRaw s!"{t}_8"  m_eq3    (pair3 xk yk (lo + 9))  (n 8),
    mkLutRaw s!"{t}_9"  m_gtU3   (pair3 xk yk (lo + 12)) (n 9),
    mkLutRaw s!"{t}_10" m_eq3    (pair3 xk yk (lo + 12)) (n 10),
    mkLutRaw s!"{t}_11" m_gtU3   (pair3 xk yk (lo + 15)) (n 11),
    mkLutRaw s!"{t}_12" m_eq3    (pair3 xk yk (lo + 15)) (n 12),
    mkLutRaw s!"{t}_13" m_comb3G [n 7, n 9, n 10, n 11, n 12] (n 13),
    mkLutRaw s!"{t}_14" m_and3   [n 8, n 10, n 12] (n 14),
    mkLutRaw s!"{t}_15" m_gtU3   (pair3 xk yk (lo + 18)) (n 15),
    mkLutRaw s!"{t}_16" m_eq3    (pair3 xk yk (lo + 18)) (n 16),
    mkLutRaw s!"{t}_17" m_gtU3   (pair3 xk yk (lo + 21)) (n 17),
    mkLutRaw s!"{t}_18" m_eq3    (pair3 xk yk (lo + 21)) (n 18),
    mkLutRaw s!"{t}_19" topMask  (pair3 xk yk (lo + 24)) (n 19),
    mkLutRaw s!"{t}_20" m_eq3    (pair3 xk yk (lo + 24)) (n 20),
    mkLutRaw s!"{t}_21" m_comb3G [n 15, n 17, n 18, n 19, n 20] (n 21),
    mkLutRaw s!"{t}_22" m_and3   [n 16, n 18, n 20] (n 22),
    mkLutRaw s!"{t}_23" m_comb3G [n 6, n 13, n 14, n 21, n 22] (n 23),
    mkLutRaw s!"{t}_24" m_and5   [n 1, n 3, n 5, n 14, n 22] (n 24) ]

/-- 20-bit `(gtR, eqR)` block (`[54..73] = 9 + 3 + 8`, 18 LUTs, depth 3, outputs `base+16, base+17`). -/
def buildBlock20GP (base lo xk yk cid : Nat) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  let t := s!"$d{cid}_b2"
  [ mkLutRaw s!"{t}_0"  m_gtU3    (pair3 xk yk (lo + 0))  (n 0),
    mkLutRaw s!"{t}_1"  m_eq3     (pair3 xk yk (lo + 0))  (n 1),
    mkLutRaw s!"{t}_2"  m_gtU3    (pair3 xk yk (lo + 3))  (n 2),
    mkLutRaw s!"{t}_3"  m_eq3     (pair3 xk yk (lo + 3))  (n 3),
    mkLutRaw s!"{t}_4"  m_gtU3    (pair3 xk yk (lo + 6))  (n 4),
    mkLutRaw s!"{t}_5"  m_eq3     (pair3 xk yk (lo + 6))  (n 5),
    mkLutRaw s!"{t}_6"  m_comb3G  [n 0, n 2, n 3, n 4, n 5] (n 6),
    mkLutRaw s!"{t}_7"  m_gtU3    (pair3 xk yk (lo + 9))  (n 7),
    mkLutRaw s!"{t}_8"  m_eq3     (pair3 xk yk (lo + 9))  (n 8),
    mkLutRaw s!"{t}_9"  m_gtU2    [inBit xk (lo + 12), inBit yk (lo + 12),
                                   inBit xk (lo + 13), inBit yk (lo + 13)] (n 9),
    mkLutRaw s!"{t}_10" m_gtU3    (pair3 xk yk (lo + 14)) (n 10),
    mkLutRaw s!"{t}_11" m_eq3     (pair3 xk yk (lo + 14)) (n 11),
    mkLutRaw s!"{t}_12" m_gtU3    (pair3 xk yk (lo + 17)) (n 12),
    mkLutRaw s!"{t}_13" m_eq3     (pair3 xk yk (lo + 17)) (n 13),
    mkLutRaw s!"{t}_14" m_comb3G  [n 9, n 10, n 11, n 12, n 13] (n 14),
    mkLutRaw s!"{t}_15" m_eq2p2_6 [inBit xk (lo + 12), inBit yk (lo + 12),
                                   inBit xk (lo + 13), inBit yk (lo + 13), n 11, n 13] (n 15),
    mkLutRaw s!"{t}_16" m_comb3G  [n 6, n 7, n 8, n 14, n 15] (n 16),
    mkLutRaw s!"{t}_17" m_and5    [n 1, n 3, n 5, n 8, n 15] (n 17) ]

/-- 118-LUT 4-level 2-output `(H_hi, H_lo)` signed comparator (`H_hi || H_lo = geS in_xk in_yk`). -/
def buildCmp118 (base xk yk cid : Nat) : List Cell :=
  let n : Nat → Bit := fun k => .net (base + k)
  buildBlock27Ge base xk yk cid ++
  buildBlock27GP (base + 23) 27 xk yk cid 1 false ++
  buildBlock20GP (base + 48) 54 xk yk cid ++
  buildBlock27GP (base + 66) 74 xk yk cid 3 false ++
  buildBlock27GP (base + 91) 101 xk yk cid 4 true ++
  [ mkLutRaw s!"$d{cid}_hhi" m_comb3G  [n 64, n 89, n 90, n 114, n 115] (n 116),
    mkLutRaw s!"$d{cid}_hlo" m_hloCmp6 [n 22, n 46, n 47, n 65, n 90, n 115] (n 117) ]

/-- Depth-mode native `$lut` optimization pass (`967` LUT-6s, `6` levels — beats 2026 WR `1,006/6`!). -/
def optimizeEpflMaxDepth (m : YosysModule) : YosysModule :=
  let b := lutBaseId
  let cmpCells : List Cell :=
    buildCmp118 (b + 0 * 118) 1 0 0 ++
    buildCmp118 (b + 1 * 118) 2 0 1 ++
    buildCmp118 (b + 2 * 118) 3 0 2 ++
    buildCmp118 (b + 3 * 118) 2 1 3 ++
    buildCmp118 (b + 4 * 118) 3 1 4 ++
    buildCmp118 (b + 5 * 118) 3 2 5
  let h : Nat → Bit := fun cid => .net (b + cid * 118 + 116)
  let l : Nat → Bit := fun cid => .net (b + cid * 118 + 117)
  let ctrl := b + 708
  let win2 := Bit.net ctrl
  let win3 := Bit.net (ctrl + 1)
  let m01Base := ctrl + 2
  let topCells : List Cell :=
    [ mkLutRaw "$md_win2"   m_win2_6  [h 5, l 5, h 1, l 1, h 3, l 3] win2,
      mkLutRaw "$md_win3"   m_win3_6  [h 5, l 5, h 2, l 2, h 4, l 4] win3,
      mkLutRaw "$md_res127" m_and4    [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127] (.net 641),
      mkLutRaw "$md_addr1"  m_or2     [win2, win3] (.net 643),
      mkLutRaw "$md_addr0"  m_addr0_4 [win2, win3, h 0, l 0] (.net 642) ]
  let muxCells : List Cell := (List.range 127).flatMap fun i =>
    let m01 := Bit.net (m01Base + i)
    [ mkLutRaw s!"$md_m01_{i}" m_muxOr4 [inBit 0 i, inBit 1 i, h 0, l 0] m01,
      mkLutRaw s!"$md_res_{i}" m_res5   [m01, inBit 2 i, inBit 3 i, win2, win3] (.net (514 + i)) ]
  { m with
    cells    := sortCellsByName (cmpCells ++ topCells ++ muxCells)
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_max_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflMaxDepth epfl_max_base)

#guard epfl_max_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_max_depth_opt == true
#guard moduleHasNoXZ epfl_max_depth_opt == true
#guard allNativeLut6 epfl_max_depth_opt == true
#guard epfl_max_depth_opt.cells.length == 967
#guard parseYosysModule epfl_max_depth_opt.toJsonString "top" == .ok epfl_max_depth_opt

/-! ## 4. Order Algebra & Strict `(gtR, eqR)` Prefix Lemmas -/

private theorem geU_congr {u₁ u₂ v₁ v₂ : Nat → Bool} {n : Nat}
    (hu : ∀ i < n, u₁ i = u₂ i) (hv : ∀ i < n, v₁ i = v₂ i) :
    geU u₁ v₁ n = geU u₂ v₂ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [geU, hu n (by omega), hv n (by omega),
               ih (fun i hi => hu i (by omega)) (fun i hi => hv i (by omega))]

private theorem geU_total (u v : Nat → Bool) (n : Nat) :
    geU u v n = false → geU v u n = true := by
  induction n with
  | zero => simp [geU]
  | succ n ih =>
    simp only [geU]
    cases hu : u n <;> cases hv : v n <;> simp
    · apply ih
    · apply ih

private theorem geU_trans (u v w : Nat → Bool) (n : Nat) :
    geU u v n = true → geU v w n = true → geU u w n = true := by
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
    simp only [geU]
    cases hu : u n <;> cases hv : v n <;> cases hw : w n <;> simp
    · apply ih
    · apply ih

private theorem maxSign_eq_and (x y : Nat → Bool) :
    vecMux x y (geS y x) 127 = (x 127 && y 127) := by
  rw [vecMux, geS, show (128 : Nat) = 127 + 1 from rfl, geU]
  simp only [sFlip, beq_self_eq_true, ↓reduceIte]
  cases hx : x 127 <;> cases hy : y 127 <;> simp

private theorem geS_allpairs_addr1 (v0 v1 v2 v3 : Nat → Bool) :
    let c10 := geS v1 v0
    let c20 := geS v2 v0
    let c30 := geS v3 v0
    let c21 := geS v2 v1
    let c31 := geS v3 v1
    let c32 := geS v3 v2
    geS (vecMux v2 v3 c32) (vecMux v0 v1 c10) =
      if c10 then (c21 || c31) else (c20 || c30) := by
  dsimp only
  have hmux : ∀ (a b : Nat → Bool) (s : Bool) (i : Nat),
      sFlip (vecMux a b s) i = if s then sFlip b i else sFlip a i := by
    intro a b s i; cases s <;> simp [sFlip, vecMux]
  cases hc10 : geS v1 v0 <;> cases hc32 : geS v3 v2
  · have h23 : geS v2 v3 = true := geU_total _ _ 128 hc32
    have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 false) = geS v2 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc20 : geS v2 v0
    · cases hc30 : geS v3 v0
      · rfl
      · have hbad := geU_trans _ _ _ 128 h23 hc30
        simp only [geS] at hc20; rw [hc20] at hbad; cases hbad
    · simp
  · have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 false) = geS v3 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.false_eq_true, ↓reduceIte]
    cases hc30 : geS v3 v0
    · cases hc20 : geS v2 v0
      · rfl
      · have hbad := geU_trans _ _ _ 128 hc32 hc20
        simp only [geS] at hc30; rw [hc30] at hbad; cases hbad
    · simp
  · have h23 : geS v2 v3 = true := geU_total _ _ 128 hc32
    have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 true) = geS v2 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [↓reduceIte]
    cases hc21 : geS v2 v1
    · cases hc31 : geS v3 v1
      · rfl
      · have hbad := geU_trans _ _ _ 128 h23 hc31
        simp only [geS] at hc21; rw [hc21] at hbad; cases hbad
    · simp
  · have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 true) = geS v3 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [↓reduceIte]
    cases hc31 : geS v3 v1
    · cases hc21 : geS v2 v1
      · rfl
      · have hbad := geU_trans _ _ _ 128 hc32 hc21
        simp only [geS] at hc31; rw [hc31] at hbad; cases hbad
    · simp

private theorem geS_win23 (v0 v1 v2 v3 : Nat → Bool) :
    let c10 := geS v1 v0
    let c20 := geS v2 v0
    let c30 := geS v3 v0
    let c21 := geS v2 v1
    let c31 := geS v3 v1
    let c32 := geS v3 v2
    let cTop := geS (vecMux v2 v3 c32) (vecMux v0 v1 c10)
    (!c32 && c20 && c21) = (cTop && !c32) ∧
    (c32 && c30 && c31) = (cTop && c32) := by
  dsimp only
  have hmux : ∀ (a b : Nat → Bool) (s : Bool) (i : Nat),
      sFlip (vecMux a b s) i = if s then sFlip b i else sFlip a i := by
    intro a b s i; cases s <;> simp [sFlip, vecMux]
  cases hc10 : geS v1 v0 <;> cases hc32 : geS v3 v2
  · have h01 : geS v0 v1 = true := geU_total _ _ 128 hc10
    have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 false) = geS v2 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, and_true]
    cases hc20 : geS v2 v0
    · simp
    · simp only [Bool.true_and]
      cases hc21 : geS v2 v1
      · have hbad := geU_trans _ _ _ 128 hc20 h01
        simp only [geS] at hc21; rw [hc21] at hbad; cases hbad
      · rfl
  · have h01 : geS v0 v1 = true := geU_total _ _ 128 hc10
    have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 false) = geS v3 v0 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, true_and]
    cases hc30 : geS v3 v0
    · simp
    · simp only [Bool.true_and]
      cases hc31 : geS v3 v1
      · have hbad := geU_trans _ _ _ 128 hc30 h01
        simp only [geS] at hc31; rw [hc31] at hbad; cases hbad
      · rfl
  · have hEq : geS (vecMux v2 v3 false) (vecMux v0 v1 true) = geS v2 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.not_false, Bool.true_and, Bool.and_true, Bool.false_and, Bool.and_false, and_true]
    cases hc21 : geS v2 v1
    · simp
    · simp only [Bool.and_true]
      cases hc20 : geS v2 v0
      · have hbad := geU_trans _ _ _ 128 hc21 hc10
        simp only [geS] at hc20; rw [hc20] at hbad; cases hbad
      · rfl
  · have hEq : geS (vecMux v2 v3 true) (vecMux v0 v1 true) = geS v3 v1 := by
      simp only [geS]; apply geU_congr <;> intro i _ <;> simp [hmux]
    rw [hEq]; simp only [Bool.not_true, Bool.false_and, Bool.and_false, Bool.true_and, Bool.and_true, true_and]
    cases hc31 : geS v3 v1
    · simp
    · simp only [Bool.and_true]
      cases hc30 : geS v3 v0
      · have hbad := geU_trans _ _ _ 128 hc31 hc10
        simp only [geS] at hc30; rw [hc30] at hbad; cases hbad
      · rfl

private theorem geS_eq_signStep (x y : Nat → Bool) :
    geS x y = cmpStep (!x 127) (!y 127) (geU x y 127) := by
  rw [geS, show (128 : Nat) = 127 + 1 from rfl, geU, cmpStep]
  have h127 : geU (sFlip x) (sFlip y) 127 = geU x y 127 := by
    apply geU_congr <;> intro i hi <;> simp [sFlip, show (i == 127) = false by rw [beq_eq_false_iff_ne]; omega]
  rw [h127]
  simp [sFlip]

private def eqR (u v : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => true
  | n + 1 => (u (lo + n) == v (lo + n)) && eqR u v lo n

private def gtR (u v : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => cmpStep (u (lo + n)) (v (lo + n)) (gtR u v lo n)

private theorem eqR_add (u v : Nat → Bool) (lo n1 n2 : Nat) :
    eqR u v lo (n1 + n2) = (eqR u v (lo + n1) n2 && eqR u v lo n1) := by
  induction n2 with
  | zero => simp [eqR]
  | succ n2 ih =>
    rw [show n1 + (n2 + 1) = (n1 + n2) + 1 by omega]
    simp only [eqR, ih, show lo + (n1 + n2) = lo + n1 + n2 by omega, Bool.and_assoc]

private theorem gtR_add (u v : Nat → Bool) (lo n1 n2 : Nat) :
    gtR u v lo (n1 + n2) = (gtR u v (lo + n1) n2 || (eqR u v (lo + n1) n2 && gtR u v lo n1)) := by
  induction n2 with
  | zero => simp [gtR, eqR]
  | succ n2 ih =>
    rw [show n1 + (n2 + 1) = (n1 + n2) + 1 by omega]
    simp only [gtR, eqR, cmpStep, ih, show lo + (n1 + n2) = lo + n1 + n2 by omega]
    cases u (lo + n1 + n2) <;> cases v (lo + n1 + n2) <;>
      cases gtR u v (lo + n1) n2 <;> cases eqR u v (lo + n1) n2 <;> cases gtR u v lo n1 <;> rfl

private theorem geU_add (u v : Nat → Bool) (n1 n2 : Nat) :
    geU u v (n1 + n2) = (gtR u v n1 n2 || (eqR u v n1 n2 && geU u v n1)) := by
  induction n2 with
  | zero => simp [gtR, eqR]
  | succ n2 ih =>
    rw [show n1 + (n2 + 1) = (n1 + n2) + 1 by omega]
    simp only [geU, gtR, eqR, cmpStep, ih]
    cases u (n1 + n2) <;> cases v (n1 + n2) <;>
      cases gtR u v n1 n2 <;> cases eqR u v n1 n2 <;> cases geU u v n1 <;> rfl

private theorem comb3_gtR (u v : Nat → Bool) (lo a b c : Nat) :
    (gtR u v (lo + a + b) c || (eqR u v (lo + a + b) c &&
      (gtR u v (lo + a) b || (eqR u v (lo + a) b && gtR u v lo a)))) = gtR u v lo (a + b + c) := by
  rw [← gtR_add u v lo a b, Nat.add_assoc lo a b, ← gtR_add u v lo (a + b) c]

private theorem comb3_geU (u v : Nat → Bool) (a b c : Nat) :
    (gtR u v (a + b) c || (eqR u v (a + b) c &&
      (gtR u v a b || (eqR u v a b && geU u v a)))) = geU u v (a + b + c) := by
  rw [← geU_add u v a b, ← geU_add u v (a + b) c]

private theorem eqR_2 (u v : Nat → Bool) (lo : Nat) :
    eqR u v lo 2 = ((u lo == v lo) && (u (lo + 1) == v (lo + 1))) := by
  simp only [eqR, Nat.add_zero, Bool.and_true]
  rw [Bool.and_comm]

private theorem comb3_eqR (u v : Nat → Bool) (lo a b c : Nat) :
    (eqR u v lo a && eqR u v (lo + a) b && eqR u v (lo + a + b) c) = eqR u v lo (a + b + c) := by
  rw [eqR_add u v lo (a + b) c, eqR_add u v lo a b]
  simp only [Nat.add_assoc]
  cases eqR u v lo a <;> cases eqR u v (lo + a) b <;> cases eqR u v (lo + (a + b)) c <;> rfl

private theorem eqR_congr {u₁ u₂ v₁ v₂ : Nat → Bool} {lo n : Nat}
    (hu : ∀ j < n, u₁ (lo + j) = u₂ (lo + j)) (hv : ∀ j < n, v₁ (lo + j) = v₂ (lo + j)) :
    eqR u₁ v₁ lo n = eqR u₂ v₂ lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [eqR, hu n (by omega), hv n (by omega),
               ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega))]

private theorem gtR_congr {u₁ u₂ v₁ v₂ : Nat → Bool} {lo n : Nat}
    (hu : ∀ j < n, u₁ (lo + j) = u₂ (lo + j)) (hv : ∀ j < n, v₁ (lo + j) = v₂ (lo + j)) :
    gtR u₁ v₁ lo n = gtR u₂ v₂ lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [gtR, hu n (by omega), hv n (by omega),
               ih (fun j hj => hu j (by omega)) (fun j hj => hv j (by omega))]

set_option maxRecDepth 65536 in
private theorem max_out_ports_ok :
    epfl_max_opt.outputPorts.all (fun p =>
      match p.bits with | [.net nid] => decide (514 ≤ nid && nid < 644) | _ => false) = true := by
  decide

private theorem max_spec_of_out (env : NetEnv) (t : Nat)
    (hRes127 : env t 641 = vecMux (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0)))
                                  (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
                                  (geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
                                       (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0)))) 127)
    (hResLo : ∀ i < 127, env t (514 + i) =
      vecMux (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0)))
             (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
             (geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
                  (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0)))) i)
    (hAddr0 : env t 642 =
      if geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
             (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0)))
      then geS (inVec (env t) 3) (inVec (env t) 2)
      else geS (inVec (env t) 1) (inVec (env t) 0))
    (hAddr1 : env t 643 =
      geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
          (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))))
    (p : Port) (hp : p ∈ epfl_max_opt.outputPorts) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hpOk := List.all_eq_true.mp max_out_ports_ok p hp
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
        have hBit : evalBitAt (env t) (.net nid) = maxOutBitVal (env t) nid := by
          simp only [evalBitAt, maxOutBitVal]
          by_cases hlt : nid < 642
          · simp only [hpOk.1, hlt, decide_true, Bool.and_self, ↓reduceIte]
            by_cases h127 : nid = 641
            · subst h127; apply hRes127
            · have hr := hResLo (nid - 514) (by omega)
              rw [show 514 + (nid - 514) = nid by omega] at hr
              apply hr
          · by_cases ha0eq : nid = 642
            · subst ha0eq; simp [hAddr0]
            · have ha1eq : nid = 643 := by omega
              subst ha1eq; simp [hAddr1]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [maxPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ## 5. Structural Spec Proof for `epfl_max_opt` (Shared Bridge via `epfl_max_syncEquiv`) -/

private def maxBaseId : Nat := 6624

private def cmpGP (u v : Nat → Bool) (lo : Nat) : Nat → Bool × Bool
  | 0     => (u lo && !v lo, u lo || !v lo)
  | k + 1 =>
    let (gL, pL) := cmpGP u v lo k
    let gH := u (lo + k + 1) && !v (lo + k + 1)
    let pH := u (lo + k + 1) || !v (lo + k + 1)
    (gH || (pH && gL), pH && pL)

private theorem cmpGP_split (u v : Nat → Bool) (lo k₁ k₂ : Nat) :
    let (g1, p1) := cmpGP u v lo k₁
    let (g2, p2) := cmpGP u v (lo + k₁ + 1) k₂
    cmpGP u v lo (k₁ + 1 + k₂) = (g2 || (p2 && g1), p2 && p1) := by
  induction k₂ with
  | zero => simp only [cmpGP]
  | succ k₂ ih =>
    rw [show k₁ + 1 + (k₂ + 1) = (k₁ + 1 + k₂) + 1 by omega]
    simp only [cmpGP]
    rw [ih, show lo + (k₁ + 1 + k₂) + 1 = lo + k₁ + 1 + k₂ + 1 by omega]
    cases cmpGP u v (lo + k₁ + 1) k₂ with
    | mk g2 p2 =>
      cases cmpGP u v lo k₁ with
      | mk g1 p1 =>
        cases u (lo + k₁ + 1 + k₂ + 1) <;> cases v (lo + k₁ + 1 + k₂ + 1) <;>
          cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> rfl

private theorem cmpGP_zero_geU (u v : Nat → Bool) (k : Nat) :
    let (g, p) := cmpGP u v 0 k
    (g || p) = geU u v (k + 1) := by
  induction k with
  | zero => simp only [cmpGP, geU]; cases u 0 <;> cases v 0 <;> rfl
  | succ k ih =>
    rw [cmpGP, geU]; simp only [Nat.zero_add]
    cases hgp : cmpGP u v 0 k with
    | mk g p =>
      rw [hgp] at ih; dsimp only at ih ⊢; rw [← ih]
      cases u (k + 1) <;> cases v (k + 1) <;> cases g <;> cases p <;> rfl

private theorem geU_split (u v : Nat → Bool) (k₁ k₂ : Nat) :
    let (g2, p2) := cmpGP u v (k₁ + 1) k₂
    geU u v (k₁ + 1 + k₂ + 1) = (g2 || (p2 && geU u v (k₁ + 1))) := by
  have h1 := cmpGP_zero_geU u v (k₁ + 1 + k₂)
  have h2 := cmpGP_zero_geU u v k₁
  have hsp := cmpGP_split u v 0 k₁ k₂
  simp only [Nat.zero_add] at hsp
  cases hgp1 : cmpGP u v 0 k₁ with
  | mk g1 p1 =>
    cases hgp2 : cmpGP u v (k₁ + 1) k₂ with
    | mk g2 p2 =>
      rw [hgp1, hgp2] at hsp; rw [hsp] at h1; rw [hgp1] at h2
      dsimp only at h1 h2 ⊢; rw [← h1, ← h2]
      cases g2 <;> cases p2 <;> cases g1 <;> cases p1 <;> rfl

private def gpNodeVal (u v : Nat → Bool) (lo hi : Nat) : Bool :=
  if lo == 0 then geU u v (hi + 1) else (cmpGP u v lo (hi - lo)).1

private def gpNodesValid (u v : Nat → Bool) (st : Nat → Bool) :
    List (Bit × Option Bit) → Nat → Prop
  | [], lo => lo = 128
  | (gB, pB?) :: rest, lo =>
    ∃ hi, lo ≤ hi ∧ hi < 128 ∧
      evalBitAt st gB = gpNodeVal u v lo hi ∧
      (lo = 0 ∧ pB? = none ∨
        lo > 0 ∧ ∃ pB, pB? = some pB ∧ evalBitAt st pB = (cmpGP u v lo (hi - lo)).2) ∧
      gpNodesValid u v st rest (hi + 1)

private def checkRad3Level (tr : BitTrie (Option Cell)) (lvlBase : Nat) :
    List (Bit × Option Bit) → List Nat → Nat → Option (List (Bit × Option Bit))
  | [], [], _ => some []
  | (g0, p0) :: (g1, some p1) :: rest, 2 :: szs, blk =>
    let b := lvlBase + blk * 6
    let t := Bit.net b
    let g := Bit.net (b + 1)
    if isAndOf 14 tr t p1 g0 && isOrOf 14 tr g g1 t then
      match p0 with
      | some p0b =>
        let p := Bit.net (b + 2)
        if isAndOf 14 tr p p1 p0b then
          (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
        else none
      | none =>
        (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
    else none
  | (g0, p0) :: (g1, some p1) :: (g2, some p2) :: rest, 3 :: szs, blk =>
    let b := lvlBase + blk * 6
    let p21 := Bit.net b
    let t21 := Bit.net (b + 1)
    let g21 := Bit.net (b + 2)
    let t0  := Bit.net (b + 3)
    let g   := Bit.net (b + 4)
    if isAndOf 14 tr p21 p2 p1 && isAndOf 14 tr t21 p2 g1 &&
       isOrOf  14 tr g21 g2 t21 && isAndOf 14 tr t0 p21 g0 && isOrOf 14 tr g g21 t0 then
      match p0 with
      | some p0b =>
        let p := Bit.net (b + 5)
        if isAndOf 14 tr p p21 p0b then
          (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
        else none
      | none =>
        (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
    else none
  | _, _, _ => none

private def checkRad3Leaves (tr : BitTrie (Option Cell)) (baseId cid xk yk : Nat) :
    Option (List (Bit × Option Bit)) :=
  let cb := cmpBaseOf baseId cid
  let ok := (List.range 128).all fun i =>
    let a := if i == 127 then invInBit baseId xk 127 else inBit xk i
    let b := if i == 127 then inBit yk 127 else invInBit baseId yk i
    let gB := Bit.net (cb + 2 * i)
    if i == 0 then isOrOf 14 tr gB a b
    else
      let pB := Bit.net (cb + 2 * i + 1)
      isAndOf 14 tr gB a b && isOrOf 14 tr pB a b
  if ok then
    some ((List.range 128).map fun i =>
      (Bit.net (cb + 2 * i), if i == 0 then none else some (Bit.net (cb + 2 * i + 1))))
  else none

private def checkRad3Cmp (tr : BitTrie (Option Cell)) (baseId cid xk yk : Nat) : Bool :=
  let cb := cmpBaseOf baseId cid
  match checkRad3Leaves tr baseId cid xk yk with
  | none => false
  | some n0 =>
    match checkRad3Level tr (cb + rad3LvlOff 0) n0 (rad3Sched.getD 0 []) 0 with
    | none => false
    | some n1 =>
      match checkRad3Level tr (cb + rad3LvlOff 1) n1 (rad3Sched.getD 1 []) 0 with
      | none => false
      | some n2 =>
        match checkRad3Level tr (cb + rad3LvlOff 2) n2 (rad3Sched.getD 2 []) 0 with
        | none => false
        | some n3 =>
          match checkRad3Level tr (cb + rad3LvlOff 3) n3 (rad3Sched.getD 3 []) 0 with
          | none => false
          | some n4 =>
            match checkRad3Level tr (cb + rad3LvlOff 4) n4 (rad3Sched.getD 4 []) 0 with
            | some [(rootB, none)] => decide (rootB = cmpOutBit baseId cid)
            | _ => false

private def checkGateMux14 (tr : BitTrie (Option Cell)) (a b s ns t0 t1 y : Bit) : Bool :=
  isAndOf 14 tr t0 ns a && isAndOf 14 tr t1 s b && isOrOf 14 tr y t0 t1

private def checkMaxOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 14 m.cells
  let baseId := maxBaseId
  ([0, 1, 2].all fun k => (List.range 127).all fun i =>
    isNotOf 14 tr (invInBit baseId k i) (inBit k i)) &&
  ([1, 2, 3].all fun k => isNotOf 14 tr (invInBit baseId k 127) (inBit k 127)) &&
  checkRad3Cmp tr baseId 0 1 0 &&
  checkRad3Cmp tr baseId 1 2 0 &&
  checkRad3Cmp tr baseId 2 3 0 &&
  checkRad3Cmp tr baseId 3 2 1 &&
  checkRad3Cmp tr baseId 4 3 1 &&
  checkRad3Cmp tr baseId 5 3 2 &&
  let c10 := cmpOutBit baseId 0
  let c20 := cmpOutBit baseId 1
  let c30 := cmpOutBit baseId 2
  let c21 := cmpOutBit baseId 3
  let c31 := cmpOutBit baseId 4
  let c32 := cmpOutBit baseId 5
  let ctrl := baseId + 4736
  let hi0 := Bit.net ctrl
  let hi1 := Bit.net (ctrl + 1)
  let nc10 := Bit.net (ctrl + 2)
  let nc32 := Bit.net (ctrl + 3)
  let addr1 := Bit.net 643
  let na1 := Bit.net (ctrl + 6)
  let addr0 := Bit.net 642
  let s01 := Bit.net (ctrl + 9)
  let s23 := Bit.net (ctrl + 10)
  isOrOf  14 tr hi0 c20 c30 &&
  isOrOf  14 tr hi1 c21 c31 &&
  isNotOf 14 tr nc10 c10 &&
  isNotOf 14 tr nc32 c32 &&
  checkGateMux14 tr hi0 hi1 c10 nc10 (.net (ctrl + 4)) (.net (ctrl + 5)) addr1 &&
  isNotOf 14 tr na1 addr1 &&
  checkGateMux14 tr c10 c32 addr1 na1 (.net (ctrl + 7)) (.net (ctrl + 8)) addr0 &&
  isAndOf 14 tr s01 (inBit 0 127) (inBit 1 127) &&
  isAndOf 14 tr s23 (inBit 2 127) (inBit 3 127) &&
  isAndOf 14 tr (.net 641) s01 s23 &&
  let muxBase := ctrl + 16
  (List.range 127).all fun i =>
    let b := muxBase + 8 * i
    let m01 := Bit.net (b + 2)
    let m23 := Bit.net (b + 5)
    checkGateMux14 tr (inBit 0 i) (inBit 1 i) c10   nc10 (.net b)       (.net (b + 1)) m01 &&
    checkGateMux14 tr (inBit 2 i) (inBit 3 i) c32   nc32 (.net (b + 3)) (.net (b + 4)) m23 &&
    checkGateMux14 tr m01         m23         addr1 na1  (.net (b + 6)) (.net (b + 7)) (.net (514 + i))

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem max_opt_struct_ok : checkMaxOptStruct epfl_max_opt = true := by decide

private theorem combine2_gp_val (u v : Nat → Bool) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid + 1 ≤ hi) :
    let (g2, p2) := cmpGP u v (mid + 1) (hi - (mid + 1))
    (g2 || (p2 && gpNodeVal u v lo mid)) = gpNodeVal u v lo hi := by
  dsimp only
  by_cases h0 : lo = 0
  · subst h0
    simp only [gpNodeVal, beq_self_eq_true, ↓reduceIte]
    have hsp := geU_split u v mid (hi - (mid + 1))
    rw [show mid + 1 + (hi - (mid + 1)) + 1 = hi + 1 by omega] at hsp
    simpa using hsp.symm
  · have hb : (lo == 0) = false := by simp [h0]
    simp only [gpNodeVal, hb, Bool.false_eq_true, ↓reduceIte]
    have hsp := cmpGP_split u v lo (mid - lo) (hi - (mid + 1))
    rw [show lo + (mid - lo) + 1 = mid + 1 by omega,
        show (mid - lo) + 1 + (hi - (mid + 1)) = hi - lo by omega] at hsp
    cases hgp1 : cmpGP u v lo (mid - lo) with
    | mk g1 p1 =>
      cases hgp2 : cmpGP u v (mid + 1) (hi - (mid + 1)) with
      | mk g2 p2 => rw [hgp1, hgp2] at hsp; simp [hsp]

private theorem combine2_p_val (u v : Nat → Bool) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid + 1 ≤ hi) :
    ((cmpGP u v (mid + 1) (hi - (mid + 1))).2 && (cmpGP u v lo (mid - lo)).2) =
      (cmpGP u v lo (hi - lo)).2 := by
  have hsp := cmpGP_split u v lo (mid - lo) (hi - (mid + 1))
  rw [show lo + (mid - lo) + 1 = mid + 1 by omega,
      show (mid - lo) + 1 + (hi - (mid + 1)) = hi - lo by omega] at hsp
  cases hgp1 : cmpGP u v lo (mid - lo) with
  | mk g1 p1 =>
    cases hgp2 : cmpGP u v (mid + 1) (hi - (mid + 1)) with
    | mk g2 p2 => rw [hgp1, hgp2] at hsp; simp [hsp]

private theorem checkRad3Level_two (tr : BitTrie (Option Cell)) (lvlBase : Nat)
    (g0 g1 p1 : Bit) (p0 : Option Bit) (rest : List (Bit × Option Bit)) (szs : List Nat) (blk : Nat) :
    checkRad3Level tr lvlBase ((g0, p0) :: (g1, some p1) :: rest) (2 :: szs) blk =
      let b := lvlBase + blk * 6
      let t := Bit.net b
      let g := Bit.net (b + 1)
      if isAndOf 14 tr t p1 g0 && isOrOf 14 tr g g1 t then
        match p0 with
        | some p0b =>
          let p := Bit.net (b + 2)
          if isAndOf 14 tr p p1 p0b then
            (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
          else none
        | none => (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
      else none := by cases p0 <;> rfl

private theorem checkRad3Level_three (tr : BitTrie (Option Cell)) (lvlBase : Nat)
    (g0 g1 g2 p1 p2 : Bit) (p0 : Option Bit) (rest : List (Bit × Option Bit)) (szs : List Nat) (blk : Nat) :
    checkRad3Level tr lvlBase ((g0, p0) :: (g1, some p1) :: (g2, some p2) :: rest) (3 :: szs) blk =
      let b := lvlBase + blk * 6
      let p21 := Bit.net b
      let t21 := Bit.net (b + 1)
      let g21 := Bit.net (b + 2)
      let t0  := Bit.net (b + 3)
      let g   := Bit.net (b + 4)
      if isAndOf 14 tr p21 p2 p1 && isAndOf 14 tr t21 p2 g1 &&
         isOrOf  14 tr g21 g2 t21 && isAndOf 14 tr t0 p21 g0 && isOrOf 14 tr g g21 t0 then
        match p0 with
        | some p0b =>
          let p := Bit.net (b + 5)
          if isAndOf 14 tr p p21 p0b then
            (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, some p) :: ·)
          else none
        | none => (checkRad3Level tr lvlBase rest szs (blk + 1)).map ((g, none) :: ·)
      else none := by cases p0 <;> rfl

private theorem checkRad3Level_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {u v : Nat → Bool} {lvlBase : Nat} :
    ∀ (szs : List Nat) (nodes nxt : List (Bit × Option Bit)) (lo blk : Nat),
      gpNodesValid u v (env t) nodes lo →
      checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase nodes szs blk = some nxt →
      gpNodesValid u v (env t) nxt lo := by
  intro szs
  induction szs with
  | nil =>
    intro nodes nxt lo blk hval hchk
    cases nodes with
    | nil => simp only [checkRad3Level, Option.some.injEq] at hchk; subst hchk; apply hval
    | cons _ _ => simp [checkRad3Level] at hchk
  | cons sz szs ih =>
    intro nodes nxt lo blk hval hchk
    cases sz with
    | zero => simp [checkRad3Level] at hchk
    | succ sz1 =>
      cases sz1 with
      | zero => simp [checkRad3Level] at hchk
      | succ sz2 =>
        cases sz2 with
        | zero =>
          cases nodes with
          | nil => simp [checkRad3Level] at hchk
          | cons n0 rest0 =>
            cases rest0 with
            | nil => simp [checkRad3Level] at hchk
            | cons n1 rest =>
              rcases n0 with ⟨g0, p0⟩; rcases n1 with ⟨g1, p1?⟩
              cases p1? with
              | none => simp [checkRad3Level] at hchk
              | some p1 =>
                obtain ⟨hi0, hlo0, hhi0, hg0, hp0, hval1⟩ := hval
                obtain ⟨hi1, hlo1, hhi1, hg1, hp1, hval2⟩ := hval1
                have hp1Eq : evalBitAt (env t) p1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2 := by
                  rcases hp1 with ⟨hbad, _⟩ | ⟨_, p1', hsome, hp1e⟩
                  · omega
                  · simp only [Option.some.injEq] at hsome; subst hsome; apply hp1e
                have hg1Eq : evalBitAt (env t) g1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1 := by
                  have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                  simpa [gpNodeVal, hne] using hg1
                change checkRad3Level _ _ _ (2 :: szs) _ = _ at hchk
                rw [checkRad3Level_two] at hchk; dsimp only at hchk
                split at hchk
                · next hcond =>
                  simp only [Bool.and_eq_true] at hcond
                  have et := isAndOf_sound hv hcond.1 t
                  have eg := isOrOf_sound hv hcond.2 t
                  have hGcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 1)) = gpNodeVal u v lo hi1 := by
                    rw [eg, et, hg1Eq, hp1Eq, hg0]; apply combine2_gp_val u v hlo0 hlo1
                  cases p0 with
                  | none =>
                    dsimp only at hchk
                    cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                    | none => rw [hrec] at hchk; simp at hchk
                    | some nxtR =>
                      rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk; subst hchk
                      have hloZ : lo = 0 := by
                        rcases hp0 with ⟨hz, _⟩ | ⟨_, _, hbad, _⟩
                        · apply hz
                        · cases hbad
                      refine ⟨hi1, by omega, hhi1, hGcomb, Or.inl ⟨hloZ, rfl⟩, ih rest nxtR (hi1 + 1) (blk + 1) hval2 hrec⟩
                  | some p0b =>
                    dsimp only at hchk
                    split at hchk
                    · next hpChk =>
                      cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                      | none => rw [hrec] at hchk; simp at hchk
                      | some nxtR =>
                        rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk; subst hchk
                        have ⟨hloPos, hp0Eq⟩ : lo > 0 ∧ evalBitAt (env t) p0b = (cmpGP u v lo (hi0 - lo)).2 := by
                          rcases hp0 with ⟨_, hbad⟩ | ⟨hpos, p0', hsome, hp0e⟩
                          · cases hbad
                          · simp only [Option.some.injEq] at hsome; subst hsome; refine ⟨hpos, hp0e⟩
                        have ep := isAndOf_sound hv hpChk t
                        have hPcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 2)) = (cmpGP u v lo (hi1 - lo)).2 := by
                          rw [ep, hp1Eq, hp0Eq]; apply combine2_p_val u v hlo0 hlo1
                        refine ⟨hi1, by omega, hhi1, hGcomb, Or.inr ⟨hloPos, _, rfl, hPcomb⟩,
                          ih rest nxtR (hi1 + 1) (blk + 1) hval2 hrec⟩
                    · cases hchk
                · cases hchk
        | succ sz3 =>
          cases sz3 with
          | zero =>
            cases nodes with
            | nil => simp [checkRad3Level] at hchk
            | cons n0 rest0 =>
              cases rest0 with
              | nil => simp [checkRad3Level] at hchk
              | cons n1 rest1 =>
                cases rest1 with
                | nil => simp [checkRad3Level] at hchk
                | cons n2 rest =>
                  rcases n0 with ⟨g0, p0⟩; rcases n1 with ⟨g1, p1?⟩; rcases n2 with ⟨g2, p2?⟩
                  cases p1? with
                  | none => simp [checkRad3Level] at hchk
                  | some p1 =>
                    cases p2? with
                    | none => simp [checkRad3Level] at hchk
                    | some p2 =>
                      obtain ⟨hi0, hlo0, hhi0, hg0, hp0, hval1⟩ := hval
                      obtain ⟨hi1, hlo1, hhi1, hg1, hp1, hval2⟩ := hval1
                      obtain ⟨hi2, hlo2, hhi2, hg2, hp2, hval3⟩ := hval2
                      have hp1Eq : evalBitAt (env t) p1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2 := by
                        rcases hp1 with ⟨hbad, _⟩ | ⟨_, p1', hsome, hp1e⟩
                        · omega
                        · simp only [Option.some.injEq] at hsome; subst hsome; apply hp1e
                      have hg1Eq : evalBitAt (env t) g1 = (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1 := by
                        have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                        simpa [gpNodeVal, hne] using hg1
                      have hp2Eq : evalBitAt (env t) p2 = (cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 := by
                        rcases hp2 with ⟨hbad, _⟩ | ⟨_, p2', hsome, hp2e⟩
                        · omega
                        · simp only [Option.some.injEq] at hsome; subst hsome; apply hp2e
                      have hg2Eq : evalBitAt (env t) g2 = (cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).1 := by
                        have hne : (hi1 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                        simpa [gpNodeVal, hne] using hg2
                      change checkRad3Level _ _ _ (3 :: szs) _ = _ at hchk
                      rw [checkRad3Level_three] at hchk; dsimp only at hchk
                      split at hchk
                      · next hcond =>
                        simp only [Bool.and_eq_true] at hcond
                        obtain ⟨⟨⟨⟨hp21, ht21⟩, hg21⟩, ht0⟩, hg⟩ := hcond
                        have ep21 := isAndOf_sound hv hp21 t; have et21 := isAndOf_sound hv ht21 t
                        have eg21 := isOrOf_sound hv hg21 t; have et0 := isAndOf_sound hv ht0 t
                        have eg := isOrOf_sound hv hg t
                        have hgp21_g : (cmpGP u v (hi0 + 1) (hi2 - (hi0 + 1))).1 =
                            ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).1 ||
                             ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 &&
                              (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).1)) := by
                          have hne : (hi0 + 1 == 0) = false := by rw [beq_eq_false_iff_ne]; omega
                          simpa [gpNodeVal, hne] using (combine2_gp_val u v hlo1 hlo2).symm
                        have hgp21_p : (cmpGP u v (hi0 + 1) (hi2 - (hi0 + 1))).2 =
                            ((cmpGP u v (hi1 + 1) (hi2 - (hi1 + 1))).2 &&
                             (cmpGP u v (hi0 + 1) (hi1 - (hi0 + 1))).2) :=
                          (combine2_p_val u v hlo1 hlo2).symm
                        have hGcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 4)) = gpNodeVal u v lo hi2 := by
                          rw [eg, eg21, et21, et0, ep21, hg2Eq, hp2Eq, hg1Eq, hp1Eq, hg0, ← hgp21_g, ← hgp21_p]
                          apply combine2_gp_val u v hlo0 (by omega)
                        cases p0 with
                        | none =>
                          dsimp only at hchk
                          cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                          | none => rw [hrec] at hchk; simp at hchk
                          | some nxtR =>
                            rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk; subst hchk
                            have hloZ : lo = 0 := by
                              rcases hp0 with ⟨hz, _⟩ | ⟨_, _, hbad, _⟩
                              · apply hz
                              · cases hbad
                            refine ⟨hi2, by omega, hhi2, hGcomb, Or.inl ⟨hloZ, rfl⟩, ih rest nxtR (hi2 + 1) (blk + 1) hval3 hrec⟩
                        | some p0b =>
                          dsimp only at hchk
                          split at hchk
                          · next hpChk =>
                            cases hrec : checkRad3Level (buildOutCellTrie 14 m.cells) lvlBase rest szs (blk + 1) with
                            | none => rw [hrec] at hchk; simp at hchk
                            | some nxtR =>
                              rw [hrec] at hchk; simp only [Option.map_some, Option.some.injEq] at hchk; subst hchk
                              have ⟨hloPos, hp0Eq⟩ : lo > 0 ∧ evalBitAt (env t) p0b = (cmpGP u v lo (hi0 - lo)).2 := by
                                rcases hp0 with ⟨_, hbad⟩ | ⟨hpos, p0', hsome, hp0e⟩
                                · cases hbad
                                · simp only [Option.some.injEq] at hsome; subst hsome; refine ⟨hpos, hp0e⟩
                              have ep := isAndOf_sound hv hpChk t
                              have hPcomb : evalBitAt (env t) (.net (lvlBase + blk * 6 + 5)) = (cmpGP u v lo (hi2 - lo)).2 := by
                                rw [ep, ep21, hp2Eq, hp1Eq, hp0Eq, ← hgp21_p]
                                apply combine2_p_val u v hlo0 (by omega)
                              refine ⟨hi2, by omega, hhi2, hGcomb, Or.inr ⟨hloPos, _, rfl, hPcomb⟩,
                                ih rest nxtR (hi2 + 1) (blk + 1) hval3 hrec⟩
                          · cases hchk
                      · cases hchk
          | succ _ => simp [checkRad3Level] at hchk

private theorem checkRad3Leaves_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {baseId cid xk yk : Nat} {n0 : List (Bit × Option Bit)}
    (hInvY : ∀ i < 127, evalBitAt (env t) (invInBit baseId yk i) = !inVec (env t) yk i)
    (hInvX : evalBitAt (env t) (invInBit baseId xk 127) = !inVec (env t) xk 127)
    (h : checkRad3Leaves (buildOutCellTrie 14 m.cells) baseId cid xk yk = some n0) :
    gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t) n0 0 := by
  simp only [checkRad3Leaves] at h
  split at h
  · next hok =>
    simp only [Option.some.injEq] at h; subst h; simp only [List.all_eq_true] at hok
    have hrec : ∀ d, d ≤ 128 →
        gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t)
          ((List.range d).map fun j =>
            let i := (128 - d) + j
            (Bit.net (cmpBaseOf baseId cid + 2 * i),
             if i == 0 then none else some (Bit.net (cmpBaseOf baseId cid + 2 * i + 1)))) (128 - d) := by
      intro d
      induction d with
      | zero => intro _; rfl
      | succ d ih =>
        intro hd
        have hi : 128 - (d + 1) < 128 := by omega
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        have hmap : ((fun j =>
            (Bit.net (cmpBaseOf baseId cid + 2 * (128 - (d + 1) + j)),
             if 128 - (d + 1) + j == 0 then none
             else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - (d + 1) + j) + 1)))) ∘ (· + 1)) =
            (fun j =>
            (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j)),
             if 128 - d + j == 0 then none
             else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j) + 1)))) := by
          funext j; dsimp only [Function.comp_apply]
          rw [show 128 - (d + 1) + (j + 1) = 128 - d + j by omega]
        rw [hmap]
        have hTail := ih (by omega)
        have hi_ok := hok (128 - (d + 1)) (List.mem_range.mpr hi)
        rw [Nat.add_zero]
        have hTail' : gpNodesValid (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) (env t)
            ((List.range d).map fun j =>
              (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j)),
               if 128 - d + j == 0 then none
               else some (Bit.net (cmpBaseOf baseId cid + 2 * (128 - d + j) + 1))))
            (128 - (d + 1) + 1) := by
          rw [show 128 - (d + 1) + 1 = 128 - d by omega]; apply hTail
        clear hTail hmap ih
        generalize 128 - (d + 1) = i at hi hi_ok hTail' ⊢
        refine ⟨i, le_refl _, hi, ?_, ?_, hTail'⟩
        · by_cases h0 : i = 0
          · subst h0
            simp only [beq_self_eq_true, show (0 == 127) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hi_ok
            have eor := isOrOf_sound hv hi_ok t
            simp only [gpNodeVal, beq_self_eq_true, ↓reduceIte, geU, sFlip,
                       show (0 == 127) = false from rfl, Bool.false_eq_true, Bool.and_true, Bool.or_self]
            rw [eor, hInvY 0 (by omega)]; simp only [inBit, evalBitAt, inVec, Nat.add_zero]
            cases env t (2 + xk * 128) <;> cases env t (2 + yk * 128) <;> rfl
          · have h0b : (i == 0) = false := by simp [h0]
            simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi_ok
            have eand := isAndOf_sound hv hi_ok.1 t
            simp only [gpNodeVal, h0b, Bool.false_eq_true, ↓reduceIte, Nat.sub_self, cmpGP]
            by_cases h127 : i = 127
            · subst h127; simp only [beq_self_eq_true, ↓reduceIte] at eand
              rw [eand, hInvX]; simp [sFlip, inBit, inVec, evalBitAt]
            · have h127b : (i == 127) = false := by simp [h127]
              simp only [h127b, Bool.false_eq_true, ↓reduceIte] at eand
              rw [eand, hInvY i (by omega)]; simp [sFlip, h127b, inBit, inVec, evalBitAt]
        · by_cases h0 : i = 0
          · subst h0; left; simp
          · right
            have h0b : (i == 0) = false := by simp [h0]
            simp only [h0b, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hi_ok ⊢
            have eor := isOrOf_sound hv hi_ok.2 t
            refine ⟨by omega, _, rfl, ?_⟩
            simp only [Nat.sub_self, cmpGP]
            by_cases h127 : i = 127
            · subst h127; simp only [beq_self_eq_true, ↓reduceIte] at eor
              rw [eor, hInvX]; simp [sFlip, inBit, inVec, evalBitAt]
            · have h127b : (i == 127) = false := by simp [h127]
              simp only [h127b, Bool.false_eq_true, ↓reduceIte] at eor
              rw [eor, hInvY i (by omega)]; simp [sFlip, h127b, inBit, inVec, evalBitAt]
    simpa using hrec 128 (by omega)
  · cases h

private theorem checkRad3Cmp_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {baseId cid xk yk : Nat}
    (hInvY : ∀ i < 127, evalBitAt (env t) (invInBit baseId yk i) = !inVec (env t) yk i)
    (hInvX : evalBitAt (env t) (invInBit baseId xk 127) = !inVec (env t) xk 127)
    (h : checkRad3Cmp (buildOutCellTrie 14 m.cells) baseId cid xk yk = true) :
    evalBitAt (env t) (cmpOutBit baseId cid) = geS (inVec (env t) xk) (inVec (env t) yk) := by
  simp only [checkRad3Cmp] at h
  cases hl : checkRad3Leaves (buildOutCellTrie 14 m.cells) baseId cid xk yk with
  | none => rw [hl] at h; cases h
  | some n0 =>
    rw [hl] at h; dsimp only at h
    cases h0 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 0) n0 (rad3Sched.getD 0 []) 0 with
    | none => rw [h0] at h; cases h
    | some n1 =>
      rw [h0] at h; dsimp only at h
      cases h1 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 1) n1 (rad3Sched.getD 1 []) 0 with
      | none => rw [h1] at h; cases h
      | some n2 =>
        rw [h1] at h; dsimp only at h
        cases h2 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 2) n2 (rad3Sched.getD 2 []) 0 with
        | none => rw [h2] at h; cases h
        | some n3 =>
          rw [h2] at h; dsimp only at h
          cases h3 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 3) n3 (rad3Sched.getD 3 []) 0 with
          | none => rw [h3] at h; cases h
          | some n4 =>
            rw [h3] at h; dsimp only at h
            cases h4 : checkRad3Level (buildOutCellTrie 14 m.cells) (cmpBaseOf baseId cid + rad3LvlOff 4) n4 (rad3Sched.getD 4 []) 0 with
            | none => rw [h4] at h; cases h
            | some n5 =>
              rw [h4] at h
              cases n5 with
              | nil => simp at h
              | cons r rs =>
                cases rs with
                | cons _ _ => simp at h
                | nil =>
                  rcases r with ⟨rootB, rp⟩
                  cases rp with
                  | some _ => simp at h
                  | none =>
                    simp only [decide_eq_true_eq] at h; subst h
                    have v0 := checkRad3Leaves_sound hv t hInvY hInvX hl
                    have v1 := checkRad3Level_sound hv t _ _ _ _ _ v0 h0
                    have v2 := checkRad3Level_sound hv t _ _ _ _ _ v1 h1
                    have v3 := checkRad3Level_sound hv t _ _ _ _ _ v2 h2
                    have v4 := checkRad3Level_sound hv t _ _ _ _ _ v3 h3
                    have v5 := checkRad3Level_sound hv t _ _ _ _ _ v4 h4
                    obtain ⟨hi, _, _, hroot, _, hend⟩ := v5
                    simp only [gpNodesValid] at hend
                    have hhi : hi = 127 := by omega
                    subst hhi; simpa [gpNodeVal, geS] using hroot

private theorem checkGateMux14_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {a b s ns t0 t1 y : Bit}
    (hns : evalBitAt (env t) ns = !evalBitAt (env t) s)
    (h : checkGateMux14 (buildOutCellTrie 14 m.cells) a b s ns t0 t1 y = true) :
    evalBitAt (env t) y = if evalBitAt (env t) s then evalBitAt (env t) b else evalBitAt (env t) a := by
  simp only [checkGateMux14, Bool.and_eq_true] at h
  have e0 := isAndOf_sound hv h.1.1 t
  have e1 := isAndOf_sound hv h.1.2 t
  have ey := isOrOf_sound hv h.2 t
  rw [ey, e0, e1, hns]
  cases evalBitAt (env t) s <;> cases evalBitAt (env t) a <;> cases evalBitAt (env t) b <;> rfl

private theorem max_opt_spec (env : NetEnv) (hv : epfl_max_opt.valid env)
    (p : Port) (hp : p ∈ epfl_max_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hS := max_opt_struct_ok
  simp only [checkMaxOptStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hInvLow, hInvMsb⟩, hc0⟩, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩,
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hhi0, hhi1⟩, hnc10⟩, hnc32⟩, haddr1⟩, hna1⟩, haddr0⟩, hs01⟩, hs23⟩, hs127⟩, hMux⟩⟩ := hS
  have hIL : ∀ k ∈ [0, 1, 2], ∀ i < 127,
      evalBitAt (env t) (invInBit maxBaseId k i) = !inVec (env t) k i := by
    intro k hk i hi
    simpa [inBit, inVec, evalBitAt] using isNotOf_sound hv (hInvLow k hk i (List.mem_range.mpr hi)) t
  have hIM : ∀ k ∈ [1, 2, 3],
      evalBitAt (env t) (invInBit maxBaseId k 127) = !inVec (env t) k 127 := by
    intro k hk
    simpa [inBit, inVec, evalBitAt] using isNotOf_sound hv (hInvMsb k hk) t
  have e10 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 1 (by simp)) hc0
  have e20 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 2 (by simp)) hc1
  have e30 := checkRad3Cmp_sound hv t (hIL 0 (by simp)) (hIM 3 (by simp)) hc2
  have e21 := checkRad3Cmp_sound hv t (hIL 1 (by simp)) (hIM 2 (by simp)) hc3
  have e31 := checkRad3Cmp_sound hv t (hIL 1 (by simp)) (hIM 3 (by simp)) hc4
  have e32 := checkRad3Cmp_sound hv t (hIL 2 (by simp)) (hIM 3 (by simp)) hc5
  let m01V := vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))
  let m23V := vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2))
  have ehi0 := isOrOf_sound hv hhi0 t
  have ehi1 := isOrOf_sound hv hhi1 t
  have enc10 := isNotOf_sound hv hnc10 t
  have enc32 := isNotOf_sound hv hnc32 t
  have eaddr1 := checkGateMux14_sound hv t enc10 haddr1
  have hAddr1 : env t 643 = geS m23V m01V := by
    change evalBitAt (env t) (.net 643) = _
    simp only [eaddr1, ehi0, ehi1, e10, e20, e30, e21, e31]
    dsimp only [m01V, m23V]; symm; apply geS_allpairs_addr1
  have ena1 := isNotOf_sound hv hna1 t
  have eaddr0 := checkGateMux14_sound hv t ena1 haddr0
  have hAddr0 : env t 642 =
      if geS m23V m01V then geS (inVec (env t) 3) (inVec (env t) 2) else geS (inVec (env t) 1) (inVec (env t) 0) := by
    change evalBitAt (env t) (.net 642) = _
    simp only [eaddr0, evalBitAt_net, hAddr1, e10, e32]
  have hRes127 : env t 641 = vecMux m01V m23V (geS m23V m01V) 127 := by
    have e01 := isAndOf_sound hv hs01 t
    have e23 := isAndOf_sound hv hs23 t
    have er  := isAndOf_sound hv hs127 t
    simp only [evalBitAt, inBit] at e01 e23 er
    rw [er, e01, e23, maxSign_eq_and m01V m23V]
    dsimp only [m01V, m23V]
    rw [maxSign_eq_and (inVec (env t) 0) (inVec (env t) 1),
        maxSign_eq_and (inVec (env t) 2) (inVec (env t) 3)]
    simp [inVec]
  have hResLo : ∀ i < 127, env t (514 + i) = vecMux m01V m23V (geS m23V m01V) i := by
    intro i hi
    have hm := hMux i (List.mem_range.mpr hi)
    have em01 := checkGateMux14_sound hv t enc10 hm.1.1
    have em23 := checkGateMux14_sound hv t enc32 hm.1.2
    have eres := checkGateMux14_sound hv t ena1 hm.2
    change evalBitAt (env t) (.net (514 + i)) = _
    simp only [eres, em01, em23, evalBitAt_net, hAddr1, e10, e32, inBit, m01V, m23V, vecMux, inVec]
  apply max_spec_of_out env t hRes127 hResLo hAddr0 hAddr1 p hp

/-! ## 6. Structural Spec Proof for `epfl_max_size_opt` (`511` LUT-6s / `68` Levels) -/

private def checkSerialCmp127 (tr : BitTrie (Option Cell)) (base xk yk : Nat) : Bool :=
  checkLutMask 11 tr [inBit xk 0, inBit yk 0, inBit xk 1, inBit yk 1, inBit xk 2, inBit yk 2] (.net base) m_geU3 &&
  (List.range 62).all fun j =>
    let lo := 3 + 2 * j
    checkLutMask 11 tr [.net (base + j), inBit xk lo, inBit yk lo, inBit xk (lo + 1), inBit yk (lo + 1)]
      (.net (base + j + 1)) m_geStep5

private theorem checkSerialCmp127_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base xk yk : Nat} (h : checkSerialCmp127 (buildOutCellTrie 11 m.cells) base xk yk = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 62)) = geU (inVec (env t) xk) (inVec (env t) yk) 127 := by
  simp only [checkSerialCmp127, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨h0, hStep⟩ := h
  have hInv : ∀ j ≤ 62,
      evalBitAt (env t) (.net (base + j)) = geU (inVec (env t) xk) (inVec (env t) yk) (3 + 2 * j) := by
    intro j
    induction j with
    | zero =>
      intro _
      have e0 := checkLut6_sound hv ok_geU3 h0 t
      simpa [geU, cmpStep, inBit, inVec, evalBitAt] using e0
    | succ j ih =>
      intro hj
      have ePrev := ih (by omega)
      have eStep := checkLut5_sound hv ok_geStep5 (hStep j (List.mem_range.mpr (by omega))) t
      rw [show base + (j + 1) = base + j + 1 by omega, eStep, ePrev]
      rw [show 3 + 2 * (j + 1) = (3 + 2 * j + 1) + 1 by omega]
      simp [geU, cmpStep, inBit, inVec, evalBitAt]
  simpa using hInv 62 (by omega)

private def checkMaxSizeStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 11 m.cells
  let b := lutBaseId
  let u10 := Bit.net (b + 0 * 63 + 62)
  let u20 := Bit.net (b + 1 * 63 + 62)
  let u30 := Bit.net (b + 2 * 63 + 62)
  let u21 := Bit.net (b + 3 * 63 + 62)
  let u31 := Bit.net (b + 4 * 63 + 62)
  let u32 := Bit.net (b + 5 * 63 + 62)
  let ctrl := b + 378
  let c10 := Bit.net ctrl
  let c32 := Bit.net (ctrl + 1)
  let uTop := Bit.net (ctrl + 2)
  checkSerialCmp127 tr (b + 0 * 63) 1 0 &&
  checkSerialCmp127 tr (b + 1 * 63) 2 0 &&
  checkSerialCmp127 tr (b + 2 * 63) 3 0 &&
  checkSerialCmp127 tr (b + 3 * 63) 2 1 &&
  checkSerialCmp127 tr (b + 4 * 63) 3 1 &&
  checkSerialCmp127 tr (b + 5 * 63) 3 2 &&
  checkLutMask 11 tr [inBit 1 127, inBit 0 127, u10] c10 m_signCmp3 &&
  checkLutMask 11 tr [inBit 3 127, inBit 2 127, u32] c32 m_signCmp3 &&
  checkLutMask 11 tr [u20, u21, u30, u31, c10, c32] uTop m_mux4 &&
  checkLutMask 11 tr [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127, uTop] (.net 643) m_cTop5 &&
  checkLutMask 11 tr [c10, c32, .net 643] (.net 642) m_mux2 &&
  checkLutMask 11 tr [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127] (.net 641) m_and4 &&
  (List.range 127).all fun i =>
    checkLutMask 11 tr [inBit 0 i, inBit 1 i, inBit 2 i, inBit 3 i, .net 642, .net 643]
      (.net (514 + i)) m_mux4

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
private theorem max_size_struct_ok : checkMaxSizeStruct epfl_max_size_opt = true := by decide

private theorem max_size_spec (env : NetEnv) (hv : epfl_max_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_max_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hS := max_size_struct_ok
  simp only [checkMaxSizeStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hu10, hu20⟩, hu30⟩, hu21⟩, hu31⟩, hu32⟩,
          hc10⟩, hc32⟩, huTop⟩, ha1⟩, ha0⟩, hr127⟩, hMux⟩ := hS
  have eu10 := checkSerialCmp127_sound hv hu10 t
  have eu20 := checkSerialCmp127_sound hv hu20 t
  have eu30 := checkSerialCmp127_sound hv hu30 t
  have eu21 := checkSerialCmp127_sound hv hu21 t
  have eu31 := checkSerialCmp127_sound hv hu31 t
  have eu32 := checkSerialCmp127_sound hv hu32 t
  let v0 := inVec (env t) 0; let v1 := inVec (env t) 1
  let v2 := inVec (env t) 2; let v3 := inVec (env t) 3
  let m01V := vecMux v0 v1 (geS v1 v0)
  let m23V := vecMux v2 v3 (geS v3 v2)
  have ec10 : evalBitAt (env t) (.net (lutBaseId + 378)) = geS v1 v0 := by
    rw [checkLut3_sound hv ok_signCmp3 hc10 t, eu10, geS_eq_signStep]
    simp [inBit, evalBitAt, v0, v1, inVec]
  have ec32 : evalBitAt (env t) (.net (lutBaseId + 378 + 1)) = geS v3 v2 := by
    rw [checkLut3_sound hv ok_signCmp3 hc32 t, eu32, geS_eq_signStep]
    simp [inBit, evalBitAt, v2, v3, inVec]
  have euTop : evalBitAt (env t) (.net (lutBaseId + 378 + 2)) = geU m23V m01V 127 := by
    rw [checkLut6_sound hv ok_mux4 huTop t, eu20, eu21, eu30, eu31, ec10, ec32]
    dsimp only [m01V, m23V]
    cases h10 : geS v1 v0 <;> cases h32 : geS v3 v2 <;>
      (simp only [Bool.false_eq_true, ↓reduceIte]; apply geU_congr <;> intro i _ <;> simp [vecMux, v0, v1, v2, v3])
  have hAddr1 : env t 643 = geS m23V m01V := by
    change evalBitAt (env t) (.net 643) = _
    rw [checkLut5_sound hv ok_cTop5 ha1 t, euTop, geS_eq_signStep]
    have hm01s : m01V 127 = (v0 127 && v1 127) := maxSign_eq_and v0 v1
    have hm23s : m23V 127 = (v2 127 && v3 127) := maxSign_eq_and v2 v3
    rw [hm01s, hm23s]
    simp [inBit, evalBitAt, v0, v1, v2, v3, inVec]
  have hAddr0 : env t 642 = if geS m23V m01V then geS v3 v2 else geS v1 v0 := by
    change evalBitAt (env t) (.net 642) = _
    rw [checkLut3_sound hv ok_mux2 ha0 t, ec10, ec32, evalBitAt_net, hAddr1]
  have hRes127 : env t 641 = vecMux m01V m23V (geS m23V m01V) 127 := by
    change evalBitAt (env t) (.net 641) = _
    rw [checkLut4_sound hv ok_and4 hr127 t, maxSign_eq_and m01V m23V]
    dsimp only [m01V, m23V]
    rw [maxSign_eq_and v0 v1, maxSign_eq_and v2 v3]
    simp [inBit, evalBitAt_net, v0, v1, v2, v3, inVec, Bool.and_assoc]
  have hResLo : ∀ i < 127, env t (514 + i) = vecMux m01V m23V (geS m23V m01V) i := by
    intro i hi
    change evalBitAt (env t) (.net (514 + i)) = _
    rw [checkLut6_sound hv ok_mux4 (hMux i (List.mem_range.mpr hi)) t]
    simp only [inBit, evalBitAt_net, hAddr1, hAddr0]
    dsimp only [m01V, m23V, vecMux, v0, v1, v2, v3, inVec]
    cases geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
              (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))) <;>
      cases geS (inVec (env t) 3) (inVec (env t) 2) <;>
      cases geS (inVec (env t) 1) (inVec (env t) 0) <;> rfl
  apply max_spec_of_out env t hRes127 hResLo hAddr0 hAddr1 p hp

/-! ## 7. Structural Spec Proof for `epfl_max_depth_opt` (`967` LUT-6s / `6` Levels) -/

private def ckGt3 (tr : BitTrie (Option Cell)) (xk yk lo : Nat) (y : Bit) : Bool :=
  checkLutMask 11 tr (pair3 xk yk lo) y m_gtU3

private def ckEq3 (tr : BitTrie (Option Cell)) (xk yk lo : Nat) (y : Bit) : Bool :=
  checkLutMask 11 tr (pair3 xk yk lo) y m_eq3

private theorem ckGt3_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {xk yk lo : Nat} {y : Bit} (h : ckGt3 (buildOutCellTrie 11 m.cells) xk yk lo y = true) (t : Nat) :
    evalBitAt (env t) y = gtR (inVec (env t) xk) (inVec (env t) yk) lo 3 := by
  have e := checkLut6_sound hv ok_gtU3 h t
  simpa [gtR, cmpStep, inBit, inVec, evalBitAt, Nat.add_assoc] using e

private theorem ckEq3_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {xk yk lo : Nat} {y : Bit} (h : ckEq3 (buildOutCellTrie 11 m.cells) xk yk lo y = true) (t : Nat) :
    evalBitAt (env t) y = eqR (inVec (env t) xk) (inVec (env t) yk) lo 3 := by
  rw [checkLut6_sound hv ok_eq3 h t]
  simp only [inBit, evalBitAt, eqR, inVec, Nat.add_zero, Nat.add_assoc, Bool.and_true]
  grind

private def checkBlock27Ge (tr : BitTrie (Option Cell)) (base xk yk : Nat) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  checkLutMask 11 tr (pair3 xk yk 0) (n 0) m_geU3 &&
  ckGt3 tr xk yk 3 (n 1) && ckEq3 tr xk yk 3 (n 2) &&
  ckGt3 tr xk yk 6 (n 3) && ckEq3 tr xk yk 6 (n 4) &&
  checkLutMask 11 tr [n 0, n 1, n 2, n 3, n 4] (n 5) m_comb3G &&
  ckGt3 tr xk yk 9 (n 6) && ckEq3 tr xk yk 9 (n 7) &&
  ckGt3 tr xk yk 12 (n 8) && ckEq3 tr xk yk 12 (n 9) &&
  ckGt3 tr xk yk 15 (n 10) && ckEq3 tr xk yk 15 (n 11) &&
  checkLutMask 11 tr [n 6, n 8, n 9, n 10, n 11] (n 12) m_comb3G &&
  checkLutMask 11 tr [n 7, n 9, n 11] (n 13) m_and3 &&
  ckGt3 tr xk yk 18 (n 14) && ckEq3 tr xk yk 18 (n 15) &&
  ckGt3 tr xk yk 21 (n 16) && ckEq3 tr xk yk 21 (n 17) &&
  ckGt3 tr xk yk 24 (n 18) && ckEq3 tr xk yk 24 (n 19) &&
  checkLutMask 11 tr [n 14, n 16, n 17, n 18, n 19] (n 20) m_comb3G &&
  checkLutMask 11 tr [n 15, n 17, n 19] (n 21) m_and3 &&
  checkLutMask 11 tr [n 5, n 12, n 13, n 20, n 21] (n 22) m_comb3G

private theorem checkBlock27Ge_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base xk yk : Nat} (h : checkBlock27Ge (buildOutCellTrie 11 m.cells) base xk yk = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 22)) = geU (inVec (env t) xk) (inVec (env t) yk) 27 := by
  simp only [checkBlock27Ge, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
          h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩ := h
  let u := inVec (env t) xk; let v := inVec (env t) yk
  have e0 : evalBitAt (env t) (.net (base + 0)) = geU u v 3 := by
    simpa [geU, cmpStep, inBit, evalBitAt, u, v, inVec] using checkLut6_sound hv ok_geU3 h0 t
  have e1 := ckGt3_sound hv h1 t; have e2 := ckEq3_sound hv h2 t
  have e3 := ckGt3_sound hv h3 t; have e4 := ckEq3_sound hv h4 t
  have e5 : evalBitAt (env t) (.net (base + 5)) = geU u v 9 := by
    rw [checkLut5_sound hv ok_comb3G h5 t, e0, e1, e2, e3, e4]; apply comb3_geU u v 3 3 3
  have e6 := ckGt3_sound hv h6 t; have e7 := ckEq3_sound hv h7 t
  have e8 := ckGt3_sound hv h8 t; have e9 := ckEq3_sound hv h9 t
  have e10 := ckGt3_sound hv h10 t; have e11 := ckEq3_sound hv h11 t
  have e12 : evalBitAt (env t) (.net (base + 12)) = gtR u v 9 9 := by
    rw [checkLut5_sound hv ok_comb3G h12 t, e6, e8, e9, e10, e11]; apply comb3_gtR u v 9 3 3 3
  have e13 : evalBitAt (env t) (.net (base + 13)) = eqR u v 9 9 := by
    rw [checkLut3_sound hv ok_and3 h13 t, e7, e9, e11]; apply comb3_eqR u v 9 3 3 3
  have e14 := ckGt3_sound hv h14 t; have e15 := ckEq3_sound hv h15 t
  have e16 := ckGt3_sound hv h16 t; have e17 := ckEq3_sound hv h17 t
  have e18 := ckGt3_sound hv h18 t; have e19 := ckEq3_sound hv h19 t
  have e20 : evalBitAt (env t) (.net (base + 20)) = gtR u v 18 9 := by
    rw [checkLut5_sound hv ok_comb3G h20 t, e14, e16, e17, e18, e19]; apply comb3_gtR u v 18 3 3 3
  have e21 : evalBitAt (env t) (.net (base + 21)) = eqR u v 18 9 := by
    rw [checkLut3_sound hv ok_and3 h21 t, e15, e17, e19]; apply comb3_eqR u v 18 3 3 3
  rw [checkLut5_sound hv ok_comb3G h22 t, e5, e12, e13, e20, e21]
  apply comb3_geU u v 9 9 9

private def checkBlock27GP (tr : BitTrie (Option Cell)) (base lo xk yk : Nat) (signedTop : Bool) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  let topMask := if signedTop then m_gtU3_s else m_gtU3
  ckGt3 tr xk yk (lo + 0) (n 0) && ckEq3 tr xk yk (lo + 0) (n 1) &&
  ckGt3 tr xk yk (lo + 3) (n 2) && ckEq3 tr xk yk (lo + 3) (n 3) &&
  ckGt3 tr xk yk (lo + 6) (n 4) && ckEq3 tr xk yk (lo + 6) (n 5) &&
  checkLutMask 11 tr [n 0, n 2, n 3, n 4, n 5] (n 6) m_comb3G &&
  ckGt3 tr xk yk (lo + 9) (n 7) && ckEq3 tr xk yk (lo + 9) (n 8) &&
  ckGt3 tr xk yk (lo + 12) (n 9) && ckEq3 tr xk yk (lo + 12) (n 10) &&
  ckGt3 tr xk yk (lo + 15) (n 11) && ckEq3 tr xk yk (lo + 15) (n 12) &&
  checkLutMask 11 tr [n 7, n 9, n 10, n 11, n 12] (n 13) m_comb3G &&
  checkLutMask 11 tr [n 8, n 10, n 12] (n 14) m_and3 &&
  ckGt3 tr xk yk (lo + 18) (n 15) && ckEq3 tr xk yk (lo + 18) (n 16) &&
  ckGt3 tr xk yk (lo + 21) (n 17) && ckEq3 tr xk yk (lo + 21) (n 18) &&
  checkLutMask 11 tr (pair3 xk yk (lo + 24)) (n 19) topMask &&
  ckEq3 tr xk yk (lo + 24) (n 20) &&
  checkLutMask 11 tr [n 15, n 17, n 18, n 19, n 20] (n 21) m_comb3G &&
  checkLutMask 11 tr [n 16, n 18, n 20] (n 22) m_and3 &&
  checkLutMask 11 tr [n 6, n 13, n 14, n 21, n 22] (n 23) m_comb3G &&
  checkLutMask 11 tr [n 1, n 3, n 5, n 14, n 22] (n 24) m_and5

private theorem checkBlock27GP_sound_unsigned {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo xk yk : Nat}
    (h : checkBlock27GP (buildOutCellTrie 11 m.cells) base lo xk yk false = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 23)) = gtR (inVec (env t) xk) (inVec (env t) yk) lo 27 ∧
    evalBitAt (env t) (.net (base + 24)) = eqR (inVec (env t) xk) (inVec (env t) yk) lo 27 := by
  simp only [checkBlock27GP, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
          h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  let u := inVec (env t) xk; let v := inVec (env t) yk
  have e0 := ckGt3_sound hv h0 t; have e1 := ckEq3_sound hv h1 t
  have e2 := ckGt3_sound hv h2 t; have e3 := ckEq3_sound hv h3 t
  have e4 := ckGt3_sound hv h4 t; have e5 := ckEq3_sound hv h5 t
  have e6 : evalBitAt (env t) (.net (base + 6)) = gtR u v lo 9 := by
    rw [checkLut5_sound hv ok_comb3G h6 t, e0, e2, e3, e4, e5]
    simpa [Nat.add_assoc] using comb3_gtR u v lo 3 3 3
  have e7 := ckGt3_sound hv h7 t; have e8 := ckEq3_sound hv h8 t
  have e9 := ckGt3_sound hv h9 t; have e10 := ckEq3_sound hv h10 t
  have e11 := ckGt3_sound hv h11 t; have e12 := ckEq3_sound hv h12 t
  have e13 : evalBitAt (env t) (.net (base + 13)) = gtR u v (lo + 9) 9 := by
    rw [checkLut5_sound hv ok_comb3G h13 t, e7, e9, e10, e11, e12]
    simpa [Nat.add_assoc] using comb3_gtR u v (lo + 9) 3 3 3
  have e14 : evalBitAt (env t) (.net (base + 14)) = eqR u v (lo + 9) 9 := by
    rw [checkLut3_sound hv ok_and3 h14 t, e8, e10, e12]
    simpa [Nat.add_assoc] using comb3_eqR u v (lo + 9) 3 3 3
  have e15 := ckGt3_sound hv h15 t; have e16 := ckEq3_sound hv h16 t
  have e17 := ckGt3_sound hv h17 t; have e18 := ckEq3_sound hv h18 t
  have e19 : evalBitAt (env t) (.net (base + 19)) = gtR u v (lo + 24) 3 := by
    simpa [gtR, cmpStep, inBit, evalBitAt, u, v, inVec, Nat.add_assoc] using checkLut6_sound hv ok_gtU3 h19 t
  have e20 := ckEq3_sound hv h20 t
  have e21 : evalBitAt (env t) (.net (base + 21)) = gtR u v (lo + 18) 9 := by
    rw [checkLut5_sound hv ok_comb3G h21 t, e15, e17, e18, e19, e20]
    simpa [Nat.add_assoc] using comb3_gtR u v (lo + 18) 3 3 3
  have e22 : evalBitAt (env t) (.net (base + 22)) = eqR u v (lo + 18) 9 := by
    rw [checkLut3_sound hv ok_and3 h22 t, e16, e18, e20]
    simpa [Nat.add_assoc] using comb3_eqR u v (lo + 18) 3 3 3
  constructor
  · rw [checkLut5_sound hv ok_comb3G h23 t, e6, e13, e14, e21, e22]
    simpa [Nat.add_assoc] using comb3_gtR u v lo 9 9 9
  · rw [checkLut5_sound hv ok_and5 h24 t, e1, e3, e5, e14, e22]
    have h09 : (eqR u v lo 3 && eqR u v (lo + 3) 3 && eqR u v (lo + 6) 3) = eqR u v lo 9 := by
      simpa [Nat.add_assoc] using comb3_eqR u v lo 3 3 3
    have h27 : (eqR u v lo 9 && eqR u v (lo + 9) 9 && eqR u v (lo + 18) 9) = eqR u v lo 27 := by
      simpa [Nat.add_assoc] using comb3_eqR u v lo 9 9 9
    change (eqR u v lo 3 && eqR u v (lo + 3) 3 && eqR u v (lo + 6) 3 && eqR u v (lo + 9) 9 && eqR u v (lo + 18) 9) = eqR u v lo 27
    rw [h09, h27]

private theorem checkBlock27GP_sound_signed101 {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base xk yk : Nat}
    (h : checkBlock27GP (buildOutCellTrie 11 m.cells) base 101 xk yk true = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 23)) = gtR (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) 101 27 ∧
    evalBitAt (env t) (.net (base + 24)) = eqR (sFlip (inVec (env t) xk)) (sFlip (inVec (env t) yk)) 101 27 := by
  simp only [checkBlock27GP, ↓reduceIte, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩,
          h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩, h18⟩, h19⟩, h20⟩, h21⟩, h22⟩, h23⟩, h24⟩ := h
  let u := sFlip (inVec (env t) xk); let v := sFlip (inVec (env t) yk)
  have hSlo : ∀ lo len, lo + len ≤ 127 →
      gtR (inVec (env t) xk) (inVec (env t) yk) lo len = gtR u v lo len ∧
      eqR (inVec (env t) xk) (inVec (env t) yk) lo len = eqR u v lo len := by
    intro lo len hle
    constructor
    · apply gtR_congr <;> intro j hj <;>
        simp [u, v, sFlip, show (lo + j == 127) = false by rw [beq_eq_false_iff_ne]; omega]
    · apply eqR_congr <;> intro j hj <;>
        simp [u, v, sFlip, show (lo + j == 127) = false by rw [beq_eq_false_iff_ne]; omega]
  have e0 := (ckGt3_sound hv h0 t).trans (hSlo 101 3 (by omega)).1
  have e1 := (ckEq3_sound hv h1 t).trans (hSlo 101 3 (by omega)).2
  have e2 := (ckGt3_sound hv h2 t).trans (hSlo 104 3 (by omega)).1
  have e3 := (ckEq3_sound hv h3 t).trans (hSlo 104 3 (by omega)).2
  have e4 := (ckGt3_sound hv h4 t).trans (hSlo 107 3 (by omega)).1
  have e5 := (ckEq3_sound hv h5 t).trans (hSlo 107 3 (by omega)).2
  have e6 : evalBitAt (env t) (.net (base + 6)) = gtR u v 101 9 := by
    rw [checkLut5_sound hv ok_comb3G h6 t, e0, e2, e3, e4, e5]; apply comb3_gtR u v 101 3 3 3
  have e7 := (ckGt3_sound hv h7 t).trans (hSlo 110 3 (by omega)).1
  have e8 := (ckEq3_sound hv h8 t).trans (hSlo 110 3 (by omega)).2
  have e9 := (ckGt3_sound hv h9 t).trans (hSlo 113 3 (by omega)).1
  have e10 := (ckEq3_sound hv h10 t).trans (hSlo 113 3 (by omega)).2
  have e11 := (ckGt3_sound hv h11 t).trans (hSlo 116 3 (by omega)).1
  have e12 := (ckEq3_sound hv h12 t).trans (hSlo 116 3 (by omega)).2
  have e13 : evalBitAt (env t) (.net (base + 13)) = gtR u v 110 9 := by
    rw [checkLut5_sound hv ok_comb3G h13 t, e7, e9, e10, e11, e12]; apply comb3_gtR u v 110 3 3 3
  have e14 : evalBitAt (env t) (.net (base + 14)) = eqR u v 110 9 := by
    rw [checkLut3_sound hv ok_and3 h14 t, e8, e10, e12]; apply comb3_eqR u v 110 3 3 3
  have e15 := (ckGt3_sound hv h15 t).trans (hSlo 119 3 (by omega)).1
  have e16 := (ckEq3_sound hv h16 t).trans (hSlo 119 3 (by omega)).2
  have e17 := (ckGt3_sound hv h17 t).trans (hSlo 122 3 (by omega)).1
  have e18 := (ckEq3_sound hv h18 t).trans (hSlo 122 3 (by omega)).2
  have e19 : evalBitAt (env t) (.net (base + 19)) = gtR u v 125 3 := by
    rw [checkLut6_sound hv ok_gtU3_s h19 t]
    simp only [gtR, cmpStep, inBit, evalBitAt_net, u, v, sFlip, inVec,
               show (125 + 2 == 127) = true from rfl,
               show (125 + 1 == 127) = false from rfl,
               show (125 + 0 == 127) = false from rfl,
               Bool.false_eq_true, ↓reduceIte]
  have e20 : evalBitAt (env t) (.net (base + 20)) = eqR u v 125 3 := by
    rw [ckEq3_sound hv h20 t]
    simp only [eqR, u, v, sFlip,
               show (125 + 2 == 127) = true from rfl,
               show (125 + 1 == 127) = false from rfl,
               show (125 + 0 == 127) = false from rfl,
               Bool.false_eq_true, ↓reduceIte]
    grind
  have e21 : evalBitAt (env t) (.net (base + 21)) = gtR u v 119 9 := by
    rw [checkLut5_sound hv ok_comb3G h21 t, e15, e17, e18, e19, e20]; apply comb3_gtR u v 119 3 3 3
  have e22 : evalBitAt (env t) (.net (base + 22)) = eqR u v 119 9 := by
    rw [checkLut3_sound hv ok_and3 h22 t, e16, e18, e20]; apply comb3_eqR u v 119 3 3 3
  constructor
  · rw [checkLut5_sound hv ok_comb3G h23 t, e6, e13, e14, e21, e22]
    apply comb3_gtR u v 101 9 9 9
  · rw [checkLut5_sound hv ok_and5 h24 t, e1, e3, e5, e14, e22]
    have h09 := comb3_eqR u v 101 3 3 3
    have h27 := comb3_eqR u v 101 9 9 9
    simpa [h09] using h27

private def checkBlock20GP (tr : BitTrie (Option Cell)) (base lo xk yk : Nat) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  ckGt3 tr xk yk (lo + 0) (n 0) && ckEq3 tr xk yk (lo + 0) (n 1) &&
  ckGt3 tr xk yk (lo + 3) (n 2) && ckEq3 tr xk yk (lo + 3) (n 3) &&
  ckGt3 tr xk yk (lo + 6) (n 4) && ckEq3 tr xk yk (lo + 6) (n 5) &&
  checkLutMask 11 tr [n 0, n 2, n 3, n 4, n 5] (n 6) m_comb3G &&
  ckGt3 tr xk yk (lo + 9) (n 7) && ckEq3 tr xk yk (lo + 9) (n 8) &&
  checkLutMask 11 tr [inBit xk (lo + 12), inBit yk (lo + 12),
                      inBit xk (lo + 13), inBit yk (lo + 13)] (n 9) m_gtU2 &&
  ckGt3 tr xk yk (lo + 14) (n 10) && ckEq3 tr xk yk (lo + 14) (n 11) &&
  ckGt3 tr xk yk (lo + 17) (n 12) && ckEq3 tr xk yk (lo + 17) (n 13) &&
  checkLutMask 11 tr [n 9, n 10, n 11, n 12, n 13] (n 14) m_comb3G &&
  checkLutMask 11 tr [inBit xk (lo + 12), inBit yk (lo + 12),
                      inBit xk (lo + 13), inBit yk (lo + 13), n 11, n 13] (n 15) m_eq2p2_6 &&
  checkLutMask 11 tr [n 6, n 7, n 8, n 14, n 15] (n 16) m_comb3G &&
  checkLutMask 11 tr [n 1, n 3, n 5, n 8, n 15] (n 17) m_and5

private theorem checkBlock20GP_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base lo xk yk : Nat}
    (h : checkBlock20GP (buildOutCellTrie 11 m.cells) base lo xk yk = true) (t : Nat) :
    evalBitAt (env t) (.net (base + 16)) = gtR (inVec (env t) xk) (inVec (env t) yk) lo 20 ∧
    evalBitAt (env t) (.net (base + 17)) = eqR (inVec (env t) xk) (inVec (env t) yk) lo 20 := by
  simp only [checkBlock20GP, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩,
          h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩, h17⟩ := h
  let u := inVec (env t) xk; let v := inVec (env t) yk
  have e0 := ckGt3_sound hv h0 t; have e1 := ckEq3_sound hv h1 t
  have e2 := ckGt3_sound hv h2 t; have e3 := ckEq3_sound hv h3 t
  have e4 := ckGt3_sound hv h4 t; have e5 := ckEq3_sound hv h5 t
  have e6 : evalBitAt (env t) (.net (base + 6)) = gtR u v lo 9 := by
    rw [checkLut5_sound hv ok_comb3G h6 t, e0, e2, e3, e4, e5]
    simpa [Nat.add_assoc] using comb3_gtR u v lo 3 3 3
  have e7 := ckGt3_sound hv h7 t; have e8 := ckEq3_sound hv h8 t
  have e9 : evalBitAt (env t) (.net (base + 9)) = gtR u v (lo + 12) 2 := by
    simpa [gtR, cmpStep, inBit, evalBitAt, u, v, inVec, Nat.add_assoc] using checkLut4_sound hv ok_gtU2 h9 t
  have e10 := ckGt3_sound hv h10 t; have e11 := ckEq3_sound hv h11 t
  have e12 := ckGt3_sound hv h12 t; have e13 := ckEq3_sound hv h13 t
  have e14 : evalBitAt (env t) (.net (base + 14)) = gtR u v (lo + 12) 8 := by
    rw [checkLut5_sound hv ok_comb3G h14 t, e9, e10, e11, e12, e13]
    simpa [Nat.add_assoc] using comb3_gtR u v (lo + 12) 2 3 3
  have e15 : evalBitAt (env t) (.net (base + 15)) = eqR u v (lo + 12) 8 := by
    have hc := comb3_eqR u v (lo + 12) 2 3 3
    rw [eqR_2] at hc
    rw [checkLut6_sound hv ok_eq2p2_6 h15 t, e11, e13, show (8 : Nat) = 2 + 3 + 3 from rfl, ← hc]
    simp only [inBit, evalBitAt, u, v, inVec, Nat.add_assoc]
  constructor
  · rw [checkLut5_sound hv ok_comb3G h16 t, e6, e7, e8, e14, e15]
    simpa [Nat.add_assoc] using comb3_gtR u v lo 9 3 8
  · rw [checkLut5_sound hv ok_and5 h17 t, e1, e3, e5, e8, e15]
    have h09 : (eqR u v lo 3 && eqR u v (lo + 3) 3 && eqR u v (lo + 6) 3) = eqR u v lo 9 := by
      simpa [Nat.add_assoc] using comb3_eqR u v lo 3 3 3
    have h20 : (eqR u v lo 9 && eqR u v (lo + 9) 3 && eqR u v (lo + 12) 8) = eqR u v lo 20 := by
      simpa [Nat.add_assoc] using comb3_eqR u v lo 9 3 8
    change (eqR u v lo 3 && eqR u v (lo + 3) 3 && eqR u v (lo + 6) 3 && eqR u v (lo + 9) 3 && eqR u v (lo + 12) 8) = eqR u v lo 20
    rw [h09, h20]

private def checkCmp118 (tr : BitTrie (Option Cell)) (base xk yk : Nat) : Bool :=
  let n : Nat → Bit := fun k => .net (base + k)
  checkBlock27Ge tr base xk yk &&
  checkBlock27GP tr (base + 23) 27 xk yk false &&
  checkBlock20GP tr (base + 48) 54 xk yk &&
  checkBlock27GP tr (base + 66) 74 xk yk false &&
  checkBlock27GP tr (base + 91) 101 xk yk true &&
  checkLutMask 11 tr [n 64, n 89, n 90, n 114, n 115] (n 116) m_comb3G &&
  checkLutMask 11 tr [n 22, n 46, n 47, n 65, n 90, n 115] (n 117) m_hloCmp6

private theorem checkCmp118_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {base xk yk : Nat} (h : checkCmp118 (buildOutCellTrie 11 m.cells) base xk yk = true) (t : Nat) :
    (evalBitAt (env t) (.net (base + 116)) || evalBitAt (env t) (.net (base + 117))) =
      geS (inVec (env t) xk) (inVec (env t) yk) := by
  simp only [checkCmp118, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hb0, hb1⟩, hb2⟩, hb3⟩, hb4⟩, hhi⟩, hlo⟩ := h
  let u := sFlip (inVec (env t) xk); let v := sFlip (inVec (env t) yk)
  have hSlo : ∀ lo len, lo + len ≤ 127 →
      gtR (inVec (env t) xk) (inVec (env t) yk) lo len = gtR u v lo len ∧
      eqR (inVec (env t) xk) (inVec (env t) yk) lo len = eqR u v lo len := by
    intro lo len hle
    constructor
    · apply gtR_congr <;> intro j hj <;>
        simp [u, v, sFlip, show (lo + j == 127) = false by rw [beq_eq_false_iff_ne]; omega]
    · apply eqR_congr <;> intro j hj <;>
        simp [u, v, sFlip, show (lo + j == 127) = false by rw [beq_eq_false_iff_ne]; omega]
  have eGe0 : evalBitAt (env t) (.net (base + 22)) = geU u v 27 := by
    rw [checkBlock27Ge_sound hv hb0 t]
    apply geU_congr <;> intro j hj <;>
      simp [u, v, sFlip, show (j == 127) = false by rw [beq_eq_false_iff_ne]; omega]
  have ⟨eg1', ep1'⟩ := checkBlock27GP_sound_unsigned hv hb1 t
  have eg1 : evalBitAt (env t) (.net (base + 46)) = gtR u v 27 27 := by
    simpa [Nat.add_assoc] using eg1'.trans (hSlo 27 27 (by omega)).1
  have ep1 : evalBitAt (env t) (.net (base + 47)) = eqR u v 27 27 := by
    simpa [Nat.add_assoc] using ep1'.trans (hSlo 27 27 (by omega)).2
  have ⟨eg2', ep2'⟩ := checkBlock20GP_sound hv hb2 t
  have eg2 : evalBitAt (env t) (.net (base + 64)) = gtR u v 54 20 := by
    simpa [Nat.add_assoc] using eg2'.trans (hSlo 54 20 (by omega)).1
  have ep2 : evalBitAt (env t) (.net (base + 65)) = eqR u v 54 20 := by
    simpa [Nat.add_assoc] using ep2'.trans (hSlo 54 20 (by omega)).2
  have ⟨eg3', ep3'⟩ := checkBlock27GP_sound_unsigned hv hb3 t
  have eg3 : evalBitAt (env t) (.net (base + 89)) = gtR u v 74 27 := by
    simpa [Nat.add_assoc] using eg3'.trans (hSlo 74 27 (by omega)).1
  have ep3 : evalBitAt (env t) (.net (base + 90)) = eqR u v 74 27 := by
    simpa [Nat.add_assoc] using ep3'.trans (hSlo 74 27 (by omega)).2
  have ⟨eg4', ep4'⟩ := checkBlock27GP_sound_signed101 hv hb4 t
  have eg4 : evalBitAt (env t) (.net (base + 114)) = gtR u v 101 27 := by simpa [Nat.add_assoc] using eg4'
  have ep4 : evalBitAt (env t) (.net (base + 115)) = eqR u v 101 27 := by simpa [Nat.add_assoc] using ep4'
  have eHi : evalBitAt (env t) (.net (base + 116)) = gtR u v 54 74 := by
    rw [checkLut5_sound hv ok_comb3G hhi t, eg2, eg3, ep3, eg4, ep4]
    apply comb3_gtR u v 54 20 27 27
  have eLo : evalBitAt (env t) (.net (base + 117)) = (eqR u v 54 74 && geU u v 54) := by
    rw [checkLut6_sound hv ok_hloCmp6 hlo t, eGe0, eg1, ep1, ep2, ep3, ep4]
    have hGe54 : (gtR u v 27 27 || (eqR u v 27 27 && geU u v 27)) = geU u v 54 := (geU_add u v 27 27).symm
    have hEq74 : (eqR u v 101 27 && eqR u v 74 27 && eqR u v 54 20) = eqR u v 54 74 := by
      have hc := comb3_eqR u v 54 20 27 27
      rw [← hc]
      cases eqR u v 54 20 <;> cases eqR u v 74 27 <;> cases eqR u v 101 27 <;> rfl
    rw [hGe54, hEq74]
  rw [eHi, eLo, geS]
  apply (geU_add u v 54 74).symm

private def checkMaxDepthStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 11 m.cells
  let b := lutBaseId
  let h : Nat → Bit := fun cid => .net (b + cid * 118 + 116)
  let l : Nat → Bit := fun cid => .net (b + cid * 118 + 117)
  let ctrl := b + 708
  let win2 := Bit.net ctrl
  let win3 := Bit.net (ctrl + 1)
  let m01Base := ctrl + 2
  checkCmp118 tr (b + 0 * 118) 1 0 &&
  checkCmp118 tr (b + 1 * 118) 2 0 &&
  checkCmp118 tr (b + 2 * 118) 3 0 &&
  checkCmp118 tr (b + 3 * 118) 2 1 &&
  checkCmp118 tr (b + 4 * 118) 3 1 &&
  checkCmp118 tr (b + 5 * 118) 3 2 &&
  checkLutMask 11 tr [h 5, l 5, h 1, l 1, h 3, l 3] win2 m_win2_6 &&
  checkLutMask 11 tr [h 5, l 5, h 2, l 2, h 4, l 4] win3 m_win3_6 &&
  checkLutMask 11 tr [inBit 0 127, inBit 1 127, inBit 2 127, inBit 3 127] (.net 641) m_and4 &&
  checkLutMask 11 tr [win2, win3] (.net 643) m_or2 &&
  checkLutMask 11 tr [win2, win3, h 0, l 0] (.net 642) m_addr0_4 &&
  (List.range 127).all fun i =>
    let m01 := Bit.net (m01Base + i)
    checkLutMask 11 tr [inBit 0 i, inBit 1 i, h 0, l 0] m01 m_muxOr4 &&
    checkLutMask 11 tr [m01, inBit 2 i, inBit 3 i, win2, win3] (.net (514 + i)) m_res5

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 65536 in
private theorem max_depth_struct_ok : checkMaxDepthStruct epfl_max_depth_opt = true := by decide

private theorem max_depth_spec (env : NetEnv) (hv : epfl_max_depth_opt.valid env)
    (p : Port) (hp : p ∈ epfl_max_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = maxPortSpec p (env t) := by
  have hS := max_depth_struct_ok
  simp only [checkMaxDepthStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩, hc4⟩, hc5⟩,
          hw2⟩, hw3⟩, hr127⟩, ha1⟩, ha0⟩, hMux⟩ := hS
  have e10 := checkCmp118_sound hv hc0 t
  have e20 := checkCmp118_sound hv hc1 t
  have e30 := checkCmp118_sound hv hc2 t
  have e21 := checkCmp118_sound hv hc3 t
  have e31 := checkCmp118_sound hv hc4 t
  have e32 := checkCmp118_sound hv hc5 t
  let v0 := inVec (env t) 0; let v1 := inVec (env t) 1
  let v2 := inVec (env t) 2; let v3 := inVec (env t) 3
  let m01V := vecMux v0 v1 (geS v1 v0)
  let m23V := vecMux v2 v3 (geS v3 v2)
  have ⟨hW2Eq, hW3Eq⟩ := geS_win23 v0 v1 v2 v3
  have ew2 : evalBitAt (env t) (.net (lutBaseId + 708)) = (geS m23V m01V && !geS v3 v2) := by
    rw [checkLut6_sound hv ok_win2_6 hw2 t, e32, e20, e21]; apply hW2Eq
  have ew3 : evalBitAt (env t) (.net (lutBaseId + 708 + 1)) = (geS m23V m01V && geS v3 v2) := by
    rw [checkLut6_sound hv ok_win3_6 hw3 t, e32, e30, e31]; apply hW3Eq
  have hAddr1 : env t 643 = geS m23V m01V := by
    change evalBitAt (env t) (.net 643) = _
    rw [checkLut2_sound hv ok_or2 ha1 t, ew2, ew3]
    cases geS m23V m01V <;> cases geS v3 v2 <;> rfl
  have hAddr0 : env t 642 = if geS m23V m01V then geS v3 v2 else geS v1 v0 := by
    change evalBitAt (env t) (.net 642) = _
    rw [checkLut4_sound hv ok_addr0_4 ha0 t, ew2, ew3, e10]
    cases geS m23V m01V <;> cases geS v3 v2 <;> cases geS v1 v0 <;> rfl
  have hRes127 : env t 641 = vecMux m01V m23V (geS m23V m01V) 127 := by
    change evalBitAt (env t) (.net 641) = _
    rw [checkLut4_sound hv ok_and4 hr127 t, maxSign_eq_and m01V m23V]
    dsimp only [m01V, m23V]
    rw [maxSign_eq_and v0 v1, maxSign_eq_and v2 v3]
    simp [inBit, evalBitAt, v0, v1, v2, v3, inVec, Bool.and_assoc]
  have hResLo : ∀ i < 127, env t (514 + i) = vecMux m01V m23V (geS m23V m01V) i := by
    intro i hi
    have hm := hMux i (List.mem_range.mpr hi)
    have em01 := checkLut4_sound hv ok_muxOr4 hm.1 t
    have eres := checkLut5_sound hv ok_res5 hm.2 t
    change evalBitAt (env t) (.net (514 + i)) = _
    rw [eres, em01, ew2, ew3, e10]
    simp only [inBit, evalBitAt, m01V, m23V, vecMux, v0, v1, v2, v3, inVec]
    cases geS (vecMux (inVec (env t) 2) (inVec (env t) 3) (geS (inVec (env t) 3) (inVec (env t) 2)))
              (vecMux (inVec (env t) 0) (inVec (env t) 1) (geS (inVec (env t) 1) (inVec (env t) 0))) <;>
      cases geS (inVec (env t) 3) (inVec (env t) 2) <;>
      cases geS (inVec (env t) 1) (inVec (env t) 0) <;> rfl
  apply max_spec_of_out env t hRes127 hResLo hAddr0 hAddr1 p hp

/-! ## 8. End-to-End Unconditional `≃_sync` Theorems -/

set_option maxRecDepth 131072 in
private def max_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_max_opt)

set_option maxRecDepth 65536 in
private def max_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_max_size_opt)

set_option maxRecDepth 65536 in
private def max_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_max_depth_opt)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem max_opt_dag_ok : checkCombDag 14 epfl_max_opt max_opt_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem max_size_dag_ok : checkCombDag 11 epfl_max_size_opt max_size_topo = true := by decide

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
private theorem max_depth_dag_ok : checkCombDag 11 epfl_max_depth_opt max_depth_topo = true := by decide

private theorem max_opt_size_ports_eq : epfl_max_opt.ports = epfl_max_size_opt.ports := by rfl
private theorem max_opt_depth_ports_eq : epfl_max_opt.ports = epfl_max_depth_opt.ports := by rfl

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 131072 in
private theorem max_inputs_present :
    (List.range 512).all (fun i => epfl_max_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem max_spec_dep (p : Port) (hp : p ∈ epfl_max_opt.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_max_opt.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    maxPortSpec p st₁ = maxPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp max_inputs_present
  have hbit : ∀ i < 512, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hVec : ∀ k < 4, ∀ i < 128, inVec st₁ k i = inVec st₂ k i := fun k hk i hi => by
    simpa [inVec, show 2 + (k * 128 + i) = 2 + k * 128 + i by omega] using hbit (k * 128 + i) (by omega)
  have hgeS : ∀ u₁ u₂ v₁ v₂ : Nat → Bool,
      (∀ i < 128, u₁ i = u₂ i) → (∀ i < 128, v₁ i = v₂ i) → geS u₁ v₁ = geS u₂ v₂ := by
    intro u₁ u₂ v₁ v₂ hu hv
    simp only [geS]
    apply geU_congr <;> intro i hi <;> simp [sFlip, hu i hi, hv i hi, hu 127 (by omega), hv 127 (by omega)]
  have hc10 : geS (inVec st₁ 1) (inVec st₁ 0) = geS (inVec st₂ 1) (inVec st₂ 0) :=
    hgeS _ _ _ _ (hVec 1 (by omega)) (hVec 0 (by omega))
  have hc32 : geS (inVec st₁ 3) (inVec st₁ 2) = geS (inVec st₂ 3) (inVec st₂ 2) :=
    hgeS _ _ _ _ (hVec 3 (by omega)) (hVec 2 (by omega))
  have hm01 : ∀ i < 128,
      vecMux (inVec st₁ 0) (inVec st₁ 1) (geS (inVec st₁ 1) (inVec st₁ 0)) i =
      vecMux (inVec st₂ 0) (inVec st₂ 1) (geS (inVec st₂ 1) (inVec st₂ 0)) i := by
    intro i hi; simp [vecMux, hc10, hVec 0 (by omega) i hi, hVec 1 (by omega) i hi]
  have hm23 : ∀ i < 128,
      vecMux (inVec st₁ 2) (inVec st₁ 3) (geS (inVec st₁ 3) (inVec st₁ 2)) i =
      vecMux (inVec st₂ 2) (inVec st₂ 3) (geS (inVec st₂ 3) (inVec st₂ 2)) i := by
    intro i hi; simp [vecMux, hc32, hVec 2 (by omega) i hi, hVec 3 (by omega) i hi]
  have hctop := hgeS _ _ _ _ hm23 hm01
  clear hAll hIn hbit hVec hgeS
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [maxPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [maxPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [maxPortSpec]
      | nil =>
        simp only [maxPortSpec, maxOutBitVal]
        by_cases h1 : (decide (514 ≤ nid) && decide (nid < 642)) = true
        · have h1' : 514 ≤ nid ∧ nid < 642 := by simpa [Bool.and_eq_true] using h1
          simp only [if_pos h1]
          have hmuxEq : ∀ (a₁ a₂ b₁ b₂ : Nat → Bool) (s₁ s₂ : Bool) (i : Nat),
              a₁ i = a₂ i → b₁ i = b₂ i → s₁ = s₂ → vecMux a₁ b₁ s₁ i = vecMux a₂ b₂ s₂ i := by
            intro a₁ a₂ b₁ b₂ s₁ s₂ i ha hb hs; simp [vecMux, ha, hb, hs]
          simp only [hmuxEq _ _ _ _ _ _ _ (hm01 (nid - 514) (by omega)) (hm23 (nid - 514) (by omega)) hctop]
        · simp only [if_neg h1]
          by_cases h2 : nid = 642
          · subst h2; simp only [beq_self_eq_true, ↓reduceIte, hctop]; simp only [hc10, hc32]
          · by_cases h3 : nid = 643
            · subst h3; simp [hctop]
            · simp [h2, h3]

private theorem max_opt_to_size_syncEquiv :
    epfl_max_opt.toStreamModule ≃_sync epfl_max_size_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec maxPortSpec max_opt_size_ports_eq max_opt_dag_ok max_size_dag_ok
    max_spec_dep max_opt_spec max_size_spec

private theorem max_opt_to_depth_syncEquiv :
    epfl_max_opt.toStreamModule ≃_sync epfl_max_depth_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec maxPortSpec max_opt_depth_ports_eq max_opt_dag_ok max_depth_dag_ok
    max_spec_dep max_opt_spec max_depth_spec

/-- **Size-Mode Main Theorem (`epfl_max_size_syncEquiv`):**
    The real 6,110-cell EPFL `max` benchmark and our 511-LUT / 68-level native `$lut`
    serial-comparator architecture (tying the 2026 EPFL Size World Record `511` at `2×`
    shallower depth) are unconditionally synchronously equivalent (`≃_sync`) over all `2⁵¹²` inputs. -/
theorem epfl_max_size_syncEquiv :
    epfl_max_base.toStreamModule ≃_sync epfl_max_size_opt.toStreamModule :=
  syncEquiv_trans epfl_max_syncEquiv max_opt_to_size_syncEquiv

/-- **Depth-Mode Main Theorem (`epfl_max_depth_syncEquiv`):**
    The real 6,110-cell EPFL `max` benchmark and our 967-LUT / 6-level native `$lut`
    all-pairs 2-output radix-3 architecture (beating the 2026 EPFL Depth World Record
    `1,006 / 6` by 39 LUT-6s) are unconditionally synchronously equivalent (`≃_sync`)
    over all `2⁵¹²` inputs. -/
theorem epfl_max_depth_syncEquiv :
    epfl_max_base.toStreamModule ≃_sync epfl_max_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_max_syncEquiv max_opt_to_depth_syncEquiv

#print axioms epfl_max_size_syncEquiv
#print axioms epfl_max_depth_syncEquiv

end Graphiti.RTLIL.EpflMaxSizeDepthOpt
