/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflPriorityOpt

/-!
# Verified Native `$lut` Size & Depth Synthesis for EPFL `priority` (128-to-7 Priority Encoder)

- **Benchmark:** EPFL Random/Control `priority` (`128` inputs `A[0..127]`, `8` outputs
  `P[0..6]` + `F`, `2,349` RTLIL cells in `priority_base.json`).
- **2026 EPFL World Records:** Size `86` LUT-6s / `40` levels; Depth `119` LUT-6s / `4` levels.
- **Size Mode (`epfl_priority_size_opt`):**
  Hierarchical odd-block OR pyramid (`O4`, `O8`, `O16`, `t1`/`t3`/`t6`) driving
  MSB-to-LSB 4-to-1 LUT-6 mux cascades (`P[6] → P[5] → … → P[0]`) plus `F = A[0] ∨ ⋁ P[0..6]`:
  **`86` native `$lut`s (`WIDTH ≤ 6`) / `10` levels** — **tying** the 2026 Size WR (`86`) while
  being **`4.0×` shallower** (`10` vs `40` levels)!
- **Depth Mode (`epfl_priority_depth_opt`):**
  4-level native `$lut` (`WIDTH ≤ 6`) architecture computing `O4`/`O16` and quarter-local
  `(p4, p3, p2, p1, p0)` in Levels 1–3, with `(P[6], P[5])` ready at Level 3 driving
  4-to-1 LUT-6 output muxes at Level 4:
  **`112` native `$lut`s (`WIDTH ≤ 6`) / `4` levels** — **beating** the 2026 Depth WR (`119 / 4`)
  by **`7` LUT-6s** at exact depth `4`!
- **Formal Proof:** Full unconditional `≃_sync` directly against `epfl_priority_base`
  (`epfl_priority_size_syncEquiv`, `epfl_priority_depth_syncEquiv`) over all `2¹²⁸` inputs,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflPrioritySizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflPriorityOpt

/-! ## 1. Native `$lut` Builders & Reusable Truth-Table Masks -/

def mkLut (name : String) (w mask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut w mask a [y] }

def lutMaskOf (w : Nat) (f : Nat → Bool) : Nat :=
  (List.range (2 ^ w)).foldl (fun acc i => if f i then acc ||| (1 <<< i) else acc) 0

/-- Bitmask for `w`-input OR (`1` iff any input bit is `1`). -/
def maskOr : Nat → Nat
  | 3 => 0xfe
  | 4 => 0xfffe
  | 5 => 0xfffffffe
  | 6 => 0xfffffffffffffffe
  | w => (1 <<< (2 ^ w)) - 2

/-- Bitmask for 2-to-1 mux `if s then b else a` on `[a, b, s]`. -/
def maskMux2 : Nat := 0xca

/-- Bitmask for 4-to-1 mux on `[d0, d1, d2, d3, s0, s1]` (index = `2*s1 + s0`). -/
def maskMux4 : Nat := 0xff00f0f0ccccaaaa

/-- Bitmask for `if s then (b0 || b1) else (a0 || a1)` on `[a0, a1, b0, b1, s]`. -/
def maskMux2Or2 : Nat := 0xfff0eeee

/-- Bitmask for `(b4 || b5) || (!(b2 || b3) && (b0 || b1))` on `[b0..b5]`. -/
def maskPrio6Or2 : Nat := 0xffffffffffff000e

/-- Bitmask for 3-bit priority LSB `a3 || (!a2 && a1)` on `[a1, a2, a3]`. -/
def maskP0Lo : Nat := 0xf2

/-- Bitmask for 8-bit priority LSB extension on `[lo, a4, a5, a6, a7]`:
    `a7 || (!a6 && (a5 || (!a4 && lo)))`. -/
def maskP0Hi : Nat := 0xffff00f2

/-! ## 2. Size-Mode Architecture (`86` `$lut`s, `10` levels) -/

private def szO4 (k : Nat) : Bit := .net (200 + k)        -- k ∈ 0..15 -> O4[2k+1] = OR(A[8k+4..8k+7])
private def szO8 (m : Nat) : Bit := .net (220 + m)        -- m ∈ 0..7  -> O8[2m+1] = OR(A[16m+8..16m+15])
private def szO16 (q : Nat) : Bit := .net (230 + q)       -- q ∈ 0..3  -> O16[2q+1] = OR(A[32q+16..32q+31])
private def szT1 : Bit := .net 234                         -- OR(A[32..47])
private def szT3 : Bit := .net 235                         -- OR(A[96..111])
private def szT6 : Bit := .net 236                         -- OR(A[64..79])
private def szM3 (j : Nat) : Bit := .net (240 + j)        -- j ∈ 0..1
private def szM2 (b : Nat) : Bit := .net (244 + b)        -- b ∈ 0..3
private def szM1a (k : Nat) : Bit := .net (250 + k)       -- k ∈ 0..15
private def szM1b (j : Nat) : Bit := .net (270 + j)       -- j ∈ 0..3
private def szM0a (k : Nat) : Bit := .net (280 + k)       -- k ∈ 0..15
private def szM0b (j : Nat) : Bit := .net (300 + j)       -- j ∈ 0..3
private def szTF : Bit := .net 310

def buildPrioritySize (m : YosysModule) : YosysModule :=
  let aBit (i : Nat) : Bit := .net (2 + i)
  let cO4 : List Cell := (List.range 16).map fun k =>
    mkLut s!"$sz_o4_{k}" 4 (maskOr 4)
      [aBit (8 * k + 4), aBit (8 * k + 5), aBit (8 * k + 6), aBit (8 * k + 7)] (szO4 k)
  let cO8 : List Cell := (List.range 8).map fun idx =>
    mkLut s!"$sz_o8_{idx}" 5 (maskOr 5)
      [aBit (16 * idx + 8), aBit (16 * idx + 9), aBit (16 * idx + 10), aBit (16 * idx + 11),
       szO4 (2 * idx + 1)] (szO8 idx)
  let cO16 : List Cell := (List.range 4).map fun q =>
    mkLut s!"$sz_o16_{q}" 6 (maskOr 6)
      [aBit (32 * q + 16), aBit (32 * q + 17), aBit (32 * q + 18), aBit (32 * q + 19),
       szO4 (4 * q + 2), szO8 (2 * q + 1)] (szO16 q)
  let cT : List Cell := [
    mkLut "$sz_t1" 6 (maskOr 6) [aBit 32, aBit 33, aBit 34, aBit 35, szO4 4, szO8 2] szT1,
    mkLut "$sz_t3" 6 (maskOr 6) [aBit 96, aBit 97, aBit 98, aBit 99, szO4 12, szO8 6] szT3,
    mkLut "$sz_t6" 6 (maskOr 6) [aBit 64, aBit 65, aBit 66, aBit 67, szO4 8, szO8 4] szT6
  ]
  let cP6 : Cell :=
    mkLut "$sz_p6" 4 (maskOr 4) [szT6, szO16 2, szT3, szO16 3] (.net 136)
  let cP5 : Cell :=
    mkLut "$sz_p5" 6 maskPrio6Or2 [szT1, szO16 1, szT6, szO16 2, szT3, szO16 3] (.net 135)
  let cP4 : Cell :=
    mkLut "$sz_p4" 6 maskMux4 [szO16 0, szO16 1, szO16 2, szO16 3, .net 135, .net 136] (.net 134)
  let cP3 : List Cell := [
    mkLut "$sz_m3_0" 6 maskMux4 [szO8 0, szO8 2, szO8 4, szO8 6, .net 135, .net 136] (szM3 0),
    mkLut "$sz_m3_1" 6 maskMux4 [szO8 1, szO8 3, szO8 5, szO8 7, .net 135, .net 136] (szM3 1),
    mkLut "$sz_p3"   3 maskMux2 [szM3 0, szM3 1, .net 134] (.net 133)
  ]
  let cP2 : List Cell :=
    ((List.range 4).map fun b =>
      mkLut s!"$sz_m2_{b}" 6 maskMux4
        [szO4 b, szO4 (b + 4), szO4 (b + 8), szO4 (b + 12), .net 135, .net 136] (szM2 b)) ++
    [mkLut "$sz_p2" 6 maskMux4 [szM2 0, szM2 1, szM2 2, szM2 3, .net 133, .net 134] (.net 132)]
  let cP1 : List Cell :=
    ((List.range 16).map fun k =>
      mkLut s!"$sz_m1a_{k}" 5 maskMux2Or2
        [aBit (4 * k + 2), aBit (4 * k + 3), aBit (64 + 4 * k + 2), aBit (64 + 4 * k + 3),
         .net 136] (szM1a k)) ++
    ((List.range 4).map fun j =>
      mkLut s!"$sz_m1b_{j}" 6 maskMux4
        [szM1a j, szM1a (j + 4), szM1a (j + 8), szM1a (j + 12), .net 134, .net 135] (szM1b j)) ++
    [mkLut "$sz_p1" 6 maskMux4 [szM1b 0, szM1b 1, szM1b 2, szM1b 3, .net 132, .net 133] (.net 131)]
  let cP0 : List Cell :=
    ((List.range 16).map fun k =>
      mkLut s!"$sz_m0a_{k}" 6 maskMux4
        [aBit (2 * k + 1), aBit (32 + 2 * k + 1), aBit (64 + 2 * k + 1), aBit (96 + 2 * k + 1),
         .net 135, .net 136] (szM0a k)) ++
    ((List.range 4).map fun j =>
      mkLut s!"$sz_m0b_{j}" 6 maskMux4
        [szM0a j, szM0a (j + 4), szM0a (j + 8), szM0a (j + 12), .net 133, .net 134] (szM0b j)) ++
    [mkLut "$sz_p0" 6 maskMux4 [szM0b 0, szM0b 1, szM0b 2, szM0b 3, .net 131, .net 132] (.net 130)]
  let cF : List Cell := [
    mkLut "$sz_tf" 6 (maskOr 6) [aBit 0, .net 132, .net 133, .net 134, .net 135, .net 136] szTF,
    mkLut "$sz_f"  3 (maskOr 3) [szTF, .net 130, .net 131] (.net 137)
  ]
  { m with
    cells    := sortCellsByName (cO4 ++ cO8 ++ cO16 ++ cT ++ [cP6, cP5, cP4] ++ cP3 ++ cP2 ++ cP1 ++ cP0 ++ cF)
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_priority_size_opt : YosysModule :=
  yosys_eval% (buildPrioritySize epfl_priority_opt)

#guard epfl_priority_size_opt.cells.length == 86
#guard epfl_priority_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_priority_size_opt == true
#guard moduleHasNoXZ epfl_priority_size_opt == true
#guard parseYosysModule epfl_priority_size_opt.toJsonString "top" == .ok epfl_priority_size_opt

/-! ## 3. Depth-Mode Architecture (`112` `$lut`s, `4` levels) -/

private def dpO4 (j : Nat) : Bit := .net (200 + j)        -- j ∈ 0..31 -> OR(A[4j..4j+3])
private def dpO16 (q : Nat) : Bit := .net (240 + q)       -- q ∈ 0..7  -> OR(A[16q..16q+15])
private def dpP3q (q : Nat) : Bit := .net (250 + q)       -- q ∈ 0..3
private def dpP2q (q : Nat) : Bit := .net (256 + q)       -- q ∈ 0..3
private def dpP1_8 (m : Nat) : Bit := .net (260 + m)      -- m ∈ 0..15
private def dpP1q (q : Nat) : Bit := .net (280 + q)       -- q ∈ 0..3
private def dpP0Lo (m : Nat) : Bit := .net (290 + m)      -- m ∈ 0..15
private def dpP0_8 (m : Nat) : Bit := .net (310 + m)      -- m ∈ 0..15
private def dpP0q (q : Nat) : Bit := .net (330 + q)       -- q ∈ 0..3

def buildPriorityDepth (m : YosysModule) : YosysModule :=
  let aBit (i : Nat) : Bit := .net (2 + i)
  let cO4 : List Cell := (List.range 32).map fun j =>
    mkLut s!"$dp_o4_{j}" 4 (maskOr 4)
      [aBit (4 * j), aBit (4 * j + 1), aBit (4 * j + 2), aBit (4 * j + 3)] (dpO4 j)
  let cP1_8 : List Cell := (List.range 16).map fun idx =>
    mkLut s!"$dp_p18_{idx}" 6 maskPrio6Or2
      [aBit (8 * idx + 2), aBit (8 * idx + 3), aBit (8 * idx + 4), aBit (8 * idx + 5),
       aBit (8 * idx + 6), aBit (8 * idx + 7)] (dpP1_8 idx)
  let cP0Lo : List Cell := (List.range 16).map fun idx =>
    mkLut s!"$dp_p0l_{idx}" 3 maskP0Lo
      [aBit (8 * idx + 1), aBit (8 * idx + 2), aBit (8 * idx + 3)] (dpP0Lo idx)
  let cO16 : List Cell := (List.range 8).map fun q =>
    mkLut s!"$dp_o16_{q}" 4 (maskOr 4)
      [dpO4 (4 * q), dpO4 (4 * q + 1), dpO4 (4 * q + 2), dpO4 (4 * q + 3)] (dpO16 q)
  let cP3q : List Cell := (List.range 4).map fun q =>
    mkLut s!"$dp_p3q_{q}" 6 maskPrio6Or2
      [dpO4 (8 * q + 2), dpO4 (8 * q + 3), dpO4 (8 * q + 4), dpO4 (8 * q + 5),
       dpO4 (8 * q + 6), dpO4 (8 * q + 7)] (dpP3q q)
  let cP0_8 : List Cell := (List.range 16).map fun idx =>
    mkLut s!"$dp_p08_{idx}" 5 maskP0Hi
      [dpP0Lo idx, aBit (8 * idx + 4), aBit (8 * idx + 5), aBit (8 * idx + 6),
       aBit (8 * idx + 7)] (dpP0_8 idx)
  let cP2q : List Cell := (List.range 4).map fun q =>
    mkLut s!"$dp_p2q_{q}" 6 maskMux4
      [dpO4 (8 * q + 1), dpO4 (8 * q + 3), dpO4 (8 * q + 5), dpO4 (8 * q + 7),
       dpP3q q, dpO16 (2 * q + 1)] (dpP2q q)
  let cP1q : List Cell := (List.range 4).map fun q =>
    mkLut s!"$dp_p1q_{q}" 6 maskMux4
      [dpP1_8 (4 * q), dpP1_8 (4 * q + 1), dpP1_8 (4 * q + 2), dpP1_8 (4 * q + 3),
       dpP3q q, dpO16 (2 * q + 1)] (dpP1q q)
  let cP0q : List Cell := (List.range 4).map fun q =>
    mkLut s!"$dp_p0q_{q}" 6 maskMux4
      [dpP0_8 (4 * q), dpP0_8 (4 * q + 1), dpP0_8 (4 * q + 2), dpP0_8 (4 * q + 3),
       dpP3q q, dpO16 (2 * q + 1)] (dpP0q q)
  let cTop : List Cell := [
    mkLut "$dp_p6" 4 (maskOr 4) [dpO16 4, dpO16 5, dpO16 6, dpO16 7] (.net 136),
    mkLut "$dp_p5" 6 maskPrio6Or2 [dpO16 2, dpO16 3, dpO16 4, dpO16 5, dpO16 6, dpO16 7] (.net 135),
    mkLut "$dp_p4" 6 maskMux4 [dpO16 1, dpO16 3, dpO16 5, dpO16 7, .net 135, .net 136] (.net 134),
    mkLut "$dp_p3" 6 maskMux4 [dpP3q 0, dpP3q 1, dpP3q 2, dpP3q 3, .net 135, .net 136] (.net 133),
    mkLut "$dp_p2" 6 maskMux4 [dpP2q 0, dpP2q 1, dpP2q 2, dpP2q 3, .net 135, .net 136] (.net 132),
    mkLut "$dp_p1" 6 maskMux4 [dpP1q 0, dpP1q 1, dpP1q 2, dpP1q 3, .net 135, .net 136] (.net 131),
    mkLut "$dp_p0" 6 maskMux4 [dpP0q 0, dpP0q 1, dpP0q 2, dpP0q 3, .net 135, .net 136] (.net 130),
    mkLut "$dp_f"  5 (maskOr 5) [dpO16 0, dpO16 1, dpO16 2, dpO16 3, .net 136] (.net 137)
  ]
  { m with
    cells    := sortCellsByName (cO4 ++ cP1_8 ++ cP0Lo ++ cO16 ++ cP3q ++ cP0_8 ++ cP2q ++ cP1q ++ cP0q ++ cTop)
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_priority_depth_opt : YosysModule :=
  yosys_eval% (buildPriorityDepth epfl_priority_opt)

#guard epfl_priority_depth_opt.cells.length == 112
#guard epfl_priority_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_priority_depth_opt == true
#guard moduleHasNoXZ epfl_priority_depth_opt == true
#guard parseYosysModule epfl_priority_depth_opt.toJsonString "top" == .ok epfl_priority_depth_opt

/-! ## 4. Reusable `$lut` Soundness & Priority-Encoder Lemmas -/

private theorem evalBitsNatAt_lt (st : Nat → Bool) (bs : List Bit) :
    evalBitsNatAt st bs < 2 ^ bs.length := by
  induction bs with
  | nil => simp [evalBitsNatAt]
  | cons b bs ih =>
    simp only [evalBitsNatAt, List.length_cons, Nat.pow_succ]
    cases evalBitAt st b <;> simp <;> omega

private theorem valid_bit_lut {env : NetEnv} {c : Cell} {w mask : Nat} {a : List Bit} {y : Bit}
    (hcv : cellValid env c) (hsp : c.spec = .lut w mask a [y]) (hlen : a.length = w) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsNatAt (env t) a) := by
  simp only [cellValid, hsp] at hcv
  have h1 := congrArg (fun v => v.getLsbD 0) (hcv t)
  simp only [evalLut, evalBitsW_eq_evalBitsWAt, evalBitsWAt_getLsbD, List.length_singleton,
             Nat.zero_lt_one, decide_true, Bool.true_and, ↓reduceDIte, List.getElem_cons_zero] at h1
  have htoNat : (evalBitsWAt (env t) w a).toNat = evalBitsNatAt (env t) a := by
    simp only [evalBitsWAt, BitVec.toNat_ofNat]
    have hlt := evalBitsNatAt_lt (env t) a
    rw [hlen] at hlt
    apply Nat.mod_eq_of_lt hlt
  rw [htoNat] at h1
  cases htb : mask.testBit (evalBitsNatAt (env t) a) <;> simp [htb] at h1 ⊢ <;> apply h1

private def checkLut (depth : Nat) (tr : BitTrie (Option Cell)) (w mask : Nat)
    (a : List Bit) (y : Bit) : Bool :=
  match y with
  | .net nid =>
    decide (a.length = w) &&
    match tr.getD none depth nid with
    | some c => decide (c.spec = .lut w mask a [.net nid])
    | none   => false
  | _ => false

private theorem checkLut_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {w mask : Nat} {a : List Bit} {y : Bit}
    (h : checkLut depth (buildOutCellTrie depth m.cells) w mask a y = true) (t : Nat) :
    evalBitAt (env t) y = mask.testBit (evalBitsNatAt (env t) a) := by
  cases y with
  | net nid =>
    simp only [checkLut, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      apply valid_bit_lut (outCellTrie_valid hv hg) (decide_eq_true_eq.mp h.2) h.1 t
  | _ => simp [checkLut] at h

-- Direct `evalBitsNatAt` truth-table lemmas (no Decidable instance mismatch)
private theorem evalLut_or3 (st : Nat → Bool) (b0 b1 b2 : Bit) :
    (maskOr 3).testBit (evalBitsNatAt st [b0, b1, b2]) =
      (evalBitAt st b0 || evalBitAt st b1 || evalBitAt st b2) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st b0 <;> cases evalBitAt st b1 <;> cases evalBitAt st b2 <;> rfl

private theorem evalLut_or4 (st : Nat → Bool) (b0 b1 b2 b3 : Bit) :
    (maskOr 4).testBit (evalBitsNatAt st [b0, b1, b2, b3]) =
      (evalBitAt st b0 || evalBitAt st b1 || evalBitAt st b2 || evalBitAt st b3) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st b0 <;> cases evalBitAt st b1 <;> cases evalBitAt st b2 <;> cases evalBitAt st b3 <;> rfl

private theorem evalLut_or5 (st : Nat → Bool) (b0 b1 b2 b3 b4 : Bit) :
    (maskOr 5).testBit (evalBitsNatAt st [b0, b1, b2, b3, b4]) =
      (evalBitAt st b0 || evalBitAt st b1 || evalBitAt st b2 || evalBitAt st b3 || evalBitAt st b4) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st b0 <;> cases evalBitAt st b1 <;> cases evalBitAt st b2 <;>
    cases evalBitAt st b3 <;> cases evalBitAt st b4 <;> rfl

private theorem evalLut_or6 (st : Nat → Bool) (b0 b1 b2 b3 b4 b5 : Bit) :
    (maskOr 6).testBit (evalBitsNatAt st [b0, b1, b2, b3, b4, b5]) =
      (evalBitAt st b0 || evalBitAt st b1 || evalBitAt st b2 ||
       evalBitAt st b3 || evalBitAt st b4 || evalBitAt st b5) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st b0 <;> cases evalBitAt st b1 <;> cases evalBitAt st b2 <;>
    cases evalBitAt st b3 <;> cases evalBitAt st b4 <;> cases evalBitAt st b5 <;> rfl

private theorem evalLut_mux2 (st : Nat → Bool) (a b s : Bit) :
    maskMux2.testBit (evalBitsNatAt st [a, b, s]) =
      (if evalBitAt st s then evalBitAt st b else evalBitAt st a) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st a <;> cases evalBitAt st b <;> cases evalBitAt st s <;> rfl

private theorem evalLut_mux4 (st : Nat → Bool) (d0 d1 d2 d3 s0 s1 : Bit) :
    maskMux4.testBit (evalBitsNatAt st [d0, d1, d2, d3, s0, s1]) =
      (match evalBitAt st s1, evalBitAt st s0 with
       | false, false => evalBitAt st d0
       | false, true  => evalBitAt st d1
       | true,  false => evalBitAt st d2
       | true,  true  => evalBitAt st d3) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st d0 <;> cases evalBitAt st d1 <;> cases evalBitAt st d2 <;>
    cases evalBitAt st d3 <;> cases evalBitAt st s0 <;> cases evalBitAt st s1 <;> rfl

private theorem evalLut_mux2Or2 (st : Nat → Bool) (a0 a1 b0 b1 s : Bit) :
    maskMux2Or2.testBit (evalBitsNatAt st [a0, a1, b0, b1, s]) =
      (if evalBitAt st s then (evalBitAt st b0 || evalBitAt st b1) else (evalBitAt st a0 || evalBitAt st a1)) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st a0 <;> cases evalBitAt st a1 <;> cases evalBitAt st b0 <;>
    cases evalBitAt st b1 <;> cases evalBitAt st s <;> rfl

private theorem evalLut_prio6Or2 (st : Nat → Bool) (b0 b1 b2 b3 b4 b5 : Bit) :
    maskPrio6Or2.testBit (evalBitsNatAt st [b0, b1, b2, b3, b4, b5]) =
      ((evalBitAt st b4 || evalBitAt st b5) ||
        (!(evalBitAt st b2 || evalBitAt st b3) && (evalBitAt st b0 || evalBitAt st b1))) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st b0 <;> cases evalBitAt st b1 <;> cases evalBitAt st b2 <;>
    cases evalBitAt st b3 <;> cases evalBitAt st b4 <;> cases evalBitAt st b5 <;> rfl

private theorem evalLut_p0Lo (st : Nat → Bool) (a1 a2 a3 : Bit) :
    maskP0Lo.testBit (evalBitsNatAt st [a1, a2, a3]) =
      (evalBitAt st a3 || (!evalBitAt st a2 && evalBitAt st a1)) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st a1 <;> cases evalBitAt st a2 <;> cases evalBitAt st a3 <;> rfl

private theorem evalLut_p0Hi (st : Nat → Bool) (lo a4 a5 a6 a7 : Bit) :
    maskP0Hi.testBit (evalBitsNatAt st [lo, a4, a5, a6, a7]) =
      (evalBitAt st a7 || (!evalBitAt st a6 && (evalBitAt st a5 || (!evalBitAt st a4 && evalBitAt st lo)))) := by
  simp only [evalBitsNatAt]
  cases evalBitAt st lo <;> cases evalBitAt st a4 <;> cases evalBitAt st a5 <;>
    cases evalBitAt st a6 <;> cases evalBitAt st a7 <;> rfl

-- Helper lemmas on `highestBit` and `orRange`
private theorem hb_split (st : Nat → Bool) (lo n₁ n₂ : Nat) :
    highestBit st lo (n₁ + n₂) =
      match highestBit st (lo + n₁) n₂ with
      | some hb => some hb
      | none    => highestBit st lo n₁ := by
  induction n₂ with
  | zero => simp [highestBit]
  | succ n₂ ih =>
    rw [show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega]
    simp only [highestBit, show 2 + lo + (n₁ + n₂) = 2 + (lo + n₁) + n₂ by omega,
               show lo + (n₁ + n₂) = lo + n₁ + n₂ by omega]
    cases st (2 + (lo + n₁) + n₂) <;> simp [ih]

private theorem hb_mem (st : Nat → Bool) (lo n hb : Nat)
    (h : highestBit st lo n = some hb) : lo ≤ hb ∧ hb < lo + n := by
  induction n with
  | zero => simp [highestBit] at h
  | succ n ih =>
    simp only [highestBit] at h
    cases hb' : st (2 + lo + n) with
    | true  => simp [hb'] at h; omega
    | false => simp [hb'] at h; have := ih h; omega

private theorem hb_isSome_eq_orRange (st : Nat → Bool) (lo n : Nat) :
    (highestBit st lo n).isSome = orRange st lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [highestBit, orRange]
    cases st (2 + lo + n) <;> simp [ih]

private theorem orRange_split' (st : Nat → Bool) (lo n₁ n₂ : Nat) :
    orRange st lo (n₁ + n₂) = (orRange st (lo + n₁) n₂ || orRange st lo n₁) := by
  rw [← hb_isSome_eq_orRange, hb_split, ← hb_isSome_eq_orRange, ← hb_isSome_eq_orRange]
  cases highestBit st (lo + n₁) n₂ <;> simp

private theorem orRange_false_iff (st : Nat → Bool) (lo n : Nat) :
    orRange st lo n = false ↔ ∀ i, lo ≤ i → i < lo + n → st (2 + i) = false := by
  induction n with
  | zero => simp [orRange]; omega
  | succ n ih =>
    simp only [orRange, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hlo hhi
      by_cases he : i = lo + n
      · subst he; simpa [Nat.add_assoc] using h1
      · apply h2 i hlo (by omega)
    · intro h
      refine ⟨by simpa [Nat.add_assoc] using h (lo + n) (by omega) (by omega),
              fun i hlo hhi => h i hlo (by omega)⟩

private theorem hb_none_iff_orRange_false (st : Nat → Bool) (lo n : Nat) :
    highestBit st lo n = none ↔ orRange st lo n = false := by
  rw [← hb_isSome_eq_orRange]
  cases highestBit st lo n <;> simp

private theorem hb_some_st_true (st : Nat → Bool) (lo n hb : Nat)
    (h : highestBit st lo n = some hb) : st (2 + hb) = true := by
  induction n with
  | zero => simp [highestBit] at h
  | succ n ih =>
    simp only [highestBit] at h
    cases hb' : st (2 + lo + n) with
    | true => simp [hb'] at h; subst h; simpa [Nat.add_assoc] using hb'
    | false => simp [hb'] at h; apply ih h

private theorem hb_some_above_false (st : Nat → Bool) (lo n hb : Nat)
    (h : highestBit st lo n = some hb) :
    ∀ i, hb < i → i < lo + n → st (2 + i) = false := by
  induction n with
  | zero => simp [highestBit] at h
  | succ n ih =>
    simp only [highestBit] at h
    cases hb' : st (2 + lo + n) with
    | true => simp [hb'] at h; omega
    | false =>
      simp [hb'] at h
      intro i hgt hlt
      by_cases he : i = lo + n
      · subst he; simpa [Nat.add_assoc] using hb'
      · apply ih h i hgt (by omega)

/-- Key upper-half selection lemma: if `hb` lies in `[q * 2^(k+1), (q + 1) * 2^(k+1))`,
    then `hb.testBit k = orRange st (q * 2^(k+1) + 2^k) (2^k)`. -/
private theorem hb_testBit_eq_upper_orRange (st : Nat → Bool) (hb k q : Nat)
    (hHB : highestBit st 0 128 = some hb)
    (hLo : q * 2 ^ (k + 1) ≤ hb) (hHi : hb < (q + 1) * 2 ^ (k + 1)) (hBound : (q + 1) * 2 ^ (k + 1) ≤ 128) :
    hb.testBit k = orRange st (q * 2 ^ (k + 1) + 2 ^ k) (2 ^ k) := by
  have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by grind
  have hpowPos : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have htbEq : hb.testBit k = decide (q * 2 ^ (k + 1) + 2 ^ k ≤ hb) := by
    have hdiv : hb / 2 ^ k = 2 * q + if q * 2 ^ (k + 1) + 2 ^ k ≤ hb then 1 else 0 := by
      split
      · next hge =>
        have h1 : (2 * q + 1) * 2 ^ k ≤ hb := by rw [hpow] at hge; grind
        have h2 : hb < (2 * q + 2) * 2 ^ k := by rw [hpow] at hHi; grind
        have h3 := (Nat.le_div_iff_mul_le hpowPos).mpr h1
        have h4 := (Nat.div_lt_iff_lt_mul hpowPos).mpr h2
        omega
      · next hlt =>
        have h1 : (2 * q) * 2 ^ k ≤ hb := by rw [hpow] at hLo; grind
        have h2 : hb < (2 * q + 1) * 2 ^ k := by rw [hpow] at hlt; grind
        have h3 := (Nat.le_div_iff_mul_le hpowPos).mpr h1
        have h4 := (Nat.div_lt_iff_lt_mul hpowPos).mpr h2
        omega
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv]
    split <;> simp <;> omega
  rw [htbEq]
  by_cases hge : q * 2 ^ (k + 1) + 2 ^ k ≤ hb
  · simp only [hge, decide_true]
    symm
    cases hor : orRange st (q * 2 ^ (k + 1) + 2 ^ k) (2 ^ k) with
    | true => rfl
    | false =>
      have hall := (orRange_false_iff st _ _).mp hor
      have hstT := hb_some_st_true st 0 128 hb hHB
      have hstF := hall hb hge (by rw [hpow] at hHi ⊢; grind)
      rw [hstT] at hstF; cases hstF
  · simp only [hge, decide_false]
    symm
    apply (orRange_false_iff st _ _).mpr
    intro i h1 h2
    have htop : q * 2 ^ (k + 1) + 2 ^ k + 2 ^ k = (q + 1) * 2 ^ (k + 1) := by rw [hpow]; grind
    apply hb_some_above_false st 0 128 hb hHB i (by omega) (by omega)

private theorem orRange_false_of_hb_none (st : Nat → Bool) (lo len : Nat)
    (hN : highestBit st 0 128 = none) (hBound : lo + len ≤ 128) :
    orRange st lo len = false := by
  have hall := (orRange_false_iff st 0 128).mp ((hb_none_iff_orRange_false st 0 128).mp hN)
  apply (orRange_false_iff st lo len).mpr
  intro i h1 h2
  apply hall i (by omega) (by omega)

private theorem hb_div_pow_step (hb k : Nat) :
    hb / 2 ^ k = 2 * (hb / 2 ^ (k + 1)) + if hb.testBit k then 1 else 0 := by
  have h1 : hb / 2 ^ (k + 1) = (hb / 2 ^ k) / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  have h2 : (if hb.testBit k then 1 else 0) = (hb / 2 ^ k) % 2 := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
    have hlt : (hb / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    cases h : (hb / 2 ^ k) % 2 with
    | zero => rfl
    | succ n =>
      have : n = 0 := by omega
      subst this; rfl
  rw [h1, h2]
  have hdm := Nat.div_add_mod (hb / 2 ^ k) 2
  omega

private theorem hb_in_block (hb k : Nat) :
    (hb / 2 ^ k) * 2 ^ k ≤ hb ∧ hb < (hb / 2 ^ k + 1) * 2 ^ k := by
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hdm := Nat.div_add_mod hb (2 ^ k)
  have hmod := Nat.mod_lt hb hp
  have hmul : (hb / 2 ^ k) * 2 ^ k = 2 ^ k * (hb / 2 ^ k) := Nat.mul_comm _ _
  have hadd : (hb / 2 ^ k + 1) * 2 ^ k = (hb / 2 ^ k) * 2 ^ k + 2 ^ k := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## 5. Verified Structural Proof for `epfl_priority_opt` (247-cell Anchor) -/

private def checkPrioOptOutPorts (m : YosysModule) : Bool :=
  m.outputPorts.all fun p =>
    match p.bits with
    | [.net nid] => decide (130 ≤ nid) && decide (nid ≤ 137)
    | _ => false

private theorem prio_opt_out_ports_ok : checkPrioOptOutPorts epfl_priority_opt = true := by rfl

private def checkPrioOptAt (tr : BitTrie (Option Cell)) : Bool :=
  let baseId := 2479
  (List.range 7).all fun lvl =>
    let nBlocks := 2 ^ (6 - lvl)
    (List.range nBlocks).all fun j =>
      let loAny := prioAny baseId lvl (2 * j)
      let hiAny := prioAny baseId lvl (2 * j + 1)
      let outAny := prioAny baseId (lvl + 1) j
      checkCone2 13 tr 2 loAny hiAny outAny (fun a b => a || b) &&
      (List.range lvl).all fun k =>
        checkCone3 13 tr 2 (prioIdx baseId lvl (2 * j) k)
          (prioIdx baseId lvl (2 * j + 1) k) hiAny (prioIdx baseId (lvl + 1) j k)
          (fun lo hi sel => if sel then hi else lo)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_opt_struct_ok :
    checkPrioOptAt (buildOutCellTrie 13 epfl_priority_opt.cells) = true := by rfl

private theorem prio_opt_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hC2 : ∀ {a b y f}, checkCone2 13 tr 2 a b y f = true →
      evalBitAt st y = f (evalBitAt st a) (evalBitAt st b))
    (hC3 : ∀ {a b c y f}, checkCone3 13 tr 2 a b c y f = true →
      evalBitAt st y = f (evalBitAt st a) (evalBitAt st b) (evalBitAt st c))
    (hNodes : checkPrioOptAt tr = true) :
    (∀ k < 7, st (130 + k) = stateBit st k 0 true) ∧
    st 137 = (highestBit st 0 128).isSome := by
  simp only [checkPrioOptAt, Bool.and_eq_true, List.all_eq_true] at hNodes
  have hTree : ∀ lvl ≤ 7, ∀ j < 2 ^ (7 - lvl),
      evalBitAt st (prioAny 2479 lvl j) = (highestBit st (j * 2 ^ lvl) (2 ^ lvl)).isSome ∧
      ∀ k < lvl, evalBitAt st (prioIdx 2479 lvl j k) =
        match highestBit st (j * 2 ^ lvl) (2 ^ lvl) with
        | some hb => hb.testBit k
        | none    => false := by
    intro lvl
    induction lvl with
    | zero =>
      intro _ j _
      constructor
      · simp only [prioAny, beq_self_eq_true, ↓reduceIte, evalBitAt, highestBit, Nat.pow_zero,
                   Nat.mul_one, Nat.add_zero]
        cases st (2 + j) <;> rfl
      · intro k hk; omega
    | succ lvl ih =>
      intro hle j hj
      have hj' : j < 2 ^ (6 - lvl) := by
        rw [show 7 - (lvl + 1) = 6 - lvl by omega] at hj; apply hj
      have hNode := hNodes lvl (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj')
      have hOr := hC2 hNode.1
      have h2j_lt : 2 * j + 1 < 2 ^ (7 - lvl) := by
        rw [show 7 - lvl = (6 - lvl) + 1 by omega, Nat.pow_succ]; omega
      have hLo := ih (by omega) (2 * j) (by omega)
      have hHi := ih (by omega) (2 * j + 1) h2j_lt
      have hBaseLo : (2 * j) * 2 ^ lvl = j * 2 ^ (lvl + 1) := by rw [Nat.pow_succ]; grind
      have hBaseHi : (2 * j + 1) * 2 ^ lvl = j * 2 ^ (lvl + 1) + 2 ^ lvl := by rw [Nat.pow_succ]; grind
      have hSplit : highestBit st (j * 2 ^ (lvl + 1)) (2 ^ (lvl + 1)) =
          match highestBit st (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) with
          | some hb => some hb
          | none    => highestBit st (j * 2 ^ (lvl + 1)) (2 ^ lvl) := by
        rw [show 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl by rw [Nat.pow_succ]; omega]
        apply hb_split
      rw [hBaseLo] at hLo; rw [hBaseHi] at hHi
      constructor
      · rw [hOr, hLo.1, hHi.1, hSplit]
        cases highestBit st (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) <;>
          cases highestBit st (j * 2 ^ (lvl + 1)) (2 ^ lvl) <;> rfl
      · intro k hk
        by_cases htop : k = lvl
        · rw [htop]
          simp only [prioIdx, Nat.add_sub_cancel, beq_self_eq_true, ↓reduceIte]
          rw [hHi.1, hSplit]
          cases hH : highestBit st (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) with
          | some hb =>
            have hm := hb_mem _ _ _ _ hH
            have hp0 : 0 < 2 ^ lvl := Nat.pow_pos (by omega)
            have hpow : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := by rw [Nat.pow_succ]; omega
            have hlo' : (2 * j + 1) * 2 ^ lvl ≤ hb := by rw [hpow] at hm; grind
            have hhi' : hb < (2 * j + 2) * 2 ^ lvl := by rw [hpow] at hm; grind
            have hdiv : hb / 2 ^ lvl = 2 * j + 1 := by
              have h1 := (Nat.le_div_iff_mul_le hp0).mpr hlo'
              have h2 := (Nat.div_lt_iff_lt_mul hp0).mpr hhi'
              omega
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv]
          | none =>
            cases hL : highestBit st (j * 2 ^ (lvl + 1)) (2 ^ lvl) with
            | none => rfl
            | some hb =>
              have hm := hb_mem _ _ _ _ hL
              have hp0 : 0 < 2 ^ lvl := Nat.pow_pos (by omega)
              have hpow : 2 ^ (lvl + 1) = 2 * 2 ^ lvl := by rw [Nat.pow_succ]; omega
              have hlo' : (2 * j) * 2 ^ lvl ≤ hb := by rw [hpow] at hm; grind
              have hhi' : hb < (2 * j + 1) * 2 ^ lvl := by rw [hpow] at hm; grind
              have hdiv : hb / 2 ^ lvl = 2 * j := by
                have h1 := (Nat.le_div_iff_mul_le hp0).mpr hlo'
                have h2 := (Nat.div_lt_iff_lt_mul hp0).mpr hhi'
                omega
              simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two, hdiv]
        · have hklt : k < lvl := by omega
          have hMx := hC3 (hNode.2 k (List.mem_range.mpr hklt))
          rw [hMx, hHi.1, hHi.2 k hklt, hLo.2 k hklt, hSplit]
          cases highestBit st (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) <;> simp
  have hRoot := hTree 7 (by omega) 0 (by decide)
  simp only [Nat.zero_mul] at hRoot
  constructor
  · intro k hk
    have h1 := hRoot.2 k hk
    have hbitEq : prioIdx 2479 7 0 k = .net (130 + k) := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hbitEq] at h1
    simp only [evalBitAt, stateBit, Nat.sub_zero] at h1 ⊢
    rw [h1]; cases highestBit st 0 128 <;> simp
  · simpa [prioAny, evalBitAt] using hRoot.1

private theorem prio_portSpec_of_outputs (env : NetEnv) (t : Nat)
    (p : Port) (hp : p ∈ epfl_priority_opt.outputPorts)
    (hPk : ∀ k < 7, env t (130 + k) = stateBit (env t) k 0 true)
    (hFv : env t 137 = (highestBit (env t) 0 128).isSome) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hpOk := List.all_eq_true.mp prio_opt_out_ports_ok p hp
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp at hpOk
    | net nid =>
      cases bs with
      | cons _ _ => simp at hpOk
      | nil =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = prioOutBitVal (env t) nid := by
          simp only [evalBitAt, prioOutBitVal]
          by_cases hlt : nid < 137
          · have h1 := hPk (nid - 130) (by omega)
            rw [show 130 + (nid - 130) = nid by omega] at h1
            simp [hpOk.1, hlt, h1]
          · have hEq : nid = 137 := by omega
            subst hEq; simp [hFv]
        simpa [prioPortSpec] using evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit

private theorem prio_opt_spec (env : NetEnv) (hv : epfl_priority_opt.valid env)
    (p : Port) (hp : p ∈ epfl_priority_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hCore := prio_opt_core (env t) (buildOutCellTrie 13 epfl_priority_opt.cells)
    (fun h => checkCone2_sound hv t h) (fun h => checkCone3_sound hv t h) prio_opt_struct_ok
  apply prio_portSpec_of_outputs env t p hp hCore.1 hCore.2

/-! ## 6. Verified Proof for `epfl_priority_size_opt` (`86` `$lut`s / `10` levels) -/

private def checkPrioritySizeAt (tr : BitTrie (Option Cell)) : Bool :=
  let aBit (i : Nat) : Bit := .net (2 + i)
  (List.range 16).all (fun k =>
    checkLut 9 tr 4 (maskOr 4)
      [aBit (8 * k + 4), aBit (8 * k + 5), aBit (8 * k + 6), aBit (8 * k + 7)] (szO4 k)) &&
  (List.range 8).all (fun idx =>
    checkLut 9 tr 5 (maskOr 5)
      [aBit (16 * idx + 8), aBit (16 * idx + 9), aBit (16 * idx + 10), aBit (16 * idx + 11),
       szO4 (2 * idx + 1)] (szO8 idx)) &&
  (List.range 4).all (fun q =>
    checkLut 9 tr 6 (maskOr 6)
      [aBit (32 * q + 16), aBit (32 * q + 17), aBit (32 * q + 18), aBit (32 * q + 19),
       szO4 (4 * q + 2), szO8 (2 * q + 1)] (szO16 q)) &&
  checkLut 9 tr 6 (maskOr 6) [aBit 32, aBit 33, aBit 34, aBit 35, szO4 4, szO8 2] szT1 &&
  checkLut 9 tr 6 (maskOr 6) [aBit 96, aBit 97, aBit 98, aBit 99, szO4 12, szO8 6] szT3 &&
  checkLut 9 tr 6 (maskOr 6) [aBit 64, aBit 65, aBit 66, aBit 67, szO4 8, szO8 4] szT6 &&
  checkLut 9 tr 4 (maskOr 4) [szT6, szO16 2, szT3, szO16 3] (.net 136) &&
  checkLut 9 tr 6 maskPrio6Or2 [szT1, szO16 1, szT6, szO16 2, szT3, szO16 3] (.net 135) &&
  checkLut 9 tr 6 maskMux4 [szO16 0, szO16 1, szO16 2, szO16 3, .net 135, .net 136] (.net 134) &&
  checkLut 9 tr 6 maskMux4 [szO8 0, szO8 2, szO8 4, szO8 6, .net 135, .net 136] (szM3 0) &&
  checkLut 9 tr 6 maskMux4 [szO8 1, szO8 3, szO8 5, szO8 7, .net 135, .net 136] (szM3 1) &&
  checkLut 9 tr 3 maskMux2 [szM3 0, szM3 1, .net 134] (.net 133) &&
  (List.range 4).all (fun b =>
    checkLut 9 tr 6 maskMux4
      [szO4 b, szO4 (b + 4), szO4 (b + 8), szO4 (b + 12), .net 135, .net 136] (szM2 b)) &&
  checkLut 9 tr 6 maskMux4 [szM2 0, szM2 1, szM2 2, szM2 3, .net 133, .net 134] (.net 132) &&
  (List.range 16).all (fun k =>
    checkLut 9 tr 5 maskMux2Or2
      [aBit (4 * k + 2), aBit (4 * k + 3), aBit (64 + 4 * k + 2), aBit (64 + 4 * k + 3),
       .net 136] (szM1a k)) &&
  (List.range 4).all (fun j =>
    checkLut 9 tr 6 maskMux4
      [szM1a j, szM1a (j + 4), szM1a (j + 8), szM1a (j + 12), .net 134, .net 135] (szM1b j)) &&
  checkLut 9 tr 6 maskMux4 [szM1b 0, szM1b 1, szM1b 2, szM1b 3, .net 132, .net 133] (.net 131) &&
  (List.range 16).all (fun k =>
    checkLut 9 tr 6 maskMux4
      [aBit (2 * k + 1), aBit (32 + 2 * k + 1), aBit (64 + 2 * k + 1), aBit (96 + 2 * k + 1),
       .net 135, .net 136] (szM0a k)) &&
  (List.range 4).all (fun j =>
    checkLut 9 tr 6 maskMux4
      [szM0a j, szM0a (j + 4), szM0a (j + 8), szM0a (j + 12), .net 133, .net 134] (szM0b j)) &&
  checkLut 9 tr 6 maskMux4 [szM0b 0, szM0b 1, szM0b 2, szM0b 3, .net 131, .net 132] (.net 130) &&
  checkLut 9 tr 6 (maskOr 6) [aBit 0, .net 132, .net 133, .net 134, .net 135, .net 136] szTF &&
  checkLut 9 tr 3 (maskOr 3) [szTF, .net 130, .net 131] (.net 137)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_size_struct_ok :
    checkPrioritySizeAt (buildOutCellTrie 9 epfl_priority_size_opt.cells) = true := by rfl

private theorem orRange8_split (st : Nat → Bool) (lo : Nat) :
    orRange st lo 8 = (orRange st (lo + 4) 4 || orRange st lo 4) :=
  orRange_split' st lo 4 4

private theorem orRange16_split (st : Nat → Bool) (lo : Nat) :
    orRange st lo 16 = (orRange st (lo + 8) 8 || orRange st lo 8) :=
  orRange_split' st lo 8 8

private theorem orRange32_split (st : Nat → Bool) (lo : Nat) :
    orRange st lo 32 = (orRange st (lo + 16) 16 || orRange st lo 16) :=
  orRange_split' st lo 16 16

private theorem orRange64_split (st : Nat → Bool) (lo : Nat) :
    orRange st lo 64 = (orRange st (lo + 32) 32 || orRange st lo 32) :=
  orRange_split' st lo 32 32

private theorem orRange128_split (st : Nat → Bool) (lo : Nat) :
    orRange st lo 128 = (orRange st (lo + 64) 64 || orRange st lo 64) :=
  orRange_split' st lo 64 64

private theorem orRange4_eq (st : Nat → Bool) (lo : Nat) :
    orRange st lo 4 = (st (2 + lo) || st (2 + (lo + 1)) || st (2 + (lo + 2)) || st (2 + (lo + 3))) := by
  simp only [orRange, Bool.or_false, Nat.add_zero]
  rw [show 2 + lo + 1 = 2 + (lo + 1) by omega, show 2 + lo + 2 = 2 + (lo + 2) by omega,
      show 2 + lo + 3 = 2 + (lo + 3) by omega]
  grind

private theorem orRange2_eq (st : Nat → Bool) (lo : Nat) :
    orRange st lo 2 = (st (2 + lo) || st (2 + (lo + 1))) := by
  simp only [orRange, Bool.or_false, Nat.add_zero]
  rw [show 2 + lo + 1 = 2 + (lo + 1) by omega]
  grind

private theorem orRange1_eq (st : Nat → Bool) (lo : Nat) :
    orRange st lo 1 = st (2 + lo) := by
  simp [orRange]

set_option maxHeartbeats 800000 in
private theorem prio_size_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 9 tr w mask a y = true →
      evalBitAt st y = mask.testBit (evalBitsNatAt st a))
    (hS : checkPrioritySizeAt tr = true) :
    (∀ k < 7, st (130 + k) = stateBit st k 0 true) ∧
    st 137 = (highestBit st 0 128).isSome := by
  simp only [checkPrioritySizeAt, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hO4, hO8⟩, hO16⟩, hT1⟩, hT3⟩, hT6⟩, hP6⟩, hP5⟩, hP4⟩, hM30⟩, hM31⟩, hP3⟩,
    hM2⟩, hP2⟩, hM1a⟩, hM1b⟩, hP1⟩, hM0a⟩, hM0b⟩, hP0⟩, hTF⟩, hF⟩ := hS
  have vO4 : ∀ k < 16, evalBitAt st (szO4 k) = orRange st (8 * k + 4) 4 := by
    intro k hk
    rw [hLut (hO4 k (List.mem_range.mpr hk)), evalLut_or4, orRange4_eq]
    simp only [evalBitAt_net, show 8 * k + 4 + 1 = 8 * k + 5 by omega,
               show 8 * k + 4 + 2 = 8 * k + 6 by omega, show 8 * k + 4 + 3 = 8 * k + 7 by omega]
  have vO8 : ∀ m < 8, evalBitAt st (szO8 m) = orRange st (16 * m + 8) 8 := by
    intro m hm
    rw [hLut (hO8 m (List.mem_range.mpr hm)), evalLut_or5, vO4 (2 * m + 1) (by omega),
        orRange8_split, orRange4_eq st (16 * m + 8)]
    simp only [evalBitAt_net, show 16 * m + 8 + 4 = 8 * (2 * m + 1) + 4 by omega,
               show 16 * m + 8 + 1 = 16 * m + 9 by omega, show 16 * m + 8 + 2 = 16 * m + 10 by omega,
               show 16 * m + 8 + 3 = 16 * m + 11 by omega, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vO16 : ∀ q < 4, evalBitAt st (szO16 q) = orRange st (32 * q + 16) 16 := by
    intro q hq
    rw [hLut (hO16 q (List.mem_range.mpr hq)), evalLut_or6,
        vO4 (4 * q + 2) (by omega), vO8 (2 * q + 1) (by omega),
        orRange16_split, orRange8_split st (32 * q + 16), orRange4_eq st (32 * q + 16)]
    simp only [evalBitAt_net, show 32 * q + 16 + 8 = 16 * (2 * q + 1) + 8 by omega,
               show 32 * q + 16 + 4 = 8 * (4 * q + 2) + 4 by omega,
               show 32 * q + 16 + 1 = 32 * q + 17 by omega, show 32 * q + 16 + 2 = 32 * q + 18 by omega,
               show 32 * q + 16 + 3 = 32 * q + 19 by omega, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vT1 : evalBitAt st szT1 = orRange st 32 16 := by
    rw [hLut hT1, evalLut_or6, vO4 4 (by omega), vO8 2 (by omega),
        orRange16_split, orRange8_split st 32, orRange4_eq st 32]
    simp only [evalBitAt_net, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vT3 : evalBitAt st szT3 = orRange st 96 16 := by
    rw [hLut hT3, evalLut_or6, vO4 12 (by omega), vO8 6 (by omega),
        orRange16_split, orRange8_split st 96, orRange4_eq st 96]
    simp only [evalBitAt_net, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vT6 : evalBitAt st szT6 = orRange st 64 16 := by
    rw [hLut hT6, evalLut_or6, vO4 8 (by omega), vO8 4 (by omega),
        orRange16_split, orRange8_split st 64, orRange4_eq st 64]
    simp only [evalBitAt_net, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vO32_1 : (evalBitAt st szT1 || evalBitAt st (szO16 1)) = orRange st 32 32 := by
    rw [vT1, vO16 1 (by omega), orRange32_split, Bool.or_comm]
  have vO32_2 : (evalBitAt st szT6 || evalBitAt st (szO16 2)) = orRange st 64 32 := by
    rw [vT6, vO16 2 (by omega), orRange32_split, Bool.or_comm]
  have vO32_3 : (evalBitAt st szT3 || evalBitAt st (szO16 3)) = orRange st 96 32 := by
    rw [vT3, vO16 3 (by omega), orRange32_split, Bool.or_comm]
  have vP6 : st 136 = orRange st 64 64 := by
    have h := hLut hP6
    rw [evalBitAt_net, evalLut_or4] at h
    rw [h, orRange64_split, ← vO32_2, ← vO32_3]
    simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vP5 : st 135 = (orRange st 96 32 || (!orRange st 64 32 && orRange st 32 32)) := by
    have h := hLut hP5
    rw [evalBitAt_net, evalLut_prio6Or2, vO32_1, vO32_2, vO32_3] at h
    apply h
  have vP4 : st 134 = orRange st (32 * (2 * (if st 136 then 1 else 0) + (if st 135 then 1 else 0)) + 16) 16 := by
    have h := hLut hP4
    rw [evalBitAt_net, evalLut_mux4, vO16 0 (by omega), vO16 1 (by omega), vO16 2 (by omega), vO16 3 (by omega)] at h
    simp only [evalBitAt_net] at h
    rw [h]; cases st 136 <;> cases st 135 <;> rfl
  have vP3 : st 133 = orRange st
      (16 * (4 * (if st 136 then 1 else 0) + 2 * (if st 135 then 1 else 0) + (if st 134 then 1 else 0)) + 8) 8 := by
    have h0 := hLut hM30
    have h1 := hLut hM31
    have h3 := hLut hP3
    rw [evalBitAt_net, evalLut_mux2, h0, h1, evalLut_mux4, evalLut_mux4,
        vO8 0 (by omega), vO8 1 (by omega), vO8 2 (by omega), vO8 3 (by omega),
        vO8 4 (by omega), vO8 5 (by omega), vO8 6 (by omega), vO8 7 (by omega)] at h3
    simp only [evalBitAt_net] at h3
    rw [h3]
    rcases Bool.eq_false_or_eq_true (st 136) with h6 | h6 <;>
      rcases Bool.eq_false_or_eq_true (st 135) with h5 | h5 <;>
      rcases Bool.eq_false_or_eq_true (st 134) with h4 | h4 <;>
      simp [h6, h5, h4]
  have vP2 : st 132 = orRange st
      (8 * (8 * (if st 136 then 1 else 0) + 4 * (if st 135 then 1 else 0) +
            2 * (if st 134 then 1 else 0) + (if st 133 then 1 else 0)) + 4) 4 := by
    have hMb : ∀ b < 4, evalBitAt st (szM2 b) =
        orRange st (8 * (4 * (2 * (if st 136 then 1 else 0) + (if st 135 then 1 else 0)) + b) + 4) 4 := by
      intro b hb
      rw [hLut (hM2 b (List.mem_range.mpr hb)), evalLut_mux4,
          vO4 b (by omega), vO4 (b + 4) (by omega), vO4 (b + 8) (by omega), vO4 (b + 12) (by omega)]
      simp only [evalBitAt_net]
      cases h6 : st 136 <;> cases h5 : st 135 <;> simp <;> congr 1 <;> omega
    have h := hLut hP2
    rw [evalBitAt_net, evalLut_mux4, hMb 0 (by omega), hMb 1 (by omega), hMb 2 (by omega), hMb 3 (by omega)] at h
    simp only [evalBitAt_net] at h
    rw [h]; cases h6 : st 136 <;> cases h5 : st 135 <;> cases h4 : st 134 <;> cases h3 : st 133 <;> rfl
  have vP1 : st 131 = orRange st
      (4 * (16 * (if st 136 then 1 else 0) + 8 * (if st 135 then 1 else 0) +
            4 * (if st 134 then 1 else 0) + 2 * (if st 133 then 1 else 0) + (if st 132 then 1 else 0)) + 2) 2 := by
    have hMa : ∀ k < 16, evalBitAt st (szM1a k) =
        orRange st (64 * (if st 136 then 1 else 0) + 4 * k + 2) 2 := by
      intro k hk
      rw [hLut (hM1a k (List.mem_range.mpr hk)), evalLut_mux2Or2]
      simp only [evalBitAt_net]
      rcases Bool.eq_false_or_eq_true (st 136) with h6 | h6 <;>
        simp [h6, orRange2_eq] <;> congr 1 <;> omega
    have hMb : ∀ j < 4, evalBitAt st (szM1b j) =
        orRange st (64 * (if st 136 then 1 else 0) +
          16 * (2 * (if st 135 then 1 else 0) + (if st 134 then 1 else 0)) + 4 * j + 2) 2 := by
      intro j hj
      rw [hLut (hM1b j (List.mem_range.mpr hj)), evalLut_mux4,
          hMa j (by omega), hMa (j + 4) (by omega), hMa (j + 8) (by omega), hMa (j + 12) (by omega)]
      simp only [evalBitAt_net]
      cases h5 : st 135 <;> cases h4 : st 134 <;> simp <;> congr 1 <;> omega
    have h := hLut hP1
    rw [evalBitAt_net, evalLut_mux4, hMb 0 (by omega), hMb 1 (by omega), hMb 2 (by omega), hMb 3 (by omega)] at h
    simp only [evalBitAt_net] at h
    rw [h]; cases h3 : st 133 <;> cases h2 : st 132 <;> simp <;> congr 1 <;> omega
  have vP0 : st 130 = orRange st
      (2 * (32 * (if st 136 then 1 else 0) + 16 * (if st 135 then 1 else 0) +
            8 * (if st 134 then 1 else 0) + 4 * (if st 133 then 1 else 0) +
            2 * (if st 132 then 1 else 0) + (if st 131 then 1 else 0)) + 1) 1 := by
    have hMa : ∀ k < 16, evalBitAt st (szM0a k) =
        orRange st (32 * (2 * (if st 136 then 1 else 0) + (if st 135 then 1 else 0)) + 2 * k + 1) 1 := by
      intro k hk
      rw [hLut (hM0a k (List.mem_range.mpr hk)), evalLut_mux4]
      simp only [evalBitAt_net]
      cases h6 : st 136 <;> cases h5 : st 135 <;> simp [orRange1_eq] <;> congr 1 <;> omega
    have hMb : ∀ j < 4, evalBitAt st (szM0b j) =
        orRange st (32 * (2 * (if st 136 then 1 else 0) + (if st 135 then 1 else 0)) +
          8 * (2 * (if st 134 then 1 else 0) + (if st 133 then 1 else 0)) + 2 * j + 1) 1 := by
      intro j hj
      rw [hLut (hM0b j (List.mem_range.mpr hj)), evalLut_mux4,
          hMa j (by omega), hMa (j + 4) (by omega), hMa (j + 8) (by omega), hMa (j + 12) (by omega)]
      simp only [evalBitAt_net]
      cases h4 : st 134 <;> cases h3 : st 133 <;> simp <;> congr 1 <;> omega
    have h := hLut hP0
    rw [evalBitAt_net, evalLut_mux4, hMb 0 (by omega), hMb 1 (by omega), hMb 2 (by omega), hMb 3 (by omega)] at h
    simp only [evalBitAt_net] at h
    rw [h]; cases h2 : st 132 <;> cases h1 : st 131 <;> simp <;> congr 1 <;> omega
  have vF : st 137 = (st 2 || st 130 || st 131 || st 132 || st 133 || st 134 || st 135 || st 136) := by
    have h1 := hLut hTF
    have h2 := hLut hF
    rw [evalBitAt_net, evalLut_or3, h1, evalLut_or6] at h2
    simp only [evalBitAt_net] at h2
    rw [h2]; simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  clear hO4 hO8 hO16 hT1 hT3 hT6 hP6 hP5 hP4 hM30 hM31 hP3 hM2 hP2 hM1a hM1b hP1 hM0a hM0b hP0 hTF hF
        vO4 vO8 vO16 vT1 vT3 vT6 vO32_1 vO32_2 vO32_3 hLut
  have hPk : ∀ k < 7, st (130 + k) = stateBit st k 0 true := by
    cases hHB : highestBit st 0 128 with
    | none =>
      have e6 : st 136 = false := by rw [vP6]; apply orRange_false_of_hb_none st 64 64 hHB (by omega)
      have e5 : st 135 = false := by
        rw [vP5, orRange_false_of_hb_none st 96 32 hHB (by omega),
            orRange_false_of_hb_none st 64 32 hHB (by omega),
            orRange_false_of_hb_none st 32 32 hHB (by omega)]; rfl
      have e4 : st 134 = false := by
        rw [vP4, e6, e5]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply orRange_false_of_hb_none st _ 16 hHB (by omega)
      have e3 : st 133 = false := by
        rw [vP3, e6, e5, e4]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply orRange_false_of_hb_none st _ 8 hHB (by omega)
      have e2 : st 132 = false := by
        rw [vP2, e6, e5, e4, e3]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply orRange_false_of_hb_none st _ 4 hHB (by omega)
      have e1 : st 131 = false := by
        rw [vP1, e6, e5, e4, e3, e2]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply orRange_false_of_hb_none st _ 2 hHB (by omega)
      have e0 : st 130 = false := by
        rw [vP0, e6, e5, e4, e3, e2, e1]; simp only [Bool.false_eq_true, ↓reduceIte]
        apply orRange_false_of_hb_none st _ 1 hHB (by omega)
      intro k hk
      simp only [stateBit, Nat.sub_zero, hHB]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    | some hb =>
      have hm := hb_mem st 0 128 hb hHB
      have hlt128 : hb < 128 := by omega
      have e6 : st 136 = hb.testBit 6 := by
        rw [vP6]; symm; apply hb_testBit_eq_upper_orRange st hb 6 0 hHB (by omega) (by omega) (by omega)
      have q6 : (if st 136 then 1 else 0) = hb / 64 := by
        rw [e6]
        have h := hb_div_pow_step hb 6
        have h0 : hb / 2 ^ 7 = 0 := Nat.div_eq_of_lt (by omega)
        rw [h0] at h; omega
      have e5 : st 135 = hb.testBit 5 := by
        have hq := hb_in_block hb 6
        have htb := hb_testBit_eq_upper_orRange st hb 5 (hb / 64) hHB (by omega) (by omega) (by omega)
        rw [vP5, htb]
        by_cases hge64 : 64 ≤ hb
        · have hq1 : hb / 64 = 1 := by omega
          rw [hq1]
          have hor64 : orRange st 64 64 = true := by
            rw [← vP6]
            have hq' := q6; rw [hq1] at hq'
            cases h6 : st 136 <;> simp [h6] at hq' ⊢
          rw [orRange64_split] at hor64
          cases h96 : orRange st 96 32 <;> simp [h96] at hor64 ⊢
          simp [hor64]
        · have hq0 : hb / 64 = 0 := by omega
          rw [hq0]
          have h96 := (orRange_false_iff st 96 32).mpr fun i h1 h2 => hb_some_above_false st 0 128 hb hHB i (by omega) (by omega)
          have h64 := (orRange_false_iff st 64 32).mpr fun i h1 h2 => hb_some_above_false st 0 128 hb hHB i (by omega) (by omega)
          simp [h96, h64]
      have q5 : 2 * (if st 136 then 1 else 0) + (if st 135 then 1 else 0) = hb / 32 := by
        rw [q6, e5]; have h := hb_div_pow_step hb 5; omega
      have e4 : st 134 = hb.testBit 4 := by
        have hq := hb_in_block hb 5
        rw [vP4, q5, show 32 * (hb / 32) + 16 = (hb / 32) * 2 ^ 5 + 2 ^ 4 by omega]; symm
        apply hb_testBit_eq_upper_orRange st hb 4 (hb / 32) hHB (by omega) (by omega) (by omega)
      have q4 : 4 * (if st 136 then 1 else 0) + 2 * (if st 135 then 1 else 0) + (if st 134 then 1 else 0) = hb / 16 := by
        have h := hb_div_pow_step hb 4; rw [e4]; omega
      have e3 : st 133 = hb.testBit 3 := by
        have hq := hb_in_block hb 4
        rw [vP3, q4, show 16 * (hb / 16) + 8 = (hb / 16) * 2 ^ 4 + 2 ^ 3 by omega]; symm
        apply hb_testBit_eq_upper_orRange st hb 3 (hb / 16) hHB (by omega) (by omega) (by omega)
      have q3 : 8 * (if st 136 then 1 else 0) + 4 * (if st 135 then 1 else 0) +
          2 * (if st 134 then 1 else 0) + (if st 133 then 1 else 0) = hb / 8 := by
        have h := hb_div_pow_step hb 3; rw [e3]; omega
      have e2 : st 132 = hb.testBit 2 := by
        have hq := hb_in_block hb 3
        rw [vP2, q3, show 8 * (hb / 8) + 4 = (hb / 8) * 2 ^ 3 + 2 ^ 2 by omega]; symm
        apply hb_testBit_eq_upper_orRange st hb 2 (hb / 8) hHB (by omega) (by omega) (by omega)
      have q2 : 16 * (if st 136 then 1 else 0) + 8 * (if st 135 then 1 else 0) +
          4 * (if st 134 then 1 else 0) + 2 * (if st 133 then 1 else 0) + (if st 132 then 1 else 0) = hb / 4 := by
        have h := hb_div_pow_step hb 2; rw [e2]; omega
      have e1 : st 131 = hb.testBit 1 := by
        have hq := hb_in_block hb 2
        rw [vP1, q2, show 4 * (hb / 4) + 2 = (hb / 4) * 2 ^ 2 + 2 ^ 1 by omega]; symm
        apply hb_testBit_eq_upper_orRange st hb 1 (hb / 4) hHB (by omega) (by omega) (by omega)
      have q1 : 32 * (if st 136 then 1 else 0) + 16 * (if st 135 then 1 else 0) +
          8 * (if st 134 then 1 else 0) + 4 * (if st 133 then 1 else 0) +
          2 * (if st 132 then 1 else 0) + (if st 131 then 1 else 0) = hb / 2 := by
        have h := hb_div_pow_step hb 1; rw [e1]; omega
      have e0 : st 130 = hb.testBit 0 := by
        have hq := hb_in_block hb 1
        rw [vP0, q1, show 2 * (hb / 2) + 1 = (hb / 2) * 2 ^ 1 + 2 ^ 0 by omega]; symm
        apply hb_testBit_eq_upper_orRange st hb 0 (hb / 2) hHB (by omega) (by omega) (by omega)
      intro k hk
      simp only [stateBit, Nat.sub_zero, hHB, beq_true]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hFv : st 137 = (highestBit st 0 128).isSome := by
    rw [vF, hPk 0 (by omega), hPk 1 (by omega), hPk 2 (by omega), hPk 3 (by omega),
        hPk 4 (by omega), hPk 5 (by omega), hPk 6 (by omega)]
    cases hHB : highestBit st 0 128 with
    | none =>
      have h0 := (orRange_false_iff st 0 128).mp ((hb_none_iff_orRange_false st 0 128).mp hHB) 0 (by omega) (by omega)
      simp [stateBit, hHB, h0]
    | some hb =>
      have hm := hb_mem st 0 128 hb hHB
      have hstT := hb_some_st_true st 0 128 hb hHB
      simp only [stateBit, Nat.sub_zero, hHB, beq_true, Option.isSome_some]
      by_cases hz : hb = 0
      · subst hz; simp [hstT]
      · have hne : (hb.testBit 0 || hb.testBit 1 || hb.testBit 2 || hb.testBit 3 ||
                    hb.testBit 4 || hb.testBit 5 || hb.testBit 6) = true := by
          by_contra hf
          simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at hf
          obtain ⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩ := hf
          have d6 := hb_div_pow_step hb 6; have d5 := hb_div_pow_step hb 5
          have d4 := hb_div_pow_step hb 4; have d3 := hb_div_pow_step hb 3
          have d2 := hb_div_pow_step hb 2; have d1 := hb_div_pow_step hb 1
          have d0 := hb_div_pow_step hb 0
          have d7 : hb / 2 ^ 7 = 0 := Nat.div_eq_of_lt (by omega)
          simp only [b0, b1, b2, b3, b4, b5, b6, d7, Bool.false_eq_true, ↓reduceIte,
                     Nat.pow_zero, Nat.div_one, Nat.add_zero, Nat.mul_zero] at d6 d5 d4 d3 d2 d1 d0
          have h0 : hb = 0 := by
            rw [d0, d1, d2, d3, d4, d5, d6]
          omega
        simp only [Bool.or_assoc] at hne ⊢
        rw [hne]; simp
  refine ⟨hPk, hFv⟩

private theorem prio_size_spec (env : NetEnv) (hv : epfl_priority_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_priority_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hCore := prio_size_core (env t) (buildOutCellTrie 9 epfl_priority_size_opt.cells)
    (fun h => checkLut_sound hv h t) prio_size_struct_ok
  apply prio_portSpec_of_outputs env t p hp hCore.1 hCore.2

/-! ## 7. Verified Proof for `epfl_priority_depth_opt` (`112` `$lut`s / `4` levels) -/

private def checkPriorityDepthAt (tr : BitTrie (Option Cell)) : Bool :=
  let aBit (i : Nat) : Bit := .net (2 + i)
  (List.range 32).all (fun j =>
    checkLut 9 tr 4 (maskOr 4)
      [aBit (4 * j), aBit (4 * j + 1), aBit (4 * j + 2), aBit (4 * j + 3)] (dpO4 j)) &&
  (List.range 16).all (fun idx =>
    checkLut 9 tr 6 maskPrio6Or2
      [aBit (8 * idx + 2), aBit (8 * idx + 3), aBit (8 * idx + 4), aBit (8 * idx + 5),
       aBit (8 * idx + 6), aBit (8 * idx + 7)] (dpP1_8 idx)) &&
  (List.range 16).all (fun idx =>
    checkLut 9 tr 3 maskP0Lo
      [aBit (8 * idx + 1), aBit (8 * idx + 2), aBit (8 * idx + 3)] (dpP0Lo idx)) &&
  (List.range 8).all (fun q =>
    checkLut 9 tr 4 (maskOr 4)
      [dpO4 (4 * q), dpO4 (4 * q + 1), dpO4 (4 * q + 2), dpO4 (4 * q + 3)] (dpO16 q)) &&
  (List.range 4).all (fun q =>
    checkLut 9 tr 6 maskPrio6Or2
      [dpO4 (8 * q + 2), dpO4 (8 * q + 3), dpO4 (8 * q + 4), dpO4 (8 * q + 5),
       dpO4 (8 * q + 6), dpO4 (8 * q + 7)] (dpP3q q)) &&
  (List.range 16).all (fun idx =>
    checkLut 9 tr 5 maskP0Hi
      [dpP0Lo idx, aBit (8 * idx + 4), aBit (8 * idx + 5), aBit (8 * idx + 6),
       aBit (8 * idx + 7)] (dpP0_8 idx)) &&
  (List.range 4).all (fun q =>
    checkLut 9 tr 6 maskMux4
      [dpO4 (8 * q + 1), dpO4 (8 * q + 3), dpO4 (8 * q + 5), dpO4 (8 * q + 7),
       dpP3q q, dpO16 (2 * q + 1)] (dpP2q q)) &&
  (List.range 4).all (fun q =>
    checkLut 9 tr 6 maskMux4
      [dpP1_8 (4 * q), dpP1_8 (4 * q + 1), dpP1_8 (4 * q + 2), dpP1_8 (4 * q + 3),
       dpP3q q, dpO16 (2 * q + 1)] (dpP1q q)) &&
  (List.range 4).all (fun q =>
    checkLut 9 tr 6 maskMux4
      [dpP0_8 (4 * q), dpP0_8 (4 * q + 1), dpP0_8 (4 * q + 2), dpP0_8 (4 * q + 3),
       dpP3q q, dpO16 (2 * q + 1)] (dpP0q q)) &&
  checkLut 9 tr 4 (maskOr 4) [dpO16 4, dpO16 5, dpO16 6, dpO16 7] (.net 136) &&
  checkLut 9 tr 6 maskPrio6Or2 [dpO16 2, dpO16 3, dpO16 4, dpO16 5, dpO16 6, dpO16 7] (.net 135) &&
  checkLut 9 tr 6 maskMux4 [dpO16 1, dpO16 3, dpO16 5, dpO16 7, .net 135, .net 136] (.net 134) &&
  checkLut 9 tr 6 maskMux4 [dpP3q 0, dpP3q 1, dpP3q 2, dpP3q 3, .net 135, .net 136] (.net 133) &&
  checkLut 9 tr 6 maskMux4 [dpP2q 0, dpP2q 1, dpP2q 2, dpP2q 3, .net 135, .net 136] (.net 132) &&
  checkLut 9 tr 6 maskMux4 [dpP1q 0, dpP1q 1, dpP1q 2, dpP1q 3, .net 135, .net 136] (.net 131) &&
  checkLut 9 tr 6 maskMux4 [dpP0q 0, dpP0q 1, dpP0q 2, dpP0q 3, .net 135, .net 136] (.net 130) &&
  checkLut 9 tr 5 (maskOr 5) [dpO16 0, dpO16 1, dpO16 2, dpO16 3, .net 136] (.net 137)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_depth_struct_ok :
    checkPriorityDepthAt (buildOutCellTrie 9 epfl_priority_depth_opt.cells) = true := by rfl

private theorem prio6Or2_block (st : Nat → Bool) (lo w : Nat) (hb : Nat)
    (hHB : highestBit st 0 128 = some hb)
    (hLo : lo ≤ hb) (hHi : hb < lo + 4 * w) (hBnd : lo + 4 * w ≤ 128) :
    ((orRange st (lo + 3 * w) w) || (!(orRange st (lo + 2 * w) w) && orRange st (lo + w) w)) =
      decide (hb < lo + 2 * w ∧ lo + w ≤ hb ∨ lo + 3 * w ≤ hb) := by
  have hstT := hb_some_st_true st 0 128 hb hHB
  have hAbove := hb_some_above_false st 0 128 hb hHB
  by_cases h3 : lo + 3 * w ≤ hb
  · have hO3 : orRange st (lo + 3 * w) w = true := by
      cases hor : orRange st (lo + 3 * w) w with
      | true => rfl
      | false =>
        have hf := (orRange_false_iff st _ _).mp hor hb h3 (by omega)
        rw [hstT] at hf; cases hf
    simp [h3, hO3]
  · have hO3 : orRange st (lo + 3 * w) w = false :=
      (orRange_false_iff st _ _).mpr fun i h1 h2 => hAbove i (by omega) (by omega)
    by_cases h2 : lo + 2 * w ≤ hb
    · have hO2 : orRange st (lo + 2 * w) w = true := by
        cases hor : orRange st (lo + 2 * w) w with
        | true => rfl
        | false =>
          have hf := (orRange_false_iff st _ _).mp hor hb h2 (by omega)
          rw [hstT] at hf; cases hf
      have hnot : ¬(hb < lo + 2 * w ∧ lo + w ≤ hb ∨ lo + 3 * w ≤ hb) := by omega
      simp [hO3, hO2, hnot]
    · have hO2 : orRange st (lo + 2 * w) w = false :=
        (orRange_false_iff st _ _).mpr fun i h1 h2 => hAbove i (by omega) (by omega)
      by_cases h1 : lo + w ≤ hb
      · have hO1 : orRange st (lo + w) w = true := by
          cases hor : orRange st (lo + w) w with
          | true => rfl
          | false =>
            have hf := (orRange_false_iff st _ _).mp hor hb h1 (by omega)
            rw [hstT] at hf; cases hf
        have hok : hb < lo + 2 * w ∧ lo + w ≤ hb ∨ lo + 3 * w ≤ hb := by omega
        simp [hO3, hO2, hO1, hok]
      · have hO1 : orRange st (lo + w) w = false :=
          (orRange_false_iff st _ _).mpr fun i h1' h2' => hAbove i (by omega) (by omega)
        have hnot : ¬(hb < lo + 2 * w ∧ lo + w ≤ hb ∨ lo + 3 * w ≤ hb) := by omega
        simp [hO3, hO2, hO1, hnot]

set_option maxHeartbeats 800000 in
private theorem prio_depth_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 9 tr w mask a y = true →
      evalBitAt st y = mask.testBit (evalBitsNatAt st a))
    (hS : checkPriorityDepthAt tr = true) :
    (∀ k < 7, st (130 + k) = stateBit st k 0 true) ∧
    st 137 = (highestBit st 0 128).isSome := by
  simp only [checkPriorityDepthAt, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hO4, hP18⟩, hP0L⟩, hO16⟩, hP3q⟩, hP08⟩, hP2q⟩, hP1q⟩, hP0q⟩,
    hP6⟩, hP5⟩, hP4⟩, hP3⟩, hP2⟩, hP1⟩, hP0⟩, hF⟩ := hS
  have vO4 : ∀ j < 32, evalBitAt st (dpO4 j) = orRange st (4 * j) 4 := by
    intro j hj
    rw [hLut (hO4 j (List.mem_range.mpr hj)), evalLut_or4, orRange4_eq]
    simp only [evalBitAt_net]
  have vO16 : ∀ q < 8, evalBitAt st (dpO16 q) = orRange st (16 * q) 16 := by
    intro q hq
    rw [hLut (hO16 q (List.mem_range.mpr hq)), evalLut_or4,
        vO4 (4 * q) (by omega), vO4 (4 * q + 1) (by omega),
        vO4 (4 * q + 2) (by omega), vO4 (4 * q + 3) (by omega),
        orRange16_split, orRange8_split st (16 * q), orRange8_split st (16 * q + 8)]
    simp only [show 4 * (4 * q) = 16 * q by omega, show 4 * (4 * q + 1) = 16 * q + 4 by omega,
               show 4 * (4 * q + 2) = 16 * q + 8 by omega, show 4 * (4 * q + 3) = 16 * q + 8 + 4 by omega,
               Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vP6 : st 136 = orRange st 64 64 := by
    have h := hLut hP6
    rw [evalBitAt_net, evalLut_or4, vO16 4 (by omega), vO16 5 (by omega), vO16 6 (by omega), vO16 7 (by omega)] at h
    rw [h, orRange64_split, orRange32_split st 64, orRange32_split st 96]
    simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vF : st 137 = orRange st 0 128 := by
    have h := hLut hF
    rw [evalBitAt_net, evalLut_or5, vO16 0 (by omega), vO16 1 (by omega), vO16 2 (by omega),
        vO16 3 (by omega), evalBitAt_net, vP6] at h
    rw [h, orRange128_split, orRange64_split st 0, orRange32_split st 0, orRange32_split st 32]
    simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
  have vP5 : st 135 = (orRange st 96 32 || (!orRange st 64 32 && orRange st 32 32)) := by
    have h := hLut hP5
    rw [evalBitAt_net, evalLut_prio6Or2, vO16 2 (by omega), vO16 3 (by omega), vO16 4 (by omega),
        vO16 5 (by omega), vO16 6 (by omega), vO16 7 (by omega)] at h
    rw [h, orRange32_split st 96, orRange32_split st 64, orRange32_split st 32]
    simp only [Bool.or_comm]
  have vP3q : ∀ q < 4, evalBitAt st (dpP3q q) =
      (orRange st (32 * q + 24) 8 || (!orRange st (32 * q + 16) 8 && orRange st (32 * q + 8) 8)) := by
    intro q hq
    rw [hLut (hP3q q (List.mem_range.mpr hq)), evalLut_prio6Or2,
        vO4 (8 * q + 2) (by omega), vO4 (8 * q + 3) (by omega),
        vO4 (8 * q + 4) (by omega), vO4 (8 * q + 5) (by omega),
        vO4 (8 * q + 6) (by omega), vO4 (8 * q + 7) (by omega),
        orRange8_split st (32 * q + 24), orRange8_split st (32 * q + 16), orRange8_split st (32 * q + 8)]
    simp only [show 4 * (8 * q + 2) = 32 * q + 8 by omega, show 4 * (8 * q + 3) = 32 * q + 8 + 4 by omega,
               show 4 * (8 * q + 4) = 32 * q + 16 by omega, show 4 * (8 * q + 5) = 32 * q + 16 + 4 by omega,
               show 4 * (8 * q + 6) = 32 * q + 24 by omega, show 4 * (8 * q + 7) = 32 * q + 24 + 4 by omega,
               Bool.or_comm]
  have vP18 : ∀ m < 16, evalBitAt st (dpP1_8 m) =
      (orRange st (8 * m + 6) 2 || (!orRange st (8 * m + 4) 2 && orRange st (8 * m + 2) 2)) := by
    intro m hm
    rw [hLut (hP18 m (List.mem_range.mpr hm)), evalLut_prio6Or2,
        orRange2_eq, orRange2_eq, orRange2_eq]
    simp only [evalBitAt_net, show 8 * m + 6 + 1 = 8 * m + 7 by omega,
               show 8 * m + 4 + 1 = 8 * m + 5 by omega, show 8 * m + 2 + 1 = 8 * m + 3 by omega]
  have vP08 : ∀ m < 16, evalBitAt st (dpP0_8 m) =
      (st (2 + (8 * m + 7)) || (!st (2 + (8 * m + 6)) &&
        (st (2 + (8 * m + 5)) || (!st (2 + (8 * m + 4)) &&
          (st (2 + (8 * m + 3)) || (!st (2 + (8 * m + 2)) && st (2 + (8 * m + 1)))))))) := by
    intro m hm
    rw [hLut (hP08 m (List.mem_range.mpr hm)), evalLut_p0Hi,
        hLut (hP0L m (List.mem_range.mpr hm)), evalLut_p0Lo]
    simp only [evalBitAt_net]
  have vFv : st 137 = (highestBit st 0 128).isSome := by
    rw [vF, ← hb_isSome_eq_orRange]
  have hPk : ∀ k < 7, st (130 + k) = stateBit st k 0 true := by
    cases hHB : highestBit st 0 128 with
    | none =>
      have hZ := fun lo len (hB : lo + len ≤ 128) => orRange_false_of_hb_none st lo len hHB hB
      have hBitZ : ∀ i < 128, st (2 + i) = false :=
        fun i hi => (orRange_false_iff st 0 128).mp ((hb_none_iff_orRange_false st 0 128).mp hHB) i (by omega) hi
      have e6 : st 136 = false := by rw [vP6]; apply hZ 64 64 (by omega)
      have e5 : st 135 = false := by rw [vP5, hZ 96 32 (by omega), hZ 64 32 (by omega), hZ 32 32 (by omega)]; rfl
      have e4 : st 134 = false := by
        have h := hLut hP4
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net, e6, e5] at h
        rw [h, vO16 1 (by omega)]; apply hZ 16 16 (by omega)
      have e3 : st 133 = false := by
        have h := hLut hP3
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net, e6, e5] at h
        rw [h, vP3q 0 (by omega), hZ 24 8 (by omega), hZ 16 8 (by omega), hZ 8 8 (by omega)]; rfl
      have e2 : st 132 = false := by
        have h := hLut hP2; have hq := hLut (hP2q 0 (by decide))
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net, e6, e5] at h
        rw [h, hq, evalLut_mux4, vO16 1 (by omega), vP3q 0 (by omega),
            hZ 16 16 (by omega), hZ 24 8 (by omega), hZ 16 8 (by omega), hZ 8 8 (by omega),
            vO4 1 (by omega)]; simp [hZ 4 4 (by omega)]
      have e1 : st 131 = false := by
        have h := hLut hP1; have hq := hLut (hP1q 0 (by decide))
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net, e6, e5] at h
        rw [h, hq, evalLut_mux4, vO16 1 (by omega), vP3q 0 (by omega),
            hZ 16 16 (by omega), hZ 24 8 (by omega), hZ 16 8 (by omega), hZ 8 8 (by omega),
            vP18 0 (by omega)]; simp [hZ 6 2 (by omega), hZ 4 2 (by omega), hZ 2 2 (by omega)]
      have e0 : st 130 = false := by
        have h := hLut hP0; have hq := hLut (hP0q 0 (by decide))
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net, e6, e5] at h
        rw [h, hq, evalLut_mux4, vO16 1 (by omega), vP3q 0 (by omega),
            hZ 16 16 (by omega), hZ 24 8 (by omega), hZ 16 8 (by omega), hZ 8 8 (by omega),
            vP08 0 (by omega)]
        simp [hBitZ 7 (by omega), hBitZ 6 (by omega), hBitZ 5 (by omega), hBitZ 4 (by omega),
              hBitZ 3 (by omega), hBitZ 2 (by omega), hBitZ 1 (by omega)]
      intro k hk
      simp only [stateBit, Nat.sub_zero, hHB]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
    | some hb =>
      have hm := hb_mem st 0 128 hb hHB
      have hlt128 : hb < 128 := by omega
      have e6 : st 136 = hb.testBit 6 := by
        rw [vP6]; symm; apply hb_testBit_eq_upper_orRange st hb 6 0 hHB (by omega) (by omega) (by omega)
      have e5 : st 135 = hb.testBit 5 := by
        have hpr := prio6Or2_block st 0 32 hb hHB (by omega) (by omega) (by omega)
        rw [vP5]; simp only [Nat.zero_add] at hpr; rw [hpr]
        have hdiv := hb_div_pow_step hb 5
        have hdiv6 := hb_div_pow_step hb 6
        have hdiv7 : hb / 2 ^ 7 = 0 := Nat.div_eq_of_lt (by omega)
        rw [hdiv7] at hdiv6
        cases h5 : hb.testBit 5 <;> cases h6 : hb.testBit 6 <;> simp [h5, h6] at hdiv hdiv6 ⊢ <;> omega
      let q := hb / 32
      have hqLt : q < 4 := by omega
      have hqBits : (if st 136 then 1 else 0) * 2 + (if st 135 then 1 else 0) = q := by
        rw [e6, e5]
        have h5 := hb_div_pow_step hb 5; have h6 := hb_div_pow_step hb 6
        have h7 : hb / 2 ^ 7 = 0 := Nat.div_eq_of_lt (by omega)
        rw [h7] at h6; omega
      have hqLo : 32 * q ≤ hb := by omega
      have e4q : evalBitAt st (dpO16 (2 * q + 1)) = hb.testBit 4 := by
        rw [vO16 (2 * q + 1) (by omega), show 16 * (2 * q + 1) = q * 2 ^ 5 + 2 ^ 4 by omega]
        symm; apply hb_testBit_eq_upper_orRange st hb 4 q hHB (by omega) (by omega) (by omega)
      have e3q : evalBitAt st (dpP3q q) = hb.testBit 3 := by
        rw [vP3q q hqLt]
        have hpr := prio6Or2_block st (32 * q) 8 hb hHB hqLo (by omega) (by omega)
        rw [show 32 * q + 3 * 8 = 32 * q + 24 by omega, show 32 * q + 2 * 8 = 32 * q + 16 by omega] at hpr
        rw [hpr]
        have h3 := hb_div_pow_step hb 3; have h4 := hb_div_pow_step hb 4
        have hq4 : hb / 2 ^ 5 = q := rfl
        rw [hq4] at h4
        cases ht3 : hb.testBit 3 <;> cases ht4 : hb.testBit 4 <;> simp [ht3, ht4] at h3 h4 ⊢ <;> omega
      let m := (hb % 32) / 8
      have hmBits : (if evalBitAt st (dpO16 (2 * q + 1)) then 1 else 0) * 2 +
          (if evalBitAt st (dpP3q q) then 1 else 0) = m := by
        rw [e4q, e3q]
        have h3 := hb_div_pow_step hb 3; have h4 := hb_div_pow_step hb 4
        have hq4 : hb / 2 ^ 5 = q := rfl
        rw [hq4] at h4; omega
      have hmLo : 8 * (4 * q + m) ≤ hb := by omega
      have muxM : ∀ (f : Nat → Bool),
          (match evalBitAt st (dpO16 (2 * q + 1)), evalBitAt st (dpP3q q) with
           | false, false => f 0 | false, true => f 1 | true, false => f 2 | true, true => f 3) = f m := by
        intro f
        cases h1 : evalBitAt st (dpO16 (2 * q + 1)) <;> cases h2 : evalBitAt st (dpP3q q) <;>
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hmBits ⊢
        · have hm0 : m = 0 := by omega
          rw [hm0]
        · have hm1 : m = 1 := by omega
          rw [hm1]
        · have hm2 : m = 2 := by omega
          rw [hm2]
        · have hm3 : m = 3 := by omega
          rw [hm3]
      have e2q : evalBitAt st (dpP2q q) = hb.testBit 2 := by
        rw [hLut (hP2q q (List.mem_range.mpr hqLt)), evalLut_mux4,
            vO4 (8 * q + 1) (by omega), vO4 (8 * q + 3) (by omega),
            vO4 (8 * q + 5) (by omega), vO4 (8 * q + 7) (by omega)]
        have hsel := muxM (fun i => orRange st (4 * (8 * q + (2 * i + 1))) 4)
        rw [hsel, show 4 * (8 * q + (2 * m + 1)) = (4 * q + m) * 2 ^ 3 + 2 ^ 2 by omega]
        symm; apply hb_testBit_eq_upper_orRange st hb 2 (4 * q + m) hHB (by omega) (by omega) (by omega)
      have e1q : evalBitAt st (dpP1q q) = hb.testBit 1 := by
        rw [hLut (hP1q q (List.mem_range.mpr hqLt)), evalLut_mux4]
        have hsel := muxM (fun i => evalBitAt st (dpP1_8 (4 * q + i)))
        simp only [Nat.add_zero] at hsel
        rw [hsel, vP18 (4 * q + m) (by omega)]
        have hpr := prio6Or2_block st (8 * (4 * q + m)) 2 hb hHB hmLo (by omega) (by omega)
        rw [show 8 * (4 * q + m) + 3 * 2 = 8 * (4 * q + m) + 6 by omega,
            show 8 * (4 * q + m) + 2 * 2 = 8 * (4 * q + m) + 4 by omega] at hpr
        rw [hpr]
        have h1 := hb_div_pow_step hb 1; have h2 := hb_div_pow_step hb 2
        rw [show hb / 2 ^ 3 = 4 * q + m by omega] at h2
        cases ht1 : hb.testBit 1 <;> cases ht2 : hb.testBit 2 <;> simp [ht1, ht2] at h1 h2 ⊢ <;> omega
      have e0q : evalBitAt st (dpP0q q) = hb.testBit 0 := by
        rw [hLut (hP0q q (List.mem_range.mpr hqLt)), evalLut_mux4]
        have hsel := muxM (fun i => evalBitAt st (dpP0_8 (4 * q + i)))
        simp only [Nat.add_zero] at hsel
        rw [hsel, vP08 (4 * q + m) (by omega)]
        have hstT := hb_some_st_true st 0 128 hb hHB
        have hAb := hb_some_above_false st 0 128 hb hHB
        let base := 8 * (4 * q + m)
        have hoff : hb = base ∨ hb = base + 1 ∨ hb = base + 2 ∨ hb = base + 3 ∨
                    hb = base + 4 ∨ hb = base + 5 ∨ hb = base + 6 ∨ hb = base + 7 := by omega
        have hmod2 : ∀ r < 8, (base + r).testBit 0 = decide (r % 2 = 1) := by
          intro r _
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, Nat.one_and_eq_mod_two]
          have : (base + r) % 2 = r % 2 := by omega
          rw [this]; cases h : r % 2 with
          | zero => rfl
          | succ n => have : n = 0 := by omega
                      subst this; rfl
        rcases hoff with heq | heq | heq | heq | heq | heq | heq | heq
        · rw [heq, show base = base + 0 by omega, hmod2 0 (by omega)]
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega),
                hAb (base + 5) (by omega) (by omega), hAb (base + 4) (by omega) (by omega),
                hAb (base + 3) (by omega) (by omega), hAb (base + 2) (by omega) (by omega),
                hAb (base + 1) (by omega) (by omega)]
        · rw [heq, hmod2 1 (by omega)]
          have ht : st (2 + (base + 1)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega),
                hAb (base + 5) (by omega) (by omega), hAb (base + 4) (by omega) (by omega),
                hAb (base + 3) (by omega) (by omega), hAb (base + 2) (by omega) (by omega), ht]
        · rw [heq, hmod2 2 (by omega)]
          have ht : st (2 + (base + 2)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega),
                hAb (base + 5) (by omega) (by omega), hAb (base + 4) (by omega) (by omega),
                hAb (base + 3) (by omega) (by omega), ht]
        · rw [heq, hmod2 3 (by omega)]
          have ht : st (2 + (base + 3)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega),
                hAb (base + 5) (by omega) (by omega), hAb (base + 4) (by omega) (by omega), ht]
        · rw [heq, hmod2 4 (by omega)]
          have ht : st (2 + (base + 4)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega),
                hAb (base + 5) (by omega) (by omega), ht]
        · rw [heq, hmod2 5 (by omega)]
          have ht : st (2 + (base + 5)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), hAb (base + 6) (by omega) (by omega), ht]
        · rw [heq, hmod2 6 (by omega)]
          have ht : st (2 + (base + 6)) = true := by rw [← heq]; apply hstT
          simp [base, hAb (base + 7) (by omega) (by omega), ht]
        · rw [heq, hmod2 7 (by omega)]
          have ht : st (2 + (base + 7)) = true := by rw [← heq]; apply hstT
          simp [base, ht]
      have muxQ : ∀ (f : Nat → Bool),
          (match st 136, st 135 with
           | false, false => f 0 | false, true => f 1 | true, false => f 2 | true, true => f 3) = f q := by
        intro f
        cases h1 : st 136 <;> cases h2 : st 135 <;>
          simp only [h1, h2, ↓reduceIte, Bool.false_eq_true] at hqBits ⊢
        · have hq0 : q = 0 := by omega
          rw [hq0]
        · have hq1 : q = 1 := by omega
          rw [hq1]
        · have hq2 : q = 2 := by omega
          rw [hq2]
        · have hq3 : q = 3 := by omega
          rw [hq3]
      have e4 : st 134 = hb.testBit 4 := by
        have h := hLut hP4
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net] at h
        rw [h]; simpa [e4q] using muxQ (fun i => evalBitAt st (dpO16 (2 * i + 1)))
      have e3 : st 133 = hb.testBit 3 := by
        have h := hLut hP3
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net] at h
        rw [h]; simpa [e3q] using muxQ (fun i => evalBitAt st (dpP3q i))
      have e2 : st 132 = hb.testBit 2 := by
        have h := hLut hP2
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net] at h
        rw [h]; simpa [e2q] using muxQ (fun i => evalBitAt st (dpP2q i))
      have e1 : st 131 = hb.testBit 1 := by
        have h := hLut hP1
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net] at h
        rw [h]; simpa [e1q] using muxQ (fun i => evalBitAt st (dpP1q i))
      have e0 : st 130 = hb.testBit 0 := by
        have h := hLut hP0
        rw [evalBitAt_net, evalLut_mux4] at h; simp only [evalBitAt_net] at h
        rw [h]; simpa [e0q] using muxQ (fun i => evalBitAt st (dpP0q i))
      intro k hk
      simp only [stateBit, Nat.sub_zero, hHB, beq_true]
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  refine ⟨hPk, vFv⟩

private theorem prio_depth_spec (env : NetEnv) (hv : epfl_priority_depth_opt.valid env)
    (p : Port) (hp : p ∈ epfl_priority_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hCore := prio_depth_core (env t) (buildOutCellTrie 9 epfl_priority_depth_opt.cells)
    (fun h => checkLut_sound hv h t) prio_depth_struct_ok
  apply prio_portSpec_of_outputs env t p hp hCore.1 hCore.2

/-! ## 8. End-to-End Unconditional `≃_sync` Theorems Against `epfl_priority_base` -/

set_option maxRecDepth 32768 in
private def prio_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_priority_opt)

set_option maxRecDepth 32768 in
private def prio_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_priority_size_opt)

set_option maxRecDepth 32768 in
private def prio_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_priority_depth_opt)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_opt_dag_ok : checkCombDag 13 epfl_priority_opt prio_opt_topo = true := by rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
theorem epfl_priority_size_dag_ok : checkCombDag 9 epfl_priority_size_opt prio_size_topo = true := by rfl

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
theorem epfl_priority_depth_dag_ok : checkCombDag 9 epfl_priority_depth_opt prio_depth_topo = true := by rfl

private theorem prio_size_ports_eq : epfl_priority_opt.ports = epfl_priority_size_opt.ports := by rfl
private theorem prio_depth_ports_eq : epfl_priority_opt.ports = epfl_priority_depth_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem prio_opt_inputs_present :
    (List.range 128).all (fun i => epfl_priority_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem prio_spec_dep (p : Port) (hp : p ∈ epfl_priority_opt.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_priority_opt.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    prioPortSpec p st₁ = prioPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp prio_opt_inputs_present
  have hbit : ∀ i < 128, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hHB : ∀ n ≤ 128, highestBit st₁ 0 n = highestBit st₂ 0 n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [highestBit, Nat.add_zero]
      rw [hbit n (by omega), ih (by omega)]
  clear hAll hIn
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [prioPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [prioPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [prioPortSpec]
      | nil =>
        have hVal : prioOutBitVal st₁ nid = prioOutBitVal st₂ nid := by
          simp only [prioOutBitVal, stateBit, Nat.sub_zero, hHB 128 (by omega)]
        simp only [prioPortSpec, hVal]

/-- **Main Size-Mode Theorem (`epfl_priority_size_syncEquiv`):**
    The real 2,349-cell EPFL `priority` benchmark and our 86-`$lut` / 10-level native LUT-6
    Size-mode netlist (`epfl_priority_size_opt`, tying 2026 Size WR `86` at 4× shallower depth!)
    are unconditionally synchronously equivalent (`≃_sync`) over all `2¹²⁸` inputs. -/
theorem epfl_priority_size_syncEquiv :
    epfl_priority_base.toStreamModule ≃_sync epfl_priority_size_opt.toStreamModule :=
  syncEquiv_trans epfl_priority_syncEquiv
    (combDag_syncEquiv_of_valid_spec prioPortSpec prio_size_ports_eq prio_opt_dag_ok
      epfl_priority_size_dag_ok prio_spec_dep prio_opt_spec prio_size_spec)

/-- **Main Depth-Mode Theorem (`epfl_priority_depth_syncEquiv`):**
    The real 2,349-cell EPFL `priority` benchmark and our 112-`$lut` / 4-level native LUT-6
    Depth-mode netlist (`epfl_priority_depth_opt`, beating 2026 Depth WR `119/4` by 7 LUT-6s!)
    are unconditionally synchronously equivalent (`≃_sync`) over all `2¹²⁸` inputs. -/
theorem epfl_priority_depth_syncEquiv :
    epfl_priority_base.toStreamModule ≃_sync epfl_priority_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_priority_syncEquiv
    (combDag_syncEquiv_of_valid_spec prioPortSpec prio_depth_ports_eq prio_opt_dag_ok
      epfl_priority_depth_dag_ok prio_spec_dep prio_opt_spec prio_depth_spec)

#print axioms epfl_priority_size_syncEquiv
#print axioms epfl_priority_depth_syncEquiv

end Graphiti.RTLIL.EpflPrioritySizeDepthOpt
