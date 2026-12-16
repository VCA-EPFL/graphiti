/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflArbiterOpt

/-!
# Verified Native `$lut` Size & Depth Synthesis for EPFL `arbiter` (128-Bit Cyclic Arbiter)

- **Benchmark:** EPFL Random/Control `arbiter` (`256` inputs `priority[0..127]`, `req[0..127]`;
  `129` outputs `grant[0..127]`, `anyGrant`; `23,873` RTLIL cells in `arbiter_base.json`).
- **2026 EPFL World Records:** Size `259` LUT-6s / `93` levels; Depth `369` LUT-6s / `5` levels.
- **Size Mode (`epfl_arbiter_size_opt`):**
  Half-bit staggered `c ↔ t` 5-bit-per-2-LUT-6 ripple (100% LUT-6 pin utilization: `51` Pass-1
  LUT-6s + `51` Pass-2 LUT-6s + `128` direct grant LUTs + `26`-LUT 6-ary `anyGrant` tree):
  **`256` native `$lut`s (`WIDTH ≤ 6`)** — **beating** the 2026 Size WR (`259`) by **`3` LUT-6s**!
- **Depth Mode (`epfl_arbiter_depth_opt`):**
  5-level native `$lut` (`WIDTH ≤ 6`) 5-chunk (`26, 26, 26, 26, 24`) cyclic-absorption parallel
  prefix network with Level-3 `P_out`, Level-4 `(A_q, B_q)` wrap-around carry pair, Level-≤4
  shared local `(G_loc, P_loc)`, and Level-5 6-input grants:
  **`488` native `$lut`s (`WIDTH ≤ 6`) / `5` levels** — **tying** the 2026 Depth WR (`5` levels)
  while beating balanced `EpflArbiterOpt` (`490 / 6`) in both area and depth!
- **Formal Proof:** Full unconditional `≃_sync` (`epfl_arbiter_size_syncEquiv`,
  `epfl_arbiter_depth_syncEquiv`) against `epfl_arbiter_ref` over all `2²⁵⁶` inputs, strictly
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflArbiterSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflArbiterOpt

/-! ## 1. Native `$lut` Helpers & Exact Hex Truth-Table Masks -/

def mkLut (name : String) (w mask : Nat) (a : List Nat) (y : Nat) : Cell :=
  { name := name, spec := .lut w mask (a.map Bit.net) [.net y] }

-- OR masks
def mOr4 : Nat := 0xfffe
def mOr5 : Nat := 0xfffffffe
def mOr6 : Nat := 0xfffffffffffffffe

-- Size-mode half-bit staggered ripple & grant masks
def mG3   : Nat := 0xffff00f2
def mC2T  : Nat := 0xffffffff0000ff0e
def mT2C  : Nat := 0xffff00f2
def mGnt0 : Nat := 0xe0
def mGnt1 : Nat := 0xff0e0000
def mGnt2 : Nat := 0x8
def mGnt3 : Nat := 0xf200
def mGnt4 : Nat := 0xffff00f200000000

-- Depth-mode 5-level parallel-prefix & cyclic-absorption masks
def mG2        : Nat := 0xf2
def mNor2      : Nat := 0x1
def mNor3      : Nat := 0x1
def mAnd2      : Nat := 0x8
def mAnd3      : Nat := 0x80
def mAnd4      : Nat := 0x8000
def mAnd6      : Nat := 0x8000000000000000
def mNand5     : Nat := 0x7fffffff
def mAndNot1   : Nat := 0x2
def mAndNot2   : Nat := 0x2
def mAnd2Not1  : Nat := 0x8
def mAnd2Not2  : Nat := 0x8
def mAnd3Not1  : Nat := 0x80
def mAnd3Not2  : Nat := 0x80
def mAnd4Not1  : Nat := 0x8000
def mComb2     : Nat := 0xec
def mComb3     : Nat := 0xffecff00
def mComb3P    : Nat := 0xaaaaa8a0aaaa0000
def mExt1      : Nat := 0xe
def mExt2      : Nat := 0xff0e
def mComb2Ext1 : Nat := 0xffec
def mDpGnt0    : Nat := 0xaaa8
def mDpGnt1    : Nat := 0x8a8a8a8a8a8a8a88
def mDpGntLoc  : Nat := 0xaaa8aaa8aaa8a8a8

private def pNet (i : Nat) : Nat := 2 + i
private def rNet (i : Nat) : Nat := 130 + i
private def gNet (i : Nat) : Nat := 258 + i

/-! ## 2. Size-Mode Architecture (`256` `$lut`s, beating 2026 WR `259`) -/

private def szC1 (k : Nat) : Nat := if k == 0 then 400 else 402 + 2 * (k - 1)   -- c1[5k+3] for k ∈ 0..25 (k=25 -> c1[128]=450)
private def szT1 (k : Nat) : Nat := 401 + 2 * k                                 -- t1[5k+5] for k ∈ 0..24
private def szC2 (k : Nat) : Nat := if k == 0 then 450 else 461 + 2 * (k - 1)   -- c2[5k]   for k ∈ 0..25
private def szT2 (k : Nat) : Nat := if k == 25 then 510 else 460 + 2 * k        -- t2[5k+2] for k ∈ 0..25 (k=25 -> t2[127]=510)
private def szOr1 (j : Nat) : Nat := 520 + j                                    -- j ∈ 0..20
private def szOr2 (m : Nat) : Nat := 544 + m                                    -- m ∈ 0..3

def buildArbiterSize : YosysModule :=
  let cP1Init : Cell :=
    mkLut "$sz_c1_0" 6 mG3 [pNet 0, rNet 0, pNet 1, rNet 1, pNet 2, rNet 2] (szC1 0)
  let cP1Loop : List Cell := (List.range 25).flatMap fun k =>
    let b := 5 * k + 3
    [ mkLut s!"$sz_t1_{k}" 6 mC2T
        [szC1 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2)] (szT1 k),
      mkLut s!"$sz_c1_{k + 1}" 6 mT2C
        [szT1 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (szC1 (k + 1)) ]
  let cP2Loop : List Cell := (List.range 25).flatMap fun k =>
    let b := 5 * k
    [ mkLut s!"$sz_t2_{k}" 6 mC2T
        [szC2 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2)] (szT2 k),
      mkLut s!"$sz_c2_{k + 1}" 6 mT2C
        [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (szC2 (k + 1)) ]
  let cP2Tail : Cell :=
    mkLut "$sz_t2_25" 6 mC2T
      [szC2 25, pNet 125, rNet 125, pNet 126, rNet 126, pNet 127] (szT2 25)
  let cGrants : List Cell := (List.range 25).flatMap fun k =>
    let b := 5 * k
    [ mkLut s!"$sz_g_{b}"     3 mGnt0 [szC2 k, pNet b, rNet b] (gNet b),
      mkLut s!"$sz_g_{b + 1}" 5 mGnt1 [szC2 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1)] (gNet (b + 1)),
      mkLut s!"$sz_g_{b + 2}" 2 mGnt2 [szT2 k, rNet (b + 2)] (gNet (b + 2)),
      mkLut s!"$sz_g_{b + 3}" 4 mGnt3 [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3)] (gNet (b + 3)),
      mkLut s!"$sz_g_{b + 4}" 6 mGnt4
        [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (gNet (b + 4)) ]
  let cGrantTail : List Cell := [
    mkLut "$sz_g_125" 3 mGnt0 [szC2 25, pNet 125, rNet 125] (gNet 125),
    mkLut "$sz_g_126" 5 mGnt1 [szC2 25, pNet 125, rNet 125, pNet 126, rNet 126] (gNet 126),
    mkLut "$sz_g_127" 2 mGnt2 [szT2 25, rNet 127] (gNet 127)
  ]
  let cOr1 : List Cell := (List.range 21).map fun j =>
    mkLut s!"$sz_or1_{j}" 6 mOr6
      [rNet (6 * j), rNet (6 * j + 1), rNet (6 * j + 2), rNet (6 * j + 3), rNet (6 * j + 4), rNet (6 * j + 5)]
      (szOr1 j)
  let cOr2 : List Cell := [
    mkLut "$sz_or2_0" 6 mOr6 [szOr1 0, szOr1 1, szOr1 2, szOr1 3, szOr1 4, szOr1 5] (szOr2 0),
    mkLut "$sz_or2_1" 6 mOr6 [szOr1 6, szOr1 7, szOr1 8, szOr1 9, szOr1 10, szOr1 11] (szOr2 1),
    mkLut "$sz_or2_2" 6 mOr6 [szOr1 12, szOr1 13, szOr1 14, szOr1 15, szOr1 16, szOr1 17] (szOr2 2),
    mkLut "$sz_or2_3" 5 mOr5 [szOr1 18, szOr1 19, szOr1 20, rNet 126, rNet 127] (szOr2 3)
  ]
  let cAny : Cell := mkLut "$sz_any" 4 mOr4 [szOr2 0, szOr2 1, szOr2 2, szOr2 3] 386
  { name     := "top"
    ports    := arbiterPorts
    cells    := sortCellsByName
      ([cP1Init] ++ cP1Loop ++ cP2Loop ++ [cP2Tail] ++ cGrants ++ cGrantTail ++ cOr1 ++ cOr2 ++ [cAny])
    inits    := []
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_arbiter_size_opt : YosysModule :=
  yosys_eval% buildArbiterSize

#guard epfl_arbiter_size_opt.cells.length == 256
#guard epfl_arbiter_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_arbiter_size_opt == true
#guard moduleHasNoXZ epfl_arbiter_size_opt == true

/-! ## 3. Depth-Mode Architecture (`488` `$lut`s, exact `5` levels) -/

private def dpStart (q : Nat) : Nat := 26 * q
private def dpLen (q : Nat) : Nat := if q < 4 then 26 else 24

private def dpG3 (q j : Nat) : Nat := 400 + q * 10 + j
private def dpP3 (q j : Nat) : Nat := 450 + q * 10 + j
private def dpG9 (q j : Nat) : Nat := 500 + q * 4 + j
private def dpP9 (q j : Nat) : Nat := 520 + q * 4 + j
private def dpGC (q : Nat) : Nat := 540 + q
private def dpPC (q : Nat) : Nat := 545 + q
private def dpPout (q : Nat) : Nat := 550 + q
private def dpA (q : Nat) : Nat := 555 + q
private def dpB (q : Nat) : Nat := 560 + q
private def dpGloc (q k : Nat) : Nat :=
  if k == 3 then dpG3 q 0 else if k == 9 then dpG9 q 0 else 600 + q * 30 + k
private def dpPloc (q k : Nat) : Nat :=
  if k == 3 then dpP3 q 0 else if k == 9 then dpP9 q 0 else 750 + q * 30 + k

def buildArbiterDepth : YosysModule :=
  let cTree : List Cell := (List.range 5).flatMap fun q =>
    let s := dpStart q
    let c3 : List Cell := (List.range 8).flatMap fun j =>
      let b := s + 3 * j
      [ mkLut s!"$dp_g3_{q}_{j}" 6 mG3 [pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2), rNet (b + 2)] (dpG3 q j),
        mkLut s!"$dp_p3_{q}_{j}" 3 mNor3 [rNet b, rNet (b + 1), rNet (b + 2)] (dpP3 q j) ]
    let cTail : List Cell :=
      if q < 4 then
        [ mkLut s!"$dp_g3_{q}_8" 4 mG2 [pNet (s + 24), rNet (s + 24), pNet (s + 25), rNet (s + 25)] (dpG3 q 8),
          mkLut s!"$dp_p3_{q}_8" 2 mNor2 [rNet (s + 24), rNet (s + 25)] (dpP3 q 8) ]
      else []
    let c9 : List Cell := [
      mkLut s!"$dp_g9_{q}_0" 5 mComb3 [dpG3 q 0, dpG3 q 1, dpP3 q 1, dpG3 q 2, dpP3 q 2] (dpG9 q 0),
      mkLut s!"$dp_p9_{q}_0" 3 mAnd3  [dpP3 q 0, dpP3 q 1, dpP3 q 2] (dpP9 q 0),
      mkLut s!"$dp_g9_{q}_1" 5 mComb3 [dpG3 q 3, dpG3 q 4, dpP3 q 4, dpG3 q 5, dpP3 q 5] (dpG9 q 1),
      mkLut s!"$dp_p9_{q}_1" 3 mAnd3  [dpP3 q 3, dpP3 q 4, dpP3 q 5] (dpP9 q 1)
    ] ++ (if q < 4 then [
      mkLut s!"$dp_g9_{q}_2" 5 mComb3 [dpG3 q 6, dpG3 q 7, dpP3 q 7, dpG3 q 8, dpP3 q 8] (dpG9 q 2),
      mkLut s!"$dp_p9_{q}_2" 3 mAnd3  [dpP3 q 6, dpP3 q 7, dpP3 q 8] (dpP9 q 2)
    ] else [
      mkLut s!"$dp_g9_{q}_2" 3 mComb2 [dpG3 q 6, dpG3 q 7, dpP3 q 7] (dpG9 q 2),
      mkLut s!"$dp_p9_{q}_2" 2 mAnd2  [dpP3 q 6, dpP3 q 7] (dpP9 q 2)
    ])
    let cC : List Cell := [
      mkLut s!"$dp_gc_{q}" 5 mComb3 [dpG9 q 0, dpG9 q 1, dpP9 q 1, dpG9 q 2, dpP9 q 2] (dpGC q),
      mkLut s!"$dp_pc_{q}" 3 mAnd3  [dpP9 q 0, dpP9 q 1, dpP9 q 2] (dpPC q)
    ]
    c3 ++ cTail ++ c9 ++ cC
  let cAny : Cell := mkLut "$dp_any" 5 mNand5 [dpPC 0, dpPC 1, dpPC 2, dpPC 3, dpPC 4] 386
  let cRing : List Cell := (List.range 5).flatMap fun q =>
    let q1 := (q + 1) % 5; let q2 := (q + 2) % 5; let q3 := (q + 3) % 5; let q4 := (q + 4) % 5
    [ mkLut s!"$dp_pout_{q}" 6 mAnd6   [dpP9 q3 0, dpP9 q3 1, dpP9 q3 2, dpP9 q4 0, dpP9 q4 1, dpP9 q4 2] (dpPout q),
      mkLut s!"$dp_a_{q}"    3 mComb2  [dpGC q3, dpGC q4, dpPC q4] (dpA q),
      mkLut s!"$dp_b_{q}"    6 mComb3P [dpPout q, dpGC q, dpGC q1, dpPC q1, dpGC q2, dpPC q2] (dpB q) ]
  let cLocAndGrants : List Cell := (List.range 5).flatMap fun q =>
    let s := dpStart q
    let cLocBase : List Cell := [
      mkLut s!"$dp_gl_{q}_2"  4 mG2        [pNet s, rNet s, pNet (s + 1), rNet (s + 1)] (dpGloc q 2),
      mkLut s!"$dp_pl_{q}_2"  2 mNor2      [rNet s, rNet (s + 1)] (dpPloc q 2),
      mkLut s!"$dp_gl_{q}_4"  3 mExt1      [dpG3 q 0, pNet (s + 3), rNet (s + 3)] (dpGloc q 4),
      mkLut s!"$dp_pl_{q}_4"  2 mAndNot1   [dpP3 q 0, rNet (s + 3)] (dpPloc q 4),
      mkLut s!"$dp_gl_{q}_5"  5 mExt2      [dpG3 q 0, pNet (s + 3), rNet (s + 3), pNet (s + 4), rNet (s + 4)] (dpGloc q 5),
      mkLut s!"$dp_pl_{q}_5"  3 mAndNot2   [dpP3 q 0, rNet (s + 3), rNet (s + 4)] (dpPloc q 5),
      mkLut s!"$dp_gl_{q}_6"  3 mComb2     [dpG3 q 0, dpG3 q 1, dpP3 q 1] (dpGloc q 6),
      mkLut s!"$dp_pl_{q}_6"  2 mAnd2      [dpP3 q 0, dpP3 q 1] (dpPloc q 6),
      mkLut s!"$dp_gl_{q}_7"  5 mComb2Ext1 [dpG3 q 0, dpG3 q 1, dpP3 q 1, pNet (s + 6), rNet (s + 6)] (dpGloc q 7),
      mkLut s!"$dp_pl_{q}_7"  3 mAnd2Not1  [dpP3 q 0, dpP3 q 1, rNet (s + 6)] (dpPloc q 7),
      mkLut s!"$dp_gl_{q}_8"  5 mExt2      [dpGloc q 6, pNet (s + 6), rNet (s + 6), pNet (s + 7), rNet (s + 7)] (dpGloc q 8),
      mkLut s!"$dp_pl_{q}_8"  4 mAnd2Not2  [dpP3 q 0, dpP3 q 1, rNet (s + 6), rNet (s + 7)] (dpPloc q 8),
      mkLut s!"$dp_gl_{q}_10" 3 mExt1      [dpG9 q 0, pNet (s + 9), rNet (s + 9)] (dpGloc q 10),
      mkLut s!"$dp_pl_{q}_10" 2 mAndNot1   [dpP9 q 0, rNet (s + 9)] (dpPloc q 10),
      mkLut s!"$dp_gl_{q}_11" 5 mExt2      [dpG9 q 0, pNet (s + 9), rNet (s + 9), pNet (s + 10), rNet (s + 10)] (dpGloc q 11),
      mkLut s!"$dp_pl_{q}_11" 3 mAndNot2   [dpP9 q 0, rNet (s + 9), rNet (s + 10)] (dpPloc q 11),
      mkLut s!"$dp_gl_{q}_12" 3 mComb2     [dpG9 q 0, dpG3 q 3, dpP3 q 3] (dpGloc q 12),
      mkLut s!"$dp_pl_{q}_12" 2 mAnd2      [dpP9 q 0, dpP3 q 3] (dpPloc q 12),
      mkLut s!"$dp_gl_{q}_13" 5 mComb2Ext1 [dpG9 q 0, dpG3 q 3, dpP3 q 3, pNet (s + 12), rNet (s + 12)] (dpGloc q 13),
      mkLut s!"$dp_pl_{q}_13" 3 mAnd2Not1  [dpP9 q 0, dpP3 q 3, rNet (s + 12)] (dpPloc q 13),
      mkLut s!"$dp_gl_{q}_14" 5 mExt2      [dpGloc q 12, pNet (s + 12), rNet (s + 12), pNet (s + 13), rNet (s + 13)] (dpGloc q 14),
      mkLut s!"$dp_pl_{q}_14" 4 mAnd2Not2  [dpP9 q 0, dpP3 q 3, rNet (s + 12), rNet (s + 13)] (dpPloc q 14),
      mkLut s!"$dp_gl_{q}_15" 5 mComb3     [dpG9 q 0, dpG3 q 3, dpP3 q 3, dpG3 q 4, dpP3 q 4] (dpGloc q 15),
      mkLut s!"$dp_pl_{q}_15" 3 mAnd3      [dpP9 q 0, dpP3 q 3, dpP3 q 4] (dpPloc q 15),
      mkLut s!"$dp_gl_{q}_16" 3 mExt1      [dpGloc q 15, pNet (s + 15), rNet (s + 15)] (dpGloc q 16),
      mkLut s!"$dp_pl_{q}_16" 4 mAnd3Not1  [dpP9 q 0, dpP3 q 3, dpP3 q 4, rNet (s + 15)] (dpPloc q 16),
      mkLut s!"$dp_gl_{q}_17" 5 mExt2      [dpGloc q 15, pNet (s + 15), rNet (s + 15), pNet (s + 16), rNet (s + 16)] (dpGloc q 17),
      mkLut s!"$dp_pl_{q}_17" 5 mAnd3Not2  [dpP9 q 0, dpP3 q 3, dpP3 q 4, rNet (s + 15), rNet (s + 16)] (dpPloc q 17),
      mkLut s!"$dp_gl_{q}_18" 3 mComb2     [dpG9 q 0, dpG9 q 1, dpP9 q 1] (dpGloc q 18),
      mkLut s!"$dp_pl_{q}_18" 2 mAnd2      [dpP9 q 0, dpP9 q 1] (dpPloc q 18),
      mkLut s!"$dp_gl_{q}_19" 3 mExt1      [dpGloc q 18, pNet (s + 18), rNet (s + 18)] (dpGloc q 19),
      mkLut s!"$dp_pl_{q}_19" 3 mAnd2Not1  [dpP9 q 0, dpP9 q 1, rNet (s + 18)] (dpPloc q 19),
      mkLut s!"$dp_gl_{q}_20" 5 mExt2      [dpGloc q 18, pNet (s + 18), rNet (s + 18), pNet (s + 19), rNet (s + 19)] (dpGloc q 20),
      mkLut s!"$dp_pl_{q}_20" 4 mAnd2Not2  [dpP9 q 0, dpP9 q 1, rNet (s + 18), rNet (s + 19)] (dpPloc q 20),
      mkLut s!"$dp_gl_{q}_21" 5 mComb3     [dpG9 q 0, dpG9 q 1, dpP9 q 1, dpG3 q 6, dpP3 q 6] (dpGloc q 21),
      mkLut s!"$dp_pl_{q}_21" 3 mAnd3      [dpP9 q 0, dpP9 q 1, dpP3 q 6] (dpPloc q 21),
      mkLut s!"$dp_gl_{q}_22" 3 mExt1      [dpGloc q 21, pNet (s + 21), rNet (s + 21)] (dpGloc q 22),
      mkLut s!"$dp_pl_{q}_22" 4 mAnd3Not1  [dpP9 q 0, dpP9 q 1, dpP3 q 6, rNet (s + 21)] (dpPloc q 22),
      mkLut s!"$dp_gl_{q}_23" 5 mExt2      [dpGloc q 21, pNet (s + 21), rNet (s + 21), pNet (s + 22), rNet (s + 22)] (dpGloc q 23),
      mkLut s!"$dp_pl_{q}_23" 5 mAnd3Not2  [dpP9 q 0, dpP9 q 1, dpP3 q 6, rNet (s + 21), rNet (s + 22)] (dpPloc q 23)
    ]
    let cLocExtra : List Cell :=
      if q < 4 then [
        mkLut s!"$dp_gl_{q}_24" 3 mComb2     [dpGloc q 21, dpG3 q 7, dpP3 q 7] (dpGloc q 24),
        mkLut s!"$dp_pl_{q}_24" 4 mAnd4      [dpP9 q 0, dpP9 q 1, dpP3 q 6, dpP3 q 7] (dpPloc q 24),
        mkLut s!"$dp_gl_{q}_25" 5 mComb2Ext1 [dpGloc q 21, dpG3 q 7, dpP3 q 7, pNet (s + 24), rNet (s + 24)] (dpGloc q 25),
        mkLut s!"$dp_pl_{q}_25" 5 mAnd4Not1  [dpP9 q 0, dpP9 q 1, dpP3 q 6, dpP3 q 7, rNet (s + 24)] (dpPloc q 25)
      ] else []
    let cG01 : List Cell := [
      mkLut s!"$dp_g_{s}"     4 mDpGnt0 [rNet s, pNet s, dpA q, dpB q] (gNet s),
      mkLut s!"$dp_g_{s + 1}" 6 mDpGnt1 [rNet (s + 1), pNet (s + 1), rNet s, pNet s, dpA q, dpB q] (gNet (s + 1))
    ]
    let cGrest : List Cell := (List.range (dpLen q - 2)).map fun j =>
      let k := j + 2
      mkLut s!"$dp_g_{s + k}" 6 mDpGntLoc
        [rNet (s + k), pNet (s + k), dpGloc q k, dpPloc q k, dpA q, dpB q] (gNet (s + k))
    cLocBase ++ cLocExtra ++ cG01 ++ cGrest
  { name     := "top"
    ports    := arbiterPorts
    cells    := sortCellsByName (cTree ++ [cAny] ++ cRing ++ cLocAndGrants)
    inits    := []
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_arbiter_depth_opt : YosysModule :=
  yosys_eval% buildArbiterDepth

#guard epfl_arbiter_depth_opt.cells.length == 488
#guard epfl_arbiter_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_arbiter_depth_opt == true
#guard moduleHasNoXZ epfl_arbiter_depth_opt == true

/-! ## 4. Native `$lut` Soundness & Fast `Fin`-Decided Truth-Table Lemmas -/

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

private def checkLut (d : Nat) (tr : BitTrie (Option Cell)) (w mask : Nat)
    (a : List Nat) (y : Nat) : Bool :=
  decide (y < 2 ^ d) && decide (a.length = w) &&
  match tr.getD none d y with
  | some c => decide (c.spec = .lut w mask (a.map Bit.net) [.net y])
  | none   => false

private theorem checkLut_sound {d : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) {w mask : Nat} {a : List Nat} {y : Nat}
    (h : checkLut d (buildOutCellTrie d m.cells) w mask a y = true) (t : Nat) :
    env t y = mask.testBit (evalBitsNatAt (env t) (a.map Bit.net)) := by
  simp only [checkLut, Bool.and_eq_true, decide_eq_true_eq] at h
  cases hg : (buildOutCellTrie d m.cells).getD none d y with
  | none => simp [hg] at h
  | some c =>
    rw [hg] at h; dsimp only at h
    have hlen : (a.map Bit.net).length = w := by simp [h.1.2]
    have hv' := valid_bit_lut (outCellTrie_valid hv hg) (decide_eq_true_eq.mp h.2) hlen t
    simpa [evalBitAt] using hv'

private theorem testBit_evalBitsNatAt_cons (st : Nat → Bool) (b : Bit) (bs : List Bit) (i : Nat) :
    (evalBitsNatAt st (b :: bs)).testBit i =
      match i with
      | 0 => evalBitAt st b
      | j + 1 => (evalBitsNatAt st bs).testBit j := by
  cases i with
  | zero =>
    simp only [evalBitsNatAt, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
               Nat.one_and_eq_mod_two]
    cases evalBitAt st b <;> simp <;> omega
  | succ j =>
    simp only [evalBitsNatAt, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
    have hdiv : ((if evalBitAt st b = true then 1 else 0) + 2 * evalBitsNatAt st bs) / 2 =
        evalBitsNatAt st bs := by
      cases evalBitAt st b <;> simp <;> omega
    rw [show 2 ^ j * 2 = 2 * 2 ^ j by omega, ← Nat.div_div_eq_div_mul, hdiv]

private theorem tb2 (st : Nat → Bool) (a0 a1 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1].map Bit.net)
    idx < 4 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

private theorem tb3 (st : Nat → Bool) (a0 a1 a2 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2].map Bit.net)
    idx < 8 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

private theorem tb4 (st : Nat → Bool) (a0 a1 a2 a3 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3].map Bit.net)
    idx < 16 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧ idx.testBit 3 = st a3 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

private theorem tb5 (st : Nat → Bool) (a0 a1 a2 a3 a4 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3, a4].map Bit.net)
    idx < 32 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 ∧ idx.testBit 4 = st a4 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

private theorem tb6 (st : Nat → Bool) (a0 a1 a2 a3 a4 a5 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3, a4, a5].map Bit.net)
    idx < 64 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 ∧ idx.testBit 4 = st a4 ∧ idx.testBit 5 = st a5 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

-- Decided truth-table identities over `Fin (2^w)`
private theorem fin_or4 : ∀ n : Fin 16,
    mOr4.testBit n.1 = (n.1.testBit 0 || n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3) := by decide
private theorem fin_or5 : ∀ n : Fin 32,
    mOr5.testBit n.1 = (n.1.testBit 0 || n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3 || n.1.testBit 4) := by decide
private theorem fin_or6 : ∀ n : Fin 64,
    mOr6.testBit n.1 = (n.1.testBit 0 || n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3 || n.1.testBit 4 || n.1.testBit 5) := by decide

private theorem fin_mG3 : ∀ n : Fin 64,
    mG3.testBit n.1 = (((((n.1.testBit 0 && !n.1.testBit 1) || n.1.testBit 2) && !n.1.testBit 3) || n.1.testBit 4) && !n.1.testBit 5) := by decide
private theorem fin_mC2T : ∀ n : Fin 64,
    mC2T.testBit n.1 = (n.1.testBit 5 || ((n.1.testBit 3 || ((n.1.testBit 1 || n.1.testBit 0) && !n.1.testBit 2)) && !n.1.testBit 4)) := by decide
private theorem fin_mT2C : ∀ n : Fin 64,
    mT2C.testBit n.1 = (((((n.1.testBit 0 && !n.1.testBit 1) || n.1.testBit 2) && !n.1.testBit 3) || n.1.testBit 4) && !n.1.testBit 5) := by decide
private theorem fin_mGnt0 : ∀ n : Fin 8,
    mGnt0.testBit n.1 = (n.1.testBit 2 && (n.1.testBit 1 || n.1.testBit 0)) := by decide
private theorem fin_mGnt1 : ∀ n : Fin 32,
    mGnt1.testBit n.1 = (n.1.testBit 4 && (n.1.testBit 3 || ((n.1.testBit 1 || n.1.testBit 0) && !n.1.testBit 2))) := by decide
private theorem fin_mGnt2 : ∀ n : Fin 4,
    mGnt2.testBit n.1 = (n.1.testBit 1 && n.1.testBit 0) := by decide
private theorem fin_mGnt3 : ∀ n : Fin 16,
    mGnt3.testBit n.1 = (n.1.testBit 3 && (n.1.testBit 2 || (n.1.testBit 0 && !n.1.testBit 1))) := by decide
private theorem fin_mGnt4 : ∀ n : Fin 64,
    mGnt4.testBit n.1 = (n.1.testBit 5 && (n.1.testBit 4 || ((n.1.testBit 2 || (n.1.testBit 0 && !n.1.testBit 1)) && !n.1.testBit 3))) := by decide

private theorem fin_mG2 : ∀ n : Fin 16,
    mG2.testBit n.1 = (((n.1.testBit 0 && !n.1.testBit 1) || n.1.testBit 2) && !n.1.testBit 3) := by decide
private theorem fin_mNor2 : ∀ n : Fin 4, mNor2.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1) := by decide
private theorem fin_mNor3 : ∀ n : Fin 8, mNor3.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mAnd2 : ∀ n : Fin 4, mAnd2.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1) := by decide
private theorem fin_mAnd3 : ∀ n : Fin 8, mAnd3.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2) := by decide
private theorem fin_mAnd4 : ∀ n : Fin 16, mAnd4.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) := by decide
private theorem fin_mAnd6 : ∀ n : Fin 64,
    mAnd6.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5) := by decide
private theorem fin_mNand5 : ∀ n : Fin 32,
    mNand5.testBit n.1 = !(n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4) := by decide
private theorem fin_mAndNot1 : ∀ n : Fin 4, mAndNot1.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1) := by decide
private theorem fin_mAndNot2 : ∀ n : Fin 8, mAndNot2.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mAnd2Not1 : ∀ n : Fin 8, mAnd2Not1.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mAnd2Not2 : ∀ n : Fin 16, mAnd2Not2.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mAnd3Not1 : ∀ n : Fin 16, mAnd3Not1.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mAnd3Not2 : ∀ n : Fin 32, mAnd3Not2.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mAnd4Not1 : ∀ n : Fin 32, mAnd4Not1.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mComb2 : ∀ n : Fin 8, mComb2.testBit n.1 = (n.1.testBit 1 || (n.1.testBit 2 && n.1.testBit 0)) := by decide
private theorem fin_mComb3 : ∀ n : Fin 32,
    mComb3.testBit n.1 = (n.1.testBit 3 || (n.1.testBit 4 && (n.1.testBit 1 || (n.1.testBit 2 && n.1.testBit 0)))) := by decide
private theorem fin_mComb3P : ∀ n : Fin 64,
    mComb3P.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 4 || (n.1.testBit 5 && (n.1.testBit 2 || (n.1.testBit 3 && n.1.testBit 1))))) := by decide
private theorem fin_mExt1 : ∀ n : Fin 8, mExt1.testBit n.1 = ((n.1.testBit 1 || n.1.testBit 0) && !n.1.testBit 2) := by decide
private theorem fin_mExt2 : ∀ n : Fin 32,
    mExt2.testBit n.1 = ((((n.1.testBit 1 || n.1.testBit 0) && !n.1.testBit 2) || n.1.testBit 3) && !n.1.testBit 4) := by decide
private theorem fin_mComb2Ext1 : ∀ n : Fin 32,
    mComb2Ext1.testBit n.1 = ((n.1.testBit 3 || n.1.testBit 1 || (n.1.testBit 2 && n.1.testBit 0)) && !n.1.testBit 4) := by decide
private theorem fin_mDpGnt0 : ∀ n : Fin 16,
    mDpGnt0.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3)) := by decide
private theorem fin_mDpGnt1 : ∀ n : Fin 64,
    mDpGnt1.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || ((n.1.testBit 3 || n.1.testBit 4 || n.1.testBit 5) && !n.1.testBit 2))) := by decide
private theorem fin_mDpGntLoc : ∀ n : Fin 64,
    mDpGntLoc.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2 || (n.1.testBit 3 && (n.1.testBit 4 || n.1.testBit 5)))) := by decide

-- Port output helper shared by Size and Depth proofs
private def checkArbOutPorts (m : YosysModule) : Bool :=
  m.outputPorts.all fun p =>
    match p.bits with
    | [.net nid] => decide (258 ≤ nid) && decide (nid ≤ 386)
    | _ => false

set_option maxRecDepth 65536 in
private theorem arb_out_ports_ok : checkArbOutPorts epfl_arbiter_opt = true := by decide

private theorem rippleArbCarry_succ (st : Nat → Bool) (c0 : Bool) (n : Nat) :
    rippleArbCarry st c0 (n + 1) = ((st (2 + n) || rippleArbCarry st c0 n) && !st (130 + n)) := rfl

private theorem arbiter_portSpec_of_outputs (env : NetEnv) (t : Nat)
    (p : Port) (hp : p ∈ epfl_arbiter_opt.outputPorts)
    (hG : ∀ i < 128, env t (258 + i) = (env t (130 + i) && (env t (2 + i) || cyclicCarry (env t) i)))
    (hA : env t 386 = orReq (env t) 127) :
    evalBitsW env t p.bits.length p.bits = arbiterPortSpec p (env t) := by
  have hpOk := List.all_eq_true.mp arb_out_ports_ok p hp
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
        have hBit : evalBitAt (env t) (.net nid) = arbiterOutBitVal (env t) nid := by
          simp only [evalBitAt, arbiterOutBitVal]
          by_cases hlt : nid < 386
          · have h1 := hG (nid - 258) (by omega)
            rw [show 258 + (nid - 258) = nid by omega] at h1
            simp [hpOk.1, hlt, h1]
          · have hEq : nid = 386 := by omega
            subst hEq; simp [hA]
        simpa [arbiterPortSpec] using evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit

/-! ## 5. Verified Proof for `epfl_arbiter_size_opt` (`256` `$lut`s) -/

private def checkArbiterSizeAt (tr : BitTrie (Option Cell)) : Bool :=
  checkLut 10 tr 6 mG3 [pNet 0, rNet 0, pNet 1, rNet 1, pNet 2, rNet 2] (szC1 0) &&
  (List.range 25).all (fun k =>
    let b := 5 * k + 3
    checkLut 10 tr 6 mC2T [szC1 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2)] (szT1 k) &&
    checkLut 10 tr 6 mT2C [szT1 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (szC1 (k + 1))) &&
  (List.range 25).all (fun k =>
    let b := 5 * k
    checkLut 10 tr 6 mC2T [szC2 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2)] (szT2 k) &&
    checkLut 10 tr 6 mT2C [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (szC2 (k + 1))) &&
  checkLut 10 tr 6 mC2T [szC2 25, pNet 125, rNet 125, pNet 126, rNet 126, pNet 127] (szT2 25) &&
  (List.range 25).all (fun k =>
    let b := 5 * k
    checkLut 10 tr 3 mGnt0 [szC2 k, pNet b, rNet b] (gNet b) &&
    checkLut 10 tr 5 mGnt1 [szC2 k, pNet b, rNet b, pNet (b + 1), rNet (b + 1)] (gNet (b + 1)) &&
    checkLut 10 tr 2 mGnt2 [szT2 k, rNet (b + 2)] (gNet (b + 2)) &&
    checkLut 10 tr 4 mGnt3 [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3)] (gNet (b + 3)) &&
    checkLut 10 tr 6 mGnt4 [szT2 k, rNet (b + 2), pNet (b + 3), rNet (b + 3), pNet (b + 4), rNet (b + 4)] (gNet (b + 4))) &&
  checkLut 10 tr 3 mGnt0 [szC2 25, pNet 125, rNet 125] (gNet 125) &&
  checkLut 10 tr 5 mGnt1 [szC2 25, pNet 125, rNet 125, pNet 126, rNet 126] (gNet 126) &&
  checkLut 10 tr 2 mGnt2 [szT2 25, rNet 127] (gNet 127) &&
  (List.range 21).all (fun j =>
    checkLut 10 tr 6 mOr6
      [rNet (6 * j), rNet (6 * j + 1), rNet (6 * j + 2), rNet (6 * j + 3), rNet (6 * j + 4), rNet (6 * j + 5)]
      (szOr1 j)) &&
  checkLut 10 tr 6 mOr6 [szOr1 0, szOr1 1, szOr1 2, szOr1 3, szOr1 4, szOr1 5] (szOr2 0) &&
  checkLut 10 tr 6 mOr6 [szOr1 6, szOr1 7, szOr1 8, szOr1 9, szOr1 10, szOr1 11] (szOr2 1) &&
  checkLut 10 tr 6 mOr6 [szOr1 12, szOr1 13, szOr1 14, szOr1 15, szOr1 16, szOr1 17] (szOr2 2) &&
  checkLut 10 tr 5 mOr5 [szOr1 18, szOr1 19, szOr1 20, rNet 126, rNet 127] (szOr2 3) &&
  checkLut 10 tr 4 mOr4 [szOr2 0, szOr2 1, szOr2 2, szOr2 3] 386

set_option maxHeartbeats 800000 in
set_option maxRecDepth 65536 in
private theorem arb_size_struct_ok :
    checkArbiterSizeAt (buildOutCellTrie 10 epfl_arbiter_size_opt.cells) = true := by rfl

private theorem orReq_step6 (st : Nat → Bool) (lo : Nat) :
    orReq st (lo + 6) = (orReq st lo || st (130 + lo + 1) || st (130 + lo + 2) ||
                         st (130 + lo + 3) || st (130 + lo + 4) || st (130 + lo + 5) || st (130 + lo + 6)) := by
  simp only [orReq, show 131 + lo = 130 + lo + 1 by omega, show 131 + (lo + 1) = 130 + lo + 2 by omega,
             show 131 + (lo + 2) = 130 + lo + 3 by omega, show 131 + (lo + 3) = 130 + lo + 4 by omega,
             show 131 + (lo + 4) = 130 + lo + 5 by omega, show 131 + (lo + 5) = 130 + lo + 6 by omega]

private def orReqSeg (st : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0 => false
  | n + 1 => orReqSeg st lo n || st (130 + lo + n)

private theorem orReqSeg_split (st : Nat → Bool) (lo n₁ n₂ : Nat) :
    orReqSeg st lo (n₁ + n₂) = (orReqSeg st lo n₁ || orReqSeg st (lo + n₁) n₂) := by
  induction n₂ with
  | zero => simp [orReqSeg]
  | succ n₂ ih =>
    rw [show n₁ + (n₂ + 1) = (n₁ + n₂) + 1 by omega]
    simp only [orReqSeg, ih, show 130 + lo + (n₁ + n₂) = 130 + (lo + n₁) + n₂ by omega, Bool.or_assoc]

private theorem orReqSeg_eq_orReq (st : Nat → Bool) (n : Nat) :
    orReqSeg st 0 (n + 1) = orReq st n := by
  induction n with
  | zero => simp [orReqSeg, orReq]
  | succ n ih =>
    change (orReqSeg st 0 (n + 1) || st (130 + 0 + (n + 1))) = (orReq st n || st (131 + n))
    rw [ih, show 130 + 0 + (n + 1) = 131 + n by omega]

private theorem arb_size_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 10 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hS : checkArbiterSizeAt tr = true) :
    (∀ i < 128, st (258 + i) = (st (130 + i) && (st (2 + i) || cyclicCarry st i))) ∧
    st 386 = orReq st 127 := by
  simp only [checkArbiterSizeAt, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hP1_0, hP1L⟩, hP2L⟩, hP2T⟩, hGL⟩, hG125⟩, hG126⟩, hG127⟩, hO1⟩,
    hO2_0⟩, hO2_1⟩, hO2_2⟩, hO2_3⟩, hAny⟩ := hS
  -- Pass 1 ripple invariant: `st (szC1 k) = rippleArbCarry st false (5 * k + 3)` for `k ≤ 25`
  have hC1 : ∀ k ≤ 25, st (szC1 k) = rippleArbCarry st false (5 * k + 3) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := tb6 st (pNet 0) (rNet 0) (pNet 1) (rNet 1) (pNet 2) (rNet 2)
      have hf := fin_mG3 ⟨_, hlt⟩
      rw [hLut hP1_0, hf, t0, t1, t2, t3, t4, t5]
      simp only [Nat.mul_zero, Nat.zero_add, pNet, rNet, rippleArbCarry, Bool.or_false]
      cases st 2 <;> cases st 130 <;> cases st 3 <;> cases st 131 <;> cases st 4 <;> cases st 132 <;> rfl
    | succ k ih =>
      intro hle
      have hk := hP1L k (List.mem_range.mpr (by omega))
      have hPrev := ih (by omega)
      have ⟨hlt1, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (szC1 k) (pNet (5 * k + 3)) (rNet (5 * k + 3)) (pNet (5 * k + 4)) (rNet (5 * k + 4)) (pNet (5 * k + 5))
      have hT1 : st (szT1 k) = (st (2 + (5 * k + 5)) || rippleArbCarry st false (5 * k + 5)) := by
        have hf := fin_mC2T ⟨_, hlt1⟩
        rw [hLut hk.1, hf, a0, a1, a2, a3, a4, a5, hPrev]
        rw [show 5 * k + 5 = (5 * k + 4) + 1 by omega, rippleArbCarry_succ st false (5 * k + 4),
            show 5 * k + 4 = (5 * k + 3) + 1 by omega, rippleArbCarry_succ st false (5 * k + 3)]
        simp only [pNet, rNet, show 5 * k + 3 + 1 = 5 * k + 4 by omega, show 5 * k + 3 + 2 = 5 * k + 5 by omega]
      have ⟨hlt2, b0, b1, b2, b3, b4, b5⟩ :=
        tb6 st (szT1 k) (rNet (5 * k + 5)) (pNet (5 * k + 6)) (rNet (5 * k + 6)) (pNet (5 * k + 7)) (rNet (5 * k + 7))
      have hf2 := fin_mT2C ⟨_, hlt2⟩
      rw [hLut hk.2, hf2, b0, b1, b2, b3, b4, b5, hT1]
      rw [show 5 * (k + 1) + 3 = (5 * k + 7) + 1 by omega, rippleArbCarry_succ st false (5 * k + 7),
          show 5 * k + 7 = (5 * k + 6) + 1 by omega, rippleArbCarry_succ st false (5 * k + 6),
          show 5 * k + 6 = (5 * k + 5) + 1 by omega, rippleArbCarry_succ st false (5 * k + 5)]
      simp only [pNet, rNet, show 5 * k + 3 + 2 = 5 * k + 5 by omega,
                 show 5 * k + 3 + 3 = 5 * k + 6 by omega, show 5 * k + 3 + 4 = 5 * k + 7 by omega]
      cases st (2 + (5 * k + 5)) <;> cases rippleArbCarry st false (5 * k + 5) <;>
        cases st (130 + (5 * k + 5)) <;> cases st (2 + (5 * k + 6)) <;>
        cases st (130 + (5 * k + 6)) <;> cases st (2 + (5 * k + 7)) <;> cases st (130 + (5 * k + 7)) <;> rfl
  have hW : st 450 = wrapCarry st := hC1 25 (by omega)
  -- Pass 2 ripple invariant: `st (szC2 k) = cyclicCarry st (5 * k)` and `st (szT2 k) = p[5k+2] || cyclicCarry st (5k+2)`
  have hC2 : ∀ k ≤ 25, st (szC2 k) = cyclicCarry st (5 * k) := by
    intro k
    induction k with
    | zero => intro _; simpa [szC2, cyclicCarry, rippleArbCarry] using hW
    | succ k ih =>
      intro hle
      have hk := hP2L k (List.mem_range.mpr (by omega))
      have hPrev := ih (by omega)
      have ⟨hlt1, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (szC2 k) (pNet (5 * k)) (rNet (5 * k)) (pNet (5 * k + 1)) (rNet (5 * k + 1)) (pNet (5 * k + 2))
      have hT2 : st (szT2 k) = (st (2 + (5 * k + 2)) || cyclicCarry st (5 * k + 2)) := by
        have hf := fin_mC2T ⟨_, hlt1⟩
        rw [hLut hk.1, hf, a0, a1, a2, a3, a4, a5, hPrev]
        simp only [cyclicCarry, pNet, rNet]
        rw [show 5 * k + 2 = (5 * k + 1) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 1),
            rippleArbCarry_succ st (wrapCarry st) (5 * k)]
      have ⟨hlt2, b0, b1, b2, b3, b4, b5⟩ :=
        tb6 st (szT2 k) (rNet (5 * k + 2)) (pNet (5 * k + 3)) (rNet (5 * k + 3)) (pNet (5 * k + 4)) (rNet (5 * k + 4))
      have hf2 := fin_mT2C ⟨_, hlt2⟩
      rw [hLut hk.2, hf2, b0, b1, b2, b3, b4, b5, hT2]
      simp only [cyclicCarry, pNet, rNet]
      rw [show 5 * (k + 1) = (5 * k + 4) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 4),
          show 5 * k + 4 = (5 * k + 3) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 3),
          show 5 * k + 3 = (5 * k + 2) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 2)]
      cases st (2 + (5 * k + 2)) <;> cases rippleArbCarry st (wrapCarry st) (5 * k + 2) <;>
        cases st (130 + (5 * k + 2)) <;> cases st (2 + (5 * k + 3)) <;>
        cases st (130 + (5 * k + 3)) <;> cases st (2 + (5 * k + 4)) <;> cases st (130 + (5 * k + 4)) <;> rfl
  have hT2All : ∀ k ≤ 25, st (szT2 k) = (st (2 + (5 * k + 2)) || cyclicCarry st (5 * k + 2)) := by
    intro k hle
    by_cases hlt25 : k < 25
    · have hk := hP2L k (List.mem_range.mpr hlt25)
      have ⟨hlt1, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (szC2 k) (pNet (5 * k)) (rNet (5 * k)) (pNet (5 * k + 1)) (rNet (5 * k + 1)) (pNet (5 * k + 2))
      have hf := fin_mC2T ⟨_, hlt1⟩
      rw [hLut hk.1, hf, a0, a1, a2, a3, a4, a5, hC2 k (by omega)]
      simp only [cyclicCarry, pNet, rNet]
      rw [show 5 * k + 2 = (5 * k + 1) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 1),
          rippleArbCarry_succ st (wrapCarry st) (5 * k)]
    · have hk25 : k = 25 := by omega
      subst hk25
      have ⟨hlt1, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (szC2 25) (pNet 125) (rNet 125) (pNet 126) (rNet 126) (pNet 127)
      have hf := fin_mC2T ⟨_, hlt1⟩
      rw [hLut hP2T, hf, a0, a1, a2, a3, a4, a5, hC2 25 (by omega)]
      simp only [cyclicCarry, pNet, rNet]
      rw [show (127 : Nat) = 126 + 1 by rfl, rippleArbCarry_succ st (wrapCarry st) 126,
          show (126 : Nat) = 125 + 1 by rfl, rippleArbCarry_succ st (wrapCarry st) 125]
  -- All 128 grants
  have hGrants : ∀ i < 128, st (258 + i) = (st (130 + i) && (st (2 + i) || cyclicCarry st i)) := by
    intro i hi
    let k := i / 5
    let r := i % 5
    have hkr : i = 5 * k + r := by omega
    by_cases hk25 : k < 25
    · have hg := hGL k (List.mem_range.mpr hk25)
      obtain ⟨⟨⟨⟨g0, g1⟩, g2⟩, g3⟩, g4⟩ := hg
      have hr5 : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hr5 with h0 | h1 | h2 | h3 | h4
      · rw [hkr, h0, Nat.add_zero]
        have ⟨hlt, a0, a1, a2⟩ := tb3 st (szC2 k) (pNet (5 * k)) (rNet (5 * k))
        have hf := fin_mGnt0 ⟨_, hlt⟩
        rw [show 258 + 5 * k = gNet (5 * k) by rfl, hLut g0, hf, a0, a1, a2, hC2 k (by omega)]
        rfl
      · rw [hkr, h1]
        have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (szC2 k) (pNet (5 * k)) (rNet (5 * k)) (pNet (5 * k + 1)) (rNet (5 * k + 1))
        have hf := fin_mGnt1 ⟨_, hlt⟩
        rw [show 258 + (5 * k + 1) = gNet (5 * k + 1) by rfl, hLut g1, hf, a0, a1, a2, a3, a4, hC2 k (by omega)]
        simp only [cyclicCarry, pNet, rNet, rippleArbCarry_succ st (wrapCarry st) (5 * k)]
      · rw [hkr, h2]
        have ⟨hlt, a0, a1⟩ := tb2 st (szT2 k) (rNet (5 * k + 2))
        have hf := fin_mGnt2 ⟨_, hlt⟩
        rw [show 258 + (5 * k + 2) = gNet (5 * k + 2) by rfl, hLut g2, hf, a0, a1, hT2All k (by omega)]
        rfl
      · rw [hkr, h3]
        have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (szT2 k) (rNet (5 * k + 2)) (pNet (5 * k + 3)) (rNet (5 * k + 3))
        have hf := fin_mGnt3 ⟨_, hlt⟩
        rw [show 258 + (5 * k + 3) = gNet (5 * k + 3) by rfl, hLut g3, hf, a0, a1, a2, a3, hT2All k (by omega)]
        simp only [cyclicCarry, pNet, rNet]
        rw [show 5 * k + 3 = (5 * k + 2) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 2)]
      · rw [hkr, h4]
        have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
          tb6 st (szT2 k) (rNet (5 * k + 2)) (pNet (5 * k + 3)) (rNet (5 * k + 3)) (pNet (5 * k + 4)) (rNet (5 * k + 4))
        have hf := fin_mGnt4 ⟨_, hlt⟩
        rw [show 258 + (5 * k + 4) = gNet (5 * k + 4) by rfl, hLut g4, hf, a0, a1, a2, a3, a4, a5, hT2All k (by omega)]
        simp only [cyclicCarry, pNet, rNet]
        rw [show 5 * k + 4 = (5 * k + 3) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 3),
            show 5 * k + 3 = (5 * k + 2) + 1 by omega, rippleArbCarry_succ st (wrapCarry st) (5 * k + 2)]
    · have hkEq : k = 25 := by omega
      have hr3 : i = 125 ∨ i = 126 ∨ i = 127 := by omega
      rcases hr3 with rfl | rfl | rfl
      · have ⟨hlt, a0, a1, a2⟩ := tb3 st (szC2 25) (pNet 125) (rNet 125)
        have hf := fin_mGnt0 ⟨_, hlt⟩
        rw [show 258 + 125 = gNet 125 by rfl, hLut hG125, hf, a0, a1, a2, hC2 25 (by omega)]
        rfl
      · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (szC2 25) (pNet 125) (rNet 125) (pNet 126) (rNet 126)
        have hf := fin_mGnt1 ⟨_, hlt⟩
        rw [show 258 + 126 = gNet 126 by rfl, hLut hG126, hf, a0, a1, a2, a3, a4, hC2 25 (by omega)]
        simp only [cyclicCarry, pNet, rNet]
        rw [show (126 : Nat) = 125 + 1 by rfl, rippleArbCarry_succ st (wrapCarry st) 125]
      · have ⟨hlt, a0, a1⟩ := tb2 st (szT2 25) (rNet 127)
        have hf := fin_mGnt2 ⟨_, hlt⟩
        rw [show 258 + 127 = gNet 127 by rfl, hLut hG127, hf, a0, a1, hT2All 25 (by omega)]
        rfl
  -- `anyGrant = orReq st 127`
  have vO1 : ∀ j < 21, st (szOr1 j) = orReqSeg st (6 * j) 6 := by
    intro j hj
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
      tb6 st (rNet (6 * j)) (rNet (6 * j + 1)) (rNet (6 * j + 2)) (rNet (6 * j + 3)) (rNet (6 * j + 4)) (rNet (6 * j + 5))
    have hf := fin_or6 ⟨_, hlt⟩
    rw [hLut (hO1 j (List.mem_range.mpr hj)), hf, a0, a1, a2, a3, a4, a5]
    simp only [orReqSeg, rNet, Bool.false_or, Nat.add_zero, show 130 + 6 * j + 1 = 130 + (6 * j + 1) by omega,
               show 130 + 6 * j + 2 = 130 + (6 * j + 2) by omega, show 130 + 6 * j + 3 = 130 + (6 * j + 3) by omega,
               show 130 + 6 * j + 4 = 130 + (6 * j + 4) by omega, show 130 + 6 * j + 5 = 130 + (6 * j + 5) by omega]
  have hSeg36 : ∀ lo, (orReqSeg st lo 6 || orReqSeg st (lo + 6) 6 || orReqSeg st (lo + 12) 6 ||
      orReqSeg st (lo + 18) 6 || orReqSeg st (lo + 24) 6 || orReqSeg st (lo + 30) 6) = orReqSeg st lo 36 := by
    intro lo
    rw [show (36 : Nat) = 30 + 6 by rfl, orReqSeg_split, show (30 : Nat) = 24 + 6 by rfl, orReqSeg_split,
        show (24 : Nat) = 18 + 6 by rfl, orReqSeg_split, show (18 : Nat) = 12 + 6 by rfl, orReqSeg_split,
        show (12 : Nat) = 6 + 6 by rfl, orReqSeg_split]
  have vO2_0 : st (szOr2 0) = orReqSeg st 0 36 := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (szOr1 0) (szOr1 1) (szOr1 2) (szOr1 3) (szOr1 4) (szOr1 5)
    rw [hLut hO2_0, fin_or6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5,
        vO1 0 (by omega), vO1 1 (by omega), vO1 2 (by omega), vO1 3 (by omega), vO1 4 (by omega), vO1 5 (by omega)]
    apply hSeg36 0
  have vO2_1 : st (szOr2 1) = orReqSeg st 36 36 := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (szOr1 6) (szOr1 7) (szOr1 8) (szOr1 9) (szOr1 10) (szOr1 11)
    rw [hLut hO2_1, fin_or6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5,
        vO1 6 (by omega), vO1 7 (by omega), vO1 8 (by omega), vO1 9 (by omega), vO1 10 (by omega), vO1 11 (by omega)]
    apply hSeg36 36
  have vO2_2 : st (szOr2 2) = orReqSeg st 72 36 := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (szOr1 12) (szOr1 13) (szOr1 14) (szOr1 15) (szOr1 16) (szOr1 17)
    rw [hLut hO2_2, fin_or6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5,
        vO1 12 (by omega), vO1 13 (by omega), vO1 14 (by omega), vO1 15 (by omega), vO1 16 (by omega), vO1 17 (by omega)]
    apply hSeg36 72
  have vO2_3 : st (szOr2 3) = orReqSeg st 108 20 := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (szOr1 18) (szOr1 19) (szOr1 20) (rNet 126) (rNet 127)
    rw [hLut hO2_3, fin_or5 ⟨_, hlt⟩, a0, a1, a2, a3, a4,
        vO1 18 (by omega), vO1 19 (by omega), vO1 20 (by omega)]
    rw [show (20 : Nat) = 18 + 2 by rfl, orReqSeg_split, show (18 : Nat) = 12 + 6 by rfl, orReqSeg_split,
        show (12 : Nat) = 6 + 6 by rfl, orReqSeg_split]
    simp only [orReqSeg, rNet, Bool.false_or, Nat.add_zero, Bool.or_assoc]
  have hAnyEq : st 386 = orReq st 127 := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (szOr2 0) (szOr2 1) (szOr2 2) (szOr2 3)
    rw [hLut hAny, fin_or4 ⟨_, hlt⟩, a0, a1, a2, a3, vO2_0, vO2_1, vO2_2, vO2_3, ← orReqSeg_eq_orReq]
    rw [show (127 + 1 : Nat) = 108 + 20 by rfl, orReqSeg_split, show (108 : Nat) = 72 + 36 by rfl, orReqSeg_split,
        show (72 : Nat) = 36 + 36 by rfl, orReqSeg_split]
  refine ⟨hGrants, hAnyEq⟩

private theorem epfl_arbiter_size_spec (env : NetEnv) (hv : epfl_arbiter_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_arbiter_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = arbiterPortSpec p (env t) := by
  have hCore := arb_size_core (env t) (buildOutCellTrie 10 epfl_arbiter_size_opt.cells)
    (fun h => checkLut_sound hv h t) arb_size_struct_ok
  apply arbiter_portSpec_of_outputs env t p hp hCore.1 hCore.2

/-! ## 6. Verified Proof for `epfl_arbiter_depth_opt` (`488` `$lut`s / `5` levels) -/

private def checkArbiterDepthAt (tr : BitTrie (Option Cell)) : Bool :=
  (List.range 5).all (fun q =>
    let s := dpStart q
    (List.range 8).all (fun j =>
      let b := s + 3 * j
      checkLut 10 tr 6 mG3 [pNet b, rNet b, pNet (b + 1), rNet (b + 1), pNet (b + 2), rNet (b + 2)] (dpG3 q j) &&
      checkLut 10 tr 3 mNor3 [rNet b, rNet (b + 1), rNet (b + 2)] (dpP3 q j)) &&
    (if q < 4 then
      checkLut 10 tr 4 mG2 [pNet (s + 24), rNet (s + 24), pNet (s + 25), rNet (s + 25)] (dpG3 q 8) &&
      checkLut 10 tr 2 mNor2 [rNet (s + 24), rNet (s + 25)] (dpP3 q 8)
     else true) &&
    checkLut 10 tr 5 mComb3 [dpG3 q 0, dpG3 q 1, dpP3 q 1, dpG3 q 2, dpP3 q 2] (dpG9 q 0) &&
    checkLut 10 tr 3 mAnd3  [dpP3 q 0, dpP3 q 1, dpP3 q 2] (dpP9 q 0) &&
    checkLut 10 tr 5 mComb3 [dpG3 q 3, dpG3 q 4, dpP3 q 4, dpG3 q 5, dpP3 q 5] (dpG9 q 1) &&
    checkLut 10 tr 3 mAnd3  [dpP3 q 3, dpP3 q 4, dpP3 q 5] (dpP9 q 1) &&
    (if q < 4 then
      checkLut 10 tr 5 mComb3 [dpG3 q 6, dpG3 q 7, dpP3 q 7, dpG3 q 8, dpP3 q 8] (dpG9 q 2) &&
      checkLut 10 tr 3 mAnd3  [dpP3 q 6, dpP3 q 7, dpP3 q 8] (dpP9 q 2)
     else
      checkLut 10 tr 3 mComb2 [dpG3 q 6, dpG3 q 7, dpP3 q 7] (dpG9 q 2) &&
      checkLut 10 tr 2 mAnd2  [dpP3 q 6, dpP3 q 7] (dpP9 q 2)) &&
    checkLut 10 tr 5 mComb3 [dpG9 q 0, dpG9 q 1, dpP9 q 1, dpG9 q 2, dpP9 q 2] (dpGC q) &&
    checkLut 10 tr 3 mAnd3  [dpP9 q 0, dpP9 q 1, dpP9 q 2] (dpPC q)) &&
  checkLut 10 tr 5 mNand5 [dpPC 0, dpPC 1, dpPC 2, dpPC 3, dpPC 4] 386 &&
  (List.range 5).all (fun q =>
    let q1 := (q + 1) % 5; let q2 := (q + 2) % 5; let q3 := (q + 3) % 5; let q4 := (q + 4) % 5
    checkLut 10 tr 6 mAnd6   [dpP9 q3 0, dpP9 q3 1, dpP9 q3 2, dpP9 q4 0, dpP9 q4 1, dpP9 q4 2] (dpPout q) &&
    checkLut 10 tr 3 mComb2  [dpGC q3, dpGC q4, dpPC q4] (dpA q) &&
    checkLut 10 tr 6 mComb3P [dpPout q, dpGC q, dpGC q1, dpPC q1, dpGC q2, dpPC q2] (dpB q)) &&
  (List.range 5).all (fun q =>
    let s := dpStart q
    checkLut 10 tr 4 mG2        [pNet s, rNet s, pNet (s + 1), rNet (s + 1)] (dpGloc q 2) &&
    checkLut 10 tr 2 mNor2      [rNet s, rNet (s + 1)] (dpPloc q 2) &&
    checkLut 10 tr 3 mExt1      [dpG3 q 0, pNet (s + 3), rNet (s + 3)] (dpGloc q 4) &&
    checkLut 10 tr 2 mAndNot1   [dpP3 q 0, rNet (s + 3)] (dpPloc q 4) &&
    checkLut 10 tr 5 mExt2      [dpG3 q 0, pNet (s + 3), rNet (s + 3), pNet (s + 4), rNet (s + 4)] (dpGloc q 5) &&
    checkLut 10 tr 3 mAndNot2   [dpP3 q 0, rNet (s + 3), rNet (s + 4)] (dpPloc q 5) &&
    checkLut 10 tr 3 mComb2     [dpG3 q 0, dpG3 q 1, dpP3 q 1] (dpGloc q 6) &&
    checkLut 10 tr 2 mAnd2      [dpP3 q 0, dpP3 q 1] (dpPloc q 6) &&
    checkLut 10 tr 5 mComb2Ext1 [dpG3 q 0, dpG3 q 1, dpP3 q 1, pNet (s + 6), rNet (s + 6)] (dpGloc q 7) &&
    checkLut 10 tr 3 mAnd2Not1  [dpP3 q 0, dpP3 q 1, rNet (s + 6)] (dpPloc q 7) &&
    checkLut 10 tr 5 mExt2      [dpGloc q 6, pNet (s + 6), rNet (s + 6), pNet (s + 7), rNet (s + 7)] (dpGloc q 8) &&
    checkLut 10 tr 4 mAnd2Not2  [dpP3 q 0, dpP3 q 1, rNet (s + 6), rNet (s + 7)] (dpPloc q 8) &&
    checkLut 10 tr 3 mExt1      [dpG9 q 0, pNet (s + 9), rNet (s + 9)] (dpGloc q 10) &&
    checkLut 10 tr 2 mAndNot1   [dpP9 q 0, rNet (s + 9)] (dpPloc q 10) &&
    checkLut 10 tr 5 mExt2      [dpG9 q 0, pNet (s + 9), rNet (s + 9), pNet (s + 10), rNet (s + 10)] (dpGloc q 11) &&
    checkLut 10 tr 3 mAndNot2   [dpP9 q 0, rNet (s + 9), rNet (s + 10)] (dpPloc q 11) &&
    checkLut 10 tr 3 mComb2     [dpG9 q 0, dpG3 q 3, dpP3 q 3] (dpGloc q 12) &&
    checkLut 10 tr 2 mAnd2      [dpP9 q 0, dpP3 q 3] (dpPloc q 12) &&
    checkLut 10 tr 5 mComb2Ext1 [dpG9 q 0, dpG3 q 3, dpP3 q 3, pNet (s + 12), rNet (s + 12)] (dpGloc q 13) &&
    checkLut 10 tr 3 mAnd2Not1  [dpP9 q 0, dpP3 q 3, rNet (s + 12)] (dpPloc q 13) &&
    checkLut 10 tr 5 mExt2      [dpGloc q 12, pNet (s + 12), rNet (s + 12), pNet (s + 13), rNet (s + 13)] (dpGloc q 14) &&
    checkLut 10 tr 4 mAnd2Not2  [dpP9 q 0, dpP3 q 3, rNet (s + 12), rNet (s + 13)] (dpPloc q 14) &&
    checkLut 10 tr 5 mComb3     [dpG9 q 0, dpG3 q 3, dpP3 q 3, dpG3 q 4, dpP3 q 4] (dpGloc q 15) &&
    checkLut 10 tr 3 mAnd3      [dpP9 q 0, dpP3 q 3, dpP3 q 4] (dpPloc q 15) &&
    checkLut 10 tr 3 mExt1      [dpGloc q 15, pNet (s + 15), rNet (s + 15)] (dpGloc q 16) &&
    checkLut 10 tr 4 mAnd3Not1  [dpP9 q 0, dpP3 q 3, dpP3 q 4, rNet (s + 15)] (dpPloc q 16) &&
    checkLut 10 tr 5 mExt2      [dpGloc q 15, pNet (s + 15), rNet (s + 15), pNet (s + 16), rNet (s + 16)] (dpGloc q 17) &&
    checkLut 10 tr 5 mAnd3Not2  [dpP9 q 0, dpP3 q 3, dpP3 q 4, rNet (s + 15), rNet (s + 16)] (dpPloc q 17) &&
    checkLut 10 tr 3 mComb2     [dpG9 q 0, dpG9 q 1, dpP9 q 1] (dpGloc q 18) &&
    checkLut 10 tr 2 mAnd2      [dpP9 q 0, dpP9 q 1] (dpPloc q 18) &&
    checkLut 10 tr 3 mExt1      [dpGloc q 18, pNet (s + 18), rNet (s + 18)] (dpGloc q 19) &&
    checkLut 10 tr 3 mAnd2Not1  [dpP9 q 0, dpP9 q 1, rNet (s + 18)] (dpPloc q 19) &&
    checkLut 10 tr 5 mExt2      [dpGloc q 18, pNet (s + 18), rNet (s + 18), pNet (s + 19), rNet (s + 19)] (dpGloc q 20) &&
    checkLut 10 tr 4 mAnd2Not2  [dpP9 q 0, dpP9 q 1, rNet (s + 18), rNet (s + 19)] (dpPloc q 20) &&
    checkLut 10 tr 5 mComb3     [dpG9 q 0, dpG9 q 1, dpP9 q 1, dpG3 q 6, dpP3 q 6] (dpGloc q 21) &&
    checkLut 10 tr 3 mAnd3      [dpP9 q 0, dpP9 q 1, dpP3 q 6] (dpPloc q 21) &&
    checkLut 10 tr 3 mExt1      [dpGloc q 21, pNet (s + 21), rNet (s + 21)] (dpGloc q 22) &&
    checkLut 10 tr 4 mAnd3Not1  [dpP9 q 0, dpP9 q 1, dpP3 q 6, rNet (s + 21)] (dpPloc q 22) &&
    checkLut 10 tr 5 mExt2      [dpGloc q 21, pNet (s + 21), rNet (s + 21), pNet (s + 22), rNet (s + 22)] (dpGloc q 23) &&
    checkLut 10 tr 5 mAnd3Not2  [dpP9 q 0, dpP9 q 1, dpP3 q 6, rNet (s + 21), rNet (s + 22)] (dpPloc q 23) &&
    (if q < 4 then
      checkLut 10 tr 3 mComb2     [dpGloc q 21, dpG3 q 7, dpP3 q 7] (dpGloc q 24) &&
      checkLut 10 tr 4 mAnd4      [dpP9 q 0, dpP9 q 1, dpP3 q 6, dpP3 q 7] (dpPloc q 24) &&
      checkLut 10 tr 5 mComb2Ext1 [dpGloc q 21, dpG3 q 7, dpP3 q 7, pNet (s + 24), rNet (s + 24)] (dpGloc q 25) &&
      checkLut 10 tr 5 mAnd4Not1  [dpP9 q 0, dpP9 q 1, dpP3 q 6, dpP3 q 7, rNet (s + 24)] (dpPloc q 25)
     else true) &&
    checkLut 10 tr 4 mDpGnt0 [rNet s, pNet s, dpA q, dpB q] (gNet s) &&
    checkLut 10 tr 6 mDpGnt1 [rNet (s + 1), pNet (s + 1), rNet s, pNet s, dpA q, dpB q] (gNet (s + 1)) &&
    (List.range (dpLen q - 2)).all (fun j =>
      let k := j + 2
      checkLut 10 tr 6 mDpGntLoc
        [rNet (s + k), pNet (s + k), dpGloc q k, dpPloc q k, dpA q, dpB q] (gNet (s + k))))

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem arb_depth_struct_ok :
    checkArbiterDepthAt (buildOutCellTrie 10 epfl_arbiter_depth_opt.cells) = true := by rfl

-- Range-GP & Cyclic-Absorption Algebraic Helpers
private theorem gp_split (st : Nat → Bool) (lo k₁ k₂ : Nat) :
    rangeGP st lo (k₁ + 1 + k₂) =
      ((rangeGP st (lo + k₁ + 1) k₂).1 || ((rangeGP st (lo + k₁ + 1) k₂).2 && (rangeGP st lo k₁).1),
       (rangeGP st (lo + k₁ + 1) k₂).2 && (rangeGP st lo k₁).2) := by
  induction k₂ with
  | zero => simp only [rangeGP, Nat.add_zero]
  | succ k₂ ih =>
    rw [show k₁ + 1 + (k₂ + 1) = (k₁ + 1 + k₂) + 1 by omega]
    simp only [rangeGP, ih, show lo + (k₁ + 1 + k₂) + 1 = lo + k₁ + 1 + k₂ + 1 by omega]
    cases arbG st (lo + k₁ + 1 + k₂ + 1) <;> cases arbP st (lo + k₁ + 1 + k₂ + 1) <;>
      cases (rangeGP st (lo + k₁ + 1) k₂).1 <;> cases (rangeGP st (lo + k₁ + 1) k₂).2 <;>
      cases (rangeGP st lo k₁).1 <;> cases (rangeGP st lo k₁).2 <;> rfl

private theorem ripple_gp (st : Nat → Bool) (c0 : Bool) (lo k : Nat) :
    rippleArbCarry st c0 (lo + k + 1) =
      ((rangeGP st lo k).1 || ((rangeGP st lo k).2 && rippleArbCarry st c0 lo)) := by
  induction k with
  | zero =>
    simp only [Nat.add_zero, rippleArbCarry_succ, rangeGP, arbG, arbP]
    cases st (2 + lo) <;> cases st (130 + lo) <;> cases rippleArbCarry st c0 lo <;> rfl
  | succ k ih =>
    rw [show lo + (k + 1) + 1 = (lo + k + 1) + 1 by omega, rippleArbCarry_succ, ih]
    simp only [rangeGP, arbG, arbP]
    cases st (2 + (lo + k + 1)) <;> cases st (130 + (lo + k + 1)) <;>
      cases (rangeGP st lo k).1 <;> cases (rangeGP st lo k).2 <;>
      cases rippleArbCarry st c0 lo <;> rfl

private theorem wrap_gp (st : Nat → Bool) : wrapCarry st = (rangeGP st 0 127).1 := by
  have h := ripple_gp st false 0 127
  simp only [Nat.zero_add] at h
  have hz : rippleArbCarry st false 0 = false := rfl
  rw [hz, Bool.and_false, Bool.or_false] at h
  apply h

private theorem not_gp_snd_eq_orReq (st : Nat → Bool) (n : Nat) :
    (!(rangeGP st 0 n).2) = orReq st n := by
  induction n with
  | zero => simp [rangeGP, arbP, orReq]
  | succ n ih =>
    change (!(arbP st (0 + n + 1) && (rangeGP st 0 n).2)) = (orReq st n || st (131 + n))
    rw [Bool.not_and, ih, arbP, Bool.not_not, show 130 + (0 + n + 1) = 131 + n by omega, Bool.or_comm]

-- Combinational rangeGP helpers for 2-bit, 3-bit, 2-block, 3-block, and +1/+2 bit extensions
private theorem gp_2 (st : Nat → Bool) (lo : Nat) :
    rangeGP st lo 1 = ((((st (2 + lo) && !st (130 + lo)) || st (2 + (lo + 1))) && !st (130 + (lo + 1))),
                       !st (130 + lo) && !st (130 + (lo + 1))) := by
  simp only [rangeGP, arbG, arbP, show lo + 0 + 1 = lo + 1 by omega]
  cases st (2 + lo) <;> cases st (130 + lo) <;> cases st (2 + (lo + 1)) <;> cases st (130 + (lo + 1)) <;> rfl

private theorem gp_3 (st : Nat → Bool) (lo : Nat) :
    rangeGP st lo 2 =
      ((((((st (2 + lo) && !st (130 + lo)) || st (2 + (lo + 1))) && !st (130 + (lo + 1))) ||
          st (2 + (lo + 2))) && !st (130 + (lo + 2))),
       !st (130 + lo) && !st (130 + (lo + 1)) && !st (130 + (lo + 2))) := by
  simp only [rangeGP, arbG, arbP, show lo + 0 + 1 = lo + 1 by omega, show lo + 1 + 1 = lo + 2 by omega]
  cases st (2 + lo) <;> cases st (130 + lo) <;> cases st (2 + (lo + 1)) <;> cases st (130 + (lo + 1)) <;>
    cases st (2 + (lo + 2)) <;> cases st (130 + (lo + 2)) <;> rfl

private theorem gp_ext1 (st : Nat → Bool) (lo k : Nat) :
    (rangeGP st lo (k + 1)).1 = ((st (2 + (lo + k + 1)) || (rangeGP st lo k).1) && !st (130 + (lo + k + 1))) ∧
    (rangeGP st lo (k + 1)).2 = ((rangeGP st lo k).2 && !st (130 + (lo + k + 1))) := by
  simp only [rangeGP, arbG, arbP]
  constructor <;>
    (cases st (2 + (lo + k + 1)) <;> cases st (130 + (lo + k + 1)) <;>
      cases (rangeGP st lo k).1 <;> cases (rangeGP st lo k).2 <;> rfl)

private theorem gp_ext2 (st : Nat → Bool) (lo k : Nat) :
    (rangeGP st lo (k + 2)).1 =
      ((((st (2 + (lo + k + 1)) || (rangeGP st lo k).1) && !st (130 + (lo + k + 1))) ||
        st (2 + (lo + k + 2))) && !st (130 + (lo + k + 2))) ∧
    (rangeGP st lo (k + 2)).2 = ((rangeGP st lo k).2 && !st (130 + (lo + k + 1)) && !st (130 + (lo + k + 2))) := by
  have h1 := gp_ext1 st lo k
  have h2 := gp_ext1 st lo (k + 1)
  rw [h1.1, h1.2, show lo + (k + 1) + 1 = lo + k + 2 by omega] at h2
  constructor
  · rw [show k + 2 = k + 1 + 1 by omega, h2.1]
    simp only [Bool.or_comm]
  · rw [show k + 2 = k + 1 + 1 by omega, h2.2]

private theorem gp_comb3 (st : Nat → Bool) (lo k1 k2 k3 : Nat) :
    (rangeGP st lo (k1 + 1 + k2 + 1 + k3)).1 =
      ((rangeGP st (lo + k1 + 1 + k2 + 1) k3).1 ||
       ((rangeGP st (lo + k1 + 1 + k2 + 1) k3).2 &&
        ((rangeGP st (lo + k1 + 1) k2).1 || ((rangeGP st (lo + k1 + 1) k2).2 && (rangeGP st lo k1).1)))) ∧
    (rangeGP st lo (k1 + 1 + k2 + 1 + k3)).2 =
      ((rangeGP st lo k1).2 && (rangeGP st (lo + k1 + 1) k2).2 && (rangeGP st (lo + k1 + 1 + k2 + 1) k3).2) := by
  have h12 := gp_split st lo k1 k2
  have h123 := gp_split st lo (k1 + 1 + k2) k3
  rw [h12, show lo + (k1 + 1 + k2) + 1 = lo + k1 + 1 + k2 + 1 by omega] at h123
  constructor
  · simpa using congrArg Prod.fst h123
  · have hs := congrArg Prod.snd h123
    dsimp only at hs
    rw [hs]; simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]

-- Cyclic absorption on 5 chunks `(g0,p0)..(g4,p4)`
private theorem cyclic5_eq (g0 p0 g1 p1 g2 p2 g3 p3 g4 p4 : Bool) :
    let comb (ga pa gb pb : Bool) := (gb || (pb && ga), pb && pa)
    let tot := (comb (comb (comb (comb g0 p0 g1 p1).1 (comb g0 p0 g1 p1).2 g2 p2).1
                           (comb (comb g0 p0 g1 p1).1 (comb g0 p0 g1 p1).2 g2 p2).2 g3 p3).1
                     (comb (comb (comb g0 p0 g1 p1).1 (comb g0 p0 g1 p1).2 g2 p2).1
                           (comb (comb g0 p0 g1 p1).1 (comb g0 p0 g1 p1).2 g2 p2).2 g3 p3).2 g4 p4).1
    let c0 := tot
    let c1 := g0 || (p0 && tot)
    let c2 := (g1 || (p1 && g0)) || ((p1 && p0) && tot)
    let c3 := (g2 || (p2 && (g1 || (p1 && g0)))) || ((p2 && p1 && p0) && tot)
    let c4 := (g3 || (p3 && (g2 || (p2 && (g1 || (p1 && g0)))))) || ((p3 && p2 && p1 && p0) && tot)
    c0 = ((g4 || (p4 && g3)) || ((p3 && p4) && (g2 || (p2 && (g1 || (p1 && g0)))))) ∧
    c1 = ((g0 || (p0 && g4)) || ((p4 && p0) && (g3 || (p3 && (g2 || (p2 && g1)))))) ∧
    c2 = ((g1 || (p1 && g0)) || ((p0 && p1) && (g4 || (p4 && (g3 || (p3 && g2)))))) ∧
    c3 = ((g2 || (p2 && g1)) || ((p1 && p2) && (g0 || (p0 && (g4 || (p4 && g3)))))) ∧
    c4 = ((g3 || (p3 && g2)) || ((p2 && p3) && (g1 || (p1 && (g0 || (p0 && g4)))))) := by
  cases g0 <;> cases p0 <;> cases g1 <;> cases p1 <;> cases g2 <;>
    cases p2 <;> cases g3 <;> cases p3 <;> cases g4 <;> cases p4 <;> decide

set_option maxHeartbeats 1600000 in
private theorem arb_depth_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 10 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hS : checkArbiterDepthAt tr = true) :
    (∀ i < 128, st (258 + i) = (st (130 + i) && (st (2 + i) || cyclicCarry st i))) ∧
    st 386 = orReq st 127 := by
  simp only [checkArbiterDepthAt, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨hTree, hAny⟩, hRing⟩, hLocG⟩ := hS
  -- 1. L1 blocks `(dpG3 q j, dpP3 q j)`
  have vGP3 : ∀ q < 5, ∀ j < 8,
      st (dpG3 q j) = (rangeGP st (dpStart q + 3 * j) 2).1 ∧
      st (dpP3 q j) = (rangeGP st (dpStart q + 3 * j) 2).2 := by
    intro q hq j hj
    have hqT := hTree q (List.mem_range.mpr hq)
    have h3j := hqT.1.1.1.1.1.1.1.1 j (List.mem_range.mpr hj)
    have hgp := gp_3 st (dpStart q + 3 * j)
    constructor
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (pNet (dpStart q + 3 * j)) (rNet (dpStart q + 3 * j))
               (pNet (dpStart q + 3 * j + 1)) (rNet (dpStart q + 3 * j + 1))
               (pNet (dpStart q + 3 * j + 2)) (rNet (dpStart q + 3 * j + 2))
      rw [hLut h3j.1, fin_mG3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, hgp]; rfl
    · have ⟨hlt, a0, a1, a2⟩ :=
        tb3 st (rNet (dpStart q + 3 * j)) (rNet (dpStart q + 3 * j + 1)) (rNet (dpStart q + 3 * j + 2))
      rw [hLut h3j.2, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2, hgp]; rfl
  have vGP3_8 : ∀ q < 4,
      st (dpG3 q 8) = (rangeGP st (dpStart q + 24) 1).1 ∧
      st (dpP3 q 8) = (rangeGP st (dpStart q + 24) 1).2 := by
    intro q hq
    have hqT := hTree q (List.mem_range.mpr (by omega))
    have hT8 := hqT.1.1.1.1.1.1.1.2
    simp only [hq, ↓reduceIte, Bool.and_eq_true] at hT8
    have hgp := gp_2 st (dpStart q + 24)
    constructor
    · have ⟨hlt, a0, a1, a2, a3⟩ :=
        tb4 st (pNet (dpStart q + 24)) (rNet (dpStart q + 24)) (pNet (dpStart q + 25)) (rNet (dpStart q + 25))
      rw [hLut hT8.1, fin_mG2 ⟨_, hlt⟩, a0, a1, a2, a3, hgp]; rfl
    · have ⟨hlt, a0, a1⟩ := tb2 st (rNet (dpStart q + 24)) (rNet (dpStart q + 25))
      rw [hLut hT8.2, fin_mNor2 ⟨_, hlt⟩, a0, a1, hgp]; rfl
  -- 2. L2 blocks `(dpG9 q 0..2, dpP9 q 0..2)`
  have vGP9_0 : ∀ q < 5,
      st (dpG9 q 0) = (rangeGP st (dpStart q) 8).1 ∧
      st (dpP9 q 0) = (rangeGP st (dpStart q) 8).2 := by
    intro q hq
    have hqT := hTree q (List.mem_range.mpr hq)
    have ⟨g0, p0⟩ := vGP3 q hq 0 (by omega)
    have ⟨g1, p1⟩ := vGP3 q hq 1 (by omega)
    have ⟨g2, p2⟩ := vGP3 q hq 2 (by omega)
    have hc := gp_comb3 st (dpStart q) 2 2 2
    constructor
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG3 q 0) (dpG3 q 1) (dpP3 q 1) (dpG3 q 2) (dpP3 q 2)
      rw [hLut hqT.1.1.1.1.1.1.2, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g0, g1, p1, g2, p2]
      simpa using hc.1.symm
    · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP3 q 0) (dpP3 q 1) (dpP3 q 2)
      rw [hLut hqT.1.1.1.1.1.2, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p0, p1, p2]
      simpa using hc.2.symm
  have vGP9_1 : ∀ q < 5,
      st (dpG9 q 1) = (rangeGP st (dpStart q + 9) 8).1 ∧
      st (dpP9 q 1) = (rangeGP st (dpStart q + 9) 8).2 := by
    intro q hq
    have hqT := hTree q (List.mem_range.mpr hq)
    have ⟨g3, p3⟩ := vGP3 q hq 3 (by omega)
    have ⟨g4, p4⟩ := vGP3 q hq 4 (by omega)
    have ⟨g5, p5⟩ := vGP3 q hq 5 (by omega)
    have hc := gp_comb3 st (dpStart q + 9) 2 2 2
    constructor
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG3 q 3) (dpG3 q 4) (dpP3 q 4) (dpG3 q 5) (dpP3 q 5)
      rw [hLut hqT.1.1.1.1.2, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g3, g4, p4, g5, p5]
      simpa [show dpStart q + 9 + 2 + 1 = dpStart q + 12 by omega,
             show dpStart q + 9 + 2 + 1 + 2 + 1 = dpStart q + 15 by omega] using hc.1.symm
    · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP3 q 3) (dpP3 q 4) (dpP3 q 5)
      rw [hLut hqT.1.1.1.2, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p3, p4, p5]
      simpa [show dpStart q + 9 + 2 + 1 = dpStart q + 12 by omega,
             show dpStart q + 9 + 2 + 1 + 2 + 1 = dpStart q + 15 by omega] using hc.2.symm
  have vGP9_2 : ∀ q < 5,
      st (dpG9 q 2) = (rangeGP st (dpStart q + 18) (dpLen q - 19)).1 ∧
      st (dpP9 q 2) = (rangeGP st (dpStart q + 18) (dpLen q - 19)).2 := by
    intro q hq
    have hqT := hTree q (List.mem_range.mpr hq)
    have h92 := hqT.1.1.2
    have ⟨g6, p6⟩ := vGP3 q hq 6 (by omega)
    have ⟨g7, p7⟩ := vGP3 q hq 7 (by omega)
    by_cases hq4 : q < 4
    · simp only [hq4, ↓reduceIte, Bool.and_eq_true, dpLen] at h92 ⊢
      have ⟨g8, p8⟩ := vGP3_8 q hq4
      have hc := gp_comb3 st (dpStart q + 18) 2 2 1
      constructor
      · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG3 q 6) (dpG3 q 7) (dpP3 q 7) (dpG3 q 8) (dpP3 q 8)
        rw [hLut h92.1, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g6, g7, p7, g8, p8]
        simpa [show dpStart q + 18 + 2 + 1 = dpStart q + 21 by omega,
               show dpStart q + 18 + 2 + 1 + 2 + 1 = dpStart q + 24 by omega] using hc.1.symm
      · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP3 q 6) (dpP3 q 7) (dpP3 q 8)
        rw [hLut h92.2, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p6, p7, p8]
        simpa [show dpStart q + 18 + 2 + 1 = dpStart q + 21 by omega,
               show dpStart q + 18 + 2 + 1 + 2 + 1 = dpStart q + 24 by omega] using hc.2.symm
    · simp only [hq4, ↓reduceIte, Bool.and_eq_true, dpLen] at h92 ⊢
      have hs := gp_split st (dpStart q + 18) 2 2
      constructor
      · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG3 q 6) (dpG3 q 7) (dpP3 q 7)
        rw [hLut h92.1, fin_mComb2 ⟨_, hlt⟩, a0, a1, a2, g6, g7, p7]
        have hs1 := congrArg Prod.fst hs
        simpa [show dpStart q + 18 + 2 + 1 = dpStart q + 21 by omega] using hs1.symm
      · have ⟨hlt, a0, a1⟩ := tb2 st (dpP3 q 6) (dpP3 q 7)
        rw [hLut h92.2, fin_mAnd2 ⟨_, hlt⟩, a0, a1, p6, p7]
        have hs2 := congrArg Prod.snd hs
        dsimp only at hs2
        rw [show dpStart q + 18 + 2 + 1 = dpStart q + 21 by omega] at hs2
        rw [hs2, Bool.and_comm]
  -- 3. L3 chunks `(dpGC q, dpPC q)`
  have vGPC : ∀ q < 5,
      st (dpGC q) = (rangeGP st (dpStart q) (dpLen q - 1)).1 ∧
      st (dpPC q) = (rangeGP st (dpStart q) (dpLen q - 1)).2 := by
    intro q hq
    have hqT := hTree q (List.mem_range.mpr hq)
    have ⟨g0, p0⟩ := vGP9_0 q hq; have ⟨g1, p1⟩ := vGP9_1 q hq; have ⟨g2, p2⟩ := vGP9_2 q hq
    have hc := gp_comb3 st (dpStart q) 8 8 (dpLen q - 19)
    have hlenEq : 8 + 1 + 8 + 1 + (dpLen q - 19) = dpLen q - 1 := by simp [dpLen]; split <;> omega
    rw [hlenEq] at hc
    constructor
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG9 q 0) (dpG9 q 1) (dpP9 q 1) (dpG9 q 2) (dpP9 q 2)
      rw [hLut hqT.1.2, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g0, g1, p1, g2, p2]
      simpa [show dpStart q + 8 + 1 = dpStart q + 9 by omega,
             show dpStart q + 8 + 1 + 8 + 1 = dpStart q + 18 by omega] using hc.1.symm
    · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP9 q 2)
      rw [hLut hqT.2, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p0, p1, p2]
      simpa [show dpStart q + 8 + 1 = dpStart q + 9 by omega,
             show dpStart q + 8 + 1 + 8 + 1 = dpStart q + 18 by omega] using hc.2.symm
  -- 4. `anyGrant = orReq st 127`
  have h01 := gp_split st 0 25 25
  have h02 := gp_split st 0 51 25
  have h03 := gp_split st 0 77 25
  have h04 := gp_split st 0 103 23
  have hAnyEq : st 386 = orReq st 127 := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpPC 0) (dpPC 1) (dpPC 2) (dpPC 3) (dpPC 4)
    rw [hLut hAny, fin_mNand5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, ← not_gp_snd_eq_orReq st 127]
    have p0 : st (dpPC 0) = (rangeGP st 0 25).2 := (vGPC 0 (by omega)).2
    have p1 : st (dpPC 1) = (rangeGP st 26 25).2 := (vGPC 1 (by omega)).2
    have p2 : st (dpPC 2) = (rangeGP st 52 25).2 := (vGPC 2 (by omega)).2
    have p3 : st (dpPC 3) = (rangeGP st 78 25).2 := (vGPC 3 (by omega)).2
    have p4 : st (dpPC 4) = (rangeGP st 104 23).2 := (vGPC 4 (by omega)).2
    rw [p0, p1, p2, p3, p4]
    have s4 : (rangeGP st 0 127).2 = ((rangeGP st 104 23).2 && (rangeGP st 0 103).2) := congrArg Prod.snd h04
    have s3 : (rangeGP st 0 103).2 = ((rangeGP st 78 25).2 && (rangeGP st 0 77).2) := congrArg Prod.snd h03
    have s2 : (rangeGP st 0 77).2 = ((rangeGP st 52 25).2 && (rangeGP st 0 51).2) := congrArg Prod.snd h02
    have s1 : (rangeGP st 0 51).2 = ((rangeGP st 26 25).2 && (rangeGP st 0 25).2) := congrArg Prod.snd h01
    rw [s4, s3, s2, s1]
    simp only [Bool.and_assoc, Bool.and_comm, Bool.and_left_comm]
  -- 5. Ring wrap-around `(dpA q || dpB q) = cyclicCarry st (dpStart q)` for `q = 0..4`
  have vAB : ∀ q < 5, (st (dpA q) || st (dpB q)) = cyclicCarry st (dpStart q) := by
    have c0 : st (dpGC 0) = (rangeGP st 0 25).1 ∧ st (dpPC 0) = (rangeGP st 0 25).2 := vGPC 0 (by omega)
    have c1 : st (dpGC 1) = (rangeGP st 26 25).1 ∧ st (dpPC 1) = (rangeGP st 26 25).2 := vGPC 1 (by omega)
    have c2 : st (dpGC 2) = (rangeGP st 52 25).1 ∧ st (dpPC 2) = (rangeGP st 52 25).2 := vGPC 2 (by omega)
    have c3 : st (dpGC 3) = (rangeGP st 78 25).1 ∧ st (dpPC 3) = (rangeGP st 78 25).2 := vGPC 3 (by omega)
    have c4 : st (dpGC 4) = (rangeGP st 104 23).1 ∧ st (dpPC 4) = (rangeGP st 104 23).2 := vGPC 4 (by omega)
    have hPout : ∀ q < 5, st (dpPout q) = (st (dpPC ((q + 3) % 5)) && st (dpPC ((q + 4) % 5))) := by
      intro q hq
      have hr := hRing q (List.mem_range.mpr hq)
      have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
        tb6 st (dpP9 ((q + 3) % 5) 0) (dpP9 ((q + 3) % 5) 1) (dpP9 ((q + 3) % 5) 2)
               (dpP9 ((q + 4) % 5) 0) (dpP9 ((q + 4) % 5) 1) (dpP9 ((q + 4) % 5) 2)
      rw [hLut hr.1.1, fin_mAnd6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5]
      have h3 := (hTree ((q + 3) % 5) (List.mem_range.mpr (by omega))).2
      have h4 := (hTree ((q + 4) % 5) (List.mem_range.mpr (by omega))).2
      have ⟨hlt3, b0, b1, b2⟩ := tb3 st (dpP9 ((q + 3) % 5) 0) (dpP9 ((q + 3) % 5) 1) (dpP9 ((q + 3) % 5) 2)
      have ⟨hlt4, d0, d1, d2⟩ := tb3 st (dpP9 ((q + 4) % 5) 0) (dpP9 ((q + 4) % 5) 1) (dpP9 ((q + 4) % 5) 2)
      rw [hLut h3, fin_mAnd3 ⟨_, hlt3⟩, b0, b1, b2, hLut h4, fin_mAnd3 ⟨_, hlt4⟩, d0, d1, d2]
      simp only [Bool.and_assoc]
    have hRz : ∀ c, rippleArbCarry st c 0 = c := fun _ => rfl
    have hCyc0 : cyclicCarry st 0 = (rangeGP st 0 127).1 := by
      simp only [cyclicCarry, hRz, wrap_gp]
    have hCyc1 : cyclicCarry st 26 = ((rangeGP st 0 25).1 || ((rangeGP st 0 25).2 && (rangeGP st 0 127).1)) := by
      have h := ripple_gp st (wrapCarry st) 0 25
      simpa only [cyclicCarry, hRz, wrap_gp] using h
    have hCyc2 : cyclicCarry st 52 = ((rangeGP st 0 51).1 || ((rangeGP st 0 51).2 && (rangeGP st 0 127).1)) := by
      have h := ripple_gp st (wrapCarry st) 0 51
      simpa only [cyclicCarry, hRz, wrap_gp] using h
    have hCyc3 : cyclicCarry st 78 = ((rangeGP st 0 77).1 || ((rangeGP st 0 77).2 && (rangeGP st 0 127).1)) := by
      have h := ripple_gp st (wrapCarry st) 0 77
      simpa only [cyclicCarry, hRz, wrap_gp] using h
    have hCyc4 : cyclicCarry st 104 = ((rangeGP st 0 103).1 || ((rangeGP st 0 103).2 && (rangeGP st 0 127).1)) := by
      have h := ripple_gp st (wrapCarry st) 0 103
      simpa only [cyclicCarry, hRz, wrap_gp] using h
    have h01' : rangeGP st 0 51 = ((rangeGP st 26 25).1 || (rangeGP st 26 25).2 && (rangeGP st 0 25).1,
                                    (rangeGP st 26 25).2 && (rangeGP st 0 25).2) := h01
    have h02' : rangeGP st 0 77 = ((rangeGP st 52 25).1 || (rangeGP st 52 25).2 && (rangeGP st 0 51).1,
                                    (rangeGP st 52 25).2 && (rangeGP st 0 51).2) := h02
    have h03' : rangeGP st 0 103 = ((rangeGP st 78 25).1 || (rangeGP st 78 25).2 && (rangeGP st 0 77).1,
                                     (rangeGP st 78 25).2 && (rangeGP st 0 77).2) := h03
    have h04' : rangeGP st 0 127 = ((rangeGP st 104 23).1 || (rangeGP st 104 23).2 && (rangeGP st 0 103).1,
                                     (rangeGP st 104 23).2 && (rangeGP st 0 103).2) := h04
    have h5 := cyclic5_eq (rangeGP st 0 25).1 (rangeGP st 0 25).2 (rangeGP st 26 25).1 (rangeGP st 26 25).2
      (rangeGP st 52 25).1 (rangeGP st 52 25).2 (rangeGP st 78 25).1 (rangeGP st 78 25).2
      (rangeGP st 104 23).1 (rangeGP st 104 23).2
    intro q hq
    have hr := hRing q (List.mem_range.mpr hq)
    have ⟨hltA, a0, a1, a2⟩ := tb3 st (dpGC ((q + 3) % 5)) (dpGC ((q + 4) % 5)) (dpPC ((q + 4) % 5))
    have ⟨hltB, b0, b1, b2, b3, b4, b5⟩ :=
      tb6 st (dpPout q) (dpGC q) (dpGC ((q + 1) % 5)) (dpPC ((q + 1) % 5)) (dpGC ((q + 2) % 5)) (dpPC ((q + 2) % 5))
    rw [hLut hr.1.2, fin_mComb2 ⟨_, hltA⟩, a0, a1, a2,
        hLut hr.2, fin_mComb3P ⟨_, hltB⟩, b0, b1, b2, b3, b4, b5, hPout q hq]
    have hq5 : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 := by omega
    rcases hq5 with rfl | rfl | rfl | rfl | rfl
    · simp only [dpStart, Nat.mul_zero, c0, c1, c2, c3, c4, hCyc0]
      rw [h04', h03', h02', h01']; simpa only [Bool.and_assoc, Bool.or_assoc] using h5.1.symm
    · simp only [dpStart, c0, c1, c2, c3, c4, hCyc1]
      rw [h04', h03', h02', h01']; simpa only [Bool.and_assoc, Bool.or_assoc] using h5.2.1.symm
    · simp only [dpStart, c0, c1, c2, c3, c4, hCyc2]
      rw [h04', h03', h02', h01']; simpa only [Bool.and_assoc, Bool.or_assoc] using h5.2.2.1.symm
    · simp only [dpStart, c0, c1, c2, c3, c4, hCyc3]
      rw [h04', h03', h02', h01']; simpa only [Bool.and_assoc, Bool.or_assoc] using h5.2.2.2.1.symm
    · simp only [dpStart, c0, c1, c2, c3, c4, hCyc4]
      rw [h04', h03', h02', h01']; simpa only [Bool.and_assoc, Bool.or_assoc] using h5.2.2.2.2.symm
  -- 6. Local prefixes `(dpGloc q k, dpPloc q k)` and all 128 grants
  have hGrants : ∀ i < 128, st (258 + i) = (st (130 + i) && (st (2 + i) || cyclicCarry st i)) := by
    intro i hi
    generalize hqDef : min (i / 26) 4 = q
    generalize hkDef : i - dpStart q = k
    have hqLt : q < 5 := by omega
    have hkLt : k < dpLen q := by simp only [dpStart, dpLen] at hkDef ⊢; split <;> omega
    have hiEq : i = dpStart q + k := by simp only [dpStart] at hkDef ⊢; omega
    rw [hiEq]
    have hLG := hLocG q (List.mem_range.mpr hqLt)
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hgl2, hpl2⟩, hgl4⟩, hpl4⟩, hgl5⟩, hpl5⟩,
      hgl6⟩, hpl6⟩, hgl7⟩, hpl7⟩, hgl8⟩, hpl8⟩, hgl10⟩, hpl10⟩, hgl11⟩, hpl11⟩, hgl12⟩, hpl12⟩,
      hgl13⟩, hpl13⟩, hgl14⟩, hpl14⟩, hgl15⟩, hpl15⟩, hgl16⟩, hpl16⟩, hgl17⟩, hpl17⟩,
      hgl18⟩, hpl18⟩, hgl19⟩, hpl19⟩, hgl20⟩, hpl20⟩, hgl21⟩, hpl21⟩, hgl22⟩, hpl22⟩,
      hgl23⟩, hpl23⟩, hEx⟩, hG0⟩, hG1⟩, hGrest⟩ := hLG
    have hAB := vAB q hqLt
    by_cases hk0 : k = 0
    · subst hk0
      have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (rNet (dpStart q)) (pNet (dpStart q)) (dpA q) (dpB q)
      rw [Nat.add_zero, show 258 + dpStart q = gNet (dpStart q) by rfl, hLut hG0, fin_mDpGnt0 ⟨_, hlt⟩,
          a0, a1, a2, a3, Bool.or_assoc, hAB]; rfl
    · by_cases hk1 : k = 1
      · subst hk1
        have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
          tb6 st (rNet (dpStart q + 1)) (pNet (dpStart q + 1)) (rNet (dpStart q)) (pNet (dpStart q)) (dpA q) (dpB q)
        rw [show 258 + (dpStart q + 1) = gNet (dpStart q + 1) by rfl, hLut hG1, fin_mDpGnt1 ⟨_, hlt⟩,
            a0, a1, a2, a3, a4, a5, Bool.or_assoc, hAB]
        simp only [cyclicCarry, pNet, rNet, rippleArbCarry_succ st (wrapCarry st) (dpStart q)]
      · -- `2 ≤ k < dpLen q`: prove `(dpGloc q k, dpPloc q k) = rangeGP st (dpStart q) (k - 1)`
        have hLoc : st (dpGloc q k) = (rangeGP st (dpStart q) (k - 1)).1 ∧
                    st (dpPloc q k) = (rangeGP st (dpStart q) (k - 1)).2 := by
          have ⟨g3_0, p3_0⟩ := vGP3 q hqLt 0 (by omega); have ⟨g3_1, p3_1⟩ := vGP3 q hqLt 1 (by omega)
          have ⟨g3_3, p3_3⟩ := vGP3 q hqLt 3 (by omega); have ⟨g3_4, p3_4⟩ := vGP3 q hqLt 4 (by omega)
          have ⟨g3_6, p3_6⟩ := vGP3 q hqLt 6 (by omega); have ⟨g3_7, p3_7⟩ := vGP3 q hqLt 7 (by omega)
          simp only [Nat.mul_zero, Nat.add_zero] at g3_0 p3_0
          have ⟨g9_0, p9_0⟩ := vGP9_0 q hqLt; have ⟨g9_1, p9_1⟩ := vGP9_1 q hqLt
          have v6 : st (dpGloc q 6) = (rangeGP st (dpStart q) 5).1 ∧ st (dpPloc q 6) = (rangeGP st (dpStart q) 5).2 := by
            have hs := gp_split st (dpStart q) 2 2
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG3 q 0) (dpG3 q 1) (dpP3 q 1)
              rw [hLut hgl6, fin_mComb2 ⟨_, hlt⟩, a0, a1, a2, g3_0, g3_1, p3_1]
              simpa [show dpStart q + 2 + 1 = dpStart q + 3 * 1 by omega] using (congrArg Prod.fst hs).symm
            · have ⟨hlt, a0, a1⟩ := tb2 st (dpP3 q 0) (dpP3 q 1)
              rw [hLut hpl6, fin_mAnd2 ⟨_, hlt⟩, a0, a1, p3_0, p3_1]
              have hs2 := congrArg Prod.snd hs; dsimp only at hs2
              rw [show dpStart q + 2 + 1 = dpStart q + 3 * 1 by omega] at hs2
              rw [hs2, Bool.and_comm]
          have v12 : st (dpGloc q 12) = (rangeGP st (dpStart q) 11).1 ∧ st (dpPloc q 12) = (rangeGP st (dpStart q) 11).2 := by
            have hs := gp_split st (dpStart q) 8 2
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG9 q 0) (dpG3 q 3) (dpP3 q 3)
              rw [hLut hgl12, fin_mComb2 ⟨_, hlt⟩, a0, a1, a2, g9_0, g3_3, p3_3]
              simpa [show dpStart q + 8 + 1 = dpStart q + 3 * 3 by omega] using (congrArg Prod.fst hs).symm
            · have ⟨hlt, a0, a1⟩ := tb2 st (dpP9 q 0) (dpP3 q 3)
              rw [hLut hpl12, fin_mAnd2 ⟨_, hlt⟩, a0, a1, p9_0, p3_3]
              have hs2 := congrArg Prod.snd hs; dsimp only at hs2
              rw [show dpStart q + 8 + 1 = dpStart q + 3 * 3 by omega] at hs2
              rw [hs2, Bool.and_comm]
          have v15 : st (dpGloc q 15) = (rangeGP st (dpStart q) 14).1 ∧ st (dpPloc q 15) = (rangeGP st (dpStart q) 14).2 := by
            have hc := gp_comb3 st (dpStart q) 8 2 2
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG9 q 0) (dpG3 q 3) (dpP3 q 3) (dpG3 q 4) (dpP3 q 4)
              rw [hLut hgl15, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g9_0, g3_3, p3_3, g3_4, p3_4]
              simpa [show dpStart q + 8 + 1 = dpStart q + 3 * 3 by omega,
                     show dpStart q + 8 + 1 + 2 + 1 = dpStart q + 3 * 4 by omega] using hc.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (dpP3 q 3) (dpP3 q 4)
              rw [hLut hpl15, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p9_0, p3_3, p3_4]
              simpa [show dpStart q + 8 + 1 = dpStart q + 3 * 3 by omega,
                     show dpStart q + 8 + 1 + 2 + 1 = dpStart q + 3 * 4 by omega] using hc.2.symm
          have v18 : st (dpGloc q 18) = (rangeGP st (dpStart q) 17).1 ∧ st (dpPloc q 18) = (rangeGP st (dpStart q) 17).2 := by
            have hs := gp_split st (dpStart q) 8 8
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG9 q 0) (dpG9 q 1) (dpP9 q 1)
              rw [hLut hgl18, fin_mComb2 ⟨_, hlt⟩, a0, a1, a2, g9_0, g9_1, p9_1]
              simpa [show dpStart q + 8 + 1 = dpStart q + 9 by omega] using (congrArg Prod.fst hs).symm
            · have ⟨hlt, a0, a1⟩ := tb2 st (dpP9 q 0) (dpP9 q 1)
              rw [hLut hpl18, fin_mAnd2 ⟨_, hlt⟩, a0, a1, p9_0, p9_1]
              have hs2 := congrArg Prod.snd hs; dsimp only at hs2
              rw [show dpStart q + 8 + 1 = dpStart q + 9 by omega] at hs2
              rw [hs2, Bool.and_comm]
          have v21 : st (dpGloc q 21) = (rangeGP st (dpStart q) 20).1 ∧ st (dpPloc q 21) = (rangeGP st (dpStart q) 20).2 := by
            have hc := gp_comb3 st (dpStart q) 8 8 2
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG9 q 0) (dpG9 q 1) (dpP9 q 1) (dpG3 q 6) (dpP3 q 6)
              rw [hLut hgl21, fin_mComb3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g9_0, g9_1, p9_1, g3_6, p3_6]
              simpa [show dpStart q + 8 + 1 = dpStart q + 9 by omega,
                     show dpStart q + 8 + 1 + 8 + 1 = dpStart q + 3 * 6 by omega] using hc.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6)
              rw [hLut hpl21, fin_mAnd3 ⟨_, hlt⟩, a0, a1, a2, p9_0, p9_1, p3_6]
              simpa [show dpStart q + 8 + 1 = dpStart q + 9 by omega,
                     show dpStart q + 8 + 1 + 8 + 1 = dpStart q + 3 * 6 by omega] using hc.2.symm
          have hCases : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨
              k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨ k = 16 ∨ k = 17 ∨
              k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 ∨ k = 22 ∨ k = 23 ∨ k = 24 ∨ k = 25 := by
            simp only [dpLen] at hkLt; split at hkLt <;> omega
          rcases hCases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
              rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · have hgp := gp_2 st (dpStart q)
            constructor
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pNet (dpStart q)) (rNet (dpStart q)) (pNet (dpStart q + 1)) (rNet (dpStart q + 1))
              rw [hLut hgl2, fin_mG2 ⟨_, hlt⟩, a0, a1, a2, a3, hgp]; rfl
            · have ⟨hlt, a0, a1⟩ := tb2 st (rNet (dpStart q)) (rNet (dpStart q + 1))
              rw [hLut hpl2, fin_mNor2 ⟨_, hlt⟩, a0, a1, hgp]; rfl
          · simpa [dpGloc, dpPloc] using And.intro g3_0 p3_0
          · have he := gp_ext1 st (dpStart q) 2
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG3 q 0) (pNet (dpStart q + 3)) (rNet (dpStart q + 3))
              rw [hLut hgl4, fin_mExt1 ⟨_, hlt⟩, a0, a1, a2, g3_0]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1⟩ := tb2 st (dpP3 q 0) (rNet (dpStart q + 3))
              rw [hLut hpl4, fin_mAndNot1 ⟨_, hlt⟩, a0, a1, p3_0]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 2
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpG3 q 0) (pNet (dpStart q + 3)) (rNet (dpStart q + 3)) (pNet (dpStart q + 4)) (rNet (dpStart q + 4))
              rw [hLut hgl5, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g3_0]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP3 q 0) (rNet (dpStart q + 3)) (rNet (dpStart q + 4))
              rw [hLut hpl5, fin_mAndNot2 ⟨_, hlt⟩, a0, a1, a2, p3_0]; simpa [rNet] using he.2.symm
          · apply v6
          · have he := gp_ext1 st (dpStart q) 5
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG3 q 0) (dpG3 q 1) (dpP3 q 1) (pNet (dpStart q + 6)) (rNet (dpStart q + 6))
              rw [hLut hgl7, fin_mComb2Ext1 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
              have h6 := v6.1; have ⟨hlt6, b0, b1, b2⟩ := tb3 st (dpG3 q 0) (dpG3 q 1) (dpP3 q 1)
              rw [hLut hgl6, fin_mComb2 ⟨_, hlt6⟩, b0, b1, b2] at h6
              rw [Bool.or_assoc, h6]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP3 q 0) (dpP3 q 1) (rNet (dpStart q + 6))
              rw [hLut hpl7, fin_mAnd2Not1 ⟨_, hlt⟩, a0, a1, a2]
              have h6 := v6.2; have ⟨hlt6, b0, b1⟩ := tb2 st (dpP3 q 0) (dpP3 q 1)
              rw [hLut hpl6, fin_mAnd2 ⟨_, hlt6⟩, b0, b1] at h6
              rw [h6]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 5
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpGloc q 6) (pNet (dpStart q + 6)) (rNet (dpStart q + 6)) (pNet (dpStart q + 7)) (rNet (dpStart q + 7))
              rw [hLut hgl8, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v6.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP3 q 0) (dpP3 q 1) (rNet (dpStart q + 6)) (rNet (dpStart q + 7))
              rw [hLut hpl8, fin_mAnd2Not2 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h6 := v6.2; have ⟨hlt6, b0, b1⟩ := tb2 st (dpP3 q 0) (dpP3 q 1)
              rw [hLut hpl6, fin_mAnd2 ⟨_, hlt6⟩, b0, b1] at h6
              rw [h6]; simpa [rNet] using he.2.symm
          · simpa [dpGloc, dpPloc] using And.intro g9_0 p9_0
          · have he := gp_ext1 st (dpStart q) 8
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpG9 q 0) (pNet (dpStart q + 9)) (rNet (dpStart q + 9))
              rw [hLut hgl10, fin_mExt1 ⟨_, hlt⟩, a0, a1, a2, g9_0]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1⟩ := tb2 st (dpP9 q 0) (rNet (dpStart q + 9))
              rw [hLut hpl10, fin_mAndNot1 ⟨_, hlt⟩, a0, a1, p9_0]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 8
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpG9 q 0) (pNet (dpStart q + 9)) (rNet (dpStart q + 9)) (pNet (dpStart q + 10)) (rNet (dpStart q + 10))
              rw [hLut hgl11, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, g9_0]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (rNet (dpStart q + 9)) (rNet (dpStart q + 10))
              rw [hLut hpl11, fin_mAndNot2 ⟨_, hlt⟩, a0, a1, a2, p9_0]; simpa [rNet] using he.2.symm
          · apply v12
          · have he := gp_ext1 st (dpStart q) 11
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpG9 q 0) (dpG3 q 3) (dpP3 q 3) (pNet (dpStart q + 12)) (rNet (dpStart q + 12))
              rw [hLut hgl13, fin_mComb2Ext1 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
              have h12 := v12.1; have ⟨hlt12, b0, b1, b2⟩ := tb3 st (dpG9 q 0) (dpG3 q 3) (dpP3 q 3)
              rw [hLut hgl12, fin_mComb2 ⟨_, hlt12⟩, b0, b1, b2] at h12
              rw [Bool.or_assoc, h12]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (dpP3 q 3) (rNet (dpStart q + 12))
              rw [hLut hpl13, fin_mAnd2Not1 ⟨_, hlt⟩, a0, a1, a2]
              have h12 := v12.2; have ⟨hlt12, b0, b1⟩ := tb2 st (dpP9 q 0) (dpP3 q 3)
              rw [hLut hpl12, fin_mAnd2 ⟨_, hlt12⟩, b0, b1] at h12
              rw [h12]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 11
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpGloc q 12) (pNet (dpStart q + 12)) (rNet (dpStart q + 12)) (pNet (dpStart q + 13)) (rNet (dpStart q + 13))
              rw [hLut hgl14, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v12.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP9 q 0) (dpP3 q 3) (rNet (dpStart q + 12)) (rNet (dpStart q + 13))
              rw [hLut hpl14, fin_mAnd2Not2 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h12 := v12.2; have ⟨hlt12, b0, b1⟩ := tb2 st (dpP9 q 0) (dpP3 q 3)
              rw [hLut hpl12, fin_mAnd2 ⟨_, hlt12⟩, b0, b1] at h12
              rw [h12]; simpa [rNet] using he.2.symm
          · apply v15
          · have he := gp_ext1 st (dpStart q) 14
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpGloc q 15) (pNet (dpStart q + 15)) (rNet (dpStart q + 15))
              rw [hLut hgl16, fin_mExt1 ⟨_, hlt⟩, a0, a1, a2, v15.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP9 q 0) (dpP3 q 3) (dpP3 q 4) (rNet (dpStart q + 15))
              rw [hLut hpl16, fin_mAnd3Not1 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h15 := v15.2; have ⟨hlt15, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP3 q 3) (dpP3 q 4)
              rw [hLut hpl15, fin_mAnd3 ⟨_, hlt15⟩, b0, b1, b2] at h15
              rw [h15]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 14
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpGloc q 15) (pNet (dpStart q + 15)) (rNet (dpStart q + 15)) (pNet (dpStart q + 16)) (rNet (dpStart q + 16))
              rw [hLut hgl17, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v15.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpP9 q 0) (dpP3 q 3) (dpP3 q 4) (rNet (dpStart q + 15)) (rNet (dpStart q + 16))
              rw [hLut hpl17, fin_mAnd3Not2 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
              have h15 := v15.2; have ⟨hlt15, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP3 q 3) (dpP3 q 4)
              rw [hLut hpl15, fin_mAnd3 ⟨_, hlt15⟩, b0, b1, b2] at h15
              rw [h15]; simpa [rNet] using he.2.symm
          · apply v18
          · have he := gp_ext1 st (dpStart q) 17
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpGloc q 18) (pNet (dpStart q + 18)) (rNet (dpStart q + 18))
              rw [hLut hgl19, fin_mExt1 ⟨_, hlt⟩, a0, a1, a2, v18.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (rNet (dpStart q + 18))
              rw [hLut hpl19, fin_mAnd2Not1 ⟨_, hlt⟩, a0, a1, a2]
              have h18 := v18.2; have ⟨hlt18, b0, b1⟩ := tb2 st (dpP9 q 0) (dpP9 q 1)
              rw [hLut hpl18, fin_mAnd2 ⟨_, hlt18⟩, b0, b1] at h18
              rw [h18]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 17
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpGloc q 18) (pNet (dpStart q + 18)) (rNet (dpStart q + 18)) (pNet (dpStart q + 19)) (rNet (dpStart q + 19))
              rw [hLut hgl20, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v18.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP9 q 0) (dpP9 q 1) (rNet (dpStart q + 18)) (rNet (dpStart q + 19))
              rw [hLut hpl20, fin_mAnd2Not2 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h18 := v18.2; have ⟨hlt18, b0, b1⟩ := tb2 st (dpP9 q 0) (dpP9 q 1)
              rw [hLut hpl18, fin_mAnd2 ⟨_, hlt18⟩, b0, b1] at h18
              rw [h18]; simpa [rNet] using he.2.symm
          · apply v21
          · have he := gp_ext1 st (dpStart q) 20
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpGloc q 21) (pNet (dpStart q + 21)) (rNet (dpStart q + 21))
              rw [hLut hgl22, fin_mExt1 ⟨_, hlt⟩, a0, a1, a2, v21.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6) (rNet (dpStart q + 21))
              rw [hLut hpl22, fin_mAnd3Not1 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h21 := v21.2; have ⟨hlt21, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6)
              rw [hLut hpl21, fin_mAnd3 ⟨_, hlt21⟩, b0, b1, b2] at h21
              rw [h21]; simpa [rNet] using he.2.symm
          · have he := gp_ext2 st (dpStart q) 20
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpGloc q 21) (pNet (dpStart q + 21)) (rNet (dpStart q + 21)) (pNet (dpStart q + 22)) (rNet (dpStart q + 22))
              rw [hLut hgl23, fin_mExt2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v21.1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ :=
                tb5 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6) (rNet (dpStart q + 21)) (rNet (dpStart q + 22))
              rw [hLut hpl23, fin_mAnd3Not2 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
              have h21 := v21.2; have ⟨hlt21, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6)
              rw [hLut hpl21, fin_mAnd3 ⟨_, hlt21⟩, b0, b1, b2] at h21
              rw [h21]; simpa [rNet] using he.2.symm
          · have hq4 : q < 4 := by simp only [dpLen] at hkLt; split at hkLt <;> omega
            simp only [hq4, ↓reduceIte, Bool.and_eq_true] at hEx
            have hs := gp_split st (dpStart q) 20 2
            constructor
            · have ⟨hlt, a0, a1, a2⟩ := tb3 st (dpGloc q 21) (dpG3 q 7) (dpP3 q 7)
              rw [hLut hEx.1.1.1, fin_mComb2 ⟨_, hlt⟩, a0, a1, a2, v21.1, g3_7, p3_7]
              simpa [show dpStart q + 20 + 1 = dpStart q + 3 * 7 by omega] using (congrArg Prod.fst hs).symm
            · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6) (dpP3 q 7)
              rw [hLut hEx.1.1.2, fin_mAnd4 ⟨_, hlt⟩, a0, a1, a2, a3]
              have h21 := v21.2; have ⟨hlt21, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6)
              rw [hLut hpl21, fin_mAnd3 ⟨_, hlt21⟩, b0, b1, b2] at h21
              rw [h21, p3_7]; have hs2 := congrArg Prod.snd hs; dsimp only at hs2
              rw [show dpStart q + 20 + 1 = dpStart q + 3 * 7 by omega] at hs2
              rw [hs2, Bool.and_comm]
          · have hq4 : q < 4 := by simp only [dpLen] at hkLt; split at hkLt <;> omega
            simp only [hq4, ↓reduceIte, Bool.and_eq_true] at hEx
            have he := gp_ext1 st (dpStart q) 23
            have hs := gp_split st (dpStart q) 20 2
            constructor
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpGloc q 21) (dpG3 q 7) (dpP3 q 7) (pNet (dpStart q + 24)) (rNet (dpStart q + 24))
              rw [hLut hEx.1.2, fin_mComb2Ext1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, v21.1, g3_7, p3_7]
              have hs1 := congrArg Prod.fst hs; dsimp only at hs1
              rw [show dpStart q + 20 + 1 = dpStart q + 3 * 7 by omega] at hs1
              rw [Bool.or_assoc, ← hs1]; simpa [pNet, rNet] using he.1.symm
            · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6) (dpP3 q 7) (rNet (dpStart q + 24))
              rw [hLut hEx.2, fin_mAnd4Not1 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
              have h21 := v21.2; have ⟨hlt21, b0, b1, b2⟩ := tb3 st (dpP9 q 0) (dpP9 q 1) (dpP3 q 6)
              rw [hLut hpl21, fin_mAnd3 ⟨_, hlt21⟩, b0, b1, b2] at h21
              rw [h21, p3_7]; have hs2 := congrArg Prod.snd hs; dsimp only at hs2
              rw [show dpStart q + 20 + 1 = dpStart q + 3 * 7 by omega] at hs2
              rw [Bool.and_comm (rangeGP st (dpStart q) 20).2, ← hs2]; simpa [rNet] using he.2.symm
        have hGk := hGrest (k - 2) (List.mem_range.mpr (by omega))
        rw [show k - 2 + 2 = k by omega] at hGk
        have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ :=
          tb6 st (rNet (dpStart q + k)) (pNet (dpStart q + k)) (dpGloc q k) (dpPloc q k) (dpA q) (dpB q)
        rw [show 258 + (dpStart q + k) = gNet (dpStart q + k) by rfl, hLut hGk, fin_mDpGntLoc ⟨_, hlt⟩,
            a0, a1, a2, a3, a4, a5, hLoc.1, hLoc.2, hAB]
        have hrip := ripple_gp st (wrapCarry st) (dpStart q) (k - 1)
        rw [show dpStart q + (k - 1) + 1 = dpStart q + k by omega] at hrip
        simp only [cyclicCarry, pNet, rNet, hrip, Bool.or_assoc]
  refine ⟨hGrants, hAnyEq⟩

private theorem epfl_arbiter_depth_spec (env : NetEnv) (hv : epfl_arbiter_depth_opt.valid env)
    (p : Port) (hp : p ∈ epfl_arbiter_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = arbiterPortSpec p (env t) := by
  have hCore := arb_depth_core (env t) (buildOutCellTrie 10 epfl_arbiter_depth_opt.cells)
    (fun h => checkLut_sound hv h t) arb_depth_struct_ok
  apply arbiter_portSpec_of_outputs env t p hp hCore.1 hCore.2

/-! ## 7. End-to-End Unconditional `≃_sync` Theorems Against `epfl_arbiter_ref` -/

set_option maxRecDepth 65536 in
private def arbiter_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_arbiter_size_opt)

set_option maxRecDepth 65536 in
private def arbiter_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_arbiter_depth_opt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem epfl_arbiter_size_dag_ok : checkCombDag 10 epfl_arbiter_size_opt arbiter_size_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem epfl_arbiter_depth_dag_ok : checkCombDag 10 epfl_arbiter_depth_opt arbiter_depth_topo = true := by decide

private theorem arbiter_size_ports_eq : epfl_arbiter_opt.ports = epfl_arbiter_size_opt.ports := by rfl
private theorem arbiter_depth_ports_eq : epfl_arbiter_opt.ports = epfl_arbiter_depth_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem arbiter_opt_inputs_present :
    (List.range 256).all (fun i => epfl_arbiter_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem arbiter_spec_dep (p : Port) (hp : p ∈ epfl_arbiter_opt.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_arbiter_opt.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    arbiterPortSpec p st₁ = arbiterPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp arbiter_opt_inputs_present
  have hbit : ∀ i < 256, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hRip : ∀ c0 n, n ≤ 128 → rippleArbCarry st₁ c0 n = rippleArbCarry st₂ c0 n := by
    intro c0 n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [rippleArbCarry]
      have hr : st₁ (130 + n) = st₂ (130 + n) := by
        simpa [show 2 + (128 + n) = 130 + n by omega] using hbit (128 + n) (by omega)
      rw [hbit n (by omega), hr, ih (by omega)]
  have hWrap : wrapCarry st₁ = wrapCarry st₂ := hRip false 128 (by omega)
  have hCyc : ∀ n ≤ 128, cyclicCarry st₁ n = cyclicCarry st₂ n := by
    intro n hn
    simp only [cyclicCarry, hWrap]
    apply hRip (wrapCarry st₂) n hn
  have hOr : ∀ n < 128, orReq st₁ n = orReq st₂ n := by
    intro n hn
    induction n with
    | zero => simpa [orReq] using hbit 128 (by omega)
    | succ n ih =>
      simp only [orReq]
      have hr : st₁ (131 + n) = st₂ (131 + n) := by
        simpa [show 2 + (129 + n) = 131 + n by omega] using hbit (129 + n) (by omega)
      rw [ih (by omega), hr]
  clear hAll hIn hRip hWrap
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [arbiterPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [arbiterPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [arbiterPortSpec]
      | nil =>
        simp only [arbiterPortSpec, arbiterOutBitVal]
        by_cases h1 : 258 ≤ nid ∧ nid < 386
        · have hp' := hbit (nid - 258) (by omega)
          have hr' : st₁ (130 + (nid - 258)) = st₂ (130 + (nid - 258)) := by
            simpa [show 2 + (128 + (nid - 258)) = 130 + (nid - 258) by omega] using
              hbit (128 + (nid - 258)) (by omega)
          have hc' := hCyc (nid - 258) (by omega)
          simp [h1.1, h1.2, hp', hr', hc']
        · by_cases h2 : nid = 386
          · subst h2; simp [hOr 127 (by omega)]
          · simp [h1, h2]

/-- **Main Size-Mode Theorem (`epfl_arbiter_size_syncEquiv`):**
    The canonical 128-bit cyclic round-robin priority arbiter (`epfl_arbiter_ref`) and
    our `256`-`$lut` half-bit staggered ripple Size-mode netlist (`epfl_arbiter_size_opt`,
    beating the 2026 Size WR `259` by `3` LUT-6s!) are unconditionally synchronously
    equivalent (`≃_sync`) over all `2²⁵⁶` inputs. -/
theorem epfl_arbiter_size_syncEquiv :
    epfl_arbiter_ref.toStreamModule ≃_sync epfl_arbiter_size_opt.toStreamModule :=
  syncEquiv_trans epfl_arbiter_syncEquiv
    (combDag_syncEquiv_of_valid_spec arbiterPortSpec arbiter_size_ports_eq
      epfl_arbiter_opt_dag_ok epfl_arbiter_size_dag_ok arbiter_spec_dep
      epfl_arbiter_opt_spec epfl_arbiter_size_spec)

/-- **Main Depth-Mode Theorem (`epfl_arbiter_depth_syncEquiv`):**
    The canonical 128-bit cyclic round-robin priority arbiter (`epfl_arbiter_ref`) and
    our `488`-`$lut` / `5`-level 5-chunk cyclic-absorption Depth-mode netlist
    (`epfl_arbiter_depth_opt`, tying 2026 Depth WR `5` levels!) are unconditionally
    synchronously equivalent (`≃_sync`) over all `2²⁵⁶` inputs. -/
theorem epfl_arbiter_depth_syncEquiv :
    epfl_arbiter_ref.toStreamModule ≃_sync epfl_arbiter_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_arbiter_syncEquiv
    (combDag_syncEquiv_of_valid_spec arbiterPortSpec arbiter_depth_ports_eq
      epfl_arbiter_opt_dag_ok epfl_arbiter_depth_dag_ok arbiter_spec_dep
      epfl_arbiter_opt_spec epfl_arbiter_depth_spec)

#print axioms epfl_arbiter_size_syncEquiv
#print axioms epfl_arbiter_depth_syncEquiv

end Graphiti.RTLIL.EpflArbiterSizeDepthOpt
