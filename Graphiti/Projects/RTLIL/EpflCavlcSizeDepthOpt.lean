/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflCtrlSizeDepthOpt

/-!
# Verified Native `$lut` Size & Depth Optimization on EPFL Benchmark `cavlc`

- **Benchmark:** EPFL Random/Control `cavlc` (`10` inputs: `totalcoeffs[4:0]`, `ctable[2:0]`,
  `trailingones[1:0]`; `11` outputs: `coeff_token[5:0]`, `ctoken_len[4:0]`; `1,600` RTLIL cells;
  Yosys+ABC: `122/4` direct, `124/4` agg, `65/3` balanced).
- **2026 EPFL World Records:** Size `46/6`, Depth `54/3`.
- **Verified Native `$lut` Optimizations:**
  1. **Size Mode (`epfl_cavlc_size_opt`):** **`49` native `$lut` cells (`WIDTH ≤ 6`), `5` levels**
     — `73` fewer LUT-6s than `cavlc_base` (`122/4`), `16` fewer LUT-6s than balanced (`65/3`),
     and `1` level shallower than the 2026 EPFL Size World Record (`46/6`).
     Uses a zero-conflict `5`-LUT front-end compressor `(tc[4:0], tr[1:0]) → Z[5:0]` (with
     `z1 := tc[1]` free), joint `4`-LUT `D23/L3` encoding absorbing `diff23` into `ctoken_len[2]`,
     shared `Z`-pool reuse across `T3`, `L1`, `L0`, `T0`, `T1` (with raw `tr[1]` DSATUR 8-coloring),
     and `tc[0]` don't-care folding on `coeff_token[2]`.
  2. **Depth Mode (`epfl_cavlc_depth_opt`):** **`54` native `$lut` cells (`WIDTH ≤ 6`), `3` levels**
     — **matching the 2026 EPFL Depth World Record (`54/3`) exactly!** (`68` fewer LUT-6s and `1`
     level shallower than `cavlc_base` `122/4`; `11` fewer LUT-6s than balanced `65/3`.)
     Combines `3` shared high-table encoders `(h0, h1, h2)` with `L4/L3/L2` bucket sharing,
     level-2 XOR class reductions (`L1_e ⊕ L4`, `L0_no3 ⊕ L4 ⊕ L3`, `T3_13 ⊕ T4`), `tc[0]`
     don't-care folding on `T2`, `ct[2:0]` direct `T_i_B` addressing eliminating `is_tc16_ct3`,
     and a shared LO-bit between `L0` and `T2`.
- **Formal Proof:** Unconditional `epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_size_opt.toStreamModule`
  and `epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_depth_opt.toStreamModule` directly against
  `cavlc_base.json` via `combDag_syncEquiv_bitParallelLut` over all `2^10 = 1,024` input vectors,
  with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflCavlcSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflCtrlSizeDepthOpt

/-! ## 1. Ingestion of Real EPFL `cavlc` RTLIL JSON -/

set_option maxRecDepth 65536 in
def epfl_cavlc_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/cavlc_base.json" "top"

#guard epfl_cavlc_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_cavlc_base == true
#guard moduleHasNoXZ epfl_cavlc_base == true
#guard parseYosysModule epfl_cavlc_base.toJsonString "top" == .ok epfl_cavlc_base

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

/-! ## 2. Native `$lut` Size Mode (`49` LUT-6s, `5` Levels) -/

def optimizeEpflCavlcSizeLut (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let tc (i : Nat) : Bit := portBitOrZero m s!"totalcoeffs[{i}]"
  let ct (i : Nat) : Bit := portBitOrZero m s!"ctable[{i}]"
  let tr (i : Nat) : Bit := portBitOrZero m s!"trailingones[{i}]"
  let tk (i : Nat) : Bit := portBitOrZero m s!"coeff_token[{i}]"
  let ln (i : Nat) : Bit := portBitOrZero m s!"ctoken_len[{i}]"
  let w_z3 : Bit := .net baseId
  let w_z2 : Bit := .net (baseId + 1)
  let w_z0 : Bit := .net (baseId + 2)
  let w_z5 : Bit := .net (baseId + 3)
  let w_z4 : Bit := .net (baseId + 4)
  let w_is_ct3 : Bit := .net (baseId + 5)
  let w_zd0 : Bit := .net (baseId + 6)
  let w_zd1 : Bit := .net (baseId + 7)
  let w_zl3_0 : Bit := .net (baseId + 8)
  let w_zl3_1 : Bit := .net (baseId + 9)
  let w_zt30_0 : Bit := .net (baseId + 10)
  let w_t3_02 : Bit := .net (baseId + 11)
  let w_zt31_0 : Bit := .net (baseId + 12)
  let w_t3_13 : Bit := .net (baseId + 13)
  let w_zl1e_0 : Bit := .net (baseId + 14)
  let w_zl1e_1 : Bit := .net (baseId + 15)
  let w_l1_e : Bit := .net (baseId + 16)
  let w_l1_ct1 : Bit := .net (baseId + 17)
  let w_zl0e_0 : Bit := .net (baseId + 18)
  let w_zl0e_1 : Bit := .net (baseId + 19)
  let w_zl0e_2 : Bit := .net (baseId + 20)
  let w_l0_e : Bit := .net (baseId + 21)
  let w_l0_ct1 : Bit := .net (baseId + 22)
  let w_zt2a_0 : Bit := .net (baseId + 23)
  let w_zt2a_1 : Bit := .net (baseId + 24)
  let w_zt2a_2 : Bit := .net (baseId + 25)
  let w_t2_0123 : Bit := .net (baseId + 26)
  let w_t2_c4 : Bit := .net (baseId + 27)
  let w_zt0a_0 : Bit := .net (baseId + 28)
  let w_zt0a_1 : Bit := .net (baseId + 29)
  let w_zt0a_2 : Bit := .net (baseId + 30)
  let w_t0_0123 : Bit := .net (baseId + 31)
  let w_t0_c4 : Bit := .net (baseId + 32)
  let w_zt1a_0 : Bit := .net (baseId + 33)
  let w_zt1a_1 : Bit := .net (baseId + 34)
  let w_zt1a_2 : Bit := .net (baseId + 35)
  let w_t1_0123 : Bit := .net (baseId + 36)
  let w_t1_c4 : Bit := .net (baseId + 37)
  let cs : List Cell :=
    [ mkLutCell "$lut_s_00_z3" 0x2 [tc 3, tc 4] w_z3,
      mkLutCell "$lut_s_01_z2" 0x2 [tc 2, tc 4] w_z2,
      mkLutCell "$lut_s_02_z0" 0x0000aaa80001aaaa [tc 0, tc 1, tc 2, tc 3, tc 4, tr 1] w_z0,
      mkLutCell "$lut_s_03_z5" 0xcccdfffccccd0000 [tc 0, tc 1, tc 2, tc 3, tc 4, tr 1] w_z5,
      mkLutCell "$lut_s_04_z4" 0xf8a802fe [tr 0, tr 1, tc 4, tc 1, w_z5] w_z4,
      mkLutCell "$lut_s_05_is_ct3" 0x08 [ct 0, ct 1, ct 2] w_is_ct3,
      mkLutCell "$lut_s_06_coeff_token_4_" 0x00000002a802a800 [w_is_ct3, tc 0, tc 1, tc 2, tc 3, tc 4] (tk 4),
      mkLutCell "$lut_s_07_coeff_token_5_" 0x00000002aaa80000 [w_is_ct3, tc 0, tc 1, tc 2, tc 3, tc 4] (tk 5),
      mkLutCell "$lut_s_08_zd0" 0x03fc00fc007f003f [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zd0,
      mkLutCell "$lut_s_09_zd1" 0x0c000304038201c1 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zd1,
      mkLutCell "$lut_s_10_zl3_0" 0x79c03c303e381f0c [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl3_0,
      mkLutCell "$lut_s_11_zl3_1" 0x8203c0d3c050e030 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl3_1,
      mkLutCell "$lut_s_12_ctoken_len_4_" 0x00000004 [w_zd0, w_zl3_1, ct 0, ct 1, ct 2] (ln 4),
      mkLutCell "$lut_s_13_ctoken_len_3_" 0x00000080001435ad [w_zd0, w_zl3_0, w_zl3_1, ct 0, ct 1, ct 2] (ln 3),
      mkLutCell "$lut_s_14_ctoken_len_2_" 0x5555551555540626 [ln 3, w_zd0, w_zd1, ct 0, ct 1, ct 2] (ln 2),
      mkLutCell "$lut_s_15_zt30_0" 0x8005800020018000 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt30_0,
      mkLutCell "$lut_s_16_t3_02" 0x00db0c0b [w_z3, w_z5, w_zd0, w_zt30_0, ct 1] w_t3_02,
      mkLutCell "$lut_s_17_zt31_0" 0xc773043b44ba0430 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt31_0,
      mkLutCell "$lut_s_18_t3_13" 0x9b89c42b [w_z0, tc 1, w_zd0, w_zt31_0, ct 1] w_t3_13,
      mkLutCell "$lut_s_19_coeff_token_3_" 0x00ca [w_t3_02, w_t3_13, ct 0, ct 2] (tk 3),
      mkLutCell "$lut_s_20_zl1e_0" 0x3bf43cec3e6d1e32 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl1e_0,
      mkLutCell "$lut_s_21_zl1e_1" 0x4130001c00360000 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl1e_1,
      mkLutCell "$lut_s_22_l1_e" 0xaeefa4ef0429a660 [w_zd0, w_zl3_0, w_zl1e_0, w_zl1e_1, ct 1, ct 2] w_l1_e,
      mkLutCell "$lut_s_23_l1_ct1" 0x0dc7833fc33b818f [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_l1_ct1,
      mkLutCell "$lut_s_24_ctoken_len_1_" 0xaaeafaca [w_l1_e, w_l1_ct1, ct 0, ct 1, ct 2] (ln 1),
      mkLutCell "$lut_s_25_zl0e_0" 0xbc57ff6bff13fae6 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl0e_0,
      mkLutCell "$lut_s_26_zl0e_1" 0x25043338393d1cf0 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl0e_1,
      mkLutCell "$lut_s_27_zl0e_2" 0xdbf3ccc7c6fae700 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zl0e_2,
      mkLutCell "$lut_s_28_l0_e" 0xff78cc99 [w_zl0e_0, w_zl0e_1, w_zl0e_2, ct 1, ct 2] w_l0_e,
      mkLutCell "$lut_s_29_l0_ct1" 0xef2473a433a571c8 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_l0_ct1,
      mkLutCell "$lut_s_30_ctoken_len_0_" 0xaafa0aca [w_l0_e, w_l0_ct1, ct 0, ct 1, ct 2] (ln 0),
      mkLutCell "$lut_s_31_zt2a_0" 0x371b154435445590 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt2a_0,
      mkLutCell "$lut_s_32_zt2a_1" 0xd64e2b48d545b812 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt2a_1,
      mkLutCell "$lut_s_33_zt2a_2" 0x693d7e838b8940e0 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt2a_2,
      mkLutCell "$lut_s_34_t2_0123" 0x6dfe4a5d4dc20b72 [w_zl3_0, w_zt2a_0, w_zt2a_1, w_zt2a_2, ct 0, ct 1] w_t2_0123,
      mkLutCell "$lut_s_35_t2_c4" 0x0008000000040006 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_t2_c4,
      mkLutCell "$lut_s_36_coeff_token_2_" 0x000a0aca0a0a0a8a [w_t2_0123, w_t2_c4, ct 2, ct 0, ct 1, tc 0] (tk 2),
      mkLutCell "$lut_s_37_zt0a_0" 0xffe3fdf5dffaee76 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt0a_0,
      mkLutCell "$lut_s_38_zt0a_1" 0x7febc2089ffc18a8 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt0a_1,
      mkLutCell "$lut_s_39_zt0a_2" 0x8158000260000100 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt0a_2,
      mkLutCell "$lut_s_40_t0_0123" 0xaaa983652935225d [w_z4, w_zt0a_0, w_zt0a_1, w_zt0a_2, ct 0, ct 1] w_t0_0123,
      mkLutCell "$lut_s_41_t0_c4" 0x00080004001a000b [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_t0_c4,
      mkLutCell "$lut_s_42_coeff_token_0_" 0x0a0a0aca [w_t0_0123, w_t0_c4, ct 2, ct 0, ct 1] (tk 0),
      mkLutCell "$lut_s_43_zt1a_0" 0x000c00061fd10e34 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt1a_0,
      mkLutCell "$lut_s_44_zt1a_1" 0xc011021fbfd68716 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt1a_1,
      mkLutCell "$lut_s_45_zt1a_2" 0x3fda3de2c028f8e8 [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_zt1a_2,
      mkLutCell "$lut_s_46_t1_0123" 0x2aa3247341d33d40 [tr 1, w_zt1a_0, w_zt1a_1, w_zt1a_2, ct 0, ct 1] w_t1_0123,
      mkLutCell "$lut_s_47_t1_c4" 0x00000018001c001a [w_z0, tc 1, w_z2, w_z3, w_z4, w_z5] w_t1_c4,
      mkLutCell "$lut_s_48_coeff_token_1_" 0x0a0a0aca [w_t1_0123, w_t1_c4, ct 2, ct 0, ct 1] (tk 1) ]
  { m with
    cells    := sortCellsByName cs
    netnames := [] }

/-! ## 3. Native `$lut` Depth Mode (`54` LUT-6s, `3` Levels — Matches 2026 WR `54/3`!) -/

def optimizeEpflCavlcDepthLut (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let tc (i : Nat) : Bit := portBitOrZero m s!"totalcoeffs[{i}]"
  let ct (i : Nat) : Bit := portBitOrZero m s!"ctable[{i}]"
  let tr (i : Nat) : Bit := portBitOrZero m s!"trailingones[{i}]"
  let tk (i : Nat) : Bit := portBitOrZero m s!"coeff_token[{i}]"
  let ln (i : Nat) : Bit := portBitOrZero m s!"ctoken_len[{i}]"
  let w_h0 : Bit := .net baseId
  let w_h1 : Bit := .net (baseId + 1)
  let w_h2 : Bit := .net (baseId + 2)
  let w_is_ct3 : Bit := .net (baseId + 3)
  let w_l0 : Bit := .net (baseId + 4)
  let w_l1 : Bit := .net (baseId + 5)
  let w_l2 : Bit := .net (baseId + 6)
  let w_l3 : Bit := .net (baseId + 7)
  let w_diff23 : Bit := .net (baseId + 8)
  let w_tc_z : Bit := .net (baseId + 9)
  let w_sh_l0_t2 : Bit := .net (baseId + 10)
  let w_t0a_0 : Bit := .net (baseId + 11)
  let w_t0a_1 : Bit := .net (baseId + 12)
  let w_t0a_2 : Bit := .net (baseId + 13)
  let w_t0_0123 : Bit := .net (baseId + 14)
  let w_t1a_0 : Bit := .net (baseId + 15)
  let w_t1a_1 : Bit := .net (baseId + 16)
  let w_t1a_2 : Bit := .net (baseId + 17)
  let w_t1_0123 : Bit := .net (baseId + 18)
  let w_t2a_0 : Bit := .net (baseId + 19)
  let w_t2a_1 : Bit := .net (baseId + 20)
  let w_t2a_2 : Bit := .net (baseId + 21)
  let w_t2_0123 : Bit := .net (baseId + 22)
  let w_l1e_0 : Bit := .net (baseId + 23)
  let w_l1e_1 : Bit := .net (baseId + 24)
  let w_l1e_2 : Bit := .net (baseId + 25)
  let w_l1_e : Bit := .net (baseId + 26)
  let w_l1_ct1 : Bit := .net (baseId + 27)
  let w_l0h_0 : Bit := .net (baseId + 28)
  let w_l0h_1 : Bit := .net (baseId + 29)
  let w_l0h_2 : Bit := .net (baseId + 30)
  let w_l0_g0 : Bit := .net (baseId + 31)
  let w_l0_g1 : Bit := .net (baseId + 32)
  let w_t30_0 : Bit := .net (baseId + 33)
  let w_t3_02 : Bit := .net (baseId + 34)
  let w_t31_0 : Bit := .net (baseId + 35)
  let w_t3_13 : Bit := .net (baseId + 36)
  let w_t0b_0 : Bit := .net (baseId + 37)
  let w_t0_B : Bit := .net (baseId + 38)
  let w_t1b_0 : Bit := .net (baseId + 39)
  let w_t1_B : Bit := .net (baseId + 40)
  let w_t2b_0 : Bit := .net (baseId + 41)
  let w_t2_B : Bit := .net (baseId + 42)
  let cs : List Cell :=
    [ mkLutCell "$lut_d_00_h0" 0x012a [tc 4, ct 0, ct 1, ct 2] w_h0,
      mkLutCell "$lut_d_01_h1" 0xe [ct 0, ct 2] w_h1,
      mkLutCell "$lut_d_02_h2" 0xe [ct 1, ct 2] w_h2,
      mkLutCell "$lut_d_03_is_ct3" 0x08 [ct 0, ct 1, ct 2] w_is_ct3,
      mkLutCell "$lut_d_04_coeff_token_4_" 0x00000002a802a800 [w_is_ct3, tc 0, tc 1, tc 2, tc 3, tc 4] (tk 4),
      mkLutCell "$lut_d_05_coeff_token_5_" 0x00000002aaa80000 [w_is_ct3, tc 0, tc 1, tc 2, tc 3, tc 4] (tk 5),
      mkLutCell "$lut_d_06_l0" 0xf9fefc2efe2eff0e [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l0,
      mkLutCell "$lut_d_07_l1" 0xfe00ffd0ffd0fff0 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l1,
      mkLutCell "$lut_d_08_l2" 0x81c0c030c038e00c [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l2,
      mkLutCell "$lut_d_09_l3" 0xf401ff05fd83fec0 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l3,
      mkLutCell "$lut_d_10_ctoken_len_4_" 0x0000000000000180 [w_l0, w_l1, w_l2, w_h0, w_h1, w_h2] (ln 4),
      mkLutCell "$lut_d_11_ctoken_len_3_" 0x40000188018c006c [w_l0, w_l1, w_l2, w_h0, w_h1, w_h2] (ln 3),
      mkLutCell "$lut_d_12_diff23" 0x2100000011a111e9 [w_l0, w_l1, w_l3, w_h0, w_h1, w_h2] w_diff23,
      mkLutCell "$lut_d_13_ctoken_len_2_" 0x9 [ln 3, w_diff23] (ln 2),
      mkLutCell "$lut_d_14_tc_z" 0x0001 [tc 0, tc 1, tc 2, tc 3] w_tc_z,
      mkLutCell "$lut_d_15_sh_l0_t2" 0x102a9be66514056d [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_sh_l0_t2,
      mkLutCell "$lut_d_16_t0a_0" 0xffe0fdf7dffaee76 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t0a_0,
      mkLutCell "$lut_d_17_t0a_1" 0x7fe8c2089ffc18a8 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t0a_1,
      mkLutCell "$lut_d_18_t0a_2" 0x8158000360000100 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t0a_2,
      mkLutCell "$lut_d_19_t0_0123" 0xaaa983652935225d [tr 0, w_t0a_0, w_t0a_1, w_t0a_2, ct 0, ct 1] w_t0_0123,
      mkLutCell "$lut_d_20_t1a_0" 0x3fc83de4e02ef1ca [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t1a_0,
      mkLutCell "$lut_d_21_t1a_1" 0xffd03ff85ff976dc [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t1a_1,
      mkLutCell "$lut_d_22_t1a_2" 0x0038c00080018820 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t1a_2,
      mkLutCell "$lut_d_23_t1_0123" 0x2aa92335025d2d50 [tr 1, w_t1a_0, w_t1a_1, w_t1a_2, ct 0, ct 1] w_t1_0123,
      mkLutCell "$lut_d_24_t2a_0" 0x37877f5784e70710 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t2a_0,
      mkLutCell "$lut_d_25_t2a_1" 0x40b25bf250b652ec [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t2a_1,
      mkLutCell "$lut_d_26_t2a_2" 0x504f2a03c5030800 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t2a_2,
      mkLutCell "$lut_d_27_t2_0123" 0x3bfc628f0af421e5 [w_sh_l0_t2, w_t2a_0, w_t2a_1, w_t2a_2, ct 0, ct 1] w_t2_0123,
      mkLutCell "$lut_d_28_l1e_0" 0xfb37fcdffe75fe32 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l1e_0,
      mkLutCell "$lut_d_29_l1e_1" 0x3d303f0c3fa41ecc [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l1e_1,
      mkLutCell "$lut_d_30_l1e_2" 0x0000001000120000 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l1e_2,
      mkLutCell "$lut_d_31_l1_e" 0x3f3f3f0f3f063f1a [w_l1e_0, w_l1e_1, w_l1e_2, tc 4, ct 1, ct 2] w_l1_e,
      mkLutCell "$lut_d_32_l1_ct1" 0x0dc7833fc33b818f [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l1_ct1,
      mkLutCell "$lut_d_33_ctoken_len_1_" 0x00000000afaaacaa [w_l1_e, w_l1_ct1, w_h0, w_h1, w_h2, ln 4] (ln 1),
      mkLutCell "$lut_d_34_l0h_0" 0x23d53781b1b79358 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l0h_0,
      mkLutCell "$lut_d_35_l0h_1" 0xdd47dfbbe739e3e0 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l0h_1,
      mkLutCell "$lut_d_36_l0h_2" 0xbaf2f8de7ece7c00 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_l0h_2,
      mkLutCell "$lut_d_37_l0_g0" 0xfcffff4eff1affca [w_l0h_0, w_l0h_1, w_l0h_2, w_h0, w_h1, w_h2] w_l0_g0,
      mkLutCell "$lut_d_38_l0_g1" 0xdcffff6cff76ff51 [w_l0h_0, w_l0h_1, w_l0h_2, w_h0, w_h1, w_h2] w_l0_g1,
      mkLutCell "$lut_d_39_ctoken_len_0_" 0x0000001b000000e4 [w_sh_l0_t2, w_l0_g0, w_l0_g1, w_is_ct3, ln 4, ln 3] (ln 0),
      mkLutCell "$lut_d_40_t30_0" 0x85f9832c218180c0 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t30_0,
      mkLutCell "$lut_d_41_t3_02" 0x000038f50200b0c0 [tr 1, w_l0, w_l1, w_t30_0, tc 4, ct 1] w_t3_02,
      mkLutCell "$lut_d_42_t31_0" 0xfec23d8a7d8a3d00 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t31_0,
      mkLutCell "$lut_d_43_t3_13" 0x0000787800007d82 [tc 0, tc 1, tc 2, w_t31_0, tc 4, ct 1] w_t3_13,
      mkLutCell "$lut_d_44_coeff_token_3_" 0x003000ca [w_t3_02, w_t3_13, ct 0, ct 2, tk 4] (tk 3),
      mkLutCell "$lut_d_45_t0b_0" 0xfff6fffbffe4fff4 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t0b_0,
      mkLutCell "$lut_d_46_t0_B" 0x0000000708444440 [tr 0, w_tc_z, w_t0b_0, ct 0, ct 1, ct 2] w_t0_B,
      mkLutCell "$lut_d_47_coeff_token_0_" 0x0cca [w_t0_0123, w_t0_B, tc 4, ct 2] (tk 0),
      mkLutCell "$lut_d_48_t1b_0" 0x0001ffe7001cffe4 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t1b_0,
      mkLutCell "$lut_d_49_t1_B" 0x00000021c0c00c08 [tr 0, w_tc_z, w_t1b_0, ct 0, ct 1, ct 2] w_t1_B,
      mkLutCell "$lut_d_50_coeff_token_1_" 0x0cca [w_t1_0123, w_t1_B, tc 4, ct 2] (tk 1),
      mkLutCell "$lut_d_51_t2b_0" 0x0009fffe0004fff8 [tc 0, tc 1, tc 2, tc 3, tr 0, tr 1] w_t2b_0,
      mkLutCell "$lut_d_52_t2_B" 0x000000218c088c0c [tr 0, w_tc_z, w_t2b_0, ct 0, ct 1, ct 2] w_t2_B,
      mkLutCell "$lut_d_53_coeff_token_2_" 0x00000c0200420842 [w_t2_0123, w_t2_B, tc 4, ct 2, w_is_ct3, tc 0] (tk 2) ]
  { m with
    cells    := sortCellsByName cs
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_cavlc_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflCavlcSizeLut epfl_cavlc_base)

set_option maxRecDepth 65536 in
def epfl_cavlc_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflCavlcDepthLut epfl_cavlc_base)

#guard epfl_cavlc_size_opt.cells.length == 49
#guard epfl_cavlc_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_cavlc_size_opt == true
#guard moduleHasNoXZ epfl_cavlc_size_opt == true
#guard parseYosysModule epfl_cavlc_size_opt.toJsonString "top" == .ok epfl_cavlc_size_opt

#guard epfl_cavlc_depth_opt.cells.length == 54
#guard epfl_cavlc_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_cavlc_depth_opt == true
#guard moduleHasNoXZ epfl_cavlc_depth_opt == true
#guard parseYosysModule epfl_cavlc_depth_opt.toJsonString "top" == .ok epfl_cavlc_depth_opt

/-! ## 4. Formal Unconditional `≃_sync` Equivalence Proofs -/

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private def cavlc_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_cavlc_base)

set_option maxRecDepth 65536 in
private def cavlc_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_cavlc_size_opt)

set_option maxRecDepth 65536 in
private def cavlc_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_cavlc_depth_opt)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private theorem cavlc_base_dag_ok : checkCombDag 11 epfl_cavlc_base cavlc_base_topo = true := by
  decide

set_option maxRecDepth 32768 in
private theorem cavlc_size_dag_ok : checkCombDag 11 epfl_cavlc_size_opt cavlc_size_topo = true := by
  decide

set_option maxRecDepth 32768 in
private theorem cavlc_depth_dag_ok : checkCombDag 11 epfl_cavlc_depth_opt cavlc_depth_topo = true := by
  decide

private theorem cavlc_size_ports_eq : epfl_cavlc_base.ports = epfl_cavlc_size_opt.ports := by
  rfl

private theorem cavlc_size_depth_ports_eq : epfl_cavlc_size_opt.ports = epfl_cavlc_depth_opt.ports := by
  rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 8000000 in
set_option maxRecDepth 65536 in
private theorem cavlc_size_bp_ok :
    checkBitParallelLutEq 11 11 epfl_cavlc_base epfl_cavlc_size_opt cavlc_base_topo cavlc_size_topo = true := by
  decide

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem cavlc_size_depth_bp_ok :
    checkBitParallelLutEq 11 11 epfl_cavlc_size_opt epfl_cavlc_depth_opt cavlc_size_topo cavlc_depth_topo = true := by
  decide

/-- **Main Theorem (`epfl_cavlc_size_syncEquiv`):**
    The real EPFL `cavlc` benchmark (`1,600` cells, `122/4` direct / `65/3` balanced LUT-6) and
    our native `$lut` Size-mode netlist (**`49` LUT-6s, `5` levels**) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_cavlc_size_syncEquiv :
    epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_size_opt.toStreamModule :=
  combDag_syncEquiv_bitParallelLut cavlc_size_ports_eq cavlc_base_dag_ok cavlc_size_dag_ok cavlc_size_bp_ok

/-- **Main Theorem (`epfl_cavlc_depth_syncEquiv`):**
    The real EPFL `cavlc` benchmark (`1,600` cells, `54/3` 2026 WR) and our native `$lut`
    Depth-mode netlist (**`54` LUT-6s, `3` levels**) are unconditionally synchronously
    equivalent (`≃_sync`). -/
theorem epfl_cavlc_depth_syncEquiv :
    epfl_cavlc_base.toStreamModule ≃_sync epfl_cavlc_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_cavlc_size_syncEquiv
    (combDag_syncEquiv_bitParallelLut cavlc_size_depth_ports_eq cavlc_size_dag_ok cavlc_depth_dag_ok
      cavlc_size_depth_bp_ok)

#print axioms epfl_cavlc_size_syncEquiv
#print axioms epfl_cavlc_depth_syncEquiv

end Graphiti.RTLIL.EpflCavlcSizeDepthOpt
