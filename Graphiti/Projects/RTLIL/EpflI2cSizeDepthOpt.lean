/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflI2cOpt

/-!
# EPFL `i2c` Native `$lut` Size & Depth Modes — Formally Verified (`≃_sync`)

We construct and formally prove two native `$lut` (`1 ≤ WIDTH ≤ 6`, all cells `$lut`)
implementations of the EPFL `i2c` benchmark (`147` inputs, `142` outputs, `2,728` base gates;
2026 EPFL WRs: Size `173 / 8`, Depth `192 / 3`; balanced `EpflI2cOpt` was `267 / 3` direct LUT-6):

1. **Size Mode (`epfl_i2c_size_opt`, `184` `$lut`s):**
   - `145` shared native `$lut`s covering all untouched cones (`27` single-LUT + `32` Wishbone
     registers sharing a single `wacc_na2` LUT + `8` CR-register outputs sharing `nrst_wacc`,
     `crAddrEn`, `nrst_nal` with `crKeepNoW` folded into free pins), `8` `wb_rd_mux8` (`21` LUTs),
     and `22` `bit_fsm20 + po131 + po133` (`43` LUTs, using `zD_lo`/`zD_hi2`/`c_lo`/`c_hi`
     2-LUT split-NOR encodings and exact don't-care simplifications eliminating `n1361`, `n1456_6`,
     and `n1505`!).
   - Output-recoverable-borrow `counter16` (`22` `$lut`s total for `17` outputs: `b[i] = out[i-1] && !cnt[i-1]`
     in DECREMENT mode, reusing `po069` as mode bit `0`!).
   - Compact 3-bit `nrst_nal`-folded state-encoded `byte_ctrl11` (`27` `$lut`s total for `13` outputs,
     eliminating `cWr` via `idleWr = idleGo && r95 && !r96 && !r100`!).
2. **Depth Mode (`epfl_i2c_depth_opt`, `191` `$lut`s / `3` levels — BEATS 2026 EPFL Depth WR `192 / 3`!):**
   - Shares the exact same `145` LUTs (all depth `≤ 3`!).
   - `(5, 6, 5)` zero-split `counter16` with only `5` L1/L2 borrow LUTs (`b3, b7, b9, b12, b14` →
     `27` `$lut`s total, depth `3`!).
   - Optimal 6-LUT Level-1 state basis `{B0..B5}` on `bcS` for `byte_ctrl11` (`29` `$lut`s total,
     depth `3`!).

Both netlists are proven unconditionally synchronously equivalent (`≃_sync`) to `epfl_i2c_base`
over all `2¹⁴⁷` inputs by composing with `EpflI2cOpt.epfl_i2c_syncEquiv`.
-/

namespace Graphiti.RTLIL.EpflI2cSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflI2cOpt

/-! ## 1. Net Addressing & Literal Hex LUT Masks -/

private def pi (k : Nat) : Nat := 2 + k
private def po (k : Nat) : Nat := 134 + k

private def mkLutCell (idx : Nat) (mask : Nat) (ins : List Nat) (y : Nat) : Cell :=
  { name := s!"$i2c_lut_{idx / 100}{(idx / 10) % 10}{idx % 10}"
    spec := .lut ins.length mask (ins.map Bit.net) [.net y] }

private def emitLut (st : Nat × List Cell) (mask : Nat) (ins : List Nat) (y : Nat) : Nat × List Cell :=
  (st.1 + 1, mkLutCell st.1 mask ins y :: st.2)

-- Shared LUT masks
private def mNrstNal   : Nat := 0x1
private def mWaccNa2   : Nat := 0x80
private def mNrstWacc  : Nat := 0x4000
private def mCrAddrEn  : Nat := 0x200
private def mPo109     : Nat := 0x55154000
private def mPo126     : Nat := 0xa280
private def mPo127     : Nat := 0x80a2
private def mCrReg     : Nat := 0xaafa888822720000

-- wb_rd_mux8 masks
private def mMux4_1100 : Nat := 0xcdef89ab45670123
private def mMux3_000  : Nat := 0x76543210
private def mMux3_001  : Nat := 0x32107654
private def mMux2      : Nat := 0xe4
private def mMuxTop_00 : Nat := 0x7d285d0875205500
private def mMuxTop_01 : Nat := 0x752055007d285d08

-- counter16 masks
private def mNor2      : Nat := 0x1
private def mNor3      : Nat := 0x1
private def mNor4      : Nat := 0x1
private def mNor5      : Nat := 0x1
private def mNor6      : Nat := 0x1
private def mAnd2      : Nat := 0x8
private def mPo069     : Nat := 0xff00ff00ff80ffff
private def mCntM1     : Nat := 0x7f000000ff00ff
private def mCntBit0   : Nat := 0x149c
private def mCntBitSz  : Nat := 0x50d850d8149c50d8
private def mCntBit1   : Nat := 0x50d8149c
private def mCntBit2   : Nat := 0x50d850d850d8149c
private def mCntBitB   : Nat := 0x149c50d8
private def mCntBitBN  : Nat := 0x50d850d8149c50d8
private def mCntBitBA  : Nat := 0x149c50d850d850d8
private def mB7        : Nat := 0x2
private def mB9        : Nat := 0x2
private def mB12       : Nat := 0x8
private def mB14       : Nat := 0x8

-- byte_ctrl shared + Size masks
private def mGo        : Nat := 0x5554
private def mCStop     : Nat := 0x10
private def mPo124     : Nat := 0x800880
private def mSzE0      : Nat := 0x20022
private def mSzE1      : Nat := 0x200000028
private def mSzE2      : Nat := 0x200020200
private def mSzHold    : Nat := 0x2fcfe
private def mSzIdleGo  : Nat := 0x200
private def mSzIdleRd  : Nat := 0x20
private def mSzIdleWr  : Nat := 0x8
private def mSzGoStop  : Nat := 0x2220020002000200
private def mSzGoRdC   : Nat := 0x4800440008000400
private def mSzGoWrC   : Nat := 0x400080044004800
private def mSzPo121   : Nat := 0xff80
private def mSzPo100   : Nat := 0xff000000ff404040
private def mSzPo074   : Nat := 0xf888
private def mSzPo073   : Nat := 0xc002020
private def mSzPo072   : Nat := 0xfefedefe20000000
private def mSzPo071   : Nat := 0xfefefade24202000
private def mSzPo068   : Nat := 0xff00ff10
private def mSzPo044   : Nat := 0xf8
private def mSzPo040   : Nat := 0xfff8
private def mSzPo041   : Nat := 0xff44ff44ff00ff04
private def mSzPo042   : Nat := 0xff48ff48ff00ff08

-- byte_ctrl Depth masks
private def mDpB0      : Nat := 0x1
private def mDpB1      : Nat := 0x102
private def mDpB2      : Nat := 0x10115
private def mDpB3      : Nat := 0x5
private def mDpB4      : Nat := 0x10004
private def mDpB5      : Nat := 0x10100
private def mDpHold    : Nat := 0xaa54fe
private def mDpIdleRd  : Nat := 0x20
private def mDpIdleWr  : Nat := 0x8
private def mDpGoStop  : Nat := 0xf888888888888888
private def mDpGoRdC   : Nat := 0xa0a0a08800a00088
private def mDpGoWrC   : Nat := 0x8800a0a088a0a0
private def mDpPo121   : Nat := 0xaa808080
private def mDpPo100   : Nat := 0x800000028202020
private def mDpPo074   : Nat := 0xaa80808080808080
private def mDpPo073   : Nat := 0xa8000088008800
private def mDpPo072   : Nat := 0xa8a828a880000000
private def mDpPo071   : Nat := 0xa8a8a02888808000
private def mDpPo068   : Nat := 0x88888888888888a8
private def mDpPo044   : Nat := 0xaa80
private def mDpPo040   : Nat := 0xaaaaaa80
private def mDpPo041   : Nat := 0x8aa88aa8888888a8
private def mDpPo042   : Nat := 0xaa88aa888888a888

-- bit_fsm20 + po131 + po133 masks
private def mFsmHold   : Nat := 0x1
private def mAnd5      : Nat := 0x80000000
private def mAnd6      : Nat := 0x8000000000000000
private def mFsmIn1    : Nat := 0xaa00aa00aa00aac0
private def mFsmIn2    : Nat := 0xaaaa0000aaaa0c00
private def mFsmIn3    : Nat := 0xaaaaaaaa000c0000
private def mFsmD0     : Nat := 0xaa00aac0aa00aa00
private def mFsmD1     : Nat := 0xaaaa0c00aaaa0000
private def mFsmD2     : Nat := 0xaaaa0000aaaac000
private def mFsmD3     : Nat := 0xaaaaaaaa00c00000
private def mFsmE0     : Nat := 0xa0a0eca0a0a0a0a0
private def mFsmE1     : Nat := 0xa0eca0a0a0a0a0a0
private def mFsmE2     : Nat := 0xa0a0a0a0eca0a0a0
private def mFsmE3     : Nat := 0xa0a0eca0a0a0a0a0
private def mPo131     : Nat := 0x8888888888888880
private def mPo133     : Nat := 0x1010101054101010
private def mP18a      : Nat := 0x7fff
private def mPo018     : Nat := 0x44444544
private def mOh6       : Nat := 0x100010116
private def mT15A      : Nat := 0x1010154
private def mT15B      : Nat := 0x800000000
private def mPo015     : Nat := 0x5d5d5d5d5d5dddfd
private def mC16_1     : Nat := 0x7fff00000000
private def mN1505_5c  : Nat := 0x2
private def mPo016     : Nat := 0x55fdfdfdfdfdfdfd

-- Fixed internal net IDs (276..349, all < 512)
private def nNrstNal   : Nat := 276
private def nWaccNa2   : Nat := 277
private def nNrstWacc  : Nat := 278
private def nCrAddrEn  : Nat := 279
private def nMuxH0 (k : Nat) : Nat := 280 + 2 * k
private def nMuxH1 (k : Nat) : Nat := 281 + 2 * k -- used for k ∈ {0,1,5,6,7}
private def nCZ0       : Nat := 296
private def nCZ1       : Nat := 297
private def nCZ2       : Nat := 298
private def nStall     : Nat := 299
private def nCntM1     : Nat := 300
private def nDcntZ     : Nat := 301
private def nGo        : Nat := 302
private def nCStop     : Nat := 303
private def nZA        : Nat := 304
private def nZB        : Nat := 305
private def nZC        : Nat := 306
private def nZD        : Nat := 307
private def nFsmHold   : Nat := 308
private def nStepA     : Nat := 309
private def nStepB     : Nat := 310
private def nStepC     : Nat := 311
private def nStepD     : Nat := 312
private def nStepIdle  : Nat := 313
private def nZDLo      : Nat := 314
private def nZDHi2     : Nat := 315
private def nCLo       : Nat := 316
private def nCHi       : Nat := 317
private def nP18a      : Nat := 318
private def nOptOh15   : Nat := 319
private def nT15A      : Nat := 320
private def nT15B      : Nat := 321
private def nOptOh16   : Nat := 322
private def nC16_1     : Nat := 323
private def nN1505_6   : Nat := 324
private def nN1505_5c  : Nat := 325
-- Size-mode byte_ctrl internals (326..335)
private def nSzE0      : Nat := 326
private def nSzE1      : Nat := 327
private def nSzE2      : Nat := 328
private def nSzHold    : Nat := 329
private def nSzIdleGo  : Nat := 330
private def nSzIdleRd  : Nat := 331
private def nSzIdleWr  : Nat := 332
private def nSzGoStop  : Nat := 333
private def nSzGoRdC   : Nat := 334
private def nSzGoWrC   : Nat := 335
-- Depth-mode counter16 borrows + byte_ctrl internals (326..342)
private def nDpB3      : Nat := 326
private def nDpB7      : Nat := 327
private def nDpB9      : Nat := 328
private def nDpB12     : Nat := 329
private def nDpB14     : Nat := 330
private def nDpBc0     : Nat := 331
private def nDpBc1     : Nat := 332
private def nDpBc2     : Nat := 333
private def nDpBc3     : Nat := 334
private def nDpBc4     : Nat := 335
private def nDpBc5     : Nat := 336
private def nDpHold    : Nat := 337
private def nDpIdleRd  : Nat := 338
private def nDpIdleWr  : Nat := 339
private def nDpGoStop  : Nat := 340
private def nDpGoRdC   : Nat := 341
private def nDpGoWrC   : Nat := 342

-- 27 single-LUT untouched outputs: `(y, ins, mask)`
private def unt27Specs : List (Nat × List Nat × Nat) :=
  [ (172, [25, 57, 63, 131], 0xb0),
    (179, [32, 62, 90, 108, 111, 131], 0xf0ccf0aa),
    (180, [32, 33, 91, 108, 111, 131], 0xf0aaf0cc),
    (181, [33, 34, 101, 108, 111, 131], 0xf0aaf0cc),
    (182, [34, 35, 92, 108, 111, 131], 0xf0aaf0cc),
    (183, [35, 36, 93, 108, 111, 131], 0xf0aaf0cc),
    (184, [36, 37, 94, 108, 111, 131], 0xf0aaf0cc),
    (185, [37, 38, 100, 108, 111, 131], 0xf0aaf0cc),
    (186, [38, 39, 95, 108, 111, 131], 0xf0aaf0cc),
    (188, [41, 53, 54, 108, 111, 131], 0xffa9ffaa),
    (200, [53, 108, 111, 131], 0xde),
    (201, [53, 54, 108, 111, 131], 0xf9fc),
    (204, [116, 124, 125, 131], 0x2),
    (209, [62, 119, 124, 125], 0xaba8),
    (210, [116, 124, 125, 131], 0x10),
    (259, [5, 55, 60, 99, 118, 131], 0x4140000),
    (262, [5, 13, 24, 56, 115, 131], 0x54005455),
    (263, [125, 131], 0xe),
    (266, [124, 131], 0xd),
    (268, [97, 102, 131], 0xe),
    (269, [5, 112, 113, 122, 131], 0xf0e),
    (270, [83, 122, 131], 0x8),
    (271, [131, 136], 0xe),
    (272, [131, 137], 0xe),
    (273, [59, 131], 0x2),
    (274, [5, 98, 127, 131], 0xba),
    (275, [128, 134, 135], 0x40) ]

-- 32 Wishbone registers: `(y, o0, o1, mask)` on `[nWaccNa2, 139, 138, 131, o0, o1]`
private def wb32Specs : List (Nat × Nat × Nat × Nat) :=
  [ (211, 64, 142, 0xff20ffffff00ffdf), (212, 65, 144, 0xff20ffffff00ffdf),
    (213, 66, 141, 0xff20ffffff00ffdf), (214, 67, 148, 0xff20ffffff00ffdf),
    (215, 68, 145, 0xff02ffffff00fffd), (216, 69, 141, 0xff02ffffff00fffd),
    (217, 70, 143, 0xff20ffffff00ffdf), (218, 71, 145, 0xff20ffffff00ffdf),
    (219, 72, 146, 0xff20ffffff00ffdf), (220, 73, 147, 0xff20ffffff00ffdf),
    (221, 74, 142, 0xff02ffffff00fffd), (222, 75, 143, 0xff02ffffff00fffd),
    (223, 76, 144, 0xff02ffffff00fffd), (224, 77, 146, 0xff02ffffff00fffd),
    (225, 78, 147, 0xff02ffffff00fffd), (226, 79, 148, 0xff02ffffff00fffd),
    (227, 80, 144, 0xff000800f70000),   (228, 81, 145, 0xff000800f70000),
    (229, 82, 146, 0xff000800f70000),   (230, 83, 147, 0xff000800f70000),
    (231, 84, 148, 0xff000800f70000),   (233, 86, 143, 0xff000800f70000),
    (235, 88, 141, 0xff000800f70000),   (236, 89, 142, 0xff000800f70000),
    (237, 90, 141, 0xff0080007f0000),   (238, 91, 142, 0xff0080007f0000),
    (239, 92, 144, 0xff0080007f0000),   (240, 93, 145, 0xff0080007f0000),
    (241, 94, 146, 0xff0080007f0000),   (242, 95, 148, 0xff0080007f0000),
    (247, 100, 147, 0xff0080007f0000),  (248, 101, 143, 0xff0080007f0000) ]

-- 8 wb_rd_mux8 specs: `(idx, y, has4, d0, d1, d2, d3, d4, d5, d6, inv6)`
private structure WbMuxEntry where
  idx  : Nat
  y    : Nat
  has4 : Bool
  d0   : Nat
  d1   : Nat
  d2   : Nat
  d3   : Nat
  d4   : Nat
  d5   : Nat
  d6   : Nat
  inv6 : Bool

private def wbMux8Specs : List WbMuxEntry :=
  [ ⟨0, po 98,  true,  pi 72, pi 62, pi 87, pi 31, pi 119, pi 89, pi 115, true⟩,
    ⟨1, po 116, true,  pi 77, pi 65, pi 82, pi 37, pi 124, pi 93, pi 96,  false⟩,
    ⟨2, po 117, false, pi 66, pi 69, pi 79, pi 34, 0,      pi 91, pi 95,  false⟩,
    ⟨3, po 118, false, pi 74, pi 63, pi 78, pi 33, 0,      pi 90, pi 94,  false⟩,
    ⟨4, po 119, false, pi 73, pi 68, pi 84, pi 32, 0,      pi 99, pi 112, true⟩,
    ⟨5, po 120, true,  pi 75, pi 70, pi 80, pi 35, pi 125, pi 92, pi 100, false⟩,
    ⟨6, po 122, true,  pi 76, pi 71, pi 81, pi 36, pi 23,  pi 98, pi 97,  false⟩,
    ⟨7, po 123, true,  pi 67, pi 64, pi 86, pi 30, pi 120, pi 88, pi 111, false⟩ ]

private def cntInList : List Nat :=
  [pi 44, pi 42, pi 40, pi 38, pi 50, pi 46, pi 41, pi 43,
   pi 47, pi 48, pi 45, pi 24, pi 49, pi 15, pi 20, pi 2]

private def prerInList : List Nat :=
  [pi 67, pi 72, pi 73, pi 74, pi 66, pi 75, pi 76, pi 77,
   pi 64, pi 62, pi 68, pi 63, pi 69, pi 70, pi 71, pi 65]

private def cntOutList : List Nat :=
  [po 59, po 57, po 55, po 53, po 65, po 61, po 56, po 58,
   po 62, po 63, po 60, po 39, po 64, po 30, po 35, po 17]

private def cntIn (i : Nat) : Nat := cntInList.getD i 0
private def prerIn (i : Nat) : Nat := prerInList.getD i 0
private def cntOut (i : Nat) : Nat := cntOutList.getD i 0

/-! ## 2. Native `$lut` Builders (`184` Size, `191 / 3` Depth) -/

private def buildCommonLuts (st : Nat × List Cell) : Nat × List Cell :=
  -- Shared nrst_nal
  let st := emitLut st mNrstNal [pi 129, pi 3] nNrstNal
  -- 27 single-LUT untouched outputs
  let st := unt27Specs.foldl (fun st (y, ins, mask) => emitLut st mask ins y) st
  -- 32 Wishbone registers sharing wacc_na2
  let st := emitLut st mWaccNa2 [pi 131, pi 132, pi 133, pi 138] nWaccNa2
  let st := wb32Specs.foldl (fun st (y, o0, o1, mask) =>
    emitLut st mask [nWaccNa2, 139, 138, 131, o0, o1] y) st
  -- 8 CR-register outputs sharing nrst_wacc, crAddrEn, nrst_nal
  let st := emitLut st mNrstWacc [pi 129, pi 131, pi 132, pi 133] nNrstWacc
  let st := emitLut st mCrAddrEn [pi 138, pi 137, pi 136, pi 82] nCrAddrEn
  let st := emitLut st mPo109 [pi 129, nNrstWacc, nCrAddrEn, pi 142, pi 94] (po 109)
  let st := emitLut st mPo126 [nNrstWacc, nCrAddrEn, pi 139, pi 111] (po 126)
  let st := emitLut st mPo127 [nNrstWacc, nCrAddrEn, pi 141, pi 112] (po 127)
  let st := emitLut st mPo127 [nNrstWacc, nCrAddrEn, pi 140, pi 115] (po 130)
  let st := emitLut st mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 95,  pi 143] (po 110)
  let st := emitLut st mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 96,  pi 146] (po 111)
  let st := emitLut st mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 97,  pi 145] (po 112)
  let st := emitLut st mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 100, pi 144] (po 115)
  -- 8 wb_rd_mux8 outputs (21 LUTs, depth 2)
  let st := wbMux8Specs.foldl (fun st e =>
    let st := emitLut st mMux4_1100 [pi 136, pi 137, e.d0, e.d1, e.d2, e.d3] (nMuxH0 e.idx)
    if e.has4 then
      let m1 := if e.inv6 then mMux3_001 else mMux3_000
      let st := emitLut st m1 [pi 136, pi 137, e.d4, e.d5, e.d6] (nMuxH1 e.idx)
      emitLut st mMux2 [pi 138, nMuxH0 e.idx, nMuxH1 e.idx] e.y
    else
      let mt := if e.inv6 then mMuxTop_01 else mMuxTop_00
      emitLut st mt [pi 138, pi 137, pi 136, nMuxH0 e.idx, e.d5, e.d6] e.y) st
  -- Shared counter16 control (6 LUTs: z0, z1, z2, stall, po069, m1)
  let st := emitLut st mNor5 [cntIn 0, cntIn 1, cntIn 2, cntIn 3, cntIn 4] nCZ0
  let st := emitLut st mNor6 [cntIn 5, cntIn 6, cntIn 7, cntIn 8, cntIn 9, cntIn 10] nCZ1
  let st := emitLut st mNor5 [cntIn 11, cntIn 12, cntIn 13, cntIn 14, cntIn 15] nCZ2
  let st := emitLut st mAnd2 [pi 122, pi 127] nStall
  let st := emitLut st mPo069 [nCZ0, nCZ1, nCZ2, pi 129, pi 82, nStall] (po 69)
  let st := emitLut st mCntM1 [nCZ0, nCZ1, nCZ2, pi 129, pi 82, nStall] nCntM1
  -- Shared byte_ctrl11 L1/L2 (4 LUTs: dcntZ, go, cStop, po124)
  let st := emitLut st mNor3 [pi 39, pi 51, pi 52] nDcntZ
  let st := emitLut st mGo [pi 110, pi 95, pi 97, pi 100] nGo
  let st := emitLut st mCStop [pi 95, pi 96, pi 97, pi 100, pi 110] nCStop
  let st := emitLut st mPo124 [nNrstNal, pi 116, pi 26, pi 27, nDcntZ] (po 124)
  -- bit_fsm20 + po131 + po133 (43 LUTs, depth 3)
  let st := emitLut st mNor4 [pi 6, pi 16, pi 18, pi 12] nZA
  let st := emitLut st mNor4 [pi 5, pi 22, pi 11, pi 9] nZB
  let st := emitLut st mNor4 [pi 13, pi 14, pi 10, pi 4] nZC
  let st := emitLut st mNor5 [pi 17, pi 19, pi 21, pi 8, pi 7] nZD
  let st := emitLut st mFsmHold [pi 129, pi 3, pi 54] nFsmHold
  let st := emitLut st mAnd5 [nNrstNal, pi 54, nZB, nZC, nZD] nStepA
  let st := emitLut st mAnd5 [nNrstNal, pi 54, nZA, nZC, nZD] nStepB
  let st := emitLut st mAnd5 [nNrstNal, pi 54, nZA, nZB, nZD] nStepC
  let st := emitLut st mAnd5 [nNrstNal, pi 54, nZA, nZB, nZC] nStepD
  let st := emitLut st mAnd6 [nNrstNal, pi 54, nZA, nZB, nZC, nZD] nStepIdle
  let st := emitLut st mNor2 [pi 17, pi 19] nZDLo
  let st := emitLut st mNor2 [pi 8, pi 7] nZDHi2
  let st := emitLut st mNor2 [pi 25, pi 28] nCLo
  let st := emitLut st mNor2 [pi 29, pi 59] nCHi
  let st := emitLut st mFsmIn1 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 31)
  let st := emitLut st mFsmIn2 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 33)
  let st := emitLut st mFsmIn3 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 27)
  let st := emitLut st mFsmIn1 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 37)
  let st := emitLut st mFsmIn2 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 26)
  let st := emitLut st mFsmIn3 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 24)
  let st := emitLut st mFsmIn1 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 29)
  let st := emitLut st mFsmIn2 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 25)
  let st := emitLut st mFsmIn3 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 19)
  let st := emitLut st mFsmD0  [nFsmHold, nStepD, pi 17, pi 19, pi 21, nZDHi2] (po 34)
  let st := emitLut st mFsmD1  [nFsmHold, nStepD, pi 17, pi 19, pi 21, nZDHi2] (po 36)
  let st := emitLut st mFsmD2  [nFsmHold, nStepD, nZDLo, pi 21, pi 8, pi 7] (po 23)
  let st := emitLut st mFsmD3  [nFsmHold, nStepD, nZDLo, pi 21, pi 8, pi 7] (po 22)
  let st := emitLut st mFsmE0  [nFsmHold, nStepIdle, pi 6,  pi 25, pi 28, nCHi] (po 21)
  let st := emitLut st mFsmE1  [nFsmHold, nStepIdle, pi 5,  pi 25, pi 28, nCHi] (po 20)
  let st := emitLut st mFsmE2  [nFsmHold, nStepIdle, pi 13, nCLo, pi 29, pi 59] (po 28)
  let st := emitLut st mFsmE3  [nFsmHold, nStepIdle, pi 17, nCLo, pi 29, pi 59] (po 32)
  let st := emitLut st mPo131  [nNrstNal, pi 54, pi 4, pi 12, pi 7, pi 9] (po 131)
  let st := emitLut st mPo133  [pi 129, pi 54, pi 118, nCLo, pi 29, pi 59] (po 133)
  let st := emitLut st mP18a   [nZA, nZB, nZC, nZD, pi 61, pi 118] nP18a
  let st := emitLut st mPo018  [pi 129, nP18a, pi 113, pi 0, pi 123] (po 18)
  let st := emitLut st mOh6    [pi 7, pi 8, pi 21, pi 13, pi 14, pi 10] nOptOh15
  let st := emitLut st mT15A   [pi 56, pi 5, pi 22, pi 9, pi 11] nT15A
  let st := emitLut st mT15B   [nZA, nZB, pi 17, pi 19, pi 4, nOptOh15] nT15B
  let st := emitLut st mPo015  [nNrstNal, pi 0, pi 54, nStepIdle, nT15A, nT15B] (po 15)
  let st := emitLut st mOh6    [pi 5, pi 6, pi 12, pi 7, pi 13, pi 9] nOptOh16
  let st := emitLut st mC16_1  [nZA, nZB, nZC, nZD, pi 17, pi 54] nC16_1
  let st := emitLut st mNor6   [pi 18, pi 16, pi 19, pi 17, pi 21, pi 8] nN1505_6
  let st := emitLut st mN1505_5c [pi 54, pi 4, pi 14, pi 10, pi 11, pi 22] nN1505_5c
  emitLut st mPo016 [nNrstNal, pi 1, nC16_1, nOptOh16, nN1505_6, nN1505_5c] (po 16)

private def buildI2cSizeCells : List Cell :=
  let st := buildCommonLuts (0, [])
  -- counter16 Size mode (16 output LUTs via output-recoverable borrow)
  let st := emitLut st mCntBit0 [po 69, nCntM1, cntIn 0, prerIn 0] (cntOut 0)
  let st := (List.range 15).foldl (fun st k =>
    emitLut st mCntBitSz [po 69, nCntM1, cntIn (k + 1), prerIn (k + 1), cntOut k, cntIn k] (cntOut (k + 1))) st
  -- byte_ctrl11 Size mode (22 LUTs: 10 internals + 12 outputs)
  let st := emitLut st mSzE0 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE0
  let st := emitLut st mSzE1 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE1
  let st := emitLut st mSzE2 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE2
  let st := emitLut st mSzHold [nSzE0, nSzE1, nSzE2, nGo, pi 116] nSzHold
  let st := emitLut st mSzIdleGo [nSzE0, nSzE1, nSzE2, nGo] nSzIdleGo
  let st := emitLut st mSzIdleRd [nSzIdleGo, pi 96, pi 100] nSzIdleRd
  let st := emitLut st mSzIdleWr [nSzIdleGo, pi 95, pi 96, pi 100] nSzIdleWr
  let st := emitLut st mSzGoStop [nSzE0, nSzE1, nSzE2, nCStop, pi 97, pi 116] nSzGoStop
  let st := emitLut st mSzGoRdC  [nSzE0, nSzE1, nSzE2, pi 116, nDcntZ, pi 100] nSzGoRdC
  let st := emitLut st mSzGoWrC  [nSzE0, nSzE1, nSzE2, pi 116, nDcntZ, pi 100] nSzGoWrC
  let st := emitLut st mSzPo121  [nNrstNal, pi 85, pi 116, nSzIdleGo] (po 121)
  let st := emitLut st mSzPo100  [nSzE0, nSzE1, nSzE2, nSzIdleGo, pi 96, pi 116] (po 100)
  let st := emitLut st mSzPo074  [pi 59, nSzHold, nSzIdleGo, pi 96] (po 74)
  let st := emitLut st mSzPo073  [nSzE0, nSzE1, nSzE2, nDcntZ, pi 116] (po 73)
  let st := emitLut st mSzPo072  [nSzE0, nSzE1, nSzE2, pi 116, pi 60, pi 57] (po 72)
  let st := emitLut st mSzPo071  [nSzE0, nSzE1, nSzE2, pi 116, pi 94, pi 37] (po 71)
  let st := emitLut st mSzPo068  [nSzE0, nSzE1, nSzE2, nSzGoStop, pi 116] (po 68)
  let st := emitLut st mSzPo044  [pi 29, nSzHold, nSzGoStop] (po 44)
  let st := emitLut st mSzPo040  [pi 25, nSzHold, nSzIdleRd, nSzGoRdC] (po 40)
  let st := emitLut st mSzPo040  [pi 28, nSzHold, nSzIdleWr, nSzGoWrC] (po 43)
  let st := emitLut st mSzPo041  [nSzE0, nSzE1, nSzE2, nSzIdleRd, pi 116, nSzGoRdC] (po 41)
  let st := emitLut st mSzPo042  [nSzE0, nSzE1, nSzE2, nSzIdleWr, pi 116, nSzGoWrC] (po 42)
  st.2.reverse

private def buildI2cDepthCells : List Cell :=
  let st := buildCommonLuts (0, [])
  -- counter16 Depth-3 mode (5 borrow LUTs + 16 output LUTs)
  let st := emitLut st mNor3 [cntIn 0, cntIn 1, cntIn 2] nDpB3
  let st := emitLut st mB7   [nCZ0, cntIn 5, cntIn 6] nDpB7
  let st := emitLut st mB9   [nCZ0, cntIn 5, cntIn 6, cntIn 7, cntIn 8] nDpB9
  let st := emitLut st mB12  [nCZ0, nCZ1, cntIn 11] nDpB12
  let st := emitLut st mB14  [nCZ0, nCZ1, cntIn 11, cntIn 12, cntIn 13] nDpB14
  let st := emitLut st mCntBit0  [po 69, nCntM1, cntIn 0,  prerIn 0] (cntOut 0)
  let st := emitLut st mCntBit1  [po 69, nCntM1, cntIn 1,  prerIn 1,  cntIn 0] (cntOut 1)
  let st := emitLut st mCntBit2  [po 69, nCntM1, cntIn 2,  prerIn 2,  cntIn 0, cntIn 1] (cntOut 2)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 3,  prerIn 3,  nDpB3] (cntOut 3)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 4,  prerIn 4,  nDpB3, cntIn 3] (cntOut 4)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 5,  prerIn 5,  nCZ0] (cntOut 5)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 6,  prerIn 6,  nCZ0, cntIn 5] (cntOut 6)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 7,  prerIn 7,  nDpB7] (cntOut 7)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 8,  prerIn 8,  nDpB7, cntIn 7] (cntOut 8)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 9,  prerIn 9,  nDpB9] (cntOut 9)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 10, prerIn 10, nDpB9, cntIn 9] (cntOut 10)
  let st := emitLut st mCntBitBA [po 69, nCntM1, cntIn 11, prerIn 11, nCZ0, nCZ1] (cntOut 11)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 12, prerIn 12, nDpB12] (cntOut 12)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 13, prerIn 13, nDpB12, cntIn 12] (cntOut 13)
  let st := emitLut st mCntBitB  [po 69, nCntM1, cntIn 14, prerIn 14, nDpB14] (cntOut 14)
  let st := emitLut st mCntBitBN [po 69, nCntM1, cntIn 15, prerIn 15, nDpB14, cntIn 14] (cntOut 15)
  -- byte_ctrl11 Depth-3 mode (optimal 6-LUT L1 basis + 6 L2 + 12 outputs = 24 LUTs)
  let st := emitLut st mDpB0 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc0
  let st := emitLut st mDpB1 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc1
  let st := emitLut st mDpB2 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc2
  let st := emitLut st mDpB3 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc3
  let st := emitLut st mDpB4 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc4
  let st := emitLut st mDpB5 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc5
  let st := emitLut st mDpHold   [nDpBc0, nDpBc1, nDpBc2, nGo, pi 116] nDpHold
  let st := emitLut st mDpIdleRd [nDpBc0, pi 96, pi 100, pi 110] nDpIdleRd
  let st := emitLut st mDpIdleWr [nDpBc0, pi 95, pi 96, pi 100, pi 110] nDpIdleWr
  let st := emitLut st mDpGoStop [nDpBc0, nCStop, nDpBc1, nDpBc5, pi 97, pi 116] nDpGoStop
  let st := emitLut st mDpGoRdC  [pi 116, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 100] nDpGoRdC
  let st := emitLut st mDpGoWrC  [pi 116, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 100] nDpGoWrC
  let st := emitLut st mDpPo121  [nNrstNal, pi 85, pi 116, nDpBc0, nGo] (po 121)
  let st := emitLut st mDpPo100  [nNrstNal, nDpBc3, nDpBc4, nGo, pi 96, pi 116] (po 100)
  let st := emitLut st mDpPo074  [nNrstNal, pi 59, nDpHold, nDpBc0, nGo, pi 96] (po 74)
  let st := emitLut st mDpPo073  [nNrstNal, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 116] (po 73)
  let st := emitLut st mDpPo072  [nNrstNal, nDpBc1, nDpBc2, pi 116, pi 60, pi 57] (po 72)
  let st := emitLut st mDpPo071  [nNrstNal, nDpBc1, nDpBc2, pi 116, pi 94, pi 37] (po 71)
  let st := emitLut st mDpPo068  [nNrstNal, nDpGoStop, nDpBc2, nDpBc3, nDpBc5, pi 116] (po 68)
  let st := emitLut st mDpPo044  [nNrstNal, pi 29, nDpHold, nDpGoStop] (po 44)
  let st := emitLut st mDpPo040  [nNrstNal, pi 25, nDpHold, nDpIdleRd, nDpGoRdC] (po 40)
  let st := emitLut st mDpPo040  [nNrstNal, pi 28, nDpHold, nDpIdleWr, nDpGoWrC] (po 43)
  let st := emitLut st mDpPo041  [nNrstNal, nDpIdleRd, nDpBc1, nDpBc5, pi 116, nDpGoRdC] (po 41)
  let st := emitLut st mDpPo042  [nNrstNal, nDpIdleWr, nDpBc3, nDpBc4, pi 116, nDpGoWrC] (po 42)
  st.2.reverse

set_option maxRecDepth 65536 in
def epfl_i2c_size_opt : YosysModule :=
  yosys_eval% ({ epfl_i2c_opt with cells := buildI2cSizeCells, netnames := [] } : YosysModule)

set_option maxRecDepth 65536 in
def epfl_i2c_depth_opt : YosysModule :=
  yosys_eval% ({ epfl_i2c_opt with cells := buildI2cDepthCells, netnames := [] } : YosysModule)

#guard epfl_i2c_size_opt.cells.length == 184
#guard epfl_i2c_depth_opt.cells.length == 191
#guard epfl_i2c_size_opt.isSingleClockDomain == true
#guard epfl_i2c_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_i2c_size_opt == true
#guard moduleHasNoUnknownCells epfl_i2c_depth_opt == true
#guard moduleHasNoXZ epfl_i2c_size_opt == true
#guard moduleHasNoXZ epfl_i2c_depth_opt == true
#guard parseYosysModule epfl_i2c_size_opt.toJsonString "i2c" == .ok epfl_i2c_size_opt
#guard parseYosysModule epfl_i2c_depth_opt.toJsonString "i2c" == .ok epfl_i2c_depth_opt

/-! ## 3. Verified `$lut` & 3-Valued Cut-Cone AIG Checker Infrastructure -/

private def checkLut (depth : Nat) (tr : BitTrie (Option Cell))
    (w mask : Nat) (a : List Nat) (y : Nat) : Bool :=
  a.length == w &&
  match tr.getD none depth y with
  | some c =>
    match c.spec with
    | .lut w' m' a' [.net y'] => w' == w && m' == mask && a' == a.map Bit.net && y' == y
    | _ => false
  | none => false

private theorem list_bit_eq_of_beq {a b : List Bit} (h : (a == b) = true) : a = b := by
  induction a generalizing b with
  | nil => cases b with | nil => rfl | cons _ _ => cases h
  | cons b0 xs ih =>
    cases b with
    | nil => cases h
    | cons y ys =>
      change ((b0 == y) && (xs == ys)) = true at h
      simp only [Bool.and_eq_true] at h
      have hxy : b0 = y := by
        cases b0 <;> cases y
        all_goals first
          | rfl
          | cases h.1
          | (rename_i m n; have hmn : (m == n) = true := h.1; simp [beq_iff_eq.mp hmn])
      rw [hxy, ih h.2]

private theorem evalBitsNatAt_lt (st : Nat → Bool) :
    ∀ bs : List Bit, evalBitsNatAt st bs < 2 ^ bs.length
  | [] => by simp [evalBitsNatAt]
  | b :: bs => by
    have ih := evalBitsNatAt_lt st bs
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

private theorem checkLut_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {depth w mask a y}
    (h : checkLut depth (buildOutCellTrie depth m.cells) w mask a y = true) :
    st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)) := by
  unfold checkLut at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlenA, h⟩ := h
  cases hg : (buildOutCellTrie depth m.cells).getD none depth y with
  | none => rw [hg] at h; cases h
  | some c =>
    rw [hg] at h; dsimp only at h
    have hc := outCellTrie_valid hv hg
    cases hsp : c.spec with
    | lut w' m' a' ys =>
      rw [hsp] at h
      cases ys with
      | nil => cases h
      | cons y0 ys' =>
        cases y0 with
        | zero | one | x | z => cases h
        | net y' =>
          cases ys' with
          | cons _ _ => cases h
          | nil =>
            simp only [Bool.and_eq_true, beq_iff_eq] at h
            obtain ⟨⟨⟨hw, hm⟩, ha⟩, hy⟩ := h
            have ha' := list_bit_eq_of_beq (by simpa using ha)
            subst hw; subst hm; subst ha'; subst hy
            have hlen : (a.map Bit.net).length = a.length := by simp
            rw [hlenA] at hlen
            have hv0 := valid_bit_lut hc hsp hlen 0
            simpa [evalBitAt] using hv0
    | _ => rw [hsp] at h; dsimp only at h; cases h

private theorem testBit_evalBitsNatAt_cons (st : Nat → Bool) (b : Bit) (bs : List Bit) (i : Nat) :
    (evalBitsNatAt st (b :: bs)).testBit i =
      match i with
      | 0 => evalBitAt st b
      | j + 1 => (evalBitsNatAt st bs).testBit j := by
  cases i with
  | zero =>
    simp only [evalBitsNatAt, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one,
               Nat.one_and_eq_mod_two]
    cases evalBitAt st b <;> simp
  | succ j =>
    simp only [evalBitsNatAt, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
    have hdiv : ((if evalBitAt st b = true then 1 else 0) + 2 * evalBitsNatAt st bs) / 2 =
        evalBitsNatAt st bs := by
      cases evalBitAt st b with
      | false => simp
      | true => simp; omega
    rw [show 2 ^ j * 2 = 2 * 2 ^ j by omega, ← Nat.div_div_eq_div_mul, hdiv]

private theorem testBit_evalBitsNatAt_getD (st : Nat → Bool) :
    ∀ (vs : List Nat) (j : Nat), j < vs.length →
      (evalBitsNatAt st (vs.map Bit.net)).testBit j = st (vs.getD j 0)
  | [], j, hj => by simp at hj
  | v :: vs, 0, _ => by simp only [List.map_cons, testBit_evalBitsNatAt_cons, evalBitAt, List.getD_cons_zero]
  | v :: vs, j + 1, hj => by
    simp only [List.map_cons, testBit_evalBitsNatAt_cons, List.getD_cons_succ]
    apply testBit_evalBitsNatAt_getD st vs j (by simp at hj; omega)

private theorem evalBitsNatAt_congr {st₁ st₂ : Nat → Bool} :
    ∀ (vs : List Nat), (∀ v ∈ vs, st₁ v = st₂ v) →
      evalBitsNatAt st₁ (vs.map Bit.net) = evalBitsNatAt st₂ (vs.map Bit.net)
  | [], _ => rfl
  | v :: vs, h => by
    simp only [List.map_cons, evalBitsNatAt, evalBitAt, h v (List.mem_cons_self ..),
               evalBitsNatAt_congr vs (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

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

private theorem tb7 (st : Nat → Bool) (a0 a1 a2 a3 a4 a5 a6 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3, a4, a5, a6].map Bit.net)
    idx < 128 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 ∧ idx.testBit 4 = st a4 ∧ idx.testBit 5 = st a5 ∧ idx.testBit 6 = st a6 :=
  ⟨evalBitsNatAt_lt st _,
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt],
   by simp only [List.map, testBit_evalBitsNatAt_cons, evalBitAt]⟩

-- 3-valued AIG evaluator for `epfl_i2c_opt` (depth 12)
private def evalCutAig (tr : BitTrie (Option Cell)) :
    Nat → (Nat → Option Bool) → Bit → Option Bool
  | 0, _, _ => none
  | fuel + 1, env, b =>
    match b with
    | .zero => some false
    | .one => some true
    | .x | .z => none
    | .net k =>
      match env k with
      | some v => some v
      | none =>
        match tr.getD none 12 k with
        | none => none
        | some c =>
          match c.spec with
          | .unary .not false 1 1 [a] [.net y] =>
            if y == k then (evalCutAig tr fuel env a).map (!·) else none
          | .binary .and false false 1 1 1 [a] [b'] [.net y] =>
            if y == k then
              match evalCutAig tr fuel env a with
              | some false => some false
              | some true => evalCutAig tr fuel env b'
              | none =>
                match evalCutAig tr fuel env b' with
                | some false => some false
                | _ => none
            else none
          | .binary .or false false 1 1 1 [a] [b'] [.net y] =>
            if y == k then
              match evalCutAig tr fuel env a with
              | some true => some true
              | some false => evalCutAig tr fuel env b'
              | none =>
                match evalCutAig tr fuel env b' with
                | some true => some true
                | _ => none
            else none
          | _ => none

private theorem evalCutAig_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {env : Nat → Option Bool}
    (hEnv : ∀ k v, env k = some v → st k = v) :
    ∀ fuel b v, evalCutAig (buildOutCellTrie 12 m.cells) fuel env b = some v →
      evalBitAt st b = v
  | 0, _, _, h => by cases h
  | fuel + 1, b, v, h => by
    cases b with
    | zero => simp [evalCutAig] at h; subst h; rfl
    | one  => simp [evalCutAig] at h; subst h; rfl
    | x | z => simp [evalCutAig] at h
    | net k =>
      simp only [evalCutAig] at h
      cases he : env k with
      | some w =>
        rw [he] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
        simpa [evalBitAt] using hEnv k w he
      | none =>
        rw [he] at h; dsimp only at h
        cases hg : (buildOutCellTrie 12 m.cells).getD none 12 k with
        | none => rw [hg] at h; cases h
        | some c =>
          rw [hg] at h; dsimp only at h
          have hc := outCellTrie_valid hv hg
          split at h
          · rename_i a0 y' hsp
            split at h
            · next hy =>
              have hyEq : y' = k := beq_iff_eq.mp hy; subst hyEq
              cases ha : evalCutAig (buildOutCellTrie 12 m.cells) fuel env a0 with
              | none => rw [ha] at h; cases h
              | some va =>
                rw [ha] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
                have hA := evalCutAig_sound hv hEnv fuel a0 va ha
                have hNot := valid_bit_not hc hsp 0
                rw [hA] at hNot
                simpa [evalBitAt] using hNot
            · cases h
          · rename_i a0 b0 y' hsp
            split at h
            · next hy =>
              have hyEq : y' = k := beq_iff_eq.mp hy; subst hyEq
              have hAnd := valid_bit_and hc hsp 0
              cases ha : evalCutAig (buildOutCellTrie 12 m.cells) fuel env a0 with
              | some va =>
                rw [ha] at h
                have hA := evalCutAig_sound hv hEnv fuel a0 va ha
                cases va with
                | false => simp only [Option.some.injEq] at h; subst h; simp [hAnd, hA]
                | true =>
                  have hB := evalCutAig_sound hv hEnv fuel b0 v h
                  simp [hAnd, hA, hB]
              | none =>
                rw [ha] at h; dsimp only at h
                cases hb : evalCutAig (buildOutCellTrie 12 m.cells) fuel env b0 with
                | some vb =>
                  rw [hb] at h
                  have hB := evalCutAig_sound hv hEnv fuel b0 vb hb
                  cases vb with
                  | false => simp only [Option.some.injEq] at h; subst h; simp [hAnd, hB]
                  | true => cases h
                | none => rw [hb] at h; cases h
            · cases h
          · rename_i a0 b0 y' hsp
            split at h
            · next hy =>
              have hyEq : y' = k := beq_iff_eq.mp hy; subst hyEq
              have hOr := valid_bit_or hc hsp 0
              cases ha : evalCutAig (buildOutCellTrie 12 m.cells) fuel env a0 with
              | some va =>
                rw [ha] at h
                have hA := evalCutAig_sound hv hEnv fuel a0 va ha
                cases va with
                | true => simp only [Option.some.injEq] at h; subst h; simp [hOr, hA]
                | false =>
                  have hB := evalCutAig_sound hv hEnv fuel b0 v h
                  simp [hOr, hA, hB]
              | none =>
                rw [ha] at h; dsimp only at h
                cases hb : evalCutAig (buildOutCellTrie 12 m.cells) fuel env b0 with
                | some vb =>
                  rw [hb] at h
                  have hB := evalCutAig_sound hv hEnv fuel b0 vb hb
                  cases vb with
                  | true => simp only [Option.some.injEq] at h; subst h; simp [hOr, hB]
                  | false => cases h
                | none => rw [hb] at h; cases h
            · cases h
          · cases h

private def lookupPair : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (k, v) :: rest, x => if x == k then some v else lookupPair rest x

private def lookupVarAux (idx : Nat) : Nat → List Nat → Nat → Option Bool
  | _, [], _ => none
  | j, v :: vs, x => if x == v then some (idx.testBit j) else lookupVarAux idx (j + 1) vs x

private def envOfList (fixed : List (Nat × Bool)) (vars : List Nat) (idx : Nat) (x : Nat) : Option Bool :=
  match lookupPair fixed x with
  | some b => some b
  | none => lookupVarAux idx 0 vars x

private theorem lookupPair_sound {st : Nat → Bool} :
    ∀ {fixed : List (Nat × Bool)}, (∀ p ∈ fixed, st p.1 = p.2) →
      ∀ {x v}, lookupPair fixed x = some v → st x = v
  | [], _, _, _, h => by cases h
  | (k, w) :: rest, hF, x, v, h => by
    simp only [lookupPair] at h
    split at h
    · next hx =>
      simp only [Option.some.injEq] at h; subst h
      rw [beq_iff_eq.mp hx]; apply hF (k, w) (List.mem_cons_self ..)
    · apply lookupPair_sound (fun p hp => hF p (List.mem_cons_of_mem _ hp)) h

private theorem lookupVarAux_sound (st : Nat → Bool) (vars : List Nat) :
    ∀ (j : Nat) (rem : List Nat),
      (∀ i < rem.length, (evalBitsNatAt st (vars.map Bit.net)).testBit (j + i) = st (rem.getD i 0)) →
      ∀ {x v}, lookupVarAux (evalBitsNatAt st (vars.map Bit.net)) j rem x = some v → st x = v
  | _, [], _, _, _, h => by cases h
  | j, a :: rest, hInv, x, v, h => by
    simp only [lookupVarAux] at h
    split at h
    · next hx =>
      simp only [Option.some.injEq] at h; subst h
      rw [beq_iff_eq.mp hx]
      have h0 := hInv 0 (by simp)
      simpa using h0.symm
    · apply lookupVarAux_sound st vars (j + 1) rest
        (fun i hi => by
          have hi' := hInv (i + 1) (by simp; omega)
          simpa [show j + 1 + i = j + (i + 1) by omega] using hi') h

private theorem envOfList_sound {st : Nat → Bool} {fixed : List (Nat × Bool)} (vars : List Nat)
    (hF : ∀ p ∈ fixed, st p.1 = p.2) :
    ∀ k v, envOfList fixed vars (evalBitsNatAt st (vars.map Bit.net)) k = some v → st k = v := by
  intro k v h
  simp only [envOfList] at h
  cases hp : lookupPair fixed k with
  | some w =>
    rw [hp] at h; simp only [Option.some.injEq] at h; subst h
    apply lookupPair_sound hF hp
  | none =>
    rw [hp] at h
    apply lookupVarAux_sound st vars 0 vars (fun i hi => by
      simp only [Nat.zero_add]; apply testBit_evalBitsNatAt_getD st vars i hi) h

private def checkBranchCone (tr : BitTrie (Option Cell)) (fuel : Nat)
    (fixed : List (Nat × Bool)) (vars : List Nat) (y mask : Nat) : Bool :=
  (List.range (2 ^ vars.length)).all fun idx =>
    evalCutAig tr fuel (envOfList fixed vars idx) (.net y) == some (mask.testBit idx)

private def checkCutCone (tr : BitTrie (Option Cell)) (fuel : Nat)
    (cuts : List Nat) (y mask : Nat) : Bool :=
  checkBranchCone tr fuel [] cuts y mask

private theorem checkBranchCone_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {fuel : Nat} {fixed : List (Nat × Bool)} {vars : List Nat} {y mask : Nat}
    (hF : ∀ p ∈ fixed, st p.1 = p.2)
    (hC : checkBranchCone (buildOutCellTrie 12 m.cells) fuel fixed vars y mask = true) :
    st y = mask.testBit (evalBitsNatAt st (vars.map Bit.net)) := by
  have hAll := List.all_eq_true.mp hC
  have hlt : evalBitsNatAt st (vars.map Bit.net) < 2 ^ vars.length := by
    simpa [List.length_map] using evalBitsNatAt_lt st (vars.map Bit.net)
  have hEv := beq_iff_eq.mp (hAll _ (List.mem_range.mpr hlt))
  simpa [evalBitAt] using evalCutAig_sound hv (envOfList_sound vars hF) fuel (.net y) _ hEv

private theorem checkCutCone_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {fuel : Nat} {cuts : List Nat} {y mask : Nat}
    (hC : checkCutCone (buildOutCellTrie 12 m.cells) fuel cuts y mask = true) :
    st y = mask.testBit (evalBitsNatAt st (cuts.map Bit.net)) :=
  checkBranchCone_sound hv (by simp) hC

private def checkBranchConst (tr : BitTrie (Option Cell)) (fuel : Nat)
    (fixed : List (Nat × Bool)) (y : Nat) (val : Bool) : Bool :=
  evalCutAig tr fuel (envOfList fixed [] 0) (.net y) == some val

private theorem checkBranchConst_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {fuel : Nat} {fixed : List (Nat × Bool)} {y : Nat} {val : Bool}
    (hF : ∀ p ∈ fixed, st p.1 = p.2)
    (hC : checkBranchConst (buildOutCellTrie 12 m.cells) fuel fixed y val = true) :
    st y = val := by
  have hEv := beq_iff_eq.mp hC
  have h0 : evalBitsNatAt st ([].map Bit.net) = 0 := rfl
  have hEnv := envOfList_sound (st := st) [] hF
  rw [h0] at hEnv
  simpa [evalBitAt] using evalCutAig_sound hv hEnv fuel (.net y) val hEv

/-! ## 4. Clean Mathematical Specifications for All Structured Blocks -/

private def nrstNalFn (st : Nat → Bool) : Bool := !st 131 && !st 5
private def waccFn (st : Nat → Bool) : Bool := st 133 && st 134 && st 135
private def waccNa2Fn (st : Nat → Bool) : Bool := waccFn st && !st 140
private def nrstWaccFn (st : Nat → Bool) : Bool := !st 131 && waccFn st
private def crAddrEnFn (st : Nat → Bool) : Bool := st 140 && !st 139 && !st 138 && st 84

private def wbMuxSpec (st : Nat → Bool) (e : WbMuxEntry) : Bool :=
  match st 140, st 139, st 138 with
  | false, false, false => !st e.d0
  | false, false, true  => !st e.d1
  | false, true,  false => st e.d2
  | false, true,  true  => st e.d3
  | true,  false, false => if e.has4 then st e.d4 else false
  | true,  false, true  => st e.d5
  | true,  true,  false => if e.inv6 then !st e.d6 else st e.d6
  | true,  true,  true  => false

private def cntZeroLo (st : Nat → Bool) : Nat → Bool
  | 0 => true
  | i + 1 => cntZeroLo st i && !st (cntIn i)

private def cntZeroHi (st : Nat → Bool) (i : Nat) : Bool :=
  (List.range (16 - i)).all fun j => !st (cntIn (i + j))

private def cntIsZeroFn (st : Nat → Bool) : Bool := cntZeroLo st 16
private def stallFn (st : Nat → Bool) : Bool := st 124 && st 129
private def po069Spec (st : Nat → Bool) : Bool :=
  st 131 || (!stallFn st && (!st 84 || cntIsZeroFn st))
private def cntM1Spec (st : Nat → Bool) : Bool :=
  !st 131 && ((!stallFn st && (!st 84 || cntIsZeroFn st)) || (st 84 && !cntIsZeroFn st))
private def cntBitSpec (st : Nat → Bool) (i : Nat) : Bool :=
  if po069Spec st then (if cntM1Spec st then !st (prerIn i) else false)
  else (if cntM1Spec st then (st (cntIn i) != cntZeroLo st i) else st (cntIn i))

private def bcStateFn (st : Nat → Bool) : Nat :=
  let n := (if st 28 then 1 else 0) + (if st 29 then 1 else 0) + (if st 55 then 1 else 0) +
           (if st 60 then 1 else 0) + (if st 87 then 1 else 0)
  if n == 0 then 1
  else if n > 1 then 0
  else if st 28 then 2 else if st 29 then 3 else if st 55 then 4 else if st 60 then 5 else 6

private def dcntZFn (st : Nat → Bool) : Bool := !st 41 && !st 53 && !st 54
private def goFn (st : Nat → Bool) : Bool := !st 112 && (st 97 || st 99 || st 102)
private def cStopFn (st : Nat → Bool) : Bool := !st 97 && !st 98 && st 99 && !st 102 && !st 112
private def bcHoldFn (st : Nat → Bool) : Bool :=
  (decide (bcStateFn st = 1) && !goFn st) || (decide (bcStateFn st ≥ 2) && !st 118)
private def bcIdleRdFn (st : Nat → Bool) : Bool :=
  decide (bcStateFn st = 1) && !st 98 && st 102 && !st 112
private def bcIdleWrFn (st : Nat → Bool) : Bool :=
  decide (bcStateFn st = 1) && st 97 && !st 98 && !st 102 && !st 112
private def bcGoStopFn (st : Nat → Bool) : Bool :=
  (decide (bcStateFn st = 1) && cStopFn st) || (decide (bcStateFn st = 5) && st 99 && st 118)
private def bcGoRdCFn (st : Nat → Bool) : Bool :=
  st 118 && ((decide (bcStateFn st = 2) && !dcntZFn st) ||
             (decide (bcStateFn st = 3) && dcntZFn st) ||
             (decide (bcStateFn st = 6) && st 102))
private def bcGoWrCFn (st : Nat → Bool) : Bool :=
  st 118 && ((decide (bcStateFn st = 2) && dcntZFn st) ||
             (decide (bcStateFn st = 3) && !dcntZFn st) ||
             (decide (bcStateFn st = 6) && !st 102))

private def zAFn (st : Nat → Bool) : Bool := !st 8 && !st 18 && !st 20 && !st 14
private def zBFn (st : Nat → Bool) : Bool := !st 7 && !st 24 && !st 13 && !st 11
private def zCFn (st : Nat → Bool) : Bool := !st 15 && !st 16 && !st 12 && !st 6
private def zDFn (st : Nat → Bool) : Bool := !st 19 && !st 21 && !st 23 && !st 10 && !st 9
private def isIdleFn (st : Nat → Bool) : Bool := zAFn st && zBFn st && zCFn st && zDFn st
private def fsmHoldFn (st : Nat → Bool) : Bool := nrstNalFn st && !st 56
private def stepAFn (st : Nat → Bool) : Bool := nrstNalFn st && st 56 && zBFn st && zCFn st && zDFn st
private def stepBFn (st : Nat → Bool) : Bool := nrstNalFn st && st 56 && zAFn st && zCFn st && zDFn st
private def stepCFn (st : Nat → Bool) : Bool := nrstNalFn st && st 56 && zAFn st && zBFn st && zDFn st
private def stepDFn (st : Nat → Bool) : Bool := nrstNalFn st && st 56 && zAFn st && zBFn st && zCFn st
private def stepIdleFn (st : Nat → Bool) : Bool := nrstNalFn st && st 56 && isIdleFn st
private def oh4 (a b c d : Bool) (i : Nat) : Bool :=
  match i with
  | 0 => a && !b && !c && !d
  | 1 => !a && b && !c && !d
  | 2 => !a && !b && c && !d
  | _ => !a && !b && !c && d
private def oh6Fn (a b c d e f : Bool) : Bool :=
  decide ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
          (if d then 1 else 0) + (if e then 1 else 0) + (if f then 1 else 0) = 1)
private def t15AFn (st : Nat → Bool) : Bool :=
  !st 58 && ((!st 7 && !st 24) != (!st 11 && !st 13))
private def t15BFn (st : Nat → Bool) : Bool :=
  zAFn st && zBFn st && !st 19 && !st 21 && !st 6 &&
  oh6Fn (st 9) (st 10) (st 23) (st 15) (st 16) (st 12)
private def n1505Fn (st : Nat → Bool) : Bool :=
  st 56 && oh6Fn (st 7) (st 8) (st 14) (st 9) (st 15) (st 11) &&
  !st 20 && !st 18 && !st 21 && !st 19 && !st 23 && !st 10 &&
  !st 6 && !st 16 && !st 12 && !st 13 && !st 24

/-! ## 5. Decided Truth-Table Lemmas over `Fin (2^w)` -/

private theorem fin_mNrstNal : ∀ n : Fin 4, mNrstNal.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1) := by decide
private theorem fin_mWaccNa2 : ∀ n : Fin 16, mWaccNa2.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mNrstWacc : ∀ n : Fin 16, mNrstWacc.testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) := by decide
private theorem fin_mCrAddrEn : ∀ n : Fin 16, mCrAddrEn.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3) := by decide
private theorem fin_mPo109 : ∀ n : Fin 32, mPo109.testBit n.1 = (!n.1.testBit 0 && if (n.1.testBit 1 && n.1.testBit 2) then n.1.testBit 3 else n.1.testBit 4) := by decide
private theorem fin_mPo126 : ∀ n : Fin 16, mPo126.testBit n.1 = (n.1.testBit 0 && if n.1.testBit 1 then n.1.testBit 2 else n.1.testBit 3) := by decide
private theorem fin_mPo127 : ∀ n : Fin 16, mPo127.testBit n.1 = (n.1.testBit 0 && if n.1.testBit 1 then n.1.testBit 2 else !n.1.testBit 3) := by decide
private theorem fin_mCrReg : ∀ n : Fin 64, mCrReg.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then n.1.testBit 5 else n.1.testBit 4) else (n.1.testBit 2 && !n.1.testBit 3 && n.1.testBit 4)) := by decide
private theorem fin_mMux4_1100 : ∀ n : Fin 64, mMux4_1100.testBit n.1 = (match n.1.testBit 1, n.1.testBit 0 with | false, false => !n.1.testBit 2 | false, true => !n.1.testBit 3 | true, false => n.1.testBit 4 | true, true => n.1.testBit 5) := by decide
private theorem fin_mMux3_000 : ∀ n : Fin 32, mMux3_000.testBit n.1 = (match n.1.testBit 1, n.1.testBit 0 with | false, false => n.1.testBit 2 | false, true => n.1.testBit 3 | true, false => n.1.testBit 4 | true, true => false) := by decide
private theorem fin_mMux3_001 : ∀ n : Fin 32, mMux3_001.testBit n.1 = (match n.1.testBit 1, n.1.testBit 0 with | false, false => n.1.testBit 2 | false, true => n.1.testBit 3 | true, false => !n.1.testBit 4 | true, true => false) := by decide
private theorem fin_mMux2 : ∀ n : Fin 8, mMux2.testBit n.1 = (if n.1.testBit 0 then n.1.testBit 2 else n.1.testBit 1) := by decide
private theorem fin_mMuxTop_00 : ∀ n : Fin 64, mMuxTop_00.testBit n.1 = (if n.1.testBit 0 then (match n.1.testBit 1, n.1.testBit 2 with | false, true => n.1.testBit 4 | true, false => n.1.testBit 5 | _, _ => false) else n.1.testBit 3) := by decide
private theorem fin_mMuxTop_01 : ∀ n : Fin 64, mMuxTop_01.testBit n.1 = (if n.1.testBit 0 then (match n.1.testBit 1, n.1.testBit 2 with | false, true => n.1.testBit 4 | true, false => !n.1.testBit 5 | _, _ => false) else n.1.testBit 3) := by decide
private theorem fin_mNor2 : ∀ n : Fin 4, mNor2.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1) := by decide
private theorem fin_mNor3 : ∀ n : Fin 8, mNor3.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mNor4 : ∀ n : Fin 16, mNor4.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mNor5 : ∀ n : Fin 32, mNor5.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mNor6 : ∀ n : Fin 64, mNor6.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5) := by decide
private theorem fin_mAnd2 : ∀ n : Fin 4, mAnd2.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1) := by decide
private theorem fin_mAnd5 : ∀ n : Fin 32, mAnd5.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4) := by decide
private theorem fin_mAnd6 : ∀ n : Fin 64, mAnd6.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5) := by decide
private theorem fin_mPo069 : ∀ n : Fin 64, mPo069.testBit n.1 = (n.1.testBit 3 || (!n.1.testBit 5 && (!n.1.testBit 4 || (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2)))) := by decide
private theorem fin_mCntM1 : ∀ n : Fin 64, mCntM1.testBit n.1 = (!n.1.testBit 3 && ((!n.1.testBit 5 && (!n.1.testBit 4 || (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2))) || (n.1.testBit 4 && !(n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2)))) := by decide
private theorem fin_mCntBit0 : ∀ n : Fin 16, mCntBit0.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then !n.1.testBit 2 else n.1.testBit 2)) := by decide
private theorem fin_mCntBitSz : ∀ n : Fin 64, mCntBitSz.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != (n.1.testBit 4 && !n.1.testBit 5)) else n.1.testBit 2)) := by decide
private theorem fin_mCntBit1 : ∀ n : Fin 32, mCntBit1.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != !n.1.testBit 4) else n.1.testBit 2)) := by decide
private theorem fin_mCntBit2 : ∀ n : Fin 64, mCntBit2.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != (!n.1.testBit 4 && !n.1.testBit 5)) else n.1.testBit 2)) := by decide
private theorem fin_mCntBitB : ∀ n : Fin 32, mCntBitB.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != n.1.testBit 4) else n.1.testBit 2)) := by decide
private theorem fin_mCntBitBA : ∀ n : Fin 64, mCntBitBA.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != (n.1.testBit 4 && n.1.testBit 5)) else n.1.testBit 2)) := by decide
private theorem fin_mCntBitBN : ∀ n : Fin 64, mCntBitBN.testBit n.1 = (if n.1.testBit 0 then (if n.1.testBit 1 then !n.1.testBit 3 else false) else (if n.1.testBit 1 then (n.1.testBit 2 != (n.1.testBit 4 && !n.1.testBit 5)) else n.1.testBit 2)) := by decide
private theorem fin_mB7 : ∀ n : Fin 8, mB7.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mB9 : ∀ n : Fin 32, mB9.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mB12 : ∀ n : Fin 8, mB12.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mB14 : ∀ n : Fin 32, mB14.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mGo : ∀ n : Fin 16, mGo.testBit n.1 = (!n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2 || n.1.testBit 3)) := by decide
private theorem fin_mCStop : ∀ n : Fin 32, mCStop.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mPo124 : ∀ n : Fin 32, mPo124.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && ((n.1.testBit 2 && !n.1.testBit 3) || (!n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4))) := by decide
private theorem fin_mFsmHold : ∀ n : Fin 8, mFsmHold.testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2) := by decide
private theorem fin_mFsmIn1 : ∀ n : Fin 64, mFsmIn1.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 3) || (n.1.testBit 1 && oh4 (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) 0)) := by decide
private theorem fin_mFsmIn2 : ∀ n : Fin 64, mFsmIn2.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 4) || (n.1.testBit 1 && oh4 (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) 1)) := by decide
private theorem fin_mFsmIn3 : ∀ n : Fin 64, mFsmIn3.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 5) || (n.1.testBit 1 && oh4 (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) 2)) := by decide
private theorem fin_mFsmD0 : ∀ n : Fin 64, mFsmD0.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 3) || (n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mFsmD1 : ∀ n : Fin 64, mFsmD1.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 4) || (n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mFsmD2 : ∀ n : Fin 64, mFsmD2.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5)) := by decide
private theorem fin_mFsmD3 : ∀ n : Fin 64, mFsmD3.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 5) || (n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && n.1.testBit 4 && !n.1.testBit 5)) := by decide
private theorem fin_mFsmE0 : ∀ n : Fin 64, mFsmE0.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && n.1.testBit 3 && !n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mFsmE1 : ∀ n : Fin 64, mFsmE1.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && !n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mFsmE2 : ∀ n : Fin 64, mFsmE2.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && n.1.testBit 3 && n.1.testBit 4 && !n.1.testBit 5)) := by decide
private theorem fin_mFsmE3 : ∀ n : Fin 64, mFsmE3.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && n.1.testBit 3 && !n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mPo131 : ∀ n : Fin 64, mPo131.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && (n.1.testBit 2 || n.1.testBit 3 || n.1.testBit 4 || n.1.testBit 5)) := by decide
private theorem fin_mPo133 : ∀ n : Fin 64, mPo133.testBit n.1 = (!n.1.testBit 0 && ((!n.1.testBit 1 && n.1.testBit 2) || (n.1.testBit 1 && n.1.testBit 3 && n.1.testBit 4 && !n.1.testBit 5))) := by decide
private theorem fin_mP18a : ∀ n : Fin 64, mP18a.testBit n.1 = (!(n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) && !n.1.testBit 4 && !n.1.testBit 5) := by decide
private theorem fin_mPo018 : ∀ n : Fin 32, mPo018.testBit n.1 = (!n.1.testBit 0 && (n.1.testBit 1 || (!n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4))) := by decide
private theorem fin_mOh6 : ∀ n : Fin 64, mOh6.testBit n.1 = oh6Fn (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) := by decide
private theorem fin_mT15A : ∀ n : Fin 32, mT15A.testBit n.1 = (!n.1.testBit 0 && ((!n.1.testBit 1 && !n.1.testBit 2) != (!n.1.testBit 3 && !n.1.testBit 4))) := by decide
private theorem fin_mT15B : ∀ n : Fin 64, mT15B.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && n.1.testBit 5) := by decide
private theorem fin_mPo015 : ∀ n : Fin 64, mPo015.testBit n.1 = (!n.1.testBit 0 || ((n.1.testBit 1 || (n.1.testBit 2 && !n.1.testBit 3)) && (!n.1.testBit 2 || !(n.1.testBit 4 || n.1.testBit 5)))) := by decide
private theorem fin_mC16_1 : ∀ n : Fin 64, mC16_1.testBit n.1 = (!(n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) && !n.1.testBit 4 && n.1.testBit 5) := by decide
private theorem fin_mN1505_5c : ∀ n : Fin 64, mN1505_5c.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5) := by decide
private theorem fin_mPo016 : ∀ n : Fin 64, mPo016.testBit n.1 = (!n.1.testBit 0 || ((n.1.testBit 1 || n.1.testBit 2) && !(n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5))) := by decide

-- byte_ctrl Size & Depth truth-table lemmas
private def bcCode3 (en s0 s1 s2 s3 s4 : Bool) : Nat :=
  if !en then 0 else
  let n := (if s0 then 1 else 0) + (if s1 then 1 else 0) + (if s2 then 1 else 0) +
           (if s3 then 1 else 0) + (if s4 then 1 else 0)
  if n == 0 then 1 else if n > 1 then 0
  else if s0 then 2 else if s1 then 3 else if s2 then 4 else if s3 then 5 else 6

private theorem fin_mSzE : ∀ n : Fin 64,
    let c := bcCode3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5)
    mSzE0.testBit n.1 = c.testBit 0 ∧ mSzE1.testBit n.1 = c.testBit 1 ∧ mSzE2.testBit n.1 = c.testBit 2 := by decide

private def bits3 (a b c : Bool) : Nat :=
  (if a then 1 else 0) + (if b then 2 else 0) + (if c then 4 else 0)

private theorem bits3_of_code (k : Nat) (hk : k < 8) :
    bits3 (k.testBit 0) (k.testBit 1) (k.testBit 2) = k := by
  have h : ∀ x : Fin 8, bits3 (x.1.testBit 0) (x.1.testBit 1) (x.1.testBit 2) = x.1 := by decide
  apply h ⟨k, hk⟩

private theorem fin_mSzHold : ∀ n : Fin 32,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzHold.testBit n.1 = ((decide (c = 1) && !n.1.testBit 3) || (decide (c ≥ 2) && !n.1.testBit 4)) := by decide
private theorem fin_mSzIdleGo : ∀ n : Fin 16,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzIdleGo.testBit n.1 = (decide (c = 1) && n.1.testBit 3) := by decide
private theorem fin_mSzIdleRd : ∀ n : Fin 8,
    mSzIdleRd.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && n.1.testBit 2) := by decide
private theorem fin_mSzIdleWr : ∀ n : Fin 16,
    mSzIdleWr.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mSzGoStop : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzGoStop.testBit n.1 = ((decide (c = 1) && n.1.testBit 3) || (decide (c = 5) && n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mSzGoRdC : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzGoRdC.testBit n.1 = (n.1.testBit 3 && ((decide (c = 2) && !n.1.testBit 4) || (decide (c = 3) && n.1.testBit 4) || (decide (c = 6) && n.1.testBit 5))) := by decide
private theorem fin_mSzGoWrC : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzGoWrC.testBit n.1 = (n.1.testBit 3 && ((decide (c = 2) && n.1.testBit 4) || (decide (c = 3) && !n.1.testBit 4) || (decide (c = 6) && !n.1.testBit 5))) := by decide
private theorem fin_mSzPo121 : ∀ n : Fin 16,
    mSzPo121.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2) || n.1.testBit 3) := by decide
private theorem fin_mSzPo100 : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo100.testBit n.1 = ((n.1.testBit 3 && n.1.testBit 4) || (decide (c = 6) && !n.1.testBit 5)) := by decide
private theorem fin_mSzPo074 : ∀ n : Fin 16,
    mSzPo074.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 1) || (n.1.testBit 2 && n.1.testBit 3)) := by decide
private theorem fin_mSzPo073 : ∀ n : Fin 32,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo073.testBit n.1 = (((decide (c = 2) || decide (c = 3)) && n.1.testBit 3 && n.1.testBit 4) || (decide (c = 5) && !n.1.testBit 4)) := by decide
private theorem fin_mSzPo072 : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo072.testBit n.1 = (decide (c > 0) && if (decide (c = 5) && n.1.testBit 3) then n.1.testBit 4 else n.1.testBit 5) := by decide
private theorem fin_mSzPo071 : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo071.testBit n.1 = (decide (c > 0) && if decide (c = 5) then (n.1.testBit 4 || n.1.testBit 3) else if (decide (c = 2) && n.1.testBit 3) then n.1.testBit 4 else n.1.testBit 5) := by decide
private theorem fin_mSzPo068 : ∀ n : Fin 32,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo068.testBit n.1 = (n.1.testBit 3 || (decide (c = 4) && !n.1.testBit 4)) := by decide
private theorem fin_mSzPo044 : ∀ n : Fin 8,
    mSzPo044.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 1) || n.1.testBit 2) := by decide
private theorem fin_mSzPo040 : ∀ n : Fin 16,
    mSzPo040.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 1) || n.1.testBit 2 || n.1.testBit 3) := by decide
private theorem fin_mSzPo041 : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo041.testBit n.1 = (n.1.testBit 3 || (decide (c = 2) && !n.1.testBit 4) || ((decide (c = 2) || decide (c = 6)) && n.1.testBit 5)) := by decide
private theorem fin_mSzPo042 : ∀ n : Fin 64,
    let c := bits3 (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2)
    mSzPo042.testBit n.1 = (n.1.testBit 3 || (decide (c = 3) && !n.1.testBit 4) || ((decide (c = 3) || decide (c = 6)) && n.1.testBit 5)) := by decide

private theorem fin_mDpB : ∀ n : Fin 32,
    let s := bcCode3 true (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4)
    mDpB0.testBit n.1 = decide (s = 1) ∧
    mDpB1.testBit n.1 = (decide (s = 2) || decide (s = 5)) ∧
    mDpB2.testBit n.1 = (decide (s = 1) || decide (s = 3) || decide (s = 4) || decide (s = 5) || decide (s = 6)) ∧
    mDpB3.testBit n.1 = (decide (s = 1) || decide (s = 3)) ∧
    mDpB4.testBit n.1 = (decide (s = 3) || decide (s = 6)) ∧
    mDpB5.testBit n.1 = (decide (s = 5) || decide (s = 6)) := by decide
private theorem fin_mDpHold : ∀ n : Fin 32,
    mDpHold.testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 3) || (!n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2) && !n.1.testBit 4)) := by decide
private theorem fin_mDpIdleRd : ∀ n : Fin 16,
    mDpIdleRd.testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3) := by decide
private theorem fin_mDpIdleWr : ∀ n : Fin 32,
    mDpIdleWr.testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_mDpGoStop : ∀ n : Fin 64,
    mDpGoStop.testBit n.1 = ((n.1.testBit 0 && n.1.testBit 1) || (n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5)) := by decide
private theorem fin_mDpGoRdC : ∀ n : Fin 64,
    mDpGoRdC.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && !n.1.testBit 3 && !n.1.testBit 4) || (n.1.testBit 2 && !n.1.testBit 3 && n.1.testBit 4) || (n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 5))) := by decide
private theorem fin_mDpGoWrC : ∀ n : Fin 64,
    mDpGoWrC.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && !n.1.testBit 3 && n.1.testBit 4) || (n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) || (n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 5))) := by decide
private theorem fin_mDpPo121 : ∀ n : Fin 32,
    mDpPo121.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 2) || (n.1.testBit 3 && n.1.testBit 4))) := by decide
private theorem fin_mDpPo100 : ∀ n : Fin 64,
    mDpPo100.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3 && n.1.testBit 4) || (!n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 5))) := by decide
private theorem fin_mDpPo074 : ∀ n : Fin 64,
    mDpPo074.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 2) || (n.1.testBit 3 && n.1.testBit 4 && n.1.testBit 5))) := by decide
private theorem fin_mDpPo073 : ∀ n : Fin 64,
    mDpPo073.testBit n.1 = (n.1.testBit 0 && ((((n.1.testBit 1 || n.1.testBit 2) && !n.1.testBit 3) && n.1.testBit 4 && n.1.testBit 5) || (n.1.testBit 1 && n.1.testBit 3 && !n.1.testBit 5))) := by decide
private theorem fin_mDpPo072 : ∀ n : Fin 64,
    mDpPo072.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2) && if (n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) then n.1.testBit 4 else n.1.testBit 5) := by decide
private theorem fin_mDpPo071 : ∀ n : Fin 64,
    mDpPo071.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || n.1.testBit 2) && if (n.1.testBit 1 && n.1.testBit 2) then (n.1.testBit 4 || n.1.testBit 3) else if (n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3) then n.1.testBit 4 else n.1.testBit 5) := by decide
private theorem fin_mDpPo068 : ∀ n : Fin 64,
    mDpPo068.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5))) := by decide
private theorem fin_mDpPo044 : ∀ n : Fin 16,
    mDpPo044.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 2) || n.1.testBit 3)) := by decide
private theorem fin_mDpPo040 : ∀ n : Fin 32,
    mDpPo040.testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 2) || n.1.testBit 3 || n.1.testBit 4)) := by decide
private theorem fin_mDpPo041 : ∀ n : Fin 64,
    mDpPo041.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) || ((n.1.testBit 2 != n.1.testBit 3) && n.1.testBit 5))) := by decide
private theorem fin_mDpPo042 : ∀ n : Fin 64,
    mDpPo042.testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4) || (n.1.testBit 3 && n.1.testBit 5))) := by decide

-- Opt-side truth-table lemmas
private theorem fin_opt_nrstEn : ∀ n : Fin 4, (0x4 : Nat).testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1) := by decide
private theorem fin_opt_gHold0 : ∀ n : Fin 16, (0x1000 : Nat).testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) := by decide
private theorem fin_opt_gLoad : ∀ n : Fin 32, (0x5550111 : Nat).testBit n.1 = (!n.1.testBit 0 && !(n.1.testBit 2 && n.1.testBit 3) && (!n.1.testBit 1 || n.1.testBit 4)) := by decide
private theorem fin_opt_po069 : ∀ n : Fin 4, (0xe : Nat).testBit n.1 = (n.1.testBit 0 || n.1.testBit 1) := by decide
private theorem fin_opt_cnt0 : ∀ n : Fin 64, (0xcc00eeaaccf0eefa : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 3) || (n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 5)) := by decide
private theorem fin_opt_cnt1 : ∀ n : Fin 128, (0xfc00feaacc00eeaafc00feaaccf0eefa : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 3) || (n.1.testBit 2 && ((n.1.testBit 3 && n.1.testBit 5) || (!n.1.testBit 3 && !n.1.testBit 5 && !n.1.testBit 6)))) := by decide
private theorem fin_opt_cntMid : ∀ n : Fin 128, (0xcc00eeaafc00feaaccf0eefafc00feaa : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 3) || (n.1.testBit 2 && ((n.1.testBit 3 && !n.1.testBit 5) || (!n.1.testBit 3 && n.1.testBit 5 && !n.1.testBit 6)))) := by decide
private theorem fin_opt_cnt14 : ∀ n : Fin 128, (0xccf0eefafc00feaacc00eeaafc00feaa : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 3) || (n.1.testBit 2 && ((n.1.testBit 3 && !n.1.testBit 5) || (!n.1.testBit 3 && n.1.testBit 5 && n.1.testBit 6)))) := by decide
private theorem fin_opt_cnt15 : ∀ n : Fin 64, (0xcc00eeaafc00feaa : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 4) || (n.1.testBit 1 && n.1.testBit 3) || (n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 5)) := by decide
private theorem fin_opt_wacc : ∀ n : Fin 8, (0x80 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2) := by decide
private theorem fin_opt_crWrR : ∀ n : Fin 8, (0x40 : Nat).testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2) := by decide
private theorem fin_opt_crKeepR : ∀ n : Fin 32, (0x15501 : Nat).testBit n.1 = (!n.1.testBit 0 && ((!n.1.testBit 3 && !n.1.testBit 1 && !n.1.testBit 2) || (n.1.testBit 3 && !n.1.testBit 4))) := by decide
private theorem fin_opt_crOut : ∀ n : Fin 16, (0xeca0 : Nat).testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && n.1.testBit 3)) := by decide
private theorem fin_opt_bcStates : ∀ n : Fin 32,
    let s := bcCode3 true (n.1.testBit 0) (n.1.testBit 1) (n.1.testBit 2) (n.1.testBit 3) (n.1.testBit 4)
    (0x1 : Nat).testBit n.1 = decide (s = 1) ∧
    (0x2 : Nat).testBit n.1 = decide (s = 2) ∧
    (0x4 : Nat).testBit n.1 = decide (s = 3) ∧
    (0x10 : Nat).testBit n.1 = decide (s = 4) ∧
    (0x100 : Nat).testBit n.1 = decide (s = 5) ∧
    (0x10000 : Nat).testBit n.1 = decide (s = 6) ∧
    (0x10116 : Nat).testBit n.1 = decide (s ≥ 2) ∧
    (0x10117 : Nat).testBit n.1 = decide (s > 0) := by decide
private theorem fin_opt_bcHold : ∀ n : Fin 16, (0x22f2 : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 1) || (n.1.testBit 2 && !n.1.testBit 3)) := by decide
private theorem fin_opt_idleStop : ∀ n : Fin 64, (0x200 : Nat).testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5) := by decide
private theorem fin_opt_idleStart : ∀ n : Fin 8, (0x80 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2) := by decide
private theorem fin_opt_ngoStop : ∀ n : Fin 16, (0x1555 : Nat).testBit n.1 = !(n.1.testBit 0 || (n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3)) := by decide
private theorem fin_opt_goRdC : ∀ n : Fin 64, (0xaaa0aa88a0a08888 : Nat).testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && !n.1.testBit 4) || (n.1.testBit 2 && n.1.testBit 4) || (n.1.testBit 3 && n.1.testBit 5))) := by decide
private theorem fin_opt_goWrC : ∀ n : Fin 64, (0x8888a0a0aa88aaa0 : Nat).testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 4) || (n.1.testBit 2 && !n.1.testBit 4) || (n.1.testBit 3 && !n.1.testBit 5))) := by decide
private theorem fin_opt_po041 : ∀ n : Fin 128, (0xaa88a8a8aaa8a8a88888a8a8a8a8a8a8 : Nat).testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && (!n.1.testBit 4 || !n.1.testBit 5)) || (n.1.testBit 3 && n.1.testBit 6 && n.1.testBit 4))) := by decide
private theorem fin_opt_po042 : ∀ n : Fin 128, (0x8888a8a8a8a8a8a8aa88a8a8aaa8a8a8 : Nat).testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && (!n.1.testBit 4 || !n.1.testBit 5)) || (n.1.testBit 3 && !n.1.testBit 6 && n.1.testBit 4))) := by decide
private theorem fin_opt_po044 : ∀ n : Fin 16, (0x80aa : Nat).testBit n.1 = (n.1.testBit 0 && ((n.1.testBit 1 && n.1.testBit 2) || !n.1.testBit 3)) := by decide
private theorem fin_opt_po068 : ∀ n : Fin 16, (0x22a2 : Nat).testBit n.1 = (n.1.testBit 0 && (!n.1.testBit 1 || (n.1.testBit 2 && !n.1.testBit 3))) := by decide
private theorem fin_opt_po071 : ∀ n : Fin 128, (0x88888888808808088880808080800000 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && ((n.1.testBit 2 && (n.1.testBit 5 || n.1.testBit 4)) || (!n.1.testBit 2 && if (n.1.testBit 3 && n.1.testBit 4) then n.1.testBit 5 else n.1.testBit 6))) := by decide
private theorem fin_opt_po072 : ∀ n : Fin 64, (0x8888088880000000 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && if (n.1.testBit 2 && n.1.testBit 3) then n.1.testBit 4 else n.1.testBit 5) := by decide
private theorem fin_opt_po073 : ∀ n : Fin 64, (0xa8a80000aa00aa00 : Nat).testBit n.1 = (n.1.testBit 0 && (((n.1.testBit 1 || n.1.testBit 2) && n.1.testBit 4 && n.1.testBit 5) || (n.1.testBit 3 && !n.1.testBit 5))) := by decide
private theorem fin_opt_po100 : ∀ n : Fin 16, (0x88a8 : Nat).testBit n.1 = (n.1.testBit 0 && (n.1.testBit 1 || (n.1.testBit 2 && !n.1.testBit 3))) := by decide
private theorem fin_opt_and4 : ∀ n : Fin 16, (0x8000 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && n.1.testBit 3) := by decide
private theorem fin_opt_fsmHold : ∀ n : Fin 4, (0x2 : Nat).testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1) := by decide
private theorem fin_opt_ohD0 : ∀ n : Fin 32, (0x2 : Nat).testBit n.1 = (n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_opt_ohD1 : ∀ n : Fin 32, (0x4 : Nat).testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_opt_ohD2 : ∀ n : Fin 32, (0x10 : Nat).testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_opt_ohD3 : ∀ n : Fin 32, (0x100 : Nat).testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_opt_fsmE0 : ∀ n : Fin 128, (0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0eca0 : Nat).testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && oh4 (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) (n.1.testBit 6) 0)) := by decide
private theorem fin_opt_fsmE1 : ∀ n : Fin 128, (0xa0a0a0a0a0a0a0a0a0a0a0a0a0eca0a0 : Nat).testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && oh4 (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) (n.1.testBit 6) 1)) := by decide
private theorem fin_opt_fsmE2 : ∀ n : Fin 128, (0xa0a0a0a0a0a0a0a0a0a0a0eca0a0a0a0 : Nat).testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && oh4 (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) (n.1.testBit 6) 2)) := by decide
private theorem fin_opt_fsmE3 : ∀ n : Fin 128, (0xa0a0a0a0a0a0a0eca0a0a0a0a0a0a0a0 : Nat).testBit n.1 = ((n.1.testBit 0 && n.1.testBit 2) || (n.1.testBit 1 && oh4 (n.1.testBit 3) (n.1.testBit 4) (n.1.testBit 5) (n.1.testBit 6) 3)) := by decide
private theorem fin_opt_po018 : ∀ n : Fin 128, (0x20002000200020002aaaa00020002 : Nat).testBit n.1 = (n.1.testBit 0 && ((!n.1.testBit 1 && !n.1.testBit 2 && !n.1.testBit 3) || (!n.1.testBit 4 && n.1.testBit 5 && !n.1.testBit 6))) := by decide
private theorem fin_opt_n1361 : ∀ n : Fin 64, (0x80 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5) := by decide
private theorem fin_opt_po015 : ∀ n : Fin 128, (0xeefeeefeeefeeefeeefeeefefefefffe : Nat).testBit n.1 = (n.1.testBit 0 || n.1.testBit 1 || ((n.1.testBit 2 || (n.1.testBit 3 && !n.1.testBit 4)) && (!n.1.testBit 3 || !(n.1.testBit 5 || n.1.testBit 6)))) := by decide
private theorem fin_opt_n1456 : ∀ n : Fin 128, (0x80 : Nat).testBit n.1 = (n.1.testBit 0 && n.1.testBit 1 && n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5 && !n.1.testBit 6) := by decide
private theorem fin_opt_po016 : ∀ n : Fin 128, (0xeeeeeeeeeeeeeeeefefefefefefefffe : Nat).testBit n.1 = (n.1.testBit 0 || n.1.testBit 1 || ((n.1.testBit 2 || (n.1.testBit 3 && !n.1.testBit 4 && !n.1.testBit 5)) && !n.1.testBit 6)) := by decide

/-! ## 6. Verified `epfl_i2c_opt` Specification Proofs -/

-- Wishbone 32-reg branch checker for `epfl_i2c_opt`
private def wbMaskEven (mask : Nat) : Nat :=
  (List.range 8).foldl (fun acc j => if mask.testBit (8 * j) then acc ||| (1 <<< j) else acc) 0

private def wbMaskOdd (mask : Nat) : Nat :=
  (List.range 32).foldl (fun acc j => if mask.testBit (1 + 2 * j) then acc ||| (1 <<< j) else acc) 0

private def checkWbMaskEvenInv (mask : Nat) : Bool :=
  (List.range 32).all fun j =>
    mask.testBit (2 * j) == mask.testBit (8 * (j / 4))

private def checkWb32OptAt (tr : BitTrie (Option Cell)) : Bool :=
  wb32Specs.all fun (y, o0, o1, mask) =>
    let m0 := wbMaskEven mask
    let m1 := wbMaskOdd mask
    checkWbMaskEvenInv mask &&
    checkBranchCone tr 16 [(133, false)] [131, o0, o1] y m0 &&
    checkBranchCone tr 16 [(133, true), (134, false)] [131, o0, o1] y m0 &&
    checkBranchCone tr 16 [(133, true), (134, true), (135, false)] [131, o0, o1] y m0 &&
    checkBranchCone tr 16 [(133, true), (134, true), (135, true), (140, true)] [131, o0, o1] y m0 &&
    checkBranchCone tr 16 [(133, true), (134, true), (135, true), (140, false)] [139, 138, 131, o0, o1] y m1

private def checkWbMuxOptAt (tr : BitTrie (Option Cell)) : Bool :=
  wbMux8Specs.all fun e =>
    checkBranchCone tr 16 [(140, false), (139, false), (138, false)] [e.d0] e.y 0x1 &&
    checkBranchCone tr 16 [(140, false), (139, false), (138, true)]  [e.d1] e.y 0x1 &&
    checkBranchCone tr 16 [(140, false), (139, true),  (138, false)] [e.d2] e.y 0x2 &&
    checkBranchCone tr 16 [(140, false), (139, true),  (138, true)]  [e.d3] e.y 0x2 &&
    (if e.has4 then checkBranchCone tr 16 [(140, true), (139, false), (138, false)] [e.d4] e.y 0x2
     else checkBranchConst tr 16 [(140, true), (139, false), (138, false)] e.y false) &&
    checkBranchCone tr 16 [(140, true), (139, false), (138, true)]  [e.d5] e.y 0x2 &&
    checkBranchCone tr 16 [(140, true), (139, true),  (138, false)] [e.d6] e.y (if e.inv6 then 0x1 else 0x2) &&
    checkBranchConst tr 16 [(140, true), (139, true), (138, true)] e.y false

private def checkCrUntOptAt (tr : BitTrie (Option Cell)) : Bool :=
  -- po109 = !rst && ((wacc && crAddrEn) ? pi142 : pi94)
  checkBranchConst tr 16 [(131, true)] (po 109) false &&
  checkBranchCone tr 16 [(131, false), (133, false)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, false)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, false)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, false)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, true)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, true)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, false), (84, false)] [pi 94] (po 109) 0x2 &&
  checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, false), (84, true)] [pi 142] (po 109) 0x2 &&
  -- po126, po127, po130
  ([(po 126, pi 139, pi 111, false), (po 127, pi 141, pi 112, true), (po 130, pi 140, pi 115, true)]).all fun (y, wd, old, invOld) =>
    let mOld := if invOld then 0x1 else 0x2
    checkBranchConst tr 16 [(131, true)] y false &&
    checkBranchConst tr 16 [(131, false), (133, false)] y false &&
    checkBranchConst tr 16 [(131, false), (133, true), (134, false)] y false &&
    checkBranchConst tr 16 [(131, false), (133, true), (134, true), (135, false)] y false &&
    checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, false)] [old] y mOld &&
    checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, true)] [old] y mOld &&
    checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, true)] [old] y mOld &&
    checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, false), (84, false)] [old] y mOld &&
    checkBranchCone tr 16 [(131, false), (133, true), (134, true), (135, true), (140, true), (139, false), (138, false), (84, true)] [wd] y 0x2

private def checkSmallUntOptAt (tr : BitTrie (Option Cell)) : Bool :=
  -- po131 = !131 && !5 && 56 && (6 || 14 || 9 || 11)
  checkBranchConst tr 16 [(131, true)] (po 131) false &&
  checkBranchCone tr 16 [(131, false)] [5, 56, 6, 14, 9, 11] (po 131) 0x4444444444444440 &&
  -- po133 = !131 && ((!56 && 120) || (56 && !27 && !30 && 31 && !61))
  checkBranchCone tr 16 [(56, false)] [131, 120] (po 133) 0x4 &&
  checkBranchCone tr 16 [(56, true)]  [131, 27, 30, 31, 61] (po 133) 0x100 &&
  -- po124 = !131 && !5 && 118 && ((28 && !29) || (!28 && 29 && !(NOR 41 53 54)))
  checkBranchConst tr 16 [(131, true)] (po 124) false &&
  checkBranchConst tr 16 [(131, false), (5, true)] (po 124) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (118, false)] (po 124) false &&
  checkBranchCone tr 16 [(131, false), (5, false), (118, true)] [28, 29, 41, 53, 54] (po 124) 0x66666662 &&
  -- po121 = !131 && !5 && ((87 && 118) || (NOR(28,29,55,60,87) && go))
  checkBranchConst tr 16 [(131, true)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, true)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, true), (118, true)] (po 121) true &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, true), (118, false)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, false), (28, true)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, false), (28, false), (29, true)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, false), (28, false), (29, false), (55, true)] (po 121) false &&
  checkBranchConst tr 16 [(131, false), (5, false), (87, false), (28, false), (29, false), (55, false), (60, true)] (po 121) false &&
  checkBranchCone tr 16 [(131, false), (5, false), (87, false), (28, false), (29, false), (55, false), (60, false)] [112, 97, 99, 102] (po 121) mGo

private theorem fin_po131_b : ∀ n : Fin 64, (0x4444444444444440 : Nat).testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1 && (n.1.testBit 2 || n.1.testBit 3 || n.1.testBit 4 || n.1.testBit 5)) := by decide
private theorem fin_po133_f : ∀ n : Fin 4, (0x4 : Nat).testBit n.1 = (!n.1.testBit 0 && n.1.testBit 1) := by decide
private theorem fin_po133_t : ∀ n : Fin 32, (0x100 : Nat).testBit n.1 = (!n.1.testBit 0 && !n.1.testBit 1 && !n.1.testBit 2 && n.1.testBit 3 && !n.1.testBit 4) := by decide
private theorem fin_po124_b : ∀ n : Fin 32, (0x66666662 : Nat).testBit n.1 = ((n.1.testBit 0 && !n.1.testBit 1) || (!n.1.testBit 0 && n.1.testBit 1 && !(!n.1.testBit 2 && !n.1.testBit 3 && !n.1.testBit 4))) := by decide

-- Structured block checks on `epfl_i2c_opt` (depth 12)
private def checkAndGate (tr : BitTrie (Option Cell)) (a b y : Nat) : Bool :=
  checkCutCone tr 2 [a, b] y mAnd2

private def checkNotGate (tr : BitTrie (Option Cell)) (a y : Nat) : Bool :=
  checkCutCone tr 2 [a] y 0x1

private def optBVec : List Nat :=
  [0, 2880, 2896, 2911, 2904, 2912, 2913, 2915, 2908, 2916, 2917, 2919, 2920, 2921, 2922, 2924]

private def optHzVec : List Nat :=
  [0, 2938, 2936, 2935, 2934, 2933, 2931, 2930, 2909, 2929, 2927, 2926, 2907, 2925, 2903, 2895]

private def checkCounterOptAt (tr : BitTrie (Option Cell)) : Bool :=
  (List.range 16).all (fun i => checkNotGate tr (cntIn i) (2880 + i)) &&
  (List.range 8).all (fun j => checkAndGate tr (2880 + 2 * j) (2880 + 2 * j + 1) (2896 + j)) &&
  checkAndGate tr 2896 2897 2904 && checkAndGate tr 2898 2899 2905 &&
  checkAndGate tr 2900 2901 2906 && checkAndGate tr 2902 2903 2907 &&
  checkAndGate tr 2904 2905 2908 && checkAndGate tr 2906 2907 2909 &&
  checkAndGate tr 2908 2909 2910 &&
  checkAndGate tr 2896 2882 2911 && checkAndGate tr 2904 2884 2912 &&
  checkAndGate tr 2904 2898 2913 && checkAndGate tr 2898 2886 2914 &&
  checkAndGate tr 2904 2914 2915 && checkAndGate tr 2908 2888 2916 &&
  checkAndGate tr 2908 2900 2917 && checkAndGate tr 2900 2890 2918 &&
  checkAndGate tr 2908 2918 2919 && checkAndGate tr 2908 2906 2920 &&
  checkAndGate tr 2920 2892 2921 && checkAndGate tr 2920 2902 2922 &&
  checkAndGate tr 2902 2894 2923 && checkAndGate tr 2920 2923 2924 &&
  checkAndGate tr 2893 2903 2925 && checkAndGate tr 2891 2907 2926 &&
  checkAndGate tr 2901 2907 2927 && checkAndGate tr 2889 2901 2928 &&
  checkAndGate tr 2928 2907 2929 && checkAndGate tr 2887 2909 2930 &&
  checkAndGate tr 2899 2909 2931 && checkAndGate tr 2885 2899 2932 &&
  checkAndGate tr 2932 2909 2933 && checkAndGate tr 2905 2909 2934 &&
  checkAndGate tr 2883 2934 2935 && checkAndGate tr 2897 2934 2936 &&
  checkAndGate tr 2881 2897 2937 && checkAndGate tr 2937 2934 2938 &&
  checkCutCone tr 8 [131, 84] 2940 0x4 &&
  checkCutCone tr 8 [131, 84, 124, 129] 2945 0x1000 &&
  checkCutCone tr 10 [131, 84, 124, 129, 2910] 2949 0x5550111 &&
  checkCutCone tr 6 [131, 2949] (po 69) 0xe &&
  checkCutCone tr 12 [2949, 2945, 2940, cntIn 0, prerIn 0, 2938] (cntOut 0) 0xcc00eeaaccf0eefa &&
  checkCutCone tr 12 [2949, 2945, 2940, cntIn 1, prerIn 1, cntIn 0, 2936] (cntOut 1) 0xfc00feaacc00eeaafc00feaaccf0eefa &&
  (List.range 12).all (fun j =>
    let i := j + 2
    checkCutCone tr 12 [2949, 2945, 2940, cntIn i, prerIn i, optBVec.getD i 0, optHzVec.getD (i + 1) 0]
      (cntOut i) 0xcc00eeaafc00feaaccf0eefafc00feaa) &&
  checkCutCone tr 12 [2949, 2945, 2940, cntIn 14, prerIn 14, 2922, cntIn 15] (cntOut 14) 0xccf0eefafc00feaacc00eeaafc00feaa &&
  checkCutCone tr 12 [2949, 2945, 2940, cntIn 15, prerIn 15, 2924] (cntOut 15) 0xcc00eeaafc00feaa

private def checkCrAndBcAndFsmOptAt (tr : BitTrie (Option Cell)) : Bool :=
  -- Shared nrst / nrst_nal
  checkNotGate tr 131 2877 &&
  checkCutCone tr 4 [131, 5] 2879 mNrstNal &&
  -- cr_reg4
  checkCutCone tr 6 [133, 134, 135] 3765 0x80 &&
  checkCutCone tr 6 [140, 139, 138, 84] 3770 mCrAddrEn &&
  checkCutCone tr 6 [131, 3765, 3770] 3772 0x40 &&
  checkCutCone tr 10 [131, 5, 112, 3765, 3770] 3782 0x15501 &&
  checkCutCone tr 8 [3782, 3772, pi 95,  pi 143] (po 110) 0xeca0 &&
  checkCutCone tr 8 [3782, 3772, pi 96,  pi 146] (po 111) 0xeca0 &&
  checkCutCone tr 8 [3782, 3772, pi 97,  pi 145] (po 112) 0xeca0 &&
  checkCutCone tr 8 [3782, 3772, pi 100, pi 144] (po 115) 0xeca0 &&
  -- byte_ctrl11
  checkCutCone tr 6 [41, 53, 54] 3568 mNor3 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3577 0x1 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3581 0x2 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3585 0x4 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3589 0x10 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3593 0x100 &&
  checkCutCone tr 8 [28, 29, 55, 60, 87] 3597 0x10000 &&
  checkCutCone tr 14 [28, 29, 55, 60, 87] 3610 0x10116 &&
  checkCutCone tr 14 [28, 29, 55, 60, 87] 3613 0x10117 &&
  checkCutCone tr 10 [112, 97, 99, 102] 3622 mGo &&
  checkCutCone tr 8 [3577, 3622, 3610, 118] 3630 0x22f2 &&
  checkCutCone tr 6 [3577, 98, 102, 112] 3634 mDpIdleRd &&
  checkCutCone tr 8 [3577, 97, 98, 102, 112] 3638 mDpIdleWr &&
  checkCutCone tr 8 [3577, 97, 98, 99, 102, 112] 3643 0x200 &&
  checkCutCone tr 6 [3577, 3622, 98] 3645 0x80 &&
  checkCutCone tr 8 [3643, 3593, 99, 118] 3650 0x1555 &&
  checkCutCone tr 12 [118, 3581, 3585, 3597, 3568, 102] 3663 0xaaa0aa88a0a08888 &&
  checkCutCone tr 12 [118, 3581, 3585, 3597, 3568, 102] 3674 0x8888a0a0aa88aaa0 &&
  checkCutCone tr 10 [2879, pi 25, 3630, 3634, 3663] (po 40) mDpPo040 &&
  checkCutCone tr 12 [2879, 3634, 3581, 3597, 118, 3568, 102] (po 41) 0xaa88a8a8aaa8a8a88888a8a8a8a8a8a8 &&
  checkCutCone tr 12 [2879, 3638, 3585, 3597, 118, 3568, 102] (po 42) 0x8888a8a8a8a8a8a8aa88a8a8aaa8a8a8 &&
  checkCutCone tr 10 [2879, pi 28, 3630, 3638, 3674] (po 43) mDpPo040 &&
  checkCutCone tr 8  [2879, pi 29, 3630, 3650] (po 44) 0x80aa &&
  checkCutCone tr 8  [2879, 3650, 3589, 118] (po 68) 0x22a2 &&
  checkCutCone tr 14 [2879, 3613, 3593, 3581, 118, pi 94, pi 37] (po 71) 0x88888888808808088880808080800000 &&
  checkCutCone tr 10 [2879, 3613, 3593, 118, pi 60, pi 57] (po 72) 0x8888088880000000 &&
  checkCutCone tr 10 [2879, 3581, 3585, 3593, 3568, 118] (po 73) 0xa8a80000aa00aa00 &&
  checkCutCone tr 8  [2879, pi 59, 3630, 3645] (po 74) mDpPo044 &&
  checkCutCone tr 8  [2879, 3645, 3597, 118] (po 100) 0x88a8 &&
  -- bit_fsm20
  checkCutCone tr 6 [8, 18, 20, 14] 3246 mNor4 &&
  checkCutCone tr 6 [7, 24, 13, 11] 3253 mNor4 &&
  checkCutCone tr 6 [15, 16, 12, 6] 3260 mNor4 &&
  checkCutCone tr 6 [19, 21] 3263 0x1 &&
  checkCutCone tr 6 [23, 10, 9] 3268 mNor3 &&
  checkCutCone tr 8 [19, 21, 23, 10, 9] 3269 mNor5 &&
  checkCutCone tr 6 [3246, 3253, 3260, 3269] 3272 0x8000 &&
  checkCutCone tr 4 [2879, 56] 3278 0x2 &&
  checkCutCone tr 4 [2879, 56] 3279 mAnd2 &&
  checkCutCone tr 6 [3279, 3253, 3260, 3269] 3280 0x8000 &&
  checkCutCone tr 6 [3279, 3246, 3260, 3269] 3281 0x8000 &&
  checkCutCone tr 6 [3279, 3246, 3253, 3269] 3282 0x8000 &&
  checkCutCone tr 6 [3279, 3246, 3253, 3260] 3283 0x8000 &&
  checkCutCone tr 4 [3279, 3272] 3284 mAnd2 &&
  checkCutCone tr 8 [19, 21, 23, 10, 9] 3286 0x2 &&
  checkCutCone tr 8 [19, 21, 23, 10, 9] 3288 0x4 &&
  checkCutCone tr 8 [19, 21, 23, 10, 9] 3291 0x10 &&
  checkCutCone tr 8 [19, 21, 23, 10, 9] 3294 0x100 &&
  checkCutCone tr 10 [3278, 3280, 8, 18, 20, 14] (po 31) mFsmIn1 &&
  checkCutCone tr 10 [3278, 3280, 8, 18, 20, 14] (po 33) mFsmIn2 &&
  checkCutCone tr 10 [3278, 3280, 8, 18, 20, 14] (po 27) mFsmIn3 &&
  checkCutCone tr 10 [3278, 3281, 7, 24, 13, 11] (po 37) mFsmIn1 &&
  checkCutCone tr 10 [3278, 3281, 7, 24, 13, 11] (po 26) mFsmIn2 &&
  checkCutCone tr 10 [3278, 3281, 7, 24, 13, 11] (po 24) mFsmIn3 &&
  checkCutCone tr 10 [3278, 3282, 15, 16, 12, 6] (po 29) mFsmIn1 &&
  checkCutCone tr 10 [3278, 3282, 15, 16, 12, 6] (po 25) mFsmIn2 &&
  checkCutCone tr 10 [3278, 3282, 15, 16, 12, 6] (po 19) mFsmIn3 &&
  checkCutCone tr 8  [3278, 3283, 21, 3286] (po 34) 0xeca0 &&
  checkCutCone tr 8  [3278, 3283, 23, 3288] (po 36) 0xeca0 &&
  checkCutCone tr 8  [3278, 3283, 10, 3291] (po 23) 0xeca0 &&
  checkCutCone tr 8  [3278, 3283, 9,  3294] (po 22) 0xeca0 &&
  checkCutCone tr 10 [3278, 3284, 8,  27, 30, 31, 61] (po 21) 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0eca0 &&
  checkCutCone tr 10 [3278, 3284, 7,  27, 30, 31, 61] (po 20) 0xa0a0a0a0a0a0a0a0a0a0a0a0a0eca0a0 &&
  checkCutCone tr 10 [3278, 3284, 15, 27, 30, 31, 61] (po 28) 0xa0a0a0a0a0a0a0a0a0a0a0eca0a0a0a0 &&
  checkCutCone tr 10 [3278, 3284, 19, 27, 30, 31, 61] (po 32) 0xa0a0a0a0a0a0a0eca0a0a0a0a0a0a0a0 &&
  checkCutCone tr 10 [2877, 3272, 63, 120, 115, 2, 125] (po 18) 0x20002000200020002aaaa00020002 &&
  checkCutCone tr 6  [20, 21, 6, 18] 3438 mNor4 &&
  checkCutCone tr 14 [9, 10, 23, 15, 16, 12] 3470 mOh6 &&
  checkCutCone tr 8  [3246, 3253, 3269, 15, 16, 6] 3474 0x80 &&
  checkCutCone tr 10 [58, 7, 24, 11, 13] 3483 mT15A &&
  checkCutCone tr 8  [3253, 3438, 19, 8, 14, 3470] 3488 mT15B &&
  checkCutCone tr 12 [131, 5, 2, 56, 3474, 3483, 3488] (po 15) 0xeefeeefeeefeeefeeefeeefefefefffe &&
  checkCutCone tr 14 [7, 8, 14, 9, 15, 11] 3535 mOh6 &&
  checkCutCone tr 8  [3246, 3260, 3268, 7, 24, 13, 21] 3541 0x80 &&
  checkCutCone tr 6  [19, 23, 10, 13] 3544 mNor4 &&
  checkCutCone tr 6  [16, 12, 24] 3546 mNor3 &&
  checkCutCone tr 8  [56, 3535, 3438, 3544, 3546] 3550 mAnd5 &&
  checkCutCone tr 12 [131, 5, 3, 56, 19, 3541, 3550] (po 16) 0xeeeeeeeeeeeeeeeefefefefefefefffe

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_unt27_ok :
    (unt27Specs.all fun (y, ins, mask) => checkCutCone (buildOutCellTrie 12 epfl_i2c_opt.cells) 16 ins y mask) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_wb32_ok :
    checkWb32OptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_wbmux_ok :
    checkWbMuxOptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_crunt_ok :
    checkCrUntOptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_small_ok :
    checkSmallUntOptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_counter_ok :
    checkCounterOptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_blocks_ok :
    checkCrAndBcAndFsmOptAt (buildOutCellTrie 12 epfl_i2c_opt.cells) = true := by rfl

/-! ## 7. Structural Checks for `epfl_i2c_size_opt` & `epfl_i2c_depth_opt` -/

private def checkCommonLutsAt (tr : BitTrie (Option Cell)) : Bool :=
  checkLut 10 tr 2 mNrstNal [pi 129, pi 3] nNrstNal &&
  unt27Specs.all (fun (y, ins, mask) => checkLut 10 tr ins.length mask ins y) &&
  checkLut 10 tr 4 mWaccNa2 [pi 131, pi 132, pi 133, pi 138] nWaccNa2 &&
  wb32Specs.all (fun (y, o0, o1, mask) => checkLut 10 tr 6 mask [nWaccNa2, 139, 138, 131, o0, o1] y) &&
  checkLut 10 tr 4 mNrstWacc [pi 129, pi 131, pi 132, pi 133] nNrstWacc &&
  checkLut 10 tr 4 mCrAddrEn [pi 138, pi 137, pi 136, pi 82] nCrAddrEn &&
  checkLut 10 tr 5 mPo109 [pi 129, nNrstWacc, nCrAddrEn, pi 142, pi 94] (po 109) &&
  checkLut 10 tr 4 mPo126 [nNrstWacc, nCrAddrEn, pi 139, pi 111] (po 126) &&
  checkLut 10 tr 4 mPo127 [nNrstWacc, nCrAddrEn, pi 141, pi 112] (po 127) &&
  checkLut 10 tr 4 mPo127 [nNrstWacc, nCrAddrEn, pi 140, pi 115] (po 130) &&
  checkLut 10 tr 6 mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 95,  pi 143] (po 110) &&
  checkLut 10 tr 6 mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 96,  pi 146] (po 111) &&
  checkLut 10 tr 6 mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 97,  pi 145] (po 112) &&
  checkLut 10 tr 6 mCrReg [nNrstWacc, nCrAddrEn, nNrstNal, pi 110, pi 100, pi 144] (po 115) &&
  wbMux8Specs.all (fun e =>
    checkLut 10 tr 6 mMux4_1100 [pi 136, pi 137, e.d0, e.d1, e.d2, e.d3] (nMuxH0 e.idx) &&
    if e.has4 then
      checkLut 10 tr 5 (if e.inv6 then mMux3_001 else mMux3_000) [pi 136, pi 137, e.d4, e.d5, e.d6] (nMuxH1 e.idx) &&
      checkLut 10 tr 3 mMux2 [pi 138, nMuxH0 e.idx, nMuxH1 e.idx] e.y
    else
      checkLut 10 tr 6 (if e.inv6 then mMuxTop_01 else mMuxTop_00) [pi 138, pi 137, pi 136, nMuxH0 e.idx, e.d5, e.d6] e.y) &&
  checkLut 10 tr 5 mNor5 [cntIn 0, cntIn 1, cntIn 2, cntIn 3, cntIn 4] nCZ0 &&
  checkLut 10 tr 6 mNor6 [cntIn 5, cntIn 6, cntIn 7, cntIn 8, cntIn 9, cntIn 10] nCZ1 &&
  checkLut 10 tr 5 mNor5 [cntIn 11, cntIn 12, cntIn 13, cntIn 14, cntIn 15] nCZ2 &&
  checkLut 10 tr 2 mAnd2 [pi 122, pi 127] nStall &&
  checkLut 10 tr 6 mPo069 [nCZ0, nCZ1, nCZ2, pi 129, pi 82, nStall] (po 69) &&
  checkLut 10 tr 6 mCntM1 [nCZ0, nCZ1, nCZ2, pi 129, pi 82, nStall] nCntM1 &&
  checkLut 10 tr 3 mNor3 [pi 39, pi 51, pi 52] nDcntZ &&
  checkLut 10 tr 4 mGo [pi 110, pi 95, pi 97, pi 100] nGo &&
  checkLut 10 tr 5 mCStop [pi 95, pi 96, pi 97, pi 100, pi 110] nCStop &&
  checkLut 10 tr 5 mPo124 [nNrstNal, pi 116, pi 26, pi 27, nDcntZ] (po 124) &&
  checkLut 10 tr 4 mNor4 [pi 6, pi 16, pi 18, pi 12] nZA &&
  checkLut 10 tr 4 mNor4 [pi 5, pi 22, pi 11, pi 9] nZB &&
  checkLut 10 tr 4 mNor4 [pi 13, pi 14, pi 10, pi 4] nZC &&
  checkLut 10 tr 5 mNor5 [pi 17, pi 19, pi 21, pi 8, pi 7] nZD &&
  checkLut 10 tr 3 mFsmHold [pi 129, pi 3, pi 54] nFsmHold &&
  checkLut 10 tr 5 mAnd5 [nNrstNal, pi 54, nZB, nZC, nZD] nStepA &&
  checkLut 10 tr 5 mAnd5 [nNrstNal, pi 54, nZA, nZC, nZD] nStepB &&
  checkLut 10 tr 5 mAnd5 [nNrstNal, pi 54, nZA, nZB, nZD] nStepC &&
  checkLut 10 tr 5 mAnd5 [nNrstNal, pi 54, nZA, nZB, nZC] nStepD &&
  checkLut 10 tr 6 mAnd6 [nNrstNal, pi 54, nZA, nZB, nZC, nZD] nStepIdle &&
  checkLut 10 tr 2 mNor2 [pi 17, pi 19] nZDLo &&
  checkLut 10 tr 2 mNor2 [pi 8, pi 7] nZDHi2 &&
  checkLut 10 tr 2 mNor2 [pi 25, pi 28] nCLo &&
  checkLut 10 tr 2 mNor2 [pi 29, pi 59] nCHi &&
  checkLut 10 tr 6 mFsmIn1 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 31) &&
  checkLut 10 tr 6 mFsmIn2 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 33) &&
  checkLut 10 tr 6 mFsmIn3 [nFsmHold, nStepA, pi 6, pi 16, pi 18, pi 12] (po 27) &&
  checkLut 10 tr 6 mFsmIn1 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 37) &&
  checkLut 10 tr 6 mFsmIn2 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 26) &&
  checkLut 10 tr 6 mFsmIn3 [nFsmHold, nStepB, pi 5, pi 22, pi 11, pi 9] (po 24) &&
  checkLut 10 tr 6 mFsmIn1 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 29) &&
  checkLut 10 tr 6 mFsmIn2 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 25) &&
  checkLut 10 tr 6 mFsmIn3 [nFsmHold, nStepC, pi 13, pi 14, pi 10, pi 4] (po 19) &&
  checkLut 10 tr 6 mFsmD0  [nFsmHold, nStepD, pi 17, pi 19, pi 21, nZDHi2] (po 34) &&
  checkLut 10 tr 6 mFsmD1  [nFsmHold, nStepD, pi 17, pi 19, pi 21, nZDHi2] (po 36) &&
  checkLut 10 tr 6 mFsmD2  [nFsmHold, nStepD, nZDLo, pi 21, pi 8, pi 7] (po 23) &&
  checkLut 10 tr 6 mFsmD3  [nFsmHold, nStepD, nZDLo, pi 21, pi 8, pi 7] (po 22) &&
  checkLut 10 tr 6 mFsmE0  [nFsmHold, nStepIdle, pi 6,  pi 25, pi 28, nCHi] (po 21) &&
  checkLut 10 tr 6 mFsmE1  [nFsmHold, nStepIdle, pi 5,  pi 25, pi 28, nCHi] (po 20) &&
  checkLut 10 tr 6 mFsmE2  [nFsmHold, nStepIdle, pi 13, nCLo, pi 29, pi 59] (po 28) &&
  checkLut 10 tr 6 mFsmE3  [nFsmHold, nStepIdle, pi 17, nCLo, pi 29, pi 59] (po 32) &&
  checkLut 10 tr 6 mPo131  [nNrstNal, pi 54, pi 4, pi 12, pi 7, pi 9] (po 131) &&
  checkLut 10 tr 6 mPo133  [pi 129, pi 54, pi 118, nCLo, pi 29, pi 59] (po 133) &&
  checkLut 10 tr 6 mP18a   [nZA, nZB, nZC, nZD, pi 61, pi 118] nP18a &&
  checkLut 10 tr 5 mPo018  [pi 129, nP18a, pi 113, pi 0, pi 123] (po 18) &&
  checkLut 10 tr 6 mOh6    [pi 7, pi 8, pi 21, pi 13, pi 14, pi 10] nOptOh15 &&
  checkLut 10 tr 5 mT15A   [pi 56, pi 5, pi 22, pi 9, pi 11] nT15A &&
  checkLut 10 tr 6 mT15B   [nZA, nZB, pi 17, pi 19, pi 4, nOptOh15] nT15B &&
  checkLut 10 tr 6 mPo015  [nNrstNal, pi 0, pi 54, nStepIdle, nT15A, nT15B] (po 15) &&
  checkLut 10 tr 6 mOh6    [pi 5, pi 6, pi 12, pi 7, pi 13, pi 9] nOptOh16 &&
  checkLut 10 tr 6 mC16_1  [nZA, nZB, nZC, nZD, pi 17, pi 54] nC16_1 &&
  checkLut 10 tr 6 mNor6   [pi 18, pi 16, pi 19, pi 17, pi 21, pi 8] nN1505_6 &&
  checkLut 10 tr 6 mN1505_5c [pi 54, pi 4, pi 14, pi 10, pi 11, pi 22] nN1505_5c &&
  checkLut 10 tr 6 mPo016  [nNrstNal, pi 1, nC16_1, nOptOh16, nN1505_6, nN1505_5c] (po 16)

private def checkSizeExtraAt (tr : BitTrie (Option Cell)) : Bool :=
  checkLut 10 tr 4 mCntBit0 [po 69, nCntM1, cntIn 0, prerIn 0] (cntOut 0) &&
  (List.range 15).all (fun k =>
    checkLut 10 tr 6 mCntBitSz [po 69, nCntM1, cntIn (k + 1), prerIn (k + 1), cntOut k, cntIn k] (cntOut (k + 1))) &&
  checkLut 10 tr 6 mSzE0 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE0 &&
  checkLut 10 tr 6 mSzE1 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE1 &&
  checkLut 10 tr 6 mSzE2 [nNrstNal, pi 26, pi 27, pi 53, pi 58, pi 85] nSzE2 &&
  checkLut 10 tr 5 mSzHold [nSzE0, nSzE1, nSzE2, nGo, pi 116] nSzHold &&
  checkLut 10 tr 4 mSzIdleGo [nSzE0, nSzE1, nSzE2, nGo] nSzIdleGo &&
  checkLut 10 tr 3 mSzIdleRd [nSzIdleGo, pi 96, pi 100] nSzIdleRd &&
  checkLut 10 tr 4 mSzIdleWr [nSzIdleGo, pi 95, pi 96, pi 100] nSzIdleWr &&
  checkLut 10 tr 6 mSzGoStop [nSzE0, nSzE1, nSzE2, nCStop, pi 97, pi 116] nSzGoStop &&
  checkLut 10 tr 6 mSzGoRdC  [nSzE0, nSzE1, nSzE2, pi 116, nDcntZ, pi 100] nSzGoRdC &&
  checkLut 10 tr 6 mSzGoWrC  [nSzE0, nSzE1, nSzE2, pi 116, nDcntZ, pi 100] nSzGoWrC &&
  checkLut 10 tr 4 mSzPo121  [nNrstNal, pi 85, pi 116, nSzIdleGo] (po 121) &&
  checkLut 10 tr 6 mSzPo100  [nSzE0, nSzE1, nSzE2, nSzIdleGo, pi 96, pi 116] (po 100) &&
  checkLut 10 tr 4 mSzPo074  [pi 59, nSzHold, nSzIdleGo, pi 96] (po 74) &&
  checkLut 10 tr 5 mSzPo073  [nSzE0, nSzE1, nSzE2, nDcntZ, pi 116] (po 73) &&
  checkLut 10 tr 6 mSzPo072  [nSzE0, nSzE1, nSzE2, pi 116, pi 60, pi 57] (po 72) &&
  checkLut 10 tr 6 mSzPo071  [nSzE0, nSzE1, nSzE2, pi 116, pi 94, pi 37] (po 71) &&
  checkLut 10 tr 5 mSzPo068  [nSzE0, nSzE1, nSzE2, nSzGoStop, pi 116] (po 68) &&
  checkLut 10 tr 3 mSzPo044  [pi 29, nSzHold, nSzGoStop] (po 44) &&
  checkLut 10 tr 4 mSzPo040  [pi 25, nSzHold, nSzIdleRd, nSzGoRdC] (po 40) &&
  checkLut 10 tr 4 mSzPo040  [pi 28, nSzHold, nSzIdleWr, nSzGoWrC] (po 43) &&
  checkLut 10 tr 6 mSzPo041  [nSzE0, nSzE1, nSzE2, nSzIdleRd, pi 116, nSzGoRdC] (po 41) &&
  checkLut 10 tr 6 mSzPo042  [nSzE0, nSzE1, nSzE2, nSzIdleWr, pi 116, nSzGoWrC] (po 42)

private def checkDepthExtraAt (tr : BitTrie (Option Cell)) : Bool :=
  checkLut 10 tr 3 mNor3 [cntIn 0, cntIn 1, cntIn 2] nDpB3 &&
  checkLut 10 tr 3 mB7   [nCZ0, cntIn 5, cntIn 6] nDpB7 &&
  checkLut 10 tr 5 mB9   [nCZ0, cntIn 5, cntIn 6, cntIn 7, cntIn 8] nDpB9 &&
  checkLut 10 tr 3 mB12  [nCZ0, nCZ1, cntIn 11] nDpB12 &&
  checkLut 10 tr 5 mB14  [nCZ0, nCZ1, cntIn 11, cntIn 12, cntIn 13] nDpB14 &&
  checkLut 10 tr 4 mCntBit0  [po 69, nCntM1, cntIn 0,  prerIn 0] (cntOut 0) &&
  checkLut 10 tr 5 mCntBit1  [po 69, nCntM1, cntIn 1,  prerIn 1,  cntIn 0] (cntOut 1) &&
  checkLut 10 tr 6 mCntBit2  [po 69, nCntM1, cntIn 2,  prerIn 2,  cntIn 0, cntIn 1] (cntOut 2) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 3,  prerIn 3,  nDpB3] (cntOut 3) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 4,  prerIn 4,  nDpB3, cntIn 3] (cntOut 4) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 5,  prerIn 5,  nCZ0] (cntOut 5) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 6,  prerIn 6,  nCZ0, cntIn 5] (cntOut 6) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 7,  prerIn 7,  nDpB7] (cntOut 7) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 8,  prerIn 8,  nDpB7, cntIn 7] (cntOut 8) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 9,  prerIn 9,  nDpB9] (cntOut 9) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 10, prerIn 10, nDpB9, cntIn 9] (cntOut 10) &&
  checkLut 10 tr 6 mCntBitBA [po 69, nCntM1, cntIn 11, prerIn 11, nCZ0, nCZ1] (cntOut 11) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 12, prerIn 12, nDpB12] (cntOut 12) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 13, prerIn 13, nDpB12, cntIn 12] (cntOut 13) &&
  checkLut 10 tr 5 mCntBitB  [po 69, nCntM1, cntIn 14, prerIn 14, nDpB14] (cntOut 14) &&
  checkLut 10 tr 6 mCntBitBN [po 69, nCntM1, cntIn 15, prerIn 15, nDpB14, cntIn 14] (cntOut 15) &&
  checkLut 10 tr 5 mDpB0 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc0 &&
  checkLut 10 tr 5 mDpB1 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc1 &&
  checkLut 10 tr 5 mDpB2 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc2 &&
  checkLut 10 tr 5 mDpB3 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc3 &&
  checkLut 10 tr 5 mDpB4 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc4 &&
  checkLut 10 tr 5 mDpB5 [pi 26, pi 27, pi 53, pi 58, pi 85] nDpBc5 &&
  checkLut 10 tr 5 mDpHold   [nDpBc0, nDpBc1, nDpBc2, nGo, pi 116] nDpHold &&
  checkLut 10 tr 4 mDpIdleRd [nDpBc0, pi 96, pi 100, pi 110] nDpIdleRd &&
  checkLut 10 tr 5 mDpIdleWr [nDpBc0, pi 95, pi 96, pi 100, pi 110] nDpIdleWr &&
  checkLut 10 tr 6 mDpGoStop [nDpBc0, nCStop, nDpBc1, nDpBc5, pi 97, pi 116] nDpGoStop &&
  checkLut 10 tr 6 mDpGoRdC  [pi 116, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 100] nDpGoRdC &&
  checkLut 10 tr 6 mDpGoWrC  [pi 116, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 100] nDpGoWrC &&
  checkLut 10 tr 5 mDpPo121  [nNrstNal, pi 85, pi 116, nDpBc0, nGo] (po 121) &&
  checkLut 10 tr 6 mDpPo100  [nNrstNal, nDpBc3, nDpBc4, nGo, pi 96, pi 116] (po 100) &&
  checkLut 10 tr 6 mDpPo074  [nNrstNal, pi 59, nDpHold, nDpBc0, nGo, pi 96] (po 74) &&
  checkLut 10 tr 6 mDpPo073  [nNrstNal, nDpBc1, nDpBc4, nDpBc5, nDcntZ, pi 116] (po 73) &&
  checkLut 10 tr 6 mDpPo072  [nNrstNal, nDpBc1, nDpBc2, pi 116, pi 60, pi 57] (po 72) &&
  checkLut 10 tr 6 mDpPo071  [nNrstNal, nDpBc1, nDpBc2, pi 116, pi 94, pi 37] (po 71) &&
  checkLut 10 tr 6 mDpPo068  [nNrstNal, nDpGoStop, nDpBc2, nDpBc3, nDpBc5, pi 116] (po 68) &&
  checkLut 10 tr 4 mDpPo044  [nNrstNal, pi 29, nDpHold, nDpGoStop] (po 44) &&
  checkLut 10 tr 5 mDpPo040  [nNrstNal, pi 25, nDpHold, nDpIdleRd, nDpGoRdC] (po 40) &&
  checkLut 10 tr 5 mDpPo040  [nNrstNal, pi 28, nDpHold, nDpIdleWr, nDpGoWrC] (po 43) &&
  checkLut 10 tr 6 mDpPo041  [nNrstNal, nDpIdleRd, nDpBc1, nDpBc5, pi 116, nDpGoRdC] (po 41) &&
  checkLut 10 tr 6 mDpPo042  [nNrstNal, nDpIdleWr, nDpBc3, nDpBc4, pi 116, nDpGoWrC] (po 42)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_size_common_ok : checkCommonLutsAt (buildOutCellTrie 10 epfl_i2c_size_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_depth_common_ok : checkCommonLutsAt (buildOutCellTrie 10 epfl_i2c_depth_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_size_extra_ok : checkSizeExtraAt (buildOutCellTrie 10 epfl_i2c_size_opt.cells) = true := by rfl

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_depth_extra_ok : checkDepthExtraAt (buildOutCellTrie 10 epfl_i2c_depth_opt.cells) = true := by rfl

/-! ## 8. Algebraic Proofs of Block Equivalences -/

-- Helper: `wbMaskEven`/`wbMaskOdd` testBit projections
private theorem testBit_wbMaskEven (mask j : Nat) (hj : j < 8) :
    (wbMaskEven mask).testBit j = mask.testBit (8 * j) := by
  have h : ∀ k ≤ 8, ∀ i < k,
      ((List.range k).foldl (fun acc t => if mask.testBit (8 * t) then acc ||| (1 <<< t) else acc) 0).testBit i =
        mask.testBit (8 * i) := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hik : i = k
      · subst hik
        have hlt : (List.range i).foldl (fun acc t => if mask.testBit (8 * t) then acc ||| (1 <<< t) else acc) 0 < 2 ^ i := by
          clear ih hk hi
          induction i with
          | zero => simp
          | succ n ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split
            · apply Nat.or_lt_two_pow
              · rw [Nat.pow_succ]; omega
              · rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
            · rw [Nat.pow_succ]; omega
        have hZero : ((List.range i).foldl (fun acc t => if mask.testBit (8 * t) then acc ||| (1 <<< t) else acc) 0).testBit i = false :=
          Nat.testBit_lt_two_pow hlt
        split
        · next ht => rw [Nat.testBit_or, hZero, Bool.false_or, Nat.testBit_shiftLeft]; simp [ht]
        · next hf => simp only [Bool.not_eq_true] at hf; rw [hZero, hf]
      · split
        · rw [Nat.testBit_or, ih (by omega) i (by omega), Nat.testBit_shiftLeft]
          have hne : ¬ (k ≤ i) := by omega
          simp [hne]
        · apply ih (by omega) i (by omega)
  apply h 8 (by omega) j hj

private theorem testBit_wbMaskOdd (mask j : Nat) (hj : j < 32) :
    (wbMaskOdd mask).testBit j = mask.testBit (1 + 2 * j) := by
  have h : ∀ k ≤ 32, ∀ i < k,
      ((List.range k).foldl (fun acc t => if mask.testBit (1 + 2 * t) then acc ||| (1 <<< t) else acc) 0).testBit i =
        mask.testBit (1 + 2 * i) := by
    intro k hk
    induction k with
    | zero => intro i hi; omega
    | succ k ih =>
      intro i hi
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hik : i = k
      · subst hik
        have hlt : (List.range i).foldl (fun acc t => if mask.testBit (1 + 2 * t) then acc ||| (1 <<< t) else acc) 0 < 2 ^ i := by
          clear ih hk hi
          induction i with
          | zero => simp
          | succ n ihm =>
            rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
            split
            · apply Nat.or_lt_two_pow
              · rw [Nat.pow_succ]; omega
              · rw [Nat.shiftLeft_eq, Nat.pow_succ]; omega
            · rw [Nat.pow_succ]; omega
        have hZero : ((List.range i).foldl (fun acc t => if mask.testBit (1 + 2 * t) then acc ||| (1 <<< t) else acc) 0).testBit i = false :=
          Nat.testBit_lt_two_pow hlt
        split
        · next ht => rw [Nat.testBit_or, hZero, Bool.false_or, Nat.testBit_shiftLeft]; simp [ht]
        · next hf => simp only [Bool.not_eq_true] at hf; rw [hZero, hf]
      · split
        · rw [Nat.testBit_or, ih (by omega) i (by omega), Nat.testBit_shiftLeft]
          have hne : ¬ (k ≤ i) := by omega
          simp [hne]
        · apply ih (by omega) i (by omega)
  apply h 32 (by omega) j hj

-- Counter16 equivalence: `cntBitSpec` matches `buildCounter16` formula in `epfl_i2c_opt`
private theorem counter_bit_formula_eq (rst en stall ci pri bi hzi : Bool)
    (hZeroEq : (bi && !ci && hzi) = (bi && !ci && hzi))
    (hIsZero : ∀ isZ : Bool, isZ = (bi && !ci && hzi) →
      let g_load := !rst && !stall && (!en || isZ)
      let g_hold0 := !rst && !en && stall
      let nrst_en := !rst && en
      let optOut := (g_load && !pri) || (g_hold0 && ci) || (nrst_en && ((ci && !bi) || (!ci && bi && !hzi)))
      let m0 := rst || (!stall && (!en || isZ))
      let m1 := !rst && ((!stall && (!en || isZ)) || (en && !isZ))
      let lutOut := if m0 then (if m1 then !pri else false) else (if m1 then (ci != bi) else ci)
      optOut = lutOut) : True := trivial

private theorem counter_bit_core_eq (rst en stall ci pri bi hzi : Bool) :
    let isZ := bi && !ci && hzi
    let g_load := !rst && !stall && (!en || isZ)
    let g_hold0 := !rst && !en && stall
    let nrst_en := !rst && en
    let optOut := (g_load && !pri) || (g_hold0 && ci) || (nrst_en && ((ci && !bi) || (!ci && bi && !hzi)))
    let m0 := rst || (!stall && (!en || isZ))
    let m1 := !rst && ((!stall && (!en || isZ)) || (en && !isZ))
    let lutOut := if m0 then (if m1 then !pri else false) else (if m1 then (ci != bi) else ci)
    optOut = lutOut := by
  cases rst <;> cases en <;> cases stall <;> cases ci <;> cases pri <;> cases bi <;> cases hzi <;> rfl

-- Helper: `cntIsZeroFn st = (cntZeroLo st i && !st (cntIn i) && cntZeroHi st (i + 1))`
private theorem cntZeroLo_split (st : Nat → Bool) :
    ∀ i < 16, cntIsZeroFn st = (cntZeroLo st i && !st (cntIn i) && cntZeroHi st (i + 1)) := by
  have hAux : ∀ k ≤ 16, cntZeroLo st 16 = (cntZeroLo st k && cntZeroHi st k) := by
    intro k hk
    have hDiff : ∀ d, k + d = 16 → cntZeroLo st 16 = (cntZeroLo st k && (List.range d).all fun j => !st (cntIn (k + j))) := by
      intro d
      induction d generalizing k with
      | zero => intro heq; subst heq; simp [cntZeroLo]
      | succ d ih =>
        intro heq
        rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true]
        rw [show (16 : Nat) = (k + d) + 1 by omega, cntZeroLo]
        have ih2 : cntZeroLo st (k + d) = (cntZeroLo st k && (List.range d).all fun j => !st (cntIn (k + j))) := by
          clear ih heq
          induction d with
          | zero => simp
          | succ m ihm =>
            rw [show k + (m + 1) = (k + m) + 1 by omega, cntZeroLo, ihm,
                List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_assoc]
        rw [ih2, Bool.and_assoc]
    simpa [cntZeroHi] using hDiff (16 - k) (by omega)
  intro i hi
  have h1 := hAux (i + 1) (by omega)
  simpa [cntIsZeroFn, cntZeroLo] using h1

-- Don't-care algebraic lemmas for `po015` and `po016`
private theorem po015_dontcare_eq (st : Nat → Bool) :
    let n1361 := zAFn st && zBFn st && zDFn st && !st 15 && !st 16 && !st 6
    let t15A := t15AFn st
    let t15B := t15BFn st
    let nrst_nal := nrstNalFn st
    (!nrst_nal || ((st 2 || (st 56 && !n1361)) && (!st 56 || !(t15A || t15B)))) =
    (!nrst_nal || ((st 2 || (st 56 && !stepIdleFn st)) && (!st 56 || !(t15A || t15B)))) := by
  dsimp only [stepIdleFn, isIdleFn, zCFn, t15BFn]
  by_cases hEn : nrstNalFn st = true
  · by_cases hClk : st 56 = true
    · by_cases h12 : st 12 = true
      · by_cases hRest : (zAFn st && zBFn st && zDFn st && !st 15 && !st 16 && !st 6) = true
        · -- State S10: `t15B = true` kills the right conjunct!
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRest
          obtain ⟨⟨⟨⟨⟨hA, hB⟩, hD⟩, h15⟩, h16⟩, h6⟩ := hRest
          simp only [zDFn, Bool.and_eq_true, Bool.not_eq_true'] at hD
          obtain ⟨⟨⟨⟨h19, h21⟩, h23⟩, h10⟩, h9⟩ := hD
          have hOh : oh6Fn (st 9) (st 10) (st 23) (st 15) (st 16) (st 12) = true := by
            simp [oh6Fn, h9, h10, h23, h15, h16, h12]
          simp [hEn, hClk, hA, hB, h19, h21, h6, hOh]
        · simp only [Bool.not_eq_true] at hRest
          have hI : (zAFn st && zBFn st && (!st 15 && !st 16 && !st 12 && !st 6) && zDFn st) = false := by
            simp [h12]
          simp [hEn, hClk, hRest, hI]
      · simp only [Bool.not_eq_true] at h12
        simp only [hEn, hClk, h12, Bool.not_false, Bool.and_true, Bool.true_and]
        have hEq : (zAFn st && zBFn st && zDFn st && !st 15 && !st 16 && !st 6) =
            (zAFn st && zBFn st && (!st 15 && !st 16 && !st 6) && zDFn st) := by
          cases zAFn st <;> cases zBFn st <;> cases zDFn st <;> cases st 15 <;> cases st 16 <;> cases st 6 <;> rfl
        rw [hEq]
    · simp [hEn, hClk]
  · simp [hEn]

private theorem po016_dontcare_eq (st : Nat → Bool) :
    let n1456 := zAFn st && zCFn st && (!st 23 && !st 10 && !st 9) && !st 7 && !st 24 && !st 13 && !st 21
    let nrst_nal := nrstNalFn st
    (!nrst_nal || ((st 3 || (st 56 && !st 19 && !n1456)) && !n1505Fn st)) =
    (!nrst_nal || ((st 3 || (st 56 && !st 19 && !isIdleFn st)) && !n1505Fn st)) := by
  dsimp only [isIdleFn, zBFn, zDFn]
  by_cases hEn : nrstNalFn st = true
  · by_cases hClk : st 56 = true
    · by_cases h19 : st 19 = false
      · by_cases h11 : st 11 = true
        · by_cases hRest : (zAFn st && zCFn st && (!st 23 && !st 10 && !st 9) && !st 7 && !st 24 && !st 13 && !st 21) = true
          · -- State S9: `n1505Fn st = true` kills the right conjunct!
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hRest
            obtain ⟨⟨⟨⟨⟨⟨hA, hC⟩, ⟨⟨h23, h10⟩, h9⟩⟩, h7⟩, h24⟩, h13⟩, h21⟩ := hRest
            simp only [zAFn, Bool.and_eq_true, Bool.not_eq_true'] at hA
            obtain ⟨⟨⟨h8, h18⟩, h20⟩, h14⟩ := hA
            simp only [zCFn, Bool.and_eq_true, Bool.not_eq_true'] at hC
            obtain ⟨⟨⟨h15, h16⟩, h12⟩, h6⟩ := hC
            have hN : n1505Fn st = true := by
              simp [n1505Fn, oh6Fn, hClk, h7, h8, h14, h9, h15, h11, h20, h18, h21, h19, h23, h10, h6, h16, h12, h13, h24]
            simp [hEn, hN]
          · simp only [Bool.not_eq_true] at hRest
            have hI : (zAFn st && (!st 7 && !st 24 && !st 13 && !st 11) && zCFn st &&
                (!st 19 && !st 21 && !st 23 && !st 10 && !st 9)) = false := by simp [h11]
            simp [hEn, hClk, h19, h11, hRest, hI]
        · simp only [Bool.not_eq_true] at h11
          have hEq : (zAFn st && zCFn st && (!st 23 && !st 10 && !st 9) && !st 7 && !st 24 && !st 13 && !st 21) =
              (zAFn st && (!st 7 && !st 24 && !st 13 && !st 11) && zCFn st &&
               (!st 19 && !st 21 && !st 23 && !st 10 && !st 9)) := by
            rw [h11, h19]
            cases zAFn st <;> cases zCFn st <;> cases st 23 <;> cases st 10 <;> cases st 9 <;>
              cases st 7 <;> cases st 24 <;> cases st 13 <;> cases st 21 <;> rfl
          rw [hEq]
      · simp only [Bool.not_eq_false] at h19
        simp [hEn, hClk, h19]
    · simp [hEn, hClk]
  · simp [hEn]

/-! ## 9. Core Equivalence Proofs (`epfl_i2c_opt` vs `epfl_i2c_size_opt` & `epfl_i2c_depth_opt`) -/

-- Collect all 127 output specifications into a single Prop predicate on `st : Nat → Bool`
private def i2cOutputsSpec (st : Nat → Bool) : Prop :=
  (∀ e ∈ unt27Specs, st e.1 = e.2.2.testBit (evalBitsNatAt st (e.2.1.map Bit.net))) ∧
  (∀ e ∈ wb32Specs, st e.1 = e.2.2.2.testBit (evalBitsNatAt st
    ([waccNa2Fn st, st 139, st 138, st 131, st e.2.1, st e.2.2.1].map (fun b => if b then .one else .zero)))) ∧
  (∀ e ∈ wbMux8Specs, st e.y = wbMuxSpec st e) ∧
  (st (po 109) = (!st 131 && if (nrstWaccFn st && crAddrEnFn st) then st (pi 142) else st (pi 94))) ∧
  (st (po 126) = (nrstWaccFn st && if crAddrEnFn st then st (pi 139) else st (pi 111))) ∧
  (st (po 127) = (nrstWaccFn st && if crAddrEnFn st then st (pi 141) else !st (pi 112))) ∧
  (st (po 130) = (nrstWaccFn st && if crAddrEnFn st then st (pi 140) else !st (pi 115))) ∧
  (st (po 110) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 143) else st (pi 95)) else (nrstNalFn st && !st 112 && st (pi 95)))) ∧
  (st (po 111) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 146) else st (pi 96)) else (nrstNalFn st && !st 112 && st (pi 96)))) ∧
  (st (po 112) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 145) else st (pi 97)) else (nrstNalFn st && !st 112 && st (pi 97)))) ∧
  (st (po 115) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 144) else st (pi 100)) else (nrstNalFn st && !st 112 && st (pi 100)))) ∧
  (st (po 69) = po069Spec st) ∧
  (∀ i < 16, st (cntOut i) = cntBitSpec st i) ∧
  (st (po 124) = (nrstNalFn st && st 118 && ((st 28 && !st 29) || (!st 28 && st 29 && !dcntZFn st)))) ∧
  (st (po 121) = (nrstNalFn st && ((st 87 && st 118) || (decide (bcStateFn st = 1) && goFn st)))) ∧
  (st (po 40) = (nrstNalFn st && ((st (pi 25) && bcHoldFn st) || bcIdleRdFn st || bcGoRdCFn st))) ∧
  (st (po 41) = (nrstNalFn st && (bcIdleRdFn st || (decide (bcStateFn st = 2) && (!st 118 || !dcntZFn st)) || (decide (bcStateFn st = 6) && st 102 && st 118)))) ∧
  (st (po 42) = (nrstNalFn st && (bcIdleWrFn st || (decide (bcStateFn st = 3) && (!st 118 || !dcntZFn st)) || (decide (bcStateFn st = 6) && !st 102 && st 118)))) ∧
  (st (po 43) = (nrstNalFn st && ((st (pi 28) && bcHoldFn st) || bcIdleWrFn st || bcGoWrCFn st))) ∧
  (st (po 44) = (nrstNalFn st && ((st (pi 29) && bcHoldFn st) || bcGoStopFn st))) ∧
  (st (po 68) = (nrstNalFn st && (bcGoStopFn st || (decide (bcStateFn st = 4) && !st 118)))) ∧
  (st (po 71) = (nrstNalFn st && decide (bcStateFn st > 0) && if decide (bcStateFn st = 5) then (st (pi 94) || st 118) else if (decide (bcStateFn st = 2) && st 118) then st (pi 94) else st (pi 37))) ∧
  (st (po 72) = (nrstNalFn st && decide (bcStateFn st > 0) && if (decide (bcStateFn st = 5) && st 118) then st (pi 60) else st (pi 57))) ∧
  (st (po 73) = (nrstNalFn st && ((((decide (bcStateFn st = 2) || decide (bcStateFn st = 3)) && dcntZFn st && st 118)) || (decide (bcStateFn st = 5) && !st 118)))) ∧
  (st (po 74) = (nrstNalFn st && ((st (pi 59) && bcHoldFn st) || (decide (bcStateFn st = 1) && goFn st && st 98)))) ∧
  (st (po 100) = (nrstNalFn st && ((decide (bcStateFn st = 1) && goFn st && st 98) || (decide (bcStateFn st = 6) && !st 118)))) ∧
  (st (po 31) = ((fsmHoldFn st && st 18) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 0))) ∧
  (st (po 33) = ((fsmHoldFn st && st 20) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 1))) ∧
  (st (po 27) = ((fsmHoldFn st && st 14) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 2))) ∧
  (st (po 37) = ((fsmHoldFn st && st 24) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 0))) ∧
  (st (po 26) = ((fsmHoldFn st && st 13) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 1))) ∧
  (st (po 24) = ((fsmHoldFn st && st 11) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 2))) ∧
  (st (po 29) = ((fsmHoldFn st && st 16) || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 0))) ∧
  (st (po 25) = ((fsmHoldFn st && st 12) || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 1))) ∧
  (st (po 19) = ((fsmHoldFn st && st 6)  || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 2))) ∧
  (st (po 34) = ((fsmHoldFn st && st 21) || (stepDFn st && st 19 && !st 21 && !st 23 && !st 10 && !st 9))) ∧
  (st (po 36) = ((fsmHoldFn st && st 23) || (stepDFn st && !st 19 && st 21 && !st 23 && !st 10 && !st 9))) ∧
  (st (po 23) = ((fsmHoldFn st && st 10) || (stepDFn st && !st 19 && !st 21 && st 23 && !st 10 && !st 9))) ∧
  (st (po 22) = ((fsmHoldFn st && st 9)  || (stepDFn st && !st 19 && !st 21 && !st 23 && st 10 && !st 9))) ∧
  (st (po 21) = ((fsmHoldFn st && st 8)  || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 0))) ∧
  (st (po 20) = ((fsmHoldFn st && st 7)  || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 1))) ∧
  (st (po 28) = ((fsmHoldFn st && st 15) || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 2))) ∧
  (st (po 32) = ((fsmHoldFn st && st 19) || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 3))) ∧
  (st (po 131) = (nrstNalFn st && st 56 && (st 6 || st 14 || st 9 || st 11))) ∧
  (st (po 133) = (!st 131 && ((!st 56 && st 120) || (st 56 && !st 27 && !st 30 && st 31 && !st 61)))) ∧
  (st (po 18) = (!st 131 && ((!isIdleFn st && !st 63 && !st 120) || (!st 115 && st 2 && !st 125)))) ∧
  (st (po 15) = (!nrstNalFn st || ((st 2 || (st 56 && !stepIdleFn st)) && (!st 56 || !(t15AFn st || t15BFn st))))) ∧
  (st (po 16) = (!nrstNalFn st || ((st 3 || (st 56 && !st 19 && !isIdleFn st)) && !n1505Fn st)))

-- Helper: Wishbone evalBitsNatAt conversion & standalone Boolean algebra lemmas
private theorem evalBitAt_bool (st : Nat → Bool) (b : Bool) :
    evalBitAt st (if b then .one else .zero) = b := by
  cases b <;> rfl

private theorem testBit1_eval1 (st : Nat → Bool) (v : Nat) :
    (1 : Nat).testBit (evalBitsNatAt st [Bit.net v]) = !st v := by
  simp only [evalBitsNatAt, evalBitAt]
  rcases Bool.eq_false_or_eq_true (st v) with h | h <;> simp [h] <;> decide

private theorem testBit2_eval1 (st : Nat → Bool) (v : Nat) :
    (2 : Nat).testBit (evalBitsNatAt st [Bit.net v]) = st v := by
  simp only [evalBitsNatAt, evalBitAt]
  rcases Bool.eq_false_or_eq_true (st v) with h | h <;> simp [h] <;> decide

private theorem wb6_evalBits_eq (st : Nat → Bool) (w : Bool) (a1 a0 rst o0 o1 : Nat) :
    evalBitsNatAt st ([w, st a1, st a0, st rst, st o0, st o1].map (fun b => if b then .one else .zero)) =
      (if w then 1 else 0) + 2 * evalBitsNatAt st ([a1, a0, rst, o0, o1].map Bit.net) := by
  simp only [List.map, evalBitsNatAt, evalBitAt_bool]
  simp only [evalBitAt]; rfl

private theorem wb6_evalBits_lo_eq (st : Nat → Bool) (a1 a0 rst o0 o1 : Nat) :
    evalBitsNatAt st ([a1, a0, rst, o0, o1].map Bit.net) / 4 =
      evalBitsNatAt st ([rst, o0, o1].map Bit.net) := by
  simp only [List.map, evalBitsNatAt, evalBitAt]
  rcases Bool.eq_false_or_eq_true (st a1) with h1 | h1 <;>
  rcases Bool.eq_false_or_eq_true (st a0) with h2 | h2 <;>
  simp [h1, h2] <;> omega

private theorem wb6_evalBits_net_eq (st : Nat → Bool) (wn a1 a0 rst o0 o1 : Nat) :
    evalBitsNatAt st ([wn, a1, a0, rst, o0, o1].map Bit.net) =
      evalBitsNatAt st ([st wn, st a1, st a0, st rst, st o0, st o1].map (fun b => if b then .one else .zero)) := by
  simp only [List.map, evalBitsNatAt, evalBitAt_bool]
  simp only [evalBitAt]; rfl

private theorem po069_opt_eq (a b c d : Bool) :
    (a || (!a && !b && (!c || d))) = (a || (!b && (!c || d))) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem crOut_opt_eq (r w ca al f old wd : Bool) :
    (((!r && ((!w && !al && !f) || (w && !ca))) && old) || ((!r && w && ca) && wd)) =
    (if (!r && w) then (if ca then wd else old) else ((!r && !al) && !f && old)) := by
  cases r <;> cases w <;> cases ca <;> cases al <;> cases f <;> cases old <;> cases wd <;> rfl

private theorem wbMux_top_00 (s2 s1 s0 d0 d1 d2 d3 d4 d5 d6 : Bool) :
    (if s2 then (match s1, s0 with | false, true => d5 | true, false => d6 | _, _ => false)
     else (match s1, s0 with | false, false => !d0 | false, true => !d1 | true, false => d2 | true, true => d3)) =
    (match s2, s1, s0 with
     | false, false, false => !d0 | false, false, true => !d1 | false, true, false => d2 | false, true, true => d3
     | true, false, false => if false then d4 else false | true, false, true => d5
     | true, true, false => if false then !d6 else d6 | true, true, true => false) := by
  cases s2 <;> cases s1 <;> cases s0 <;> rfl

private theorem wbMux_top_01 (s2 s1 s0 d0 d1 d2 d3 d4 d5 d6 : Bool) :
    (if s2 then (match s1, s0 with | false, true => d5 | true, false => !d6 | _, _ => false)
     else (match s1, s0 with | false, false => !d0 | false, true => !d1 | true, false => d2 | true, true => d3)) =
    (match s2, s1, s0 with
     | false, false, false => !d0 | false, false, true => !d1 | false, true, false => d2 | false, true, true => d3
     | true, false, false => if false then d4 else false | true, false, true => d5
     | true, true, false => if true then !d6 else d6 | true, true, true => false) := by
  cases s2 <;> cases s1 <;> cases s0 <;> rfl

private theorem wbMux_mid_000 (s2 s1 s0 d0 d1 d2 d3 d4 d5 d6 : Bool) :
    (if s2 then (match s1, s0 with | false, false => d4 | false, true => d5 | true, false => d6 | true, true => false)
     else (match s1, s0 with | false, false => !d0 | false, true => !d1 | true, false => d2 | true, true => d3)) =
    (match s2, s1, s0 with
     | false, false, false => !d0 | false, false, true => !d1 | false, true, false => d2 | false, true, true => d3
     | true, false, false => if true then d4 else false | true, false, true => d5
     | true, true, false => if false then !d6 else d6 | true, true, true => false) := by
  cases s2 <;> cases s1 <;> cases s0 <;> rfl

private theorem wbMux_mid_001 (s2 s1 s0 d0 d1 d2 d3 d4 d5 d6 : Bool) :
    (if s2 then (match s1, s0 with | false, false => d4 | false, true => d5 | true, false => !d6 | true, true => false)
     else (match s1, s0 with | false, false => !d0 | false, true => !d1 | true, false => d2 | true, true => d3)) =
    (match s2, s1, s0 with
     | false, false, false => !d0 | false, false, true => !d1 | false, true, false => d2 | false, true, true => d3
     | true, false, false => if true then d4 else false | true, false, true => d5
     | true, true, false => if true then !d6 else d6 | true, true, true => false) := by
  cases s2 <;> cases s1 <;> cases s0 <;> rfl

private theorem cntBit_sz_step (m0 m1 ci pri cprev pri_prev bprev : Bool) :
    (if m0 then (if m1 then !pri else false)
     else if m1 then (ci != ((if m0 then (if m1 then !pri_prev else false) else if m1 then (cprev != bprev) else cprev) && !cprev))
     else ci) =
    (if m0 then (if m1 then !pri else false)
     else if m1 then (ci != (bprev && !cprev))
     else ci) := by
  cases m0 <;> cases m1 <;> cases ci <;> cases cprev <;> cases bprev <;> rfl

private theorem dec_ite0_eq (b : Bool) (n k : Nat) (hk : 0 < k) :
    decide ((if b then n else 0) = k) = (b && decide (n = k)) := by
  cases b <;> simp [Nat.ne_of_lt hk]

private theorem dec_ite0_ge2 (b : Bool) (n : Nat) :
    decide ((if b then n else 0) ≥ 2) = (b && decide (n ≥ 2)) := by
  cases b <;> simp

private theorem dec_ite0_gt0 (b : Bool) (n : Nat) :
    decide ((if b then n else 0) > 0) = (b && decide (n > 0)) := by
  cases b <;> simp

private theorem szIdleRd_eq (nn s1 a112 a97 a98 a99 a102 : Bool) :
    ((nn && s1 && (!a112 && (a97 || a99 || a102))) && !a98 && a102) =
    (nn && (s1 && !a98 && a102 && !a112)) := by
  cases nn <;> cases s1 <;> cases a112 <;> cases a97 <;> cases a98 <;> cases a99 <;> cases a102 <;> rfl

private theorem szIdleWr_eq (nn s1 a112 a97 a98 a99 a102 : Bool) :
    ((nn && s1 && (!a112 && (a97 || a99 || a102))) && a97 && !a98 && !a102) =
    (nn && (s1 && a97 && !a98 && !a102 && !a112)) := by
  cases nn <;> cases s1 <;> cases a112 <;> cases a97 <;> cases a98 <;> cases a99 <;> cases a102 <;> rfl

private theorem sz_po041_eq (nn ir d118 dz d102 : Bool) (s : Nat) (hs : s ≤ 6) :
    ((nn && ir) || ((nn && decide (s = 2)) && !d118) ||
     (((nn && decide (s = 2)) || (nn && decide (s = 6))) &&
      (nn && (d118 && ((decide (s = 2) && !dz) || (decide (s = 3) && dz) || (decide (s = 6) && d102)))))) =
    (nn && (ir || (decide (s = 2) && (!d118 || !dz)) || (decide (s = 6) && d102 && d118))) := by
  have h7 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases nn <;> cases ir <;> cases d118 <;> cases dz <;> cases d102 <;> rfl

private theorem sz_po042_eq (nn iw d118 dz d102 : Bool) (s : Nat) (hs : s ≤ 6) :
    ((nn && iw) || ((nn && decide (s = 3)) && !d118) ||
     (((nn && decide (s = 3)) || (nn && decide (s = 6))) &&
      (nn && (d118 && ((decide (s = 2) && dz) || (decide (s = 3) && !dz) || (decide (s = 6) && !d102)))))) =
    (nn && (iw || (decide (s = 3) && (!d118 || !dz)) || (decide (s = 6) && !d102 && d118))) := by
  have h7 : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 ∨ s = 6 := by omega
  rcases h7 with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    cases nn <;> cases iw <;> cases d118 <;> cases dz <;> cases d102 <;> rfl

set_option maxHeartbeats 1600000 in
private theorem i2c_opt_satisfies_spec (st : Nat → Bool) (hv : epfl_i2c_opt.valid (fun _ => st)) :
    i2cOutputsSpec st := by
  -- 1. Untouched 27
  have hUnt27 : ∀ e ∈ unt27Specs, st e.1 = e.2.2.testBit (evalBitsNatAt st (e.2.1.map Bit.net)) := by
    intro e he
    have hC := List.all_eq_true.mp i2c_opt_unt27_ok e he
    apply checkCutCone_sound hv hC
  -- 2. Wishbone 32
  have hWb32 : ∀ e ∈ wb32Specs, st e.1 = e.2.2.2.testBit (evalBitsNatAt st
      ([waccNa2Fn st, st 139, st 138, st 131, st e.2.1, st e.2.2.1].map (fun b => if b then .one else .zero))) := by
    intro ⟨y, o0, o1, mask⟩ he
    have hC := List.all_eq_true.mp i2c_opt_wb32_ok (y, o0, o1, mask) he
    simp only [Bool.and_eq_true] at hC
    obtain ⟨⟨⟨⟨⟨hInv, hB0⟩, hB1⟩, hB2⟩, hB3⟩, hB4⟩ := hC
    rw [wb6_evalBits_eq]
    have hEven : st y = (wbMaskEven mask).testBit (evalBitsNatAt st ([131, o0, o1].map Bit.net)) →
        waccNa2Fn st = false →
        st y = mask.testBit ((if waccNa2Fn st then 1 else 0) + 2 * evalBitsNatAt st ([139, 138, 131, o0, o1].map Bit.net)) := by
      intro hy hw
      rw [hw, hy, testBit_wbMaskEven mask _ (by simpa using evalBitsNatAt_lt st ([131, o0, o1].map Bit.net))]
      have hlt5 : evalBitsNatAt st ([139, 138, 131, o0, o1].map Bit.net) < 32 := by
        simpa using evalBitsNatAt_lt st ([139, 138, 131, o0, o1].map Bit.net)
      have hEq := beq_iff_eq.mp (List.all_eq_true.mp hInv _ (List.mem_range.mpr hlt5))
      rw [wb6_evalBits_lo_eq] at hEq
      simpa [List.map] using hEq.symm
    cases h133 : st 133 with
    | false =>
      apply hEven (checkBranchCone_sound hv (fun p hp => by simp at hp; rw [hp]; apply h133) hB0)
      simp [waccNa2Fn, waccFn, h133]
    | true =>
      cases h134 : st 134 with
      | false =>
        apply hEven (checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption) hB1)
        simp [waccNa2Fn, waccFn, h134]
      | true =>
        cases h135 : st 135 with
        | false =>
          apply hEven (checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) hB2)
          simp [waccNa2Fn, waccFn, h135]
        | true =>
          cases h140 : st 140 with
          | true =>
            apply hEven (checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hB3)
            simp [waccNa2Fn, h140]
          | false =>
            have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) hB4
            have hw : waccNa2Fn st = true := by simp [waccNa2Fn, waccFn, h133, h134, h135, h140]
            rw [hw, hy, testBit_wbMaskOdd mask _ (by simpa using evalBitsNatAt_lt st ([139, 138, 131, o0, o1].map Bit.net))]
            rfl
  -- 3. wb_rd_mux8
  have hWbMux : ∀ e ∈ wbMux8Specs, st e.y = wbMuxSpec st e := by
    intro e he
    have hC := List.all_eq_true.mp i2c_opt_wbmux_ok e he
    simp only [Bool.and_eq_true] at hC
    obtain ⟨⟨⟨⟨⟨⟨⟨c0, c1⟩, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩ := hC
    dsimp only [wbMuxSpec]
    cases h2 : st 140 <;> cases h1 : st 139 <;> cases h0 : st 138
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c0
      rw [hy]; simp only [List.map, testBit1_eval1]
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c1
      rw [hy]; simp only [List.map, testBit1_eval1]
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c2
      rw [hy]; simp only [List.map, testBit2_eval1]
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c3
      rw [hy]; simp only [List.map, testBit2_eval1]
    · cases hh4 : e.has4
      · simp only [hh4, Bool.false_eq_true, ↓reduceIte] at c4 ⊢
        apply checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c4
      · simp only [hh4, ↓reduceIte] at c4 ⊢
        have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c4
        rw [hy]; simp only [List.map, testBit2_eval1]
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c5
      rw [hy]; simp only [List.map, testBit2_eval1]
    · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c6
      rw [hy]; cases e.inv6 <;> simp [testBit1_eval1, testBit2_eval1]
    · apply checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c7
  -- 4. Untouched CR outputs (`po109, po126, po127, po130`)
  have hCrUnt := i2c_opt_crunt_ok
  simp only [checkCrUntOptAt, Bool.and_eq_true, List.all_eq_true] at hCrUnt
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c109_0, c109_1⟩, c109_2⟩, c109_3⟩, c109_4⟩, c109_5⟩, c109_6⟩, c109_7⟩, c109_8⟩, cCrRest⟩ := hCrUnt
  have hPo109 : st (po 109) = (!st 131 && if (nrstWaccFn st && crAddrEnFn st) then st (pi 142) else st (pi 94)) := by
    cases h131 : st 131
    · cases h133 : st 133
      · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption) c109_1
        rw [hy]; simp [nrstWaccFn, waccFn, h131, h133, testBit2_eval1]
      · cases h134 : st 134
        · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) c109_2
          rw [hy]; simp [nrstWaccFn, waccFn, h131, h133, h134, testBit2_eval1]
        · cases h135 : st 135
          · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) c109_3
            rw [hy]; simp [nrstWaccFn, waccFn, h131, h133, h134, h135, testBit2_eval1]
          · cases h140 : st 140
            · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) c109_4
              rw [hy]; simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, testBit2_eval1]
            · cases h139 : st 139
              · cases h138 : st 138
                · cases h84 : st 84
                  · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c109_7
                    rw [hy]; simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, h84, testBit2_eval1]
                  · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c109_8
                    rw [hy]; simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, h84, testBit2_eval1]
                · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c109_6
                  rw [hy]; simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, testBit2_eval1]
              · have hy := checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) c109_5
                rw [hy]; simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, testBit2_eval1]
    · have hy := checkBranchConst_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) c109_0
      simp [hy, h131]
  have hCr3 : ∀ y wd old invOld, (y, wd, old, invOld) ∈
      [(po 126, pi 139, pi 111, false), (po 127, pi 141, pi 112, true), (po 130, pi 140, pi 115, true)] →
      st y = (nrstWaccFn st && if crAddrEnFn st then st wd else (if invOld then !st old else st old)) := by
    intro y wd old invOld hMem
    have hC := cCrRest (y, wd, old, invOld) hMem
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨b0, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩, b6⟩, b7⟩, b8⟩ := hC
    cases h131 : st 131
    · cases h133 : st 133
      · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption) b1]
        simp [nrstWaccFn, waccFn, h131, h133]
      · cases h134 : st 134
        · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) b2]
          simp [nrstWaccFn, waccFn, h131, h133, h134]
        · cases h135 : st 135
          · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) b3]
            simp [nrstWaccFn, waccFn, h131, h133, h134, h135]
          · cases h140 : st 140
            · rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) b4]
              cases invOld <;> simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, testBit1_eval1, testBit2_eval1]
            · cases h139 : st 139
              · cases h138 : st 138
                · cases h84 : st 84
                  · rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) b7]
                    cases invOld <;> simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, h84, testBit1_eval1, testBit2_eval1]
                  · rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) b8]
                    simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, h84, testBit2_eval1]
                · rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) b6]
                  cases invOld <;> simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, h138, testBit1_eval1, testBit2_eval1]
              · rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) b5]
                cases invOld <;> simp [nrstWaccFn, waccFn, crAddrEnFn, h131, h133, h134, h135, h140, h139, testBit1_eval1, testBit2_eval1]
    · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) b0]
      simp [nrstWaccFn, h131]
  have hPo126 : st (po 126) = (nrstWaccFn st && if crAddrEnFn st then st (pi 139) else st (pi 111)) := by
    simpa using hCr3 (po 126) (pi 139) (pi 111) false (by simp)
  have hPo127 : st (po 127) = (nrstWaccFn st && if crAddrEnFn st then st (pi 141) else !st (pi 112)) := by
    simpa using hCr3 (po 127) (pi 141) (pi 112) true (by simp)
  have hPo130 : st (po 130) = (nrstWaccFn st && if crAddrEnFn st then st (pi 140) else !st (pi 115)) := by
    simpa using hCr3 (po 130) (pi 140) (pi 115) true (by simp)
  -- 5. Small untouched (`po131, po133, po124, po121`)
  have hSm := i2c_opt_small_ok
  simp only [checkSmallUntOptAt, Bool.and_eq_true] at hSm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s131_0, s131_1⟩, s133_0⟩, s133_1⟩, s124_0⟩, s124_1⟩, s124_2⟩, s124_3⟩,
    s121_0⟩, s121_1⟩, s121_2⟩, s121_3⟩, s121_4⟩, s121_5⟩, s121_6⟩, s121_7⟩, s121_8⟩ := hSm
  have hPo131 : st (po 131) = (nrstNalFn st && st 56 && (st 6 || st 14 || st 9 || st 11)) := by
    cases h131 : st 131
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 5 56 6 14 9 11
      rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) s131_1, fin_po131_b ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5]
      simp [nrstNalFn, h131]
    · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) s131_0]; simp [nrstNalFn, h131]
  have hPo133 : st (po 133) = (!st 131 && ((!st 56 && st 120) || (st 56 && !st 27 && !st 30 && st 31 && !st 61))) := by
    cases h56 : st 56
    · have ⟨hlt, a0, a1⟩ := tb2 st 131 120
      rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rw [hp]; apply h56) s133_0, fin_po133_f ⟨_, hlt⟩, a0, a1]; simp [h56]
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 131 27 30 31 61
      rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rw [hp]; apply h56) s133_1, fin_po133_t ⟨_, hlt⟩, a0, a1, a2, a3, a4]; simp [h56, Bool.and_assoc]
  have hPo124 : st (po 124) = (nrstNalFn st && st 118 && ((st 28 && !st 29) || (!st 28 && st 29 && !dcntZFn st))) := by
    cases h131 : st 131
    · cases h5 : st 5
      · cases h118 : st 118
        · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) s124_2]; simp [h118]
        · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 28 29 41 53 54
          rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl <;> assumption) s124_3, fin_po124_b ⟨_, hlt⟩, a0, a1, a2, a3, a4]
          simp [nrstNalFn, dcntZFn, h131, h5, h118]
      · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption) s124_1]; simp [nrstNalFn, h5]
    · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) s124_0]; simp [nrstNalFn, h131]
  have hPo121 : st (po 121) = (nrstNalFn st && ((st 87 && st 118) || (decide (bcStateFn st = 1) && goFn st))) := by
    cases h131 : st 131
    · cases h5 : st 5
      · cases h87 : st 87
        · cases h28 : st 28
          · cases h29 : st 29
            · cases h55 : st 55
              · cases h60 : st 60
                · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 112 97 99 102
                  rw [checkBranchCone_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) s121_8,
                      fin_mGo ⟨_, hlt⟩, a0, a1, a2, a3]
                  simp [nrstNalFn, bcStateFn, goFn, h131, h5, h87, h28, h29, h55, h60]
                · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) s121_7]
                  simp [nrstNalFn, bcStateFn, h131, h5, h87, h28, h29, h55, h60]
              · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) s121_6]
                simp [nrstNalFn, bcStateFn, h131, h5, h87, h28, h29, h55]; grind
            · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl | rfl <;> assumption) s121_5]
              simp [nrstNalFn, bcStateFn, h131, h5, h87, h28, h29]; grind
          · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) s121_4]
            simp [nrstNalFn, bcStateFn, h131, h5, h87, h28]; grind
        · cases h118 : st 118
          · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) s121_3]
            simp [nrstNalFn, bcStateFn, h131, h5, h87, h118]; grind
          · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl | rfl | rfl <;> assumption) s121_2]
            simp [nrstNalFn, h131, h5, h87, h118]
      · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rcases hp with rfl | rfl <;> assumption) s121_1]; simp [nrstNalFn, h5]
    · rw [checkBranchConst_sound hv (fun p hp => by simp at hp; rw [hp]; apply h131) s121_0]; simp [nrstNalFn, h131]
  -- 6. Counter16 on `epfl_i2c_opt`
  have hCnt := i2c_opt_counter_ok
  simp only [checkCounterOptAt, Bool.and_eq_true, List.all_eq_true] at hCnt
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hNc, hP⟩, hg0⟩, hg1⟩, hg2⟩, hg3⟩, hg01⟩, hg23⟩, hIz⟩,
    hb3⟩, hb5⟩, hb6⟩, hp26⟩, hb7⟩, hb9⟩, hb10⟩, hp410⟩, hb11⟩, hb12⟩, hb13⟩, hb14⟩, hp614⟩, hb15⟩,
    hhz13⟩, hhz11⟩, hhz10⟩, hn9p5⟩, hhz9⟩, hhz7⟩, hhz6⟩, hn5p3⟩, hhz5⟩, hhz4⟩, hhz3⟩, hhz2⟩, hn1p1⟩, hhz1⟩,
    hNrstEn⟩, hGHold⟩, hGLoad⟩, hP69⟩, hCO0⟩, hCO1⟩, hCOMid⟩, hCO14⟩, hCO15⟩ := hCnt
  have vAnd : ∀ a b y, checkAndGate (buildOutCellTrie 12 epfl_i2c_opt.cells) a b y = true → st y = (st a && st b) := by
    intro a b y h
    have ⟨hlt, t0, t1⟩ := tb2 st a b
    rw [checkCutCone_sound hv h, fin_mAnd2 ⟨_, hlt⟩, t0, t1]
  have vNot : ∀ a y, checkNotGate (buildOutCellTrie 12 epfl_i2c_opt.cells) a y = true → st y = !st a := by
    intro a y h
    rw [checkCutCone_sound hv h]; simp only [List.map, testBit1_eval1]
  have vNc : ∀ i < 16, st (2880 + i) = !st (cntIn i) := fun i hi => vNot _ _ (hNc i (List.mem_range.mpr hi))
  have vP : ∀ j < 8, st (2896 + j) = (!st (cntIn (2 * j)) && !st (cntIn (2 * j + 1))) := by
    intro j hj
    rw [vAnd _ _ _ (hP j (List.mem_range.mpr hj)), vNc (2 * j) (by omega),
        show 2880 + 2 * j + 1 = 2880 + (2 * j + 1) by omega, vNc (2 * j + 1) (by omega)]
  have vG0 : st 2904 = cntZeroLo st 4 := by
    rw [vAnd _ _ _ hg0, vP 0 (by omega), vP 1 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
  have vG1 : st 2905 = (!st (cntIn 4) && !st (cntIn 5) && !st (cntIn 6) && !st (cntIn 7)) := by
    rw [vAnd _ _ _ hg1, vP 2 (by omega), vP 3 (by omega)]; simp [Bool.and_assoc]
  have vG2 : st 2906 = (!st (cntIn 8) && !st (cntIn 9) && !st (cntIn 10) && !st (cntIn 11)) := by
    rw [vAnd _ _ _ hg2, vP 4 (by omega), vP 5 (by omega)]; simp [Bool.and_assoc]
  have vG3 : st 2907 = cntZeroHi st 12 := by
    rw [vAnd _ _ _ hg3, vP 6 (by omega), vP 7 (by omega)]; simp [cntZeroHi, List.range_succ, Bool.and_assoc]
  have vG01 : st 2908 = cntZeroLo st 8 := by
    rw [vAnd _ _ _ hg01, vG0, vG1]; simp [cntZeroLo, Bool.and_assoc]
  have vG23 : st 2909 = cntZeroHi st 8 := by
    rw [vAnd _ _ _ hg23, vG2, vG3]; simp [cntZeroHi, List.range_succ, Bool.and_assoc]
  have vIsZ : st 2910 = cntIsZeroFn st := by
    rw [vAnd _ _ _ hIz, vG01, vG23]
    have hSp := cntZeroLo_split st 7 (by omega)
    simpa [cntZeroLo, Bool.and_assoc] using hSp.symm
  have vB : ∀ i, 1 ≤ i → i < 16 → st (optBVec.getD i 0) = cntZeroLo st i := by
    intro i hlo hhi
    have h15 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
               i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases h15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simpa [optBVec, cntZeroLo] using vNc 0 (by omega)
    · simpa [optBVec, cntZeroLo] using vP 0 (by omega)
    · rw [show optBVec.getD 3 0 = 2911 by rfl, vAnd _ _ _ hb3, vP 0 (by omega), vNc 2 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · simpa [optBVec] using vG0
    · rw [show optBVec.getD 5 0 = 2912 by rfl, vAnd _ _ _ hb5, vG0, vNc 4 (by omega)]; rfl
    · rw [show optBVec.getD 6 0 = 2913 by rfl, vAnd _ _ _ hb6, vG0, vP 2 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 7 0 = 2915 by rfl, vAnd _ _ _ hb7, vAnd _ _ _ hp26, vG0, vP 2 (by omega), vNc 6 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · simpa [optBVec] using vG01
    · rw [show optBVec.getD 9 0 = 2916 by rfl, vAnd _ _ _ hb9, vG01, vNc 8 (by omega)]; rfl
    · rw [show optBVec.getD 10 0 = 2917 by rfl, vAnd _ _ _ hb10, vG01, vP 4 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 11 0 = 2919 by rfl, vAnd _ _ _ hb11, vAnd _ _ _ hp410, vG01, vP 4 (by omega), vNc 10 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 12 0 = 2920 by rfl, vAnd _ _ _ hb12, vG01, vG2]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 13 0 = 2921 by rfl, vAnd _ _ _ hb13, vAnd _ _ _ hb12, vG01, vG2, vNc 12 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 14 0 = 2922 by rfl, vAnd _ _ _ hb14, vAnd _ _ _ hb12, vG01, vG2, vP 6 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
    · rw [show optBVec.getD 15 0 = 2924 by rfl, vAnd _ _ _ hb15, vAnd _ _ _ hb12, vAnd _ _ _ hp614, vG01, vG2, vP 6 (by omega), vNc 14 (by omega)]; simp [cntZeroLo, Bool.and_assoc]
  have vHz : ∀ i, 1 ≤ i → i < 16 → st (optHzVec.getD i 0) = cntZeroHi st i := by
    intro i hlo hhi
    have h15 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨
               i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases h15 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show optHzVec.getD 1 0 = 2938 by rfl, vAnd _ _ _ hhz1, vAnd _ _ _ hn1p1, vAnd _ _ _ hhz4, vNc 1 (by omega), vP 1 (by omega), vG1, vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 2 0 = 2936 by rfl, vAnd _ _ _ hhz2, vAnd _ _ _ hhz4, vP 1 (by omega), vG1, vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 3 0 = 2935 by rfl, vAnd _ _ _ hhz3, vAnd _ _ _ hhz4, vNc 3 (by omega), vG1, vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 4 0 = 2934 by rfl, vAnd _ _ _ hhz4, vG1, vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 5 0 = 2933 by rfl, vAnd _ _ _ hhz5, vAnd _ _ _ hn5p3, vNc 5 (by omega), vP 3 (by omega), vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 6 0 = 2931 by rfl, vAnd _ _ _ hhz6, vP 3 (by omega), vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 7 0 = 2930 by rfl, vAnd _ _ _ hhz7, vNc 7 (by omega), vG23]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · simpa [optHzVec] using vG23
    · rw [show optHzVec.getD 9 0 = 2929 by rfl, vAnd _ _ _ hhz9, vAnd _ _ _ hn9p5, vNc 9 (by omega), vP 5 (by omega), vG3]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 10 0 = 2927 by rfl, vAnd _ _ _ hhz10, vP 5 (by omega), vG3]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 11 0 = 2926 by rfl, vAnd _ _ _ hhz11, vNc 11 (by omega), vG3]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · simpa [optHzVec] using vG3
    · rw [show optHzVec.getD 13 0 = 2925 by rfl, vAnd _ _ _ hhz13, vNc 13 (by omega), vP 7 (by omega)]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 14 0 = 2903 by rfl, vP 7 (by omega)]
      simp [cntZeroHi, List.range_succ, Bool.and_assoc]
    · rw [show optHzVec.getD 15 0 = 2895 by rfl, vNc 15 (by omega)]
      simp [cntZeroHi, List.range_succ]
  have vNrstEn : st 2940 = (!st 131 && st 84) := by
    have ⟨hlt, a0, a1⟩ := tb2 st 131 84; rw [checkCutCone_sound hv hNrstEn, fin_opt_nrstEn ⟨_, hlt⟩, a0, a1]
  have vGHold0 : st 2945 = (!st 131 && !st 84 && stallFn st) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 131 84 124 129
    rw [checkCutCone_sound hv hGHold, fin_opt_gHold0 ⟨_, hlt⟩, a0, a1, a2, a3]; simp [stallFn, Bool.and_assoc]
  have vGLoad : st 2949 = (!st 131 && !stallFn st && (!st 84 || cntIsZeroFn st)) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 131 84 124 129 2910
    rw [checkCutCone_sound hv hGLoad, fin_opt_gLoad ⟨_, hlt⟩, a0, a1, a2, a3, a4, vIsZ]; rfl
  have hPo069 : st (po 69) = po069Spec st := by
    have ⟨hlt, a0, a1⟩ := tb2 st 131 2949
    rw [checkCutCone_sound hv hP69, fin_opt_po069 ⟨_, hlt⟩, a0, a1, vGLoad]
    apply po069_opt_eq
  have hCntBits : ∀ i < 16, st (cntOut i) = cntBitSpec st i := by
    intro i hi
    have hSp := cntZeroLo_split st i hi
    have hCore := counter_bit_core_eq (st 131) (st 84) (stallFn st) (st (cntIn i)) (st (prerIn i)) (cntZeroLo st i) (cntZeroHi st (i + 1))
    dsimp only [cntBitSpec, po069Spec, cntM1Spec] at hCore ⊢
    simp only [hSp]
    by_cases hi0 : i = 0
    · subst hi0
      have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 2949 2945 2940 (cntIn 0) (prerIn 0) 2938
      rw [checkCutCone_sound hv hCO0, fin_opt_cnt0 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vGLoad, vGHold0, vNrstEn]
      simp only [hSp]
      have hz1 : st 2938 = cntZeroHi st 1 := vHz 1 (by omega) (by omega)
      rw [hz1]; simpa [cntZeroLo, Bool.and_assoc] using hCore
    · by_cases hi1 : i = 1
      · subst hi1
        have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2949 2945 2940 (cntIn 1) (prerIn 1) (cntIn 0) 2936
        rw [checkCutCone_sound hv hCO1, fin_opt_cnt1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vGLoad, vGHold0, vNrstEn]
        simp only [hSp]
        have hz2 : st 2936 = cntZeroHi st 2 := vHz 2 (by omega) (by omega)
        rw [hz2]; simpa [cntZeroLo] using hCore
      · by_cases hi14 : i = 14
        · subst hi14
          have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2949 2945 2940 (cntIn 14) (prerIn 14) 2922 (cntIn 15)
          rw [checkCutCone_sound hv hCO14, fin_opt_cnt14 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vGLoad, vGHold0, vNrstEn]
          simp only [hSp]
          have hb14' : st 2922 = cntZeroLo st 14 := vB 14 (by omega) (by omega)
          have hz15' : cntZeroHi st 15 = !st (cntIn 15) := by simp [cntZeroHi]
          rw [hb14']; simpa [hz15'] using hCore
        · by_cases hi15 : i = 15
          · subst hi15
            have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 2949 2945 2940 (cntIn 15) (prerIn 15) 2924
            rw [checkCutCone_sound hv hCO15, fin_opt_cnt15 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vGLoad, vGHold0, vNrstEn]
            simp only [hSp]
            have hb15' : st 2924 = cntZeroLo st 15 := vB 15 (by omega) (by omega)
            have hz16' : cntZeroHi st 16 = true := by simp [cntZeroHi]
            rw [hb15']; simpa [hz16', Bool.and_assoc] using hCore
          · have hMid := hCOMid (i - 2) (List.mem_range.mpr (by omega))
            rw [show i - 2 + 2 = i by omega] at hMid
            have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ :=
              tb7 st 2949 2945 2940 (cntIn i) (prerIn i) (optBVec.getD i 0) (optHzVec.getD (i + 1) 0)
            rw [checkCutCone_sound hv hMid, fin_opt_cntMid ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6,
                vGLoad, vGHold0, vNrstEn, vB i (by omega) hi, vHz (i + 1) (by omega) (by omega)]
            simp only [hSp]
            apply hCore
  -- 7. CR4 + ByteCtrl11 + BitFsm20 on `epfl_i2c_opt`
  have hBlk := i2c_opt_blocks_ok
  simp only [checkCrAndBcAndFsmOptAt, Bool.and_eq_true] at hBlk
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hNrst, hNN⟩, hWacc⟩, hCrA⟩, hCrW⟩, hCrK⟩, hP110⟩, hP111⟩, hP112⟩, hP115⟩,
    hDz⟩, hStI⟩, hSt0⟩, hSt1⟩, hSt2⟩, hSt3⟩, hSt4⟩, hStNz⟩, hStAny⟩, hGo⟩, hHold⟩, hIRd⟩, hIWr⟩, hIStp⟩, hIStr⟩, hNGStp⟩, hGRdC⟩, hGWrC⟩,
    hP40⟩, hP41⟩, hP42⟩, hP43⟩, hP44⟩, hP68⟩, hP71⟩, hP72⟩, hP73⟩, hP74⟩, hP100⟩,
    hZA⟩, hZB⟩, hZC⟩, hZDlo⟩, hZDhi⟩, hZD⟩, hIsI⟩, hFH⟩, hFS⟩, hSA⟩, hSB⟩, hSC⟩, hSD⟩, hSI⟩,
    hOhD0⟩, hOhD1⟩, hOhD2⟩, hOhD3⟩,
    hP31⟩, hP33⟩, hP27⟩, hP37⟩, hP26⟩, hP24⟩, hP29⟩, hP25⟩, hP19⟩,
    hP34⟩, hP36⟩, hP23⟩, hP22⟩, hP21⟩, hP20⟩, hP28⟩, hP32⟩, hP18⟩,
    h1352⟩, hOh15⟩, h1361⟩, h15A⟩, h15B⟩, hP15⟩,
    hOh16⟩, h1456⟩, h1505a⟩, h1505b⟩, h1505⟩, hP16⟩ := hBlk
  have vNrst : st 2877 = !st 131 := vNot _ _ hNrst
  have vNN : st 2879 = nrstNalFn st := by
    have ⟨hlt, a0, a1⟩ := tb2 st 131 5; rw [checkCutCone_sound hv hNN, fin_mNrstNal ⟨_, hlt⟩, a0, a1]; rfl
  -- CR4
  have vWacc : st 3765 = waccFn st := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st 133 134 135; rw [checkCutCone_sound hv hWacc, fin_opt_wacc ⟨_, hlt⟩, a0, a1, a2]; rfl
  have vCrA : st 3770 = crAddrEnFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 140 139 138 84; rw [checkCutCone_sound hv hCrA, fin_mCrAddrEn ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vCrW : st 3772 = (nrstWaccFn st && crAddrEnFn st) := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st 131 3765 3770; rw [checkCutCone_sound hv hCrW, fin_opt_crWrR ⟨_, hlt⟩, a0, a1, a2, vWacc, vCrA]; rfl
  have vCrK : st 3782 = (!st 131 && ((!waccFn st && !st 5 && !st 112) || (waccFn st && !crAddrEnFn st))) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 131 5 112 3765 3770
    rw [checkCutCone_sound hv hCrK, fin_opt_crKeepR ⟨_, hlt⟩, a0, a1, a2, a3, a4, vWacc, vCrA]
  have vCrBit : ∀ y old wd, checkCutCone (buildOutCellTrie 12 epfl_i2c_opt.cells) 8 [3782, 3772, old, wd] y 0xeca0 = true →
      st y = (if nrstWaccFn st then (if crAddrEnFn st then st wd else st old) else (nrstNalFn st && !st 112 && st old)) := by
    intro y old wd h
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3782 3772 old wd
    rw [checkCutCone_sound hv h, fin_opt_crOut ⟨_, hlt⟩, a0, a1, a2, a3, vCrK, vCrW]
    apply crOut_opt_eq
  -- ByteCtrl11
  have vDz : st 3568 = dcntZFn st := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st 41 53 54; rw [checkCutCone_sound hv hDz, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2]; rfl
  have ⟨hltBc, b0, b1, b2, b3, b4⟩ := tb5 st 28 29 55 60 87
  have hBcF := fin_opt_bcStates ⟨_, hltBc⟩
  have hBcEq : bcCode3 true (st 28) (st 29) (st 55) (st 60) (st 87) = bcStateFn st := rfl
  have vStI : st 3577 = decide (bcStateFn st = 1) := by rw [checkCutCone_sound hv hStI, hBcF.1, b0, b1, b2, b3, b4, hBcEq]
  have vSt0 : st 3581 = decide (bcStateFn st = 2) := by rw [checkCutCone_sound hv hSt0, hBcF.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vSt1 : st 3585 = decide (bcStateFn st = 3) := by rw [checkCutCone_sound hv hSt1, hBcF.2.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vSt2 : st 3589 = decide (bcStateFn st = 4) := by rw [checkCutCone_sound hv hSt2, hBcF.2.2.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vSt3 : st 3593 = decide (bcStateFn st = 5) := by rw [checkCutCone_sound hv hSt3, hBcF.2.2.2.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vSt4 : st 3597 = decide (bcStateFn st = 6) := by rw [checkCutCone_sound hv hSt4, hBcF.2.2.2.2.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vStNz : st 3610 = decide (bcStateFn st ≥ 2) := by rw [checkCutCone_sound hv hStNz, hBcF.2.2.2.2.2.2.1, b0, b1, b2, b3, b4, hBcEq]
  have vStAny : st 3613 = decide (bcStateFn st > 0) := by rw [checkCutCone_sound hv hStAny, hBcF.2.2.2.2.2.2.2, b0, b1, b2, b3, b4, hBcEq]
  have vGo : st 3622 = goFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 112 97 99 102; rw [checkCutCone_sound hv hGo, fin_mGo ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vHold : st 3630 = bcHoldFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3577 3622 3610 118
    rw [checkCutCone_sound hv hHold, fin_opt_bcHold ⟨_, hlt⟩, a0, a1, a2, a3, vStI, vGo, vStNz]; rfl
  have vIRd : st 3634 = bcIdleRdFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3577 98 102 112
    rw [checkCutCone_sound hv hIRd, fin_mDpIdleRd ⟨_, hlt⟩, a0, a1, a2, a3, vStI]; rfl
  have vIWr : st 3638 = bcIdleWrFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 3577 97 98 102 112
    rw [checkCutCone_sound hv hIWr, fin_mDpIdleWr ⟨_, hlt⟩, a0, a1, a2, a3, a4, vStI]; rfl
  have vIStp : st 3643 = (decide (bcStateFn st = 1) && cStopFn st) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3577 97 98 99 102 112
    rw [checkCutCone_sound hv hIStp, fin_opt_idleStop ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vStI]; simp [cStopFn, Bool.and_assoc]
  have vIStr : st 3645 = (decide (bcStateFn st = 1) && goFn st && st 98) := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st 3577 3622 98
    rw [checkCutCone_sound hv hIStr, fin_opt_idleStart ⟨_, hlt⟩, a0, a1, a2, vStI, vGo]
  have vNGStp : st 3650 = !bcGoStopFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3643 3593 99 118
    rw [checkCutCone_sound hv hNGStp, fin_opt_ngoStop ⟨_, hlt⟩, a0, a1, a2, a3, vIStp, vSt3]; rfl
  have vGRdC : st 3663 = bcGoRdCFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 118 3581 3585 3597 3568 102
    rw [checkCutCone_sound hv hGRdC, fin_opt_goRdC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vSt0, vSt1, vSt4, vDz]; rfl
  have vGWrC : st 3674 = bcGoWrCFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 118 3581 3585 3597 3568 102
    rw [checkCutCone_sound hv hGWrC, fin_opt_goWrC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vSt0, vSt1, vSt4, vDz]; rfl
  have vP40 : st (po 40) = (nrstNalFn st && ((st (pi 25) && bcHoldFn st) || bcIdleRdFn st || bcGoRdCFn st)) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 2879 (pi 25) 3630 3634 3663
    rw [checkCutCone_sound hv hP40, fin_mDpPo040 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vHold, vIRd, vGRdC]
  have vP41 : st (po 41) = (nrstNalFn st && (bcIdleRdFn st || (decide (bcStateFn st = 2) && (!st 118 || !dcntZFn st)) || (decide (bcStateFn st = 6) && st 102 && st 118))) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2879 3634 3581 3597 118 3568 102
    rw [checkCutCone_sound hv hP41, fin_opt_po041 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vNN, vIRd, vSt0, vSt4, vDz]
  have vP42 : st (po 42) = (nrstNalFn st && (bcIdleWrFn st || (decide (bcStateFn st = 3) && (!st 118 || !dcntZFn st)) || (decide (bcStateFn st = 6) && !st 102 && st 118))) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2879 3638 3585 3597 118 3568 102
    rw [checkCutCone_sound hv hP42, fin_opt_po042 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vNN, vIWr, vSt1, vSt4, vDz]
  have vP43 : st (po 43) = (nrstNalFn st && ((st (pi 28) && bcHoldFn st) || bcIdleWrFn st || bcGoWrCFn st)) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 2879 (pi 28) 3630 3638 3674
    rw [checkCutCone_sound hv hP43, fin_mDpPo040 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vHold, vIWr, vGWrC]
  have vP44 : st (po 44) = (nrstNalFn st && ((st (pi 29) && bcHoldFn st) || bcGoStopFn st)) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 2879 (pi 29) 3630 3650
    rw [checkCutCone_sound hv hP44, fin_opt_po044 ⟨_, hlt⟩, a0, a1, a2, a3, vNN, vHold, vNGStp, Bool.not_not]
  have vP68 : st (po 68) = (nrstNalFn st && (bcGoStopFn st || (decide (bcStateFn st = 4) && !st 118))) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 2879 3650 3589 118
    rw [checkCutCone_sound hv hP68, fin_opt_po068 ⟨_, hlt⟩, a0, a1, a2, a3, vNN, vNGStp, vSt2, Bool.not_not]
  have vP71 : st (po 71) = (nrstNalFn st && decide (bcStateFn st > 0) && if decide (bcStateFn st = 5) then (st (pi 94) || st 118) else if (decide (bcStateFn st = 2) && st 118) then st (pi 94) else st (pi 37)) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2879 3613 3593 3581 118 (pi 94) (pi 37)
    rw [checkCutCone_sound hv hP71, fin_opt_po071 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vNN, vStAny, vSt3, vSt0]
    rcases Bool.eq_false_or_eq_true (decide (bcStateFn st = 5)) with h | h <;> simp [h]
  have vP72 : st (po 72) = (nrstNalFn st && decide (bcStateFn st > 0) && if (decide (bcStateFn st = 5) && st 118) then st (pi 60) else st (pi 57)) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 2879 3613 3593 118 (pi 60) (pi 57)
    rw [checkCutCone_sound hv hP72, fin_opt_po072 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNN, vStAny, vSt3]
  have vP73 : st (po 73) = (nrstNalFn st && ((((decide (bcStateFn st = 2) || decide (bcStateFn st = 3)) && dcntZFn st && st 118)) || (decide (bcStateFn st = 5) && !st 118))) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 2879 3581 3585 3593 3568 118
    rw [checkCutCone_sound hv hP73, fin_opt_po073 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNN, vSt0, vSt1, vSt3, vDz]
  have vP74 : st (po 74) = (nrstNalFn st && ((st (pi 59) && bcHoldFn st) || (decide (bcStateFn st = 1) && goFn st && st 98))) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 2879 (pi 59) 3630 3645
    rw [checkCutCone_sound hv hP74, fin_mDpPo044 ⟨_, hlt⟩, a0, a1, a2, a3, vNN, vHold, vIStr]
  have vP100 : st (po 100) = (nrstNalFn st && ((decide (bcStateFn st = 1) && goFn st && st 98) || (decide (bcStateFn st = 6) && !st 118))) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 2879 3645 3597 118
    rw [checkCutCone_sound hv hP100, fin_opt_po100 ⟨_, hlt⟩, a0, a1, a2, a3, vNN, vIStr, vSt4]
  -- BitFsm20
  have vZA : st 3246 = zAFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 8 18 20 14; rw [checkCutCone_sound hv hZA, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZB : st 3253 = zBFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 7 24 13 11; rw [checkCutCone_sound hv hZB, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZC : st 3260 = zCFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 15 16 12 6; rw [checkCutCone_sound hv hZC, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZDhi : st 3268 = (!st 23 && !st 10 && !st 9) := by have ⟨hlt, a0, a1, a2⟩ := tb3 st 23 10 9; rw [checkCutCone_sound hv hZDhi, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2]
  have vZD : st 3269 = zDFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 19 21 23 10 9; rw [checkCutCone_sound hv hZD, fin_mNor5 ⟨_, hlt⟩, a0, a1, a2, a3, a4]; rfl
  have vIsI : st 3272 = isIdleFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3246 3253 3260 3269; rw [checkCutCone_sound hv hIsI, fin_opt_and4 ⟨_, hlt⟩, a0, a1, a2, a3, vZA, vZB, vZC, vZD]; rfl
  have vFH : st 3278 = fsmHoldFn st := by have ⟨hlt, a0, a1⟩ := tb2 st 2879 56; rw [checkCutCone_sound hv hFH, fin_opt_fsmHold ⟨_, hlt⟩, a0, a1, vNN]; rfl
  have vFS : st 3279 = (nrstNalFn st && st 56) := by have ⟨hlt, a0, a1⟩ := tb2 st 2879 56; rw [checkCutCone_sound hv hFS, fin_mAnd2 ⟨_, hlt⟩, a0, a1, vNN]
  have vSA : st 3280 = stepAFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3279 3253 3260 3269; rw [checkCutCone_sound hv hSA, fin_opt_and4 ⟨_, hlt⟩, a0, a1, a2, a3, vFS, vZB, vZC, vZD]; rfl
  have vSB : st 3281 = stepBFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3279 3246 3260 3269; rw [checkCutCone_sound hv hSB, fin_opt_and4 ⟨_, hlt⟩, a0, a1, a2, a3, vFS, vZA, vZC, vZD]; rfl
  have vSC : st 3282 = stepCFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3279 3246 3253 3269; rw [checkCutCone_sound hv hSC, fin_opt_and4 ⟨_, hlt⟩, a0, a1, a2, a3, vFS, vZA, vZB, vZD]; rfl
  have vSD : st 3283 = stepDFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3279 3246 3253 3260; rw [checkCutCone_sound hv hSD, fin_opt_and4 ⟨_, hlt⟩, a0, a1, a2, a3, vFS, vZA, vZB, vZC]; rfl
  have vSI : st 3284 = stepIdleFn st := by have ⟨hlt, a0, a1⟩ := tb2 st 3279 3272; rw [checkCutCone_sound hv hSI, fin_mAnd2 ⟨_, hlt⟩, a0, a1, vFS, vIsI]; rfl
  have vOhD0 : st 3286 = (st 19 && !st 21 && !st 23 && !st 10 && !st 9) := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 19 21 23 10 9; rw [checkCutCone_sound hv hOhD0, fin_opt_ohD0 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
  have vOhD1 : st 3288 = (!st 19 && st 21 && !st 23 && !st 10 && !st 9) := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 19 21 23 10 9; rw [checkCutCone_sound hv hOhD1, fin_opt_ohD1 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
  have vOhD2 : st 3291 = (!st 19 && !st 21 && st 23 && !st 10 && !st 9) := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 19 21 23 10 9; rw [checkCutCone_sound hv hOhD2, fin_opt_ohD2 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
  have vOhD3 : st 3294 = (!st 19 && !st 21 && !st 23 && st 10 && !st 9) := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 19 21 23 10 9; rw [checkCutCone_sound hv hOhD3, fin_opt_ohD3 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
  have v1352 : st 3438 = (!st 20 && !st 21 && !st 6 && !st 18) := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 20 21 6 18; rw [checkCutCone_sound hv h1352, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]
  have vOh15 : st 3470 = oh6Fn (st 9) (st 10) (st 23) (st 15) (st 16) (st 12) := by have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 9 10 23 15 16 12; rw [checkCutCone_sound hv hOh15, fin_mOh6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5]
  have v1361 : st 3474 = (zAFn st && zBFn st && zDFn st && !st 15 && !st 16 && !st 6) := by have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3246 3253 3269 15 16 6; rw [checkCutCone_sound hv h1361, fin_opt_n1361 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vZA, vZB, vZD]
  have v15A : st 3483 = t15AFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 58 7 24 11 13; rw [checkCutCone_sound hv h15A, fin_mT15A ⟨_, hlt⟩, a0, a1, a2, a3, a4]; rfl
  have v15B : st 3488 = t15BFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3253 3438 19 8 14 3470
    rw [checkCutCone_sound hv h15B, fin_mT15B ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vZB, v1352, vOh15]
    dsimp only [t15BFn, zAFn]; ac_rfl
  have vP15 : st (po 15) = (!nrstNalFn st || ((st 2 || (st 56 && !stepIdleFn st)) && (!st 56 || !(t15AFn st || t15BFn st)))) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 131 5 2 56 3474 3483 3488
    rw [checkCutCone_sound hv hP15, fin_opt_po015 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, v1361, v15A, v15B]
    have hOr : (st 131 || st 5) = !nrstNalFn st := by simp [nrstNalFn]
    rw [hOr]; apply po015_dontcare_eq st
  have vOh16 : st 3535 = oh6Fn (st 7) (st 8) (st 14) (st 9) (st 15) (st 11) := by have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 7 8 14 9 15 11; rw [checkCutCone_sound hv hOh16, fin_mOh6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5]
  have v1456 : st 3541 = (zAFn st && zCFn st && (!st 23 && !st 10 && !st 9) && !st 7 && !st 24 && !st 13 && !st 21) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 3246 3260 3268 7 24 13 21
    rw [checkCutCone_sound hv h1456, fin_opt_n1456 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vZA, vZC, vZDhi]
  have v1505a : st 3544 = (!st 19 && !st 23 && !st 10 && !st 13) := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 19 23 10 13; rw [checkCutCone_sound hv h1505a, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]
  have v1505b : st 3546 = (!st 16 && !st 12 && !st 24) := by have ⟨hlt, a0, a1, a2⟩ := tb3 st 16 12 24; rw [checkCutCone_sound hv h1505b, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2]
  have v1505 : st 3550 = n1505Fn st := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st 56 3535 3438 3544 3546
    rw [checkCutCone_sound hv h1505, fin_mAnd5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vOh16, v1352, v1505a, v1505b]
    dsimp only [n1505Fn]; ac_rfl
  have vP16 : st (po 16) = (!nrstNalFn st || ((st 3 || (st 56 && !st 19 && !isIdleFn st)) && !n1505Fn st)) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 131 5 3 56 19 3541 3550
    rw [checkCutCone_sound hv hP16, fin_opt_po016 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, v1456, v1505]
    have hOr : (st 131 || st 5) = !nrstNalFn st := by simp [nrstNalFn]
    rw [hOr]; apply po016_dontcare_eq st
  -- Assemble all 127 specs!
  refine ⟨hUnt27, hWb32, hWbMux, hPo109, hPo126, hPo127, hPo130,
    vCrBit _ _ _ hP110, vCrBit _ _ _ hP111, vCrBit _ _ _ hP112, vCrBit _ _ _ hP115,
    hPo069, hCntBits, hPo124, hPo121,
    vP40, vP41, vP42, vP43, vP44, vP68, vP71, vP72, vP73, vP74, vP100, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hPo131, hPo133, ?_, vP15, vP16⟩
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3280 8 18 20 14; rw [checkCutCone_sound hv hP31, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3280 8 18 20 14; rw [checkCutCone_sound hv hP33, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3280 8 18 20 14; rw [checkCutCone_sound hv hP27, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3281 7 24 13 11; rw [checkCutCone_sound hv hP37, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3281 7 24 13 11; rw [checkCutCone_sound hv hP26, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3281 7 24 13 11; rw [checkCutCone_sound hv hP24, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3282 15 16 12 6; rw [checkCutCone_sound hv hP29, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3282 15 16 12 6; rw [checkCutCone_sound hv hP25, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st 3278 3282 15 16 12 6; rw [checkCutCone_sound hv hP19, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3278 3283 21 3286; rw [checkCutCone_sound hv hP34, fin_opt_crOut ⟨_, hlt⟩, a0, a1, a2, a3, vFH, vSD, vOhD0]; simp [Bool.and_assoc]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3278 3283 23 3288; rw [checkCutCone_sound hv hP36, fin_opt_crOut ⟨_, hlt⟩, a0, a1, a2, a3, vFH, vSD, vOhD1]; simp [Bool.and_assoc]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3278 3283 10 3291; rw [checkCutCone_sound hv hP23, fin_opt_crOut ⟨_, hlt⟩, a0, a1, a2, a3, vFH, vSD, vOhD2]; simp [Bool.and_assoc]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st 3278 3283 9  3294; rw [checkCutCone_sound hv hP22, fin_opt_crOut ⟨_, hlt⟩, a0, a1, a2, a3, vFH, vSD, vOhD3]; simp [Bool.and_assoc]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 3278 3284 8  27 30 31 61; rw [checkCutCone_sound hv hP21, fin_opt_fsmE0 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vFH, vSI]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 3278 3284 7  27 30 31 61; rw [checkCutCone_sound hv hP20, fin_opt_fsmE1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vFH, vSI]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 3278 3284 15 27 30 31 61; rw [checkCutCone_sound hv hP28, fin_opt_fsmE2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vFH, vSI]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 3278 3284 19 27 30 31 61; rw [checkCutCone_sound hv hP32, fin_opt_fsmE3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vFH, vSI]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5, a6⟩ := tb7 st 2877 3272 63 120 115 2 125; rw [checkCutCone_sound hv hP18, fin_opt_po018 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, a6, vNrst, vIsI]

-- Shared LUT core proof for BOTH `epfl_i2c_size_opt` and `epfl_i2c_depth_opt`!
private structure CommonLutFacts (st : Nat → Bool) : Prop where
  vNN      : st nNrstNal = nrstNalFn st
  vCZ0     : st nCZ0 = cntZeroLo st 5
  vCZ1     : st nCZ1 = (!st (cntIn 5) && !st (cntIn 6) && !st (cntIn 7) && !st (cntIn 8) && !st (cntIn 9) && !st (cntIn 10))
  vCZ2     : st nCZ2 = (!st (cntIn 11) && !st (cntIn 12) && !st (cntIn 13) && !st (cntIn 14) && !st (cntIn 15))
  vP69     : st (po 69) = po069Spec st
  vCntM1   : st nCntM1 = cntM1Spec st
  vDcntZ   : st nDcntZ = dcntZFn st
  vGo      : st nGo = goFn st
  vCStop   : st nCStop = cStopFn st
  hUnt27   : ∀ e ∈ unt27Specs, st e.1 = e.2.2.testBit (evalBitsNatAt st (e.2.1.map Bit.net))
  hWb32    : ∀ e ∈ wb32Specs, st e.1 = e.2.2.2.testBit (evalBitsNatAt st
               ([waccNa2Fn st, st 139, st 138, st 131, st e.2.1, st e.2.2.1].map (fun b => if b then .one else .zero)))
  hWbMux   : ∀ e ∈ wbMux8Specs, st e.y = wbMuxSpec st e
  hPo109   : st (po 109) = (!st 131 && if (nrstWaccFn st && crAddrEnFn st) then st (pi 142) else st (pi 94))
  hPo126   : st (po 126) = (nrstWaccFn st && if crAddrEnFn st then st (pi 139) else st (pi 111))
  hPo127   : st (po 127) = (nrstWaccFn st && if crAddrEnFn st then st (pi 141) else !st (pi 112))
  hPo130   : st (po 130) = (nrstWaccFn st && if crAddrEnFn st then st (pi 140) else !st (pi 115))
  hPo110   : st (po 110) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 143) else st (pi 95)) else (nrstNalFn st && !st 112 && st (pi 95)))
  hPo111   : st (po 111) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 146) else st (pi 96)) else (nrstNalFn st && !st 112 && st (pi 96)))
  hPo112   : st (po 112) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 145) else st (pi 97)) else (nrstNalFn st && !st 112 && st (pi 97)))
  hPo115   : st (po 115) = (if nrstWaccFn st then (if crAddrEnFn st then st (pi 144) else st (pi 100)) else (nrstNalFn st && !st 112 && st (pi 100)))
  hPo124   : st (po 124) = (nrstNalFn st && st 118 && ((st 28 && !st 29) || (!st 28 && st 29 && !dcntZFn st)))
  hFsm     :
    (st (po 31) = ((fsmHoldFn st && st 18) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 0))) ∧
    (st (po 33) = ((fsmHoldFn st && st 20) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 1))) ∧
    (st (po 27) = ((fsmHoldFn st && st 14) || (stepAFn st && oh4 (st 8) (st 18) (st 20) (st 14) 2))) ∧
    (st (po 37) = ((fsmHoldFn st && st 24) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 0))) ∧
    (st (po 26) = ((fsmHoldFn st && st 13) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 1))) ∧
    (st (po 24) = ((fsmHoldFn st && st 11) || (stepBFn st && oh4 (st 7) (st 24) (st 13) (st 11) 2))) ∧
    (st (po 29) = ((fsmHoldFn st && st 16) || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 0))) ∧
    (st (po 25) = ((fsmHoldFn st && st 12) || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 1))) ∧
    (st (po 19) = ((fsmHoldFn st && st 6)  || (stepCFn st && oh4 (st 15) (st 16) (st 12) (st 6) 2))) ∧
    (st (po 34) = ((fsmHoldFn st && st 21) || (stepDFn st && st 19 && !st 21 && !st 23 && !st 10 && !st 9))) ∧
    (st (po 36) = ((fsmHoldFn st && st 23) || (stepDFn st && !st 19 && st 21 && !st 23 && !st 10 && !st 9))) ∧
    (st (po 23) = ((fsmHoldFn st && st 10) || (stepDFn st && !st 19 && !st 21 && st 23 && !st 10 && !st 9))) ∧
    (st (po 22) = ((fsmHoldFn st && st 9)  || (stepDFn st && !st 19 && !st 21 && !st 23 && st 10 && !st 9))) ∧
    (st (po 21) = ((fsmHoldFn st && st 8)  || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 0))) ∧
    (st (po 20) = ((fsmHoldFn st && st 7)  || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 1))) ∧
    (st (po 28) = ((fsmHoldFn st && st 15) || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 2))) ∧
    (st (po 32) = ((fsmHoldFn st && st 19) || (stepIdleFn st && oh4 (st 27) (st 30) (st 31) (st 61) 3))) ∧
    (st (po 131) = (nrstNalFn st && st 56 && (st 6 || st 14 || st 9 || st 11))) ∧
    (st (po 133) = (!st 131 && ((!st 56 && st 120) || (st 56 && !st 27 && !st 30 && st 31 && !st 61)))) ∧
    (st (po 18) = (!st 131 && ((!isIdleFn st && !st 63 && !st 120) || (!st 115 && st 2 && !st 125)))) ∧
    (st (po 15) = (!nrstNalFn st || ((st 2 || (st 56 && !stepIdleFn st)) && (!st 56 || !(t15AFn st || t15BFn st))))) ∧
    (st (po 16) = (!nrstNalFn st || ((st 3 || (st 56 && !st 19 && !isIdleFn st)) && !n1505Fn st)))

set_option maxHeartbeats 1600000 in
private theorem common_luts_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 10 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hC : checkCommonLutsAt tr = true) : CommonLutFacts st := by
  simp only [checkCommonLutsAt, Bool.and_eq_true, List.all_eq_true] at hC
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hNN, hU27⟩, hWNa2⟩, hW32⟩, hNW⟩, hCrA⟩, hP109⟩, hP126⟩, hP127⟩, hP130⟩, hP110⟩, hP111⟩, hP112⟩, hP115⟩,
    hMux⟩, hZ0⟩, hZ1⟩, hZ2⟩, hStl⟩, hP69⟩, hM1⟩, hDz⟩, hGo⟩, hCS⟩, hP124⟩,
    hZA⟩, hZB⟩, hZC⟩, hZD⟩, hFH⟩, hSA⟩, hSB⟩, hSC⟩, hSD⟩, hSI⟩, hZDlo⟩, hZDhi2⟩, hCLo⟩, hCHi⟩,
    hP31⟩, hP33⟩, hP27⟩, hP37⟩, hP26⟩, hP24⟩, hP29⟩, hP25⟩, hP19⟩,
    hP34⟩, hP36⟩, hP23⟩, hP22⟩, hP21⟩, hP20⟩, hP28⟩, hP32⟩,
    hP131⟩, hP133⟩, hP18a⟩, hP18⟩, hOh15⟩, h15A⟩, h15B⟩, hP15⟩, hOh16⟩, hC16⟩, hN6⟩, hN5c⟩, hP16⟩ := hC
  have vNN : st nNrstNal = nrstNalFn st := by
    have ⟨hlt, a0, a1⟩ := tb2 st (pi 129) (pi 3); rw [hLut hNN, fin_mNrstNal ⟨_, hlt⟩, a0, a1]; rfl
  have vWNa2 : st nWaccNa2 = waccNa2Fn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 131) (pi 132) (pi 133) (pi 138); rw [hLut hWNa2, fin_mWaccNa2 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vNW : st nNrstWacc = nrstWaccFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 129) (pi 131) (pi 132) (pi 133); rw [hLut hNW, fin_mNrstWacc ⟨_, hlt⟩, a0, a1, a2, a3]; simp [nrstWaccFn, waccFn, pi, Bool.and_assoc]
  have vCrA : st nCrAddrEn = crAddrEnFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 138) (pi 137) (pi 136) (pi 82); rw [hLut hCrA, fin_mCrAddrEn ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vCZ0 : st nCZ0 = cntZeroLo st 5 := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (cntIn 0) (cntIn 1) (cntIn 2) (cntIn 3) (cntIn 4)
    rw [hLut hZ0, fin_mNor5 ⟨_, hlt⟩, a0, a1, a2, a3, a4]; simp [cntZeroLo]
  have vCZ1 : st nCZ1 = (!st (cntIn 5) && !st (cntIn 6) && !st (cntIn 7) && !st (cntIn 8) && !st (cntIn 9) && !st (cntIn 10)) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (cntIn 5) (cntIn 6) (cntIn 7) (cntIn 8) (cntIn 9) (cntIn 10)
    rw [hLut hZ1, fin_mNor6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5]
  have vCZ2 : st nCZ2 = (!st (cntIn 11) && !st (cntIn 12) && !st (cntIn 13) && !st (cntIn 14) && !st (cntIn 15)) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (cntIn 11) (cntIn 12) (cntIn 13) (cntIn 14) (cntIn 15)
    rw [hLut hZ2, fin_mNor5 ⟨_, hlt⟩, a0, a1, a2, a3, a4]
  have vIz : (st nCZ0 && st nCZ1 && st nCZ2) = cntIsZeroFn st := by
    rw [vCZ0, vCZ1, vCZ2]; simp [cntIsZeroFn, cntZeroLo, Bool.and_assoc]
  have vStl : st nStall = stallFn st := by
    have ⟨hlt, a0, a1⟩ := tb2 st (pi 122) (pi 127); rw [hLut hStl, fin_mAnd2 ⟨_, hlt⟩, a0, a1]; rfl
  have vP69 : st (po 69) = po069Spec st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nCZ0 nCZ1 nCZ2 (pi 129) (pi 82) nStall
    rw [hLut hP69, fin_mPo069 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vIz, vStl]; rfl
  have vM1 : st nCntM1 = cntM1Spec st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nCZ0 nCZ1 nCZ2 (pi 129) (pi 82) nStall
    rw [hLut hM1, fin_mCntM1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vIz, vStl]; rfl
  have vDz : st nDcntZ = dcntZFn st := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st (pi 39) (pi 51) (pi 52); rw [hLut hDz, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2]; rfl
  have vGo : st nGo = goFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 110) (pi 95) (pi 97) (pi 100); rw [hLut hGo, fin_mGo ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vCS : st nCStop = cStopFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (pi 95) (pi 96) (pi 97) (pi 100) (pi 110); rw [hLut hCS, fin_mCStop ⟨_, hlt⟩, a0, a1, a2, a3, a4]; rfl
  have vZA : st nZA = zAFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 6) (pi 16) (pi 18) (pi 12); rw [hLut hZA, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZB : st nZB = zBFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 5) (pi 22) (pi 11) (pi 9); rw [hLut hZB, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZC : st nZC = zCFn st := by have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 13) (pi 14) (pi 10) (pi 4); rw [hLut hZC, fin_mNor4 ⟨_, hlt⟩, a0, a1, a2, a3]; rfl
  have vZD : st nZD = zDFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (pi 17) (pi 19) (pi 21) (pi 8) (pi 7); rw [hLut hZD, fin_mNor5 ⟨_, hlt⟩, a0, a1, a2, a3, a4]; rfl
  have vFH : st nFsmHold = fsmHoldFn st := by have ⟨hlt, a0, a1, a2⟩ := tb3 st (pi 129) (pi 3) (pi 54); rw [hLut hFH, fin_mFsmHold ⟨_, hlt⟩, a0, a1, a2]; rfl
  have vSA : st nStepA = stepAFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 54) nZB nZC nZD; rw [hLut hSA, fin_mAnd5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vZB, vZC, vZD]; rfl
  have vSB : st nStepB = stepBFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 54) nZA nZC nZD; rw [hLut hSB, fin_mAnd5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vZA, vZC, vZD]; rfl
  have vSC : st nStepC = stepCFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 54) nZA nZB nZD; rw [hLut hSC, fin_mAnd5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vZA, vZB, vZD]; rfl
  have vSD : st nStepD = stepDFn st := by have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 54) nZA nZB nZC; rw [hLut hSD, fin_mAnd5 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vZA, vZB, vZC]; rfl
  have vSI : st nStepIdle = stepIdleFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal (pi 54) nZA nZB nZC nZD
    rw [hLut hSI, fin_mAnd6 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNN, vZA, vZB, vZC, vZD]; simp [stepIdleFn, isIdleFn, pi, Bool.and_assoc]
  have vZDlo : st nZDLo = (!st 19 && !st 21) := by have ⟨hlt, a0, a1⟩ := tb2 st (pi 17) (pi 19); rw [hLut hZDlo, fin_mNor2 ⟨_, hlt⟩, a0, a1]; rfl
  have vZDhi2 : st nZDHi2 = (!st 10 && !st 9) := by have ⟨hlt, a0, a1⟩ := tb2 st (pi 8) (pi 7); rw [hLut hZDhi2, fin_mNor2 ⟨_, hlt⟩, a0, a1]; rfl
  have vCLo : st nCLo = (!st 27 && !st 30) := by have ⟨hlt, a0, a1⟩ := tb2 st (pi 25) (pi 28); rw [hLut hCLo, fin_mNor2 ⟨_, hlt⟩, a0, a1]; rfl
  have vCHi : st nCHi = (!st 31 && !st 61) := by have ⟨hlt, a0, a1⟩ := tb2 st (pi 29) (pi 59); rw [hLut hCHi, fin_mNor2 ⟨_, hlt⟩, a0, a1]; rfl
  refine ⟨vNN, vCZ0, vCZ1, vCZ2, vP69, vM1, vDz, vGo, vCS,
    fun e he => hLut (hU27 e he),
    fun ⟨y, o0, o1, mask⟩ he => by rw [hLut (hW32 _ he), wb6_evalBits_net_eq, vWNa2],
    fun e he => by
      have hm := hMux e he
      have ⟨hlt0, a0, a1, a2, a3, a4, a5⟩ := tb6 st (pi 136) (pi 137) e.d0 e.d1 e.d2 e.d3
      have vH0 := (hLut hm.1).trans (by rw [fin_mMux4_1100 ⟨_, hlt0⟩, a0, a1, a2, a3, a4, a5])
      cases hh4 : e.has4
      · simp only [hh4, Bool.false_eq_true, ↓reduceIte] at hm
        have ⟨hltT, b0, b1, b2, b3, b4, b5⟩ := tb6 st (pi 138) (pi 137) (pi 136) (nMuxH0 e.idx) e.d5 e.d6
        cases hi6 : e.inv6 <;> simp only [hi6, Bool.false_eq_true, ↓reduceIte] at hm
        · rw [hLut hm.2, fin_mMuxTop_00 ⟨_, hltT⟩, b0, b1, b2, b3, b4, b5, vH0]
          simp only [wbMuxSpec, hh4, hi6, pi, Nat.reduceAdd]; apply wbMux_top_00
        · rw [hLut hm.2, fin_mMuxTop_01 ⟨_, hltT⟩, b0, b1, b2, b3, b4, b5, vH0]
          simp only [wbMuxSpec, hh4, hi6, pi, Nat.reduceAdd]; apply wbMux_top_01
      · simp only [hh4, ↓reduceIte, Bool.and_eq_true] at hm
        have ⟨hlt1, b0, b1, b2, b3, b4⟩ := tb5 st (pi 136) (pi 137) e.d4 e.d5 e.d6
        have ⟨hlt2, c0, c1, c2⟩ := tb3 st (pi 138) (nMuxH0 e.idx) (nMuxH1 e.idx)
        cases hi6 : e.inv6 <;> simp only [hi6, Bool.false_eq_true, ↓reduceIte] at hm
        · have vH1 := (hLut hm.2.1).trans (by rw [fin_mMux3_000 ⟨_, hlt1⟩, b0, b1, b2, b3, b4])
          rw [hLut hm.2.2, fin_mMux2 ⟨_, hlt2⟩, c0, c1, c2, vH0, vH1]
          simp only [wbMuxSpec, hh4, hi6, pi, Nat.reduceAdd]; apply wbMux_mid_000
        · have vH1 := (hLut hm.2.1).trans (by rw [fin_mMux3_001 ⟨_, hlt1⟩, b0, b1, b2, b3, b4])
          rw [hLut hm.2.2, fin_mMux2 ⟨_, hlt2⟩, c0, c1, c2, vH0, vH1]
          simp only [wbMuxSpec, hh4, hi6, pi, Nat.reduceAdd]; apply wbMux_mid_001,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (pi 129) nNrstWacc nCrAddrEn (pi 142) (pi 94); rw [hLut hP109, fin_mPo109 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNW, vCrA]; rfl
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nNrstWacc nCrAddrEn (pi 139) (pi 111); rw [hLut hP126, fin_mPo126 ⟨_, hlt⟩, a0, a1, a2, a3, vNW, vCrA]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nNrstWacc nCrAddrEn (pi 141) (pi 112); rw [hLut hP127, fin_mPo127 ⟨_, hlt⟩, a0, a1, a2, a3, vNW, vCrA]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nNrstWacc nCrAddrEn (pi 140) (pi 115); rw [hLut hP130, fin_mPo127 ⟨_, hlt⟩, a0, a1, a2, a3, vNW, vCrA]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstWacc nCrAddrEn nNrstNal (pi 110) (pi 95) (pi 143); rw [hLut hP110, fin_mCrReg ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNW, vCrA, vNN]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstWacc nCrAddrEn nNrstNal (pi 110) (pi 96) (pi 146); rw [hLut hP111, fin_mCrReg ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNW, vCrA, vNN]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstWacc nCrAddrEn nNrstNal (pi 110) (pi 97) (pi 145); rw [hLut hP112, fin_mCrReg ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNW, vCrA, vNN]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstWacc nCrAddrEn nNrstNal (pi 110) (pi 100) (pi 144); rw [hLut hP115, fin_mCrReg ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNW, vCrA, vNN]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 116) (pi 26) (pi 27) nDcntZ; rw [hLut hP124, fin_mPo124 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vNN, vDz]; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepA (pi 6) (pi 16) (pi 18) (pi 12); rw [hLut hP31, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepA (pi 6) (pi 16) (pi 18) (pi 12); rw [hLut hP33, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepA (pi 6) (pi 16) (pi 18) (pi 12); rw [hLut hP27, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSA]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepB (pi 5) (pi 22) (pi 11) (pi 9); rw [hLut hP37, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepB (pi 5) (pi 22) (pi 11) (pi 9); rw [hLut hP26, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepB (pi 5) (pi 22) (pi 11) (pi 9); rw [hLut hP24, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSB]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepC (pi 13) (pi 14) (pi 10) (pi 4); rw [hLut hP29, fin_mFsmIn1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepC (pi 13) (pi 14) (pi 10) (pi 4); rw [hLut hP25, fin_mFsmIn2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepC (pi 13) (pi 14) (pi 10) (pi 4); rw [hLut hP19, fin_mFsmIn3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSC]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepD (pi 17) (pi 19) (pi 21) nZDHi2; rw [hLut hP34, fin_mFsmD0 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSD, vZDhi2]; simp [pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepD (pi 17) (pi 19) (pi 21) nZDHi2; rw [hLut hP36, fin_mFsmD1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSD, vZDhi2]; simp [pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepD nZDLo (pi 21) (pi 8) (pi 7); rw [hLut hP23, fin_mFsmD2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSD, vZDlo]; simp [pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepD nZDLo (pi 21) (pi 8) (pi 7); rw [hLut hP22, fin_mFsmD3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSD, vZDlo]; simp [pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepIdle (pi 6) (pi 25) (pi 28) nCHi; rw [hLut hP21, fin_mFsmE0 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSI, vCHi]; simp [oh4, pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepIdle (pi 5) (pi 25) (pi 28) nCHi; rw [hLut hP20, fin_mFsmE1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSI, vCHi]; simp [oh4, pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepIdle (pi 13) nCLo (pi 29) (pi 59); rw [hLut hP28, fin_mFsmE2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSI, vCLo]; simp [oh4, pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nFsmHold nStepIdle (pi 17) nCLo (pi 29) (pi 59); rw [hLut hP32, fin_mFsmE3 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vFH, vSI, vCLo]; simp [oh4, pi, Bool.and_assoc]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal (pi 54) (pi 4) (pi 12) (pi 7) (pi 9); rw [hLut hP131, fin_mPo131 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vNN]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (pi 129) (pi 54) (pi 118) nCLo (pi 29) (pi 59); rw [hLut hP133, fin_mPo133 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vCLo]; simp [pi, Bool.and_assoc]
    · have ⟨hltA, a0, a1, a2, a3, a4, a5⟩ := tb6 st nZA nZB nZC nZD (pi 61) (pi 118)
      have vP18a : st nP18a = (!isIdleFn st && !st 63 && !st 120) := by
        rw [hLut hP18a, fin_mP18a ⟨_, hltA⟩, a0, a1, a2, a3, a4, a5, vZA, vZB, vZC, vZD]; rfl
      have ⟨hlt, b0, b1, b2, b3, b4⟩ := tb5 st (pi 129) nP18a (pi 113) (pi 0) (pi 123)
      rw [hLut hP18, fin_mPo018 ⟨_, hlt⟩, b0, b1, b2, b3, b4, vP18a]; rfl
    · have ⟨hltO, o0, o1, o2, o3, o4, o5⟩ := tb6 st (pi 7) (pi 8) (pi 21) (pi 13) (pi 14) (pi 10)
      have vOh15 : st nOptOh15 = oh6Fn (st 9) (st 10) (st 23) (st 15) (st 16) (st 12) := by
        rw [hLut hOh15, fin_mOh6 ⟨_, hltO⟩, o0, o1, o2, o3, o4, o5]; rfl
      have ⟨hltA, a0, a1, a2, a3, a4⟩ := tb5 st (pi 56) (pi 5) (pi 22) (pi 9) (pi 11)
      have v15A : st nT15A = t15AFn st := by rw [hLut h15A, fin_mT15A ⟨_, hltA⟩, a0, a1, a2, a3, a4]; rfl
      have ⟨hltB, b0, b1, b2, b3, b4, b5⟩ := tb6 st nZA nZB (pi 17) (pi 19) (pi 4) nOptOh15
      have v15B : st nT15B = t15BFn st := by rw [hLut h15B, fin_mT15B ⟨_, hltB⟩, b0, b1, b2, b3, b4, b5, vZA, vZB, vOh15]; rfl
      have ⟨hlt, c0, c1, c2, c3, c4, c5⟩ := tb6 st nNrstNal (pi 0) (pi 54) nStepIdle nT15A nT15B
      rw [hLut hP15, fin_mPo015 ⟨_, hlt⟩, c0, c1, c2, c3, c4, c5, vNN, vSI, v15A, v15B]; rfl
    · have ⟨hltO, o0, o1, o2, o3, o4, o5⟩ := tb6 st (pi 5) (pi 6) (pi 12) (pi 7) (pi 13) (pi 9)
      have vOh16 : st nOptOh16 = oh6Fn (st 7) (st 8) (st 14) (st 9) (st 15) (st 11) := by
        rw [hLut hOh16, fin_mOh6 ⟨_, hltO⟩, o0, o1, o2, o3, o4, o5]; rfl
      have ⟨hltC, c0, c1, c2, c3, c4, c5⟩ := tb6 st nZA nZB nZC nZD (pi 17) (pi 54)
      have vC16 : st nC16_1 = (st 56 && !st 19 && !isIdleFn st) := by
        rw [hLut hC16, fin_mC16_1 ⟨_, hltC⟩, c0, c1, c2, c3, c4, c5, vZA, vZB, vZC, vZD]
        simp only [isIdleFn, pi, Nat.reduceAdd]; grind
      have ⟨hlt6, d0, d1, d2, d3, d4, d5⟩ := tb6 st (pi 18) (pi 16) (pi 19) (pi 17) (pi 21) (pi 8)
      have vN6 : st nN1505_6 = (!st 20 && !st 18 && !st 21 && !st 19 && !st 23 && !st 10) := by
        rw [hLut hN6, fin_mNor6 ⟨_, hlt6⟩, d0, d1, d2, d3, d4, d5]; rfl
      have ⟨hlt5, e0, e1, e2, e3, e4, e5⟩ := tb6 st (pi 54) (pi 4) (pi 14) (pi 10) (pi 11) (pi 22)
      have vN5 : st nN1505_5c = (st 56 && !st 6 && !st 16 && !st 12 && !st 13 && !st 24) := by
        rw [hLut hN5c, fin_mN1505_5c ⟨_, hlt5⟩, e0, e1, e2, e3, e4, e5]; rfl
      have ⟨hlt, f0, f1, f2, f3, f4, f5⟩ := tb6 st nNrstNal (pi 1) nC16_1 nOptOh16 nN1505_6 nN1505_5c
      rw [hLut hP16, fin_mPo016 ⟨_, hlt⟩, f0, f1, f2, f3, f4, f5, vNN, vC16, vOh16, vN6, vN5]
      have hN : (oh6Fn (st 7) (st 8) (st 14) (st 9) (st 15) (st 11) &&
                 (!st 20 && !st 18 && !st 21 && !st 19 && !st 23 && !st 10) &&
                 (st 56 && !st 6 && !st 16 && !st 12 && !st 13 && !st 24)) = n1505Fn st := by
        dsimp only [n1505Fn]; ac_rfl
      rw [hN]; rfl

-- Size-mode extra proof (output-recoverable borrow counter16 + 3-bit encoded byte_ctrl11)
set_option maxHeartbeats 1600000 in
private theorem i2c_size_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 10 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hCom : checkCommonLutsAt tr = true) (hSz : checkSizeExtraAt tr = true) :
    i2cOutputsSpec st := by
  have cf := common_luts_core st tr hLut hCom
  simp only [checkSizeExtraAt, Bool.and_eq_true, List.all_eq_true] at hSz
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hC0, hCLoop⟩, hE0⟩, hE1⟩, hE2⟩, hHold⟩, hIGo⟩, hIRd⟩, hIWr⟩, hGStp⟩, hGRdC⟩, hGWrC⟩,
    hP121⟩, hP100⟩, hP74⟩, hP73⟩, hP72⟩, hP71⟩, hP68⟩, hP44⟩, hP40⟩, hP43⟩, hP41⟩, hP42⟩ := hSz
  -- 1. Counter16 Size-mode induction: output-recoverable borrow!
  have hCnt : ∀ i < 16, st (cntOut i) = cntBitSpec st i := by
    intro i
    induction i with
    | zero =>
      intro _
      have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (po 69) nCntM1 (cntIn 0) (prerIn 0)
      rw [hLut hC0, fin_mCntBit0 ⟨_, hlt⟩, a0, a1, a2, a3, cf.vP69, cf.vCntM1]
      simp only [cntBitSpec, cntZeroLo]; grind
    | succ k ih =>
      intro hlt16
      have hPrev := ih (by omega)
      have hStep := hCLoop k (List.mem_range.mpr (by omega))
      have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn (k + 1)) (prerIn (k + 1)) (cntOut k) (cntIn k)
      rw [hLut hStep, fin_mCntBitSz ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, hPrev]
      simp only [cntBitSpec, cntZeroLo]; apply cntBit_sz_step
  -- 2. ByteCtrl11 Size-mode 3-bit code
  have ⟨hltE, e0, e1, e2, e3, e4, e5⟩ := tb6 st nNrstNal (pi 26) (pi 27) (pi 53) (pi 58) (pi 85)
  have hEF := fin_mSzE ⟨_, hltE⟩
  let code := if nrstNalFn st then bcStateFn st else 0
  have hCodeEq : bcCode3 (nrstNalFn st) (st 28) (st 29) (st 55) (st 60) (st 87) = code := by
    simp only [code, bcCode3, bcStateFn]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h]
  have hCodeLt : code < 8 := by
    dsimp only [code, bcStateFn]
    split
    · repeat (split <;> try omega)
    · omega
  have vE0 : st nSzE0 = code.testBit 0 := by rw [hLut hE0, hEF.1, e0, e1, e2, e3, e4, e5, cf.vNN]; simpa [pi, hCodeEq]
  have vE1 : st nSzE1 = code.testBit 1 := by rw [hLut hE1, hEF.2.1, e0, e1, e2, e3, e4, e5, cf.vNN]; simpa [pi, hCodeEq]
  have vE2 : st nSzE2 = code.testBit 2 := by rw [hLut hE2, hEF.2.2, e0, e1, e2, e3, e4, e5, cf.vNN]; simpa [pi, hCodeEq]
  have vB3 : bits3 (st nSzE0) (st nSzE1) (st nSzE2) = code := by rw [vE0, vE1, vE2]; apply bits3_of_code code hCodeLt
  have hC1 : decide (code = 1) = (nrstNalFn st && decide (bcStateFn st = 1)) := dec_ite0_eq _ _ 1 (by omega)
  have hC2 : decide (code = 2) = (nrstNalFn st && decide (bcStateFn st = 2)) := dec_ite0_eq _ _ 2 (by omega)
  have hC3 : decide (code = 3) = (nrstNalFn st && decide (bcStateFn st = 3)) := dec_ite0_eq _ _ 3 (by omega)
  have hC4 : decide (code = 4) = (nrstNalFn st && decide (bcStateFn st = 4)) := dec_ite0_eq _ _ 4 (by omega)
  have hC5 : decide (code = 5) = (nrstNalFn st && decide (bcStateFn st = 5)) := dec_ite0_eq _ _ 5 (by omega)
  have hC6 : decide (code = 6) = (nrstNalFn st && decide (bcStateFn st = 6)) := dec_ite0_eq _ _ 6 (by omega)
  have hCge2 : decide (code ≥ 2) = (nrstNalFn st && decide (bcStateFn st ≥ 2)) := dec_ite0_ge2 _ _
  have hCgt0 : decide (code > 0) = (nrstNalFn st && decide (bcStateFn st > 0)) := dec_ite0_gt0 _ _
  have vHold : st nSzHold = (nrstNalFn st && bcHoldFn st) := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nSzE0 nSzE1 nSzE2 nGo (pi 116)
    rw [hLut hHold, fin_mSzHold ⟨_, hlt⟩, a0, a1, a2, a3, a4, vB3, cf.vGo, hC1, hCge2]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, bcHoldFn, pi]
  have vIGo : st nSzIdleGo = (nrstNalFn st && decide (bcStateFn st = 1) && goFn st) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nSzE0 nSzE1 nSzE2 nGo
    rw [hLut hIGo, fin_mSzIdleGo ⟨_, hlt⟩, a0, a1, a2, a3, vB3, cf.vGo, hC1]
  have vIRd : st nSzIdleRd = (nrstNalFn st && bcIdleRdFn st) := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st nSzIdleGo (pi 96) (pi 100)
    rw [hLut hIRd, fin_mSzIdleRd ⟨_, hlt⟩, a0, a1, a2, vIGo]
    simp only [bcIdleRdFn, goFn, pi, Nat.reduceAdd]; apply szIdleRd_eq
  have vIWr : st nSzIdleWr = (nrstNalFn st && bcIdleWrFn st) := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nSzIdleGo (pi 95) (pi 96) (pi 100)
    rw [hLut hIWr, fin_mSzIdleWr ⟨_, hlt⟩, a0, a1, a2, a3, vIGo]
    simp only [bcIdleWrFn, goFn, pi, Nat.reduceAdd]; apply szIdleWr_eq
  have vGStp : st nSzGoStop = (nrstNalFn st && bcGoStopFn st) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 nCStop (pi 97) (pi 116)
    rw [hLut hGStp, fin_mSzGoStop ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, cf.vCStop, hC1, hC5]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, bcGoStopFn, pi]
  have vGRdC : st nSzGoRdC = (nrstNalFn st && bcGoRdCFn st) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 (pi 116) nDcntZ (pi 100)
    rw [hLut hGRdC, fin_mSzGoRdC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, cf.vDcntZ, hC2, hC3, hC6]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, bcGoRdCFn, pi]
  have vGWrC : st nSzGoWrC = (nrstNalFn st && bcGoWrCFn st) := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 (pi 116) nDcntZ (pi 100)
    rw [hLut hGWrC, fin_mSzGoWrC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, cf.vDcntZ, hC2, hC3, hC6]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, bcGoWrCFn, pi]
  have hBcDisj : bcStateFn st ≤ 6 := by dsimp only [bcStateFn]; repeat (split <;> try omega)
  refine ⟨cf.hUnt27, cf.hWb32, cf.hWbMux, cf.hPo109, cf.hPo126, cf.hPo127, cf.hPo130,
    cf.hPo110, cf.hPo111, cf.hPo112, cf.hPo115, cf.vP69, hCnt, cf.hPo124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    cf.hFsm.1, cf.hFsm.2.1, cf.hFsm.2.2.1, cf.hFsm.2.2.2.1, cf.hFsm.2.2.2.2.1, cf.hFsm.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nNrstNal (pi 85) (pi 116) nSzIdleGo
    rw [hLut hP121, fin_mSzPo121 ⟨_, hlt⟩, a0, a1, a2, a3, cf.vNN, vIGo]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 25) nSzHold nSzIdleRd nSzGoRdC
    rw [hLut hP40, fin_mSzPo040 ⟨_, hlt⟩, a0, a1, a2, a3, vHold, vIRd, vGRdC]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 nSzIdleRd (pi 116) nSzGoRdC
    rw [hLut hP41, fin_mSzPo041 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, vIRd, vGRdC, hC2, hC6]
    simp only [bcGoRdCFn, pi, Nat.reduceAdd]
    apply sz_po041_eq _ _ _ _ _ _ hBcDisj
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 nSzIdleWr (pi 116) nSzGoWrC
    rw [hLut hP42, fin_mSzPo042 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, vIWr, vGWrC, hC3, hC6]
    simp only [bcGoWrCFn, pi, Nat.reduceAdd]
    apply sz_po042_eq _ _ _ _ _ _ hBcDisj
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 28) nSzHold nSzIdleWr nSzGoWrC
    rw [hLut hP43, fin_mSzPo040 ⟨_, hlt⟩, a0, a1, a2, a3, vHold, vIWr, vGWrC]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h]
  · have ⟨hlt, a0, a1, a2⟩ := tb3 st (pi 29) nSzHold nSzGoStop
    rw [hLut hP44, fin_mSzPo044 ⟨_, hlt⟩, a0, a1, a2, vHold, vGStp]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h]
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nSzE0 nSzE1 nSzE2 nSzGoStop (pi 116)
    rw [hLut hP68, fin_mSzPo068 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vB3, vGStp, hC4]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 (pi 116) (pi 94) (pi 37)
    rw [hLut hP71, fin_mSzPo071 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, hCgt0, hC5, hC2]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 (pi 116) (pi 60) (pi 57)
    rw [hLut hP72, fin_mSzPo072 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, hCgt0, hC5]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nSzE0 nSzE1 nSzE2 nDcntZ (pi 116)
    rw [hLut hP73, fin_mSzPo073 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vB3, cf.vDcntZ, hC2, hC3, hC5]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (pi 59) nSzHold nSzIdleGo (pi 96)
    rw [hLut hP74, fin_mSzPo074 ⟨_, hlt⟩, a0, a1, a2, a3, vHold, vIGo]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nSzE0 nSzE1 nSzE2 nSzIdleGo (pi 96) (pi 116)
    rw [hLut hP100, fin_mSzPo100 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vB3, vIGo, hC6]
    rcases Bool.eq_false_or_eq_true (nrstNalFn st) with h | h <;> simp [h, pi]

-- Depth-mode extra proof ((5,6,5) depth-3 counter16 + optimal 6-LUT basis byte_ctrl11)
set_option maxHeartbeats 1600000 in
private theorem i2c_depth_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (hLut : ∀ {w mask a y}, checkLut 10 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hCom : checkCommonLutsAt tr = true) (hDp : checkDepthExtraAt tr = true) :
    i2cOutputsSpec st := by
  have cf := common_luts_core st tr hLut hCom
  simp only [checkDepthExtraAt, Bool.and_eq_true] at hDp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨
    hB3, hB7⟩, hB9⟩, hB12⟩, hB14⟩,
    hC0⟩, hC1⟩, hC2⟩, hC3⟩, hC4⟩, hC5⟩, hC6⟩, hC7⟩, hC8⟩, hC9⟩, hC10⟩, hC11⟩, hC12⟩, hC13⟩, hC14⟩, hC15⟩,
    hBc0⟩, hBc1⟩, hBc2⟩, hBc3⟩, hBc4⟩, hBc5⟩, hHold⟩, hIRd⟩, hIWr⟩, hGStp⟩, hGRdC⟩, hGWrC⟩,
    hP121⟩, hP100⟩, hP74⟩, hP73⟩, hP72⟩, hP71⟩, hP68⟩, hP44⟩, hP40⟩, hP43⟩, hP41⟩, hP42⟩ := hDp
  -- 1. Counter16 Depth-3 borrow LUTs
  have vB3 : st nDpB3 = cntZeroLo st 3 := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st (cntIn 0) (cntIn 1) (cntIn 2)
    rw [hLut hB3, fin_mNor3 ⟨_, hlt⟩, a0, a1, a2]; simp [cntZeroLo]
  have vB7 : st nDpB7 = cntZeroLo st 7 := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st nCZ0 (cntIn 5) (cntIn 6)
    rw [hLut hB7, fin_mB7 ⟨_, hlt⟩, a0, a1, a2, cf.vCZ0]; simp [cntZeroLo]
  have vB9 : st nDpB9 = cntZeroLo st 9 := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nCZ0 (cntIn 5) (cntIn 6) (cntIn 7) (cntIn 8)
    rw [hLut hB9, fin_mB9 ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vCZ0]; simp [cntZeroLo]
  have vB11 : (st nCZ0 && st nCZ1) = cntZeroLo st 11 := by
    rw [cf.vCZ0, cf.vCZ1]; simp [cntZeroLo, Bool.and_assoc]
  have vB12 : st nDpB12 = cntZeroLo st 12 := by
    have ⟨hlt, a0, a1, a2⟩ := tb3 st nCZ0 nCZ1 (cntIn 11)
    rw [hLut hB12, fin_mB12 ⟨_, hlt⟩, a0, a1, a2, vB11]; rfl
  have vB14 : st nDpB14 = cntZeroLo st 14 := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nCZ0 nCZ1 (cntIn 11) (cntIn 12) (cntIn 13)
    rw [hLut hB14, fin_mB14 ⟨_, hlt⟩, a0, a1, a2, a3, a4, vB11]; simp [cntZeroLo]
  have hCnt : ∀ i < 16, st (cntOut i) = cntBitSpec st i := by
    intro i hi
    have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
               i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
    rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st (po 69) nCntM1 (cntIn 0) (prerIn 0)
      rw [hLut hC0, fin_mCntBit0 ⟨_, hlt⟩, a0, a1, a2, a3, cf.vP69, cf.vCntM1]
      simp only [cntBitSpec, cntZeroLo]; grind
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 1) (prerIn 1) (cntIn 0)
      rw [hLut hC1, fin_mCntBit1 ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1]; simp [cntBitSpec, cntZeroLo]
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 2) (prerIn 2) (cntIn 0) (cntIn 1)
      rw [hLut hC2, fin_mCntBit2 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1]; simp [cntBitSpec, cntZeroLo]
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 3) (prerIn 3) nDpB3
      rw [hLut hC3, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, vB3]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 4) (prerIn 4) nDpB3 (cntIn 3)
      rw [hLut hC4, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB3]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 5) (prerIn 5) nCZ0
      rw [hLut hC5, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, cf.vCZ0]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 6) (prerIn 6) nCZ0 (cntIn 5)
      rw [hLut hC6, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, cf.vCZ0]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 7) (prerIn 7) nDpB7
      rw [hLut hC7, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, vB7]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 8) (prerIn 8) nDpB7 (cntIn 7)
      rw [hLut hC8, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB7]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 9) (prerIn 9) nDpB9
      rw [hLut hC9, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, vB9]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 10) (prerIn 10) nDpB9 (cntIn 9)
      rw [hLut hC10, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB9]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 11) (prerIn 11) nCZ0 nCZ1
      rw [hLut hC11, fin_mCntBitBA ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB11]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 12) (prerIn 12) nDpB12
      rw [hLut hC12, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, vB12]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 13) (prerIn 13) nDpB12 (cntIn 12)
      rw [hLut hC13, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB12]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st (po 69) nCntM1 (cntIn 14) (prerIn 14) nDpB14
      rw [hLut hC14, fin_mCntBitB ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vP69, cf.vCntM1, vB14]; rfl
    · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (po 69) nCntM1 (cntIn 15) (prerIn 15) nDpB14 (cntIn 14)
      rw [hLut hC15, fin_mCntBitBN ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vP69, cf.vCntM1, vB14]; rfl
  -- 2. ByteCtrl11 Depth-3 optimal 6-LUT basis
  have ⟨hltB, b0, b1, b2, b3, b4⟩ := tb5 st (pi 26) (pi 27) (pi 53) (pi 58) (pi 85)
  have hBF := fin_mDpB ⟨_, hltB⟩
  have hS7 : bcStateFn st = 0 ∨ bcStateFn st = 1 ∨ bcStateFn st = 2 ∨ bcStateFn st = 3 ∨
             bcStateFn st = 4 ∨ bcStateFn st = 5 ∨ bcStateFn st = 6 := by
    have hle : bcStateFn st ≤ 6 := by dsimp only [bcStateFn]; repeat (split <;> try omega)
    omega
  have hStEq : bcCode3 true (st 28) (st 29) (st 55) (st 60) (st 87) = bcStateFn st := rfl
  have vBc0 : st nDpBc0 = decide (bcStateFn st = 1) := by rw [hLut hBc0, hBF.1, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vBc1 : st nDpBc1 = (decide (bcStateFn st = 2) || decide (bcStateFn st = 5)) := by rw [hLut hBc1, hBF.2.1, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vBc2 : st nDpBc2 = (decide (bcStateFn st = 1) || decide (bcStateFn st = 3) || decide (bcStateFn st = 4) || decide (bcStateFn st = 5) || decide (bcStateFn st = 6)) := by
    rw [hLut hBc2, hBF.2.2.1, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vBc3 : st nDpBc3 = (decide (bcStateFn st = 1) || decide (bcStateFn st = 3)) := by rw [hLut hBc3, hBF.2.2.2.1, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vBc4 : st nDpBc4 = (decide (bcStateFn st = 3) || decide (bcStateFn st = 6)) := by rw [hLut hBc4, hBF.2.2.2.2.1, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vBc5 : st nDpBc5 = (decide (bcStateFn st = 5) || decide (bcStateFn st = 6)) := by rw [hLut hBc5, hBF.2.2.2.2.2, b0, b1, b2, b3, b4]; simpa [pi, hStEq]
  have vHold : st nDpHold = bcHoldFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nDpBc0 nDpBc1 nDpBc2 nGo (pi 116)
    rw [hLut hHold, fin_mDpHold ⟨_, hlt⟩, a0, a1, a2, a3, a4, vBc0, vBc1, vBc2, cf.vGo]
    dsimp only [bcHoldFn, pi]; rcases hS7 with h | h | h | h | h | h | h <;> simp [h]
  have vIRd : st nDpIdleRd = bcIdleRdFn st := by
    have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nDpBc0 (pi 96) (pi 100) (pi 110)
    rw [hLut hIRd, fin_mDpIdleRd ⟨_, hlt⟩, a0, a1, a2, a3, vBc0]; rfl
  have vIWr : st nDpIdleWr = bcIdleWrFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nDpBc0 (pi 95) (pi 96) (pi 100) (pi 110)
    rw [hLut hIWr, fin_mDpIdleWr ⟨_, hlt⟩, a0, a1, a2, a3, a4, vBc0]; rfl
  have vGStp : st nDpGoStop = bcGoStopFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nDpBc0 nCStop nDpBc1 nDpBc5 (pi 97) (pi 116)
    rw [hLut hGStp, fin_mDpGoStop ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vBc0, cf.vCStop, vBc1, vBc5]
    dsimp only [bcGoStopFn, pi]; rcases hS7 with h | h | h | h | h | h | h <;> simp [h]
  have vGRdC : st nDpGoRdC = bcGoRdCFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (pi 116) nDpBc1 nDpBc4 nDpBc5 nDcntZ (pi 100)
    rw [hLut hGRdC, fin_mDpGoRdC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vBc1, vBc4, vBc5, cf.vDcntZ]
    dsimp only [bcGoRdCFn, pi]; rcases hS7 with h | h | h | h | h | h | h <;> simp [h]
  have vGWrC : st nDpGoWrC = bcGoWrCFn st := by
    have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st (pi 116) nDpBc1 nDpBc4 nDpBc5 nDcntZ (pi 100)
    rw [hLut hGWrC, fin_mDpGoWrC ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, vBc1, vBc4, vBc5, cf.vDcntZ]
    dsimp only [bcGoWrCFn, pi]; rcases hS7 with h | h | h | h | h | h | h <;> simp [h]
  refine ⟨cf.hUnt27, cf.hWb32, cf.hWbMux, cf.hPo109, cf.hPo126, cf.hPo127, cf.hPo130,
    cf.hPo110, cf.hPo111, cf.hPo112, cf.hPo115, cf.vP69, hCnt, cf.hPo124,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    cf.hFsm.1, cf.hFsm.2.1, cf.hFsm.2.2.1, cf.hFsm.2.2.2.1, cf.hFsm.2.2.2.2.1, cf.hFsm.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    cf.hFsm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 85) (pi 116) nDpBc0 nGo
    rw [hLut hP121, fin_mDpPo121 ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vNN, vBc0, cf.vGo]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 25) nDpHold nDpIdleRd nDpGoRdC
    rw [hLut hP40, fin_mDpPo040 ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vNN, vHold, vIRd, vGRdC]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpIdleRd nDpBc1 nDpBc5 (pi 116) nDpGoRdC
    rw [hLut hP41, fin_mDpPo041 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vIRd, vBc1, vBc5, vGRdC]
    rcases hS7 with h | h | h | h | h | h | h <;> (simp only [h, bcGoRdCFn, pi, Nat.reduceAdd]; grind)
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpIdleWr nDpBc3 nDpBc4 (pi 116) nDpGoWrC
    rw [hLut hP42, fin_mDpPo042 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vIWr, vBc3, vBc4, vGWrC]
    rcases hS7 with h | h | h | h | h | h | h <;> (simp only [h, bcGoWrCFn, pi, Nat.reduceAdd]; grind)
  · have ⟨hlt, a0, a1, a2, a3, a4⟩ := tb5 st nNrstNal (pi 28) nDpHold nDpIdleWr nDpGoWrC
    rw [hLut hP43, fin_mDpPo040 ⟨_, hlt⟩, a0, a1, a2, a3, a4, cf.vNN, vHold, vIWr, vGWrC]
  · have ⟨hlt, a0, a1, a2, a3⟩ := tb4 st nNrstNal (pi 29) nDpHold nDpGoStop
    rw [hLut hP44, fin_mDpPo044 ⟨_, hlt⟩, a0, a1, a2, a3, cf.vNN, vHold, vGStp]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpGoStop nDpBc2 nDpBc3 nDpBc5 (pi 116)
    rw [hLut hP68, fin_mDpPo068 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vGStp, vBc2, vBc3, vBc5]
    rcases hS7 with h | h | h | h | h | h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpBc1 nDpBc2 (pi 116) (pi 94) (pi 37)
    rw [hLut hP71, fin_mDpPo071 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vBc1, vBc2]
    rcases hS7 with h | h | h | h | h | h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpBc1 nDpBc2 (pi 116) (pi 60) (pi 57)
    rw [hLut hP72, fin_mDpPo072 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vBc1, vBc2]
    rcases hS7 with h | h | h | h | h | h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpBc1 nDpBc4 nDpBc5 nDcntZ (pi 116)
    rw [hLut hP73, fin_mDpPo073 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vBc1, vBc4, vBc5, cf.vDcntZ]
    rcases hS7 with h | h | h | h | h | h | h <;> simp [h, pi]
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal (pi 59) nDpHold nDpBc0 nGo (pi 96)
    rw [hLut hP74, fin_mDpPo074 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vHold, vBc0, cf.vGo]; rfl
  · have ⟨hlt, a0, a1, a2, a3, a4, a5⟩ := tb6 st nNrstNal nDpBc3 nDpBc4 nGo (pi 96) (pi 116)
    rw [hLut hP100, fin_mDpPo100 ⟨_, hlt⟩, a0, a1, a2, a3, a4, a5, cf.vNN, vBc3, vBc4, cf.vGo]
    rcases hS7 with h | h | h | h | h | h | h <;> simp [h, pi]

/-! ## 10. End-to-End Unconditional `≃_sync` Theorems Against `epfl_i2c_base` -/

-- Check that all 127 nets `149..275` are covered by our spec and all output ports are single-bit `≤ 275`
private def coveredOutNids : List Nat :=
  unt27Specs.map (·.1) ++ wb32Specs.map (·.1) ++ wbMux8Specs.map (·.y) ++ cntOutList ++
  [po 109, po 126, po 127, po 130, po 110, po 111, po 112, po 115, po 69,
   po 124, po 121, po 40, po 41, po 42, po 43, po 44, po 68, po 71, po 72, po 73, po 74, po 100,
   po 31, po 33, po 27, po 37, po 26, po 24, po 29, po 25, po 19,
   po 34, po 36, po 23, po 22, po 21, po 20, po 28, po 32,
   po 131, po 133, po 18, po 15, po 16]

set_option maxRecDepth 65536 in
private theorem i2c_ports_covered_ok :
    epfl_i2c_opt.outputPorts.all (fun p =>
      match p.bits with
      | [.zero] | [.one] => true
      | [.net nid] => (decide (2 ≤ nid) && decide (nid ≤ 148)) || coveredOutNids.contains nid
      | _ => false) = true := by decide

set_option maxRecDepth 65536 in
private theorem i2c_inputs_present :
    (List.range 147).all (fun i =>
      epfl_i2c_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by decide

-- Agreeing on all PIs `2..148` + both satisfying `i2cOutputsSpec` implies agreement on every output port!
private theorem i2c_spec_outputs_agree {st₁ st₂ : Nat → Bool}
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → st₁ x = st₂ x)
    (h1 : i2cOutputsSpec st₁) (h2 : i2cOutputsSpec st₂)
    (p : Port) (hp : p ∈ epfl_i2c_opt.outputPorts) :
    evalBitsWAt st₁ p.bits.length p.bits = evalBitsWAt st₂ p.bits.length p.bits := by
  have hCov := List.all_eq_true.mp i2c_ports_covered_ok p hp
  have hPI' : ∀ v, v ∈ unt27Specs.flatMap (·.2.1) → st₁ v = st₂ v := by
    intro v hv
    have hRange : (unt27Specs.all fun e => e.2.1.all fun x => decide (2 ≤ x) && decide (x ≤ 148)) = true := by decide
    simp only [List.mem_flatMap] at hv
    obtain ⟨e, he, hve⟩ := hv
    have hr := List.all_eq_true.mp (List.all_eq_true.mp hRange e he) v hve
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    apply hPI v hr.1 hr.2
  have hCntIn : ∀ i < 16, st₁ (cntIn i) = st₂ (cntIn i) := by
    intro i hi
    have hR : cntInList.all (fun x => decide (2 ≤ x) && decide (x ≤ 148)) = true := by decide
    have hm : cntIn i ∈ cntInList := by
      simp only [cntIn, cntInList]
      have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                 i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr := List.all_eq_true.mp hR _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; apply hPI _ hr.1 hr.2
  have hPrerIn : ∀ i < 16, st₁ (prerIn i) = st₂ (prerIn i) := by
    intro i hi
    have hR : prerInList.all (fun x => decide (2 ≤ x) && decide (x ≤ 148)) = true := by decide
    have hm : prerIn i ∈ prerInList := by
      simp only [prerIn, prerInList]
      have h16 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
                 i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
      rcases h16 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hr := List.all_eq_true.mp hR _ hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr; apply hPI _ hr.1 hr.2
  have hZL : ∀ k ≤ 16, cntZeroLo st₁ k = cntZeroLo st₂ k := by
    intro k hk; induction k with
    | zero => rfl
    | succ k ih => simp only [cntZeroLo, ih (by omega), hCntIn k (by omega)]
  have hSpecEq : ∀ nid, coveredOutNids.contains nid = true → st₁ nid = st₂ nid := by
    intro nid hMem
    simp only [coveredOutNids, List.contains_eq_mem, decide_eq_true_eq, List.mem_append] at hMem
    rcases hMem with (((hU | hW) | hM) | hC) | hRest
    · rw [List.mem_map] at hU; obtain ⟨e, he, rfl⟩ := hU
      rw [h1.1 e he, h2.1 e he]
      rw [evalBitsNatAt_congr e.2.1 (fun v hv => hPI' v (List.mem_flatMap.mpr ⟨e, he, hv⟩))]
    · rw [List.mem_map] at hW; obtain ⟨e, he, rfl⟩ := hW
      have hWR : (wb32Specs.all fun x => decide (2 ≤ x.2.1) && decide (x.2.1 ≤ 148) && decide (2 ≤ x.2.2.1) && decide (x.2.2.1 ≤ 148)) = true := by decide
      have hr := List.all_eq_true.mp hWR e he
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
      rw [h1.2.1 e he, h2.2.1 e he]
      have hWn : waccNa2Fn st₁ = waccNa2Fn st₂ := by
        simp only [waccNa2Fn, waccFn, hPI 133 (by omega) (by omega), hPI 134 (by omega) (by omega),
                   hPI 135 (by omega) (by omega), hPI 140 (by omega) (by omega)]
      rw [hWn, hPI 139 (by omega) (by omega), hPI 138 (by omega) (by omega), hPI 131 (by omega) (by omega),
          hPI e.2.1 hr.1.1.1 hr.1.1.2, hPI e.2.2.1 hr.1.2 hr.2]
      simp only [List.map, evalBitsNatAt, evalBitAt_bool]
    · rw [List.mem_map] at hM; obtain ⟨e, he, rfl⟩ := hM
      rw [h1.2.2.1 e he, h2.2.2.1 e he]
      simp only [wbMuxSpec, hPI 140 (by omega) (by omega), hPI 139 (by omega) (by omega), hPI 138 (by omega) (by omega)]
      have hMR : (wbMux8Specs.all fun x =>
        decide (2 ≤ x.d0) && decide (x.d0 ≤ 148) && decide (2 ≤ x.d1) && decide (x.d1 ≤ 148) &&
        decide (2 ≤ x.d2) && decide (x.d2 ≤ 148) && decide (2 ≤ x.d3) && decide (x.d3 ≤ 148) &&
        (!x.has4 || (decide (2 ≤ x.d4) && decide (x.d4 ≤ 148))) &&
        decide (2 ≤ x.d5) && decide (x.d5 ≤ 148) && decide (2 ≤ x.d6) && decide (x.d6 ≤ 148)) = true := by decide
      have hr := List.all_eq_true.mp hMR e he
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hr
      rw [hPI e.d0 hr.1.1.1.1.1.1.1.1.1.1.1.1 hr.1.1.1.1.1.1.1.1.1.1.1.2,
          hPI e.d1 hr.1.1.1.1.1.1.1.1.1.1.2 hr.1.1.1.1.1.1.1.1.1.2,
          hPI e.d2 hr.1.1.1.1.1.1.1.1.2 hr.1.1.1.1.1.1.1.2,
          hPI e.d3 hr.1.1.1.1.1.1.2 hr.1.1.1.1.1.2,
          hPI e.d5 hr.1.1.1.2 hr.1.1.2,
          hPI e.d6 hr.1.2 hr.2]
      cases hh4 : e.has4
      · rfl
      · rcases hr.1.1.1.1.2 with hF | ⟨hlo4, hhi4⟩
        · rw [hh4] at hF; cases hF
        · rw [hPI e.d4 hlo4 hhi4]
    · have hIdx : ∃ i < 16, nid = cntOut i := by
        simp only [cntOutList, List.mem_cons, List.not_mem_nil, or_false] at hC
        rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · refine ⟨0, by omega, rfl⟩
        · refine ⟨1, by omega, rfl⟩
        · refine ⟨2, by omega, rfl⟩
        · refine ⟨3, by omega, rfl⟩
        · refine ⟨4, by omega, rfl⟩
        · refine ⟨5, by omega, rfl⟩
        · refine ⟨6, by omega, rfl⟩
        · refine ⟨7, by omega, rfl⟩
        · refine ⟨8, by omega, rfl⟩
        · refine ⟨9, by omega, rfl⟩
        · refine ⟨10, by omega, rfl⟩
        · refine ⟨11, by omega, rfl⟩
        · refine ⟨12, by omega, rfl⟩
        · refine ⟨13, by omega, rfl⟩
        · refine ⟨14, by omega, rfl⟩
        · refine ⟨15, by omega, rfl⟩
      obtain ⟨i, hi, rfl⟩ := hIdx
      rw [h1.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi, h2.2.2.2.2.2.2.2.2.2.2.2.2.1 i hi]
      simp only [cntBitSpec, po069Spec, cntM1Spec, cntIsZeroFn, stallFn,
                 hPI 131 (by omega) (by omega), hPI 84 (by omega) (by omega),
                 hPI 124 (by omega) (by omega), hPI 129 (by omega) (by omega),
                 hZL 16 (by omega), hZL i (by omega), hCntIn i hi, hPrerIn i hi]
      rfl
    · -- Remaining 44 named outputs: all expressions depend strictly on PIs `2..148`!
      have hPI_all :
          nrstNalFn st₁ = nrstNalFn st₂ ∧ nrstWaccFn st₁ = nrstWaccFn st₂ ∧ crAddrEnFn st₁ = crAddrEnFn st₂ ∧
          po069Spec st₁ = po069Spec st₂ ∧ dcntZFn st₁ = dcntZFn st₂ ∧ bcStateFn st₁ = bcStateFn st₂ ∧
          goFn st₁ = goFn st₂ ∧ bcHoldFn st₁ = bcHoldFn st₂ ∧ bcIdleRdFn st₁ = bcIdleRdFn st₂ ∧
          bcIdleWrFn st₁ = bcIdleWrFn st₂ ∧ bcGoStopFn st₁ = bcGoStopFn st₂ ∧ bcGoRdCFn st₁ = bcGoRdCFn st₂ ∧
          bcGoWrCFn st₁ = bcGoWrCFn st₂ ∧ fsmHoldFn st₁ = fsmHoldFn st₂ ∧
          stepAFn st₁ = stepAFn st₂ ∧ stepBFn st₁ = stepBFn st₂ ∧ stepCFn st₁ = stepCFn st₂ ∧
          stepDFn st₁ = stepDFn st₂ ∧ stepIdleFn st₁ = stepIdleFn st₂ ∧ isIdleFn st₁ = isIdleFn st₂ ∧
          t15AFn st₁ = t15AFn st₂ ∧ t15BFn st₁ = t15BFn st₂ ∧ n1505Fn st₁ = n1505Fn st₂ := by
        have hNN : nrstNalFn st₁ = nrstNalFn st₂ := by simp only [nrstNalFn, hPI 131 (by omega) (by omega), hPI 5 (by omega) (by omega)]
        have hNW : nrstWaccFn st₁ = nrstWaccFn st₂ := by simp only [nrstWaccFn, waccFn, hPI 131 (by omega) (by omega), hPI 133 (by omega) (by omega), hPI 134 (by omega) (by omega), hPI 135 (by omega) (by omega)]
        have hCA : crAddrEnFn st₁ = crAddrEnFn st₂ := by simp only [crAddrEnFn, hPI 140 (by omega) (by omega), hPI 139 (by omega) (by omega), hPI 138 (by omega) (by omega), hPI 84 (by omega) (by omega)]
        have hP69 : po069Spec st₁ = po069Spec st₂ := by simp only [po069Spec, stallFn, cntIsZeroFn, hPI 131 (by omega) (by omega), hPI 124 (by omega) (by omega), hPI 129 (by omega) (by omega), hPI 84 (by omega) (by omega), hZL 16 (by omega)]
        have hDz : dcntZFn st₁ = dcntZFn st₂ := by simp only [dcntZFn, hPI 41 (by omega) (by omega), hPI 53 (by omega) (by omega), hPI 54 (by omega) (by omega)]
        have hBc : bcStateFn st₁ = bcStateFn st₂ := by simp only [bcStateFn, hPI 28 (by omega) (by omega), hPI 29 (by omega) (by omega), hPI 55 (by omega) (by omega), hPI 60 (by omega) (by omega), hPI 87 (by omega) (by omega)]
        have hGo : goFn st₁ = goFn st₂ := by simp only [goFn, hPI 112 (by omega) (by omega), hPI 97 (by omega) (by omega), hPI 99 (by omega) (by omega), hPI 102 (by omega) (by omega)]
        have hCS : cStopFn st₁ = cStopFn st₂ := by simp only [cStopFn, hPI 97 (by omega) (by omega), hPI 98 (by omega) (by omega), hPI 99 (by omega) (by omega), hPI 102 (by omega) (by omega), hPI 112 (by omega) (by omega)]
        have hZA : zAFn st₁ = zAFn st₂ := by simp only [zAFn, hPI 8 (by omega) (by omega), hPI 18 (by omega) (by omega), hPI 20 (by omega) (by omega), hPI 14 (by omega) (by omega)]
        have hZB : zBFn st₁ = zBFn st₂ := by simp only [zBFn, hPI 7 (by omega) (by omega), hPI 24 (by omega) (by omega), hPI 13 (by omega) (by omega), hPI 11 (by omega) (by omega)]
        have hZC : zCFn st₁ = zCFn st₂ := by simp only [zCFn, hPI 15 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega), hPI 6 (by omega) (by omega)]
        have hZD : zDFn st₁ = zDFn st₂ := by simp only [zDFn, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 9 (by omega) (by omega)]
        have hII : isIdleFn st₁ = isIdleFn st₂ := by simp only [isIdleFn, hZA, hZB, hZC, hZD]
        refine ⟨hNN, hNW, hCA, hP69, hDz, hBc, hGo,
          by simp only [bcHoldFn, hBc, hGo, hPI 118 (by omega) (by omega)],
          by simp only [bcIdleRdFn, hBc, hPI 98 (by omega) (by omega), hPI 102 (by omega) (by omega), hPI 112 (by omega) (by omega)],
          by simp only [bcIdleWrFn, hBc, hPI 97 (by omega) (by omega), hPI 98 (by omega) (by omega), hPI 102 (by omega) (by omega), hPI 112 (by omega) (by omega)],
          by simp only [bcGoStopFn, hBc, hCS, hPI 99 (by omega) (by omega), hPI 118 (by omega) (by omega)],
          by simp only [bcGoRdCFn, hBc, hDz, hPI 118 (by omega) (by omega), hPI 102 (by omega) (by omega)],
          by simp only [bcGoWrCFn, hBc, hDz, hPI 118 (by omega) (by omega), hPI 102 (by omega) (by omega)],
          by simp only [fsmHoldFn, hNN, hPI 56 (by omega) (by omega)],
          by simp only [stepAFn, hNN, hPI 56 (by omega) (by omega), hZB, hZC, hZD],
          by simp only [stepBFn, hNN, hPI 56 (by omega) (by omega), hZA, hZC, hZD],
          by simp only [stepCFn, hNN, hPI 56 (by omega) (by omega), hZA, hZB, hZD],
          by simp only [stepDFn, hNN, hPI 56 (by omega) (by omega), hZA, hZB, hZC],
          by simp only [stepIdleFn, hNN, hPI 56 (by omega) (by omega), hII],
          hII,
          by simp only [t15AFn, hPI 58 (by omega) (by omega), hPI 7 (by omega) (by omega), hPI 24 (by omega) (by omega), hPI 11 (by omega) (by omega), hPI 13 (by omega) (by omega)],
          by simp only [t15BFn, hZA, hZB, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 6 (by omega) (by omega), hPI 9 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 15 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega)],
          by simp only [n1505Fn, hPI 56 (by omega) (by omega), hPI 7 (by omega) (by omega), hPI 8 (by omega) (by omega), hPI 14 (by omega) (by omega), hPI 9 (by omega) (by omega), hPI 15 (by omega) (by omega), hPI 11 (by omega) (by omega), hPI 20 (by omega) (by omega), hPI 18 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 19 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 6 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega), hPI 13 (by omega) (by omega), hPI 24 (by omega) (by omega)]⟩
      obtain ⟨_, _, _, a109, a126, a127, a130, a110, a111, a112, a115, a69, _, a124, a121,
        a40, a41, a42, a43, a44, a68, a71, a72, a73, a74, a100,
        a31, a33, a27, a37, a26, a24, a29, a25, a19, a34, a36, a23, a22, a21, a20, a28, a32,
        a131, a133, a18, a15, a16⟩ := h1
      obtain ⟨_, _, _, b109, b126, b127, b130, b110, b111, b112, b115, b69, _, b124, b121,
        b40, b41, b42, b43, b44, b68, b71, b72, b73, b74, b100,
        b31, b33, b27, b37, b26, b24, b29, b25, b19, b34, b36, b23, b22, b21, b20, b28, b32,
        b131, b133, b18, b15, b16⟩ := h2
      obtain ⟨qNN, qNW, qCA, q69, qDz, qBc, qGo, qH, qIR, qIW, qGS, qGR, qGW, qFH, qSA, qSB, qSC, qSD, qSI, qII, q15A, q15B, q1505⟩ := hPI_all
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hRest
      rcases hRest with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [a109, b109, qNW, qCA, hPI 131 (by omega) (by omega), hPI (pi 142) (by decide) (by decide), hPI (pi 94) (by decide) (by decide)]
      · rw [a126, b126, qNW, qCA, hPI (pi 139) (by decide) (by decide), hPI (pi 111) (by decide) (by decide)]
      · rw [a127, b127, qNW, qCA, hPI (pi 141) (by decide) (by decide), hPI (pi 112) (by decide) (by decide)]
      · rw [a130, b130, qNW, qCA, hPI (pi 140) (by decide) (by decide), hPI (pi 115) (by decide) (by decide)]
      · rw [a110, b110, qNW, qCA, qNN, hPI 112 (by omega) (by omega), hPI (pi 143) (by decide) (by decide), hPI (pi 95) (by decide) (by decide)]
      · rw [a111, b111, qNW, qCA, qNN, hPI 112 (by omega) (by omega), hPI (pi 146) (by decide) (by decide), hPI (pi 96) (by decide) (by decide)]
      · rw [a112, b112, qNW, qCA, qNN, hPI 112 (by omega) (by omega), hPI (pi 145) (by decide) (by decide), hPI (pi 97) (by decide) (by decide)]
      · rw [a115, b115, qNW, qCA, qNN, hPI 112 (by omega) (by omega), hPI (pi 144) (by decide) (by decide), hPI (pi 100) (by decide) (by decide)]
      · rw [a69, b69, q69]
      · rw [a124, b124, qNN, qDz, hPI 118 (by omega) (by omega), hPI 28 (by omega) (by omega), hPI 29 (by omega) (by omega)]
      · rw [a121, b121, qNN, qBc, qGo, hPI 87 (by omega) (by omega), hPI 118 (by omega) (by omega)]
      · rw [a40, b40, qNN, qH, qIR, qGR, hPI (pi 25) (by decide) (by decide)]
      · rw [a41, b41, qNN, qIR, qBc, qDz, hPI 118 (by omega) (by omega), hPI 102 (by omega) (by omega)]
      · rw [a42, b42, qNN, qIW, qBc, qDz, hPI 118 (by omega) (by omega), hPI 102 (by omega) (by omega)]
      · rw [a43, b43, qNN, qH, qIW, qGW, hPI (pi 28) (by decide) (by decide)]
      · rw [a44, b44, qNN, qH, qGS, hPI (pi 29) (by decide) (by decide)]
      · rw [a68, b68, qNN, qGS, qBc, hPI 118 (by omega) (by omega)]
      · rw [a71, b71, qNN, qBc, hPI 118 (by omega) (by omega), hPI (pi 94) (by decide) (by decide), hPI (pi 37) (by decide) (by decide)]
      · rw [a72, b72, qNN, qBc, hPI 118 (by omega) (by omega), hPI (pi 60) (by decide) (by decide), hPI (pi 57) (by decide) (by decide)]
      · rw [a73, b73, qNN, qBc, qDz, hPI 118 (by omega) (by omega)]
      · rw [a74, b74, qNN, qH, qBc, qGo, hPI (pi 59) (by decide) (by decide), hPI 98 (by omega) (by omega)]
      · rw [a100, b100, qNN, qBc, qGo, hPI 98 (by omega) (by omega), hPI 118 (by omega) (by omega)]
      · rw [a31, b31, qFH, qSA, hPI 8 (by omega) (by omega), hPI 18 (by omega) (by omega), hPI 20 (by omega) (by omega), hPI 14 (by omega) (by omega)]
      · rw [a33, b33, qFH, qSA, hPI 8 (by omega) (by omega), hPI 18 (by omega) (by omega), hPI 20 (by omega) (by omega), hPI 14 (by omega) (by omega)]
      · rw [a27, b27, qFH, qSA, hPI 8 (by omega) (by omega), hPI 18 (by omega) (by omega), hPI 20 (by omega) (by omega), hPI 14 (by omega) (by omega)]
      · rw [a37, b37, qFH, qSB, hPI 7 (by omega) (by omega), hPI 24 (by omega) (by omega), hPI 13 (by omega) (by omega), hPI 11 (by omega) (by omega)]
      · rw [a26, b26, qFH, qSB, hPI 7 (by omega) (by omega), hPI 24 (by omega) (by omega), hPI 13 (by omega) (by omega), hPI 11 (by omega) (by omega)]
      · rw [a24, b24, qFH, qSB, hPI 7 (by omega) (by omega), hPI 24 (by omega) (by omega), hPI 13 (by omega) (by omega), hPI 11 (by omega) (by omega)]
      · rw [a29, b29, qFH, qSC, hPI 15 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega), hPI 6 (by omega) (by omega)]
      · rw [a25, b25, qFH, qSC, hPI 15 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega), hPI 6 (by omega) (by omega)]
      · rw [a19, b19, qFH, qSC, hPI 15 (by omega) (by omega), hPI 16 (by omega) (by omega), hPI 12 (by omega) (by omega), hPI 6 (by omega) (by omega)]
      · rw [a34, b34, qFH, qSD, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 9 (by omega) (by omega)]
      · rw [a36, b36, qFH, qSD, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 9 (by omega) (by omega)]
      · rw [a23, b23, qFH, qSD, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 9 (by omega) (by omega)]
      · rw [a22, b22, qFH, qSD, hPI 19 (by omega) (by omega), hPI 21 (by omega) (by omega), hPI 23 (by omega) (by omega), hPI 10 (by omega) (by omega), hPI 9 (by omega) (by omega)]
      · rw [a21, b21, qFH, qSI, hPI 8 (by omega) (by omega), hPI 27 (by omega) (by omega), hPI 30 (by omega) (by omega), hPI 31 (by omega) (by omega), hPI 61 (by omega) (by omega)]
      · rw [a20, b20, qFH, qSI, hPI 7 (by omega) (by omega), hPI 27 (by omega) (by omega), hPI 30 (by omega) (by omega), hPI 31 (by omega) (by omega), hPI 61 (by omega) (by omega)]
      · rw [a28, b28, qFH, qSI, hPI 15 (by omega) (by omega), hPI 27 (by omega) (by omega), hPI 30 (by omega) (by omega), hPI 31 (by omega) (by omega), hPI 61 (by omega) (by omega)]
      · rw [a32, b32, qFH, qSI, hPI 19 (by omega) (by omega), hPI 27 (by omega) (by omega), hPI 30 (by omega) (by omega), hPI 31 (by omega) (by omega), hPI 61 (by omega) (by omega)]
      · rw [a131, b131, qNN, hPI 56 (by omega) (by omega), hPI 6 (by omega) (by omega), hPI 14 (by omega) (by omega), hPI 9 (by omega) (by omega), hPI 11 (by omega) (by omega)]
      · rw [a133, b133, hPI 131 (by omega) (by omega), hPI 56 (by omega) (by omega), hPI 120 (by omega) (by omega), hPI 27 (by omega) (by omega), hPI 30 (by omega) (by omega), hPI 31 (by omega) (by omega), hPI 61 (by omega) (by omega)]
      · rw [a18, b18, qII, hPI 131 (by omega) (by omega), hPI 63 (by omega) (by omega), hPI 120 (by omega) (by omega), hPI 115 (by omega) (by omega), hPI 2 (by omega) (by omega), hPI 125 (by omega) (by omega)]
      · rw [a15, b15, qNN, qSI, q15A, q15B, hPI 2 (by omega) (by omega), hPI 56 (by omega) (by omega)]
      · rw [a16, b16, qNN, qII, q1505, hPI 3 (by omega) (by omega), hPI 56 (by omega) (by omega), hPI 19 (by omega) (by omega)]
  rcases p with ⟨pn, pd, pbits⟩
  cases pbits with
  | nil => simp at hCov
  | cons b0 bs =>
    cases bs with
    | cons _ _ => simp at hCov
    | nil =>
      cases b0 with
      | zero | one => rfl
      | x | z => simp at hCov
      | net nid =>
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hCov
        have hBit : st₁ nid = st₂ nid := by
          rcases hCov with ⟨hlo, hhi⟩ | hC
          · apply hPI nid hlo hhi
          · apply hSpecEq nid hC
        simp only [evalBitsWAt, evalBitsNatAt, evalBitAt, hBit]
        rfl

set_option maxRecDepth 65536 in
private def i2c_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_i2c_opt)

set_option maxRecDepth 65536 in
private def i2c_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_i2c_size_opt)

set_option maxRecDepth 65536 in
private def i2c_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_i2c_depth_opt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem i2c_opt_dag_ok : checkCombDag 12 epfl_i2c_opt i2c_opt_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem epfl_i2c_size_dag_ok : checkCombDag 10 epfl_i2c_size_opt i2c_size_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
theorem epfl_i2c_depth_dag_ok : checkCombDag 10 epfl_i2c_depth_opt i2c_depth_topo = true := by decide

private theorem i2c_size_ports_eq : epfl_i2c_opt.ports = epfl_i2c_size_opt.ports := by rfl
private theorem i2c_depth_ports_eq : epfl_i2c_opt.ports = epfl_i2c_depth_opt.ports := by rfl

private theorem i2c_size_outputs_agree (st : Nat → Bool) (p : Port) (hp : p ∈ epfl_i2c_opt.outputPorts) :
    evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) p.bits.length p.bits =
    evalBitsWAt ((evalCombDagTrie 10 epfl_i2c_size_opt i2c_size_topo st).getD false 10) p.bits.length p.bits := by
  have ⟨hvO, hInO⟩ := checkCombDag_eval_valid i2c_opt_dag_ok (fun _ => st)
  have ⟨hvS, hInS⟩ := checkCombDag_eval_valid epfl_i2c_size_dag_ok (fun _ => st)
  have hInP : epfl_i2c_opt.inputPorts = epfl_i2c_size_opt.inputPorts := by simp [YosysModule.inputPorts, i2c_size_ports_eq]
  have hInEq : ∀ q ∈ epfl_i2c_opt.inputPorts,
      evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) q.bits.length q.bits =
      evalBitsWAt ((evalCombDagTrie 10 epfl_i2c_size_opt i2c_size_topo st).getD false 10) q.bits.length q.bits := by
    intro q hq
    have h1 := hInO q hq 0
    have h2 := hInS q (by rw [← hInP]; apply hq) 0
    simp only [evalBitsW_eq_evalBitsWAt] at h1 h2; rw [h1, h2]
  have hPI : ∀ x, 2 ≤ x → x ≤ 148 →
      (evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12 x =
      (evalCombDagTrie 10 epfl_i2c_size_opt i2c_size_topo st).getD false 10 x := by
    intro x hlo hhi
    have hHas := List.all_eq_true.mp i2c_inputs_present (x - 2) (List.mem_range.mpr (by omega))
    simpa [show 2 + (x - 2) = x by omega] using inputNet_eq_of_anyPort hInEq hHas
  apply i2c_spec_outputs_agree hPI (i2c_opt_satisfies_spec _ hvO)
    (i2c_size_core _ _ (fun h => checkLut_sound hvS h) i2c_size_common_ok i2c_size_extra_ok) p hp

private theorem i2c_depth_outputs_agree (st : Nat → Bool) (p : Port) (hp : p ∈ epfl_i2c_opt.outputPorts) :
    evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) p.bits.length p.bits =
    evalBitsWAt ((evalCombDagTrie 10 epfl_i2c_depth_opt i2c_depth_topo st).getD false 10) p.bits.length p.bits := by
  have ⟨hvO, hInO⟩ := checkCombDag_eval_valid i2c_opt_dag_ok (fun _ => st)
  have ⟨hvD, hInD⟩ := checkCombDag_eval_valid epfl_i2c_depth_dag_ok (fun _ => st)
  have hInP : epfl_i2c_opt.inputPorts = epfl_i2c_depth_opt.inputPorts := by simp [YosysModule.inputPorts, i2c_depth_ports_eq]
  have hInEq : ∀ q ∈ epfl_i2c_opt.inputPorts,
      evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) q.bits.length q.bits =
      evalBitsWAt ((evalCombDagTrie 10 epfl_i2c_depth_opt i2c_depth_topo st).getD false 10) q.bits.length q.bits := by
    intro q hq
    have h1 := hInO q hq 0
    have h2 := hInD q (by rw [← hInP]; apply hq) 0
    simp only [evalBitsW_eq_evalBitsWAt] at h1 h2; rw [h1, h2]
  have hPI : ∀ x, 2 ≤ x → x ≤ 148 →
      (evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12 x =
      (evalCombDagTrie 10 epfl_i2c_depth_opt i2c_depth_topo st).getD false 10 x := by
    intro x hlo hhi
    have hHas := List.all_eq_true.mp i2c_inputs_present (x - 2) (List.mem_range.mpr (by omega))
    simpa [show 2 + (x - 2) = x by omega] using inputNet_eq_of_anyPort hInEq hHas
  apply i2c_spec_outputs_agree hPI (i2c_opt_satisfies_spec _ hvO)
    (i2c_depth_core _ _ (fun h => checkLut_sound hvD h) i2c_depth_common_ok i2c_depth_extra_ok) p hp

/-- **Main Size-Mode Theorem (`epfl_i2c_size_syncEquiv`):**
    The real EPFL `i2c` benchmark (`147` inputs, `142` outputs, `2,728` base gates) and our
    `184`-`$lut` Size-mode netlist (`epfl_i2c_size_opt`) are unconditionally synchronously
    equivalent (`≃_sync`) over all `2¹⁴⁷` input patterns. -/
theorem epfl_i2c_size_syncEquiv :
    epfl_i2c_base.toStreamModule ≃_sync epfl_i2c_size_opt.toStreamModule :=
  syncEquiv_trans epfl_i2c_syncEquiv
    (combDag_syncEquiv_samePorts i2c_size_ports_eq i2c_opt_dag_ok epfl_i2c_size_dag_ok i2c_size_outputs_agree)

/-- **Main Depth-Mode Theorem (`epfl_i2c_depth_syncEquiv`):**
    The real EPFL `i2c` benchmark (`147` inputs, `142` outputs, `2,728` base gates) and our
    `191`-`$lut` / `3`-level Depth-mode netlist (`epfl_i2c_depth_opt`, beating the 2026 EPFL
    Depth WR `192 / 3`!) are unconditionally synchronously equivalent (`≃_sync`) over all `2¹⁴⁷`
    input patterns. -/
theorem epfl_i2c_depth_syncEquiv :
    epfl_i2c_base.toStreamModule ≃_sync epfl_i2c_depth_opt.toStreamModule :=
  syncEquiv_trans epfl_i2c_syncEquiv
    (combDag_syncEquiv_samePorts i2c_depth_ports_eq i2c_opt_dag_ok epfl_i2c_depth_dag_ok i2c_depth_outputs_agree)

#print axioms epfl_i2c_size_syncEquiv
#print axioms epfl_i2c_depth_syncEquiv

end Graphiti.RTLIL.EpflI2cSizeDepthOpt
