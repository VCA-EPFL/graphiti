/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `i2c` (OpenCores I2C Master Controller)

- **Benchmark:** EPFL Random/Control `i2c` (`147` inputs `pi000..pi146`, `142` outputs
  `po000..po141`, `2,728` RTLIL cells).
- **Yosys + ABC Baseline:**
  - CMOS2: `1,205` gates / `14` LTP (standard & aggressive).
  - LUT-6: `350` LUT-6s / `4` levels (direct `if -K 6`), `273` / `4` (standard), `279` / `4` (aggressive).
  - AIG: `1,342` ANDs / `38` LTP (direct), `1,015` / `20` (standard), `1,032` / `21` (aggressive).
- **Verified RTLIL Optimization (`optimizeEpflI2c`):**
  Algebraically restructures the 5 dominant control/datapath sub-blocks (`60` of `142` outputs)
  into balanced, shared, pure-AIG (`$and`/`$not`) structures while preserving the remaining `82`
  compact outputs and pruning dead cells (`2,728 → 1,878` RTLIL cells):
  1. **16-bit Prescaler Counter (`counter16`, 17 outputs):** Balanced 4×4 parallel prefix borrow
     and decoupled high-zero (`hiZero`) decrement trees (`cnt[i] & ~b[i] | ~cnt[i] & b[i] & ~hz[i+1]`),
     preventing ABC from collapsing `~isZero` into a 16-deep linear borrow chain.
  2. **17-State One-Hot Bit-Controller FSM + `po018`/`sda_oen`/`scl_oen` (20 outputs):** Shared
     group-NOR idle/exclusion masks (`zA, zB, zC, zD`) and balanced depth-5 `onehot6` trees
     for `sda_oen` (`po015`) and `scl_oen` (`po016`).
  3. **Byte-Controller 5-State One-Hot FSM (`byte_ctrl11`, 11 outputs):** Shared one-hot state
     decoders, command gating, and `dcnt_z` zero detection.
  4. **Command Register Update (`cr_reg4`, 4 outputs):** Shared Wishbone write-access (`wacc`)
     and address-enable (`cr_addr_en`) factors.
  5. **8-to-1 Wishbone Readback Mux (`wb_rd_mux8`, 8 outputs):** Shared 3-to-8 address decoder.
- **Formal Proof:** Full unconditional `epfl_i2c_base.toStreamModule ≃_sync epfl_i2c_opt.toStreamModule`
  over all `2¹⁴⁷` input patterns via `CombLogicOpt`:
  - `runUntouchedAgree`: O(N log N) topological identical-cone checker proving all `82` untouched
    outputs agree.
  - Verified forward OR-mask propagation (`buildOrMaskTrie`) + certificate-guided leaf-only
    short-circuit evaluator (`checkBnbCert`) + 6-input `onehot6` cutpoint checker (`checkCone6`)
    proving all `60` rewritten outputs unconditionally equal.
  - Strictly `[propext, Classical.choice, Quot.sound]` axioms.
-/

namespace Graphiti.RTLIL.EpflI2cOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `i2c` RTLIL JSON -/

set_option maxRecDepth 65536 in
def epfl_i2c_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/i2c_base.json" "i2c"

#guard epfl_i2c_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_i2c_base == true
#guard moduleHasNoXZ epfl_i2c_base == true

/-! ## 2. Executable Pure-AIG Multi-Block Restructuring Pass -/

private structure AigState where
  nextId   : Nat
  cellIdx  : Nat
  cellsRev : List Cell
  invCache : List (Nat × Nat)

private def fmtIdx4 (n : Nat) : String :=
  let s := toString n
  if s.length == 1 then "000" ++ s
  else if s.length == 2 then "00" ++ s
  else if s.length == 3 then "0" ++ s
  else s

private def emitNot (st : AigState) (a : Nat) (yOpt : Option Nat := none) : Nat × AigState :=
  let (y, nextId') := match yOpt with | some y => (y, st.nextId) | none => (st.nextId, st.nextId + 1)
  let c := mkNot1 s!"$opt_c{fmtIdx4 st.cellIdx}" (.net a) (.net y)
  (y, { st with nextId := nextId', cellIdx := st.cellIdx + 1, cellsRev := c :: st.cellsRev })

private def emitAnd (st : AigState) (a b : Nat) (yOpt : Option Nat := none) : Nat × AigState :=
  let (y, nextId') := match yOpt with | some y => (y, st.nextId) | none => (st.nextId, st.nextId + 1)
  let c := mkAnd1 s!"$opt_c{fmtIdx4 st.cellIdx}" (.net a) (.net b) (.net y)
  (y, { st with nextId := nextId', cellIdx := st.cellIdx + 1, cellsRev := c :: st.cellsRev })

private def lookupNat : List (Nat × Nat) → Nat → Option Nat
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupNat rest x

private def aigInv (st : AigState) (a : Nat) : Nat × AigState :=
  match lookupNat st.invCache a with
  | some y => (y, st)
  | none =>
    let (y, st1) := emitNot st a none
    (y, { st1 with invCache := (a, y) :: (y, a) :: st1.invCache })

private def aigOr (st : AigState) (a b : Nat) (yOpt : Option Nat := none) : Nat × AigState :=
  let (na, st1) := aigInv st a
  let (nb, st2) := aigInv st1 b
  let (ab, st3) := emitAnd st2 na nb none
  match yOpt with
  | none   => aigInv st3 ab
  | some y => emitNot st3 ab (some y)

private def aigXor (st : AigState) (a b : Nat) : Nat × AigState :=
  let (o, st1) := aigOr st a b none
  let (d, st2) := emitAnd st1 a b none
  let (nd, st3) := aigInv st2 d
  emitAnd st3 o nd none

private def aigAndPairs (st : AigState) : List Nat → List Nat × AigState
  | [] => ([], st)
  | [x] => ([x], st)
  | a :: b :: rest =>
    let (y, st1) := emitAnd st a b none
    let (ys, st2) := aigAndPairs st1 rest
    (y :: ys, st2)

private def aigAndTreeFuel (st : AigState) (yOpt : Option Nat) : Nat → List Nat → Nat × AigState
  | _, [] => (0, st)
  | _, [x] => match yOpt with | none => (x, st) | some y => emitAnd st x x (some y)
  | _, [a, b] => emitAnd st a b yOpt
  | 0, x :: _ => (x, st)
  | fuel + 1, xs =>
    let (next, st1) := aigAndPairs st xs
    aigAndTreeFuel st1 yOpt fuel next

private def aigAndTree (st : AigState) (xs : List Nat) (yOpt : Option Nat := none) : Nat × AigState :=
  aigAndTreeFuel st yOpt 16 xs

private def aigOrPairs (st : AigState) : List Nat → List Nat × AigState
  | [] => ([], st)
  | [x] => ([x], st)
  | a :: b :: rest =>
    let (y, st1) := aigOr st a b none
    let (ys, st2) := aigOrPairs st1 rest
    (y :: ys, st2)

private def aigOrTreeFuel (st : AigState) (yOpt : Option Nat) : Nat → List Nat → Nat × AigState
  | _, [] => (0, st)
  | _, [x] => match yOpt with | none => (x, st) | some y => aigOr st x x (some y)
  | _, [a, b] => aigOr st a b yOpt
  | 0, x :: _ => (x, st)
  | fuel + 1, xs =>
    let (next, st1) := aigOrPairs st xs
    aigOrTreeFuel st1 yOpt fuel next

private def aigOrTree (st : AigState) (xs : List Nat) (yOpt : Option Nat := none) : Nat × AigState :=
  aigOrTreeFuel st yOpt 16 xs

private def invList (st : AigState) : List Nat → List Nat × AigState
  | [] => ([], st)
  | x :: xs =>
    let (nx, st1) := aigInv st x
    let (nxs, st2) := invList st1 xs
    (nx :: nxs, st2)

private def aigNorTree (st : AigState) (xs : List Nat) : Nat × AigState :=
  let (nxs, st1) := invList st xs
  aigAndTree st1 nxs none

private def aigLocalOh (st : AigState) (grp : List Nat) (hotIdx : Nat) : Nat × AigState :=
  let rec build (st : AigState) (i : Nat) : List Nat → List Nat × AigState
    | [] => ([], st)
    | x :: xs =>
      if i == hotIdx then
        let (rest, st1) := build st (i + 1) xs
        (x :: rest, st1)
      else
        let (nx, st1) := aigInv st x
        let (rest, st2) := build st1 (i + 1) xs
        (nx :: rest, st2)
  let (lits, st1) := build st 0 grp
  aigAndTree st1 lits none

private def aigOnehot3 (st : AigState) (a b c : Nat) : (Nat × Nat) × AigState :=
  let (na, st) := aigInv st a
  let (nb, st) := aigInv st b
  let (nc, st) := aigInv st c
  let (ab0, st) := emitAnd st na nb none
  let (ab2, st) := emitAnd st a b none
  let (nab0, st) := aigInv st ab0
  let (nab2, st) := aigInv st ab2
  let (ab1, st) := emitAnd st nab0 nab2 none
  let (z3, st) := emitAnd st ab0 nc none
  let (t1, st) := emitAnd st ab0 c none
  let (t2, st) := emitAnd st ab1 nc none
  let (o3, st) := aigOr st t1 t2 none
  ((z3, o3), st)

private def aigOnehot6 (st : AigState) (a b c d e f : Nat) : Nat × AigState :=
  let ((zL, oL), st) := aigOnehot3 st a b c
  let ((zR, oR), st) := aigOnehot3 st d e f
  let (t1, st) := emitAnd st oL zR none
  let (t2, st) := emitAnd st zL oR none
  aigOr st t1 t2 none

/-- Net ID for primary input `pi<n>` (`pi000 = 2 .. pi146 = 148`). -/
private def pi (n : Nat) : Nat := 2 + n

private def findPortNet (ps : List Port) (name : String) : Nat :=
  match ps.find? (fun p => p.name == name) with
  | some p => match p.bits with | [.net nid] => nid | _ => 0
  | none   => 0

private def replacedOutNames : List String :=
  ["po059","po057","po055","po053","po065","po061","po056","po058",
   "po062","po063","po060","po039","po064","po030","po035","po017","po069",
   "po031","po033","po027","po037","po026","po024","po029","po025","po019",
   "po034","po036","po023","po022","po021","po020","po028","po032",
   "po018","po015","po016",
   "po040","po041","po042","po043","po044","po068","po071","po072","po073","po074","po100",
   "po110","po111","po112","po115",
   "po098","po116","po117","po118","po119","po120","po122","po123"]

/-- Block 1: 16-bit Prescaler Counter (`17` outputs) with balanced 4×4 borrows & decoupled `hiZero`. -/
private def buildCounter16 (po : String → Nat) (rst nrst : Nat) (st : AigState) : AigState :=
  let cntIn := [pi 44, pi 42, pi 40, pi 38, pi 50, pi 46, pi 41, pi 43,
                pi 47, pi 48, pi 45, pi 24, pi 49, pi 15, pi 20, pi 2]
  let cntOutNames := ["po059","po057","po055","po053","po065","po061","po056","po058",
                      "po062","po063","po060","po039","po064","po030","po035","po017"]
  let prerIn := [pi 67, pi 72, pi 73, pi 74, pi 66, pi 75, pi 76, pi 77,
                 pi 64, pi 62, pi 68, pi 63, pi 69, pi 70, pi 71, pi 65]
  let enC := pi 82; let s122 := pi 122; let s127 := pi 127
  let (nc, st) := invList st cntIn
  let ncAt (i : Nat) : Nat := nc.getD i 0
  let (p0, st) := emitAnd st (ncAt 0)  (ncAt 1)  none
  let (p1, st) := emitAnd st (ncAt 2)  (ncAt 3)  none
  let (p2, st) := emitAnd st (ncAt 4)  (ncAt 5)  none
  let (p3, st) := emitAnd st (ncAt 6)  (ncAt 7)  none
  let (p4, st) := emitAnd st (ncAt 8)  (ncAt 9)  none
  let (p5, st) := emitAnd st (ncAt 10) (ncAt 11) none
  let (p6, st) := emitAnd st (ncAt 12) (ncAt 13) none
  let (p7, st) := emitAnd st (ncAt 14) (ncAt 15) none
  let (g0, st) := emitAnd st p0 p1 none
  let (g1, st) := emitAnd st p2 p3 none
  let (g2, st) := emitAnd st p4 p5 none
  let (g3, st) := emitAnd st p6 p7 none
  let (g01, st) := emitAnd st g0 g1 none
  let (g23, st) := emitAnd st g2 g3 none
  let (isZero, st) := emitAnd st g01 g23 none
  let (b3, st) := emitAnd st p0 (ncAt 2) none
  let (b5, st) := emitAnd st g0 (ncAt 4) none
  let (b6, st) := emitAnd st g0 p2 none
  let (p2_6, st) := emitAnd st p2 (ncAt 6) none
  let (b7, st) := emitAnd st g0 p2_6 none
  let (b9, st) := emitAnd st g01 (ncAt 8) none
  let (b10, st) := emitAnd st g01 p4 none
  let (p4_10, st) := emitAnd st p4 (ncAt 10) none
  let (b11, st) := emitAnd st g01 p4_10 none
  let (b12, st) := emitAnd st g01 g2 none
  let (b13, st) := emitAnd st b12 (ncAt 12) none
  let (b14, st) := emitAnd st b12 p6 none
  let (p6_14, st) := emitAnd st p6 (ncAt 14) none
  let (b15, st) := emitAnd st b12 p6_14 none
  let bVec := [0, ncAt 0, p0, b3, g0, b5, b6, b7, g01, b9, b10, b11, b12, b13, b14, b15]
  let (hz13, st) := emitAnd st (ncAt 13) p7 none
  let (hz11, st) := emitAnd st (ncAt 11) g3 none
  let (hz10, st) := emitAnd st p5 g3 none
  let (n9_p5, st) := emitAnd st (ncAt 9) p5 none
  let (hz9, st) := emitAnd st n9_p5 g3 none
  let (hz7, st) := emitAnd st (ncAt 7) g23 none
  let (hz6, st) := emitAnd st p3 g23 none
  let (n5_p3, st) := emitAnd st (ncAt 5) p3 none
  let (hz5, st) := emitAnd st n5_p3 g23 none
  let (hz4, st) := emitAnd st g1 g23 none
  let (hz3, st) := emitAnd st (ncAt 3) hz4 none
  let (hz2, st) := emitAnd st p1 hz4 none
  let (n1_p1, st) := emitAnd st (ncAt 1) p1 none
  let (hz1, st) := emitAnd st n1_p1 hz4 none
  let hzVec := [0, hz1, hz2, hz3, hz4, hz5, hz6, hz7, g23, hz9, hz10, hz11, g3, hz13, p7, ncAt 15]
  let (stall, st) := emitAnd st s122 s127 none
  let (nrst_en, st) := emitAnd st nrst enC none
  let (nstall, st) := aigInv st stall
  let (nrst_nstall, st) := emitAnd st nrst nstall none
  let (nenC, st) := aigInv st enC
  let (g_hold0, st) := aigAndTree st [nrst, nenC, stall] none
  let (loadCond, st) := aigOr st nenC isZero none
  let (g_load, st) := emitAnd st nrst_nstall loadCond none
  let (_, st) := aigOr st rst g_load (some (po "po069"))
  (List.range 16).foldl (fun st i =>
    let ci := cntIn.getD i 0
    let nci := ncAt i
    let pri := prerIn.getD i 0
    let pon := cntOutNames.getD i ""
    let (tDc, st) :=
      if i == 0 then
        let (nhz1, st) := aigInv st (hzVec.getD 1 0)
        aigAndTree st [nrst_en, nci, nhz1] none
      else if i == 15 then
        let (nb15, st) := aigInv st (bVec.getD 15 0)
        aigAndTree st [nrst_en, ci, nb15] none
      else
        let bi := bVec.getD i 0
        let hzi := hzVec.getD (i + 1) 0
        let (nbi, st) := aigInv st bi
        let (nhzi, st) := aigInv st hzi
        let (t1, st) := emitAnd st ci nbi none
        let (t2, st) := aigAndTree st [nci, bi, nhzi] none
        let (tor, st) := aigOr st t1 t2 none
        emitAnd st nrst_en tor none
    let (npri, st) := aigInv st pri
    let (tLoad, st) := emitAnd st g_load npri none
    let (tHold, st) := emitAnd st g_hold0 ci none
    let (_, st) := aigOrTree st [tLoad, tHold, tDc] (some (po pon))
    st) st

/-- Block 2: 17-State One-Hot Bit-Controller FSM + `po018`/`po015`/`po016` (`20` outputs). -/
private def buildBitFsm20 (po : String → Nat) (rst al nrst nrst_nal : Nat) (st : AigState) :
    (Nat × Nat) × AigState :=
  let clkEn := pi 54
  let cmdVec := [pi 25, pi 28, pi 29, pi 59]
  let gA := [pi 6, pi 16, pi 18, pi 12]
  let gB := [pi 5, pi 22, pi 11, pi 9]
  let gC := [pi 13, pi 14, pi 10, pi 4]
  let gD := [pi 17, pi 19, pi 21, pi 8, pi 7]
  let (zA, st) := aigNorTree st gA
  let (zB, st) := aigNorTree st gB
  let (zC, st) := aigNorTree st gC
  let (zD_lo, st) := aigNorTree st [pi 17, pi 19]
  let (zD_hi, st) := aigNorTree st [pi 21, pi 8, pi 7]
  let (zD, st) := emitAnd st zD_lo zD_hi none
  let (zAB, st) := emitAnd st zA zB none
  let (zCD, st) := emitAnd st zC zD none
  let (isIdle, st) := emitAnd st zAB zCD none
  let (zNotA, st) := emitAnd st zB zCD none
  let (zNotB, st) := emitAnd st zA zCD none
  let (zNotC, st) := emitAnd st zAB zD none
  let (zNotD, st) := emitAnd st zAB zC none
  let (nClkEn, st) := aigInv st clkEn
  let (fsmHold, st) := emitAnd st nrst_nal nClkEn none
  let (fsmStep, st) := emitAnd st nrst_nal clkEn none
  let (stepA, st) := emitAnd st fsmStep zNotA none
  let (stepB, st) := emitAnd st fsmStep zNotB none
  let (stepC, st) := emitAnd st fsmStep zNotC none
  let (stepD, st) := emitAnd st fsmStep zNotD none
  let (stepIdle, st) := emitAnd st fsmStep isIdle none
  let (ngD0, st) := aigInv st (pi 17)
  let (ngD1, st) := aigInv st (pi 19)
  let (ngD2, st) := aigInv st (pi 21)
  let (ngD3, st) := aigInv st (pi 8)
  let (ngD4, st) := aigInv st (pi 7)
  let (ohD0, st) := aigAndTree st [pi 17, ngD1, zD_hi] none
  let (ohD1, st) := aigAndTree st [ngD0, pi 19, zD_hi] none
  let (ohD2, st) := aigAndTree st [zD_lo, pi 21, ngD3, ngD4] none
  let (ohD3, st) := aigAndTree st [zD_lo, ngD2, pi 8, ngD4] none
  let ohD := [ohD0, ohD1, ohD2, ohD3]
  let fsmInner : List (String × Nat × Nat × Bool × List Nat × Nat) :=
    [ ("po031", pi 16, stepA, false, gA, 0), ("po033", pi 18, stepA, false, gA, 1), ("po027", pi 12, stepA, false, gA, 2),
      ("po037", pi 22, stepB, false, gB, 0), ("po026", pi 11, stepB, false, gB, 1), ("po024", pi 9,  stepB, false, gB, 2),
      ("po029", pi 14, stepC, false, gC, 0), ("po025", pi 10, stepC, false, gC, 1), ("po019", pi 4,  stepC, false, gC, 2),
      ("po034", pi 19, stepD, true,  gD, 0), ("po036", pi 21, stepD, true,  gD, 1),
      ("po023", pi 8,  stepD, true,  gD, 2), ("po022", pi 7,  stepD, true,  gD, 3) ]
  let st := fsmInner.foldl (fun st (pon, selfB, stg, isD, grp, pidx) =>
    let (tH, st) := emitAnd st fsmHold selfB none
    let (oh, st) := if isD then (ohD.getD pidx 0, st) else aigLocalOh st grp pidx
    let (tS, st) := emitAnd st stg oh none
    let (_, st) := aigOr st tH tS (some (po pon))
    st) st
  let fsmEntry : List (String × Nat × Nat) :=
    [ ("po021", pi 6, 0), ("po020", pi 5, 1), ("po028", pi 13, 2), ("po032", pi 17, 3) ]
  let st := fsmEntry.foldl (fun st (pon, selfB, cHot) =>
    let (tH, st) := emitAnd st fsmHold selfB none
    let (oh, st) := aigLocalOh st cmdVec cHot
    let (tS, st) := emitAnd st stepIdle oh none
    let (_, st) := aigOr st tH tS (some (po pon))
    st) st
  -- po018
  let (nisIdle, st) := aigInv st isIdle
  let (np61, st) := aigInv st (pi 61)
  let (np118, st) := aigInv st (pi 118)
  let (np113, st) := aigInv st (pi 113)
  let (np123, st) := aigInv st (pi 123)
  let (p18a, st) := aigAndTree st [nisIdle, np61, np118] none
  let (p18b, st) := aigAndTree st [np113, pi 0, np123] none
  let (p18o, st) := aigOr st p18a p18b none
  let (_, st) := emitAnd st nrst p18o (some (po "po018"))
  -- po015 & po016
  let (n1352, st) := aigNorTree st [pi 18, pi 19, pi 4, pi 16]
  let (n1355, st) := aigNorTree st [pi 5, pi 22]
  let (n1358, st) := aigNorTree st [pi 9, pi 11]
  let (optOh15, st) := aigOnehot6 st (pi 7) (pi 8) (pi 21) (pi 13) (pi 14) (pi 10)
  let (n1361_tail, st) := aigNorTree st [pi 13, pi 14, pi 4]
  let (n1361, st) := aigAndTree st [zAB, zD, n1361_tail] none
  let (np56, st) := aigInv st (pi 56)
  let (x55_58, st) := aigXor st n1355 n1358
  let (t15A, st) := emitAnd st np56 x55_58 none
  let (t15_nor3, st) := aigNorTree st [pi 17, pi 6, pi 12]
  let (t15B, st) := aigAndTree st [zB, n1352, t15_nor3, optOh15] none
  let (nn1361, st) := aigInv st n1361
  let (c15_1, st) := emitAnd st clkEn nn1361 none
  let (c15_L, st) := aigOr st (pi 0) c15_1 none
  let (t15AB, st) := aigOr st t15A t15B none
  let (nt15AB, st) := aigInv st t15AB
  let (c15_R, st) := aigOr st nClkEn nt15AB none
  let (c15_M, st) := emitAnd st c15_L c15_R none
  let (_, st) := aigOrTree st [al, rst, c15_M] (some (po "po015"))
  let (optOh16, st) := aigOnehot6 st (pi 5) (pi 6) (pi 12) (pi 7) (pi 13) (pi 9)
  let (n1456_tail, st) := aigNorTree st [pi 5, pi 22, pi 11, pi 19]
  let (n1456, st) := aigAndTree st [zA, zC, zD_hi, n1456_tail] none
  let (n1505_a, st) := aigNorTree st [pi 17, pi 21, pi 8, pi 11]
  let (n1505_b, st) := aigNorTree st [pi 14, pi 10, pi 22]
  let (n1505, st) := aigAndTree st [clkEn, optOh16, n1352, n1505_a, n1505_b] none
  let (nn1456, st) := aigInv st n1456
  let (c16_1, st) := aigAndTree st [nn1456, ngD0, clkEn] none
  let (c16_L, st) := aigOr st (pi 1) c16_1 none
  let (nn1505, st) := aigInv st n1505
  let (c16_M, st) := emitAnd st c16_L nn1505 none
  let (_, st) := aigOrTree st [al, rst, c16_M] (some (po "po016"))
  ((optOh15, optOh16), st)

/-- Block 3: Byte-Controller 5-State One-Hot FSM (`11` outputs). -/
private def buildByteCtrl11 (po : String → Nat) (nrst_nal : Nat) (st : AigState) : AigState :=
  let bcS := [pi 26, pi 27, pi 53, pi 58, pi 85]
  let (dcntZ, st) := aigNorTree st [pi 39, pi 51, pi 52]
  let cack := pi 116; let cmdAck := pi 110
  let r95 := pi 95; let r96 := pi 96; let r97 := pi 97; let r100 := pi 100
  let (stIdle, st) := aigNorTree st bcS
  let (st0, st) := aigLocalOh st bcS 0
  let (st1, st) := aigLocalOh st bcS 1
  let (st2, st) := aigLocalOh st bcS 2
  let (st3, st) := aigLocalOh st bcS 3
  let (st4, st) := aigLocalOh st bcS 4
  let (stNz, st) := aigOrTree st [st0, st1, st2, st3, st4] none
  let (stAny, st) := aigOr st stIdle stNz none
  let (ncmdAck, st) := aigInv st cmdAck
  let (rAny, st) := aigOrTree st [r95, r97, r100] none
  let (go, st) := emitAnd st ncmdAck rAny none
  let (ngo, st) := aigInv st go
  let (ncack, st) := aigInv st cack
  let (hc1, st) := emitAnd st stIdle ngo none
  let (hc2, st) := emitAnd st stNz ncack none
  let (holdCmd, st) := aigOr st hc1 hc2 none
  let (nr95, st) := aigInv st r95
  let (nr96, st) := aigInv st r96
  let (nr100, st) := aigInv st r100
  let (idleRd, st) := aigAndTree st [stIdle, nr96, r100, ncmdAck] none
  let (idleWr, st) := aigAndTree st [stIdle, r95, nr96, nr100, ncmdAck] none
  let (idleStop, st) := aigAndTree st [stIdle, nr95, nr96, r97, nr100, ncmdAck] none
  let (idleStart, st) := aigAndTree st [stIdle, go, r96] none
  let (st3_stop, st) := aigAndTree st [st3, r97, cack] none
  let (goStop, st) := aigOr st idleStop st3_stop none
  let (ndcntZ, st) := aigInv st dcntZ
  let (grd0, st) := emitAnd st st0 ndcntZ none
  let (grd1, st) := emitAnd st st1 dcntZ none
  let (grd4, st) := emitAnd st st4 r100 none
  let (grdO, st) := aigOrTree st [grd0, grd1, grd4] none
  let (goRdC, st) := emitAnd st cack grdO none
  let (gwr0, st) := emitAnd st st0 dcntZ none
  let (gwr1, st) := emitAnd st st1 ndcntZ none
  let (gwr4, st) := emitAnd st st4 nr100 none
  let (gwrO, st) := aigOrTree st [gwr0, gwr1, gwr4] none
  let (goWrC, st) := emitAnd st cack gwrO none
  let (p40h, st) := emitAnd st (pi 25) holdCmd none
  let (p40o, st) := aigOrTree st [p40h, idleRd, goRdC] none
  let (_, st) := emitAnd st nrst_nal p40o (some (po "po040"))
  let (ncack_nd, st) := aigOr st ncack ndcntZ none
  let (p41m, st) := emitAnd st st0 ncack_nd none
  let (p41r, st) := aigAndTree st [st4, r100, cack] none
  let (p41o, st) := aigOrTree st [idleRd, p41m, p41r] none
  let (_, st) := emitAnd st nrst_nal p41o (some (po "po041"))
  let (p42m, st) := emitAnd st st1 ncack_nd none
  let (p42r, st) := aigAndTree st [st4, nr100, cack] none
  let (p42o, st) := aigOrTree st [idleWr, p42m, p42r] none
  let (_, st) := emitAnd st nrst_nal p42o (some (po "po042"))
  let (p43h, st) := emitAnd st (pi 28) holdCmd none
  let (p43o, st) := aigOrTree st [p43h, idleWr, goWrC] none
  let (_, st) := emitAnd st nrst_nal p43o (some (po "po043"))
  let (p44h, st) := emitAnd st (pi 29) holdCmd none
  let (p44o, st) := aigOr st p44h goStop none
  let (_, st) := emitAnd st nrst_nal p44o (some (po "po044"))
  let (p68r, st) := emitAnd st st2 ncack none
  let (p68o, st) := aigOr st goStop p68r none
  let (_, st) := emitAnd st nrst_nal p68o (some (po "po068"))
  let (s0Cack, st) := emitAnd st st0 cack none
  let (s3Cack, st) := emitAnd st st3 cack none
  let (p94_cack, st) := aigOr st (pi 94) cack none
  let (p71a, st) := emitAnd st st3 p94_cack none
  let (nst3, st) := aigInv st st3
  let (ns0Cack, st) := aigInv st s0Cack
  let (p71b1, st) := emitAnd st s0Cack (pi 94) none
  let (p71b2, st) := emitAnd st ns0Cack (pi 37) none
  let (p71bo, st) := aigOr st p71b1 p71b2 none
  let (p71b, st) := emitAnd st nst3 p71bo none
  let (p71o, st) := aigOr st p71a p71b none
  let (_, st) := aigAndTree st [nrst_nal, stAny, p71o] (some (po "po071"))
  let (ns3Cack, st) := aigInv st s3Cack
  let (p72a, st) := emitAnd st s3Cack (pi 60) none
  let (p72b, st) := emitAnd st ns3Cack (pi 57) none
  let (p72o, st) := aigOr st p72a p72b none
  let (_, st) := aigAndTree st [nrst_nal, stAny, p72o] (some (po "po072"))
  let (st01, st) := aigOr st st0 st1 none
  let (p73a, st) := aigAndTree st [st01, dcntZ, cack] none
  let (p73b, st) := emitAnd st st3 ncack none
  let (p73o, st) := aigOr st p73a p73b none
  let (_, st) := emitAnd st nrst_nal p73o (some (po "po073"))
  let (p74h, st) := emitAnd st (pi 59) holdCmd none
  let (p74o, st) := aigOr st p74h idleStart none
  let (_, st) := emitAnd st nrst_nal p74o (some (po "po074"))
  let (p100r, st) := emitAnd st st4 ncack none
  let (p100o, st) := aigOr st idleStart p100r none
  let (_, st) := emitAnd st nrst_nal p100o (some (po "po100"))
  st

/-- Block 4: Command Register Update (`4` outputs). -/
private def buildCrReg4 (po : String → Nat) (nrst nal : Nat) (st : AigState) : AigState :=
  let (ncmdAck, st) := aigInv st (pi 110)
  let (wacc, st) := aigAndTree st [pi 131, pi 132, pi 133] none
  let (np137, st) := aigInv st (pi 137)
  let (np136, st) := aigInv st (pi 136)
  let (crAddrEn, st) := aigAndTree st [pi 138, np137, np136, pi 82] none
  let (crWrR, st) := aigAndTree st [nrst, wacc, crAddrEn] none
  let (nwacc, st) := aigInv st wacc
  let (ncrAddrEn, st) := aigInv st crAddrEn
  let (ck1, st) := aigAndTree st [nwacc, nal, ncmdAck] none
  let (ck2, st) := emitAnd st wacc ncrAddrEn none
  let (cko, st) := aigOr st ck1 ck2 none
  let (crKeepR, st) := emitAnd st nrst cko none
  let crSpecs : List (String × Nat × Nat) :=
    [ ("po110", pi 95, pi 143), ("po111", pi 96, pi 146),
      ("po112", pi 97, pi 145), ("po115", pi 100, pi 144) ]
  crSpecs.foldl (fun st (pon, oldB, wdB) =>
    let (tK, st) := emitAnd st crKeepR oldB none
    let (tW, st) := emitAnd st crWrR wdB none
    let (_, st) := aigOr st tK tW (some (po pon))
    st) st

/-- Block 5: 8-to-1 Wishbone Readback Mux (`8` outputs) with shared 3-to-8 decoder. -/
private def buildWbRdMux8 (po : String → Nat) (st : AigState) : AigState :=
  let a0 := pi 136; let a1 := pi 137; let a2 := pi 138
  let (na0, st) := aigInv st a0
  let (na1, st) := aigInv st a1
  let (na2, st) := aigInv st a2
  let (a00, st) := emitAnd st na0 na1 none
  let (a10, st) := emitAnd st a0 na1 none
  let (a01, st) := emitAnd st na0 a1 none
  let (a11, st) := emitAnd st a0 a1 none
  let (sel0, st) := emitAnd st a00 na2 none
  let (sel1, st) := emitAnd st a10 na2 none
  let (sel2, st) := emitAnd st a01 na2 none
  let (sel3, st) := emitAnd st a11 na2 none
  let (sel4, st) := emitAnd st a00 a2 none
  let (sel5, st) := emitAnd st a10 a2 none
  let (sel6, st) := emitAnd st a01 a2 none
  let sels := [sel0, sel1, sel2, sel3, sel4, sel5, sel6]
  let wbSpecs : List (String × List (Nat × Nat × Bool)) :=
    [ ("po098", [(0, pi 72, true), (1, pi 62, true), (2, pi 87, false), (3, pi 31, false), (4, pi 119, false), (5, pi 89, false), (6, pi 115, true)]),
      ("po116", [(0, pi 77, true), (1, pi 65, true), (2, pi 82, false), (3, pi 37, false), (4, pi 124, false), (5, pi 93, false), (6, pi 96, false)]),
      ("po117", [(0, pi 66, true), (1, pi 69, true), (2, pi 79, false), (3, pi 34, false), (5, pi 91, false), (6, pi 95, false)]),
      ("po118", [(0, pi 74, true), (1, pi 63, true), (2, pi 78, false), (3, pi 33, false), (5, pi 90, false), (6, pi 94, false)]),
      ("po119", [(0, pi 73, true), (1, pi 68, true), (2, pi 84, false), (3, pi 32, false), (5, pi 99, false), (6, pi 112, true)]),
      ("po120", [(0, pi 75, true), (1, pi 70, true), (2, pi 80, false), (3, pi 35, false), (4, pi 125, false), (5, pi 92, false), (6, pi 100, false)]),
      ("po122", [(0, pi 76, true), (1, pi 71, true), (2, pi 81, false), (3, pi 36, false), (4, pi 23, false), (5, pi 98, false), (6, pi 97, false)]),
      ("po123", [(0, pi 67, true), (1, pi 64, true), (2, pi 86, false), (3, pi 30, false), (4, pi 120, false), (5, pi 88, false), (6, pi 111, false)]) ]
  wbSpecs.foldl (fun st (pon, entries) =>
    let (termsRev, st) := entries.foldl (fun (acc, st) (sIdx, dNet, invPol) =>
      let (lit, st) := if invPol then aigInv st dNet else (dNet, st)
      let (t, st) := emitAnd st (sels.getD sIdx 0) lit none
      (t :: acc, st)) ([], st)
    let (_, st) := aigOrTree st termsRev.reverse (some (po pon))
    st) st

private def buildI2cOptBlocks (m : YosysModule) : (Nat × Nat) × List Cell :=
  let po (name : String) : Nat := findPortNet m.outputPorts name
  let st : AigState := { nextId := m.nextFreeBitId, cellIdx := 0, cellsRev := [], invCache := [] }
  let rst := pi 129; let al := pi 3
  let (nrst, st) := aigInv st rst
  let (nal, st) := aigInv st al
  let (nrst_nal, st) := emitAnd st nrst nal none
  let st := buildCounter16 po rst nrst st
  let (ohPair, st) := buildBitFsm20 po rst al nrst nrst_nal st
  let st := buildByteCtrl11 po nrst_nal st
  let st := buildCrReg4 po nrst nal st
  let st := buildWbRdMux8 po st
  (ohPair, st.cellsRev.reverse)

/-- Mark all original cells reachable backwards from untouched output nets. -/
private def markReachable (depth : Nat) (tr : BitTrie (Option Cell)) :
    Nat → List Bit → BitTrie Bool → BitTrie Bool
  | 0, _, vis => vis
  | _, [], vis => vis
  | fuel + 1, b :: work, vis =>
    match b with
    | .net nid =>
      if vis.getD false depth nid then
        markReachable depth tr fuel work vis
      else
        let vis' := vis.set false depth nid true
        match tr.getD none depth nid with
        | none => markReachable depth tr fuel work vis'
        | some c =>
          markReachable depth tr fuel (combCellInBits c.spec ++ work) vis'
    | _ => markReachable depth tr fuel work vis

/-- Executable RTLIL optimization pass for EPFL `i2c`. -/
def optimizeEpflI2c (m : YosysModule) : YosysModule :=
  let tr := buildOutCellTrie 12 m.cells
  let untouchedRoots : List Bit := m.outputPorts.foldl (fun acc p =>
    if replacedOutNames.contains p.name then acc else p.bits ++ acc) []
  let keepTrie := markReachable 12 tr 8192 untouchedRoots .empty
  let keptCells : List Cell := m.cells.filter fun c =>
    match combCellOutBits c.spec with
    | [.net nid] => keepTrie.getD false 12 nid
    | _ => false
  let (_, newCells) := buildI2cOptBlocks m
  { m with
    cells    := sortCellsByName (keptCells ++ newCells)
    netnames := [] }

set_option maxRecDepth 65536 in
def epfl_i2c_opt : YosysModule :=
  yosys_eval% (optimizeEpflI2c epfl_i2c_base)

#guard epfl_i2c_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_i2c_opt == true
#guard moduleHasNoXZ epfl_i2c_opt == true
#guard epfl_i2c_opt.nextFreeBitId < 4096
#guard parseYosysModule epfl_i2c_opt.toJsonString "i2c" == .ok epfl_i2c_opt

/-! ## 3. Verified Topological Untouched-Cone Agreement Checker (Depth 12) -/

private theorem two_pow_12 : (2 : Nat) ^ 12 = 4096 := by decide

private def bitAgreed (agree : BitTrie Bool) : Bit → Bool
  | .zero => true
  | .one  => true
  | .net k => (2 ≤ k && k ≤ 148) || (k < 4096 && agree.getD false 12 k)
  | _ => false

private inductive Gate1 where
  | gNot (a : Bit) (y : Nat)
  | gAnd (a b : Bit) (y : Nat)
  | gOr  (a b : Bit) (y : Nat)

private def parseGate1 : CellSpec → Option Gate1
  | .unary .not false 1 1 [a] [.net y] => some (.gNot a y)
  | .binary .and false false 1 1 1 [a] [b] [.net y] => some (.gAnd a b y)
  | .binary .or  false false 1 1 1 [a] [b] [.net y] => some (.gOr a b y)
  | _ => none

private def gate1Valid (st : Nat → Bool) : Gate1 → Prop
  | .gNot a y   => st y = !evalBitAt st a
  | .gAnd a b y => st y = (evalBitAt st a && evalBitAt st b)
  | .gOr  a b y => st y = (evalBitAt st a || evalBitAt st b)

private theorem parseGate1_sound {c : Cell} {st : Nat → Bool}
    (hc : cellValid (fun _ => st) c) {g : Gate1} (hg : parseGate1 c.spec = some g) :
    gate1Valid st g := by
  cases hsp : c.spec with
  | unary op aS wA wY a y =>
    rw [hsp] at hg
    cases op <;> try (simp [parseGate1] at hg; done)
    cases aS <;> try (simp [parseGate1] at hg; done)
    cases wA with | zero => simp [parseGate1] at hg | succ w1 => cases w1 with | succ _ => simp [parseGate1] at hg | zero =>
    cases wY with | zero => simp [parseGate1] at hg | succ w2 => cases w2 with | succ _ => simp [parseGate1] at hg | zero =>
    cases a with | nil => simp [parseGate1] at hg | cons a0 as => cases as with | cons _ _ => simp [parseGate1] at hg | nil =>
    cases y with | nil => simp [parseGate1] at hg | cons y0 ys => cases ys with | cons _ _ => simp [parseGate1] at hg | nil =>
    cases y0 with | zero | one | x | z => simp [parseGate1] at hg | net yn =>
    simp [parseGate1] at hg; subst hg
    simpa [gate1Valid, evalBitAt] using valid_bit_not hc hsp 0
  | binary op aS bS wA wB wY a b y =>
    rw [hsp] at hg
    cases op <;> try (simp [parseGate1] at hg; done)
    · cases aS <;> try (simp [parseGate1] at hg; done)
      cases bS <;> try (simp [parseGate1] at hg; done)
      cases wA with | zero => simp [parseGate1] at hg | succ w1 => cases w1 with | succ _ => simp [parseGate1] at hg | zero =>
      cases wB with | zero => simp [parseGate1] at hg | succ w2 => cases w2 with | succ _ => simp [parseGate1] at hg | zero =>
      cases wY with | zero => simp [parseGate1] at hg | succ w3 => cases w3 with | succ _ => simp [parseGate1] at hg | zero =>
      cases a with | nil => simp [parseGate1] at hg | cons a0 as => cases as with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases b with | nil => simp [parseGate1] at hg | cons b0 bs => cases bs with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases y with | nil => simp [parseGate1] at hg | cons y0 ys => cases ys with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases y0 with | zero | one | x | z => simp [parseGate1] at hg | net yn =>
      simp [parseGate1] at hg; subst hg
      simpa [gate1Valid, evalBitAt] using valid_bit_and hc hsp 0
    · cases aS <;> try (simp [parseGate1] at hg; done)
      cases bS <;> try (simp [parseGate1] at hg; done)
      cases wA with | zero => simp [parseGate1] at hg | succ w1 => cases w1 with | succ _ => simp [parseGate1] at hg | zero =>
      cases wB with | zero => simp [parseGate1] at hg | succ w2 => cases w2 with | succ _ => simp [parseGate1] at hg | zero =>
      cases wY with | zero => simp [parseGate1] at hg | succ w3 => cases w3 with | succ _ => simp [parseGate1] at hg | zero =>
      cases a with | nil => simp [parseGate1] at hg | cons a0 as => cases as with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases b with | nil => simp [parseGate1] at hg | cons b0 bs => cases bs with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases y with | nil => simp [parseGate1] at hg | cons y0 ys => cases ys with | cons _ _ => simp [parseGate1] at hg | nil =>
      cases y0 with | zero | one | x | z => simp [parseGate1] at hg | net yn =>
      simp [parseGate1] at hg; subst hg
      simpa [gate1Valid, evalBitAt] using valid_bit_or hc hsp 0
  | _ => rw [hsp] at hg; simp [parseGate1] at hg

private def checkUntouchedStep (trB trO : BitTrie (Option Cell))
    (agree : BitTrie Bool) (nid : Nat) : Option (BitTrie Bool) :=
  if nid < 4096 then
    match trB.getD none 12 nid, trO.getD none 12 nid with
    | some cB, some cO =>
      match parseGate1 cB.spec, parseGate1 cO.spec with
      | some (.gNot aB nB), some (.gNot aO nO) =>
        if nB == nid && nO == nid && aB == aO && bitAgreed agree aB then
          some (agree.set false 12 nid true)
        else none
      | some (.gAnd aB bB nB), some (.gAnd aO bO nO) =>
        if nB == nid && nO == nid && aB == aO && bB == bO &&
           bitAgreed agree aB && bitAgreed agree bB then
          some (agree.set false 12 nid true)
        else none
      | some (.gOr aB bB nB), some (.gOr aO bO nO) =>
        if nB == nid && nO == nid && aB == aO && bB == bO &&
           bitAgreed agree aB && bitAgreed agree bB then
          some (agree.set false 12 nid true)
        else none
      | _, _ => none
    | _, _ => none
  else none

private def runUntouchedAgree (trB trO : BitTrie (Option Cell))
    (nids : List Nat) (agree : BitTrie Bool) : Option (BitTrie Bool) :=
  nids.foldlM (checkUntouchedStep trB trO) agree

private theorem bitAgreed_sound {st₁ st₂ : Nat → Bool} {agree : BitTrie Bool}
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → st₁ x = st₂ x)
    (hAg : ∀ k < 4096, agree.getD false 12 k = true → st₁ k = st₂ k)
    {b : Bit} (hb : bitAgreed agree b = true) :
    evalBitAt st₁ b = evalBitAt st₂ b := by
  cases b with
  | zero => rfl
  | one  => rfl
  | x | z => simp [bitAgreed] at hb
  | net k =>
    simp only [bitAgreed, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hb
    rcases hb with ⟨hlo, hhi⟩ | ⟨hlt, hmem⟩
    · apply hPI k hlo hhi
    · apply hAg k hlt hmem

private theorem agree_update_sound {st₁ st₂ : Nat → Bool} {agree : BitTrie Bool}
    {nid : Nat} (hNid : nid < 4096)
    (hAg : ∀ k < 4096, agree.getD false 12 k = true → st₁ k = st₂ k)
    (hEq : st₁ nid = st₂ nid) :
    ∀ k < 4096, (agree.set false 12 nid true).getD false 12 k = true → st₁ k = st₂ k := by
  intro k hK hk
  by_cases hkn : k = nid
  · subst hkn; apply hEq
  · rw [BitTrie.getD_set_ne false 12 agree nid k true (by rw [two_pow_12]; apply hNid)
          (by rw [two_pow_12]; apply hK) (Ne.symm hkn)] at hk
    apply hAg k hK hk

private theorem bit_eq_of_beq {a b : Bit} (h : (a == b) = true) : a = b := by
  cases a <;> cases b
  all_goals first
    | rfl
    | cases h
    | (rename_i m n; have hmn : (m == n) = true := h; simp [beq_iff_eq.mp hmn])

private theorem checkUntouchedStep_sound {mB mO : YosysModule}
    {st₁ st₂ : Nat → Bool}
    (hvB : mB.valid (fun _ => st₁)) (hvO : mO.valid (fun _ => st₂))
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → st₁ x = st₂ x)
    {agree agree' : BitTrie Bool} {nid : Nat}
    (hAg : ∀ k < 4096, agree.getD false 12 k = true → st₁ k = st₂ k)
    (hStep : checkUntouchedStep (buildOutCellTrie 12 mB.cells)
               (buildOutCellTrie 12 mO.cells) agree nid = some agree') :
    ∀ k < 4096, agree'.getD false 12 k = true → st₁ k = st₂ k := by
  simp only [checkUntouchedStep] at hStep
  split at hStep
  · next hNid =>
    cases hgB : (buildOutCellTrie 12 mB.cells).getD none 12 nid with
    | none => rw [hgB] at hStep; cases hStep
    | some cB =>
      cases hgO : (buildOutCellTrie 12 mO.cells).getD none 12 nid with
      | none => rw [hgB, hgO] at hStep; cases hStep
      | some cO =>
        rw [hgB, hgO] at hStep; dsimp only at hStep
        have hcB := outCellTrie_valid hvB hgB
        have hcO := outCellTrie_valid hvO hgO
        cases hpB : parseGate1 cB.spec with
        | none => rw [hpB] at hStep; cases hStep
        | some gB =>
          cases hpO : parseGate1 cO.spec with
          | none => rw [hpB, hpO] at hStep; cases gB <;> cases hStep
          | some gO =>
            rw [hpB, hpO] at hStep
            have eB := parseGate1_sound hcB hpB
            have eO := parseGate1_sound hcO hpO
            cases gB <;> cases gO <;> try (dsimp only at hStep; cases hStep)
            · simp only [gate1Valid] at hStep eB eO; split at hStep
              · next hC =>
                simp only [Option.some.injEq] at hStep; subst hStep
                simp only [Bool.and_eq_true, beq_iff_eq] at hC
                obtain ⟨⟨⟨hNB, hNO⟩, hAeq⟩, hAgA⟩ := hC
                cases hNB; cases hNO
                have hA := bit_eq_of_beq hAeq; subst hA
                apply agree_update_sound hNid hAg
                rw [eB, eO, bitAgreed_sound hPI hAg hAgA]
              · cases hStep
            · simp only [gate1Valid] at hStep eB eO; split at hStep
              · next hC =>
                simp only [Option.some.injEq] at hStep; subst hStep
                simp only [Bool.and_eq_true, beq_iff_eq] at hC
                obtain ⟨⟨⟨⟨⟨hNB, hNO⟩, hAeq⟩, hBeq⟩, hAgA⟩, hAgB⟩ := hC
                cases hNB; cases hNO
                have hA := bit_eq_of_beq hAeq; have hB := bit_eq_of_beq hBeq; subst hA; subst hB
                apply agree_update_sound hNid hAg
                rw [eB, eO, bitAgreed_sound hPI hAg hAgA, bitAgreed_sound hPI hAg hAgB]
              · cases hStep
            · simp only [gate1Valid] at hStep eB eO; split at hStep
              · next hC =>
                simp only [Option.some.injEq] at hStep; subst hStep
                simp only [Bool.and_eq_true, beq_iff_eq] at hC
                obtain ⟨⟨⟨⟨⟨hNB, hNO⟩, hAeq⟩, hBeq⟩, hAgA⟩, hAgB⟩ := hC
                cases hNB; cases hNO
                have hA := bit_eq_of_beq hAeq; have hB := bit_eq_of_beq hBeq; subst hA; subst hB
                apply agree_update_sound hNid hAg
                rw [eB, eO, bitAgreed_sound hPI hAg hAgA, bitAgreed_sound hPI hAg hAgB]
              · cases hStep
  · cases hStep

private theorem runUntouchedAgree_sound {mB mO : YosysModule}
    {st₁ st₂ : Nat → Bool}
    (hvB : mB.valid (fun _ => st₁)) (hvO : mO.valid (fun _ => st₂))
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → st₁ x = st₂ x)
    (nids : List Nat) {agree agree' : BitTrie Bool}
    (hAg : ∀ k < 4096, agree.getD false 12 k = true → st₁ k = st₂ k)
    (hRun : runUntouchedAgree (buildOutCellTrie 12 mB.cells)
              (buildOutCellTrie 12 mO.cells) nids agree = some agree') :
    ∀ k < 4096, agree'.getD false 12 k = true → st₁ k = st₂ k := by
  induction nids generalizing agree with
  | nil => simp [runUntouchedAgree] at hRun; subst hRun; apply hAg
  | cons nid rest ih =>
    simp only [runUntouchedAgree, List.foldlM_cons] at hRun
    cases hs : checkUntouchedStep (buildOutCellTrie 12 mB.cells)
                  (buildOutCellTrie 12 mO.cells) agree nid with
    | none => simp [hs] at hRun
    | some mid =>
      simp only [hs, bind, Option.bind] at hRun
      apply ih (checkUntouchedStep_sound hvB hvO hPI hAg hs) hRun

/-! ## 4. Verified OR-Mask Propagation & Certificate-Guided Leaf Evaluator (`BnbCert`) -/

private def maskOr (st : Nat → Bool) (baseBits : List Nat) (mask : Nat) : Bool :=
  (List.range baseBits.length).any fun i => mask.testBit i && st (baseBits.getD i 0)

private theorem maskOr_zero (st : Nat → Bool) (baseBits : List Nat) :
    maskOr st baseBits 0 = false := by
  simp [maskOr]

private theorem maskOr_congr {st₁ st₂ : Nat → Bool} {baseBits : List Nat}
    (h : ∀ i < baseBits.length, st₁ (baseBits.getD i 0) = st₂ (baseBits.getD i 0))
    (mask : Nat) :
    maskOr st₁ baseBits mask = maskOr st₂ baseBits mask := by
  simp only [maskOr]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true]
  constructor
  · rintro ⟨i, hi, hm, hs⟩; refine ⟨i, hi, hm, ?_⟩; rw [← h i hi]; apply hs
  · rintro ⟨i, hi, hm, hs⟩; refine ⟨i, hi, hm, ?_⟩; rw [h i hi]; apply hs

private theorem maskOr_or (st : Nat → Bool) (baseBits : List Nat) (m₁ m₂ : Nat) :
    maskOr st baseBits (m₁ ||| m₂) = (maskOr st baseBits m₁ || maskOr st baseBits m₂) := by
  apply Bool.eq_iff_iff.mpr
  simp only [maskOr, List.any_eq_true, List.mem_range, Bool.or_eq_true, Bool.and_eq_true,
             Nat.testBit_or]
  grind

private theorem testBit_one_shiftLeft (idx i : Nat) :
    (1 <<< idx).testBit i = decide (i = idx) := by
  rw [Nat.testBit_shiftLeft]
  by_cases hle : idx ≤ i
  · simp only [ge_iff_le, hle, decide_true, Bool.true_and]
    cases hsub : i - idx with
    | zero => have heq : i = idx := by omega
              simp [heq]
    | succ m => have hne : i ≠ idx := by omega
                simp [hne, Nat.testBit_succ]
  · have hne : i ≠ idx := by omega
    simp [ge_iff_le, hle, hne]

private theorem maskOr_singleton (st : Nat → Bool) (baseBits : List Nat) (idx : Nat)
    (hidx : idx < baseBits.length) :
    maskOr st baseBits (1 <<< idx) = st (baseBits.getD idx 0) := by
  apply Bool.eq_iff_iff.mpr
  simp only [maskOr, List.any_eq_true, List.mem_range, Bool.and_eq_true, testBit_one_shiftLeft,
             decide_eq_true_eq]
  constructor
  · rintro ⟨i, _, rfl, hs⟩; apply hs
  · intro hs; refine ⟨idx, hidx, rfl, hs⟩

private theorem maskOr_sub_true {st : Nat → Bool} {baseBits : List Nat} {sub sup : Nat}
    (hSub : (sub &&& sup) = sub) (hTrue : maskOr st baseBits sub = true) :
    maskOr st baseBits sup = true := by
  simp only [maskOr, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hTrue ⊢
  obtain ⟨i, hi, htb, hs⟩ := hTrue
  refine ⟨i, hi, ?_, hs⟩
  have hAnd : (sub &&& sup).testBit i = true := by rw [hSub]; apply htb
  rw [Nat.testBit_and, Bool.and_eq_true] at hAnd
  apply hAnd.2

private def evalAtomsFold (atoms : List (Nat × Bool)) (m : Nat) (acc : Nat × Bool) : Nat × Bool :=
  atoms.foldl (fun (cov, val) (am, av) =>
    if (am &&& m) == am then (cov ||| am, val || av) else (cov, val)) acc

private theorem evalAtomsFold_sound {st : Nat → Bool} {baseBits : List Nat}
    (atoms : List (Nat × Bool)) (m : Nat) (acc : Nat × Bool)
    (hAtoms : ∀ p ∈ atoms, maskOr st baseBits p.1 = p.2)
    (hCov : maskOr st baseBits acc.1 = acc.2)
    (hSub : (acc.1 &&& m) = acc.1) :
    maskOr st baseBits (evalAtomsFold atoms m acc).1 = (evalAtomsFold atoms m acc).2 ∧
    ((evalAtomsFold atoms m acc).1 &&& m) = (evalAtomsFold atoms m acc).1 := by
  induction atoms generalizing acc with
  | nil => refine ⟨hCov, hSub⟩
  | cons p rest ih =>
    rcases p with ⟨am, av⟩
    simp only [evalAtomsFold, List.foldl_cons]
    have hp : maskOr st baseBits am = av := hAtoms (am, av) (List.mem_cons_self ..)
    have hRest : ∀ q ∈ rest, maskOr st baseBits q.1 = q.2 :=
      fun q hq => hAtoms q (List.mem_cons_of_mem _ hq)
    split
    · next hEq =>
      have hamSub : (am &&& m) = am := beq_iff_eq.mp hEq
      apply ih _ hRest
      · simp only [maskOr_or, hCov, hp]
      · apply Nat.eq_of_testBit_eq
        intro k
        have h1 := congrArg (fun n => n.testBit k) hSub
        have h2 := congrArg (fun n => n.testBit k) hamSub
        simp only [Nat.testBit_and, Nat.testBit_or] at h1 h2 ⊢
        grind
    · apply ih acc hRest hCov hSub

private theorem evalAtoms_exact_or_sc {st : Nat → Bool} {baseBits : List Nat}
    {atoms : List (Nat × Bool)} {m : Nat}
    (hAtoms : ∀ p ∈ atoms, maskOr st baseBits p.1 = p.2) :
    ((evalAtomsFold atoms m (0, false)).1 = m →
      maskOr st baseBits m = (evalAtomsFold atoms m (0, false)).2) ∧
    ((evalAtomsFold atoms m (0, false)).2 = true →
      maskOr st baseBits m = true) := by
  have ⟨h1, h2⟩ := evalAtomsFold_sound atoms m (0, false) hAtoms (maskOr_zero st baseBits) (by simp)
  constructor
  · intro hEq; conv_lhs => rw [← hEq]; apply h1
  · intro hVal; rw [hVal] at h1; apply maskOr_sub_true h2 h1

private def initOrMaskAux : Nat → List Nat → BitTrie (Option (Nat × Bool)) → BitTrie (Option (Nat × Bool))
  | _, [], tr => tr
  | idx, b :: bs, tr => initOrMaskAux (idx + 1) bs (tr.set none 12 b (some (1 <<< idx, false)))

private def initOrMaskTrie (baseBits : List Nat) : BitTrie (Option (Nat × Bool)) :=
  initOrMaskAux 0 baseBits .empty

private def propOrStep (tr : BitTrie (Option Cell))
    (om : BitTrie (Option (Nat × Bool))) (nid : Nat) : BitTrie (Option (Nat × Bool)) :=
  if nid < 4096 then
    match om.getD none 12 nid with
    | some _ => om
    | none =>
      match tr.getD none 12 nid with
      | none => om
      | some c =>
        match c.spec with
        | .unary .not false 1 1 [.net a] [.net nid'] =>
          if nid' == nid && a < 4096 then
            match om.getD none 12 a with
            | some (m, inv) => om.set none 12 nid (some (m, !inv))
            | none => om
          else om
        | .binary .and false false 1 1 1 [.net a] [.net b] [.net nid'] =>
          if nid' == nid && a < 4096 && b < 4096 then
            match om.getD none 12 a, om.getD none 12 b with
            | some (m₁, true), some (m₂, true) => om.set none 12 nid (some (m₁ ||| m₂, true))
            | _, _ => om
          else om
        | .binary .or false false 1 1 1 [.net a] [.net b] [.net nid'] =>
          if nid' == nid && a < 4096 && b < 4096 then
            match om.getD none 12 a, om.getD none 12 b with
            | some (m₁, false), some (m₂, false) => om.set none 12 nid (some (m₁ ||| m₂, false))
            | _, _ => om
          else om
        | _ => om
  else om

private def buildOrMaskTrie (tr : BitTrie (Option Cell))
    (baseBits : List Nat) (topo : List Nat) : BitTrie (Option (Nat × Bool)) :=
  topo.foldl (propOrStep tr) (initOrMaskTrie baseBits)

private theorem om_update_sound {st : Nat → Bool} {baseBits : List Nat}
    {om : BitTrie (Option (Nat × Bool))} {nid m : Nat} {inv : Bool}
    (hNid : nid < 4096)
    (hOm : ∀ k < 4096, ∀ mk invk, om.getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk))
    (hVal : st nid = (maskOr st baseBits m ^^ inv)) :
    ∀ k < 4096, ∀ mk invk,
      (om.set none 12 nid (some (m, inv))).getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk) := by
  intro k hK mk invk hg
  by_cases hkn : k = nid
  · subst hkn
    rw [BitTrie.getD_set_self] at hg
    simp only [Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    apply hVal
  · rw [BitTrie.getD_set_ne none 12 om nid k (some (m, inv))
          (by rw [two_pow_12]; apply hNid) (by rw [two_pow_12]; apply hK) (Ne.symm hkn)] at hg
    apply hOm k hK mk invk hg

private theorem initOrMaskTrie_sound (st : Nat → Bool) (baseBits : List Nat)
    (hBound : ∀ b ∈ baseBits, b < 4096) :
    ∀ k < 4096, ∀ m inv,
      (initOrMaskTrie baseBits).getD none 12 k = some (m, inv) →
      st k = (maskOr st baseBits m ^^ inv) := by
  have hAux : ∀ (xs : List Nat) (idx : Nat) (acc : BitTrie (Option (Nat × Bool))),
      (∀ k < 4096, ∀ m inv, acc.getD none 12 k = some (m, inv) → st k = (maskOr st baseBits m ^^ inv)) →
      (∀ j < xs.length, idx + j < baseBits.length ∧ baseBits.getD (idx + j) 0 = xs.getD j 0 ∧ xs.getD j 0 < 4096) →
      ∀ k < 4096, ∀ m inv,
        (initOrMaskAux idx xs acc).getD none 12 k = some (m, inv) →
        st k = (maskOr st baseBits m ^^ inv) := by
    intro xs
    induction xs with
    | nil => intro idx acc hAcc _ k hK m inv hg; apply hAcc k hK m inv hg
    | cons b rest ih =>
      intro idx acc hAcc hP k hK m inv hg
      simp only [initOrMaskAux] at hg
      have ⟨hIdx, hGet, hLt⟩ := hP 0 (by simp)
      simp only [Nat.add_zero, List.getD_cons_zero] at hIdx hGet hLt
      apply ih (idx + 1) _ (om_update_sound hLt hAcc (by rw [Bool.xor_false, maskOr_singleton st baseBits idx hIdx, hGet]))
        (fun j hj => by
          have := hP (j + 1) (by simp; omega)
          simpa [show idx + (j + 1) = idx + 1 + j by omega, List.getD_cons_succ] using this)
        k hK m inv hg
  apply hAux baseBits 0 .empty
  · intro k _ m inv h; simp [BitTrie.getD_empty] at h
  · intro j hj
    refine ⟨by omega, by simp, ?_⟩
    apply hBound (baseBits.getD j 0)
    simp [List.getD, hj]

private theorem propOrStep_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) (baseBits : List Nat)
    {om : BitTrie (Option (Nat × Bool))} (nid : Nat)
    (hOm : ∀ k < 4096, ∀ mk invk, om.getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk)) :
    ∀ k < 4096, ∀ mk invk,
      (propOrStep (buildOutCellTrie 12 m.cells) om nid).getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk) := by
  intro k hK mk invk hgk
  simp only [propOrStep] at hgk
  split at hgk
  · next hNid =>
    cases ho : om.getD none 12 nid with
    | some _ => rw [ho] at hgk; apply hOm k hK mk invk hgk
    | none =>
      rw [ho] at hgk; dsimp only at hgk
      cases hc : (buildOutCellTrie 12 m.cells).getD none 12 nid with
      | none => rw [hc] at hgk; apply hOm k hK mk invk hgk
      | some c =>
        rw [hc] at hgk; dsimp only at hgk
        have hcv := outCellTrie_valid hv hc
        cases hsp : c.spec with
        | unary op aS wA wY a y =>
          rw [hsp] at hgk
          cases op <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
          cases aS <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
          cases wA with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wA' =>
          cases wA' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
          cases wY with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wY' =>
          cases wY' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
          cases a with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons a0 as =>
          cases as with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
          cases a0 with
          | net an =>
            cases y with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons y0 ys =>
            cases ys with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
            cases y0 with
            | net nid' =>
              simp only at hgk; split at hgk
              · next hCond =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                obtain ⟨hEqN, hAnLt⟩ := hCond; subst hEqN
                cases ha : om.getD none 12 an with
                | none => rw [ha] at hgk; apply hOm k hK mk invk hgk
                | some pa =>
                  rcases pa with ⟨ma, inva⟩
                  rw [ha] at hgk; dsimp only at hgk
                  apply om_update_sound hNid hOm _ k hK mk invk hgk
                  have eNot := valid_bit_not hcv hsp 0
                  simp only [evalBitAt] at eNot
                  rw [eNot, hOm an hAnLt ma inva ha]
                  cases maskOr st baseBits ma <;> cases inva <;> rfl
              · apply hOm k hK mk invk hgk
            | _ => simp at hgk; apply hOm k hK mk invk hgk
          | _ => simp at hgk; apply hOm k hK mk invk hgk
        | binary op aS bS wA wB wY a b y =>
          rw [hsp] at hgk
          cases op <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
          · -- and
            cases aS <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
            cases bS <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
            cases wA with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wA' =>
            cases wA' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases wB with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wB' =>
            cases wB' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases wY with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wY' =>
            cases wY' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases a with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons a0 as =>
            cases as with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
            cases a0 with
            | net an =>
              cases b with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons b0 bs =>
              cases bs with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
              cases b0 with
              | net bn =>
                cases y with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons y0 ys =>
                cases ys with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
                cases y0 with
                | net nid' =>
                  simp only at hgk; split at hgk
                  · next hCond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                    obtain ⟨⟨hEqN, hAnLt⟩, hBnLt⟩ := hCond; subst hEqN
                    cases ha : om.getD none 12 an with
                    | none => rw [ha] at hgk; apply hOm k hK mk invk hgk
                    | some pa =>
                      rcases pa with ⟨ma, inva⟩
                      cases hb : om.getD none 12 bn with
                      | none =>
                        rw [ha, hb] at hgk
                        cases inva <;> (dsimp only at hgk; apply hOm k hK mk invk hgk)
                      | some pb =>
                        rcases pb with ⟨mb, invb⟩
                        rw [ha, hb] at hgk
                        cases inva <;> cases invb <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
                        dsimp only at hgk
                        apply om_update_sound hNid hOm _ k hK mk invk hgk
                        have eAnd := valid_bit_and hcv hsp 0
                        simp only [evalBitAt] at eAnd
                        rw [eAnd, hOm an hAnLt ma true ha, hOm bn hBnLt mb true hb, maskOr_or]
                        cases maskOr st baseBits ma <;> cases maskOr st baseBits mb <;> rfl
                  · apply hOm k hK mk invk hgk
                | _ => simp at hgk; apply hOm k hK mk invk hgk
              | _ => simp at hgk; apply hOm k hK mk invk hgk
            | _ => simp at hgk; apply hOm k hK mk invk hgk
          · -- or
            cases aS <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
            cases bS <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
            cases wA with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wA' =>
            cases wA' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases wB with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wB' =>
            cases wB' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases wY with | zero => simp at hgk; apply hOm k hK mk invk hgk | succ wY' =>
            cases wY' with | succ _ => simp at hgk; apply hOm k hK mk invk hgk | zero =>
            cases a with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons a0 as =>
            cases as with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
            cases a0 with
            | net an =>
              cases b with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons b0 bs =>
              cases bs with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
              cases b0 with
              | net bn =>
                cases y with | nil => simp at hgk; apply hOm k hK mk invk hgk | cons y0 ys =>
                cases ys with | cons _ _ => simp at hgk; apply hOm k hK mk invk hgk | nil =>
                cases y0 with
                | net nid' =>
                  simp only at hgk; split at hgk
                  · next hCond =>
                    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hCond
                    obtain ⟨⟨hEqN, hAnLt⟩, hBnLt⟩ := hCond; subst hEqN
                    cases ha : om.getD none 12 an with
                    | none => rw [ha] at hgk; apply hOm k hK mk invk hgk
                    | some pa =>
                      rcases pa with ⟨ma, inva⟩
                      cases hb : om.getD none 12 bn with
                      | none =>
                        rw [ha, hb] at hgk
                        cases inva <;> (dsimp only at hgk; apply hOm k hK mk invk hgk)
                      | some pb =>
                        rcases pb with ⟨mb, invb⟩
                        rw [ha, hb] at hgk
                        cases inva <;> cases invb <;> try (dsimp only at hgk; apply hOm k hK mk invk hgk)
                        dsimp only at hgk
                        apply om_update_sound hNid hOm _ k hK mk invk hgk
                        have eOr := valid_bit_or hcv hsp 0
                        simp only [evalBitAt] at eOr
                        rw [eOr, hOm an hAnLt ma false ha, hOm bn hBnLt mb false hb, maskOr_or]
                        cases maskOr st baseBits ma <;> cases maskOr st baseBits mb <;> rfl
                  · apply hOm k hK mk invk hgk
                | _ => simp at hgk; apply hOm k hK mk invk hgk
              | _ => simp at hgk; apply hOm k hK mk invk hgk
            | _ => simp at hgk; apply hOm k hK mk invk hgk
        | _ => rw [hsp] at hgk; apply hOm k hK mk invk hgk
  · apply hOm k hK mk invk hgk

private theorem buildOrMaskTrie_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) (baseBits topo : List Nat)
    (hBase : ∀ b ∈ baseBits, b < 4096) :
    ∀ k < 4096, ∀ mk invk,
      (buildOrMaskTrie (buildOutCellTrie 12 m.cells) baseBits topo).getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk) := by
  have hFold : ∀ (xs : List Nat) (acc : BitTrie (Option (Nat × Bool))),
      (∀ k < 4096, ∀ mk invk, acc.getD none 12 k = some (mk, invk) → st k = (maskOr st baseBits mk ^^ invk)) →
      ∀ k < 4096, ∀ mk invk,
        (xs.foldl (propOrStep (buildOutCellTrie 12 m.cells)) acc).getD none 12 k = some (mk, invk) →
        st k = (maskOr st baseBits mk ^^ invk) := by
    intro xs
    induction xs with
    | nil => intro acc hAcc k hK mk invk hg; apply hAcc k hK mk invk hg
    | cons nid rest ih =>
      intro acc hAcc k hK mk invk hg
      simp only [List.foldl_cons] at hg
      apply ih _ (propOrStep_sound hv baseBits nid hAcc) k hK mk invk hg
  apply hFold topo (initOrMaskTrie baseBits) (initOrMaskTrie_sound st baseBits hBase)

/-! ### Fast Leaf-Only Short-Circuit Evaluator (`evalVal`) & Decision-Tree Certificate (`BnbCert`) -/

private def lookupPin : List (Nat × Bool) → Nat → Option Bool
  | [], _ => none
  | (k, v) :: rest, x => if k == x then some v else lookupPin rest x

private theorem lookupPin_sound {st : Nat → Bool} {pin : List (Nat × Bool)}
    (hPin : ∀ p ∈ pin, st p.1 = p.2) {x : Nat} {v : Bool} (h : lookupPin pin x = some v) :
    st x = v := by
  induction pin with
  | nil => cases h
  | cons p rest ih =>
    rcases p with ⟨k, w⟩
    simp only [lookupPin] at h
    split at h
    · next hEq =>
      have hk : k = x := beq_iff_eq.mp hEq; subst hk
      simp only [Option.some.injEq] at h; subst h
      apply hPin (k, w) (List.mem_cons_self ..)
    · apply ih (fun q hq => hPin q (List.mem_cons_of_mem _ hq)) h

private def omLookup (om : BitTrie (Option (Nat × Bool)))
    (atoms : List (Nat × Bool)) (nid : Nat) : Option Bool :=
  match om with
  | .empty => none
  | _ =>
    if nid < 4096 then
      match om.getD none 12 nid with
      | some (mask, inv) =>
        let res := evalAtomsFold atoms mask (0, false)
        if res.1 == mask then some (res.2 ^^ inv)
        else if res.2 then some (true ^^ inv)
        else none
      | none => none
    else none

/-- Fast kernel short-circuit 3-valued cone evaluator with optional OR-mask table. -/
private def evalVal (tr : BitTrie (Option Cell)) (om : BitTrie (Option (Nat × Bool)))
    (pin : List (Nat × Bool)) (atoms : List (Nat × Bool)) : Nat → Bit → Option Bool
  | _, .zero => some false
  | _, .one  => some true
  | fuel, .net nid =>
    match lookupPin pin nid with
    | some v => some v
    | none =>
      match omLookup om atoms nid with
      | some v => some v
      | none =>
        match fuel with
        | 0 => none
        | fuel' + 1 =>
          match tr.getD none 12 nid with
          | none => none
          | some c =>
            match c.spec with
            | .unary .not false 1 1 [a] [.net nid'] =>
              if nid' == nid then
                match evalVal tr om pin atoms fuel' a with
                | some va => some (!va)
                | none => none
              else none
            | .binary .and false false 1 1 1 [a] [b] [.net nid'] =>
              if nid' == nid then
                match evalVal tr om pin atoms fuel' a with
                | some false => some false
                | va =>
                  match evalVal tr om pin atoms fuel' b with
                  | some false => some false
                  | some true => va
                  | none => none
              else none
            | .binary .or false false 1 1 1 [a] [b] [.net nid'] =>
              if nid' == nid then
                match evalVal tr om pin atoms fuel' a with
                | some true => some true
                | va =>
                  match evalVal tr om pin atoms fuel' b with
                  | some true => some true
                  | some false => va
                  | none => none
              else none
            | _ => none
  | _, _ => none

private theorem omLookup_sound {st : Nat → Bool} {baseBits : List Nat}
    {om : BitTrie (Option (Nat × Bool))} {atoms : List (Nat × Bool)} {nid : Nat} {v : Bool}
    (hOm : ∀ k < 4096, ∀ mk invk, om.getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk))
    (hAtoms : ∀ p ∈ atoms, maskOr st baseBits p.1 = p.2)
    (h : omLookup om atoms nid = some v) :
    st nid = v := by
  unfold omLookup at h
  cases om with
  | empty => simp at h
  | leaf _ | node _ _ =>
    dsimp only at h
    split at h
    · next hNid =>
      cases hom : BitTrie.getD none 12 _ nid with
      | none => rw [hom] at h; cases h
      | some pair =>
        rcases pair with ⟨mask, inv⟩
        rw [hom] at h; dsimp only at h
        have ⟨hEx, hSc⟩ := evalAtoms_exact_or_sc (st := st) (baseBits := baseBits) (m := mask) hAtoms
        split at h
        · next hCov =>
          simp only [Option.some.injEq] at h; subst h
          rw [hOm nid hNid mask inv hom, hEx (beq_iff_eq.mp hCov)]
        · split at h
          · next hVal =>
            simp only [Option.some.injEq] at h; subst h
            rw [hOm nid hNid mask inv hom, hSc hVal]
          · cases h
    · cases h

private theorem evalVal_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {baseBits : List Nat}
    {om : BitTrie (Option (Nat × Bool))}
    {pin : List (Nat × Bool)} {atoms : List (Nat × Bool)}
    (hOm : ∀ k < 4096, ∀ mk invk, om.getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk))
    (hPin : ∀ p ∈ pin, st p.1 = p.2)
    (hAtoms : ∀ p ∈ atoms, maskOr st baseBits p.1 = p.2) :
    ∀ (fuel : Nat) (b : Bit) (v : Bool),
      evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel b = some v →
      evalBitAt st b = v := by
  intro fuel
  induction fuel with
  | zero =>
    intro b v h
    cases b with
    | zero => simp [evalVal] at h; simp [evalBitAt, h]
    | one  => simp [evalVal] at h; simp [evalBitAt, h]
    | x | z => simp [evalVal] at h
    | net nid =>
      unfold evalVal at h
      cases hp : lookupPin pin nid with
      | some w =>
        rw [hp] at h; simp only [Option.some.injEq] at h; subst h
        apply lookupPin_sound hPin hp
      | none =>
        rw [hp] at h; dsimp only at h
        cases hom : omLookup om atoms nid with
        | some w =>
          rw [hom] at h; simp only [Option.some.injEq] at h; subst h
          apply omLookup_sound hOm hAtoms hom
        | none => rw [hom] at h; cases h
  | succ fuel' ih =>
    intro b v h
    cases b with
    | zero => simp [evalVal] at h; simp [evalBitAt, h]
    | one  => simp [evalVal] at h; simp [evalBitAt, h]
    | x | z => simp [evalVal] at h
    | net nid =>
      unfold evalVal at h
      cases hp : lookupPin pin nid with
      | some w =>
        rw [hp] at h; simp only [Option.some.injEq] at h; subst h
        apply lookupPin_sound hPin hp
      | none =>
        rw [hp] at h; dsimp only at h
        cases hom : omLookup om atoms nid with
        | some w =>
          rw [hom] at h; simp only [Option.some.injEq] at h; subst h
          apply omLookup_sound hOm hAtoms hom
        | none =>
          rw [hom] at h; dsimp only at h
          cases hc : (buildOutCellTrie 12 m.cells).getD none 12 nid with
          | none => rw [hc] at h; cases h
          | some c =>
            rw [hc] at h; dsimp only at h
            have hcv := outCellTrie_valid hv hc
            cases hsp : c.spec with
            | unary op aS wA wY a y =>
              rw [hsp] at h
              cases op <;> try (simp at h; done)
              cases aS <;> try (simp at h; done)
              cases wA with | zero => simp at h | succ wA' =>
              cases wA' with | succ _ => simp at h | zero =>
              cases wY with | zero => simp at h | succ wY' =>
              cases wY' with | succ _ => simp at h | zero =>
              cases a with | nil => simp at h | cons a0 as =>
              cases as with | cons _ _ => simp at h | nil =>
              cases y with | nil => simp at h | cons y0 ys =>
              cases ys with | cons _ _ => simp at h | nil =>
              cases y0 with
              | net nid' =>
                simp only at h; split at h
                · next hEq =>
                  have hNid' : nid' = nid := beq_iff_eq.mp hEq; subst hNid'
                  cases ha : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' a0 with
                  | none => rw [ha] at h; cases h
                  | some va =>
                    rw [ha] at h; simp only [Option.some.injEq] at h; subst h
                    rw [valid_bit_not hcv hsp 0, ih a0 va ha]
                · cases h
              | _ => simp at h
            | binary op aS bS wA wB wY a b y =>
              rw [hsp] at h
              cases op <;> try (simp at h; done)
              · -- and
                cases aS <;> try (simp at h; done)
                cases bS <;> try (simp at h; done)
                cases wA with | zero => simp at h | succ wA' =>
                cases wA' with | succ _ => simp at h | zero =>
                cases wB with | zero => simp at h | succ wB' =>
                cases wB' with | succ _ => simp at h | zero =>
                cases wY with | zero => simp at h | succ wY' =>
                cases wY' with | succ _ => simp at h | zero =>
                cases a with | nil => simp at h | cons a0 as =>
                cases as with | cons _ _ => simp at h | nil =>
                cases b with | nil => simp at h | cons b0 bs =>
                cases bs with | cons _ _ => simp at h | nil =>
                cases y with | nil => simp at h | cons y0 ys =>
                cases ys with | cons _ _ => simp at h | nil =>
                cases y0 with
                | net nid' =>
                  simp only at h; split at h
                  · next hEq =>
                    have hNid' : nid' = nid := beq_iff_eq.mp hEq; subst hNid'
                    have hAnd := valid_bit_and hcv hsp 0
                    cases ha : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' a0 with
                    | some va =>
                      cases va
                      · rw [ha] at h; simp only [Option.some.injEq] at h; subst h
                        rw [hAnd, ih a0 false ha]; rfl
                      · rw [ha] at h; dsimp only at h
                        cases hb : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' b0 with
                        | none => rw [hb] at h; cases h
                        | some vb =>
                          cases vb <;> (rw [hb] at h; simp only [Option.some.injEq] at h; subst h;
                                        rw [hAnd, ih a0 true ha, ih b0 _ hb]; rfl)
                    | none =>
                      rw [ha] at h; dsimp only at h
                      cases hb : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' b0 with
                      | none => rw [hb] at h; cases h
                      | some vb =>
                        cases vb
                        · rw [hb] at h; simp only [Option.some.injEq] at h; subst h
                          rw [hAnd, ih b0 false hb, Bool.and_false]
                        · rw [hb] at h; cases h
                  · cases h
                | _ => simp at h
              · -- or
                cases aS <;> try (simp at h; done)
                cases bS <;> try (simp at h; done)
                cases wA with | zero => simp at h | succ wA' =>
                cases wA' with | succ _ => simp at h | zero =>
                cases wB with | zero => simp at h | succ wB' =>
                cases wB' with | succ _ => simp at h | zero =>
                cases wY with | zero => simp at h | succ wY' =>
                cases wY' with | succ _ => simp at h | zero =>
                cases a with | nil => simp at h | cons a0 as =>
                cases as with | cons _ _ => simp at h | nil =>
                cases b with | nil => simp at h | cons b0 bs =>
                cases bs with | cons _ _ => simp at h | nil =>
                cases y with | nil => simp at h | cons y0 ys =>
                cases ys with | cons _ _ => simp at h | nil =>
                cases y0 with
                | net nid' =>
                  simp only at h; split at h
                  · next hEq =>
                    have hNid' : nid' = nid := beq_iff_eq.mp hEq; subst hNid'
                    have hOr := valid_bit_or hcv hsp 0
                    cases ha : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' a0 with
                    | some va =>
                      cases va
                      · rw [ha] at h; dsimp only at h
                        cases hb : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' b0 with
                        | none => rw [hb] at h; cases h
                        | some vb =>
                          cases vb <;> (rw [hb] at h; simp only [Option.some.injEq] at h; subst h;
                                        rw [hOr, ih a0 false ha, ih b0 _ hb]; rfl)
                      · rw [ha] at h; simp only [Option.some.injEq] at h; subst h
                        rw [hOr, ih a0 true ha]; rfl
                    | none =>
                      rw [ha] at h; dsimp only at h
                      cases hb : evalVal (buildOutCellTrie 12 m.cells) om pin atoms fuel' b0 with
                      | none => rw [hb] at h; cases h
                      | some vb =>
                        cases vb
                        · rw [hb] at h; cases h
                        · rw [hb] at h; simp only [Option.some.injEq] at h; subst h
                          rw [hOr, ih b0 true hb, Bool.or_true]
                  · cases h
                | _ => simp at h
            | _ => rw [hsp] at h; simp at h

/-- Untrusted decision-tree certificate checked solely at leaves by the Lean kernel. -/
inductive BnbCert where
  | leaf (v : Bool)
  | splitNet (x : Nat) (lo hi : BnbCert)
  | splitAtom (am : Nat) (lo hi : BnbCert)
  deriving Repr, DecidableEq

private def checkBnbCert (trB trO : BitTrie (Option Cell)) (omB omO : BitTrie (Option (Nat × Bool)))
    (outB outO : Bit) (fuel : Nat) :
    List (Nat × Bool) → List (Nat × Bool) → List (Nat × Bool) → BnbCert → Bool
  | pinB, pinO, atoms, .leaf v =>
    evalVal trB omB pinB atoms fuel outB == some v &&
    evalVal trO omO pinO atoms fuel outO == some v
  | pinB, pinO, atoms, .splitNet x lo hi =>
    2 ≤ x && x ≤ 148 &&
    checkBnbCert trB trO omB omO outB outO fuel ((x, false) :: pinB) ((x, false) :: pinO) atoms lo &&
    checkBnbCert trB trO omB omO outB outO fuel ((x, true)  :: pinB) ((x, true)  :: pinO) atoms hi
  | pinB, pinO, atoms, .splitAtom am lo hi =>
    checkBnbCert trB trO omB omO outB outO fuel pinB pinO ((am, false) :: atoms) lo &&
    checkBnbCert trB trO omB omO outB outO fuel pinB pinO ((am, true)  :: atoms) hi

private theorem mem_cons_agree {f : Nat → Bool} {x : Nat} {v : Bool} {ps : List (Nat × Bool)}
    (hx : f x = v) (hps : ∀ p ∈ ps, f p.1 = p.2) :
    ∀ p ∈ (x, v) :: ps, f p.1 = p.2 := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hr
  · apply hx
  · apply hps p hr

private theorem checkBnbCert_sound {mB mO : YosysModule}
    {stB stO : Nat → Bool}
    (hvB : mB.valid (fun _ => stB)) (hvO : mO.valid (fun _ => stO))
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → stB x = stO x)
    {baseBits : List Nat}
    (hBasePI : ∀ b ∈ baseBits, 2 ≤ b ∧ b ≤ 148)
    {omB omO : BitTrie (Option (Nat × Bool))}
    (hOmB : ∀ k < 4096, ∀ mk invk, omB.getD none 12 k = some (mk, invk) →
      stB k = (maskOr stB baseBits mk ^^ invk))
    (hOmO : ∀ k < 4096, ∀ mk invk, omO.getD none 12 k = some (mk, invk) →
      stO k = (maskOr stO baseBits mk ^^ invk))
    {outB outO : Bit} {fuel : Nat} :
    ∀ (cert : BnbCert) (pinB pinO atoms : List (Nat × Bool)),
      (∀ p ∈ pinB, stB p.1 = p.2) →
      (∀ p ∈ pinO, stO p.1 = p.2) →
      (∀ p ∈ atoms, maskOr stB baseBits p.1 = p.2) →
      checkBnbCert (buildOutCellTrie 12 mB.cells) (buildOutCellTrie 12 mO.cells)
        omB omO outB outO fuel pinB pinO atoms cert = true →
      evalBitAt stB outB = evalBitAt stO outO := by
  have hMaskEq : ∀ m, maskOr stB baseBits m = maskOr stO baseBits m := fun m =>
    maskOr_congr (fun i hi => by
      have hMem : baseBits.getD i 0 ∈ baseBits := by simp [List.getD, hi]
      have ⟨h1, h2⟩ := hBasePI _ hMem
      apply hPI _ h1 h2) m
  intro cert
  induction cert with
  | leaf v =>
    intro pinB pinO atoms hPinB hPinO hAt hChk
    have hAtO : ∀ p ∈ atoms, maskOr stO baseBits p.1 = p.2 := fun p hp => by
      rw [← hMaskEq p.1]; apply hAt p hp
    simp only [checkBnbCert, Bool.and_eq_true, beq_iff_eq] at hChk
    rw [evalVal_sound hvB hOmB hPinB hAt fuel outB v hChk.1,
        evalVal_sound hvO hOmO hPinO hAtO fuel outO v hChk.2]
  | splitNet x lo hi ihLo ihHi =>
    intro pinB pinO atoms hPinB hPinO hAt hChk
    simp only [checkBnbCert, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨⟨hlo, hhi⟩, hL⟩, hR⟩ := hChk
    have hxEq : stB x = stO x := hPI x hlo hhi
    cases hx : stB x
    · apply ihLo ((x, false) :: pinB) ((x, false) :: pinO) atoms
        (mem_cons_agree hx hPinB) (mem_cons_agree (by rw [← hxEq, hx]) hPinO) hAt hL
    · apply ihHi ((x, true) :: pinB) ((x, true) :: pinO) atoms
        (mem_cons_agree hx hPinB) (mem_cons_agree (by rw [← hxEq, hx]) hPinO) hAt hR
  | splitAtom am lo hi ihLo ihHi =>
    intro pinB pinO atoms hPinB hPinO hAt hChk
    simp only [checkBnbCert, Bool.and_eq_true] at hChk
    cases ham : maskOr stB baseBits am
    · apply ihLo pinB pinO ((am, false) :: atoms) hPinB hPinO (mem_cons_agree ham hAt) hChk.1
    · apply ihHi pinB pinO ((am, true) :: atoms) hPinB hPinO (mem_cons_agree ham hAt) hChk.2

/-! ### Untrusted Elaboration-Time Certificate Builder (`cert_list_eval%`) -/

private inductive EvalBlkRes
  | val (b : Bool)
  | blkNet (nid : Nat)
  | blkAtom (mask : Nat)
  | fail

private def evalBlkHeuristic (tr : BitTrie (Option Cell)) (om : BitTrie (Option (Nat × Bool)))
    (pin : List (Nat × Bool)) (atoms : List (Nat × Bool)) (avail : List Nat) :
    Nat → Bit → EvalBlkRes
  | _, .zero => .val false
  | _, .one  => .val true
  | fuel, .net nid =>
    match lookupPin pin nid with
    | some v => .val v
    | none =>
      let omRes : Option EvalBlkRes :=
        match om with
        | .empty => none
        | _ =>
          match om.getD none 12 nid with
          | some (mask, inv) =>
            let res := evalAtomsFold atoms mask (0, false)
            if res.1 == mask then some (.val (res.2 ^^ inv))
            else if res.2 then some (.val (true ^^ inv))
            else
              match avail.find? (fun am => (am &&& mask) == am) with
              | some am => some (.blkAtom am)
              | none    => some .fail
          | none => none
      match omRes with
      | some r => r
      | none =>
        match fuel with
        | 0 => .fail
        | fuel' + 1 =>
          match tr.getD none 12 nid with
          | none => .blkNet nid
          | some c =>
            match c.spec with
            | .unary .not false 1 1 [a] [.net nid'] =>
              if nid' == nid then
                match evalBlkHeuristic tr om pin atoms avail fuel' a with
                | .val va => .val (!va)
                | r => r
              else .fail
            | .binary .and false false 1 1 1 [a] [b] [.net nid'] =>
              if nid' == nid then
                let ra := evalBlkHeuristic tr om pin atoms avail fuel' a
                match ra with
                | .val false => .val false
                | _ =>
                  let rb := evalBlkHeuristic tr om pin atoms avail fuel' b
                  match ra, rb with
                  | _, .val false => .val false
                  | .val true, .val true => .val true
                  | .val _, _ => rb
                  | _, _ => ra
              else .fail
            | .binary .or false false 1 1 1 [a] [b] [.net nid'] =>
              if nid' == nid then
                let ra := evalBlkHeuristic tr om pin atoms avail fuel' a
                match ra with
                | .val true => .val true
                | _ =>
                  let rb := evalBlkHeuristic tr om pin atoms avail fuel' b
                  match ra, rb with
                  | _, .val true => .val true
                  | .val false, .val false => .val false
                  | .val _, _ => rb
                  | _, _ => ra
              else .fail
            | _ => .fail
  | _, _ => .fail

private def buildBnbCert (trB trO : BitTrie (Option Cell)) (omB omO : BitTrie (Option (Nat × Bool)))
    (outB outO : Bit) (pinB pinO atoms : List (Nat × Bool)) (avail : List Nat) : Nat → BnbCert
  | 0 => .leaf false
  | maxD + 1 =>
    let ro := evalBlkHeuristic trO omO pinO atoms avail 40 outO
    let blk : EvalBlkRes :=
      match ro with
      | .val vo =>
        match evalBlkHeuristic trB omB pinB atoms avail 40 outB with
        | .val _ => .val vo
        | rb => rb
      | _ => ro
    match blk with
    | .val v => .leaf v
    | .blkNet x =>
      .splitNet x
        (buildBnbCert trB trO omB omO outB outO ((x, false) :: pinB) ((x, false) :: pinO) atoms avail maxD)
        (buildBnbCert trB trO omB omO outB outO ((x, true)  :: pinB) ((x, true)  :: pinO) atoms avail maxD)
    | .blkAtom am =>
      let rem := avail.filter (· != am)
      .splitAtom am
        (buildBnbCert trB trO omB omO outB outO pinB pinO ((am, false) :: atoms) rem maxD)
        (buildBnbCert trB trO omB omO outB outO pinB pinO ((am, true)  :: atoms) rem maxD)
    | .fail => .leaf false

open Lean in
private def bnbCertToExpr : BnbCert → Expr
  | .leaf v => mkApp (mkConst ``BnbCert.leaf) (toExpr v)
  | .splitNet x lo hi =>
    mkApp3 (mkConst ``BnbCert.splitNet) (toExpr x) (bnbCertToExpr lo) (bnbCertToExpr hi)
  | .splitAtom am lo hi =>
    mkApp3 (mkConst ``BnbCert.splitAtom) (toExpr am) (bnbCertToExpr lo) (bnbCertToExpr hi)

scoped syntax (name := certListEvalTerm) "cert_list_eval% " term : term

open Lean Elab Term Meta in
@[term_elab certListEvalTerm]
private def elabCertListEval : TermElab
  | `(cert_list_eval% $t:term), _ => do
    let pairTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``BnbCert)
    let ty := mkApp (mkConst ``List [Level.zero]) pairTy
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let xs ← unsafe evalExpr (List (Nat × BnbCert)) ty e
    let pairExpr (p : Nat × BnbCert) : Expr :=
      mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) (mkConst ``Nat) (mkConst ``BnbCert)
        (toExpr p.1) (bnbCertToExpr p.2)
    let mut acc := mkApp (mkConst ``List.nil [Level.zero]) pairTy
    for p in xs.reverse do
      acc := mkApp3 (mkConst ``List.cons [Level.zero]) pairTy (pairExpr p) acc
    return acc
  | _, _ => throwUnsupportedSyntax

/-! ### 6-Input Cutpoint Checker (`checkCone6`) for `po015` / `po016` `onehot6` Cones -/

private def checkCone6 (tr : BitTrie (Option Cell)) (fuel : Nat)
    (x₀ x₁ x₂ x₃ x₄ x₅ y : Bit)
    (fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool) : Bool :=
  [false, true].all fun v₀ =>
  [false, true].all fun v₁ =>
  [false, true].all fun v₂ =>
  [false, true].all fun v₃ =>
  [false, true].all fun v₄ =>
  [false, true].all fun v₅ =>
    let pin : Bit → Option Bool := fun b =>
      if b = x₀ then some v₀ else if b = x₁ then some v₁
      else if b = x₂ then some v₂ else if b = x₃ then some v₃
      else if b = x₄ then some v₄ else if b = x₅ then some v₅ else none
    evalConeAt 12 tr pin fuel y == some (fn v₀ v₁ v₂ v₃ v₄ v₅)

private theorem checkCone6_sound {m : YosysModule} {st : Nat → Bool}
    (hv : m.valid (fun _ => st)) {fuel : Nat} {x₀ x₁ x₂ x₃ x₄ x₅ y : Bit}
    {fn : Bool → Bool → Bool → Bool → Bool → Bool → Bool}
    (h : checkCone6 (buildOutCellTrie 12 m.cells) fuel x₀ x₁ x₂ x₃ x₄ x₅ y fn = true) :
    evalBitAt st y =
      fn (evalBitAt st x₀) (evalBitAt st x₁) (evalBitAt st x₂)
         (evalBitAt st x₃) (evalBitAt st x₄) (evalBitAt st x₅) := by
  simp only [checkCone6, List.all_eq_true, beq_iff_eq] at h
  have hEv := h (evalBitAt st x₀) (by cases evalBitAt st x₀ <;> simp)
                (evalBitAt st x₁) (by cases evalBitAt st x₁ <;> simp)
                (evalBitAt st x₂) (by cases evalBitAt st x₂ <;> simp)
                (evalBitAt st x₃) (by cases evalBitAt st x₃ <;> simp)
                (evalBitAt st x₄) (by cases evalBitAt st x₄ <;> simp)
                (evalBitAt st x₅) (by cases evalBitAt st x₅ <;> simp)
  apply evalConeAt_sound hv 0 (pin := fun b =>
    if b = x₀ then some (evalBitAt st x₀)
    else if b = x₁ then some (evalBitAt st x₁)
    else if b = x₂ then some (evalBitAt st x₂)
    else if b = x₃ then some (evalBitAt st x₃)
    else if b = x₄ then some (evalBitAt st x₄)
    else if b = x₅ then some (evalBitAt st x₅) else none) _ fuel y _ hEv
  intro b v hp
  split at hp
  · next hEq => simp at hp; rw [hEq, hp]
  · split at hp
    · next hEq => simp at hp; rw [hEq, hp]
    · split at hp
      · next hEq => simp at hp; rw [hEq, hp]
      · split at hp
        · next hEq => simp at hp; rw [hEq, hp]
        · split at hp
          · next hEq => simp at hp; rw [hEq, hp]
          · split at hp
            · next hEq => simp at hp; rw [hEq, hp]
            · cases hp

private def onehot6Fn (a b c d e f : Bool) : Bool :=
  ((if a then 1 else 0) + (if b then 1 else 0) + (if c then 1 else 0) +
   (if d then 1 else 0) + (if e then 1 else 0) + (if f then 1 else 0)) == 1

/-! ## 5. Materialized Topological Orders & Kernel-Verified Equivalence Certificates -/

set_option maxRecDepth 65536 in
private def i2c_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_i2c_base)

set_option maxRecDepth 65536 in
private def i2c_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_i2c_opt)

private def topoToOutNids (m : YosysModule) (topo : List Nat) : List Nat :=
  let arr := m.cells.toArray
  topo.filterMap fun idx =>
    match arr[idx]? with
    | some c => match combCellOutBits c.spec with | [.net nid] => some nid | _ => none
    | none => none

set_option maxRecDepth 65536 in
private def i2c_base_out_nids : List Nat :=
  nat_list_eval% (topoToOutNids epfl_i2c_base i2c_base_topo)

set_option maxRecDepth 65536 in
private def i2c_opt_out_nids : List Nat :=
  nat_list_eval% (topoToOutNids epfl_i2c_opt i2c_opt_topo)

private def sameGateSpec : CellSpec → CellSpec → Bool
  | .unary .not false 1 1 [aB] [.net nB], .unary .not false 1 1 [aO] [.net nO] =>
    nB == nO && aB == aO
  | .binary .and false false 1 1 1 [aB] [bB] [.net nB],
    .binary .and false false 1 1 1 [aO] [bO] [.net nO] =>
    nB == nO && aB == aO && bB == bO
  | .binary .or false false 1 1 1 [aB] [bB] [.net nB],
    .binary .or false false 1 1 1 [aO] [bO] [.net nO] =>
    nB == nO && aB == aO && bB == bO
  | _, _ => false

set_option maxRecDepth 65536 in
private def i2c_kept_topo : List Nat :=
  nat_list_eval% (
    let trB := buildOutCellTrie 12 epfl_i2c_base.cells
    let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
    i2c_base_out_nids.filter fun nid =>
      match trB.getD none 12 nid, trO.getD none 12 nid with
      | some cB, some cO => sameGateSpec cB.spec cO.spec
      | _, _ => false)

set_option maxRecDepth 65536 in
private def i2c_opt_oh_ids : List Nat :=
  nat_list_eval% (let (o15, o16) := (buildI2cOptBlocks epfl_i2c_base).1; [o15, o16])

private def optOh15 : Nat := i2c_opt_oh_ids.getD 0 0
private def optOh16 : Nat := i2c_opt_oh_ids.getD 1 0

private def cntBaseBits : List Nat :=
  [pi 44, pi 42, pi 40, pi 38, pi 50, pi 46, pi 41, pi 43,
   pi 47, pi 48, pi 45, pi 24, pi 49, pi 15, pi 20, pi 2]

private def fsmBaseBits : List Nat :=
  [pi 6, pi 16, pi 18, pi 12, pi 5, pi 22, pi 11, pi 9,
   pi 13, pi 14, pi 10, pi 4, pi 17, pi 19, pi 21, pi 8, pi 7]

private def counter16Tasks : List (Nat × List Nat) :=
  [ (193, [0x1, 0xfffe]),
    (191, [0x1, 0x2, 0xfffc]),
    (189, [0x3, 0x4, 0xfff8]),
    (187, [0x1, 0x6, 0x8, 0xfff0]),
    (199, [0x1, 0xe, 0x10, 0xffe0]),
    (195, [0x1f, 0x20, 0xffc0]),
    (190, [0x3, 0x3c, 0x40, 0xff80]),
    (192, [0x1, 0x6, 0x78, 0x80, 0xff00]),
    (196, [0x1, 0x6, 0xf8, 0x100, 0xfe00]),
    (197, [0x1, 0xe, 0x1f0, 0x200, 0xfc00]),
    (194, [0x1, 0xe, 0x3f0, 0x400, 0xf800]),
    (173, [0x3, 0x1c, 0x7e0, 0x800, 0xf000]),
    (198, [0x1e0, 0x600, 0x81f, 0x1000, 0xe000]),
    (164, [0xff, 0x700, 0x1800, 0x2000, 0xc000]),
    (169, [0x3fff, 0x4000, 0x8000]),
    (151, [0x7fff, 0x8000]),
    (203, [0xffff]) ]

private def bitFsmTasks : List (Nat × List Nat) :=
  [ (165, [0x1, 0x2, 0x8, 0x4, 0x10, 0x6a0, 0x2800, 0xd040, 0x10100]),
    (167, [0x1, 0x2, 0x4, 0x8, 0x2800, 0xd040, 0x107b0]),
    (161, [0x2, 0x1, 0x4, 0x8, 0x2800, 0xd000, 0x107f0]),
    (171, [0x2, 0x10, 0x20, 0x40, 0x9, 0x80, 0x700, 0x2800, 0xd004, 0x10000]),
    (160, [0x2, 0x10, 0x20, 0x40, 0x80, 0x200, 0x400, 0x2800, 0xd004, 0x10109]),
    (158, [0x2, 0x9, 0x20, 0x10, 0x40, 0x80, 0x700, 0x2800, 0xd004, 0x10000]),
    (163, [0x2, 0x80, 0x100, 0x200, 0x400, 0x20, 0x800, 0x2000, 0xd004, 0x10059]),
    (159, [0x2, 0xa0, 0x100, 0x200, 0x400, 0x800, 0x2000, 0xd004, 0x10059]),
    (153, [0x20, 0x200, 0x80, 0x100, 0x400, 0x800, 0x2006, 0xd040, 0x10019]),
    (168, [0x2, 0x804, 0x40, 0x7b9, 0x1000, 0x2000, 0xc000, 0x10000]),
    (170, [0x802, 0x44, 0x7b9, 0x1000, 0x2000, 0x4000, 0x8000, 0x10000]),
    (157, [0x2, 0x40, 0x4, 0x800, 0x7b9, 0x1000, 0x2000, 0x4000, 0x8000, 0x10000]),
    (156, [0x2, 0x7f9, 0x4, 0x800, 0x1000, 0x4000, 0x2000, 0x8000, 0x10000]),
    (155, [0x1, 0x2, 0x8, 0x7a0, 0x2804, 0xd040, 0x10010]),
    (154, [0x2, 0x10, 0x7a0, 0x2804, 0xd040, 0x10009]),
    (162, [0x2, 0x19, 0x100, 0x2804, 0xd040, 0x106a0]),
    (166, [0x2, 0x8, 0x7a0, 0x1000, 0x2804, 0xc040, 0x10011]),
    (152, [0x1ffff]) ]

private def directOuts : List Nat :=
  [174, 175, 176, 177, 178, 202, 205, 206, 207, 208, 234,
   244, 245, 246, 249, 232, 250, 251, 252, 253, 254, 256, 257]

set_option maxRecDepth 65536 in
private def counterCerts : List (Nat × BnbCert) :=
  cert_list_eval% (
    let trB := buildOutCellTrie 12 epfl_i2c_base.cells
    let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
    let omB := buildOrMaskTrie trB cntBaseBits i2c_base_out_nids
    let omO := buildOrMaskTrie trO cntBaseBits i2c_opt_out_nids
    counter16Tasks.map fun (nid, atoms) =>
      (nid, buildBnbCert trB trO omB omO (.net nid) (.net nid) [] [] [] atoms 20))

set_option maxRecDepth 65536 in
private def bitFsmCerts : List (Nat × BnbCert) :=
  cert_list_eval% (
    let trB := buildOutCellTrie 12 epfl_i2c_base.cells
    let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
    let omB := buildOrMaskTrie trB fsmBaseBits i2c_base_out_nids
    let omO := buildOrMaskTrie trO fsmBaseBits i2c_opt_out_nids
    bitFsmTasks.map fun (nid, atoms) =>
      (nid, buildBnbCert trB trO omB omO (.net nid) (.net nid) [] [] [] atoms 20))

set_option maxRecDepth 65536 in
private def po1516Certs : List (Nat × BnbCert) :=
  cert_list_eval% (
    let trB := buildOutCellTrie 12 epfl_i2c_base.cells
    let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
    let omB := buildOrMaskTrie trB fsmBaseBits i2c_base_out_nids
    let omO := buildOrMaskTrie trO fsmBaseBits i2c_opt_out_nids
    [ (0, buildBnbCert trB trO omB omO (.net 149) (.net 149) [(1411, true)]  [(optOh15, false)] [] [0x30, 0xc0, 0x1000, 0x9, 0x2806, 0x1c300] 20),
      (1, buildBnbCert trB trO omB omO (.net 149) (.net 149) [(1411, false)] [(optOh15, true)]  [] [0x30, 0xc0, 0x1000, 0x9, 0x2806, 0x1c300] 20),
      (2, buildBnbCert trB trO omB omO (.net 150) (.net 150) [(1500, true)]  [(optOh16, false)] [] [0x1000, 0x420, 0x200, 0xc040, 0x2806, 0x10119] 20),
      (3, buildBnbCert trB trO omB omO (.net 150) (.net 150) [(1500, false)] [(optOh16, true)]  [] [0x1000, 0x420, 0x200, 0xc040, 0x2806, 0x10119] 20) ])

set_option maxRecDepth 65536 in
private def directCerts : List (Nat × BnbCert) :=
  cert_list_eval% (
    let trB := buildOutCellTrie 12 epfl_i2c_base.cells
    let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
    directOuts.map fun nid =>
      (nid, buildBnbCert trB trO .empty .empty (.net nid) (.net nid) [] [] [] [] 20))

private def allRewrittenNids : List Nat :=
  counter16Tasks.map Prod.fst ++ bitFsmTasks.map Prod.fst ++ [149, 150] ++ directOuts

private theorem counter_nids_eq : counterCerts.map Prod.fst = counter16Tasks.map Prod.fst := by rfl
private theorem bitFsm_nids_eq  : bitFsmCerts.map Prod.fst  = bitFsmTasks.map Prod.fst    := by rfl
private theorem direct_nids_eq  : directCerts.map Prod.fst  = directOuts                  := by rfl

/-- Single unified kernel check building `trB`, `trO`, and both OR-mask tries ONLY ONCE,
    verifying all 82 untouched outputs AND all 60 rewritten outputs via leaf-only certificates. -/
private def checkAllI2c : Bool :=
  let trB := buildOutCellTrie 12 epfl_i2c_base.cells
  let trO := buildOutCellTrie 12 epfl_i2c_opt.cells
  let untouchedOk :=
    match runUntouchedAgree trB trO i2c_kept_topo .empty with
    | none => false
    | some ag =>
      epfl_i2c_base.outputPorts.all fun p =>
        match p.bits with
        | [.zero] | [.one] => true
        | [.net nid] => allRewrittenNids.contains nid || bitAgreed ag (.net nid)
        | _ => false
  let omCB := buildOrMaskTrie trB cntBaseBits i2c_base_out_nids
  let omCO := buildOrMaskTrie trO cntBaseBits i2c_opt_out_nids
  let cntOk := counterCerts.all fun (nid, cert) =>
    checkBnbCert trB trO omCB omCO (.net nid) (.net nid) 40 [] [] [] cert
  let omFB := buildOrMaskTrie trB fsmBaseBits i2c_base_out_nids
  let omFO := buildOrMaskTrie trO fsmBaseBits i2c_opt_out_nids
  let fsmOk := bitFsmCerts.all fun (nid, cert) =>
    checkBnbCert trB trO omFB omFO (.net nid) (.net nid) 40 [] [] [] cert
  let c15F := (po1516Certs.getD 0 (0, .leaf false)).2
  let c15T := (po1516Certs.getD 1 (0, .leaf false)).2
  let c16F := (po1516Certs.getD 2 (0, .leaf false)).2
  let c16T := (po1516Certs.getD 3 (0, .leaf false)).2
  let p1516Ok :=
    checkCone6 trB 20 (.net (pi 7)) (.net (pi 8)) (.net (pi 21)) (.net (pi 13)) (.net (pi 14)) (.net (pi 10))
      (.net 1411) (fun a b c d e f => !onehot6Fn a b c d e f) &&
    checkCone6 trO 20 (.net (pi 7)) (.net (pi 8)) (.net (pi 21)) (.net (pi 13)) (.net (pi 14)) (.net (pi 10))
      (.net optOh15) onehot6Fn &&
    checkCone6 trB 20 (.net (pi 5)) (.net (pi 6)) (.net (pi 12)) (.net (pi 7)) (.net (pi 13)) (.net (pi 9))
      (.net 1500) (fun a b c d e f => !onehot6Fn a b c d e f) &&
    checkCone6 trO 20 (.net (pi 5)) (.net (pi 6)) (.net (pi 12)) (.net (pi 7)) (.net (pi 13)) (.net (pi 9))
      (.net optOh16) onehot6Fn &&
    checkBnbCert trB trO omFB omFO (.net 149) (.net 149) 40 [(1411, true)]  [(optOh15, false)] [] c15F &&
    checkBnbCert trB trO omFB omFO (.net 149) (.net 149) 40 [(1411, false)] [(optOh15, true)]  [] c15T &&
    checkBnbCert trB trO omFB omFO (.net 150) (.net 150) 40 [(1500, true)]  [(optOh16, false)] [] c16F &&
    checkBnbCert trB trO omFB omFO (.net 150) (.net 150) 40 [(1500, false)] [(optOh16, true)]  [] c16T
  let dirOk := directCerts.all fun (nid, cert) =>
    checkBnbCert trB trO .empty .empty (.net nid) (.net nid) 40 [] [] [] cert
  untouchedOk && cntOk && fsmOk && p1516Ok && dirOk

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem i2c_base_dag_ok : checkCombDag 12 epfl_i2c_base i2c_base_topo = true := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
private theorem i2c_opt_dag_ok : checkCombDag 12 epfl_i2c_opt i2c_opt_topo = true := by rfl

private theorem i2c_ports_eq : epfl_i2c_base.ports = epfl_i2c_opt.ports := by rfl

set_option maxRecDepth 65536 in
set_option maxHeartbeats 800000 in
private theorem i2c_inputs_present :
    (List.range 147).all (fun i =>
      epfl_i2c_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by rfl

private theorem i2c_base_bounds :
    cntBaseBits.all (fun b => decide (2 ≤ b ∧ b ≤ 148)) = true ∧
    fsmBaseBits.all (fun b => decide (2 ≤ b ∧ b ≤ 148)) = true := by decide

#guard checkAllI2c == true

set_option maxRecDepth 65536 in
set_option maxHeartbeats 20000000 in
private theorem i2c_all_ok : checkAllI2c = true := by rfl

/-! ## 6. End-to-End Unconditional `≃_sync` Theorem -/

private theorem empty_om_sound (st : Nat → Bool) (baseBits : List Nat) :
    ∀ k < 4096, ∀ mk invk, (BitTrie.empty : BitTrie (Option (Nat × Bool))).getD none 12 k = some (mk, invk) →
      st k = (maskOr st baseBits mk ^^ invk) := by
  intro k _ mk invk h; simp [BitTrie.getD_empty] at h

private theorem i2c_outputs_agree_aux (stB stO : Nat → Bool)
    (hvB : epfl_i2c_base.valid (fun _ => stB))
    (hvO : epfl_i2c_opt.valid (fun _ => stO))
    (hPI : ∀ x, 2 ≤ x → x ≤ 148 → stB x = stO x)
    (p : Port) (hp : p ∈ epfl_i2c_base.outputPorts) :
    evalBitsWAt stB p.bits.length p.bits = evalBitsWAt stO p.bits.length p.bits := by
  have ⟨hCB, hFB⟩ := i2c_base_bounds
  have hCntPI : ∀ b ∈ cntBaseBits, 2 ≤ b ∧ b ≤ 148 := fun b hb =>
    decide_eq_true_eq.mp (List.all_eq_true.mp hCB b hb)
  have hFsmPI : ∀ b ∈ fsmBaseBits, 2 ≤ b ∧ b ≤ 148 := fun b hb =>
    decide_eq_true_eq.mp (List.all_eq_true.mp hFB b hb)
  have hCntLt : ∀ b ∈ cntBaseBits, b < 4096 := fun b hb => by have := hCntPI b hb; omega
  have hFsmLt : ∀ b ∈ fsmBaseBits, b < 4096 := fun b hb => by have := hFsmPI b hb; omega
  have hAll := i2c_all_ok
  simp only [checkAllI2c, Bool.and_eq_true] at hAll
  obtain ⟨⟨⟨⟨hU, hCntOk⟩, hFsmOk⟩, hP1516Ok⟩, hDirOk⟩ := hAll
  cases hRun : runUntouchedAgree (buildOutCellTrie 12 epfl_i2c_base.cells)
                  (buildOutCellTrie 12 epfl_i2c_opt.cells) i2c_kept_topo .empty with
  | none => rw [hRun] at hU; cases hU
  | some ag =>
    rw [hRun] at hU; dsimp only at hU
    have hAg := runUntouchedAgree_sound hvB hvO hPI i2c_kept_topo
      (fun k _ hk => by simp [BitTrie.getD_empty] at hk) hRun
    have hPortCov := List.all_eq_true.mp hU p hp
    cases hBits : p.bits with
    | nil => rw [hBits] at hPortCov; simp at hPortCov
    | cons b0 bs =>
      cases bs with
      | cons _ _ => rw [hBits] at hPortCov; simp at hPortCov
      | nil =>
        have hBitEq : evalBitAt stB b0 = evalBitAt stO b0 := by
          cases b0 with
          | zero | one => rfl
          | x | z => rw [hBits] at hPortCov; simp at hPortCov
          | net nid =>
            rw [hBits] at hPortCov
            simp only [Bool.or_eq_true] at hPortCov
            rcases hPortCov with hRew | hUnt
            · simp only [allRewrittenNids, List.contains_eq_mem, decide_eq_true_eq,
                         List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hRew
              have hOmCB := buildOrMaskTrie_sound hvB cntBaseBits i2c_base_out_nids hCntLt
              have hOmCO := buildOrMaskTrie_sound hvO cntBaseBits i2c_opt_out_nids hCntLt
              have hOmFB := buildOrMaskTrie_sound hvB fsmBaseBits i2c_base_out_nids hFsmLt
              have hOmFO := buildOrMaskTrie_sound hvO fsmBaseBits i2c_opt_out_nids hFsmLt
              clear hU hAg hRun hCB hFB
              rcases hRew with ((hCntM | hFsmM) | (rfl | rfl)) | hDirM
              · -- counter16 (17 outputs)
                rw [← counter_nids_eq, List.mem_map] at hCntM
                obtain ⟨⟨n, cert⟩, hMem, rfl⟩ := hCntM
                have hC := List.all_eq_true.mp hCntOk (n, cert) hMem
                apply checkBnbCert_sound hvB hvO hPI hCntPI hOmCB hOmCO cert [] [] []
                  (by simp) (by simp) (by simp) hC
              · -- bit_fsm17 + po018 (18 outputs)
                rw [← bitFsm_nids_eq, List.mem_map] at hFsmM
                obtain ⟨⟨n, cert⟩, hMem, rfl⟩ := hFsmM
                have hC := List.all_eq_true.mp hFsmOk (n, cert) hMem
                apply checkBnbCert_sound hvB hvO hPI hFsmPI hOmFB hOmFO cert [] [] []
                  (by simp) (by simp) (by simp) hC
              · -- po015 (net 149)
                obtain ⟨⟨⟨⟨⟨⟨⟨hB15, hO15⟩, _⟩, _⟩, h15F⟩, h15T⟩, _⟩, _⟩ := hP1516Ok
                have eB15 := checkCone6_sound hvB hB15
                have eO15 := checkCone6_sound hvO hO15
                simp only [evalBitAt] at eB15 eO15
                have hOpp : stB 1411 = !stO optOh15 := by
                  rw [eB15, eO15,
                      hPI (pi 7) (by decide) (by decide), hPI (pi 8) (by decide) (by decide),
                      hPI (pi 21) (by decide) (by decide), hPI (pi 13) (by decide) (by decide),
                      hPI (pi 14) (by decide) (by decide), hPI (pi 10) (by decide) (by decide)]
                cases hoh : stO optOh15
                · rw [hoh] at hOpp
                  apply checkBnbCert_sound hvB hvO hPI hFsmPI hOmFB hOmFO _ [(1411, true)] [(optOh15, false)] []
                    (fun q hq => by simp at hq; rw [hq]; apply hOpp)
                    (fun q hq => by simp at hq; rw [hq]; apply hoh) (by simp) h15F
                · rw [hoh] at hOpp
                  apply checkBnbCert_sound hvB hvO hPI hFsmPI hOmFB hOmFO _ [(1411, false)] [(optOh15, true)] []
                    (fun q hq => by simp at hq; rw [hq]; apply hOpp)
                    (fun q hq => by simp at hq; rw [hq]; apply hoh) (by simp) h15T
              · -- po016 (net 150)
                obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, hB16⟩, hO16⟩, _⟩, _⟩, h16F⟩, h16T⟩ := hP1516Ok
                have eB16 := checkCone6_sound hvB hB16
                have eO16 := checkCone6_sound hvO hO16
                simp only [evalBitAt] at eB16 eO16
                have hOpp : stB 1500 = !stO optOh16 := by
                  rw [eB16, eO16,
                      hPI (pi 5) (by decide) (by decide), hPI (pi 6) (by decide) (by decide),
                      hPI (pi 12) (by decide) (by decide), hPI (pi 7) (by decide) (by decide),
                      hPI (pi 13) (by decide) (by decide), hPI (pi 9) (by decide) (by decide)]
                cases hoh : stO optOh16
                · rw [hoh] at hOpp
                  apply checkBnbCert_sound hvB hvO hPI hFsmPI hOmFB hOmFO _ [(1500, true)] [(optOh16, false)] []
                    (fun q hq => by simp at hq; rw [hq]; apply hOpp)
                    (fun q hq => by simp at hq; rw [hq]; apply hoh) (by simp) h16F
                · rw [hoh] at hOpp
                  apply checkBnbCert_sound hvB hvO hPI hFsmPI hOmFB hOmFO _ [(1500, false)] [(optOh16, true)] []
                    (fun q hq => by simp at hq; rw [hq]; apply hOpp)
                    (fun q hq => by simp at hq; rw [hq]; apply hoh) (by simp) h16T
              · -- byte_ctrl11 + cr_reg4 + wb_rd_mux8 (23 outputs)
                rw [← direct_nids_eq, List.mem_map] at hDirM
                obtain ⟨⟨n, cert⟩, hMem, rfl⟩ := hDirM
                have hC := List.all_eq_true.mp hDirOk (n, cert) hMem
                apply checkBnbCert_sound hvB hvO hPI (baseBits := []) (by simp)
                  (empty_om_sound stB []) (empty_om_sound stO []) cert [] [] []
                  (by simp) (by simp) (by simp) hC
            · apply bitAgreed_sound hPI hAg hUnt
        cases p with
        | mk pn pd pb =>
          simp only at hBits ⊢
          subst hBits
          simp only [evalBitsWAt, evalBitsNatAt, hBitEq]

private theorem i2c_outputs_agree (st : Nat → Bool) (p : Port) (hp : p ∈ epfl_i2c_base.outputPorts) :
    evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_base i2c_base_topo st).getD false 12) p.bits.length p.bits =
    evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) p.bits.length p.bits := by
  have ⟨hvB, hInB⟩ := checkCombDag_eval_valid i2c_base_dag_ok (fun _ => st)
  have ⟨hvO, hInO⟩ := checkCombDag_eval_valid i2c_opt_dag_ok (fun _ => st)
  have hInP : epfl_i2c_base.inputPorts = epfl_i2c_opt.inputPorts := by
    simp [YosysModule.inputPorts, i2c_ports_eq]
  have hInEq : ∀ q ∈ epfl_i2c_base.inputPorts,
      evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_base i2c_base_topo st).getD false 12) q.bits.length q.bits =
      evalBitsWAt ((evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12) q.bits.length q.bits := by
    intro q hq
    have h1 := hInB q hq 0
    have h2 := hInO q (by rw [← hInP]; apply hq) 0
    simp only [evalBitsW_eq_evalBitsWAt] at h1 h2
    rw [h1, h2]
  have hAllIn := List.all_eq_true.mp i2c_inputs_present
  have hPI : ∀ x, 2 ≤ x → x ≤ 148 →
      (evalCombDagTrie 12 epfl_i2c_base i2c_base_topo st).getD false 12 x =
      (evalCombDagTrie 12 epfl_i2c_opt i2c_opt_topo st).getD false 12 x := by
    intro x hlo hhi
    have hHas := hAllIn (x - 2) (List.mem_range.mpr (by omega))
    simpa [show 2 + (x - 2) = x by omega] using inputNet_eq_of_anyPort hInEq hHas
  apply i2c_outputs_agree_aux _ _ hvB hvO hPI p hp

/-- **Main Theorem (`epfl_i2c_syncEquiv`):**
    The real EPFL `i2c` benchmark (`147` inputs, `142` outputs, `2,728` cells) and our
    5-block algebraically restructured pure-AIG netlist (`optimizeEpflI2c`) are unconditionally
    synchronously equivalent (`≃_sync`) over all `2¹⁴⁷` input patterns. -/
theorem epfl_i2c_syncEquiv :
    epfl_i2c_base.toStreamModule ≃_sync epfl_i2c_opt.toStreamModule :=
  combDag_syncEquiv_samePorts i2c_ports_eq i2c_base_dag_ok i2c_opt_dag_ok i2c_outputs_agree

#print axioms epfl_i2c_syncEquiv

end Graphiti.RTLIL.EpflI2cOpt
