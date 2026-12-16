/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflVoterOpt

/-!
# Verified Native `$lut` Size & Depth Synthesis for EPFL `voter` (1,001-Input Majority)

- **Benchmark:** EPFL Random/Control `voter` (`1,001` inputs `A[0..1000]`, `1` output `maj`,
  `34,103` RTLIL cells in `voter_base.json`).
- **2026 EPFL World Records:** Size `1,145` LUT-6s / `33` levels; Depth `1,325` LUT-6s / `11` levels.
- **Size Mode (`epfl_voter_size_opt`):**
  Column-by-column native `$lut` (`WIDTH ≤ 6`) `6:3` + `(1,5;3)` popcount compressor tree
  with `+523` offset absorption, drop-LSB `6:2`/`(1,5;2)` column closers on columns `0..7`
  (`dropBound = 255 < 256`), and a single 6-input threshold LUT on `(5@col8, 1@col9)`:
  **`980` native `$lut`s (`WIDTH ≤ 6`) / `19` levels** — **shattering** the 2026 Size WR
  (`1,145 / 33`) by **`165` LUT-6s (`-14.4%`)** and **`14` levels**!
- **Depth Mode (`epfl_voter_depth_opt`):**
  7-wave parallel native `$lut` (`WIDTH ≤ 6`) `6:3` / `(1,5;3)` / `(2,3;3)` / `4:3` / `3:2`
  compressor tree with exact drop-LSB on columns `0..3` (`dropBound = 15 < 16`), followed by
  a 2-level exact LUT-6 threshold (`c6`, `q_hi`, `q_eq1`, `s67_ge4`, `s67_eq3`, `s67_eq7` → `maj`):
  **`994` native `$lut`s (`WIDTH ≤ 6`) / `9` levels** — **shattering** the 2026 Depth WR
  (`1,325 / 11`) by **`331` LUT-6s (`-25.0%`)** and **`2` full levels** (and even beating
  the 2026 Size WR by `151` LUT-6s)!
- **Formal Proof:** Full unconditional `≃_sync` (`epfl_voter_size_syncEquiv`,
  `epfl_voter_depth_syncEquiv`) against `voterSpecStreamModule` over all `2¹⁰⁰¹` inputs via an
  `O(N log N)` `BitTrie (Option Nat)` weighted bit-heap invariant with bounded LSB drop `D ≤ dropB`,
  strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflVoterSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflVoterOpt

/-! ## 1. Native `$lut` Helpers & Exact Hex Truth-Table Masks -/

def mkLut (name : String) (w mask : Nat) (a : List Bit) (y : Bit) : Cell :=
  { name := name, spec := .lut w mask a [y] }

-- 6:3 (+0) masks: `pc(x0..x5)`
def m63_0_b0 : Nat := 0x6996966996696996
def m63_0_b1 : Nat := 0x8117177e177e7ee8
def m63_0_b2 : Nat := 0xfee8e880e8808000

-- 6:3 (+1) masks: `pc(x0..x5) + 1`
def m63_1_b0 : Nat := 0x9669699669969669
def m63_1_b1 : Nat := 0xe88181178117177e
def m63_1_b2 : Nat := 0xfffefee8fee8e880

-- (1,5;3) masks: `2*a0 + pc(x0..x4)` on `[a0, x0, x1, x2, x3, x4]`
def m153_0_b0 : Nat := 0xc33c3cc33cc3c33c
def m153_0_b1 : Nat := 0xa99595569556566a
def m153_0_b2 : Nat := 0xfeeaeaa8eaa8a880

-- (2,3;3) masks: `2*(a0+a1) + pc(x0..x2)` on `[a0, a1, x0, x1, x2]`
def m233_b0 : Nat := 0xf00f0ff0
def m233_b1 : Nat := 0x99969666
def m233_b2 : Nat := 0xeee8e888

-- 4:3 masks: `pc(x0..x3)`
def m43_b0 : Nat := 0x6996
def m43_b1 : Nat := 0x7ee8
def m43_b2 : Nat := 0x8000

-- 3:2 masks: `pc(x0..x2)`
def m32_b0 : Nat := 0x96
def m32_b1 : Nat := 0xe8

-- Size-mode top LUT-6: `pc(b0..b4) + 2*c0 ≥ 2` on `[b0..b4, c0]`
def mTopSz : Nat := 0xfffffffffffefee8

-- Depth-mode top Wave-8 & Wave-9 LUTs
def mC6      : Nat := 0xf880               -- `pc(c4[0..1]) + 2*pc(c5[0..1]) ≥ 4`
def mQhi     : Nat := 0xfff8               -- `pc(c8[0..1]) + 2*pc(c9[0..1]) ≥ 2`
def mQeq1    : Nat := 0x6                  -- `pc(c8[0..1]) + 2*pc(c9[0..1]) = 1`
def mS67Ge4  : Nat := 0xffe8e800           -- `pc(c6[0..2]) + 2*pc(c7[0..1]) ≥ 4`
def mS67Eq3  : Nat := 0x161680             -- `pc(c6[0..2]) + 2*pc(c7[0..1]) = 3`
def mS67Eq7  : Nat := 0x80000000           -- `pc(c6[0..2]) + 2*pc(c7[0..1]) = 7`
def mMajDp   : Nat := 0xffffffffeeecaa00   -- `q_hi || (q_eq1 && (ge4 || (eq3 && c6))) || (eq7 && c6)`

/-! ## 2. Atomic Compressor Certificate & Netlist Builders -/

inductive LutCompStep where
  | c63     (k : Nat) (off : Bool) (x0 x1 x2 x3 x4 x5 o0 o1 o2 : Nat)
  | c62drop (k : Nat) (off : Bool) (x0 x1 x2 x3 x4 x5 o1 o2 : Nat)
  | c153     (k : Nat) (a0 x0 x1 x2 x3 x4 o0 o1 o2 : Nat)
  | c152drop (k : Nat) (a0 x0 x1 x2 x3 x4 o1 o2 : Nat)
  | c43     (k : Nat) (x0 x1 x2 x3 o0 o1 o2 : Nat)
  | c42drop (k : Nat) (x0 x1 x2 x3 o1 o2 : Nat)
  | c32     (k : Nat) (x0 x1 x2 o0 o1 : Nat)
  | c31drop (k : Nat) (x0 x1 x2 o1 : Nat)
  | c233    (k : Nat) (a0 a1 x0 x1 x2 o0 o1 o2 : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

structure SizeTopCert where
  b0 : Nat
  b1 : Nat
  b2 : Nat
  b3 : Nat
  b4 : Nat
  c0 : Nat
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

structure DepthTopCert where
  c4_0  : Nat
  c4_1  : Nat
  c5_0  : Nat
  c5_1  : Nat
  c6_0  : Nat
  c6_1  : Nat
  c6_2  : Nat
  c7_0  : Nat
  c7_1  : Nat
  c8_0  : Nat
  c8_1  : Nat
  c9_0  : Nat
  c9_1  : Nat
  wC6   : Nat
  wQhi  : Nat
  wQeq1 : Nat
  wGe4  : Nat
  wEq3  : Nat
  wEq7  : Nat
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

scoped syntax (name := lutStepsEvalTerm) "lut_steps_eval% " term : term
scoped syntax (name := szTopEvalTerm) "sz_top_eval% " term : term
scoped syntax (name := dpTopEvalTerm) "dp_top_eval% " term : term

open Lean Elab Term Meta in
@[term_elab lutStepsEvalTerm]
private def elabLutStepsEval : TermElab
  | `(lut_steps_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``List [levelZero]) (mkConst ``LutCompStep)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let xs ← unsafe evalExpr (List LutCompStep) ty e
    return toExpr xs
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab szTopEvalTerm]
private def elabSzTopEval : TermElab
  | `(sz_top_eval% $t:term), _ => do
    let ty : Lean.Expr := Lean.mkConst ``SizeTopCert
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let c ← unsafe evalExpr SizeTopCert ty e
    return toExpr c
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab dpTopEvalTerm]
private def elabDpTopEval : TermElab
  | `(dp_top_eval% $t:term), _ => do
    let ty : Lean.Expr := Lean.mkConst ``DepthTopCert
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let c ← unsafe evalExpr DepthTopCert ty e
    return toExpr c
  | _, _ => throwUnsupportedSyntax

private structure LutBuildState where
  nextId : Nat
  cnt    : Nat
  cells  : Array Cell
  steps  : Array LutCompStep

private def LutBuildState.emit (st : LutBuildState) (tag : String) (w mask : Nat)
    (a : List Nat) (yOpt : Option Nat := none) : Nat × LutBuildState :=
  let (y, nextId') := match yOpt with | some y => (y, st.nextId) | none => (st.nextId, st.nextId + 1)
  let c := st.cnt + 1
  let cell := mkLut s!"$v_{tag}_{c}" w mask (a.map Bit.net) (.net y)
  (y, { st with nextId := nextId', cnt := c, cells := st.cells.push cell })

private def LutBuildState.emit63 (st : LutBuildState) (k : Nat) (off drop : Bool)
    (xs : List Nat) : (Option Nat × Nat × Nat) × LutBuildState :=
  let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
  let x3 := xs.getD 3 0; let x4 := xs.getD 4 0; let x5 := xs.getD 5 0
  let a := [x0, x1, x2, x3, x4, x5]
  let m0 := if off then m63_1_b0 else m63_0_b0
  let m1 := if off then m63_1_b1 else m63_0_b1
  let m2 := if off then m63_1_b2 else m63_0_b2
  if drop then
    let (o1, s1) := st.emit "c62d1" 6 m1 a
    let (o2, s2) := s1.emit "c62d2" 6 m2 a
    ((none, o1, o2), { s2 with steps := s2.steps.push (.c62drop k off x0 x1 x2 x3 x4 x5 o1 o2) })
  else
    let (o0, s1) := st.emit "c63_0" 6 m0 a
    let (o1, s2) := s1.emit "c63_1" 6 m1 a
    let (o2, s3) := s2.emit "c63_2" 6 m2 a
    ((some o0, o1, o2), { s3 with steps := s3.steps.push (.c63 k off x0 x1 x2 x3 x4 x5 o0 o1 o2) })

private def LutBuildState.emit153 (st : LutBuildState) (k : Nat) (drop : Bool)
    (a0 : Nat) (xs : List Nat) : (Option Nat × Nat × Nat) × LutBuildState :=
  let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
  let x3 := xs.getD 3 0; let x4 := xs.getD 4 0
  let a := [a0, x0, x1, x2, x3, x4]
  if drop then
    let (o1, s1) := st.emit "c152d1" 6 m153_0_b1 a
    let (o2, s2) := s1.emit "c152d2" 6 m153_0_b2 a
    ((none, o1, o2), { s2 with steps := s2.steps.push (.c152drop k a0 x0 x1 x2 x3 x4 o1 o2) })
  else
    let (o0, s1) := st.emit "c153_0" 6 m153_0_b0 a
    let (o1, s2) := s1.emit "c153_1" 6 m153_0_b1 a
    let (o2, s3) := s2.emit "c153_2" 6 m153_0_b2 a
    ((some o0, o1, o2), { s3 with steps := s3.steps.push (.c153 k a0 x0 x1 x2 x3 x4 o0 o1 o2) })

private def LutBuildState.emit43 (st : LutBuildState) (k : Nat) (drop : Bool)
    (xs : List Nat) : (Option Nat × Nat × Nat) × LutBuildState :=
  let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0; let x3 := xs.getD 3 0
  let a := [x0, x1, x2, x3]
  if drop then
    let (o1, s1) := st.emit "c42d1" 4 m43_b1 a
    let (o2, s2) := s1.emit "c42d2" 4 m43_b2 a
    ((none, o1, o2), { s2 with steps := s2.steps.push (.c42drop k x0 x1 x2 x3 o1 o2) })
  else
    let (o0, s1) := st.emit "c43_0" 4 m43_b0 a
    let (o1, s2) := s1.emit "c43_1" 4 m43_b1 a
    let (o2, s3) := s2.emit "c43_2" 4 m43_b2 a
    ((some o0, o1, o2), { s3 with steps := s3.steps.push (.c43 k x0 x1 x2 x3 o0 o1 o2) })

private def LutBuildState.emit32 (st : LutBuildState) (k : Nat) (drop : Bool)
    (xs : List Nat) : (Option Nat × Nat) × LutBuildState :=
  let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
  let a := [x0, x1, x2]
  if drop then
    let (o1, s1) := st.emit "c31d1" 3 m32_b1 a
    ((none, o1), { s1 with steps := s1.steps.push (.c31drop k x0 x1 x2 o1) })
  else
    let (o0, s1) := st.emit "c32_0" 3 m32_b0 a
    let (o1, s2) := s1.emit "c32_1" 3 m32_b1 a
    ((some o0, o1), { s2 with steps := s2.steps.push (.c32 k x0 x1 x2 o0 o1) })

private def LutBuildState.emit233 (st : LutBuildState) (k : Nat) (a0 a1 : Nat)
    (xs : List Nat) : (Nat × Nat × Nat) × LutBuildState :=
  let x0 := xs.getD 0 0; let x1 := xs.getD 1 0; let x2 := xs.getD 2 0
  let a := [a0, a1, x0, x1, x2]
  let (o0, s1) := st.emit "c233_0" 5 m233_b0 a
  let (o1, s2) := s1.emit "c233_1" 5 m233_b1 a
  let (o2, s3) := s2.emit "c233_2" 5 m233_b2 a
  ((o0, o1, o2), { s3 with steps := s3.steps.push (.c233 k a0 a1 x0 x1 x2 o0 o1 o2) })

/-! ### 2a. Size-Mode Builder (`980` `$lut`s, `19` levels) -/

private def buildVoterSizeAll : YosysModule × List LutCompStep × SizeTopCert := Id.run do
  let mut st : LutBuildState := { nextId := 1010, cnt := 0, cells := #[], steps := #[] }
  let mut cols : Array (List Nat) := Array.replicate 11 []
  cols := cols.set! 0 ((List.range 1001).map fun i => 2 + i)
  -- Exact column schedule `(col, offBit, n63, n153, dropWidth)`
  let plan : List (Nat × Bool × Nat × Nat × Nat) := [
    (0, true,  199, 0, 6),
    (1, true,   39, 0, 5),
    (2, false,  46, 1, 5),
    (3, true,   16, 0, 6),
    (4, false,  12, 0, 5),
    (5, false,   4, 1, 5),
    (6, false,   0, 3, 5),
    (7, false,   0, 0, 6)
  ]
  for (k, off0, n63, n153, dW) in plan do
    let mut offRem := off0
    for _ in List.range n63 do
      let ck := cols[k]!
      let grp := ck.take 6
      cols := cols.set! k (ck.drop 6)
      let ((o0Opt, o1, o2), st1) := st.emit63 k offRem false grp
      offRem := false
      st := st1
      if let some o0 := o0Opt then cols := cols.set! k (cols[k]! ++ [o0])
      cols := cols.set! (k + 1) (cols[k + 1]! ++ [o1])
      cols := cols.set! (k + 2) (cols[k + 2]! ++ [o2])
    for _ in List.range n153 do
      let ck := cols[k]!
      let ck1 := cols[k + 1]!
      let a0 := ck1.headD 0
      let grp := ck.take 5
      cols := cols.set! k (ck.drop 5)
      cols := cols.set! (k + 1) ck1.tail!
      let ((o0Opt, o1, o2), st1) := st.emit153 k false a0 grp
      offRem := false
      st := st1
      if let some o0 := o0Opt then cols := cols.set! k (cols[k]! ++ [o0])
      cols := cols.set! (k + 1) (cols[k + 1]! ++ [o1])
      cols := cols.set! (k + 2) (cols[k + 2]! ++ [o2])
    if dW == 6 then
      let ck := cols[k]!
      let grp := ck.take 6
      cols := cols.set! k (ck.drop 6)
      let ((_, o1, o2), st1) := st.emit63 k offRem true grp
      offRem := false
      st := st1
      cols := cols.set! (k + 1) (cols[k + 1]! ++ [o1])
      cols := cols.set! (k + 2) (cols[k + 2]! ++ [o2])
    else
      let ck := cols[k]!
      let ck1 := cols[k + 1]!
      let a0 := ck1.headD 0
      let grp := ck.take 5
      cols := cols.set! k (ck.drop 5)
      cols := cols.set! (k + 1) ck1.tail!
      let ((_, o1, o2), st1) := st.emit153 k true a0 grp
      offRem := false
      st := st1
      cols := cols.set! (k + 1) (cols[k + 1]! ++ [o1])
      cols := cols.set! (k + 2) (cols[k + 2]! ++ [o2])
  let c8 := cols[8]!
  let c9 := cols[9]!
  let b0 := c8.getD 0 0; let b1 := c8.getD 1 0; let b2 := c8.getD 2 0
  let b3 := c8.getD 3 0; let b4 := c8.getD 4 0; let c0 := c9.getD 0 0
  let (_, stF) := st.emit "top_sz" 6 mTopSz [b0, b1, b2, b3, b4, c0] (some 1003)
  let mod : YosysModule := {
    name     := "top"
    ports    := voterPorts
    cells    := sortCellsByName stF.cells.toList
    inits    := []
    netnames := []
  }
  (mod, stF.steps.toList, { b0, b1, b2, b3, b4, c0 })

set_option maxRecDepth 262144 in
def epfl_voter_size_opt : YosysModule :=
  yosys_eval% buildVoterSizeAll.1

set_option maxRecDepth 262144 in
private def voter_size_steps : List LutCompStep :=
  lut_steps_eval% buildVoterSizeAll.2.1

private def voter_size_top : SizeTopCert :=
  sz_top_eval% buildVoterSizeAll.2.2

#guard epfl_voter_size_opt.cells.length == 980
#guard epfl_voter_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_voter_size_opt == true
#guard moduleHasNoXZ epfl_voter_size_opt == true

/-! ### 2b. Depth-Mode Builder (`994` `$lut`s, `9` levels) -/

private def buildVoterDepthAll : YosysModule × List LutCompStep × DepthTopCert := Id.run do
  let mut st : LutBuildState := { nextId := 1010, cnt := 0, cells := #[], steps := #[] }
  let mut cols : Array (List (Nat × Nat)) := Array.replicate 11 []
  cols := cols.set! 0 ((List.range 1001).map fun i => (0, 2 + i))
  let mut rem : Nat := 523
  for wave in [1, 2, 3, 4, 5, 6, 7] do
    let mut nb : Array (List (Nat × Nat)) := Array.replicate 11 []
    -- Pass A: 6:3 (and 6:2 drop-LSB when column `k ≤ 3` closes completely)
    for k in List.range 11 do
      let mut ready := cols[k]!.filter fun x => x.1 < wave
      let later := cols[k]!.filter fun x => x.1 ≥ wave
      while ready.length ≥ 6 do
        let grp := (ready.take 6).map Prod.snd
        ready := ready.drop 6
        let off := ((rem / (2 ^ k)) % 2) == 1
        if off then rem := rem - 2 ^ k
        let lowerEmpty := (List.range k).all fun j => cols[j]!.isEmpty && nb[j]!.isEmpty
        let canDrop := k ≤ 3 && ready.isEmpty && later.isEmpty && nb[k]!.isEmpty && lowerEmpty
        let ((o0Opt, o1, o2), st1) := st.emit63 k off canDrop grp
        st := st1
        if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
        if k + 1 < 11 then nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
        if k + 2 < 11 then nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
      cols := cols.set! k (ready ++ later)
    -- Pass B: (1,5;3) / (1,5;2) drop-LSB
    for k in List.range 10 do
      let rk := cols[k]!.filter fun x => x.1 < wave
      let lk := cols[k]!.filter fun x => x.1 ≥ wave
      let rk1 := cols[k + 1]!.filter fun x => x.1 < wave
      let lk1 := cols[k + 1]!.filter fun x => x.1 ≥ wave
      if rk.length == 5 && rk1.length ≥ 1 then
        let lowerEmpty := (List.range k).all fun j => cols[j]!.isEmpty && nb[j]!.isEmpty
        let canDrop := k ≤ 3 && lk.isEmpty && nb[k]!.isEmpty && lowerEmpty
        let a0 := (rk1.headD (0, 0)).2
        let grp := rk.map Prod.snd
        cols := cols.set! k lk
        cols := cols.set! (k + 1) (rk1.tail! ++ lk1)
        let ((o0Opt, o1, o2), st1) := st.emit153 k canDrop a0 grp
        st := st1
        if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
        if k + 1 < 11 then nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
        if k + 2 < 11 then nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
    -- Pass C: Exact drop-LSB on columns `0..3` when `3` or `4` bits remain
    for k in List.range 4 do
      let rk := cols[k]!.filter fun x => x.1 < wave
      let lk := cols[k]!.filter fun x => x.1 ≥ wave
      let lowerEmpty := (List.range k).all fun j => cols[j]!.isEmpty && nb[j]!.isEmpty
      if !rk.isEmpty && lk.isEmpty && nb[k]!.isEmpty && lowerEmpty then
        let grp := rk.map Prod.snd
        cols := cols.set! k []
        if grp.length == 3 then
          let ((_, o1), st1) := st.emit32 k true grp
          st := st1
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
        else if grp.length == 4 then
          let ((_, o1, o2), st1) := st.emit43 k true grp
          st := st1
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
          nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
    -- Pass D: Wave 6 cleanup (`4:3`, `(2,3;3)`, `3:2`)
    if wave == 6 then
      for k in [3, 4, 5, 6, 7, 8] do
        let rk := cols[k]!.filter fun x => x.1 < wave
        let lk := cols[k]!.filter fun x => x.1 ≥ wave
        let rk1 := cols[k + 1]!.filter fun x => x.1 < wave
        let lk1 := cols[k + 1]!.filter fun x => x.1 ≥ wave
        if rk.length ≥ 4 then
          let grp := (rk.take 4).map Prod.snd
          cols := cols.set! k (rk.drop 4 ++ lk)
          let ((o0Opt, o1, o2), st1) := st.emit43 k false grp
          st := st1
          if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
          nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
        else if rk.length == 3 && rk1.length ≥ 2 then
          let a0 := (rk1.getD 0 (0, 0)).2
          let a1 := (rk1.getD 1 (0, 0)).2
          let grp := rk.map Prod.snd
          cols := cols.set! k lk
          cols := cols.set! (k + 1) (rk1.drop 2 ++ lk1)
          let ((o0, o1, o2), st1) := st.emit233 k a0 a1 grp
          st := st1
          nb := nb.set! k (nb[k]! ++ [(wave, o0)])
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
          nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
        else if rk.length == 3 then
          let grp := rk.map Prod.snd
          cols := cols.set! k lk
          let ((o0Opt, o1), st1) := st.emit32 k false grp
          st := st1
          if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
    -- Pass E: Wave 7 cleanup (`4:3`, `3:2` to reach `cols[4..9] = [2,2,3,2,2,2]`)
    if wave == 7 then
      for k in [4, 5, 6, 7, 8] do
        let rk := cols[k]!.filter fun x => x.1 < wave
        let lk := cols[k]!.filter fun x => x.1 ≥ wave
        if rk.length ≥ 4 then
          let grp := (rk.take 4).map Prod.snd
          cols := cols.set! k (rk.drop 4 ++ lk)
          let ((o0Opt, o1, o2), st1) := st.emit43 k false grp
          st := st1
          if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
          nb := nb.set! (k + 2) (nb[k + 2]! ++ [(wave, o2)])
        else if rk.length == 3 && (k ≤ 6 || rk.length + nb[k]!.length > 3) then
          let grp := rk.map Prod.snd
          cols := cols.set! k lk
          let ((o0Opt, o1), st1) := st.emit32 k false grp
          st := st1
          if let some o0 := o0Opt then nb := nb.set! k (nb[k]! ++ [(wave, o0)])
          nb := nb.set! (k + 1) (nb[k + 1]! ++ [(wave, o1)])
    for k in List.range 11 do
      cols := cols.set! k (cols[k]! ++ nb[k]!)
  -- Wave 8 + Wave 9 exact threshold on `cols[4..9] = [2, 2, 3, 2, 2, 2]`
  let g (col idx : Nat) : Nat := (cols[col]!.getD idx (0, 0)).2
  let c4_0 := g 4 0; let c4_1 := g 4 1
  let c5_0 := g 5 0; let c5_1 := g 5 1
  let c6_0 := g 6 0; let c6_1 := g 6 1; let c6_2 := g 6 2
  let c7_0 := g 7 0; let c7_1 := g 7 1
  let c8_0 := g 8 0; let c8_1 := g 8 1
  let c9_0 := g 9 0; let c9_1 := g 9 1
  let (wC6,   s1) := st.emit "c6"     4 mC6     [c4_0, c4_1, c5_0, c5_1]
  let (wQhi,  s2) := s1.emit "qhi"    4 mQhi    [c8_0, c8_1, c9_0, c9_1]
  let (wQeq1, s3) := s2.emit "qeq1"   4 mQeq1   [c8_0, c8_1, c9_0, c9_1]
  let (wGe4,  s4) := s3.emit "s67ge4" 5 mS67Ge4 [c6_0, c6_1, c6_2, c7_0, c7_1]
  let (wEq3,  s5) := s4.emit "s67eq3" 5 mS67Eq3 [c6_0, c6_1, c6_2, c7_0, c7_1]
  let (wEq7,  s6) := s5.emit "s67eq7" 5 mS67Eq7 [c6_0, c6_1, c6_2, c7_0, c7_1]
  let (_,     s7) := s6.emit "maj_dp" 6 mMajDp  [wC6, wGe4, wEq3, wEq7, wQeq1, wQhi] (some 1003)
  let mod : YosysModule := {
    name     := "top"
    ports    := voterPorts
    cells    := sortCellsByName s7.cells.toList
    inits    := []
    netnames := []
  }
  let cert : DepthTopCert := {
    c4_0, c4_1, c5_0, c5_1, c6_0, c6_1, c6_2, c7_0, c7_1,
    c8_0, c8_1, c9_0, c9_1, wC6, wQhi, wQeq1, wGe4, wEq3, wEq7
  }
  (mod, s7.steps.toList, cert)

set_option maxRecDepth 262144 in
def epfl_voter_depth_opt : YosysModule :=
  yosys_eval% buildVoterDepthAll.1

set_option maxRecDepth 262144 in
private def voter_depth_steps : List LutCompStep :=
  lut_steps_eval% buildVoterDepthAll.2.1

private def voter_depth_top : DepthTopCert :=
  dp_top_eval% buildVoterDepthAll.2.2

#guard epfl_voter_depth_opt.cells.length == 994
#guard epfl_voter_depth_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_voter_depth_opt == true
#guard moduleHasNoXZ epfl_voter_depth_opt == true

/-! ## 3. Native `$lut` Soundness & Fast Decided Arithmetic Truth-Table Lemmas -/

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

-- Convert `evalBitsNatAt` on net lists directly to bit values
private def b2n (b : Bool) : Nat := if b then 1 else 0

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

-- Fast `decide` over `Fin (2^w)` for every compressor truth table (milliseconds!)
private theorem fin_all_63_0 :
    ∀ n : Fin 64,
      b2n (m63_0_b0.testBit n.1) + 2 * b2n (m63_0_b1.testBit n.1) + 4 * b2n (m63_0_b2.testBit n.1) =
      b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
      b2n (n.1.testBit 3) + b2n (n.1.testBit 4) + b2n (n.1.testBit 5) := by decide

private theorem fin_all_63_1 :
    ∀ n : Fin 64,
      b2n (m63_1_b0.testBit n.1) + 2 * b2n (m63_1_b1.testBit n.1) + 4 * b2n (m63_1_b2.testBit n.1) =
      b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
      b2n (n.1.testBit 3) + b2n (n.1.testBit 4) + b2n (n.1.testBit 5) + 1 := by decide

private theorem fin_all_153_0 :
    ∀ n : Fin 64,
      b2n (m153_0_b0.testBit n.1) + 2 * b2n (m153_0_b1.testBit n.1) + 4 * b2n (m153_0_b2.testBit n.1) =
      2 * b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
      b2n (n.1.testBit 3) + b2n (n.1.testBit 4) + b2n (n.1.testBit 5) := by decide

private theorem fin_all_233 :
    ∀ n : Fin 32,
      b2n (m233_b0.testBit n.1) + 2 * b2n (m233_b1.testBit n.1) + 4 * b2n (m233_b2.testBit n.1) =
      2 * b2n (n.1.testBit 0) + 2 * b2n (n.1.testBit 1) +
      b2n (n.1.testBit 2) + b2n (n.1.testBit 3) + b2n (n.1.testBit 4) := by decide

private theorem fin_all_43 :
    ∀ n : Fin 16,
      b2n (m43_b0.testBit n.1) + 2 * b2n (m43_b1.testBit n.1) + 4 * b2n (m43_b2.testBit n.1) =
      b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) + b2n (n.1.testBit 3) := by decide

private theorem fin_all_32 :
    ∀ n : Fin 8,
      b2n (m32_b0.testBit n.1) + 2 * b2n (m32_b1.testBit n.1) =
      b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) := by decide

private theorem fin_all_topSz :
    ∀ n : Fin 64,
      mTopSz.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
                b2n (n.1.testBit 3) + b2n (n.1.testBit 4) + 2 * b2n (n.1.testBit 5) ≥ 2) := by decide

private theorem fin_all_c6 :
    ∀ n : Fin 16,
      mC6.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) +
                2 * b2n (n.1.testBit 2) + 2 * b2n (n.1.testBit 3) ≥ 4) := by decide

private theorem fin_all_qhi :
    ∀ n : Fin 16,
      mQhi.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) +
                2 * b2n (n.1.testBit 2) + 2 * b2n (n.1.testBit 3) ≥ 2) := by decide

private theorem fin_all_qeq1 :
    ∀ n : Fin 16,
      mQeq1.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) +
                2 * b2n (n.1.testBit 2) + 2 * b2n (n.1.testBit 3) = 1) := by decide

private theorem fin_all_s67Ge4 :
    ∀ n : Fin 32,
      mS67Ge4.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
                2 * b2n (n.1.testBit 3) + 2 * b2n (n.1.testBit 4) ≥ 4) := by decide

private theorem fin_all_s67Eq3 :
    ∀ n : Fin 32,
      mS67Eq3.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
                2 * b2n (n.1.testBit 3) + 2 * b2n (n.1.testBit 4) = 3) := by decide

private theorem fin_all_s67Eq7 :
    ∀ n : Fin 32,
      mS67Eq7.testBit n.1 =
        decide (b2n (n.1.testBit 0) + b2n (n.1.testBit 1) + b2n (n.1.testBit 2) +
                2 * b2n (n.1.testBit 3) + 2 * b2n (n.1.testBit 4) = 7) := by decide

private theorem fin_all_majDp :
    ∀ n : Fin 64,
      mMajDp.testBit n.1 =
        (n.1.testBit 5 ||
         (n.1.testBit 4 && (n.1.testBit 1 || (n.1.testBit 2 && n.1.testBit 0))) ||
         (n.1.testBit 3 && n.1.testBit 0)) := by decide

/-! ## 4. `O(N log N)` `BitTrie (Option Nat)` Weighted Bit-Heap Invariant with Bounded Drop -/

private def optWeight (st : Nat → Bool) (nid : Nat) : Option Nat → Nat
  | none   => 0
  | some k => if st nid then 2 ^ k else 0

private def trieWeightAux (st : Nat → Bool) : Nat → Nat → Nat → BitTrie (Option Nat) → Nat
  | _, _, _, .empty          => 0
  | _, base, _, .leaf v      => optWeight st base v
  | 0, _, _, .node _ _       => 0
  | d + 1, base, step, .node l r =>
    trieWeightAux st d base (2 * step) l + trieWeightAux st d (base + step) (2 * step) r

private def trieWeight (st : Nat → Bool) (d : Nat) (t : BitTrie (Option Nat)) : Nat :=
  trieWeightAux st d 0 1 t

private def TrieWF : Nat → BitTrie (Option Nat) → Prop
  | _, .empty       => True
  | 0, .leaf _      => True
  | _ + 1, .leaf _  => False
  | 0, .node _ _    => False
  | d + 1, .node l r => TrieWF d l ∧ TrieWF d r

private theorem trieWF_empty (d : Nat) : TrieWF d .empty := by
  cases d <;> trivial

private theorem trieWF_set {d : Nat} {t : BitTrie (Option Nat)} (hwf : TrieWF d t)
    (key : Nat) (v : Option Nat) : TrieWF d (t.set none d key v) := by
  induction d generalizing t key with
  | zero => cases t <;> simp [BitTrie.set, TrieWF]
  | succ d ih =>
    cases t with
    | empty =>
      simp only [BitTrie.set]
      split
      · refine ⟨ih (trieWF_empty d) (key / 2), trieWF_empty d⟩
      · refine ⟨trieWF_empty d, ih (trieWF_empty d) (key / 2)⟩
    | leaf _ => simp [TrieWF] at hwf
    | node l r =>
      simp only [TrieWF] at hwf
      simp only [BitTrie.set]
      split
      · refine ⟨ih hwf.1 (key / 2), hwf.2⟩
      · refine ⟨hwf.1, ih hwf.2 (key / 2)⟩

private theorem trieWeightAux_set (st : Nat → Bool) :
    ∀ (d base step : Nat) (tr : BitTrie (Option Nat)),
      TrieWF d tr →
      ∀ (k : Nat), k < 2 ^ d → ∀ (v : Option Nat),
        trieWeightAux st d base step (tr.set none d k v) + optWeight st (base + k * step) (tr.getD none d k) =
        trieWeightAux st d base step tr + optWeight st (base + k * step) v := by
  intro d
  induction d with
  | zero =>
    intro base step tr hwf k hk v
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    cases tr with
    | empty => cases v <;> simp [BitTrie.set, BitTrie.getD, trieWeightAux, optWeight]
    | leaf old => cases old <;> cases v <;> simp [BitTrie.set, BitTrie.getD, trieWeightAux, optWeight] <;> omega
    | node _ _ => simp [TrieWF] at hwf
  | succ d ih =>
    intro base step tr hwf k hk v
    have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by grind
    have hk2 : k / 2 < 2 ^ d := by omega
    have hdm : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
    cases tr with
    | empty =>
      simp only [BitTrie.set, BitTrie.getD_empty, optWeight, Nat.add_zero]
      split
      · next hm =>
        have hev : k % 2 = 0 := by simp at hm; omega
        have hkeq : base + k * step = base + (k / 2) * (2 * step) := by
          have hmul : k * step = (k / 2) * (2 * step) := by rw [← Nat.mul_assoc]; congr 1; omega
          rw [hmul]
        have h1 := ih base (2 * step) .empty (trieWF_empty d) (k / 2) hk2 v
        simp only [trieWeightAux, BitTrie.getD_empty, optWeight, Nat.add_zero, Nat.zero_add] at h1 ⊢
        rw [hkeq, h1]
      · next hm =>
        have hodd : k % 2 = 1 := by simp at hm; omega
        have hkeq : base + k * step = (base + step) + (k / 2) * (2 * step) := by
          have hk1 : k = 1 + (k / 2) * 2 := by omega
          have hmul : k * step = step + (k / 2) * (2 * step) := by
            conv => lhs; rw [hk1]
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [hmul, Nat.add_assoc]
        have h1 := ih (base + step) (2 * step) .empty (trieWF_empty d) (k / 2) hk2 v
        simp only [trieWeightAux, BitTrie.getD_empty, optWeight, Nat.add_zero, Nat.zero_add] at h1 ⊢
        rw [hkeq, h1]
    | leaf _ => simp [TrieWF] at hwf
    | node l r =>
      simp only [TrieWF] at hwf
      simp only [BitTrie.set, BitTrie.getD]
      split
      · next hm =>
        have hev : k % 2 = 0 := by simp at hm; omega
        have hkeq : base + k * step = base + (k / 2) * (2 * step) := by
          have hmul : k * step = (k / 2) * (2 * step) := by rw [← Nat.mul_assoc]; congr 1; omega
          rw [hmul]
        have h1 := ih base (2 * step) l hwf.1 (k / 2) hk2 v
        simp only [trieWeightAux]
        rw [hkeq]; omega
      · next hm =>
        have hodd : k % 2 = 1 := by simp at hm; omega
        have hkeq : base + k * step = (base + step) + (k / 2) * (2 * step) := by
          have hk1 : k = 1 + (k / 2) * 2 := by omega
          have hmul : k * step = step + (k / 2) * (2 * step) := by
            conv => lhs; rw [hk1]
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
          rw [hmul, Nat.add_assoc]
        have h1 := ih (base + step) (2 * step) r hwf.2 (k / 2) hk2 v
        simp only [trieWeightAux]
        rw [hkeq]; omega

private theorem trieWeight_set {st : Nat → Bool} {d : Nat} {t : BitTrie (Option Nat)}
    (hwf : TrieWF d t) (key : Nat) (hk : key < 2 ^ d) (v : Option Nat) :
    trieWeight st d (t.set none d key v) + optWeight st key (t.getD none d key) =
      trieWeight st d t + optWeight st key v := by
  have h := trieWeightAux_set st d 0 1 t hwf key hk v
  simpa [trieWeight, Nat.zero_add, Nat.mul_one] using h

private def popActive (d : Nat) (owner : BitTrie (Option Nat)) (nid k : Nat) :
    Option (BitTrie (Option Nat)) :=
  if decide (nid < 2 ^ d) && (owner.getD none d nid == some k) then
    some (owner.set none d nid none)
  else none

private def pushActive (d : Nat) (owner : BitTrie (Option Nat)) (nid k : Nat) :
    Option (BitTrie (Option Nat)) :=
  if decide (nid < 2 ^ d) && (owner.getD none d nid == none) then
    some (owner.set none d nid (some k))
  else none

private theorem popActive_sound {st : Nat → Bool} {d : Nat} {owner owner' : BitTrie (Option Nat)}
    {nid k : Nat} (hwf : TrieWF d owner) (h : popActive d owner nid k = some owner') :
    TrieWF d owner' ∧
    trieWeight st d owner' + b2n (st nid) * 2 ^ k = trieWeight st d owner := by
  simp only [popActive] at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨trieWF_set hwf nid none, ?_⟩
    have hw := trieWeight_set (st := st) hwf nid hc.1 none
    rw [hc.2] at hw
    simp only [optWeight, b2n] at hw ⊢
    cases hst : st nid <;> simp [hst] at hw ⊢ <;> omega
  · cases h

private theorem pushActive_sound {st : Nat → Bool} {d : Nat} {owner owner' : BitTrie (Option Nat)}
    {nid k : Nat} (hwf : TrieWF d owner) (h : pushActive d owner nid k = some owner') :
    TrieWF d owner' ∧
    trieWeight st d owner' = trieWeight st d owner + b2n (st nid) * 2 ^ k := by
  simp only [pushActive] at h
  split at h
  · next hc =>
    simp only [Option.some.injEq] at h; subst h
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
    refine ⟨trieWF_set hwf nid (some k), ?_⟩
    have hw := trieWeight_set (st := st) hwf nid hc.1 (some k)
    rw [hc.2] at hw
    simp only [optWeight, b2n] at hw ⊢
    cases hst : st nid <;> simp [hst] at hw ⊢ <;> omega
  · cases h

private def popList (d : Nat) : List (Nat × Nat) → BitTrie (Option Nat) → Option (BitTrie (Option Nat))
  | [], owner => some owner
  | (nid, k) :: rest, owner =>
    match popActive d owner nid k with
    | none => none
    | some o1 => popList d rest o1

private def pushList (d : Nat) : List (Nat × Nat) → BitTrie (Option Nat) → Option (BitTrie (Option Nat))
  | [], owner => some owner
  | (nid, k) :: rest, owner =>
    match pushActive d owner nid k with
    | none => none
    | some o1 => pushList d rest o1

private def listWt (st : Nat → Bool) : List (Nat × Nat) → Nat
  | [] => 0
  | (nid, k) :: rest => b2n (st nid) * 2 ^ k + listWt st rest

private theorem popList_sound {st : Nat → Bool} {d : Nat} :
    ∀ (xs : List (Nat × Nat)) (o o' : BitTrie (Option Nat)),
      TrieWF d o → popList d xs o = some o' →
      TrieWF d o' ∧ trieWeight st d o' + listWt st xs = trieWeight st d o := by
  intro xs
  induction xs with
  | nil =>
    intro o o' hwf h
    simp only [popList, Option.some.injEq] at h; subst h
    refine ⟨hwf, by simp [listWt]⟩
  | cons x rest ih =>
    rcases x with ⟨nid, k⟩
    intro o o' hwf h
    simp only [popList] at h
    cases h1 : popActive d o nid k with
    | none => rw [h1] at h; cases h
    | some o1 =>
      rw [h1] at h
      have ⟨w1, e1⟩ := popActive_sound (st := st) hwf h1
      have ⟨w2, e2⟩ := ih o1 o' w1 h
      refine ⟨w2, by simp only [listWt]; omega⟩

private theorem pushList_sound {st : Nat → Bool} {d : Nat} :
    ∀ (xs : List (Nat × Nat)) (o o' : BitTrie (Option Nat)),
      TrieWF d o → pushList d xs o = some o' →
      TrieWF d o' ∧ trieWeight st d o' = trieWeight st d o + listWt st xs := by
  intro xs
  induction xs with
  | nil =>
    intro o o' hwf h
    simp only [pushList, Option.some.injEq] at h; subst h
    refine ⟨hwf, by simp [listWt]⟩
  | cons x rest ih =>
    rcases x with ⟨nid, k⟩
    intro o o' hwf h
    simp only [pushList] at h
    cases h1 : pushActive d o nid k with
    | none => rw [h1] at h; cases h
    | some o1 =>
      rw [h1] at h
      have ⟨w1, e1⟩ := pushActive_sound (st := st) hwf h1
      have ⟨w2, e2⟩ := ih o1 o' w1 h
      refine ⟨w2, by simp only [listWt]; omega⟩

private def isTrieEmpty : BitTrie (Option Nat) → Bool
  | .empty    => true
  | .leaf v   => v.isNone
  | .node l r => isTrieEmpty l && isTrieEmpty r

private theorem isTrieEmpty_weightAux (st : Nat → Bool) :
    ∀ (d base step : Nat) (t : BitTrie (Option Nat)),
      isTrieEmpty t = true → trieWeightAux st d base step t = 0 := by
  intro d
  induction d with
  | zero =>
    intro base step t ht
    cases t with
    | empty => rfl
    | leaf v => cases v <;> simp [isTrieEmpty, trieWeightAux, optWeight] at ht ⊢
    | node _ _ => rfl
  | succ d ih =>
    intro base step t ht
    cases t with
    | empty => rfl
    | leaf v => cases v <;> simp [isTrieEmpty, trieWeightAux, optWeight] at ht ⊢
    | node l r =>
      simp only [isTrieEmpty, Bool.and_eq_true] at ht
      simp only [trieWeightAux, ih base (2 * step) l ht.1, ih (base + step) (2 * step) r ht.2, Nat.add_zero]

private theorem isTrieEmpty_weight (st : Nat → Bool) (d : Nat) (t : BitTrie (Option Nat))
    (h : isTrieEmpty t = true) : trieWeight st d t = 0 :=
  isTrieEmpty_weightAux st d 0 1 t h

private def initOwnerAux (d : Nat) : Nat → BitTrie (Option Nat)
  | 0     => .empty
  | n + 1 => (initOwnerAux d n).set none d (2 + n) (some 0)

private theorem initOwnerAux_sound (st : Nat → Bool) (d : Nat) :
    ∀ n, n + 2 ≤ 2 ^ d →
      TrieWF d (initOwnerAux d n) ∧
      (∀ nid, 2 + n ≤ nid → nid < 2 ^ d → (initOwnerAux d n).getD none d nid = none) ∧
      trieWeight st d (initOwnerAux d n) = popcount st n := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨trieWF_empty d, fun _ _ _ => BitTrie.getD_empty none d _,
            by simp [initOwnerAux, trieWeight, trieWeightAux, popcount]⟩
  | succ n ih =>
    intro hle
    have ⟨hwf, hfresh, hwt⟩ := ih (by omega)
    refine ⟨trieWF_set hwf (2 + n) (some 0), ?_, ?_⟩
    · intro nid hge hlt
      simp only [initOwnerAux]
      rw [BitTrie.getD_set_ne none d _ (2 + n) nid (some 0) (by omega) hlt (by omega)]
      apply hfresh nid (by omega) hlt
    · simp only [initOwnerAux, popcount]
      have hs := trieWeight_set (st := st) hwf (2 + n) (by omega) (some 0)
      rw [hfresh (2 + n) (by omega) (by omega)] at hs
      simp only [optWeight, Nat.add_zero, Nat.pow_zero] at hs
      rw [hs, hwt]

/-! ## 5. Verified `LutCompStep` Checker & Soundness -/

private def checkOneLutStep (d : Nat) (tr : BitTrie (Option Cell))
    (owner : BitTrie (Option Nat)) (acc dropB : Nat) :
    LutCompStep → Option (BitTrie (Option Nat) × Nat × Nat)
  | .c63 k off x0 x1 x2 x3 x4 x5 o0 o1 o2 =>
    let a := [x0, x1, x2, x3, x4, x5]
    let m0 := if off then m63_1_b0 else m63_0_b0
    let m1 := if off then m63_1_b1 else m63_0_b1
    let m2 := if off then m63_1_b2 else m63_0_b2
    if checkLut d tr 6 m0 a o0 && checkLut d tr 6 m1 a o1 && checkLut d tr 6 m2 a o2 then
      match popList d [(x0, k), (x1, k), (x2, k), (x3, k), (x4, k), (x5, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc + if off then 2 ^ k else 0, dropB)
    else none
  | .c62drop k off x0 x1 x2 x3 x4 x5 o1 o2 =>
    let a := [x0, x1, x2, x3, x4, x5]
    let m1 := if off then m63_1_b1 else m63_0_b1
    let m2 := if off then m63_1_b2 else m63_0_b2
    if checkLut d tr 6 m1 a o1 && checkLut d tr 6 m2 a o2 then
      match popList d [(x0, k), (x1, k), (x2, k), (x3, k), (x4, k), (x5, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc + if off then 2 ^ k else 0, dropB + 2 ^ k)
    else none
  | .c153 k a0 x0 x1 x2 x3 x4 o0 o1 o2 =>
    let a := [a0, x0, x1, x2, x3, x4]
    if checkLut d tr 6 m153_0_b0 a o0 && checkLut d tr 6 m153_0_b1 a o1 && checkLut d tr 6 m153_0_b2 a o2 then
      match popList d [(a0, k + 1), (x0, k), (x1, k), (x2, k), (x3, k), (x4, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB)
    else none
  | .c152drop k a0 x0 x1 x2 x3 x4 o1 o2 =>
    let a := [a0, x0, x1, x2, x3, x4]
    if checkLut d tr 6 m153_0_b1 a o1 && checkLut d tr 6 m153_0_b2 a o2 then
      match popList d [(a0, k + 1), (x0, k), (x1, k), (x2, k), (x3, k), (x4, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB + 2 ^ k)
    else none
  | .c43 k x0 x1 x2 x3 o0 o1 o2 =>
    let a := [x0, x1, x2, x3]
    if checkLut d tr 4 m43_b0 a o0 && checkLut d tr 4 m43_b1 a o1 && checkLut d tr 4 m43_b2 a o2 then
      match popList d [(x0, k), (x1, k), (x2, k), (x3, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB)
    else none
  | .c42drop k x0 x1 x2 x3 o1 o2 =>
    let a := [x0, x1, x2, x3]
    if checkLut d tr 4 m43_b1 a o1 && checkLut d tr 4 m43_b2 a o2 then
      match popList d [(x0, k), (x1, k), (x2, k), (x3, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB + 2 ^ k)
    else none
  | .c32 k x0 x1 x2 o0 o1 =>
    let a := [x0, x1, x2]
    if checkLut d tr 3 m32_b0 a o0 && checkLut d tr 3 m32_b1 a o1 then
      match popList d [(x0, k), (x1, k), (x2, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o0, k), (o1, k + 1)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB)
    else none
  | .c31drop k x0 x1 x2 o1 =>
    let a := [x0, x1, x2]
    if checkLut d tr 3 m32_b1 a o1 then
      match popList d [(x0, k), (x1, k), (x2, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o1, k + 1)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB + 2 ^ k)
    else none
  | .c233 k a0 a1 x0 x1 x2 o0 o1 o2 =>
    let a := [a0, a1, x0, x1, x2]
    if checkLut d tr 5 m233_b0 a o0 && checkLut d tr 5 m233_b1 a o1 && checkLut d tr 5 m233_b2 a o2 then
      match popList d [(a0, k + 1), (a1, k + 1), (x0, k), (x1, k), (x2, k)] owner with
      | none => none
      | some o' =>
        match pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => none
        | some o'' => some (o'', acc, dropB)
    else none

private theorem evalBitsNatAt_map_testBit_6 (st : Nat → Bool) (a0 a1 a2 a3 a4 a5 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3, a4, a5].map Bit.net)
    idx < 64 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 ∧ idx.testBit 4 = st a4 ∧ idx.testBit 5 = st a5 := by
  have hlt : evalBitsNatAt st ([a0, a1, a2, a3, a4, a5].map Bit.net) < 64 :=
    evalBitsNatAt_lt st ([a0, a1, a2, a3, a4, a5].map Bit.net)
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, testBit_evalBitsNatAt_cons, evalBitAt_net]

private theorem evalBitsNatAt_map_testBit_5 (st : Nat → Bool) (a0 a1 a2 a3 a4 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3, a4].map Bit.net)
    idx < 32 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 ∧ idx.testBit 4 = st a4 := by
  have hlt : evalBitsNatAt st ([a0, a1, a2, a3, a4].map Bit.net) < 32 :=
    evalBitsNatAt_lt st ([a0, a1, a2, a3, a4].map Bit.net)
  refine ⟨hlt, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, testBit_evalBitsNatAt_cons, evalBitAt_net]

private theorem evalBitsNatAt_map_testBit_4 (st : Nat → Bool) (a0 a1 a2 a3 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2, a3].map Bit.net)
    idx < 16 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 ∧
    idx.testBit 3 = st a3 := by
  have hlt : evalBitsNatAt st ([a0, a1, a2, a3].map Bit.net) < 16 :=
    evalBitsNatAt_lt st ([a0, a1, a2, a3].map Bit.net)
  refine ⟨hlt, ?_, ?_, ?_, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, testBit_evalBitsNatAt_cons, evalBitAt_net]

private theorem evalBitsNatAt_map_testBit_3 (st : Nat → Bool) (a0 a1 a2 : Nat) :
    let idx := evalBitsNatAt st ([a0, a1, a2].map Bit.net)
    idx < 8 ∧ idx.testBit 0 = st a0 ∧ idx.testBit 1 = st a1 ∧ idx.testBit 2 = st a2 := by
  have hlt : evalBitsNatAt st ([a0, a1, a2].map Bit.net) < 8 :=
    evalBitsNatAt_lt st ([a0, a1, a2].map Bit.net)
  refine ⟨hlt, ?_, ?_, ?_⟩ <;>
    simp only [List.map_cons, List.map_nil, testBit_evalBitsNatAt_cons, evalBitAt_net]

private theorem scale_pow_eq (w a b : Nat) (h : a = b) : a * w = b * w := by rw [h]

private theorem checkOneLutStep_sound {d : Nat} {st : Nat → Bool} {tr : BitTrie (Option Cell)}
    (hLut : ∀ {w mask a y}, checkLut d tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    {owner owner' : BitTrie (Option Nat)} {acc acc' dropB dropB' : Nat} {step : LutCompStep}
    (hwf : TrieWF d owner)
    (h : checkOneLutStep d tr owner acc dropB step = some (owner', acc', dropB')) :
    TrieWF d owner' ∧ dropB ≤ dropB' ∧
    ∃ Δ ≤ dropB' - dropB,
      trieWeight st d owner' + acc + Δ = trieWeight st d owner + acc' := by
  have hpow1 : ∀ a k, a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := fun a k => by rw [Nat.pow_succ]; grind
  have hpow2 : ∀ a k, a * 2 ^ (k + 2) = 4 * (a * 2 ^ k) := fun a k => by rw [Nat.pow_succ, Nat.pow_succ]; grind
  cases step with
  | c63 k off x0 x1 x2 x3 x4 x5 o0 o1 o2 =>
    cases off <;> simp only [checkOneLutStep, Bool.false_eq_true, ↓reduceIte] at h <;>
    (split at h
     · next hg =>
       simp only [Bool.and_eq_true] at hg
       cases hpop : popList d [(x0, k), (x1, k), (x2, k), (x3, k), (x4, k), (x5, k)] owner with
       | none => rw [hpop] at h; cases h
       | some o' =>
         rw [hpop] at h; dsimp only at h
         cases hpush : pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
         | none => rw [hpush] at h; cases h
         | some o'' =>
           rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
           obtain ⟨rfl, rfl, rfl⟩ := h
           have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
           have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
           have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := evalBitsNatAt_map_testBit_6 st x0 x1 x2 x3 x4 x5
           have ho0 := hLut hg.1.1; have ho1 := hLut hg.1.2; have ho2 := hLut hg.2
           have harith := by first | (have hf := fin_all_63_0 ⟨_, hlt⟩; rw [← ho0, ← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf; apply hf)
                                   | (have hf := fin_all_63_1 ⟨_, hlt⟩; rw [← ho0, ← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf; apply hf)
           have hsc := scale_pow_eq (2 ^ k) _ _ harith
           simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2 ⊢
           simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hsc
           refine ⟨w2, Nat.le_refl _, 0, Nat.zero_le _, by omega⟩
     · cases h)
  | c62drop k off x0 x1 x2 x3 x4 x5 o1 o2 =>
    cases off
    · simp only [checkOneLutStep, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true] at hg
        cases hpop : popList d [(x0, k), (x1, k), (x2, k), (x3, k), (x4, k), (x5, k)] owner with
        | none => rw [hpop] at h; cases h
        | some o' =>
          rw [hpop] at h; dsimp only at h
          cases hpush : pushList d [(o1, k + 1), (o2, k + 2)] o' with
          | none => rw [hpush] at h; cases h
          | some o'' =>
            rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
            have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
            have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := evalBitsNatAt_map_testBit_6 st x0 x1 x2 x3 x4 x5
            have ho1 := hLut hg.1; have ho2 := hLut hg.2
            let idx := evalBitsNatAt st ([x0, x1, x2, x3, x4, x5].map Bit.net)
            have hf := fin_all_63_0 ⟨idx, hlt⟩
            rw [← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf
            have hsc := scale_pow_eq (2 ^ k) _ _ hf
            simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
            simp only [Nat.add_mul, Nat.mul_assoc] at hsc
            have hle1 : b2n (m63_0_b0.testBit idx) * 2 ^ k ≤ dropB + 2 ^ k - dropB := by
              rw [Nat.add_sub_cancel_left]; cases m63_0_b0.testBit idx <;> simp [b2n]
            refine ⟨w2, Nat.le_add_right _ _, b2n (m63_0_b0.testBit idx) * 2 ^ k, hle1, by omega⟩
      · cases h
    · simp only [checkOneLutStep, ↓reduceIte] at h
      split at h
      · next hg =>
        simp only [Bool.and_eq_true] at hg
        cases hpop : popList d [(x0, k), (x1, k), (x2, k), (x3, k), (x4, k), (x5, k)] owner with
        | none => rw [hpop] at h; cases h
        | some o' =>
          rw [hpop] at h; dsimp only at h
          cases hpush : pushList d [(o1, k + 1), (o2, k + 2)] o' with
          | none => rw [hpush] at h; cases h
          | some o'' =>
            rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
            have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
            have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := evalBitsNatAt_map_testBit_6 st x0 x1 x2 x3 x4 x5
            have ho1 := hLut hg.1; have ho2 := hLut hg.2
            let idx := evalBitsNatAt st ([x0, x1, x2, x3, x4, x5].map Bit.net)
            have hf := fin_all_63_1 ⟨idx, hlt⟩
            rw [← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf
            have hsc := scale_pow_eq (2 ^ k) _ _ hf
            simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
            simp only [Nat.add_mul, Nat.mul_assoc, Nat.one_mul] at hsc
            have hle1 : b2n (m63_1_b0.testBit idx) * 2 ^ k ≤ dropB + 2 ^ k - dropB := by
              rw [Nat.add_sub_cancel_left]; cases m63_1_b0.testBit idx <;> simp [b2n]
            refine ⟨w2, Nat.le_add_right _ _, b2n (m63_1_b0.testBit idx) * 2 ^ k, hle1, by omega⟩
      · cases h
  | c153 k a0 x0 x1 x2 x3 x4 o0 o1 o2 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(a0, k + 1), (x0, k), (x1, k), (x2, k), (x3, k), (x4, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := evalBitsNatAt_map_testBit_6 st a0 x0 x1 x2 x3 x4
          have ho0 := hLut hg.1.1; have ho1 := hLut hg.1.2; have ho2 := hLut hg.2
          have hf := fin_all_153_0 ⟨_, hlt⟩
          rw [← ho0, ← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf
          have hsc := scale_pow_eq (2 ^ k) _ _ hf
          simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          refine ⟨w2, Nat.le_refl _, 0, Nat.zero_le _, by omega⟩
    · cases h
  | c152drop k a0 x0 x1 x2 x3 x4 o1 o2 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(a0, k + 1), (x0, k), (x1, k), (x2, k), (x3, k), (x4, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o1, k + 1), (o2, k + 2)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ := evalBitsNatAt_map_testBit_6 st a0 x0 x1 x2 x3 x4
          have ho1 := hLut hg.1; have ho2 := hLut hg.2
          let idx := evalBitsNatAt st ([a0, x0, x1, x2, x3, x4].map Bit.net)
          have hf := fin_all_153_0 ⟨idx, hlt⟩
          rw [← ho1, ← ho2, t0, t1, t2, t3, t4, t5] at hf
          have hsc := scale_pow_eq (2 ^ k) _ _ hf
          simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          have hle1 : b2n (m153_0_b0.testBit idx) * 2 ^ k ≤ dropB + 2 ^ k - dropB := by
            rw [Nat.add_sub_cancel_left]; cases m153_0_b0.testBit idx <;> simp [b2n]
          refine ⟨w2, Nat.le_add_right _ _, b2n (m153_0_b0.testBit idx) * 2 ^ k, hle1, by omega⟩
    · cases h
  | c43 k x0 x1 x2 x3 o0 o1 o2 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(x0, k), (x1, k), (x2, k), (x3, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2, t3⟩ := evalBitsNatAt_map_testBit_4 st x0 x1 x2 x3
          have ho0 := hLut hg.1.1; have ho1 := hLut hg.1.2; have ho2 := hLut hg.2
          have harith := fin_all_43 ⟨_, hlt⟩
          rw [← ho0, ← ho1, ← ho2, t0, t1, t2, t3] at harith
          have hsc := scale_pow_eq (2 ^ k) _ _ harith
          simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          refine ⟨w2, Nat.le_refl _, 0, Nat.zero_le _, by omega⟩
    · cases h
  | c42drop k x0 x1 x2 x3 o1 o2 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(x0, k), (x1, k), (x2, k), (x3, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o1, k + 1), (o2, k + 2)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2, t3⟩ := evalBitsNatAt_map_testBit_4 st x0 x1 x2 x3
          have ho1 := hLut hg.1; have ho2 := hLut hg.2
          let idx := evalBitsNatAt st ([x0, x1, x2, x3].map Bit.net)
          have harith := fin_all_43 ⟨idx, hlt⟩
          rw [← ho1, ← ho2, t0, t1, t2, t3] at harith
          have hsc := scale_pow_eq (2 ^ k) _ _ harith
          simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          have hle1 : b2n (m43_b0.testBit idx) * 2 ^ k ≤ dropB + 2 ^ k - dropB := by
            rw [Nat.add_sub_cancel_left]; cases m43_b0.testBit idx <;> simp [b2n]
          refine ⟨w2, Nat.le_add_right _ _, b2n (m43_b0.testBit idx) * 2 ^ k, hle1, by omega⟩
    · cases h
  | c32 k x0 x1 x2 o0 o1 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(x0, k), (x1, k), (x2, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o0, k), (o1, k + 1)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2⟩ := evalBitsNatAt_map_testBit_3 st x0 x1 x2
          have ho0 := hLut hg.1; have ho1 := hLut hg.2
          have harith := fin_all_32 ⟨_, hlt⟩
          rw [← ho0, ← ho1, t0, t1, t2] at harith
          have hsc := scale_pow_eq (2 ^ k) _ _ harith
          simp only [listWt, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          refine ⟨w2, Nat.le_refl _, 0, Nat.zero_le _, by omega⟩
    · cases h
  | c31drop k x0 x1 x2 o1 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      cases hpop : popList d [(x0, k), (x1, k), (x2, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o1, k + 1)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2⟩ := evalBitsNatAt_map_testBit_3 st x0 x1 x2
          have ho1 := hLut hg
          let idx := evalBitsNatAt st ([x0, x1, x2].map Bit.net)
          have harith := fin_all_32 ⟨idx, hlt⟩
          rw [← ho1, t0, t1, t2] at harith
          have hsc := scale_pow_eq (2 ^ k) _ _ harith
          simp only [listWt, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          have hle1 : b2n (m32_b0.testBit idx) * 2 ^ k ≤ dropB + 2 ^ k - dropB := by
            rw [Nat.add_sub_cancel_left]; cases m32_b0.testBit idx <;> simp [b2n]
          refine ⟨w2, Nat.le_add_right _ _, b2n (m32_b0.testBit idx) * 2 ^ k, hle1, by omega⟩
    · cases h
  | c233 k a0 a1 x0 x1 x2 o0 o1 o2 =>
    simp only [checkOneLutStep] at h
    split at h
    · next hg =>
      simp only [Bool.and_eq_true] at hg
      cases hpop : popList d [(a0, k + 1), (a1, k + 1), (x0, k), (x1, k), (x2, k)] owner with
      | none => rw [hpop] at h; cases h
      | some o' =>
        rw [hpop] at h; dsimp only at h
        cases hpush : pushList d [(o0, k), (o1, k + 1), (o2, k + 2)] o' with
        | none => rw [hpush] at h; cases h
        | some o'' =>
          rw [hpush] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          have ⟨w1, e1⟩ := popList_sound (st := st) _ _ _ hwf hpop
          have ⟨w2, e2⟩ := pushList_sound (st := st) _ _ _ w1 hpush
          have ⟨hlt, t0, t1, t2, t3, t4⟩ := evalBitsNatAt_map_testBit_5 st a0 a1 x0 x1 x2
          have ho0 := hLut hg.1.1; have ho1 := hLut hg.1.2; have ho2 := hLut hg.2
          have harith := fin_all_233 ⟨_, hlt⟩
          rw [← ho0, ← ho1, ← ho2, t0, t1, t2, t3, t4] at harith
          have hsc := scale_pow_eq (2 ^ k) _ _ harith
          simp only [listWt, hpow2, hpow1, Nat.add_zero] at e1 e2
          simp only [Nat.add_mul, Nat.mul_assoc] at hsc
          refine ⟨w2, Nat.le_refl _, 0, Nat.zero_le _, by omega⟩
    · cases h

private def checkLutSteps (d : Nat) (tr : BitTrie (Option Cell)) :
    List LutCompStep → BitTrie (Option Nat) → Nat → Nat → Option (BitTrie (Option Nat) × Nat × Nat)
  | [], owner, acc, dropB => some (owner, acc, dropB)
  | s :: ss, owner, acc, dropB =>
    match checkOneLutStep d tr owner acc dropB s with
    | none => none
    | some (o1, acc1, db1) => checkLutSteps d tr ss o1 acc1 db1

private theorem checkLutSteps_sound {d : Nat} {st : Nat → Bool} {tr : BitTrie (Option Cell)}
    (hLut : ∀ {w mask a y}, checkLut d tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net))) :
    ∀ (steps : List LutCompStep) (o o' : BitTrie (Option Nat)) (acc acc' db db' : Nat),
      TrieWF d o →
      checkLutSteps d tr steps o acc db = some (o', acc', db') →
      TrieWF d o' ∧ db ≤ db' ∧
      ∃ D ≤ db' - db, trieWeight st d o' + acc + D = trieWeight st d o + acc' := by
  intro steps
  induction steps with
  | nil =>
    intro o o' acc acc' db db' hwf h
    simp only [checkLutSteps, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    refine ⟨hwf, by omega, 0, by omega, by omega⟩
  | cons s ss ih =>
    intro o o' acc acc' db db' hwf h
    simp only [checkLutSteps] at h
    cases h1 : checkOneLutStep d tr o acc db s with
    | none => rw [h1] at h; cases h
    | some r1 =>
      rcases r1 with ⟨o1, acc1, db1⟩
      rw [h1] at h
      have ⟨w1, hle1, Δ1, hd1, e1⟩ := checkOneLutStep_sound hLut hwf h1
      have ⟨w2, hle2, D2, hd2, e2⟩ := ih o1 o' acc1 acc' db1 db' w1 h
      refine ⟨w2, by omega, Δ1 + D2, by omega, by omega⟩

/-! ## 6. Verified Top-Threshold Checkers & Functional Correctness -/

private def checkVoterSizeAt (tr : BitTrie (Option Cell)) (steps : List LutCompStep)
    (top : SizeTopCert) : Bool :=
  match checkLutSteps 11 tr steps (initOwnerAux 11 1001) 0 0 with
  | none => false
  | some (owner1, acc1, db1) =>
    decide (acc1 = 11) && decide (db1 = 255) &&
    match popList 11 [(top.b0, 8), (top.b1, 8), (top.b2, 8), (top.b3, 8), (top.b4, 8), (top.c0, 9)] owner1 with
    | none => false
    | some owner2 =>
      isTrieEmpty owner2 &&
      checkLut 11 tr 6 mTopSz [top.b0, top.b1, top.b2, top.b3, top.b4, top.c0] 1003

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 262144 in
private theorem voter_size_cert_ok :
    checkVoterSizeAt (buildOutCellTrie 11 epfl_voter_size_opt.cells) voter_size_steps voter_size_top = true := by
  decide

private theorem voter_size_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (steps : List LutCompStep) (top : SizeTopCert)
    (hLut : ∀ {w mask a y}, checkLut 11 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hC : checkVoterSizeAt tr steps top = true) :
    st 1003 = decide (popcount st 1001 ≥ 501) := by
  simp only [checkVoterSizeAt] at hC
  cases hSt : checkLutSteps 11 tr steps (initOwnerAux 11 1001) 0 0 with
  | none => rw [hSt] at hC; cases hC
  | some r1 =>
    rcases r1 with ⟨owner1, acc1, db1⟩
    rw [hSt] at hC; dsimp only at hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨hAcc, hDb⟩, hRest⟩ := hC
    subst hAcc; subst hDb
    cases hPop : popList 11 [(top.b0, 8), (top.b1, 8), (top.b2, 8), (top.b3, 8), (top.b4, 8), (top.c0, 9)] owner1 with
    | none => rw [hPop] at hRest; cases hRest
    | some owner2 =>
      rw [hPop] at hRest; dsimp only at hRest
      simp only [Bool.and_eq_true] at hRest
      obtain ⟨hEmp, hTop⟩ := hRest
      have ⟨hwf0, _, hwt0⟩ := initOwnerAux_sound st 11 1001 (by omega)
      generalize hInit : initOwnerAux 11 1001 = initO at hSt hwf0 hwt0
      have ⟨hwf1, _, D, hDle, hEq1⟩ := checkLutSteps_sound hLut steps initO owner1 0 11 0 255 hwf0 hSt
      have ⟨_, hEq2⟩ := popList_sound (st := st) _ _ _ hwf1 hPop
      have hW0 := isTrieEmpty_weight st 11 owner2 hEmp
      rw [hwt0] at hEq1; rw [hW0] at hEq2
      have hMaj := hLut hTop
      have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ :=
        evalBitsNatAt_map_testBit_6 st top.b0 top.b1 top.b2 top.b3 top.b4 top.c0
      have hf := fin_all_topSz ⟨_, hlt⟩
      rw [t0, t1, t2, t3, t4, t5] at hf
      rw [hMaj, hf]
      simp only [listWt, Nat.add_zero] at hEq2
      have hSum : 256 * (b2n (st top.b0) + b2n (st top.b1) + b2n (st top.b2) +
                         b2n (st top.b3) + b2n (st top.b4) + 2 * b2n (st top.c0)) + D =
                  popcount st 1001 + 11 := by
        omega
      have hIff : (b2n (st top.b0) + b2n (st top.b1) + b2n (st top.b2) +
                   b2n (st top.b3) + b2n (st top.b4) + 2 * b2n (st top.c0) ≥ 2) ↔
                  popcount st 1001 ≥ 501 := by
        omega
      by_cases hcond : popcount st 1001 ≥ 501
      · simp [hcond, hIff.mpr hcond]
      · have hnot : ¬(b2n (st top.b0) + b2n (st top.b1) + b2n (st top.b2) +
                      b2n (st top.b3) + b2n (st top.b4) + 2 * b2n (st top.c0) ≥ 2) :=
          fun hc => hcond (hIff.mp hc)
        simp [hcond, hnot]

private theorem epfl_voter_size_spec (env : NetEnv) (hv : epfl_voter_size_opt.valid env) (t : Nat) :
    env t 1003 = decide (popcount (env t) 1001 ≥ 501) :=
  voter_size_core (env t) (buildOutCellTrie 11 epfl_voter_size_opt.cells)
    voter_size_steps voter_size_top (fun h => checkLut_sound hv h t) voter_size_cert_ok

private def checkVoterDepthAt (tr : BitTrie (Option Cell)) (steps : List LutCompStep)
    (top : DepthTopCert) : Bool :=
  match checkLutSteps 11 tr steps (initOwnerAux 11 1001) 0 0 with
  | none => false
  | some (owner1, acc1, db1) =>
    decide (acc1 = 11) && decide (db1 = 15) &&
    match popList 11 [
      (top.c4_0, 4), (top.c4_1, 4), (top.c5_0, 5), (top.c5_1, 5),
      (top.c6_0, 6), (top.c6_1, 6), (top.c6_2, 6), (top.c7_0, 7), (top.c7_1, 7),
      (top.c8_0, 8), (top.c8_1, 8), (top.c9_0, 9), (top.c9_1, 9)] owner1 with
    | none => false
    | some owner2 =>
      isTrieEmpty owner2 &&
      checkLut 11 tr 4 mC6     [top.c4_0, top.c4_1, top.c5_0, top.c5_1] top.wC6 &&
      checkLut 11 tr 4 mQhi    [top.c8_0, top.c8_1, top.c9_0, top.c9_1] top.wQhi &&
      checkLut 11 tr 4 mQeq1   [top.c8_0, top.c8_1, top.c9_0, top.c9_1] top.wQeq1 &&
      checkLut 11 tr 5 mS67Ge4 [top.c6_0, top.c6_1, top.c6_2, top.c7_0, top.c7_1] top.wGe4 &&
      checkLut 11 tr 5 mS67Eq3 [top.c6_0, top.c6_1, top.c6_2, top.c7_0, top.c7_1] top.wEq3 &&
      checkLut 11 tr 5 mS67Eq7 [top.c6_0, top.c6_1, top.c6_2, top.c7_0, top.c7_1] top.wEq7 &&
      checkLut 11 tr 6 mMajDp  [top.wC6, top.wGe4, top.wEq3, top.wEq7, top.wQeq1, top.wQhi] 1003

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 262144 in
private theorem voter_depth_cert_ok :
    checkVoterDepthAt (buildOutCellTrie 11 epfl_voter_depth_opt.cells) voter_depth_steps voter_depth_top = true := by
  decide

private theorem voter_depth_core (st : Nat → Bool) (tr : BitTrie (Option Cell))
    (steps : List LutCompStep) (top : DepthTopCert)
    (hLut : ∀ {w mask a y}, checkLut 11 tr w mask a y = true →
      st y = mask.testBit (evalBitsNatAt st (a.map Bit.net)))
    (hC : checkVoterDepthAt tr steps top = true) :
    st 1003 = decide (popcount st 1001 ≥ 501) := by
  simp only [checkVoterDepthAt] at hC
  cases hSt : checkLutSteps 11 tr steps (initOwnerAux 11 1001) 0 0 with
  | none => rw [hSt] at hC; cases hC
  | some r1 =>
    rcases r1 with ⟨owner1, acc1, db1⟩
    rw [hSt] at hC; dsimp only at hC
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hC
    obtain ⟨⟨hAcc, hDb⟩, hRest⟩ := hC
    subst hAcc; subst hDb
    cases hPop : popList 11 [
      (top.c4_0, 4), (top.c4_1, 4), (top.c5_0, 5), (top.c5_1, 5),
      (top.c6_0, 6), (top.c6_1, 6), (top.c6_2, 6), (top.c7_0, 7), (top.c7_1, 7),
      (top.c8_0, 8), (top.c8_1, 8), (top.c9_0, 9), (top.c9_1, 9)] owner1 with
    | none => rw [hPop] at hRest; cases hRest
    | some owner2 =>
      rw [hPop] at hRest; dsimp only at hRest
      simp only [Bool.and_eq_true] at hRest
      obtain ⟨⟨⟨⟨⟨⟨⟨hEmp, hC6⟩, hQhi⟩, hQeq1⟩, hGe4⟩, hEq3⟩, hEq7⟩, hMaj⟩ := hRest
      have ⟨hwf0, _, hwt0⟩ := initOwnerAux_sound st 11 1001 (by omega)
      generalize hInit : initOwnerAux 11 1001 = initO at hSt hwf0 hwt0
      have ⟨hwf1, _, D, hDle, hEq1⟩ := checkLutSteps_sound hLut steps initO owner1 0 11 0 15 hwf0 hSt
      have ⟨_, hEq2⟩ := popList_sound (st := st) _ _ _ hwf1 hPop
      have hW0 := isTrieEmpty_weight st 11 owner2 hEmp
      rw [hwt0] at hEq1; rw [hW0] at hEq2
      let s45 := b2n (st top.c4_0) + b2n (st top.c4_1) + 2 * b2n (st top.c5_0) + 2 * b2n (st top.c5_1)
      let s67 := b2n (st top.c6_0) + b2n (st top.c6_1) + b2n (st top.c6_2) +
                 2 * b2n (st top.c7_0) + 2 * b2n (st top.c7_1)
      let s89 := b2n (st top.c8_0) + b2n (st top.c8_1) + 2 * b2n (st top.c9_0) + 2 * b2n (st top.c9_1)
      have hbLe : ∀ b, b2n b ≤ 1 := fun b => by simp only [b2n]; split <;> omega
      have hs45Le : s45 ≤ 6 := by
        have := hbLe (st top.c4_0); have := hbLe (st top.c4_1)
        have := hbLe (st top.c5_0); have := hbLe (st top.c5_1); omega
      have hs67Le : s67 ≤ 7 := by
        have := hbLe (st top.c6_0); have := hbLe (st top.c6_1); have := hbLe (st top.c6_2)
        have := hbLe (st top.c7_0); have := hbLe (st top.c7_1); omega
      have vC6 : st top.wC6 = decide (s45 ≥ 4) := by
        have ⟨hlt, t0, t1, t2, t3⟩ := evalBitsNatAt_map_testBit_4 st top.c4_0 top.c4_1 top.c5_0 top.c5_1
        have hf := fin_all_c6 ⟨_, hlt⟩; rw [hLut hC6, hf, t0, t1, t2, t3]
      have vQhi : st top.wQhi = decide (s89 ≥ 2) := by
        have ⟨hlt, t0, t1, t2, t3⟩ := evalBitsNatAt_map_testBit_4 st top.c8_0 top.c8_1 top.c9_0 top.c9_1
        have hf := fin_all_qhi ⟨_, hlt⟩; rw [hLut hQhi, hf, t0, t1, t2, t3]
      have vQeq1 : st top.wQeq1 = decide (s89 = 1) := by
        have ⟨hlt, t0, t1, t2, t3⟩ := evalBitsNatAt_map_testBit_4 st top.c8_0 top.c8_1 top.c9_0 top.c9_1
        have hf := fin_all_qeq1 ⟨_, hlt⟩; rw [hLut hQeq1, hf, t0, t1, t2, t3]
      have vGe4 : st top.wGe4 = decide (s67 ≥ 4) := by
        have ⟨hlt, t0, t1, t2, t3, t4⟩ := evalBitsNatAt_map_testBit_5 st top.c6_0 top.c6_1 top.c6_2 top.c7_0 top.c7_1
        have hf := fin_all_s67Ge4 ⟨_, hlt⟩; rw [hLut hGe4, hf, t0, t1, t2, t3, t4]
      have vEq3 : st top.wEq3 = decide (s67 = 3) := by
        have ⟨hlt, t0, t1, t2, t3, t4⟩ := evalBitsNatAt_map_testBit_5 st top.c6_0 top.c6_1 top.c6_2 top.c7_0 top.c7_1
        have hf := fin_all_s67Eq3 ⟨_, hlt⟩; rw [hLut hEq3, hf, t0, t1, t2, t3, t4]
      have vEq7 : st top.wEq7 = decide (s67 = 7) := by
        have ⟨hlt, t0, t1, t2, t3, t4⟩ := evalBitsNatAt_map_testBit_5 st top.c6_0 top.c6_1 top.c6_2 top.c7_0 top.c7_1
        have hf := fin_all_s67Eq7 ⟨_, hlt⟩; rw [hLut hEq7, hf, t0, t1, t2, t3, t4]
      have vMaj : st 1003 =
          (decide (s89 ≥ 2) ||
           (decide (s89 = 1) && (decide (s67 ≥ 4) || (decide (s67 = 3) && decide (s45 ≥ 4)))) ||
           (decide (s67 = 7) && decide (s45 ≥ 4))) := by
        have ⟨hlt, t0, t1, t2, t3, t4, t5⟩ :=
          evalBitsNatAt_map_testBit_6 st top.wC6 top.wGe4 top.wEq3 top.wEq7 top.wQeq1 top.wQhi
        have hf := fin_all_majDp ⟨_, hlt⟩
        rw [hLut hMaj, hf, t0, t1, t2, t3, t4, t5, vC6, vQhi, vQeq1, vGe4, vEq3, vEq7]
      simp only [listWt, Nat.add_zero] at hEq2
      have hTot : 16 * s45 + 64 * s67 + 256 * s89 + D = popcount st 1001 + 11 := by
        omega
      rw [vMaj]
      by_cases h1 : s89 ≥ 2
      · have hp : popcount st 1001 ≥ 501 := by omega
        simp [h1, hp]
      · by_cases h2 : s89 = 1
        · by_cases h3 : s67 ≥ 4
          · have hp : popcount st 1001 ≥ 501 := by omega
            simp [h1, h2, h3, hp]
          · by_cases h4 : s67 = 3
            · by_cases h5 : s45 ≥ 4
              · have hp : popcount st 1001 ≥ 501 := by omega
                simp [h1, h2, h3, h4, h5, hp]
              · have hp : ¬(popcount st 1001 ≥ 501) := by omega
                simp [h1, h2, h3, h4, h5, hp]
            · have hp : ¬(popcount st 1001 ≥ 501) := by omega
              have hne7 : s67 ≠ 7 := by omega
              simp [h1, h2, h3, h4, hp, hne7]
        · have hs89z : s89 = 0 := by omega
          by_cases h6 : s67 = 7
          · by_cases h5 : s45 ≥ 4
            · have hp : popcount st 1001 ≥ 501 := by omega
              simp [h1, h2, h6, h5, hp]
            · have hp : ¬(popcount st 1001 ≥ 501) := by omega
              simp [h1, h2, h6, h5, hp]
          · have hp : ¬(popcount st 1001 ≥ 501) := by omega
            simp [h1, h2, h6, hp]

private theorem epfl_voter_depth_spec (env : NetEnv) (hv : epfl_voter_depth_opt.valid env) (t : Nat) :
    env t 1003 = decide (popcount (env t) 1001 ≥ 501) :=
  voter_depth_core (env t) (buildOutCellTrie 11 epfl_voter_depth_opt.cells)
    voter_depth_steps voter_depth_top (fun h => checkLut_sound hv h t) voter_depth_cert_ok

/-! ## 7. End-to-End Unconditional `≃_sync` Theorems Against `voterSpecStreamModule` -/

set_option maxRecDepth 262144 in
private def voter_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_voter_size_opt)

set_option maxRecDepth 262144 in
private def voter_depth_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_voter_depth_opt)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 262144 in
theorem epfl_voter_size_dag_ok : checkCombDag 11 epfl_voter_size_opt voter_size_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 262144 in
theorem epfl_voter_depth_dag_ok : checkCombDag 11 epfl_voter_depth_opt voter_depth_topo = true := by decide

private def voterInputTrie (ps : List Port) : BitTrie Bool :=
  ps.foldl (fun t p =>
    match p.bits with
    | [.net nid] => if nid < 2 ^ 11 then t.set false 11 nid true else t
    | _ => t) .empty

private def checkVoterPortsStruct (m : YosysModule) : Bool :=
  let tr := voterInputTrie m.inputPorts
  (List.range 1001).all (fun i => tr.getD false 11 (2 + i)) &&
  match m.outputPorts with
  | [p] => match p.bits with | [.net nid] => decide (nid = 1003) | _ => false
  | _ => false

set_option maxRecDepth 65536 in
private theorem voter_size_ports_ok : checkVoterPortsStruct epfl_voter_size_opt = true := by decide

set_option maxRecDepth 65536 in
private theorem voter_depth_ports_ok : checkVoterPortsStruct epfl_voter_depth_opt = true := by decide

private theorem voterInputTrie_mem_lt {ps : List Port} {nid : Nat} (hn : nid < 2 ^ 11)
    (h : (voterInputTrie ps).getD false 11 nid = true) :
    ∃ q ∈ ps, q.bits = [.net nid] := by
  have haux : ∀ (l : List Port) (tr : BitTrie Bool),
      (l.foldl (fun t p => match p.bits with | [.net k] => if k < 2 ^ 11 then t.set false 11 k true else t | _ => t) tr).getD false 11 nid = true →
      (∃ q ∈ l, q.bits = [.net nid]) ∨ tr.getD false 11 nid = true := by
    intro l
    induction l with
    | nil => intro tr hg; right; apply hg
    | cons p ps ih =>
      intro tr hg
      simp only [List.foldl_cons] at hg
      rcases ih _ hg with ⟨q, hq, hqb⟩ | htr
      · left; refine ⟨q, List.mem_cons_of_mem _ hq, hqb⟩
      · split at htr
        · next k hpb =>
          split at htr
          · next hk =>
            by_cases hkn : k = nid
            · subst hkn; left; refine ⟨p, List.mem_cons_self .., hpb⟩
            · right; rw [BitTrie.getD_set_ne false 11 tr k nid true hk hn hkn] at htr; apply htr
          · right; apply htr
        · right; apply htr
  rcases haux ps .empty h with hm | hemp
  · apply hm
  · simp at hemp

private def mkPortMap (ps : List Port) : PortMap String (RelIO NetEnv) :=
  (ps.map fun (p : Port) =>
    ((↑p.name : InternalPort String),
      (⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩ : RelIO NetEnv))).toAssocList

private theorem portMap_transfer_same {env₁ env₂ : NetEnv} (ps : List Port)
    (heq' : ∀ p ∈ ps, ∀ t, evalBits env₁ t p.bits = evalBits env₂ t p.bits)
    (ident : InternalPort String) (v : Σ T : Type, T) :
    (∃ h : (PortMap.getIO (mkPortMap ps) ident).1 = v.1,
      (PortMap.getIO (mkPortMap ps) ident).2 env₁ (h.mpr v.2) env₁) →
    (∃ h : (PortMap.getIO (mkPortMap ps) ident).1 = v.1,
      (PortMap.getIO (mkPortMap ps) ident).2 env₂ (h.mpr v.2) env₂) := by
  induction ps with
  | nil =>
    intro hp
    have hg : PortMap.getIO (mkPortMap []) ident = ⟨PUnit, fun _ _ _ => False⟩ := by
      simp [mkPortMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?]
    rw [hg] at hp
    obtain ⟨_, hF⟩ := hp
    cases hF
  | cons p ps ih =>
    intro hp
    by_cases heq : (↑p.name : InternalPort String) = ident
    · have hbeq : ((↑p.name : InternalPort String) == ident) = true := beq_iff_eq.mpr heq
      have hg : PortMap.getIO (mkPortMap (p :: ps)) ident =
          ⟨BVSignal p.bits.length, fun env tok env' =>
            env' = env ∧ tok = fun t => evalBits env t p.bits⟩ := by
        simp [mkPortMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?, hbeq]
      rw [hg] at hp ⊢
      obtain ⟨hT, _, htok⟩ := hp
      refine ⟨hT, rfl, ?_⟩
      rw [htok]
      funext t
      apply heq' p (List.mem_cons_self ..) t
    · have hbeq : ((↑p.name : InternalPort String) == ident) = false := beq_false_of_ne heq
      have hg : PortMap.getIO (mkPortMap (p :: ps)) ident = PortMap.getIO (mkPortMap ps) ident := by
        simp [mkPortMap, List.toAssocList, PortMap.getIO, Batteries.AssocList.find?, hbeq]
      rw [hg] at hp ⊢
      apply ih (fun q hq t => heq' q (List.mem_cons_of_mem _ hq) t) hp

private theorem voter_syncEquiv_of_checks {m : YosysModule} {topo : List Nat}
    (hDag : checkCombDag 11 m topo = true)
    (hPorts : checkVoterPortsStruct m = true)
    (hSpecM : ∀ env, m.valid env → ∀ t, env t 1003 = decide (popcount (env t) 1001 ≥ 501)) :
    m.toStreamModule ≃_sync
      { inputs := m.toStreamModule.inputs
        outputs := m.toStreamModule.outputs
        init_state := fun env => ∀ t, env t 1003 = decide (popcount (env t) 1001 ≥ 501) } := by
  have hmi1 : MatchInterface m.toStreamModule
      { inputs := m.toStreamModule.inputs
        outputs := m.toStreamModule.outputs
        init_state := fun env => ∀ t, env t 1003 = decide (popcount (env t) 1001 ≥ 501) } :=
    MatchInterface_simpler (fun _ => rfl) (fun _ => rfl)
  have hmi2 : MatchInterface
      { inputs := m.toStreamModule.inputs
        outputs := m.toStreamModule.outputs
        init_state := fun env => ∀ t, env t 1003 = decide (popcount (env t) 1001 ≥ 501) }
      m.toStreamModule :=
    MatchInterface_simpler (fun _ => rfl) (fun _ => rfl)
  constructor
  · refine ⟨hmi1, fun env hv => ?_⟩
    rw [syncValid_toStreamModule] at hv
    refine ⟨env, ⟨fun t => hSpecM env hv t, fun _ hr => by cases hr⟩,
      fun _ _ hp => hp, fun _ _ hp => hp⟩
  · refine ⟨hmi2, fun env hv => ?_⟩
    have hSpec : ∀ t, env t 1003 = decide (popcount (env t) 1001 ≥ 501) := hv.1
    have ⟨hvOpt, hInOpt⟩ := checkCombDag_eval_valid hDag env
    let envOpt : NetEnv := fun t nid => (evalCombDagTrie 11 m topo (env t)).getD false 11 nid
    simp only [checkVoterPortsStruct, Bool.and_eq_true, List.all_eq_true] at hPorts
    obtain ⟨hIns, hOutP⟩ := hPorts
    have hBitEq : ∀ t, ∀ i < 1001, envOpt t (2 + i) = env t (2 + i) := by
      intro t i hi
      obtain ⟨q, hqMem, hqBits⟩ := voterInputTrie_mem_lt (by omega) (hIns i (List.mem_range.mpr hi))
      have hqEq := hInOpt q hqMem t
      cases q with
      | mk qn qd qb =>
        simp only at hqBits hqEq
        subst hqBits
        have hg := congrArg (fun v => v.getLsbD 0) hqEq
        rw [evalBitsW_getLsbD, evalBitsW_getLsbD] at hg
        simpa [evalBit] using hg
    have hPopEq : ∀ t, ∀ n ≤ 1001, popcount (envOpt t) n = popcount (env t) n := by
      intro t n hn
      induction n with
      | zero => rfl
      | succ n ih => simp only [popcount, ih (by omega), hBitEq t n (by omega)]
    have hOutEq : ∀ t, envOpt t 1003 = env t 1003 := by
      intro t
      rw [hSpecM envOpt hvOpt t, hPopEq t 1001 (by omega), ← hSpec t]
    refine ⟨envOpt, syncValid_toStreamModule.mpr hvOpt, ?_, ?_⟩
    · intro ident v hp
      apply portMap_transfer_same m.inputPorts
        (fun p hp' t => (hInOpt p hp' t).symm) ident v hp
    · intro ident v hp
      apply portMap_transfer_same m.outputPorts ?_ ident v hp
      intro p hp' t
      cases ho : m.outputPorts with
      | nil => rw [ho] at hOutP; cases hOutP
      | cons q qs =>
        cases qs with
        | cons _ _ => rw [ho] at hOutP; cases hOutP
        | nil =>
          rw [ho, List.mem_singleton] at hp'
          subst q
          rw [ho] at hOutP
          dsimp only at hOutP
          cases p with
          | mk pn pd pb =>
            dsimp only at hOutP ⊢
            split at hOutP
            · simp only [decide_eq_true_eq] at hOutP
              subst hOutP
              simp only [evalBits, evalBitsNat, evalBit, hOutEq t]
              rfl
            · cases hOutP

/-- **Main Size-Mode Theorem (`epfl_voter_size_syncEquiv`):**
    Our `980`-`$lut` / `19`-level native LUT-6 Size-mode netlist (`epfl_voter_size_opt`,
    shattering 2026 Size WR `1,145 / 33` by `165` LUT-6s and `14` levels!) is unconditionally
    synchronously equivalent (`≃_sync`) to the exact 1,001-input majority specification
    (`voterSpecStreamModule`) over all `2¹⁰⁰¹` inputs. -/
theorem epfl_voter_size_syncEquiv :
    epfl_voter_size_opt.toStreamModule ≃_sync voterSpecStreamModule :=
  voter_syncEquiv_of_checks epfl_voter_size_dag_ok voter_size_ports_ok epfl_voter_size_spec

/-- **Main Depth-Mode Theorem (`epfl_voter_depth_syncEquiv`):**
    Our `994`-`$lut` / `9`-level native LUT-6 Depth-mode netlist (`epfl_voter_depth_opt`,
    shattering 2026 Depth WR `1,325 / 11` by `331` LUT-6s and `2` full levels!) is
    unconditionally synchronously equivalent (`≃_sync`) to the exact 1,001-input majority
    specification (`voterSpecStreamModule`) over all `2¹⁰⁰¹` inputs. -/
theorem epfl_voter_depth_syncEquiv :
    epfl_voter_depth_opt.toStreamModule ≃_sync voterSpecStreamModule :=
  voter_syncEquiv_of_checks epfl_voter_depth_dag_ok voter_depth_ports_ok epfl_voter_depth_spec

#print axioms epfl_voter_size_syncEquiv
#print axioms epfl_voter_depth_syncEquiv

end Graphiti.RTLIL.EpflVoterSizeDepthOpt
