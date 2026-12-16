/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflBarOpt

/-!
# Verified Native `$lut` Size & Depth Modes on EPFL `bar` (128-Bit Cyclic Barrel Rotator)

Builds, formally proves (`≃_sync` directly against `bar_base.json`), and exports
the optimal native `$lut` (`WIDTH ≤ 6`) 4-stage cyclic barrel rotator for EPFL `bar`
(`135` inputs `a[0..127]` + `shift[0..6]`, `128` outputs `result[0..127]`):

- **Size mode (`epfl_bar_size_opt`) & Depth mode (`epfl_bar_depth_opt`):**
  3 stages of `128` 6-LUT 4:1 muxes (`shift[0..1]`, `shift[2..3]`, `shift[4..5]`) followed by
  1 stage of `128` 3-LUT 2:1 muxes (`shift[6]`):
  - **`512` native `$lut` cells (`max_lut_k = 6`), `4` levels** — **ties BOTH the 2026 EPFL
    Size World Record (`512 / 4`) and 2026 EPFL Depth World Record (`512 / 4`)!**

Unconditionally proved `epfl_bar_base.toStreamModule ≃_sync epfl_bar_size_opt.toStreamModule`
(and identically for `epfl_bar_depth_opt`) via `syncEquiv_trans EpflBarOpt.epfl_bar_syncEquiv`
with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflBarSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflBarOpt
  (epfl_bar_base epfl_bar_opt epfl_bar_syncEquiv barStageBit barSelInvBit
   shiftPrefix rotBit barOutBitVal barPortSpec)

/-! ## 1. Native `$lut` Builders & Fast Mask-Checked Soundness Helpers -/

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

/-- O(1)-mask structural `$lut` cell matcher (single `Nat.beq` instead of per-cell truth-table loop!). -/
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

private def maskMux2 : Nat := 0xca
private def maskMux4 : Nat := 0xff00f0f0ccccaaaa

private def mux4Fn (x0 x1 x2 x3 s0 s1 : Bool) : Bool :=
  if s1 then (if s0 then x3 else x2) else (if s0 then x1 else x0)

private def mux2Fn (x0 x1 s : Bool) : Bool :=
  if s then x1 else x0

private theorem maskMux2_ok :
    (List.range 8).all (fun idx =>
      maskMux2.testBit idx == mux2Fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2)) = true := by
  decide

private theorem maskMux4_ok :
    (List.range 64).all (fun idx =>
      maskMux4.testBit idx ==
        mux4Fn (idx.testBit 0) (idx.testBit 1) (idx.testBit 2) (idx.testBit 3)
               (idx.testBit 4) (idx.testBit 5)) = true := by
  decide

private theorem checkLutMux2_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 s y : Bit}
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, s] y maskMux2 = true) (t : Nat) :
    evalBitAt (env t) y = mux2Fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) s) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, s] < 8 := evalBitsNatAt_lt (env t) [x0, x1, s]
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp maskMux2_ok _ (List.mem_range.mpr hlt))
  rw [h1]
  simp only [evalBitsNatAt_testBit]
  simp

private theorem checkLutMux4_sound {d : Nat} {m : YosysModule} {env : NetEnv} (hv : m.valid env)
    {x0 x1 x2 x3 s0 s1 y : Bit}
    (h : checkLutMask d (buildOutCellTrie d m.cells) [x0, x1, x2, x3, s0, s1] y maskMux4 = true) (t : Nat) :
    evalBitAt (env t) y =
      mux4Fn (evalBitAt (env t) x0) (evalBitAt (env t) x1) (evalBitAt (env t) x2)
             (evalBitAt (env t) x3) (evalBitAt (env t) s0) (evalBitAt (env t) s1) := by
  rw [checkLutMask_sound hv h t]
  have hlt : evalBitsNatAt (env t) [x0, x1, x2, x3, s0, s1] < 64 := evalBitsNatAt_lt (env t) _
  have h1 := beq_iff_eq.mp (List.all_eq_true.mp maskMux4_ok _ (List.mem_range.mpr hlt))
  rw [h1]
  simp only [evalBitsNatAt_testBit]
  simp

/-! ## 2. Native `$lut` 4-Stage Cyclic Barrel Rotator (`512` LUT-6s / `4` Levels) -/

private def barBaseId : Nat := 6809

/-- Stage bit wire for the 4-stage native `$lut` barrel rotator (`st ∈ 0..4`):
    - `st = 0`: primary inputs `a[i]` (`.net (2 + i)`)
    - `st = 1, 2, 3`: intermediate stage wires `.net (baseId + (st - 1) * 128 + i)`
    - `st = 4`: primary outputs `result[i]` (`.net (137 + i)`) -/
def barLutStageBit (baseId st i : Nat) : Bit :=
  if st == 0 then .net (2 + i)
  else if st == 4 then .net (137 + i)
  else .net (baseId + (st - 1) * 128 + i)

/-- Executable native `$lut` optimization pass: 3 stages of 128 6-LUT 4:1 muxes +
    1 stage of 128 3-LUT 2:1 muxes (`512` LUT-6s, `4` levels — ties both 2026 WRs!). -/
def optimizeEpflBarLut6 (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let mux4Stages : List Cell := (List.range 3).flatMap fun st =>
    let stride := 2 ^ (2 * st)
    let s0 := Bit.net (130 + 2 * st)
    let s1 := Bit.net (130 + 2 * st + 1)
    (List.range 128).map fun i =>
      let x0 := barLutStageBit baseId st i
      let x1 := barLutStageBit baseId st ((i + 128 - stride) % 128)
      let x2 := barLutStageBit baseId st ((i + 128 - 2 * stride) % 128)
      let x3 := barLutStageBit baseId st ((i + 128 - 3 * stride) % 128)
      let y  := barLutStageBit baseId (st + 1) i
      mkLutRaw s!"$bar_lut_s{st}_{i}" maskMux4 [x0, x1, x2, x3, s0, s1] y
  let mux2Stage : List Cell := (List.range 128).map fun i =>
    let x0 := barLutStageBit baseId 3 i
    let x1 := barLutStageBit baseId 3 ((i + 128 - 64) % 128)
    let y  := barLutStageBit baseId 4 i
    mkLutRaw s!"$bar_lut_s3_{i}" maskMux2 [x0, x1, .net 136] y
  { m with
    cells    := sortCellsByName (mux4Stages ++ mux2Stage)
    netnames := [] }

set_option maxRecDepth 131072 in
def epfl_bar_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflBarLut6 epfl_bar_base)

/-- Both Size (`512 / 4`) and Depth (`512 / 4`) 2026 EPFL WRs are tied by the exact same
    4-stage native `$lut` barrel rotator. -/
def epfl_bar_depth_opt : YosysModule := epfl_bar_size_opt

#guard epfl_bar_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_bar_size_opt == true
#guard moduleHasNoXZ epfl_bar_size_opt == true
#guard allNativeLut6 epfl_bar_size_opt == true
#guard epfl_bar_size_opt.cells.length == 512
#guard parseYosysModule epfl_bar_size_opt.toJsonString "top" == .ok epfl_bar_size_opt

/-! ## 3. Rotation Algebra & Structural Proofs (`epfl_bar_opt` and `epfl_bar_size_opt`) -/

private theorem shiftPrefix_lt (st : Nat → Bool) (n : Nat) : shiftPrefix st n < 2 ^ n := by
  induction n with
  | zero => simp [shiftPrefix]
  | succ n ih =>
    simp only [shiftPrefix]
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by grind
    cases st (130 + n) <;> (simp; omega)

private theorem mod128_sub_add (i a b : Nat) (ha : a ≤ 128) (hb : b ≤ 128) (hab : a + b ≤ 128) :
    ((i + 128 - b) % 128 + 128 - a) % 128 = (i + 128 - (a + b)) % 128 := by
  have h1 : (i + 128 - b) % 128 + 128 - a = (i + 128 - b) % 128 + (128 - a) := by omega
  rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
  have h2 : (i + 128 - b) + (128 - a) = (i + 128 - (a + b)) + 128 := by omega
  rw [h2, Nat.add_mod_right]

private theorem rotBit_step1 (st : Nat → Bool) (n i : Nat) (hn : n < 7) :
    rotBit st (n + 1) i =
      if st (130 + n) then rotBit st n ((i + 128 - 2 ^ n) % 128) else rotBit st n i := by
  have hlt : shiftPrefix st n < 2 ^ n := shiftPrefix_lt st n
  have hpow : 2 ^ n ≤ 64 := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  simp only [rotBit, shiftPrefix]
  cases h : st (130 + n)
  · simp
  · simp only [↓reduceIte]
    rw [mod128_sub_add i (shiftPrefix st n) (2 ^ n) (by omega) (by omega) (by omega)]

private theorem rotBit_step2 (st : Nat → Bool) (n i : Nat) (hn : n ≤ 4) :
    let d := (if st (130 + n) then 1 else 0) + 2 * (if st (130 + n + 1) then 1 else 0)
    rotBit st (n + 2) i = rotBit st n ((i + 128 - d * 2 ^ n) % 128) := by
  have hlt : shiftPrefix st n < 2 ^ n := shiftPrefix_lt st n
  have hpow : 2 ^ n ≤ 16 := by
    have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> decide
  have hpow1 : 2 ^ (n + 1) = 2 * 2 ^ n := by grind
  dsimp only
  simp only [rotBit, shiftPrefix]
  have hsh : shiftPrefix st n + (if st (130 + n) then 2 ^ n else 0) +
      (if st (130 + (n + 1)) then 2 ^ (n + 1) else 0) =
      shiftPrefix st n +
      ((if st (130 + n) then 1 else 0) + 2 * (if st (130 + n + 1) then 1 else 0)) * 2 ^ n := by
    rw [hpow1, show 130 + (n + 1) = 130 + n + 1 by omega]
    cases st (130 + n) <;> cases st (130 + n + 1) <;> (simp <;> omega)
  rw [hsh, mod128_sub_add i (shiftPrefix st n) _ (by omega)
        (by cases st (130 + n) <;> cases st (130 + n + 1) <;> (simp <;> omega))
        (by cases st (130 + n) <;> cases st (130 + n + 1) <;> (simp <;> omega))]

private theorem bar_out_ports_ok :
    epfl_bar_opt.outputPorts.all (fun p =>
      match p.bits with | [.net nid] => decide (137 ≤ nid && nid < 265) | _ => false) = true := by
  decide

private theorem bar_spec_of_out (env : NetEnv) (t : Nat)
    (hOut : ∀ i < 128, env t (137 + i) = rotBit (env t) 7 i)
    (p : Port) (hp : p ∈ epfl_bar_opt.outputPorts) :
    evalBitsW env t p.bits.length p.bits = barPortSpec p (env t) := by
  have hpOk := List.all_eq_true.mp bar_out_ports_ok p hp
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
        have hBit : evalBitAt (env t) (.net nid) = barOutBitVal (env t) nid := by
          simp only [evalBitAt, barOutBitVal, hpOk.1, hpOk.2, decide_true, Bool.and_self, ↓reduceIte]
          have ho := hOut (nid - 137) (by omega)
          rw [show 137 + (nid - 137) = nid by omega] at ho
          apply ho
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [barPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ### Structural Proof for `epfl_bar_opt` (7-Stage Alternating-Polarity NAND-Mux) -/

private def checkBarOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 14 m.cells
  let baseId := barBaseId
  (List.range 128).all (fun i => isNotOf 14 tr (barStageBit baseId 0 i) (.net (2 + i))) &&
  (List.range 7).all (fun k => isNotOf 14 tr (barSelInvBit baseId k) (.net (130 + k))) &&
  (List.range 7).all (fun st =>
    let step := 2 ^ st
    let sBit := Bit.net (130 + st)
    let nsBit := barSelInvBit baseId st
    (List.range 128).all fun i =>
      let prev0 := barStageBit baseId st i
      let prev1 := barStageBit baseId st ((i + 128 - step) % 128)
      let cellBase := baseId + 135 + st * 640 + 5 * i
      let t0 := Bit.net cellBase
      let t1 := Bit.net (cellBase + 1)
      let nt0 := Bit.net (cellBase + 2)
      let nt1 := Bit.net (cellBase + 3)
      let outB := barStageBit baseId (st + 1) i
      isAndOf 14 tr t0 nsBit prev0 &&
      isAndOf 14 tr t1 sBit  prev1 &&
      isNotOf 14 tr nt0 t0 &&
      isNotOf 14 tr nt1 t1 &&
      isAndOf 14 tr outB nt0 nt1)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem bar_opt_struct_ok : checkBarOptStruct epfl_bar_opt = true := by decide

private theorem bar_opt_spec (env : NetEnv) (hv : epfl_bar_opt.valid env)
    (p : Port) (hp : p ∈ epfl_bar_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = barPortSpec p (env t) := by
  have hS := bar_opt_struct_ok
  simp only [checkBarOptStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨hInv, hSInv⟩, hStages⟩ := hS
  have hLvl : ∀ st ≤ 7, ∀ i < 128,
      evalBitAt (env t) (barStageBit barBaseId st i) = (rotBit (env t) st i ^^ (st % 2 == 0)) := by
    intro st
    induction st with
    | zero =>
      intro _ i hi
      have h0 := isNotOf_sound hv (hInv i (List.mem_range.mpr hi)) t
      simp only [evalBitAt, rotBit, shiftPrefix, Nat.sub_zero, Nat.add_mod_right,
                 Nat.mod_eq_of_lt hi, Nat.zero_mod, beq_self_eq_true, Bool.xor_true]
      simpa [evalBitAt] using h0
    | succ st ih =>
      intro hle i hi
      have hPrev := ih (by omega)
      have hsi := isNotOf_sound hv (hSInv st (List.mem_range.mpr (by omega))) t
      have hcell := hStages st (List.mem_range.mpr (by omega)) i (List.mem_range.mpr hi)
      obtain ⟨⟨⟨⟨ha0, ha1⟩, hn0⟩, hn1⟩, hy⟩ := hcell
      have e_a0 := isAndOf_sound hv ha0 t
      have e_a1 := isAndOf_sound hv ha1 t
      have e_n0 := isNotOf_sound hv hn0 t
      have e_n1 := isNotOf_sound hv hn1 t
      have e_y  := isAndOf_sound hv hy t
      rw [e_y, e_n0, e_n1, e_a0, e_a1, hsi,
          hPrev i hi, hPrev ((i + 128 - 2 ^ st) % 128) (Nat.mod_lt _ (by omega)),
          rotBit_step1 (env t) st i (by omega)]
      simp only [evalBitAt]
      have hpar : ((st + 1) % 2 == 0) = !(st % 2 == 0) := by
        have : st % 2 = 0 ∨ st % 2 = 1 := by omega
        rcases this with h | h <;> simp [Nat.add_mod, h]
      rw [hpar]
      cases env t (130 + st) <;> cases (st % 2 == 0) <;>
        cases rotBit (env t) st i <;> cases rotBit (env t) st ((i + 128 - 2 ^ st) % 128) <;> rfl
  have hOut : ∀ i < 128, env t (137 + i) = rotBit (env t) 7 i := by
    intro i hi
    simpa [barStageBit, evalBitAt] using hLvl 7 (by omega) i hi
  apply bar_spec_of_out env t hOut p hp

/-! ### Structural Proof for `epfl_bar_size_opt` (`512` Native `$lut` Cells / `4` Levels) -/

private def checkBarLutStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 13 m.cells
  let baseId := barBaseId
  (List.range 3).all (fun st =>
    let stride := 2 ^ (2 * st)
    let s0 := Bit.net (130 + 2 * st)
    let s1 := Bit.net (130 + 2 * st + 1)
    (List.range 128).all fun i =>
      let x0 := barLutStageBit baseId st i
      let x1 := barLutStageBit baseId st ((i + 128 - stride) % 128)
      let x2 := barLutStageBit baseId st ((i + 128 - 2 * stride) % 128)
      let x3 := barLutStageBit baseId st ((i + 128 - 3 * stride) % 128)
      let y  := barLutStageBit baseId (st + 1) i
      checkLutMask 13 tr [x0, x1, x2, x3, s0, s1] y maskMux4) &&
  (List.range 128).all fun i =>
    let x0 := barLutStageBit baseId 3 i
    let x1 := barLutStageBit baseId 3 ((i + 128 - 64) % 128)
    let y  := barLutStageBit baseId 4 i
    checkLutMask 13 tr [x0, x1, .net 136] y maskMux2

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 32768 in
private theorem bar_lut_struct_ok : checkBarLutStruct epfl_bar_size_opt = true := by decide

private theorem bar_size_spec (env : NetEnv) (hv : epfl_bar_size_opt.valid env)
    (p : Port) (hp : p ∈ epfl_bar_opt.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = barPortSpec p (env t) := by
  have hS := bar_lut_struct_ok
  simp only [checkBarLutStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hMux4, hMux2⟩ := hS
  have hLvl : ∀ st ≤ 3, ∀ i < 128,
      evalBitAt (env t) (barLutStageBit barBaseId st i) = rotBit (env t) (2 * st) i := by
    intro st
    induction st with
    | zero =>
      intro _ i hi
      simp [barLutStageBit, evalBitAt, rotBit, shiftPrefix, Nat.mod_eq_of_lt hi]
    | succ st ih =>
      intro hle i hi
      have hPrev := ih (by omega)
      have hc := checkLutMux4_sound hv (hMux4 st (List.mem_range.mpr (by omega)) i (List.mem_range.mpr hi)) t
      rw [hc, hPrev i hi,
          hPrev _ (Nat.mod_lt _ (by omega)),
          hPrev _ (Nat.mod_lt _ (by omega)),
          hPrev _ (Nat.mod_lt _ (by omega))]
      have hstep := rotBit_step2 (env t) (2 * st) i (by omega)
      rw [show 2 * (st + 1) = 2 * st + 2 by omega, hstep]
      simp only [evalBitAt, mux4Fn]
      by_cases hs0 : env t (130 + 2 * st) = true <;>
        by_cases hs1 : env t (130 + 2 * st + 1) = true <;>
        simp [hs0, hs1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  have hOut : ∀ i < 128, env t (137 + i) = rotBit (env t) 7 i := by
    intro i hi
    have hc := checkLutMux2_sound hv (hMux2 i (List.mem_range.mpr hi)) t
    have h3i := hLvl 3 (by omega) i hi
    have h3j := hLvl 3 (by omega) ((i + 128 - 64) % 128) (Nat.mod_lt _ (by omega))
    change evalBitAt (env t) (barLutStageBit barBaseId 4 i) = _
    rw [hc, h3i, h3j, evalBitAt_net, rotBit_step1 (env t) 6 i (by omega)]
    rfl
  apply bar_spec_of_out env t hOut p hp

/-! ## 4. End-to-End Unconditional `≃_sync` Theorems -/

set_option maxRecDepth 131072 in
private def bar_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_bar_opt)

set_option maxRecDepth 65536 in
private def bar_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_bar_size_opt)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem bar_opt_dag_ok : checkCombDag 14 epfl_bar_opt bar_opt_topo = true := by decide

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 65536 in
private theorem bar_size_dag_ok : checkCombDag 13 epfl_bar_size_opt bar_size_topo = true := by decide

private theorem bar_opt_size_ports_eq : epfl_bar_opt.ports = epfl_bar_size_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem bar_inputs_present :
    (List.range 135).all (fun i => epfl_bar_opt.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem bar_spec_dep (p : Port) (hp : p ∈ epfl_bar_opt.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_bar_opt.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    barPortSpec p st₁ = barPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp bar_inputs_present
  have hbit : ∀ i < 135, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have hShift : ∀ n ≤ 7, shiftPrefix st₁ n = shiftPrefix st₂ n := by
    intro n hn
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [shiftPrefix]
      have hs : st₁ (130 + n) = st₂ (130 + n) := by
        simpa [show 2 + (128 + n) = 130 + n by omega] using hbit (128 + n) (by omega)
      rw [ih (by omega), hs]
  clear hAll hIn
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp [barPortSpec]
  | cons b bs =>
    cases b with
    | zero | one | x | z => simp [barPortSpec]
    | net nid =>
      cases bs with
      | cons _ _ => simp [barPortSpec]
      | nil =>
        simp only [barPortSpec, barOutBitVal, rotBit]
        by_cases h1 : 137 ≤ nid ∧ nid < 265
        · have hs7 := hShift 7 (by omega)
          have ha := hbit ((nid - 137 + 128 - shiftPrefix st₁ 7) % 128) (by
            have := Nat.mod_lt (nid - 137 + 128 - shiftPrefix st₁ 7) (by omega : 0 < 128)
            omega)
          rw [hs7] at ha
          simp [h1.1, h1.2, hs7, ha]
        · simp [h1]

private theorem bar_opt_to_size_syncEquiv :
    epfl_bar_opt.toStreamModule ≃_sync epfl_bar_size_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec barPortSpec bar_opt_size_ports_eq bar_opt_dag_ok bar_size_dag_ok
    bar_spec_dep bar_opt_spec bar_size_spec

/-- **Size-Mode Main Theorem (`epfl_bar_size_syncEquiv`):**
    The real 6,672-cell EPFL `bar` benchmark and our 512-LUT / 4-level native `$lut`
    cyclic barrel rotator (tying the 2026 EPFL Size World Record) are unconditionally
    synchronously equivalent (`≃_sync`) over all `2¹³⁵` inputs. -/
theorem epfl_bar_size_syncEquiv :
    epfl_bar_base.toStreamModule ≃_sync epfl_bar_size_opt.toStreamModule :=
  syncEquiv_trans epfl_bar_syncEquiv bar_opt_to_size_syncEquiv

/-- **Depth-Mode Main Theorem (`epfl_bar_depth_syncEquiv`):**
    Identical 512-LUT / 4-level native `$lut` barrel rotator tying the 2026 EPFL Depth WR. -/
theorem epfl_bar_depth_syncEquiv :
    epfl_bar_base.toStreamModule ≃_sync epfl_bar_depth_opt.toStreamModule :=
  epfl_bar_size_syncEquiv

#print axioms epfl_bar_size_syncEquiv
#print axioms epfl_bar_depth_syncEquiv

end Graphiti.RTLIL.EpflBarSizeDepthOpt
