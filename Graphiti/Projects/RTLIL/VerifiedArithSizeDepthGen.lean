/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.VerifiedArithSizeDepth

/-!
# Verified Native `$lut` EPFL Large Arithmetic Suite (Size & Depth Generators)

Imports the verified `$lut` arithmetic primitives from `VerifiedArithSizeDepth.lean`
and constructs + proves ALL 10 Size & Depth EPFL large arithmetic netlists:

1. `epfl_square_size_opt` & `epfl_square_depth_opt`
2. `epfl_multiplier_size_opt` & `epfl_multiplier_depth_opt`
3. `epfl_sqrt_size_opt` & `epfl_sqrt_depth_opt`
4. `epfl_div_size_opt` & `epfl_div_depth_opt`
5. `epfl_hyp_size_opt` & `epfl_hyp_depth_opt`

Every cell in every exported module is a native `$lut` with `WIDTH ≤ 6` (zero buffer gates
on outputs!), and every theorem depends strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.VerifiedArithSizeDepthGen

open Graphiti.RTLIL
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedArithGen
open Graphiti.RTLIL.VerifiedArithSizeDepth

/-! ## 1. Generic Truth-Table Multi-Bit `$lut` Emitter & Tiles/GPCs -/

def listBoolNat : List Bool → Nat
  | []      => 0
  | b :: bs => b2n b + 2 * listBoolNat bs

theorem listBoolNat_map_eval (st : Nat → Bool) (bs : List Bit) :
    listBoolNat (bs.map (evalBitAt st)) = bitsVal st bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [listBoolNat, bitsVal, ih]

theorem bitsVal_of_testBit (st : Nat → Bool) (bs : List Bit) (v : Nat)
    (hv : v < 2 ^ bs.length)
    (htb : ∀ i (hi : i < bs.length), evalBitAt st (bs[i]'hi) = v.testBit i) :
    bitsVal st bs = v := by
  induction bs generalizing v with
  | nil =>
    simp only [List.length_nil, Nat.pow_zero] at hv
    simp [bitsVal]; omega
  | cons b bs ih =>
    have h0 := htb 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.testBit_zero] at h0
    have hrest := ih (v / 2) (by
      simp only [List.length_cons, Nat.pow_succ] at hv; omega)
      (fun i hi => by
        have h := htb (i + 1) (by simp; omega)
        simp only [List.getElem_cons_succ, Nat.testBit_succ] at h
        apply h)
    simp only [bitsVal, hrest, h0, b2n]
    have hdm := Nat.div_add_mod v 2
    by_cases hm : v % 2 = 1 <;> simp [hm] <;> omega

/-- Emit `outW` native `$lut`s computing bits `k .. k + outW - 1` of `valFn (ins.map eval)`. -/
def emitNatBitsLutAux (s : GenState) (ins : List Bit) (valFn : List Bool → Nat)
    (k : Nat) : Nat → List Bit × GenState
  | 0 => ([], s)
  | rem + 1 =>
    let (bi, s1) := emitLut s ins (fun bs => (valFn bs).testBit k)
    let (rest, s2) := emitNatBitsLutAux s1 ins valFn (k + 1) rem
    (bi :: rest, s2)

theorem emitNatBitsLutAux_spec (s : GenState) (ins : List Bit) (valFn : List Bool → Nat)
    (k rem : Nat) :
    let r := emitNatBitsLutAux s ins valFn k rem
    GenExtends s r.2 ∧ r.1.length = rem ∧
    ∀ env, GenOk env r.2 → ∀ t i (hi : i < r.1.length),
      evalBitAt (env t) (r.1[i]'hi) = (valFn (ins.map (evalBitAt (env t)))).testBit (k + i) := by
  induction rem generalizing s k with
  | zero =>
    refine ⟨GenExtends.refl s, rfl, fun _ _ _ _ hi => by simp [emitNatBitsLutAux] at hi⟩
  | succ rem ih =>
    simp only [emitNatBitsLutAux]
    set bi_s1 := emitLut s ins (fun bs => (valFn bs).testBit k)
    have hRec := ih bi_s1.2 (k + 1)
    refine ⟨(emitLut_extends _ _ _).trans hRec.1, by simp [bi_s1, hRec.2.1], fun env hOk t i hi => ?_⟩
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, Nat.add_zero]
      apply emitLut_val (hOk.of_extends hRec.1) t
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h := hRec.2.2 env hOk t i' (by simp at hi; omega)
      rw [show k + 1 + i' = k + (i' + 1) by omega] at h
      apply h

def emitNatBitsLut (s : GenState) (ins : List Bit) (outW : Nat) (valFn : List Bool → Nat) :
    List Bit × GenState :=
  emitNatBitsLutAux s ins valFn 0 outW

theorem emitNatBitsLut_spec (s : GenState) (ins : List Bit) (outW : Nat) (valFn : List Bool → Nat) :
    let r := emitNatBitsLut s ins outW valFn
    GenExtends s r.2 ∧ r.1.length = outW ∧
    ∀ env, GenOk env r.2 → ∀ t,
      valFn (ins.map (evalBitAt (env t))) < 2 ^ outW →
      bitsVal (env t) r.1 = valFn (ins.map (evalBitAt (env t))) := by
  have h := emitNatBitsLutAux_spec s ins valFn 0 outW
  refine ⟨h.1, h.2.1, fun env hOk t hlt => ?_⟩
  simp only [emitNatBitsLut]
  apply bitsVal_of_testBit (env t) _ _ (by rw [h.2.1]; apply hlt)
  intro i hi
  simpa using h.2.2 env hOk t i hi

/-! ### Exact `3×3` Multiplier Tile, `6`-Bit Diagonal Square, & LUT-6 GPC Compressors -/

def emitSmallMul (s : GenState) (xs ys : List Bit) : List Bit × GenState :=
  let lx := xs.length
  emitNatBitsLut s (xs ++ ys) (lx + ys.length) fun bs =>
    listBoolNat (bs.take lx) * listBoolNat (bs.drop lx)

theorem emitSmallMul_spec (s : GenState) (xs ys : List Bit) :
    let r := emitSmallMul s xs ys
    GenExtends s r.2 ∧ r.1.length = xs.length + ys.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      bitsVal (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) ys := by
  have h := emitNatBitsLut_spec s (xs ++ ys) (xs.length + ys.length)
    (fun bs => listBoolNat (bs.take xs.length) * listBoolNat (bs.drop xs.length))
  refine ⟨h.1, h.2.1, fun env hOk t => ?_⟩
  have htake : ((xs ++ ys).map (evalBitAt (env t))).take xs.length = xs.map (evalBitAt (env t)) := by
    rw [List.map_append, List.take_left' (by simp)]
  have hdrop : ((xs ++ ys).map (evalBitAt (env t))).drop xs.length = ys.map (evalBitAt (env t)) := by
    rw [List.map_append, List.drop_left' (by simp)]
  have hv : listBoolNat (((xs ++ ys).map (evalBitAt (env t))).take xs.length) *
      listBoolNat (((xs ++ ys).map (evalBitAt (env t))).drop xs.length) =
      bitsVal (env t) xs * bitsVal (env t) ys := by
    rw [htake, hdrop, listBoolNat_map_eval, listBoolNat_map_eval]
  have hlt : bitsVal (env t) xs * bitsVal (env t) ys < 2 ^ (xs.length + ys.length) := by
    rw [Nat.pow_add]
    apply Nat.mul_lt_mul_of_lt_of_lt (bitsVal_lt _ _) (bitsVal_lt _ _)
  have hres := h.2.2 env hOk t (by rw [hv]; apply hlt)
  rw [hv] at hres
  simpa [emitSmallMul] using hres

def emitSmallSq (s : GenState) (xs : List Bit) : List Bit × GenState :=
  emitNatBitsLut s xs (2 * xs.length) fun bs =>
    let v := listBoolNat bs; v * v

theorem emitSmallSq_spec (s : GenState) (xs : List Bit) :
    let r := emitSmallSq s xs
    GenExtends s r.2 ∧ r.1.length = 2 * xs.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      bitsVal (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) xs := by
  have h := emitNatBitsLut_spec s xs (2 * xs.length) (fun bs => let v := listBoolNat bs; v * v)
  refine ⟨h.1, h.2.1, fun env hOk t => ?_⟩
  have hv : listBoolNat (xs.map (evalBitAt (env t))) * listBoolNat (xs.map (evalBitAt (env t))) =
      bitsVal (env t) xs * bitsVal (env t) xs := by rw [listBoolNat_map_eval]
  have hlt : bitsVal (env t) xs * bitsVal (env t) xs < 2 ^ (2 * xs.length) := by
    rw [show 2 * xs.length = xs.length + xs.length by omega, Nat.pow_add]
    apply Nat.mul_lt_mul_of_lt_of_lt (bitsVal_lt _ _) (bitsVal_lt _ _)
  have hres := h.2.2 env hOk t (by simpa [hv] using hlt)
  simpa [emitSmallSq, hv] using hres

def emitLutHA (s : GenState) (a b : Bit) : Bit × Bit × GenState :=
  let (s0, s1) := emitLut2 s a b xor
  let (c1, s2) := emitLut2 s1 a b (· && ·)
  (s0, c1, s2)

theorem emitLutHA_spec (s : GenState) (a b : Bit) :
    let r := emitLutHA s a b
    GenExtends s r.2.2 ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      b2n (evalBitAt (env t) r.1) + 2 * b2n (evalBitAt (env t) r.2.1) =
        b2n (evalBitAt (env t) a) + b2n (evalBitAt (env t) b) := by
  simp only [emitLutHA]
  refine ⟨(emitLut2_extends _ _ _ _).trans (emitLut2_extends _ _ _ _), fun env hOk t => ?_⟩
  have h1 := emitLut2_val (hOk.of_extends (emitLut2_extends _ _ _ _)) t
  have h2 := emitLut2_val hOk t
  rw [h1, h2]
  cases evalBitAt (env t) a <;> cases evalBitAt (env t) b <;> decide

def emitLutFA (s : GenState) (a b c : Bit) : Bit × Bit × GenState :=
  let (s0, s1) := emitLut3 s a b c fun x y z => xor (xor x y) z
  let (c1, s2) := emitLut3 s1 a b c fun x y z => decide (b2n x + b2n y + b2n z ≥ 2)
  (s0, c1, s2)

theorem emitLutFA_spec (s : GenState) (a b c : Bit) :
    let r := emitLutFA s a b c
    GenExtends s r.2.2 ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      b2n (evalBitAt (env t) r.1) + 2 * b2n (evalBitAt (env t) r.2.1) =
        b2n (evalBitAt (env t) a) + b2n (evalBitAt (env t) b) + b2n (evalBitAt (env t) c) := by
  simp only [emitLutFA]
  refine ⟨(emitLut3_extends _ _ _ _ _).trans (emitLut3_extends _ _ _ _ _), fun env hOk t => ?_⟩
  have h1 := emitLut3_val (hOk.of_extends (emitLut3_extends _ _ _ _ _)) t
  have h2 := emitLut3_val hOk t
  rw [h1, h2]
  cases evalBitAt (env t) a <;> cases evalBitAt (env t) b <;> cases evalBitAt (env t) c <;> decide

def emitGpc63 (s : GenState) (b0 b1 b2 b3 b4 b5 : Bit) : Bit × Bit × Bit × GenState :=
  let (s0, s1) := emitLut6 s b0 b1 b2 b3 b4 b5 fun x0 x1 x2 x3 x4 x5 =>
    (b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5).testBit 0
  let (c1, s2) := emitLut6 s1 b0 b1 b2 b3 b4 b5 fun x0 x1 x2 x3 x4 x5 =>
    (b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5).testBit 1
  let (c2, s3) := emitLut6 s2 b0 b1 b2 b3 b4 b5 fun x0 x1 x2 x3 x4 x5 =>
    (b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4 + b2n x5).testBit 2
  (s0, c1, c2, s3)

theorem emitGpc63_spec (s : GenState) (b0 b1 b2 b3 b4 b5 : Bit) :
    let r := emitGpc63 s b0 b1 b2 b3 b4 b5
    GenExtends s r.2.2.2 ∧
    ∀ env, GenOk env r.2.2.2 → ∀ t,
      b2n (evalBitAt (env t) r.1) + 2 * b2n (evalBitAt (env t) r.2.1) + 4 * b2n (evalBitAt (env t) r.2.2.1) =
        b2n (evalBitAt (env t) b0) + b2n (evalBitAt (env t) b1) + b2n (evalBitAt (env t) b2) +
        b2n (evalBitAt (env t) b3) + b2n (evalBitAt (env t) b4) + b2n (evalBitAt (env t) b5) := by
  simp only [emitGpc63]
  refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans
    ((emitLut6_extends _ _ _ _ _ _ _ _).trans (emitLut6_extends _ _ _ _ _ _ _ _)), fun env hOk t => ?_⟩
  have h2 := emitLut6_val hOk t
  have hOk2 := hOk.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)
  have h1 := emitLut6_val hOk2 t
  have h0 := emitLut6_val (hOk2.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)) t
  rw [h0, h1, h2]
  have har : ∀ v < 8, b2n (v.testBit 0) + 2 * b2n (v.testBit 1) + 4 * b2n (v.testBit 2) = v := by
    intro v hv
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 => omega
  apply har
  cases evalBitAt (env t) b0 <;> cases evalBitAt (env t) b1 <;> cases evalBitAt (env t) b2 <;>
    cases evalBitAt (env t) b3 <;> cases evalBitAt (env t) b4 <;> cases evalBitAt (env t) b5 <;> decide

/-- `(1,5;3)` GPC: `2 * hi + lo0 + lo1 + lo2 + lo3 + lo4 = s0 + 2*s1 + 4*s2` (max sum = 7 < 8)! -/
def emitGpc153 (s : GenState) (hi lo0 lo1 lo2 lo3 lo4 : Bit) : Bit × Bit × Bit × GenState :=
  let (s0, s1) := emitLut6 s hi lo0 lo1 lo2 lo3 lo4 fun h x0 x1 x2 x3 x4 =>
    (2 * b2n h + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4).testBit 0
  let (c1, s2) := emitLut6 s1 hi lo0 lo1 lo2 lo3 lo4 fun h x0 x1 x2 x3 x4 =>
    (2 * b2n h + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4).testBit 1
  let (c2, s3) := emitLut6 s2 hi lo0 lo1 lo2 lo3 lo4 fun h x0 x1 x2 x3 x4 =>
    (2 * b2n h + b2n x0 + b2n x1 + b2n x2 + b2n x3 + b2n x4).testBit 2
  (s0, c1, c2, s3)

theorem emitGpc153_spec (s : GenState) (hi lo0 lo1 lo2 lo3 lo4 : Bit) :
    let r := emitGpc153 s hi lo0 lo1 lo2 lo3 lo4
    GenExtends s r.2.2.2 ∧
    ∀ env, GenOk env r.2.2.2 → ∀ t,
      b2n (evalBitAt (env t) r.1) + 2 * b2n (evalBitAt (env t) r.2.1) + 4 * b2n (evalBitAt (env t) r.2.2.1) =
        2 * b2n (evalBitAt (env t) hi) + b2n (evalBitAt (env t) lo0) + b2n (evalBitAt (env t) lo1) +
        b2n (evalBitAt (env t) lo2) + b2n (evalBitAt (env t) lo3) + b2n (evalBitAt (env t) lo4) := by
  simp only [emitGpc153]
  refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans
    ((emitLut6_extends _ _ _ _ _ _ _ _).trans (emitLut6_extends _ _ _ _ _ _ _ _)), fun env hOk t => ?_⟩
  have h2 := emitLut6_val hOk t
  have hOk2 := hOk.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)
  have h1 := emitLut6_val hOk2 t
  have h0 := emitLut6_val (hOk2.of_extends (emitLut6_extends _ _ _ _ _ _ _ _)) t
  rw [h0, h1, h2]
  have har : ∀ v < 8, b2n (v.testBit 0) + 2 * b2n (v.testBit 1) + 4 * b2n (v.testBit 2) = v := by
    intro v hv
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 => omega
  apply har
  cases evalBitAt (env t) hi <;> cases evalBitAt (env t) lo0 <;> cases evalBitAt (env t) lo1 <;>
    cases evalBitAt (env t) lo2 <;> cases evalBitAt (env t) lo3 <;> cases evalBitAt (env t) lo4 <;> decide

/-- `(2,3;3)` GPC: `2 * (hi0 + hi1) + lo0 + lo1 + lo2 = s0 + 2*s1 + 4*s2` (max sum = 7 < 8)! -/
def emitGpc233 (s : GenState) (hi0 hi1 lo0 lo1 lo2 : Bit) : Bit × Bit × Bit × GenState :=
  let (s0, s1) := emitLut5 s hi0 hi1 lo0 lo1 lo2 fun h0 h1 x0 x1 x2 =>
    (2 * b2n h0 + 2 * b2n h1 + b2n x0 + b2n x1 + b2n x2).testBit 0
  let (c1, s2) := emitLut5 s1 hi0 hi1 lo0 lo1 lo2 fun h0 h1 x0 x1 x2 =>
    (2 * b2n h0 + 2 * b2n h1 + b2n x0 + b2n x1 + b2n x2).testBit 1
  let (c2, s3) := emitLut5 s2 hi0 hi1 lo0 lo1 lo2 fun h0 h1 x0 x1 x2 =>
    (2 * b2n h0 + 2 * b2n h1 + b2n x0 + b2n x1 + b2n x2).testBit 2
  (s0, c1, c2, s3)

theorem emitGpc233_spec (s : GenState) (hi0 hi1 lo0 lo1 lo2 : Bit) :
    let r := emitGpc233 s hi0 hi1 lo0 lo1 lo2
    GenExtends s r.2.2.2 ∧
    ∀ env, GenOk env r.2.2.2 → ∀ t,
      b2n (evalBitAt (env t) r.1) + 2 * b2n (evalBitAt (env t) r.2.1) + 4 * b2n (evalBitAt (env t) r.2.2.1) =
        2 * b2n (evalBitAt (env t) hi0) + 2 * b2n (evalBitAt (env t) hi1) +
        b2n (evalBitAt (env t) lo0) + b2n (evalBitAt (env t) lo1) + b2n (evalBitAt (env t) lo2) := by
  simp only [emitGpc233]
  refine ⟨(emitLut5_extends _ _ _ _ _ _ _).trans
    ((emitLut5_extends _ _ _ _ _ _ _).trans (emitLut5_extends _ _ _ _ _ _ _)), fun env hOk t => ?_⟩
  have h2 := emitLut5_val hOk t
  have hOk2 := hOk.of_extends (emitLut5_extends _ _ _ _ _ _ _)
  have h1 := emitLut5_val hOk2 t
  have h0 := emitLut5_val (hOk2.of_extends (emitLut5_extends _ _ _ _ _ _ _)) t
  rw [h0, h1, h2]
  have har : ∀ v < 8, b2n (v.testBit 0) + 2 * b2n (v.testBit 1) + 4 * b2n (v.testBit 2) = v := by
    intro v hv
    match v with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => decide
    | n + 8 => omega
  apply har
  cases evalBitAt (env t) hi0 <;> cases evalBitAt (env t) hi1 <;> cases evalBitAt (env t) lo0 <;>
    cases evalBitAt (env t) lo1 <;> cases evalBitAt (env t) lo2 <;> decide

/-! ## 2. Verified Column Matrix Builders & GPC / Wave-Parallel Column Reducers -/

def addBitAt : List (List Bit) → Nat → Bit → List (List Bit)
  | cols, _, .zero => cols
  | [], 0, b => [[b]]
  | c :: cs, 0, b => (b :: c) :: cs
  | [], i + 1, b => [] :: addBitAt [] i b
  | c :: cs, i + 1, b => c :: addBitAt cs i b

theorem colSum_addBitAt (st : Nat → Bool) (cols : List (List Bit)) (idx : Nat) (b : Bit) :
    colSum st (addBitAt cols idx b) = colSum st cols + 2 ^ idx * b2n (evalBitAt st b) := by
  cases b with
  | zero => simp [addBitAt, evalBitAt, b2n]
  | one | x | z | net _ =>
    induction idx generalizing cols with
    | zero =>
      cases cols <;> simp [addBitAt, colSum, colBitsSum] <;> omega
    | succ i ih =>
      cases cols with
      | nil =>
        simp only [addBitAt, colSum, colBitsSum, Nat.zero_add, ih, Nat.pow_succ]; grind
      | cons c cs =>
        simp only [addBitAt, colSum, ih, Nat.pow_succ]; grind

def addBitsAt (cols : List (List Bit)) (shift : Nat) : List Bit → List (List Bit)
  | [] => cols
  | b :: bs => addBitsAt (addBitAt cols shift b) (shift + 1) bs

theorem colSum_addBitsAt (st : Nat → Bool) (cols : List (List Bit)) (shift : Nat) (bs : List Bit) :
    colSum st (addBitsAt cols shift bs) = colSum st cols + 2 ^ shift * bitsVal st bs := by
  induction bs generalizing cols shift with
  | nil => simp [addBitsAt, bitsVal]
  | cons b bs ih =>
    simp only [addBitsAt, ih, colSum_addBitAt, bitsVal, Nat.pow_succ]; grind

/-- Truncate or pad columns to exact width `w`, preserving `colSum % 2 ^ w`! -/
def trimCols : Nat → List (List Bit) → List (List Bit)
  | 0, _ => []
  | w + 1, [] => [] :: trimCols w []
  | w + 1, c :: cs => c :: trimCols w cs

theorem trimCols_length (w : Nat) (cols : List (List Bit)) : (trimCols w cols).length = w := by
  induction w generalizing cols with
  | zero => rfl
  | succ w ih => cases cols <;> simp [trimCols, ih]

theorem colSum_trimCols (st : Nat → Bool) (w : Nat) (cols : List (List Bit)) :
    colSum st (trimCols w cols) % 2 ^ w = colSum st cols % 2 ^ w := by
  induction w generalizing cols with
  | zero => simp [trimCols, colSum, Nat.mod_one]
  | succ w ih =>
    cases cols with
    | nil =>
      simp only [trimCols, colSum, colBitsSum, Nat.zero_add]
      have h0 : colSum st (trimCols w []) % 2 ^ w = 0 := by simpa [colSum] using ih []
      have hmul : (2 * colSum st (trimCols w [])) % (2 * 2 ^ w) = 2 * (colSum st (trimCols w []) % 2 ^ w) :=
        Nat.mul_mod_mul_left 2 _ _
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, hmul, h0]; simp
    | cons c cs =>
      simp only [trimCols, colSum]
      have hih := ih cs
      have h2 : (2 * colSum st (trimCols w cs)) % (2 * 2 ^ w) = (2 * colSum st cs) % (2 * 2 ^ w) := by
        rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hih]
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.add_mod, h2, ← Nat.add_mod]

/-- Split a bit list into 3-bit chunks (`chunks3 xs`). -/
def chunks3 : List Bit → List (List Bit)
  | [] => []
  | [a] => [[a]]
  | [a, b] => [[a, b]]
  | a :: b :: c :: rest => [a, b, c] :: chunks3 rest

def chunks3Val (st : Nat → Bool) : List (List Bit) → Nat
  | [] => 0
  | c :: cs => bitsVal st c + 8 * chunks3Val st cs

theorem chunks3_val (st : Nat → Bool) (xs : List Bit) :
    chunks3Val st (chunks3 xs) = bitsVal st xs := by
  match xs with
  | [] => rfl
  | [a] => simp [chunks3, chunks3Val, bitsVal]
  | [a, b] => simp [chunks3, chunks3Val, bitsVal]
  | a :: b :: c :: rest =>
    simp only [chunks3, chunks3Val, bitsVal]
    rw [chunks3_val st rest]; grind

/-- Emit `xs * ys` partial products using `3×3` native `$lut` tiles! -/
def emitMulRowChunks (s : GenState) (cx : List Bit) (i : Nat) (cols : List (List Bit)) :
    Nat → List (List Bit) → List (List Bit) × GenState
  | _, [] => (cols, s)
  | j, cy :: cys =>
    let (prod, s1) := emitSmallMul s cx cy
    emitMulRowChunks s1 cx i (addBitsAt cols (3 * (i + j)) prod) (j + 1) cys

theorem emitMulRowChunks_spec (s : GenState) (cx : List Bit) (i : Nat) (cols : List (List Bit))
    (j : Nat) (cys : List (List Bit)) :
    let r := emitMulRowChunks s cx i cols j cys
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 =
        colSum (env t) cols + 2 ^ (3 * (i + j)) * (bitsVal (env t) cx * chunks3Val (env t) cys) := by
  induction cys generalizing s cols j with
  | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitMulRowChunks, chunks3Val]⟩
  | cons cy cys ih =>
    simp only [emitMulRowChunks]
    have hM := emitSmallMul_spec s cx cy
    set pr := emitSmallMul s cx cy
    have hRec := ih pr.2 (addBitsAt cols (3 * (i + j)) pr.1) (j + 1)
    refine ⟨hM.1.trans hRec.1, fun env hOk t => ?_⟩
    have h1 := hRec.2 env hOk t
    have h2 := hM.2.2 env (hOk.of_extends hRec.1) t
    rw [h1, colSum_addBitsAt, h2]
    have hpow : 2 ^ (3 * (i + (j + 1))) = 2 ^ (3 * (i + j)) * 8 := by
      rw [show 3 * (i + (j + 1)) = 3 * (i + j) + 3 by omega, Nat.pow_add]
    simp only [chunks3Val, hpow]; grind

def emitMulCols3x3Aux (s : GenState) (cys : List (List Bit)) (cols : List (List Bit)) :
    Nat → List (List Bit) → List (List Bit) × GenState
  | _, [] => (cols, s)
  | i, cx :: cxs =>
    let (cols1, s1) := emitMulRowChunks s cx i cols 0 cys
    emitMulCols3x3Aux s1 cys cols1 (i + 1) cxs

theorem emitMulCols3x3Aux_spec (s : GenState) (cys : List (List Bit)) (cols : List (List Bit))
    (i : Nat) (cxs : List (List Bit)) :
    let r := emitMulCols3x3Aux s cys cols i cxs
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 =
        colSum (env t) cols + 2 ^ (3 * i) * (chunks3Val (env t) cxs * chunks3Val (env t) cys) := by
  induction cxs generalizing s cols i with
  | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitMulCols3x3Aux, chunks3Val]⟩
  | cons cx cxs ih =>
    simp only [emitMulCols3x3Aux]
    have hR := emitMulRowChunks_spec s cx i cols 0 cys
    set rw1 := emitMulRowChunks s cx i cols 0 cys
    have hRec := ih rw1.2 rw1.1 (i + 1)
    refine ⟨hR.1.trans hRec.1, fun env hOk t => ?_⟩
    have h1 := hRec.2 env hOk t
    have h2 := hR.2 env (hOk.of_extends hRec.1) t
    rw [h1, h2]
    have hpow : 2 ^ (3 * (i + 1)) = 2 ^ (3 * i) * 8 := by
      rw [show 3 * (i + 1) = 3 * i + 3 by omega, Nat.pow_add]
    simp only [chunks3Val, Nat.add_zero, hpow]; grind

def emitMulCols3x3 (s : GenState) (xs ys : List Bit) : List (List Bit) × GenState :=
  emitMulCols3x3Aux s (chunks3 ys) [] 0 (chunks3 xs)

theorem emitMulCols3x3_spec (s : GenState) (xs ys : List Bit) :
    let r := emitMulCols3x3 s xs ys
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) ys := by
  have h := emitMulCols3x3Aux_spec s (chunks3 ys) [] 0 (chunks3 xs)
  refine ⟨h.1, fun env hOk t => ?_⟩
  have h1 := h.2 env hOk t
  simpa [emitMulCols3x3, colSum, chunks3_val] using h1

/-- Emit doubled off-diagonal cross products `2 * 2^{3*i} * cx * sum_j 8^j * cys[j]`! -/
def emitCrossRowChunks (s : GenState) (cx : List Bit) (i : Nat) (cols : List (List Bit)) :
    Nat → List (List Bit) → List (List Bit) × GenState
  | _, [] => (cols, s)
  | j, cy :: cys =>
    let (prod, s1) := emitSmallMul s cx cy
    emitCrossRowChunks s1 cx i (addBitsAt cols (3 * (i + j) + 1) prod) (j + 1) cys

theorem emitCrossRowChunks_spec (s : GenState) (cx : List Bit) (i : Nat) (cols : List (List Bit))
    (j : Nat) (cys : List (List Bit)) :
    let r := emitCrossRowChunks s cx i cols j cys
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 =
        colSum (env t) cols + 2 * 2 ^ (3 * (i + j)) * (bitsVal (env t) cx * chunks3Val (env t) cys) := by
  induction cys generalizing s cols j with
  | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitCrossRowChunks, chunks3Val]⟩
  | cons cy cys ih =>
    simp only [emitCrossRowChunks]
    have hM := emitSmallMul_spec s cx cy
    set pr := emitSmallMul s cx cy
    have hRec := ih pr.2 (addBitsAt cols (3 * (i + j) + 1) pr.1) (j + 1)
    refine ⟨hM.1.trans hRec.1, fun env hOk t => ?_⟩
    have h1 := hRec.2 env hOk t
    have h2 := hM.2.2 env (hOk.of_extends hRec.1) t
    rw [h1, colSum_addBitsAt, h2]
    have hp1 : 2 ^ (3 * (i + j) + 1) = 2 * 2 ^ (3 * (i + j)) := by rw [Nat.pow_succ]; grind
    have hp8 : 2 ^ (3 * (i + (j + 1))) = 2 ^ (3 * (i + j)) * 8 := by
      rw [show 3 * (i + (j + 1)) = 3 * (i + j) + 3 by omega, Nat.pow_add]
    simp only [chunks3Val, hp1, hp8]; grind

/-- Emit folded `6`-bit diagonal squares + doubled `3×3` off-diagonal tiles for `xs²`! -/
def emitSquareCols3x3Aux (s : GenState) (cols : List (List Bit)) :
    Nat → List (List Bit) → List (List Bit) × GenState
  | _, [] => (cols, s)
  | i, [c0] =>
    let (sq, s1) := emitSmallSq s c0
    (addBitsAt cols (6 * i) sq, s1)
  | i, c0 :: c1 :: rest =>
    let (sq, s1) := emitSmallSq s (c0 ++ c1)
    let cols1 := addBitsAt cols (6 * i) sq
    let (cols2, s2) := emitCrossRowChunks s1 c0 i cols1 (i + 2) rest
    let (cols3, s3) := emitCrossRowChunks s2 c1 (i + 1) cols2 (i + 2) rest
    emitSquareCols3x3Aux s3 cols3 (i + 2) rest

theorem emitSquareCols3x3Aux_spec (s : GenState) (cols : List (List Bit))
    (i : Nat) (cs : List (List Bit))
    (hLen3 : ∀ c ∈ cs, c.length ≤ 3)
    (hFull : ∀ a b rest, cs = a :: b :: rest → a.length = 3) :
    ∀ (hAllFull : ∀ k (hk : k + 1 < cs.length), (cs[k]'(by omega)).length = 3),
    let r := emitSquareCols3x3Aux s cols i cs
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 =
        colSum (env t) cols + 2 ^ (6 * i) * (chunks3Val (env t) cs * chunks3Val (env t) cs) := by
  -- Use strong induction on `cs.length` so stepping by 2 (`c0 :: c1 :: rest`) is effortless!
  have hgen : ∀ n, ∀ cs s cols i, cs.length ≤ n →
      (∀ k (hk : k + 1 < cs.length), (cs[k]'(by omega)).length = 3) →
      let r := emitSquareCols3x3Aux s cols i cs
      GenExtends s r.2 ∧
      ∀ env, GenOk env r.2 → ∀ t,
        colSum (env t) r.1 =
          colSum (env t) cols + 2 ^ (6 * i) * (chunks3Val (env t) cs * chunks3Val (env t) cs) := by
    intro n
    induction n with
    | zero =>
      intro cs s cols i hlen _
      cases cs with
      | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitSquareCols3x3Aux, chunks3Val]⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro cs s cols i hlen hAll
      cases cs with
      | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitSquareCols3x3Aux, chunks3Val]⟩
      | cons c0 cs1 =>
        cases cs1 with
        | nil =>
          simp only [emitSquareCols3x3Aux]
          have hSq := emitSmallSq_spec s c0
          refine ⟨hSq.1, fun env hOk t => ?_⟩
          rw [colSum_addBitsAt, hSq.2.2 env hOk t]
          simp [chunks3Val]
        | cons c1 rest =>
          simp only [emitSquareCols3x3Aux]
          have hc0len : c0.length = 3 := by
            have := hAll 0 (by simp); simpa using this
          have hSq := emitSmallSq_spec s (c0 ++ c1)
          set sq := emitSmallSq s (c0 ++ c1)
          set cols1 := addBitsAt cols (6 * i) sq.1
          have hCr0 := emitCrossRowChunks_spec sq.2 c0 i cols1 (i + 2) rest
          set r2 := emitCrossRowChunks sq.2 c0 i cols1 (i + 2) rest
          have hCr1 := emitCrossRowChunks_spec r2.2 c1 (i + 1) r2.1 (i + 2) rest
          set r3 := emitCrossRowChunks r2.2 c1 (i + 1) r2.1 (i + 2) rest
          have hRec := ih rest r3.2 r3.1 (i + 2) (by simp at hlen; omega) (fun k hk => by
            have := hAll (k + 2) (by simp; omega); simpa using this)
          refine ⟨hSq.1.trans (hCr0.1.trans (hCr1.1.trans hRec.1)), fun env hOk t => ?_⟩
          have hOk3 := hOk.of_extends hRec.1
          have hOk2 := hOk3.of_extends hCr1.1
          have hOk1 := hOk2.of_extends hCr0.1
          rw [hRec.2 env hOk t, hCr1.2 env hOk3 t, hCr0.2 env hOk2 t, colSum_addBitsAt,
              hSq.2.2 env hOk1 t, bitsVal_append, hc0len]
          have hp6 : 2 ^ (6 * (i + 2)) = 2 ^ (6 * i) * 4096 := by
            rw [show 6 * (i + 2) = 6 * i + 12 by omega, Nat.pow_add]
          have hpC0 : 2 ^ (3 * (i + (i + 2))) = 2 ^ (6 * i) * 64 := by
            rw [show 3 * (i + (i + 2)) = 6 * i + 6 by omega, Nat.pow_add]
          have hpC1 : 2 ^ (3 * (i + 1 + (i + 2))) = 2 ^ (6 * i) * 512 := by
            rw [show 3 * (i + 1 + (i + 2)) = 6 * i + 9 by omega, Nat.pow_add]
          simp only [chunks3Val, hp6, hpC0, hpC1]
          grind
  intro hAll
  apply hgen cs.length cs s cols i (Nat.le_refl _) hAll

theorem chunks3_nonlast_length (xs : List Bit) (k : Nat) (hk : k + 1 < (chunks3 xs).length) :
    ((chunks3 xs)[k]'(by omega)).length = 3 := by
  match xs with
  | [] => simp [chunks3] at hk
  | [a] => simp [chunks3] at hk
  | [a, b] => simp [chunks3] at hk
  | a :: b :: c :: rest =>
    cases k with
    | zero => simp [chunks3]
    | succ k' =>
      simp only [chunks3, List.getElem_cons_succ]
      apply chunks3_nonlast_length rest k' (by simp [chunks3] at hk; omega)

def emitSquareCols3x3 (s : GenState) (xs : List Bit) : List (List Bit) × GenState :=
  emitSquareCols3x3Aux s [] 0 (chunks3 xs)

theorem emitSquareCols3x3_spec (s : GenState) (xs : List Bit) :
    let r := emitSquareCols3x3 s xs
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) xs := by
  have h := emitSquareCols3x3Aux_spec s [] 0 (chunks3 xs)
    (fun c hc => by
      have hLen3 : ∀ n l c, l.length ≤ n → c ∈ chunks3 l → c.length ≤ 3 := by
        intro n
        induction n with
        | zero => intro l c hl hc0; cases l <;> simp [chunks3] at hl hc0
        | succ n ih =>
          intro l c hl hc0
          match l with
          | [] => simp [chunks3] at hc0
          | [a] => simp [chunks3] at hc0; subst hc0; simp
          | [a, b] => simp [chunks3] at hc0; subst hc0; simp
          | a :: b :: d :: rest =>
            simp only [chunks3, List.mem_cons] at hc0
            cases hc0 with
            | inl h0 => subst h0; simp
            | inr hr => apply ih rest c (by simp at hl; omega) hr
      apply hLen3 xs.length xs c (Nat.le_refl _) hc)
    (fun a b rest heq => by
      have : ∀ l a b rest, chunks3 l = a :: b :: rest → a.length = 3 := by
        intro l
        match l with
        | [] | [_] | [_, _] => simp [chunks3]
        | _ :: _ :: _ :: _ => intro a b r h0; simp [chunks3] at h0; rw [← h0.1]; rfl
      apply this xs a b rest heq)
    (chunks3_nonlast_length xs)
  refine ⟨h.1, fun env hOk t => ?_⟩
  have h1 := h.2 env hOk t
  simpa [emitSquareCols3x3, colSum, chunks3_val] using h1

/-! ### Size-Mode GPC Column Reducer `(6;3) + (1,5;3) + (2,3;3) + (3;2) + (2;2)` -/

/-- Reduce column `col0` (using next column `col1` for `(1,5;3)` and `(2,3;3)` GPCs!)
    down to height `≤ 2`, returning `(rem0, col1', c2Out, s')`! -/
def reduceColGpcFuel (s : GenState) :
    Nat → List Bit → List Bit → List Bit → List Bit × List Bit × List Bit × GenState
  | 0, c0, c1, c2 => (c0, c1, c2, s)
  | fuel + 1, c0, c1, c2 =>
    if c0.length ≤ 2 then (c0, c1, c2, s)
    else
      match c0 with
      | a :: b :: c :: d :: e :: f :: rest =>
        let (s0, s1, s2, st1) := emitGpc63 s a b c d e f
        reduceColGpcFuel st1 fuel (rest ++ [s0]) (s1 :: c1) (s2 :: c2)
      | a :: b :: c :: d :: e :: rest =>
        match c1 with
        | h :: c1rest =>
          let (s0, s1, s2, st1) := emitGpc153 s h a b c d e
          reduceColGpcFuel st1 fuel (rest ++ [s0]) (s1 :: c1rest) (s2 :: c2)
        | [] =>
          let (s0, s1, s2, st1) := emitGpc63 s a b c d e .zero
          reduceColGpcFuel st1 fuel (rest ++ [s0]) (s1 :: c1) (s2 :: c2)
      | a :: b :: c :: d :: rest =>
        let (s0, s1, s2, st1) := emitGpc63 s a b c d .zero .zero
        reduceColGpcFuel st1 fuel (rest ++ [s0]) (s1 :: c1) (s2 :: c2)
      | [a, b, c] =>
        match c1 with
        | h0 :: h1 :: c1rest =>
          let (s0, s1, s2, st1) := emitGpc233 s h0 h1 a b c
          ([s0], s1 :: c1rest, s2 :: c2, st1)
        | _ =>
          let (s0, s1, st1) := emitLutFA s a b c
          ([s0], s1 :: c1, c2, st1)
      | _ => (c0, c1, c2, s)

theorem reduceColGpcFuel_spec (s : GenState) (fuel : Nat) (c0 c1 c2 : List Bit) :
    let r := reduceColGpcFuel s fuel c0 c1 c2
    GenExtends s r.2.2.2 ∧
    (c0.length ≤ 2 + 2 * fuel → r.1.length ≤ 2) ∧
    ∀ env, GenOk env r.2.2.2 → ∀ t,
      colBitsSum (env t) r.1 + 2 * colBitsSum (env t) r.2.1 + 4 * colBitsSum (env t) r.2.2.1 =
        colBitsSum (env t) c0 + 2 * colBitsSum (env t) c1 + 4 * colBitsSum (env t) c2 := by
  induction fuel generalizing s c0 c1 c2 with
  | zero =>
    refine ⟨GenExtends.refl s, fun h => by simpa [reduceColGpcFuel] using h, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    simp only [reduceColGpcFuel]
    by_cases hle : c0.length ≤ 2
    · rw [if_pos hle]
      refine ⟨GenExtends.refl s, fun _ => hle, fun _ _ _ => rfl⟩
    · rw [if_neg hle]
      match c0 with
      | [] | [_] | [_, _] => simp at hle
      | [a, b, c] =>
        cases c1 with
        | nil =>
          dsimp only
          have hF := emitLutFA_spec s a b c
          rcases hfa : emitLutFA s a b c with ⟨s0, s1, st1⟩
          rw [hfa] at hF
          refine ⟨hF.1, fun _ => by simp, fun env hOk t => ?_⟩
          have h1 := hF.2 env hOk t
          simp only [colBitsSum, Nat.add_zero] at h1 ⊢; omega
        | cons h0 c1' =>
          cases c1' with
          | nil =>
            dsimp only
            have hF := emitLutFA_spec s a b c
            rcases hfa : emitLutFA s a b c with ⟨s0, s1, st1⟩
            rw [hfa] at hF
            refine ⟨hF.1, fun _ => by simp, fun env hOk t => ?_⟩
            have h1 := hF.2 env hOk t
            simp only [colBitsSum, Nat.add_zero] at h1 ⊢; omega
          | cons h1 c1rest =>
            dsimp only
            have hG := emitGpc233_spec s h0 h1 a b c
            rcases hgp : emitGpc233 s h0 h1 a b c with ⟨s0, s1, s2, st1⟩
            rw [hgp] at hG
            refine ⟨hG.1, fun _ => by simp, fun env hOk t => ?_⟩
            have h1 := hG.2 env hOk t
            simp only [colBitsSum, Nat.add_zero] at h1 ⊢; omega
      | a :: b :: c :: d :: [] =>
        dsimp only
        have hG := emitGpc63_spec s a b c d .zero .zero
        rcases hgp : emitGpc63 s a b c d .zero .zero with ⟨s0, s1, s2, st1⟩
        rw [hgp] at hG
        have hRec := ih st1 [s0] (s1 :: c1) (s2 :: c2)
        refine ⟨hG.1.trans hRec.1, fun _ => hRec.2.1 (by simp; omega), fun env hOk t => ?_⟩
        have h1 := hRec.2.2 env hOk t
        have h2 := hG.2 env (hOk.of_extends hRec.1) t
        simp only [List.nil_append, colBitsSum, Nat.add_zero] at h1 h2 ⊢
        simp only [show b2n (evalBitAt (env t) .zero) = 0 by rfl, Nat.add_zero] at h2; omega
      | a :: b :: c :: d :: e :: [] =>
        cases c1 with
        | nil =>
          dsimp only
          have hG := emitGpc63_spec s a b c d e .zero
          rcases hgp : emitGpc63 s a b c d e .zero with ⟨s0, s1, s2, st1⟩
          rw [hgp] at hG
          have hRec := ih st1 [s0] [s1] (s2 :: c2)
          refine ⟨hG.1.trans hRec.1, fun _ => hRec.2.1 (by simp; omega), fun env hOk t => ?_⟩
          have h1 := hRec.2.2 env hOk t
          have h2 := hG.2 env (hOk.of_extends hRec.1) t
          simp only [List.nil_append, colBitsSum, Nat.add_zero] at h1 h2 ⊢
          simp only [show b2n (evalBitAt (env t) .zero) = 0 by rfl, Nat.add_zero] at h2; omega
        | cons h c1rest =>
          dsimp only
          have hG := emitGpc153_spec s h a b c d e
          rcases hgp : emitGpc153 s h a b c d e with ⟨s0, s1, s2, st1⟩
          rw [hgp] at hG
          have hRec := ih st1 [s0] (s1 :: c1rest) (s2 :: c2)
          refine ⟨hG.1.trans hRec.1, fun _ => hRec.2.1 (by simp; omega), fun env hOk t => ?_⟩
          have h1 := hRec.2.2 env hOk t
          have h2 := hG.2 env (hOk.of_extends hRec.1) t
          simp only [List.nil_append, colBitsSum, Nat.add_zero] at h1 h2 ⊢; omega
      | a :: b :: c :: d :: e :: f :: rest =>
        dsimp only
        have hG := emitGpc63_spec s a b c d e f
        rcases hgp : emitGpc63 s a b c d e f with ⟨s0, s1, s2, st1⟩
        rw [hgp] at hG
        have hRec := ih st1 (rest ++ [s0]) (s1 :: c1) (s2 :: c2)
        refine ⟨hG.1.trans hRec.1, fun hlen => hRec.2.1 (by simp at hlen ⊢; omega), fun env hOk t => ?_⟩
        have h1 := hRec.2.2 env hOk t
        have h2 := hG.2 env (hOk.of_extends hRec.1) t
        simp only [colBitsSum, colBitsSum_append, Nat.add_zero] at h1 h2 ⊢; omega

/-- Sweep GPC reduction across `w` columns left-to-right, producing two exact `w`-bit rows `(r0, r1)`! -/
def emitGpcReduceSweep (s : GenState) :
    Nat → List Bit → List Bit → List (List Bit) → List Bit × List Bit × GenState
  | 0, _, _, _ => ([], [], s)
  | w + 1, c0, c1, rest =>
    let (rem0, c1', c2Out, s1) := reduceColGpcFuel s c0.length c0 c1 []
    let nextC1 := match rest with | [] => c2Out | h :: _ => h ++ c2Out
    let rest'  := match rest with | [] => [] | _ :: tl => tl
    let (r0s, r1s, s2) := emitGpcReduceSweep s1 w c1' nextC1 rest'
    (rem0.getD 0 .zero :: r0s, rem0.getD 1 .zero :: r1s, s2)

private theorem colBitsSum_two (st : Nat → Bool) (l : List Bit) (hle : l.length ≤ 2) :
    b2n (evalBitAt st (l.getD 0 .zero)) + b2n (evalBitAt st (l.getD 1 .zero)) = colBitsSum st l := by
  match l with
  | [] => simp [colBitsSum, evalBitAt, b2n]
  | [a] =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, colBitsSum, evalBitAt, Nat.add_zero]
    simp [b2n]
  | [a, b] =>
    simp only [List.getD_cons_zero, List.getD_cons_succ, colBitsSum, Nat.add_zero]
  | _ :: _ :: _ :: _ => simp at hle

theorem emitGpcReduceSweep_spec (s : GenState) (w : Nat) (c0 c1 : List Bit)
    (rest : List (List Bit)) :
    let r := emitGpcReduceSweep s w c0 c1 rest
    GenExtends s r.2.2 ∧ r.1.length = w ∧ r.2.1.length = w ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      (bitsVal (env t) r.1 + bitsVal (env t) r.2.1) % 2 ^ w =
        (colBitsSum (env t) c0 + 2 * colBitsSum (env t) c1 + 4 * colSum (env t) rest) % 2 ^ w := by
  induction w generalizing s c0 c1 rest with
  | zero =>
    refine ⟨GenExtends.refl s, rfl, rfl, fun _ _ _ => by simp [emitGpcReduceSweep, bitsVal, Nat.mod_one]⟩
  | succ w ih =>
    simp only [emitGpcReduceSweep]
    have hRed := reduceColGpcFuel_spec s c0.length c0 c1 []
    set rd := reduceColGpcFuel s c0.length c0 c1 []
    set nextC1 := match rest with | [] => rd.2.2.1 | h :: _ => h ++ rd.2.2.1
    set rest'  := match rest with | [] => [] | _ :: tl => tl
    have hRec := ih rd.2.2.2 rd.2.1 nextC1 rest'
    refine ⟨hRed.1.trans hRec.1, by simp [hRec.2.1], by simp [hRec.2.2.1], fun env hOk t => ?_⟩
    have h1 := hRec.2.2.2 env hOk t
    have h2 := hRed.2.2 env (hOk.of_extends hRec.1) t
    have hlen2 : rd.1.length ≤ 2 := hRed.2.1 (by omega)
    have htwo := colBitsSum_two (env t) rd.1 hlen2
    have hRestEq : colBitsSum (env t) nextC1 + 2 * colSum (env t) rest' =
        colBitsSum (env t) rd.2.2.1 + colSum (env t) rest := by
      cases rest with
      | nil => simp [nextC1, rest', colSum]
      | cons h tl => simp [nextC1, rest', colSum, colBitsSum_append]; omega
    simp only [colBitsSum, Nat.mul_zero, Nat.add_zero] at h2
    simp only [bitsVal]
    set a := colBitsSum (env t) rd.1
    have hL : b2n (evalBitAt (env t) (rd.1.getD 0 .zero)) +
        2 * bitsVal (env t) (emitGpcReduceSweep rd.2.2.2 w rd.2.1 nextC1 rest').1 +
        (b2n (evalBitAt (env t) (rd.1.getD 1 .zero)) +
        2 * bitsVal (env t) (emitGpcReduceSweep rd.2.2.2 w rd.2.1 nextC1 rest').2.1) =
        a + 2 * (bitsVal (env t) (emitGpcReduceSweep rd.2.2.2 w rd.2.1 nextC1 rest').1 +
                 bitsVal (env t) (emitGpcReduceSweep rd.2.2.2 w rd.2.1 nextC1 rest').2.1) := by
      rw [← htwo]; omega
    have hR : colBitsSum (env t) c0 + 2 * colBitsSum (env t) c1 + 4 * colSum (env t) rest =
        a + 2 * (colBitsSum (env t) rd.2.1 + 2 * colBitsSum (env t) nextC1 + 4 * colSum (env t) rest') := by
      omega
    rw [hL, hR, Nat.pow_succ, Nat.mul_comm (2 ^ w) 2, Nat.add_mod,
        Nat.mul_mod_mul_left, h1, ← Nat.mul_mod_mul_left, ← Nat.add_mod]

def emitGpcReduceSize (s : GenState) (w : Nat) (cols : List (List Bit)) :
    List Bit × List Bit × GenState :=
  match cols with
  | [] => emitGpcReduceSweep s w [] [] []
  | [c0] => emitGpcReduceSweep s w c0 [] []
  | c0 :: c1 :: rest => emitGpcReduceSweep s w c0 c1 rest

theorem emitGpcReduceSize_spec (s : GenState) (w : Nat) (cols : List (List Bit)) :
    let r := emitGpcReduceSize s w cols
    GenExtends s r.2.2 ∧ r.1.length = w ∧ r.2.1.length = w ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      (bitsVal (env t) r.1 + bitsVal (env t) r.2.1) % 2 ^ w = colSum (env t) cols % 2 ^ w := by
  cases cols with
  | nil =>
    have h := emitGpcReduceSweep_spec s w [] [] []
    simpa [emitGpcReduceSize, colSum, colBitsSum] using h
  | cons c0 cs =>
    cases cs with
    | nil =>
      have h := emitGpcReduceSweep_spec s w c0 [] []
      simpa [emitGpcReduceSize, colSum, colBitsSum] using h
    | cons c1 rest =>
      have h := emitGpcReduceSweep_spec s w c0 c1 rest
      refine ⟨h.1, h.2.1, h.2.2.1, fun env hOk t => ?_⟩
      have h1 := h.2.2.2 env hOk t
      simp only [emitGpcReduceSize, colSum]
      rw [h1]; congr 1; omega

/-! ### Depth-Mode Wave-Parallel Column Reducer (`6:3` / `3:2` / `2:2`) -/

def emitWaveCol (mh : Nat) (s : GenState) :
    List Bit → List Bit × List Bit × List Bit × GenState
  | [] => ([], [], [], s)
  | [a] => ([a], [], [], s)
  | [a, b] =>
    if mh ≤ 6 then
      let (sm, co, s1) := emitLutHA s a b
      ([sm], [co], [], s1)
    else ([a, b], [], [], s)
  | [a, b, c] =>
    let (sm, co, s1) := emitLutFA s a b c
    ([sm], [co], [], s1)
  | [a, b, c, d] =>
    let (s0, s1, s2, st1) := emitGpc63 s a b c d .zero .zero
    ([s0], [s1], [s2], st1)
  | [a, b, c, d, e] =>
    let (s0, s1, s2, st1) := emitGpc63 s a b c d e .zero
    ([s0], [s1], [s2], st1)
  | a :: b :: c :: d :: e :: f :: rest =>
    let (s0, s1, s2, st1) := emitGpc63 s a b c d e f
    let (r0, r1, r2, st2) := emitWaveCol mh st1 rest
    (s0 :: r0, s1 :: r1, s2 :: r2, st2)

theorem emitWaveCol_spec (mh : Nat) (s : GenState) (col : List Bit) :
    let r := emitWaveCol mh s col
    GenExtends s r.2.2.2 ∧
    ∀ env, GenOk env r.2.2.2 → ∀ t,
      colBitsSum (env t) r.1 + 2 * colBitsSum (env t) r.2.1 + 4 * colBitsSum (env t) r.2.2.1 =
        colBitsSum (env t) col := by
  have hgen : ∀ n, ∀ col s, col.length ≤ n →
      let r := emitWaveCol mh s col
      GenExtends s r.2.2.2 ∧
      ∀ env, GenOk env r.2.2.2 → ∀ t,
        colBitsSum (env t) r.1 + 2 * colBitsSum (env t) r.2.1 + 4 * colBitsSum (env t) r.2.2.1 =
          colBitsSum (env t) col := by
    intro n
    induction n with
    | zero =>
      intro col s hlen
      cases col with
      | nil => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitWaveCol, colBitsSum]⟩
      | cons _ _ => simp at hlen
    | succ n ih =>
      intro col s hlen
      match col with
      | [] => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitWaveCol, colBitsSum]⟩
      | [a] => refine ⟨GenExtends.refl s, fun _ _ _ => by simp [emitWaveCol, colBitsSum]⟩
      | [a, b] =>
        simp only [emitWaveCol]
        by_cases hm : mh ≤ 6
        · simp only [hm, ↓reduceIte]
          have hH := emitLutHA_spec s a b
          rcases hha : emitLutHA s a b with ⟨sm, co, st1⟩
          rw [hha] at hH
          refine ⟨hH.1, fun env hOk t => ?_⟩
          have h1 := hH.2 env hOk t
          simp only [colBitsSum, Nat.add_zero, Nat.mul_zero] at h1 ⊢; omega
        · simp only [hm, ↓reduceIte]
          refine ⟨GenExtends.refl s, fun _ _ _ => by simp [colBitsSum]⟩
      | [a, b, c] =>
        simp only [emitWaveCol]
        have hF := emitLutFA_spec s a b c
        rcases hfa : emitLutFA s a b c with ⟨sm, co, st1⟩
        rw [hfa] at hF
        refine ⟨hF.1, fun env hOk t => ?_⟩
        have h1 := hF.2 env hOk t
        simp only [colBitsSum, Nat.add_zero, Nat.mul_zero] at h1 ⊢; omega
      | [a, b, c, d] =>
        simp only [emitWaveCol]
        have hG := emitGpc63_spec s a b c d .zero .zero
        rcases hgp : emitGpc63 s a b c d .zero .zero with ⟨s0, s1, s2, st1⟩
        rw [hgp] at hG
        refine ⟨hG.1, fun env hOk t => ?_⟩
        have h1 := hG.2 env hOk t
        simp only [colBitsSum, evalBitAt, Nat.add_zero] at h1 ⊢
        simp only [show b2n false = 0 by rfl] at h1; omega
      | [a, b, c, d, e] =>
        simp only [emitWaveCol]
        have hG := emitGpc63_spec s a b c d e .zero
        rcases hgp : emitGpc63 s a b c d e .zero with ⟨s0, s1, s2, st1⟩
        rw [hgp] at hG
        refine ⟨hG.1, fun env hOk t => ?_⟩
        have h1 := hG.2 env hOk t
        simp only [colBitsSum, evalBitAt, Nat.add_zero] at h1 ⊢
        simp only [show b2n false = 0 by rfl] at h1; omega
      | a :: b :: c :: d :: e :: f :: rest =>
        simp only [emitWaveCol]
        have hG := emitGpc63_spec s a b c d e f
        rcases hgp : emitGpc63 s a b c d e f with ⟨s0, s1, s2, st1⟩
        rw [hgp] at hG
        have hRec := ih rest st1 (by simp at hlen; omega)
        rcases hrec : emitWaveCol mh st1 rest with ⟨r0, r1, r2, st2⟩
        rw [hrec] at hRec
        refine ⟨hG.1.trans hRec.1, fun env hOk t => ?_⟩
        have h1 := hRec.2 env hOk t
        have h2 := hG.2 env (hOk.of_extends hRec.1) t
        simp only [colBitsSum] at h1 h2 ⊢; omega
  apply hgen col.length col s (Nat.le_refl _)

def emitWavePass (mh : Nat) (s : GenState) (c1Carry c2Carry : List Bit) :
    List (List Bit) → List (List Bit) × GenState
  | [] => ([], s)
  | col :: rest =>
    let (s0s, c1s, c2s, s1) := emitWaveCol mh s col
    let (restOut, s2) := emitWavePass mh s1 (c1s ++ c2Carry) c2s rest
    ((s0s ++ c1Carry) :: restOut, s2)

theorem emitWavePass_spec (mh : Nat) (s : GenState) (cols : List (List Bit))
    (c1Carry c2Carry : List Bit) :
    let r := emitWavePass mh s c1Carry c2Carry cols
    GenExtends s r.2 ∧ r.1.length = cols.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 % 2 ^ cols.length =
        (colSum (env t) cols + colBitsSum (env t) c1Carry + 2 * colBitsSum (env t) c2Carry) % 2 ^ cols.length := by
  induction cols generalizing s c1Carry c2Carry with
  | nil => refine ⟨GenExtends.refl s, rfl, fun _ _ _ => by simp [emitWavePass, colSum, Nat.mod_one]⟩
  | cons col rest ih =>
    simp only [emitWavePass]
    have hC := emitWaveCol_spec mh s col
    set wc := emitWaveCol mh s col
    have hRec := ih wc.2.2.2 (wc.2.1 ++ c2Carry) wc.2.2.1
    refine ⟨hC.1.trans hRec.1, by simp [hRec.2.1], fun env hOk t => ?_⟩
    have h1 := hRec.2.2 env hOk t
    have h2 := hC.2 env (hOk.of_extends hRec.1) t
    simp only [colSum, colBitsSum_append, List.length_cons] at h1 h2 ⊢
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2, Nat.add_mod, Nat.mul_mod_mul_left,
        h1, ← Nat.mul_mod_mul_left, ← Nat.add_mod]
    congr 1; omega

def maxColHeight : List (List Bit) → Nat
  | [] => 0
  | c :: cs => max c.length (maxColHeight cs)

def emitWaveLoop (s : GenState) : Nat → List (List Bit) → List (List Bit) × GenState
  | 0, cols => (cols, s)
  | fuel + 1, cols =>
    let mh := maxColHeight cols
    if mh ≤ 2 then (cols, s)
    else
      let (cols1, s1) := emitWavePass mh s [] [] cols
      emitWaveLoop s1 fuel cols1

theorem emitWaveLoop_spec (s : GenState) (fuel : Nat) (cols : List (List Bit)) :
    let r := emitWaveLoop s fuel cols
    GenExtends s r.2 ∧ r.1.length = cols.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      colSum (env t) r.1 % 2 ^ cols.length = colSum (env t) cols % 2 ^ cols.length := by
  induction fuel generalizing s cols with
  | zero => refine ⟨GenExtends.refl s, rfl, fun _ _ _ => rfl⟩
  | succ fuel ih =>
    simp only [emitWaveLoop]
    by_cases hle : maxColHeight cols ≤ 2
    · rw [if_pos hle]
      refine ⟨GenExtends.refl s, rfl, fun _ _ _ => rfl⟩
    · rw [if_neg hle]
      have hP := emitWavePass_spec (maxColHeight cols) s cols [] []
      set wp := emitWavePass (maxColHeight cols) s [] [] cols
      have hRec := ih wp.2 wp.1
      refine ⟨hP.1.trans hRec.1, by rw [hRec.2.1, hP.2.1], fun env hOk t => ?_⟩
      have h1 := hRec.2.2 env hOk t
      have h2 := hP.2.2 env (hOk.of_extends hRec.1) t
      rw [hP.2.1] at h1
      simpa [colBitsSum] using h1.trans h2

/-- Wave-parallel `6:3`/`3:2` depth reduction into two `w`-bit rows `(r0, r1)`! -/
def emitWaveReduceDepth (s : GenState) (w : Nat) (cols : List (List Bit)) :
    List Bit × List Bit × GenState :=
  let (cols1, s1) := emitWaveLoop s 16 (trimCols w cols)
  emitGpcReduceSize s1 w cols1

theorem emitWaveReduceDepth_spec (s : GenState) (w : Nat) (cols : List (List Bit)) :
    let r := emitWaveReduceDepth s w cols
    GenExtends s r.2.2 ∧ r.1.length = w ∧ r.2.1.length = w ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      (bitsVal (env t) r.1 + bitsVal (env t) r.2.1) % 2 ^ w = colSum (env t) cols % 2 ^ w := by
  simp only [emitWaveReduceDepth]
  have hW := emitWaveLoop_spec s 16 (trimCols w cols)
  set wl := emitWaveLoop s 16 (trimCols w cols)
  have hG := emitGpcReduceSize_spec wl.2 w wl.1
  refine ⟨hW.1.trans hG.1, hG.2.1, hG.2.2.1, fun env hOk t => ?_⟩
  have h1 := hG.2.2.2 env hOk t
  have h2 := hW.2.2 env (hOk.of_extends hG.1) t
  rw [trimCols_length] at h2
  rw [h1, h2, colSum_trimCols]

/-! ## 3. Verified Karatsuba Multiplier (`multiplier_size`, `~4,226` LUT-6s!) -/

def padBitsZero (w : Nat) (bs : List Bit) : List Bit :=
  if bs.length < w then bs ++ List.replicate (w - bs.length) .zero else bs.take w

theorem padBitsZero_length (w : Nat) (bs : List Bit) : (padBitsZero w bs).length = w := by
  simp only [padBitsZero]
  split
  · simp; omega
  · simp; omega

theorem padBitsZero_val (st : Nat → Bool) (w : Nat) (bs : List Bit) (hle : bs.length ≤ w) :
    bitsVal st (padBitsZero w bs) = bitsVal st bs := by
  simp only [padBitsZero]
  by_cases hlt : bs.length < w
  · simp only [hlt, ↓reduceIte, bitsVal_append, bitsVal_replicate_zero, Nat.mul_zero, Nat.add_zero]
  · rw [if_neg hlt]
    have heq : bs.length = w := by omega
    rw [← heq, List.take_length]

theorem bitsVal_take_drop (st : Nat → Bool) (k : Nat) (bs : List Bit) (hk : k ≤ bs.length) :
    bitsVal st bs = bitsVal st (bs.take k) + 2 ^ k * bitsVal st (bs.drop k) := by
  conv_lhs => rw [← List.take_append_drop k bs]
  rw [bitsVal_append, List.length_take_of_le hk]

def emitMulBaseSize (s : GenState) (xs ys : List Bit) : List Bit × GenState :=
  let w := xs.length + ys.length
  let (cols, s1) := emitMulCols3x3 s xs ys
  let (r0, r1, s2) := emitGpcReduceSize s1 w cols
  let (sum, _, s3) := emitRippleAddLut s2 r0 r1 .zero false
  (sum, s3)

theorem emitMulBaseSize_spec (s : GenState) (xs ys : List Bit) :
    let r := emitMulBaseSize s xs ys
    GenExtends s r.2 ∧ r.1.length = xs.length + ys.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      bitsVal (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) ys := by
  simp only [emitMulBaseSize]
  set w := xs.length + ys.length
  have hM := emitMulCols3x3_spec s xs ys
  set mc := emitMulCols3x3 s xs ys
  have hG := emitGpcReduceSize_spec mc.2 w mc.1
  set gr := emitGpcReduceSize mc.2 w mc.1
  have hA := emitRippleAddLut_spec gr.2.2 gr.1 gr.2.1 .zero false (by rw [hG.2.1, hG.2.2.1])
  refine ⟨hM.1.trans (hG.1.trans hA.1), by rw [hA.2.1, hG.2.1], fun env hOk t => ?_⟩
  have hOkG := hOk.of_extends hA.1
  have hOkM := hOkG.of_extends hG.1
  have hAv := hA.2.2 env hOk t
  simp only [Bool.false_eq_true, ↓reduceIte, evalBitAt, b2n, Nat.add_zero] at hAv
  rw [hAv, hG.2.1, hG.2.2.2 env hOkG t, hM.2 env hOkM t]
  apply Nat.mod_eq_of_lt
  rw [show w = xs.length + ys.length from rfl, Nat.pow_add]
  apply Nat.mul_lt_mul_of_lt_of_lt (bitsVal_lt _ _) (bitsVal_lt _ _)

/-- Karatsuba multiplier using zero-inverter output-recoverable ripple subtractors/adders +
    `3×3` tiles + GPC reduction at `n ≤ thresh`! -/
def emitKaratsubaSize (thresh : Nat) : Nat → GenState → List Bit → List Bit → List Bit × GenState
  | 0, s, xs, ys => emitMulBaseSize s xs ys
  | fuel + 1, s, xs, ys =>
    let n := xs.length
    if n ≤ thresh || ys.length != n then emitMulBaseSize s xs ys
    else
      let lo := n / 2
      let hi := n - lo
      let a0 := xs.take lo; let a1 := xs.drop lo
      let b0 := ys.take lo; let b1 := ys.drop lo
      let (z0, s1) := emitKaratsubaSize thresh fuel s a0 b0
      let (z2, s2) := emitKaratsubaSize thresh fuel s1 a1 b1
      let a0p := padBitsZero hi a0; let b0p := padBitsZero hi b0
      let (sA_lo, sA_co, s3) := emitRippleAddLut s2 a0p a1 .zero true
      let (sB_lo, sB_co, s4) := emitRippleAddLut s3 b0p b1 .zero true
      let sA := sA_lo ++ [sA_co]; let sB := sB_lo ++ [sB_co]
      let (z1, s5) := emitKaratsubaSize thresh fuel s4 sA sB
      let mw := 2 * hi + 2
      let (mid1, s6) := emitRippleSubLut s5 z1 (padBitsZero mw z0)
      let (mid, s7)  := emitRippleSubLut s6 mid1 (padBitsZero mw z2)
      let cols0 := addBitsAt [] 0 z0
      let cols1 := addBitsAt cols0 lo mid
      let cols2 := addBitsAt cols1 (2 * lo) z2
      let (r0, r1, s8) := emitGpcReduceSize s7 (2 * n) cols2
      let (sum, _, s9) := emitRippleAddLut s8 r0 r1 .zero false
      (sum, s9)

theorem emitKaratsubaSize_spec (thresh fuel : Nat) (s : GenState) (xs ys : List Bit)
    (hlen : xs.length = ys.length) :
    let r := emitKaratsubaSize thresh fuel s xs ys
    GenExtends s r.2 ∧ r.1.length = 2 * xs.length ∧
    ∀ env, GenOk env r.2 → ∀ t,
      bitsVal (env t) r.1 = bitsVal (env t) xs * bitsVal (env t) ys := by
  induction fuel generalizing s xs ys with
  | zero =>
    simp only [emitKaratsubaSize]
    have h := emitMulBaseSize_spec s xs ys
    refine ⟨h.1, by rw [h.2.1, hlen]; omega, h.2.2⟩
  | succ fuel ih =>
    simp only [emitKaratsubaSize]
    by_cases hbase : xs.length ≤ thresh
    · simp only [hbase, decide_true, Bool.true_or, ↓reduceIte]
      have h := emitMulBaseSize_spec s xs ys
      refine ⟨h.1, by rw [h.2.1, hlen]; omega, h.2.2⟩
    · have hcond : (decide (xs.length ≤ thresh) || (ys.length != xs.length)) = false := by
        simp [hbase, hlen]; omega
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      set n := xs.length
      set lo := n / 2
      set hi := n - lo
      have hlo_le : lo ≤ n := by omega
      have hlo_le_hi : lo ≤ hi := by omega
      set a0 := xs.take lo; set a1 := xs.drop lo
      set b0 := ys.take lo; set b1 := ys.drop lo
      have ha0l : a0.length = lo := List.length_take_of_le hlo_le
      have hb0l : b0.length = lo := List.length_take_of_le (by omega)
      have ha1l : a1.length = hi := by simp [a1, hi, n]
      have hb1l : b1.length = hi := by simp [b1, hi, hlen, n]
      have hZ0 := ih s a0 b0 (by rw [ha0l, hb0l])
      set rZ0 := emitKaratsubaSize thresh fuel s a0 b0
      have hZ2 := ih rZ0.2 a1 b1 (by rw [ha1l, hb1l])
      set rZ2 := emitKaratsubaSize thresh fuel rZ0.2 a1 b1
      have hSA := emitRippleAddLut_spec rZ2.2 (padBitsZero hi a0) a1 .zero true
        (by rw [padBitsZero_length, ha1l])
      set rSA := emitRippleAddLut rZ2.2 (padBitsZero hi a0) a1 .zero true
      have hSB := emitRippleAddLut_spec rSA.2.2 (padBitsZero hi b0) b1 .zero true
        (by rw [padBitsZero_length, hb1l])
      set rSB := emitRippleAddLut rSA.2.2 (padBitsZero hi b0) b1 .zero true
      set sA := rSA.1 ++ [rSA.2.1]; set sB := rSB.1 ++ [rSB.2.1]
      have hsAl : sA.length = hi + 1 := by simp [sA, hSA.2.1, padBitsZero_length]
      have hsBl : sB.length = hi + 1 := by simp [sB, hSB.2.1, padBitsZero_length]
      have hZ1 := ih rSB.2.2 sA sB (by rw [hsAl, hsBl])
      set rZ1 := emitKaratsubaSize thresh fuel rSB.2.2 sA sB
      set mw := 2 * hi + 2
      have hZ1l : rZ1.1.length = mw := by rw [hZ1.2.1, hsAl]; omega
      have hM1 := emitRippleSubLut_spec rZ1.2 rZ1.1 (padBitsZero mw rZ0.1)
        (by rw [hZ1l, padBitsZero_length])
      set rM1 := emitRippleSubLut rZ1.2 rZ1.1 (padBitsZero mw rZ0.1)
      have hM2 := emitRippleSubLut_spec rM1.2 rM1.1 (padBitsZero mw rZ2.1)
        (by rw [hM1.2.1, hZ1l, padBitsZero_length])
      set rM2 := emitRippleSubLut rM1.2 rM1.1 (padBitsZero mw rZ2.1)
      set cols2 := addBitsAt (addBitsAt (addBitsAt [] 0 rZ0.1) lo rM2.1) (2 * lo) rZ2.1
      have hG := emitGpcReduceSize_spec rM2.2 (2 * n) cols2
      set rG := emitGpcReduceSize rM2.2 (2 * n) cols2
      have hAdd := emitRippleAddLut_spec rG.2.2 rG.1 rG.2.1 .zero false (by rw [hG.2.1, hG.2.2.1])
      refine ⟨hZ0.1.trans (hZ2.1.trans (hSA.1.trans (hSB.1.trans (hZ1.1.trans
        (hM1.1.trans (hM2.1.trans (hG.1.trans hAdd.1))))))),
        by rw [hAdd.2.1, hG.2.1], fun env hOk t => ?_⟩
      have hOkG  := hOk.of_extends hAdd.1
      have hOkM2 := hOkG.of_extends hG.1
      have hOkM1 := hOkM2.of_extends hM2.1
      have hOkZ1 := hOkM1.of_extends hM1.1
      have hOkSB := hOkZ1.of_extends hZ1.1
      have hOkSA := hOkSB.of_extends hSB.1
      have hOkZ2 := hOkSA.of_extends hSA.1
      have hOkZ0 := hOkZ2.of_extends hZ2.1
      set A0 := bitsVal (env t) a0; set A1 := bitsVal (env t) a1
      set B0 := bitsVal (env t) b0; set B1 := bitsVal (env t) b1
      have hXv : bitsVal (env t) xs = A0 + 2 ^ lo * A1 := bitsVal_take_drop (env t) lo xs hlo_le
      have hYv : bitsVal (env t) ys = B0 + 2 ^ lo * B1 := bitsVal_take_drop (env t) lo ys (by omega)
      have hZ0v : bitsVal (env t) rZ0.1 = A0 * B0 := hZ0.2.2 env hOkZ0 t
      have hZ2v : bitsVal (env t) rZ2.1 = A1 * B1 := hZ2.2.2 env hOkZ2 t
      have hSAv : bitsVal (env t) sA = A0 + A1 := by
        have h1 := hSA.2.2 env hOkSA t
        simp only [↓reduceIte, padBitsZero_length, show b2n (evalBitAt (env t) .zero) = 0 by rfl, Nat.add_zero] at h1
        rw [padBitsZero_val (env t) hi a0 (by rw [ha0l]; omega)] at h1
        simp only [sA, bitsVal_append, hSA.2.1, padBitsZero_length, bitsVal, Nat.mul_zero, Nat.add_zero]
        apply h1
      have hSBv : bitsVal (env t) sB = B0 + B1 := by
        have h1 := hSB.2.2 env hOkSB t
        simp only [↓reduceIte, padBitsZero_length, show b2n (evalBitAt (env t) .zero) = 0 by rfl, Nat.add_zero] at h1
        rw [padBitsZero_val (env t) hi b0 (by rw [hb0l]; omega)] at h1
        simp only [sB, bitsVal_append, hSB.2.1, padBitsZero_length, bitsVal, Nat.mul_zero, Nat.add_zero]
        apply h1
      have hZ1v : bitsVal (env t) rZ1.1 = (A0 + A1) * (B0 + B1) := by
        rw [hZ1.2.2 env hOkZ1 t, hSAv, hSBv]
      have hZ1lt : (A0 + A1) * (B0 + B1) < 2 ^ mw := by
        rw [← hZ1v, ← hZ1l]; apply bitsVal_lt
      have hMid1v : bitsVal (env t) rM1.1 = (A0 + A1) * (B0 + B1) - A0 * B0 := by
        have h1 := hM1.2.2 env hOkM1 t
        rw [hZ1l, padBitsZero_val (env t) mw rZ0.1 (by rw [hZ0.2.1, ha0l]; omega), hZ1v, hZ0v] at h1
        have hltM : bitsVal (env t) rM1.1 < 2 ^ mw := by rw [← hZ1l, ← hM1.2.1]; apply bitsVal_lt
        have hge : A0 * B0 ≤ (A0 + A1) * (B0 + B1) := by grind
        have hmod : (bitsVal (env t) rM1.1 + A0 * B0) % 2 ^ mw = ((A0 + A1) * (B0 + B1)) % 2 ^ mw := h1
        rw [Nat.mod_eq_of_lt hZ1lt] at hmod
        have hle2 : bitsVal (env t) rM1.1 + A0 * B0 < 2 * 2 ^ mw := by omega
        by_cases hltS : bitsVal (env t) rM1.1 + A0 * B0 < 2 ^ mw
        · rw [Nat.mod_eq_of_lt hltS] at hmod; omega
        · have hsub : (bitsVal (env t) rM1.1 + A0 * B0) % 2 ^ mw = bitsVal (env t) rM1.1 + A0 * B0 - 2 ^ mw := by
            have hltDiff : bitsVal (env t) rM1.1 + A0 * B0 - 2 ^ mw < 2 ^ mw := by omega
            have hEq' : bitsVal (env t) rM1.1 + A0 * B0 =
                (bitsVal (env t) rM1.1 + A0 * B0 - 2 ^ mw) + 2 ^ mw := by omega
            conv_lhs => rw [hEq']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltDiff]
          rw [hsub] at hmod; omega
      have hMidv : bitsVal (env t) rM2.1 = A0 * B1 + A1 * B0 := by
        have h1 := hM2.2.2 env hOkM2 t
        rw [hM1.2.1, hZ1l, padBitsZero_val (env t) mw rZ2.1 (by rw [hZ2.2.1, ha1l]; omega), hMid1v, hZ2v] at h1
        have hltM2 : bitsVal (env t) rM2.1 < 2 ^ mw := by rw [← hZ1l, ← hM1.2.1, ← hM2.2.1]; apply bitsVal_lt
        have hEqMid : (A0 + A1) * (B0 + B1) - A0 * B0 = A0 * B1 + A1 * B0 + A1 * B1 := by grind
        rw [hEqMid] at h1
        have hltR : A0 * B1 + A1 * B0 + A1 * B1 < 2 ^ mw := by omega
        rw [Nat.mod_eq_of_lt hltR] at h1
        by_cases hltS : bitsVal (env t) rM2.1 + A1 * B1 < 2 ^ mw
        · rw [Nat.mod_eq_of_lt hltS] at h1; omega
        · have hsub : (bitsVal (env t) rM2.1 + A1 * B1) % 2 ^ mw = bitsVal (env t) rM2.1 + A1 * B1 - 2 ^ mw := by
            have hltDiff : bitsVal (env t) rM2.1 + A1 * B1 - 2 ^ mw < 2 ^ mw := by omega
            have hEq' : bitsVal (env t) rM2.1 + A1 * B1 =
                (bitsVal (env t) rM2.1 + A1 * B1 - 2 ^ mw) + 2 ^ mw := by omega
            conv_lhs => rw [hEq']
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt hltDiff]
          rw [hsub] at h1; omega
      have hAv := hAdd.2.2 env hOk t
      simp only [Bool.false_eq_true, ↓reduceIte, evalBitAt, b2n, Nat.add_zero] at hAv
      rw [hAv, hG.2.1, hG.2.2.2 env hOkG t]
      simp only [cols2, colSum_addBitsAt, colSum, Nat.pow_zero, Nat.one_mul, Nat.zero_add,
        hZ0v, hMidv, hZ2v]
      have hProdEq : A0 * B0 + 2 ^ lo * (A0 * B1 + A1 * B0) + 2 ^ (2 * lo) * (A1 * B1) =
          bitsVal (env t) xs * bitsVal (env t) ys := by
        rw [hXv, hYv, show 2 ^ (2 * lo) = 2 ^ lo * 2 ^ lo by rw [show 2 * lo = lo + lo by omega, Nat.pow_add]]
        grind
      rw [hProdEq]
      apply Nat.mod_eq_of_lt
      rw [show 2 * n = xs.length + ys.length by omega, Nat.pow_add]
      apply Nat.mul_lt_mul_of_lt_of_lt (bitsVal_lt _ _) (bitsVal_lt _ _)

/-! ## 4. Verified Non-Restoring `sqrt_size` (`~2,144` LUT-6s!) & Radix-16 CSA `sqrt_depth` -/

/-- One non-restoring `sqrt_size` step with ZERO extra inverter LUTs:
    - `cur = [a0, a1] ++ rLow` (length `s + 3`)
    - `T   = [1, !subMode] ++ qLsb ++ [0]` (`4*Q + 1` if `subMode`, `4*Q + 3` if `!subMode`)
    - Emits `r0 = !a0` (1 LUT-1), `r1 = a1 ^ !a0` (1 LUT-2, independent of `subMode`!),
      `r2` (5-input LUT folding `carry1/borrow1` without inverting `subMode`!), and
      `emitAddSubLoop` (1.0 LUT-6/bit) on bits `3 .. s + 2` with `negTop = true` so the MSB
      IS `q_s = !sign_s` directly! -/
def emitSqrtSizeStep (s : GenState) (a0 a1 : Bit) (rLow qLsb : List Bit) (subMode : Bit) :
    Bit × List Bit × GenState :=
  let (r0, s1) := emitLut1 s a0 (!·)
  let (r1, s2) := emitLut2 s1 a0 a1 fun x0 x1 => xor x1 (!x0)
  -- For bit 2..: cur_tail = rLow (length s + 1), T_tail = qLsb ++ [.zero] (length s + 1)!
  -- Carry/borrow into bit 2:
  --   subMode = true:  borrow1 = !a1 && !a0
  --   subMode = false: carry1  = a1 || a0
  match rLow, qLsb ++ [.zero] with
  | [], _ | _, [] => (r1, [r0], s2)
  | [x2], [y2] =>
    -- s = 0 case (`W = 3`): bit 2 IS the MSB (so negate it directly to output `q_0`!)
    let (q0, s3) := emitLut5 s2 a0 a1 x2 y2 subMode fun b0 b1 cx cy sm =>
      let cin2 := if sm then (!b1 && !b0) else (b1 || b0)
      !(xor (xor cx cy) cin2)
    (q0, [r0, r1], s3)
  | x2 :: xRest, y2 :: yRest =>
    let (r2, s3) := emitLut5 s2 a0 a1 x2 y2 subMode fun b0 b1 cx cy sm =>
      let cin2 := if sm then (!b1 && !b0) else (b1 || b0)
      xor (xor cx cy) cin2
    let (rest, s4) := emitAddSubLoop s3 x2 y2 r2 subMode true xRest yRest
    let allBits := r0 :: r1 :: r2 :: rest
    let qBit := rest.getLastD r2
    let nextLow := allBits.take (allBits.length - 1)
    (qBit, nextLow, s4)

private theorem sqrtSizeStep_low2 (a0 a1 sm : Bool) :
    let r0 := !a0
    let r1 := xor a1 (!a0)
    let y1 := !sm
    if sm then
      b2n r0 + 2 * b2n r1 + (1 + 2 * b2n y1) =
        b2n a0 + 2 * b2n a1 + 4 * b2n (!a1 && !a0)
    else
      b2n r0 + 2 * b2n r1 + 4 * b2n (a1 || a0) =
        b2n a0 + 2 * b2n a1 + (1 + 2 * b2n y1) := by
  cases a0 <;> cases a1 <;> cases sm <;> decide

private theorem sqrtSizeStep_recov2 (a0 a1 x2 y2 sm : Bool) :
    let cin2 := if sm then (!a1 && !a0) else (a1 || a0)
    let r2 := xor (xor x2 y2) cin2
    if sm then
      recovBorrow x2 y2 r2 = ((!x2 && y2) || (cin2 && !(x2 != y2))) ∧
      b2n r2 + b2n y2 + b2n cin2 = b2n x2 + 2 * b2n (recovBorrow x2 y2 r2)
    else
      recovCarry x2 y2 r2 = ((x2 && y2) || (cin2 && (x2 != y2))) ∧
      b2n r2 + 2 * b2n (recovCarry x2 y2 r2) = b2n x2 + b2n y2 + b2n cin2 := by
  cases a0 <;> cases a1 <;> cases x2 <;> cases y2 <;> cases sm <;> decide

private theorem undoNegTop_split_last (st : Nat → Bool) (bs : List Bit) (hne : bs ≠ []) :
    undoNegTop true st bs =
      bitsVal st (bs.take (bs.length - 1)) +
      2 ^ (bs.length - 1) * b2n (!evalBitAt st (bs.getLast hne)) := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => simp [undoNegTop, bitsVal]
    | cons b2 bs2 =>
      simp only [undoNegTop, List.length_cons, Nat.add_sub_cancel, List.getLast_cons_cons]
      have htake : (b :: b2 :: bs2).take (bs2.length + 1) = b :: (b2 :: bs2).take bs2.length := rfl
      rw [htake]
      simp only [bitsVal]
      have hih := ih (by simp)
      simp only [List.length_cons, Nat.add_sub_cancel] at hih
      rw [hih, Nat.pow_succ]
      grind

theorem emitSqrtSizeStep_spec (s : GenState) (a0 a1 : Bit) (rLow qLsb : List Bit) (subMode : Bit)
    (hlen : rLow.length = qLsb.length + 1) :
    let res := emitSqrtSizeStep s a0 a1 rLow qLsb subMode
    GenExtends s res.2.2 ∧ res.2.1.length = qLsb.length + 2 ∧
    ∀ env, GenOk env res.2.2 → ∀ t,
      let W := qLsb.length + 3
      let cur := b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) + 4 * bitsVal (env t) rLow
      let Q := bitsVal (env t) qLsb
      let rFull := bitsVal (env t) res.2.1 + 2 ^ (W - 1) * b2n (!evalBitAt (env t) res.1)
      if evalBitAt (env t) subMode then
        (rFull + (4 * Q + 1)) % 2 ^ W = cur % 2 ^ W
      else
        rFull = (cur + (4 * Q + 3)) % 2 ^ W := by
  have hQpad : (qLsb ++ [Bit.zero]).length = qLsb.length + 1 := by simp
  cases hrL : rLow with
  | nil => simp [hrL] at hlen
  | cons x2 xRest =>
    cases hqp : qLsb ++ [Bit.zero] with
    | nil => simp [hqp] at hQpad
    | cons y2 yRest =>
      have hlenRest : xRest.length = yRest.length := by
        have h1 : (x2 :: xRest).length = qLsb.length + 1 := by rw [← hrL]; apply hlen
        have h2 : (y2 :: yRest).length = qLsb.length + 1 := by rw [← hqp]; apply hQpad
        simp at h1 h2; omega
      have hQval : ∀ (env : NetEnv) (t : Nat), bitsVal (env t) (y2 :: yRest) = bitsVal (env t) qLsb := by
        intro env t; rw [← hqp, bitsVal_append]; simp [bitsVal, evalBitAt, b2n]
      cases xRest with
      | nil =>
        cases yRest with
        | cons _ _ => simp at hlenRest
        | nil =>
          have hq0 : qLsb.length = 0 := by
            rw [hrL] at hlen; simp only [List.length_cons, List.length_nil] at hlen; omega
          simp only [emitSqrtSizeStep, hqp]
          refine ⟨(emitLut1_extends _ _ _).trans ((emitLut2_extends _ _ _ _).trans (emitLut5_extends _ _ _ _ _ _ _)),
            by simp [hq0], fun env hOk t => ?_⟩
          have hOk2 := hOk.of_extends (emitLut5_extends _ _ _ _ _ _ _)
          have hOk1 := hOk2.of_extends (emitLut2_extends _ _ _ _)
          have hr0 := emitLut1_val hOk1 t
          have hr1 := emitLut2_val hOk2 t
          have hqbit := emitLut5_val hOk t
          have hQv : bitsVal (env t) qLsb = 0 := by
            cases qLsb with | nil => rfl | cons _ _ => simp at hq0
          have hy2v : evalBitAt (env t) y2 = false := by
            have := hQval env t; rw [hQv] at this
            simp [bitsVal, b2n] at this
            cases h : evalBitAt (env t) y2 <;> simp [h] at this ⊢
          simp only [hq0, Nat.zero_add, bitsVal, hr0, hr1, hqbit, hy2v, hQv, Nat.mul_zero, Nat.add_zero]
          cases evalBitAt (env t) subMode <;> cases evalBitAt (env t) a0 <;>
            cases evalBitAt (env t) a1 <;> cases evalBitAt (env t) x2 <;> decide
      | cons x3 xs3 =>
        cases yRest with
        | nil => simp at hlenRest
        | cons y3 ys3 =>
          simp only [emitSqrtSizeStep, hqp]
          set r0_s1 := emitLut1 s a0 (!·)
          set r1_s2 := emitLut2 r0_s1.2 a0 a1 fun x0 x1 => xor x1 (!x0)
          set r2_s3 := emitLut5 r1_s2.2 a0 a1 x2 y2 subMode fun b0 b1 cx cy sm =>
            let cin2 := if sm then (!b1 && !b0) else (b1 || b0)
            xor (xor cx cy) cin2
          have hLoop := emitAddSubLoop_spec r2_s3.2 x2 y2 r2_s3.1 subMode true (x3 :: xs3) (y3 :: ys3) hlenRest
          set lp := emitAddSubLoop r2_s3.2 x2 y2 r2_s3.1 subMode true (x3 :: xs3) (y3 :: ys3)
          have hneLp : lp.1 ≠ [] := by intro h; have := hLoop.2.1; rw [h] at this; simp at this
          have hLenAll : (r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1).length = qLsb.length + 3 := by
            simp only [List.length_cons, hLoop.2.1]
            have h1 : (x2 :: x3 :: xs3).length = qLsb.length + 1 := by rw [← hrL]; apply hlen
            simp at h1; omega
          refine ⟨(emitLut1_extends _ _ _).trans ((emitLut2_extends _ _ _ _).trans
            ((emitLut5_extends _ _ _ _ _ _ _).trans hLoop.1)),
            by rw [List.length_take_of_le (by omega), hLenAll]; omega, fun env hOk t => ?_⟩
          have hOk3 := hOk.of_extends hLoop.1
          have hOk2 := hOk3.of_extends (emitLut5_extends _ _ _ _ _ _ _)
          have hOk1 := hOk2.of_extends (emitLut2_extends _ _ _ _)
          have hr0 : evalBitAt (env t) r0_s1.1 = !evalBitAt (env t) a0 := emitLut1_val hOk1 t
          have hr1 : evalBitAt (env t) r1_s2.1 = xor (evalBitAt (env t) a1) (!evalBitAt (env t) a0) := emitLut2_val hOk2 t
          have hr2 : evalBitAt (env t) r2_s3.1 =
              xor (xor (evalBitAt (env t) x2) (evalBitAt (env t) y2))
                  (if evalBitAt (env t) subMode then (!evalBitAt (env t) a1 && !evalBitAt (env t) a0)
                   else (evalBitAt (env t) a1 || evalBitAt (env t) a0)) := emitLut5_val hOk3 t
          have hLpSpec := hLoop.2.2 env hOk t
          have hLast : lp.1.getLastD r2_s3.1 = lp.1.getLast hneLp := by
            have hGen : ∀ (l : List Bit) (hne : l ≠ []), l.getLastD r2_s3.1 = l.getLast hne := by
              intro l hne; cases l with | nil => contradiction | cons _ _ => simp [List.getLastD]
            apply hGen lp.1 hneLp
          have hUndoLp := undoNegTop_split_last (env t) lp.1 hneLp
          have hTakeAll : (r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1).take ((r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1).length - 1) =
              r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1.take (lp.1.length - 1) := by
            simp only [List.length_cons]
            have hlpPos : 1 ≤ lp.1.length := by rw [hLoop.2.1]; simp
            have : lp.1.length + 1 + 1 + 1 - 1 = (lp.1.length - 1) + 3 := by omega
            rw [this]; rfl
          have hW : qLsb.length + 3 = (x3 :: xs3).length + 3 := by
            rw [hrL] at hlen; simp only [List.length_cons] at hlen ⊢; omega
          have hRfull : bitsVal (env t) ((r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1).take
                ((r0_s1.1 :: r1_s2.1 :: r2_s3.1 :: lp.1).length - 1)) +
              2 ^ (qLsb.length + 3 - 1) * b2n (!evalBitAt (env t) (lp.1.getLastD r2_s3.1)) =
              b2n (evalBitAt (env t) r0_s1.1) + 2 * b2n (evalBitAt (env t) r1_s2.1) +
              4 * b2n (evalBitAt (env t) r2_s3.1) + 8 * undoNegTop true (env t) lp.1 := by
            rw [hTakeAll, hLast, hUndoLp, hLoop.2.1]
            simp only [bitsVal]
            have hpow : 2 ^ (qLsb.length + 3 - 1) = 8 * 2 ^ ((x3 :: xs3).length - 1) := by
              have hpos : 1 ≤ (x3 :: xs3).length := by simp
              rw [show qLsb.length + 3 - 1 = 3 + ((x3 :: xs3).length - 1) by omega, Nat.pow_add]
            rw [hpow]; grind
          rw [hRfull, ← hQval env t]
          have hlow := sqrtSizeStep_low2 (evalBitAt (env t) a0) (evalBitAt (env t) a1) (evalBitAt (env t) subMode)
          have hrec := sqrtSizeStep_recov2 (evalBitAt (env t) a0) (evalBitAt (env t) a1)
            (evalBitAt (env t) x2) (evalBitAt (env t) y2) (evalBitAt (env t) subMode)
          have hpowW : 2 ^ (qLsb.length + 3) = 8 * 2 ^ (x3 :: xs3).length := by
            rw [hW, Nat.add_comm, Nat.pow_add]
          have hmod8 : ∀ a b k : Nat, a < 8 → (a + 8 * b) % (8 * k) = a + 8 * (b % k) := by
            intro a b k ha
            have hk := Nat.div_add_mod b k
            have h1 : a + 8 * b = a + 8 * (b % k) + (8 * k) * (b / k) := by grind
            by_cases hk0 : k = 0
            · subst hk0; simp
            · have hlt : a + 8 * (b % k) < 8 * k := by
                have := Nat.mod_lt b (Nat.pos_of_ne_zero hk0); omega
              rw [h1, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          cases hsm : evalBitAt (env t) subMode with
          | true =>
            simp only [hsm, ↓reduceIte, recovAddSub] at hLpSpec hlow hrec hr2 ⊢
            rw [hr0, hr1, hr2]
            have hbEq : recovBorrow (evalBitAt (env t) x2) (evalBitAt (env t) y2) (evalBitAt (env t) r2_s3.1) =
                ((!evalBitAt (env t) x2 && evalBitAt (env t) y2) ||
                 ((!evalBitAt (env t) a1 && !evalBitAt (env t) a0) &&
                  !(evalBitAt (env t) x2 != evalBitAt (env t) y2))) := by
              rw [hr2]; apply hrec.1
            rw [hbEq] at hLpSpec
            rw [← hrec.1] at hLpSpec
            have hY2 : bitsVal (env t) (y2 :: y3 :: ys3) = b2n (evalBitAt (env t) y2) + 2 * bitsVal (env t) (y3 :: ys3) := rfl
            have hX2 : bitsVal (env t) (x2 :: x3 :: xs3) = b2n (evalBitAt (env t) x2) + 2 * bitsVal (env t) (x3 :: xs3) := rfl
            rw [hY2, hX2]
            set lowA := b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) + 4 * b2n (evalBitAt (env t) x2)
            have hlowAlt : lowA < 8 := by
              dsimp only [lowA]
              cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) a1 <;> cases evalBitAt (env t) x2 <;> decide
            have hLHS : b2n (!evalBitAt (env t) a0) + 2 * b2n (xor (evalBitAt (env t) a1) (!evalBitAt (env t) a0)) +
                4 * b2n (xor (xor (evalBitAt (env t) x2) (evalBitAt (env t) y2)) (!evalBitAt (env t) a1 && !evalBitAt (env t) a0)) +
                8 * undoNegTop true (env t) lp.1 +
                (4 * (b2n (evalBitAt (env t) y2) + 2 * bitsVal (env t) (y3 :: ys3)) + 1) =
                lowA + 8 * (undoNegTop true (env t) lp.1 + bitsVal (env t) (y3 :: ys3) +
                  b2n (recovBorrow (evalBitAt (env t) x2) (evalBitAt (env t) y2)
                    (xor (xor (evalBitAt (env t) x2) (evalBitAt (env t) y2)) (!evalBitAt (env t) a1 && !evalBitAt (env t) a0)))) := by
              dsimp only [lowA]
              have hlow' := hlow; simp only [show b2n (!true) = 0 by rfl] at hlow'
              omega
            have hRHS : b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) +
                4 * (b2n (evalBitAt (env t) x2) + 2 * bitsVal (env t) (x3 :: xs3)) =
                lowA + 8 * bitsVal (env t) (x3 :: xs3) := by dsimp only [lowA]; omega
            rw [hLHS, hRHS, hpowW, hmod8 _ _ _ hlowAlt, hmod8 _ _ _ hlowAlt, hLpSpec]
          | false =>
            simp only [hsm, Bool.false_eq_true, ↓reduceIte, recovAddSub] at hLpSpec hlow hrec hr2 ⊢
            rw [hr0, hr1, hr2]
            have hcEq : recovCarry (evalBitAt (env t) x2) (evalBitAt (env t) y2) (evalBitAt (env t) r2_s3.1) =
                ((evalBitAt (env t) x2 && evalBitAt (env t) y2) ||
                 ((evalBitAt (env t) a1 || evalBitAt (env t) a0) &&
                  (evalBitAt (env t) x2 != evalBitAt (env t) y2))) := by
              rw [hr2]; apply hrec.1
            rw [hcEq] at hLpSpec
            rw [← hrec.1] at hLpSpec
            rw [hLpSpec]
            have hY2 : bitsVal (env t) (y2 :: y3 :: ys3) = b2n (evalBitAt (env t) y2) + 2 * bitsVal (env t) (y3 :: ys3) := rfl
            have hX2 : bitsVal (env t) (x2 :: x3 :: xs3) = b2n (evalBitAt (env t) x2) + 2 * bitsVal (env t) (x3 :: xs3) := rfl
            rw [hY2, hX2]
            set lowR := b2n (!evalBitAt (env t) a0) + 2 * b2n (xor (evalBitAt (env t) a1) (!evalBitAt (env t) a0)) +
                4 * b2n (xor (xor (evalBitAt (env t) x2) (evalBitAt (env t) y2)) (evalBitAt (env t) a1 || evalBitAt (env t) a0))
            have hlowRlt : lowR < 8 := by
              dsimp only [lowR]
              cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) a1 <;>
                cases evalBitAt (env t) x2 <;> cases evalBitAt (env t) y2 <;> decide
            have hRHS : b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) +
                4 * (b2n (evalBitAt (env t) x2) + 2 * bitsVal (env t) (x3 :: xs3)) +
                (4 * (b2n (evalBitAt (env t) y2) + 2 * bitsVal (env t) (y3 :: ys3)) + 3) =
                lowR + 8 * (bitsVal (env t) (x3 :: xs3) + bitsVal (env t) (y3 :: ys3) +
                  b2n (recovCarry (evalBitAt (env t) x2) (evalBitAt (env t) y2)
                    (xor (xor (evalBitAt (env t) x2) (evalBitAt (env t) y2)) (evalBitAt (env t) a1 || evalBitAt (env t) a0)))) := by
              dsimp only [lowR]
              have hlow' := hlow; simp only [show b2n (!false) = 1 by rfl] at hlow'
              omega
            rw [hRHS, hpowW, hmod8 _ _ _ hlowRlt]

/-- Non-restoring `$lut` integer square root loop (`2*n → n` bits, `~2,144` LUT-6s for `n = 64`!). -/
def emitNonRestoringSqrtLoop (s : GenState) (aArr : Array Bit) :
    Nat → List Bit → List Bit → Bit → List Bit × GenState
  | 0, _, qLsb, _ => (qLsb, s)
  | rem + 1, rLow, qLsb, subMode =>
    let a0 := aArr.getD (2 * rem) .zero
    let a1 := aArr.getD (2 * rem + 1) .zero
    let (qBit, nextLow, s1) := emitSqrtSizeStep s a0 a1 rLow qLsb subMode
    emitNonRestoringSqrtLoop s1 aArr rem nextLow (qBit :: qLsb) qBit

def emitNonRestoringSqrtSize (s : GenState) (aBits : List Bit) : List Bit × GenState :=
  emitNonRestoringSqrtLoop s aBits.toArray (aBits.length / 2) [.zero] [] .one

/-- Top-`k`-pairs value of `aArr` of length `2*n`: `bitsVal aArr[2*rem .. 2*n-1]`. -/
private def topPairsVal (st : Nat → Bool) (aArr : Array Bit) (n rem : Nat) : Nat :=
  if h : rem ≤ n then
    (bitsVal st aArr.toList) / 2 ^ (2 * rem)
  else 0

private theorem topPairsVal_step (st : Nat → Bool) (aArr : Array Bit) (n rem : Nat)
    (hrem : rem + 1 ≤ n) (hsz : aArr.size = 2 * n) :
    topPairsVal st aArr n rem =
      4 * topPairsVal st aArr n (rem + 1) +
      b2n (evalBitAt st (aArr.getD (2 * rem) .zero)) +
      2 * b2n (evalBitAt st (aArr.getD (2 * rem + 1) .zero)) := by
  have hle1 : rem ≤ n := by omega
  simp only [topPairsVal, hle1, hrem, ↓reduceDIte]
  set V := bitsVal st aArr.toList
  have hpow : 2 ^ (2 * (rem + 1)) = 2 ^ (2 * rem) * 4 := by
    rw [show 2 * (rem + 1) = 2 * rem + 2 by omega, Nat.pow_add]
  have hdiv : V / 2 ^ (2 * (rem + 1)) = (V / 2 ^ (2 * rem)) / 4 := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
  have hdm := Nat.div_add_mod (V / 2 ^ (2 * rem)) 4
  have htb0 : V.testBit (2 * rem) = evalBitAt st (aArr.getD (2 * rem) .zero) := by
    rw [bitsVal_testBit]
    have hlt : 2 * rem < aArr.toList.length := by simp [hsz]; omega
    simp [hlt, Array.getD, hsz, show 2 * rem < 2 * n by omega]
  have htb1 : V.testBit (2 * rem + 1) = evalBitAt st (aArr.getD (2 * rem + 1) .zero) := by
    rw [bitsVal_testBit]
    have hlt : 2 * rem + 1 < aArr.toList.length := by simp [hsz]; omega
    simp [hlt, Array.getD, hsz, show 2 * rem + 1 < 2 * n by omega]
  have hmod4 : (V / 2 ^ (2 * rem)) % 4 =
      b2n (V.testBit (2 * rem)) + 2 * b2n (V.testBit (2 * rem + 1)) := by
    set X := V / 2 ^ (2 * rem)
    have h0 : V.testBit (2 * rem) = (X % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, X]
    have h1 : V.testBit (2 * rem + 1) = ((X / 2) % 2 == 1) := by
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, X, Nat.pow_succ,
            ← Nat.div_div_eq_div_mul]
    rw [h0, h1]
    have hlt4 : X % 4 < 4 := Nat.mod_lt X (by omega)
    have h2 : X % 2 = (X % 4) % 2 := by omega
    have h3 : (X / 2) % 2 = ((X % 4) / 2) % 2 := by omega
    rw [h2, h3]
    match hm : X % 4 with
    | 0 | 1 | 2 | 3 => decide
    | k + 4 => omega
  rw [hdiv, ← htb0, ← htb1]; omega

private theorem nat_sqrt_unique (V Q : Nat) (h1 : Q * Q ≤ V) (h2 : V < (Q + 1) * (Q + 1)) :
    Q = Nat.sqrt V := by
  have hs1 : Nat.sqrt V * Nat.sqrt V ≤ V := Nat.sqrt_le V
  have hs2 : V < (Nat.sqrt V + 1) * (Nat.sqrt V + 1) := Nat.lt_succ_sqrt V
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hle : Q + 1 ≤ Nat.sqrt V := hlt
    have : (Q + 1) * (Q + 1) ≤ Nat.sqrt V * Nat.sqrt V := Nat.mul_le_mul hle hle
    omega
  · have hle : Nat.sqrt V + 1 ≤ Q := hgt
    have : (Nat.sqrt V + 1) * (Nat.sqrt V + 1) ≤ Q * Q := Nat.mul_le_mul hle hle
    omega

/-- Signed non-restoring invariant:
    At step `s` (`qLsb.length = s`), `Q = bitsVal qLsb`, `A_top = topPairsVal aArr n rem`:
    - If `subMode = true` (`R_signed ≥ 0`):
      `A_top = Q * Q + R` with `R ≤ 2 * Q` and `bitsVal rLow = R`
    - If `subMode = false` (`R_signed < 0`):
      `A_top + negR = (Q + 1) * (Q + 1)` with `1 ≤ negR ≤ 2 * Q + 1` and `bitsVal rLow + negR = 2 ^ (s + 1)`!
    Notice in BOTH cases `Q * Q ≤ A_top < (Q + 1) * (Q + 1)`, so at `rem = 0`, `Q = Nat.sqrt V`! -/
private theorem emitNonRestoringSqrtLoop_spec (s : GenState) (aArr : Array Bit) (n : Nat)
    (hsz : aArr.size = 2 * n) :
    ∀ (rem : Nat) (rLow qLsb : List Bit) (subMode : Bit),
      rem + qLsb.length = n →
      rLow.length = qLsb.length + 1 →
      let res := emitNonRestoringSqrtLoop s aArr rem rLow qLsb subMode
      GenExtends s res.2 ∧ res.1.length = n ∧
      ∀ env, GenOk env res.2 → ∀ t,
        let Atop := topPairsVal (env t) aArr n rem
        let Q := bitsVal (env t) qLsb
        (if evalBitAt (env t) subMode then
           ∃ R, Atop = Q * Q + R ∧ R ≤ 2 * Q ∧ bitsVal (env t) rLow = R
         else
           ∃ negR, 1 ≤ negR ∧ negR ≤ 2 * Q + 1 ∧ Atop + negR = (Q + 1) * (Q + 1) ∧
             bitsVal (env t) rLow + negR = 2 ^ (qLsb.length + 1)) →
        bitsVal (env t) res.1 = Nat.sqrt (bitsVal (env t) aArr.toList) := by
  intro rem
  induction rem generalizing s with
  | zero =>
    intro rLow qLsb subMode hsum _
    refine ⟨GenExtends.refl s, by simp [emitNonRestoringSqrtLoop]; omega, fun env _ t hInv => ?_⟩
    simp only [emitNonRestoringSqrtLoop]
    have hA : topPairsVal (env t) aArr n 0 = bitsVal (env t) aArr.toList := by
      simp [topPairsVal]
    rw [hA] at hInv
    set V := bitsVal (env t) aArr.toList
    set Q := bitsVal (env t) qLsb
    have hBounds : Q * Q ≤ V ∧ V < (Q + 1) * (Q + 1) := by
      cases hsm : evalBitAt (env t) subMode
      · simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hInv
        rcases hInv with ⟨negR, h1, h2, h3, _⟩
        have : (Q + 1) * (Q + 1) = Q * Q + 2 * Q + 1 := by grind
        omega
      · simp only [hsm, ↓reduceIte] at hInv
        rcases hInv with ⟨R, h1, h2, _⟩
        have : (Q + 1) * (Q + 1) = Q * Q + 2 * Q + 1 := by grind
        omega
    apply nat_sqrt_unique V Q hBounds.1 hBounds.2
  | succ rem ih =>
    intro rLow qLsb subMode hsum hrLen
    simp only [emitNonRestoringSqrtLoop]
    set a0 := aArr.getD (2 * rem) .zero
    set a1 := aArr.getD (2 * rem + 1) .zero
    have hStep := emitSqrtSizeStep_spec s a0 a1 rLow qLsb subMode hrLen
    set step := emitSqrtSizeStep s a0 a1 rLow qLsb subMode
    have hRec := ih step.2.2 step.2.1 (step.1 :: qLsb) step.1
      (by simp; omega) (by simp [hStep.2.1])
    refine ⟨hStep.1.trans hRec.1, hRec.2.1, fun env hOk t hInv => ?_⟩
    apply hRec.2.2 env hOk t
    have hOkStep := hOk.of_extends hRec.1
    have hEq := hStep.2.2 env hOkStep t
    have hTop := topPairsVal_step (env t) aArr n rem (by omega) hsz
    set Atop := topPairsVal (env t) aArr n (rem + 1)
    set Atop' := topPairsVal (env t) aArr n rem
    set Q := bitsVal (env t) qLsb
    set a2 := b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1)
    have ha2 : a2 ≤ 3 := by
      dsimp only [a2]; cases evalBitAt (env t) a0 <;> cases evalBitAt (env t) a1 <;> decide
    have hQlt : Q < 2 ^ qLsb.length := bitsVal_lt (env t) qLsb
    set P := 2 ^ (qLsb.length + 1)
    have hP2 : P = 2 * 2 ^ qLsb.length := by simp [P, Nat.pow_succ]; omega
    have hPowW : 2 ^ (qLsb.length + 3) = 4 * P := by
      rw [show qLsb.length + 3 = (qLsb.length + 1) + 2 by omega, Nat.pow_add]; omega
    have hPowWm1 : 2 ^ (qLsb.length + 3 - 1) = 2 * P := by
      rw [show qLsb.length + 3 - 1 = (qLsb.length + 1) + 1 by omega, Nat.pow_add]; omega
    have hPowNext : 2 ^ ((step.1 :: qLsb).length + 1) = 2 * P := by
      simp only [List.length_cons]
      rw [show qLsb.length + 1 + 1 = (qLsb.length + 1) + 1 by omega, Nat.pow_add]; omega
    set nextLow := bitsVal (env t) step.2.1
    have hNextLt : nextLow < 2 * P := by
      have hlt := bitsVal_lt (env t) step.2.1
      rw [hStep.2.1, show qLsb.length + 2 = (qLsb.length + 1) + 1 by omega, Nat.pow_add] at hlt
      omega
    set qB := evalBitAt (env t) step.1
    set rFull := nextLow + 2 * P * b2n (!qB)
    have hrFullLt : rFull < 4 * P := by
      dsimp only [rFull]; cases qB <;> simp [b2n] <;> omega
    have hQ' : bitsVal (env t) (step.1 :: qLsb) = b2n qB + 2 * Q := by simp [bitsVal, qB, Q]
    have hAtop' : Atop' = 4 * Atop + a2 := by dsimp only [Atop', Atop, a2, a0, a1]; omega
    dsimp only at hEq hInv ⊢
    rw [hPowWm1, hPowW] at hEq
    rw [hQ', hPowNext]
    cases hsm : evalBitAt (env t) subMode with
    | true =>
      simp only [hsm, ↓reduceIte] at hEq hInv
      rcases hInv with ⟨R, hA, hRle, hrLowEq⟩
      set cur := a2 + 4 * R
      have hcurEq : b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) + 4 * bitsVal (env t) rLow = cur := by
        rw [hrLowEq]
      rw [hcurEq] at hEq
      have hcurLt : cur < 4 * P := by omega
      rw [Nat.mod_eq_of_lt hcurLt] at hEq
      have hrFullMod : (rFull + (4 * Q + 1)) % (4 * P) = cur := hEq
      by_cases hge : 4 * Q + 1 ≤ cur
      · set R' := cur - (4 * Q + 1)
        have hR'le : R' ≤ 4 * Q + 2 := by omega
        have hR'lt : R' < 2 * P := by omega
        have hrFullVal : rFull = R' := by
          have h1 : rFull + (4 * Q + 1) < 8 * P := by omega
          have hmod : (rFull + (4 * Q + 1)) % (4 * P) = R' + (4 * Q + 1) := by omega
          by_cases hlt4 : rFull + (4 * Q + 1) < 4 * P
          · rw [Nat.mod_eq_of_lt hlt4] at hmod; omega
          · have hsub : (rFull + (4 * Q + 1)) % (4 * P) = rFull + (4 * Q + 1) - 4 * P := by
              have hlt' : rFull + (4 * Q + 1) - 4 * P < 4 * P := by omega
              have hEq' : rFull + (4 * Q + 1) = (rFull + (4 * Q + 1) - 4 * P) + 4 * P := by omega
              conv_lhs => rw [hEq']
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
            rw [hsub] at hmod; omega
        have hqTrue : qB = true := by
          cases hq : qB
          · simp [rFull, hq, b2n] at hrFullVal; omega
          · rfl
        have hnextEq : nextLow = R' := by simp [rFull, hqTrue, b2n] at hrFullVal; omega
        simp only [hqTrue, ↓reduceIte, b2n]
        refine ⟨R', ?_, by omega, hnextEq⟩
        have : (1 + 2 * Q) * (1 + 2 * Q) = 4 * (Q * Q) + 4 * Q + 1 := by grind
        omega
      · set negR' := (4 * Q + 1) - cur
        have hnegLe : negR' ≤ 4 * Q + 1 := by omega
        have hnegLt : negR' < 2 * P := by omega
        have hrFullVal : rFull = 4 * P - negR' := by
          have hmod : (rFull + (4 * Q + 1)) % (4 * P) = cur := hrFullMod
          by_cases hlt4 : rFull + (4 * Q + 1) < 4 * P
          · rw [Nat.mod_eq_of_lt hlt4] at hmod; omega
          · have hsub : (rFull + (4 * Q + 1)) % (4 * P) = rFull + (4 * Q + 1) - 4 * P := by
              have hlt' : rFull + (4 * Q + 1) - 4 * P < 4 * P := by omega
              have hEq' : rFull + (4 * Q + 1) = (rFull + (4 * Q + 1) - 4 * P) + 4 * P := by omega
              conv_lhs => rw [hEq']
              rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt']
            rw [hsub] at hmod; omega
        have hqFalse : qB = false := by
          cases hq : qB
          · rfl
          · simp [rFull, hq, b2n] at hrFullVal; omega
        have hnextEq : nextLow + negR' = 2 * P := by simp [rFull, hqFalse, b2n] at hrFullVal; omega
        simp only [hqFalse, Bool.false_eq_true, ↓reduceIte, b2n]
        refine ⟨negR', by omega, by omega, ?_, hnextEq⟩
        have : (0 + 2 * Q + 1) * (0 + 2 * Q + 1) = 4 * (Q * Q) + 4 * Q + 1 := by grind
        omega
    | false =>
      simp only [hsm, Bool.false_eq_true, ↓reduceIte] at hEq hInv
      rcases hInv with ⟨negR, hneg1, hnegLe, hA, hrLowSum⟩
      have hrLowVal : bitsVal (env t) rLow = P - negR := by omega
      have hcurSum : b2n (evalBitAt (env t) a0) + 2 * b2n (evalBitAt (env t) a1) +
          4 * bitsVal (env t) rLow + (4 * Q + 3) =
          4 * P + a2 + 4 * Q + 3 - 4 * negR := by
        rw [hrLowVal]; dsimp only [a2]; omega
      rw [hcurSum] at hEq
      have hSqRel : 4 * (Q + 1) * (Q + 1) = (2 * Q + 1) * (2 * Q + 1) + 4 * Q + 3 := by grind
      have hAtop'Rel : Atop' + 4 * negR = (2 * Q + 1) * (2 * Q + 1) + a2 + 4 * Q + 3 := by
        have : 4 * (Atop + negR) = 4 * ((Q + 1) * (Q + 1)) := by omega
        have : 4 * ((Q + 1) * (Q + 1)) = 4 * (Q + 1) * (Q + 1) := by grind
        omega
      by_cases hge : 4 * negR ≤ a2 + 4 * Q + 3
      · set R' := a2 + 4 * Q + 3 - 4 * negR
        have hR'le : R' ≤ 4 * Q + 2 := by omega
        have hR'lt : R' < 2 * P := by omega
        have hrFullVal : rFull = R' := by
          have hModEq : (4 * P + a2 + 4 * Q + 3 - 4 * negR) % (4 * P) = R' := by
            have h1 : 4 * P + a2 + 4 * Q + 3 - 4 * negR = R' + 1 * (4 * P) := by omega
            rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
          rw [hModEq] at hEq; omega
        have hqTrue : qB = true := by
          cases hq : qB
          · simp [rFull, hq, b2n] at hrFullVal; omega
          · rfl
        have hnextEq : nextLow = R' := by simp [rFull, hqTrue, b2n] at hrFullVal; omega
        simp only [hqTrue, ↓reduceIte, b2n]
        refine ⟨R', ?_, by omega, hnextEq⟩
        have : (1 + 2 * Q) * (1 + 2 * Q) = (2 * Q + 1) * (2 * Q + 1) := by grind
        omega
      · set negR' := 4 * negR - (a2 + 4 * Q + 3)
        have hnegLe' : negR' ≤ 4 * Q + 1 := by omega
        have hnegLt' : negR' < 2 * P := by omega
        have hrFullVal : rFull = 4 * P - negR' := by
          have h1 : 4 * P + a2 + 4 * Q + 3 - 4 * negR = 4 * P - negR' := by omega
          rw [h1, Nat.mod_eq_of_lt (by omega)] at hEq; omega
        have hqFalse : qB = false := by
          cases hq : qB
          · rfl
          · simp [rFull, hq, b2n] at hrFullVal; omega
        have hnextEq : nextLow + negR' = 2 * P := by simp [rFull, hqFalse, b2n] at hrFullVal; omega
        simp only [hqFalse, Bool.false_eq_true, ↓reduceIte, b2n]
        refine ⟨negR', by omega, by omega, ?_, hnextEq⟩
        have : (0 + 2 * Q + 1) * (0 + 2 * Q + 1) = (2 * Q + 1) * (2 * Q + 1) := by grind
        omega

theorem emitNonRestoringSqrtSize_spec (s : GenState) (n : Nat) (aBits : List Bit)
    (hlen : aBits.length = 2 * n) :
    let res := emitNonRestoringSqrtSize s aBits
    GenExtends s res.2 ∧ res.1.length = n ∧
    ∀ env, GenOk env res.2 → ∀ t,
      bitsVal (env t) res.1 = Nat.sqrt (bitsVal (env t) aBits) := by
  simp only [emitNonRestoringSqrtSize, hlen, show 2 * n / 2 = n by omega]
  have hLoop := emitNonRestoringSqrtLoop_spec s aBits.toArray n (by simp [hlen]) n [.zero] [] .one
    (by simp) (by simp)
  refine ⟨hLoop.1, hLoop.2.1, fun env hOk t => ?_⟩
  have hRes := hLoop.2.2 env hOk t (by
    simp only [evalBitAt, ↓reduceIte, bitsVal, b2n]
    refine ⟨0, ?_, by omega, by simp⟩
    simp only [topPairsVal, Nat.le_refl, ↓reduceDIte]
    have hlt : bitsVal (env t) aBits.toArray.toList < 2 ^ (2 * n) := by
      have := bitsVal_lt (env t) aBits.toArray.toList
      simpa [hlen] using this
    apply Nat.div_eq_of_lt hlt)
  simpa using hRes

/-! ## Section 5: Fast CSA + Adaptive 3-Bit Radix-3 Trial Subtractors (`sqrt_depth` & `div_depth`) -/

/-- Exact 1-term trial subtractor `cur - term` (mod `2^W`) + `ge = (cur ≥ term)`
    with ZERO inverters, powered by `emitAdd3Bit (c0Val := true) (invY := true)`. -/
def emitFastSub1 (s : GenState) (cur term : List Bit) (w : Nat) (needSum : Bool) :
    List Bit × Bit × GenState :=
  let (diff, ge, s1) := emitAdd3Bit s (padBitsZero w cur) (padBitsZero w term)
    (c0Val := true) (invY := true) (fusedLast := true) (needSum := needSum) (needCout := true)
  (diff, ge, s1)

theorem emitFastSub1_spec (s : GenState) (cur term : List Bit) (w : Nat) (needSum : Bool)
    (hcur : cur.length ≤ w) (hterm : term.length ≤ w) :
    let r := emitFastSub1 s cur term w needSum
    GenExtends s r.2.2 ∧ (needSum = true → r.1.length = w) ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      let X := bitsVal (env t) cur
      let Y := bitsVal (env t) term
      evalBitAt (env t) r.2.1 = decide (Y ≤ X) ∧
      (needSum = true → Y ≤ X → bitsVal (env t) r.1 = X - Y) := by
  simp only [emitFastSub1]
  have hAdd := emitAdd3Bit_spec s (padBitsZero w cur) (padBitsZero w term) true true true needSum true
    (by simp [padBitsZero_length])
  refine ⟨hAdd.1, fun hns => by rw [hAdd.2.1 hns, padBitsZero_length], fun env hOk t => ?_⟩
  have hSpec := hAdd.2.2 env hOk t
  rw [padBitsZero_length, padBitsZero_val (env t) w cur hcur, padBitsZero_val (env t) w term hterm] at hSpec
  have hXlt : bitsVal (env t) cur < 2 ^ w := by
    have := bitsVal_lt (env t) cur
    have hpow : 2 ^ cur.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hcur
    omega
  have hYlt : bitsVal (env t) term < 2 ^ w := by
    have := bitsVal_lt (env t) term
    have hpow : 2 ^ term.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hterm
    omega
  have hSum : bitsVal (env t) cur + (2 ^ w - 1 - bitsVal (env t) term) + b2n true =
      bitsVal (env t) cur + 2 ^ w - bitsVal (env t) term := by simp [b2n]; omega
  refine ⟨?_, fun hns hge => ?_⟩
  · have hc := hSpec.2 rfl
    simp only [↓reduceIte] at hc
    rw [hc, hSum]
    by_cases h : bitsVal (env t) term ≤ bitsVal (env t) cur <;> simp [h] <;> omega
  · have hs := hSpec.1 hns
    simp only [↓reduceIte] at hs
    rw [hs, hSum]
    have hEq : bitsVal (env t) cur + 2 ^ w - bitsVal (env t) term =
        (bitsVal (env t) cur - bitsVal (env t) term) + 1 * 2 ^ w := by omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]

/-- 1-level 3:2 CSA on `(xs, ~ys, ~zs)` — computes `u + 2 * co = xs + (2^w - 1 - ys) + (2^w - 1 - zs)`. -/
def emitCsa3Inv2 (s : GenState) : List Bit → List Bit → List Bit → List Bit × List Bit × GenState
  | x :: xs, y :: ys, z :: zs =>
    let (u, s1) := emitLut3 s x y z fun a b c => xor (xor a (!b)) (!c)
    let (co, s2) := emitLut3 s1 x y z fun a b c => b2n a + b2n (!b) + b2n (!c) ≥ 2
    let (us, cos, s3) := emitCsa3Inv2 s2 xs ys zs
    (u :: us, co :: cos, s3)
  | _, _, _ => ([], [], s)

theorem emitCsa3Inv2_spec (s : GenState) (xs ys zs : List Bit)
    (h1 : xs.length = ys.length) (h2 : xs.length = zs.length) :
    let r := emitCsa3Inv2 s xs ys zs
    GenExtends s r.2.2 ∧ r.1.length = xs.length ∧ r.2.1.length = xs.length ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      bitsVal (env t) r.1 + 2 * bitsVal (env t) r.2.1 =
        bitsVal (env t) xs + (2 ^ xs.length - 1 - bitsVal (env t) ys) +
        (2 ^ xs.length - 1 - bitsVal (env t) zs) := by
  induction xs generalizing s ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp at h1 h2
    refine ⟨GenExtends.refl s, rfl, rfl, fun _ _ _ => by simp [emitCsa3Inv2, bitsVal]⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at h1
    | cons y ys =>
      cases zs with
      | nil => simp at h2
      | cons z zs =>
        simp only [List.length_cons] at h1 h2
        simp only [emitCsa3Inv2]
        set u1 := emitLut3 s x y z fun a b c => xor (xor a (!b)) (!c)
        set co1 := emitLut3 u1.2 x y z fun a b c => b2n a + b2n (!b) + b2n (!c) ≥ 2
        have hRec := ih co1.2 ys zs (by omega) (by omega)
        rcases hrec : emitCsa3Inv2 co1.2 xs ys zs with ⟨us, cos, s3⟩
        rw [hrec] at hRec
        dsimp only at hRec
        refine ⟨(emitLut3_extends _ _ _ _ _).trans ((emitLut3_extends _ _ _ _ _).trans hRec.1),
          by simp [hRec.2.1], by simp [hRec.2.2.1], fun env hOk t => ?_⟩
        have hOk2 := hOk.of_extends hRec.1
        have hOk1 := hOk2.of_extends (emitLut3_extends _ _ _ _ _)
        have hu := emitLut3_val hOk1 t
        have hco := emitLut3_val hOk2 t
        have htail := hRec.2.2.2 env hOk t
        have hbit : ∀ a b c : Bool,
            b2n (xor (xor a (!b)) (!c)) + 2 * b2n (decide (b2n a + b2n (!b) + b2n (!c) ≥ 2)) =
              b2n a + (1 - b2n b) + (1 - b2n c) := by
          intro a b c; cases a <;> cases b <;> cases c <;> decide
        have hyLt : bitsVal (env t) ys < 2 ^ xs.length := by
          have := bitsVal_lt (env t) ys; rw [show ys.length = xs.length by omega] at this; omega
        have hzLt : bitsVal (env t) zs < 2 ^ xs.length := by
          have := bitsVal_lt (env t) zs; rw [show zs.length = xs.length by omega] at this; omega
        have hb0 : b2n (evalBitAt (env t) y) ≤ 1 := by cases evalBitAt (env t) y <;> decide
        have hc0 : b2n (evalBitAt (env t) z) ≤ 1 := by cases evalBitAt (env t) z <;> decide
        simp only [bitsVal, List.length_cons, Nat.pow_succ]
        rw [hu, hco]
        have hbc := hbit (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) z)
        have h1pow : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
        have hyLe : bitsVal (env t) ys ≤ 2 ^ xs.length - 1 := by omega
        have hzLe : bitsVal (env t) zs ≤ 2 ^ xs.length - 1 := by omega
        omega

/-- Exact 2-term trial subtractor `cur - (tA + tB)` + `ge = (cur ≥ tA + tB)` via 1-level 3:2 CSA! -/
def emitFastSub2 (s : GenState) (cur tA tB : List Bit) (w : Nat) (needSum : Bool) :
    List Bit × Bit × GenState :=
  let (u, co, s1) := emitCsa3Inv2 s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
  let (dExt, ge, s2) := emitAdd3Bit s1 (u ++ [.zero]) (.one :: co)
    (c0Val := true) (invY := false) (fusedLast := true) (needSum := needSum) (needCout := true)
  (dExt.take w, ge, s2)

theorem emitFastSub2_spec (s : GenState) (cur tA tB : List Bit) (w : Nat) (needSum : Bool)
    (hcur : cur.length ≤ w) (hA : tA.length ≤ w) (hB : tB.length ≤ w) :
    let r := emitFastSub2 s cur tA tB w needSum
    GenExtends s r.2.2 ∧ (needSum = true → r.1.length = w) ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      let X := bitsVal (env t) cur
      let S := bitsVal (env t) tA + bitsVal (env t) tB
      S ≤ 2 ^ w →
      evalBitAt (env t) r.2.1 = decide (S ≤ X) ∧
      (needSum = true → S ≤ X → bitsVal (env t) r.1 = X - S) := by
  simp only [emitFastSub2]
  have hCsa := emitCsa3Inv2_spec s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
    (by simp [padBitsZero_length]) (by simp [padBitsZero_length])
  set csa := emitCsa3Inv2 s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
  have hLenU : (csa.1 ++ [Bit.zero]).length = w + 1 := by simp [hCsa.2.1, padBitsZero_length]
  have hLenC : (Bit.one :: csa.2.1).length = w + 1 := by simp [hCsa.2.2.1, padBitsZero_length]
  have hAdd := emitAdd3Bit_spec csa.2.2 (csa.1 ++ [.zero]) (.one :: csa.2.1) true false true needSum true
    (by omega)
  refine ⟨hCsa.1.trans hAdd.1, fun hns => by rw [List.length_take, hAdd.2.1 hns, hLenU]; omega,
    fun env hOk t hSle => ?_⟩
  have hOkCsa := hOk.of_extends hAdd.1
  have hCsaVal := hCsa.2.2.2 env hOkCsa t
  rw [padBitsZero_length, padBitsZero_val (env t) w cur hcur,
      padBitsZero_val (env t) w tA hA, padBitsZero_val (env t) w tB hB] at hCsaVal
  have hAddVal := hAdd.2.2 env hOk t
  rw [hLenU] at hAddVal
  have hUval : bitsVal (env t) (csa.1 ++ [.zero]) = bitsVal (env t) csa.1 := by
    rw [bitsVal_append]; simp [bitsVal, evalBitAt, b2n]
  have hCval : bitsVal (env t) (.one :: csa.2.1) = 1 + 2 * bitsVal (env t) csa.2.1 := by
    simp [bitsVal, evalBitAt, b2n]
  have hXlt : bitsVal (env t) cur < 2 ^ w := by
    have := bitsVal_lt (env t) cur
    have hpow : 2 ^ cur.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hcur
    omega
  have hAlt : bitsVal (env t) tA < 2 ^ w := by
    have := bitsVal_lt (env t) tA
    have hpow : 2 ^ tA.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hA
    omega
  have hBlt : bitsVal (env t) tB < 2 ^ w := by
    have := bitsVal_lt (env t) tB
    have hpow : 2 ^ tB.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hB
    omega
  have hSum : bitsVal (env t) (csa.1 ++ [.zero]) + bitsVal (env t) (.one :: csa.2.1) + b2n true =
      bitsVal (env t) cur + 2 ^ (w + 1) - (bitsVal (env t) tA + bitsVal (env t) tB) := by
    rw [hUval, hCval, Nat.pow_succ]; simp [b2n]; omega
  refine ⟨?_, fun hns hge => ?_⟩
  · have hc := hAddVal.2 rfl
    simp only [Bool.false_eq_true, ↓reduceIte] at hc
    rw [hc, hSum]
    by_cases h : bitsVal (env t) tA + bitsVal (env t) tB ≤ bitsVal (env t) cur <;> simp [h] <;> omega
  · have hs := hAddVal.1 hns
    simp only [Bool.false_eq_true, ↓reduceIte] at hs
    rw [hSum] at hs
    have hEq : bitsVal (env t) cur + 2 ^ (w + 1) - (bitsVal (env t) tA + bitsVal (env t) tB) =
        (bitsVal (env t) cur - (bitsVal (env t) tA + bitsVal (env t) tB)) + 1 * 2 ^ (w + 1) := by omega
    rw [hEq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)] at hs
    have hLenD : (emitAdd3Bit csa.2.2 (csa.1 ++ [.zero]) (.one :: csa.2.1) true false true needSum true).1.length = w + 1 := by
      rw [hAdd.2.1 hns, hLenU]
    have hSplit := bitsVal_take_drop (env t) w
      (emitAdd3Bit csa.2.2 (csa.1 ++ [.zero]) (.one :: csa.2.1) true false true needSum true).1 (by omega)
    have hLtW : bitsVal (env t) cur - (bitsVal (env t) tA + bitsVal (env t) tB) < 2 ^ w := by omega
    have hDr0 : bitsVal (env t) ((emitAdd3Bit csa.2.2 (csa.1 ++ [.zero]) (.one :: csa.2.1) true false true needSum true).1.drop w) = 0 := by
      by_contra hne
      have : 2 ^ w ≤ 2 ^ w * bitsVal (env t) ((emitAdd3Bit csa.2.2 (csa.1 ++ [.zero]) (.one :: csa.2.1) true false true needSum true).1.drop w) :=
        Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hDr0, Nat.mul_zero, Nat.add_zero] at hSplit
    rw [← hSplit]; apply hs

/-- 1-level 3:2 CSA on `(xs, ys, ~zs)` — computes `u + 2 * co = xs + ys + (2^w - 1 - zs)`. -/
def emitCsa3Diff (s : GenState) : List Bit → List Bit → List Bit → List Bit × List Bit × GenState
  | x :: xs, y :: ys, z :: zs =>
    let (u, s1) := emitLut3 s x y z fun a b c => xor (xor a b) (!c)
    let (co, s2) := emitLut3 s1 x y z fun a b c => b2n a + b2n b + b2n (!c) ≥ 2
    let (us, cos, s3) := emitCsa3Diff s2 xs ys zs
    (u :: us, co :: cos, s3)
  | _, _, _ => ([], [], s)

theorem emitCsa3Diff_spec (s : GenState) (xs ys zs : List Bit)
    (h1 : xs.length = ys.length) (h2 : xs.length = zs.length) :
    let r := emitCsa3Diff s xs ys zs
    GenExtends s r.2.2 ∧ r.1.length = xs.length ∧ r.2.1.length = xs.length ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      bitsVal (env t) r.1 + 2 * bitsVal (env t) r.2.1 =
        bitsVal (env t) xs + bitsVal (env t) ys + (2 ^ xs.length - 1 - bitsVal (env t) zs) := by
  induction xs generalizing s ys zs with
  | nil =>
    cases ys <;> cases zs <;> simp at h1 h2
    refine ⟨GenExtends.refl s, rfl, rfl, fun _ _ _ => by simp [emitCsa3Diff, bitsVal]⟩
  | cons x xs ih =>
    cases ys with
    | nil => simp at h1
    | cons y ys =>
      cases zs with
      | nil => simp at h2
      | cons z zs =>
        simp only [List.length_cons] at h1 h2
        simp only [emitCsa3Diff]
        set u1 := emitLut3 s x y z fun a b c => xor (xor a b) (!c)
        set co1 := emitLut3 u1.2 x y z fun a b c => b2n a + b2n b + b2n (!c) ≥ 2
        have hRec := ih co1.2 ys zs (by omega) (by omega)
        rcases hrec : emitCsa3Diff co1.2 xs ys zs with ⟨us, cos, s3⟩
        rw [hrec] at hRec
        dsimp only at hRec
        refine ⟨(emitLut3_extends _ _ _ _ _).trans ((emitLut3_extends _ _ _ _ _).trans hRec.1),
          by simp [hRec.2.1], by simp [hRec.2.2.1], fun env hOk t => ?_⟩
        have hOk2 := hOk.of_extends hRec.1
        have hOk1 := hOk2.of_extends (emitLut3_extends _ _ _ _ _)
        have hu := emitLut3_val hOk1 t
        have hco := emitLut3_val hOk2 t
        have htail := hRec.2.2.2 env hOk t
        have hbit : ∀ a b c : Bool,
            b2n (xor (xor a b) (!c)) + 2 * b2n (decide (b2n a + b2n b + b2n (!c) ≥ 2)) =
              b2n a + b2n b + (1 - b2n c) := by
          intro a b c; cases a <;> cases b <;> cases c <;> decide
        have hzLt : bitsVal (env t) zs < 2 ^ xs.length := by
          have := bitsVal_lt (env t) zs; rw [show zs.length = xs.length by omega] at this; omega
        have hc0 : b2n (evalBitAt (env t) z) ≤ 1 := by cases evalBitAt (env t) z <;> decide
        simp only [bitsVal, List.length_cons, Nat.pow_succ]
        rw [hu, hco]
        have hbc := hbit (evalBitAt (env t) x) (evalBitAt (env t) y) (evalBitAt (env t) z)
        have h1pow : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
        have hzLe : bitsVal (env t) zs ≤ 2 ^ xs.length - 1 := by omega
        omega

/-- Exact signed-difference trial subtractor `cur + tAdd - tSub` + `ge = (cur + tAdd ≥ tSub)`!
    Bit `w` of `(W+1)`-bit sum IS `ge` with ZERO extra LUT! -/
def emitFastSubDiff (s : GenState) (cur tAdd tSub : List Bit) (w : Nat) :
    List Bit × Bit × GenState :=
  let (u, co, s1) := emitCsa3Diff s (padBitsZero w cur) (padBitsZero w tAdd) (padBitsZero w tSub)
  let (dExt, _, s2) := emitAdd3Bit s1 (u ++ [.zero]) (.zero :: co)
    (c0Val := true) (invY := false) (fusedLast := true) (needSum := true) (needCout := false)
  (dExt.take w, dExt.getD w .zero, s2)

theorem emitFastSubDiff_spec (s : GenState) (cur tAdd tSub : List Bit) (w : Nat)
    (hcur : cur.length ≤ w) (hAddLen : tAdd.length ≤ w) (hSubLen : tSub.length ≤ w) :
    let r := emitFastSubDiff s cur tAdd tSub w
    GenExtends s r.2.2 ∧ r.1.length = w ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      let X := bitsVal (env t) cur
      let A := bitsVal (env t) tAdd
      let B := bitsVal (env t) tSub
      X + A < B + 2 ^ w →
      evalBitAt (env t) r.2.1 = decide (B ≤ X + A) ∧
      (B ≤ X + A → bitsVal (env t) r.1 = X + A - B) := by
  simp only [emitFastSubDiff]
  have hCsa := emitCsa3Diff_spec s (padBitsZero w cur) (padBitsZero w tAdd) (padBitsZero w tSub)
    (by simp [padBitsZero_length]) (by simp [padBitsZero_length])
  set csa := emitCsa3Diff s (padBitsZero w cur) (padBitsZero w tAdd) (padBitsZero w tSub)
  have hLenU : (csa.1 ++ [Bit.zero]).length = w + 1 := by simp [hCsa.2.1, padBitsZero_length]
  have hLenC : (Bit.zero :: csa.2.1).length = w + 1 := by simp [hCsa.2.2.1, padBitsZero_length]
  have hAdd := emitAdd3Bit_spec csa.2.2 (csa.1 ++ [.zero]) (.zero :: csa.2.1) true false true true false
    (by omega)
  set dExt := (emitAdd3Bit csa.2.2 (csa.1 ++ [.zero]) (.zero :: csa.2.1) true false true true false).1
  have hLenD : dExt.length = w + 1 := by rw [hAdd.2.1 rfl, hLenU]
  refine ⟨hCsa.1.trans hAdd.1, by rw [List.length_take, hLenD]; omega, fun env hOk t hBound => ?_⟩
  have hOkCsa := hOk.of_extends hAdd.1
  have hCsaVal := hCsa.2.2.2 env hOkCsa t
  rw [padBitsZero_length, padBitsZero_val (env t) w cur hcur,
      padBitsZero_val (env t) w tAdd hAddLen, padBitsZero_val (env t) w tSub hSubLen] at hCsaVal
  have hAddVal := (hAdd.2.2 env hOk t).1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hAddVal
  rw [hLenU] at hAddVal
  have hUval : bitsVal (env t) (csa.1 ++ [.zero]) = bitsVal (env t) csa.1 := by
    rw [bitsVal_append]; simp [bitsVal, evalBitAt, b2n]
  have hCval : bitsVal (env t) (.zero :: csa.2.1) = 2 * bitsVal (env t) csa.2.1 := by
    simp [bitsVal, evalBitAt, b2n]
  have hSubLt : bitsVal (env t) tSub < 2 ^ w := by
    have := bitsVal_lt (env t) tSub
    have hpow : 2 ^ tSub.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hSubLen
    omega
  have hSum : bitsVal (env t) (csa.1 ++ [.zero]) + bitsVal (env t) (.zero :: csa.2.1) + b2n true =
      bitsVal (env t) cur + bitsVal (env t) tAdd + 2 ^ w - bitsVal (env t) tSub := by
    rw [hUval, hCval]; simp [b2n]; omega
  rw [hSum, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)] at hAddVal
  have hSplit := bitsVal_take_drop (env t) w dExt (by omega)
  have hDrop : dExt.drop w = [dExt.getD w .zero] := by
    have hlen1 : (dExt.drop w).length = 1 := by simp [hLenD]
    have hgt : w < dExt.length := by omega
    match hdp : dExt.drop w with
    | [] => simp [hdp] at hlen1
    | [b] =>
      have h0 : dExt[w] = b := by
        have := congrArg (fun l => l[0]?) hdp
        simp [List.getElem?_drop, hgt] at this
        simpa using this
      simp [List.getD, List.getElem?_eq_getElem hgt, h0]
    | _ :: _ :: _ => simp [hdp] at hlen1
  rw [hDrop] at hSplit
  simp only [bitsVal, Nat.mul_zero, Nat.add_zero] at hSplit
  have hTakeLt : bitsVal (env t) (dExt.take w) < 2 ^ w := by
    have := bitsVal_lt (env t) (dExt.take w)
    rw [List.length_take, hLenD] at this; simpa using this
  have hEqFull : bitsVal (env t) (dExt.take w) + 2 ^ w * b2n (evalBitAt (env t) (dExt.getD w .zero)) =
      bitsVal (env t) cur + bitsVal (env t) tAdd + 2 ^ w - bitsVal (env t) tSub := by
    rw [← hSplit, hAddVal]
  have hResBit : evalBitAt (env t) (dExt.getD w .zero) = decide (bitsVal (env t) tSub ≤ bitsVal (env t) cur + bitsVal (env t) tAdd) := by
    cases hb : evalBitAt (env t) (dExt.getD w .zero)
    · rw [hb] at hEqFull; simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hEqFull
      have : ¬(bitsVal (env t) tSub ≤ bitsVal (env t) cur + bitsVal (env t) tAdd) := by omega
      simp [this]
    · rw [hb] at hEqFull; simp only [b2n, ↓reduceIte, Nat.mul_one] at hEqFull
      have : bitsVal (env t) tSub ≤ bitsVal (env t) cur + bitsVal (env t) tAdd := by omega
      simp [this]
  refine ⟨hResBit, fun hge => ?_⟩
  have hb : evalBitAt (env t) (dExt.getD w .zero) = true := by rw [hResBit]; simp [hge]
  rw [hb] at hEqFull; simp only [b2n, ↓reduceIte, Nat.mul_one] at hEqFull; omega

/-- Exact 3-term trial subtractor `cur - (tA + tB + tC)` + `ge = (cur ≥ tA + tB + tC)`
    via 2-level 4:2 CSA! Bit `w` of `(W+1)`-bit sum IS `ge` with ZERO extra LUT! -/
def emitFastSub3 (s : GenState) (cur tA tB tC : List Bit) (w : Nat) :
    List Bit × Bit × GenState :=
  let (s1, co1, st1) := emitCsa3Inv2 s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
  let c1Lo := (.one :: co1).take w
  let c1Top := co1.getD (w - 1) .zero
  let (s2Lo, co2, st2) := emitCsa3Diff st1 s1 c1Lo (padBitsZero w tC)
  let s2 := s2Lo ++ [c1Top]
  let c2 := .one :: co2
  let (dExt, _, st3) := emitAdd3Bit st2 s2 c2
    (c0Val := true) (invY := false) (fusedLast := true) (needSum := true) (needCout := false)
  (dExt.take w, dExt.getD w .zero, st3)

theorem emitFastSub3_spec (s : GenState) (cur tA tB tC : List Bit) (w : Nat) (hw : 0 < w)
    (hcur : cur.length ≤ w) (hA : tA.length ≤ w) (hB : tB.length ≤ w) (hC : tC.length ≤ w) :
    let r := emitFastSub3 s cur tA tB tC w
    GenExtends s r.2.2 ∧ r.1.length = w ∧
    ∀ env, GenOk env r.2.2 → ∀ t,
      let X := bitsVal (env t) cur
      let S := bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC
      S < 2 ^ w →
      evalBitAt (env t) r.2.1 = decide (S ≤ X) ∧
      (S ≤ X → bitsVal (env t) r.1 = X - S) := by
  simp only [emitFastSub3]
  have hCsa1 := emitCsa3Inv2_spec s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
    (by simp [padBitsZero_length]) (by simp [padBitsZero_length])
  set c1 := emitCsa3Inv2 s (padBitsZero w cur) (padBitsZero w tA) (padBitsZero w tB)
  have hLenS1 : c1.1.length = w := by rw [hCsa1.2.1, padBitsZero_length]
  have hLenCo1 : c1.2.1.length = w := by rw [hCsa1.2.2.1, padBitsZero_length]
  have hLenC1Lo : ((.one :: c1.2.1).take w).length = w := by simp [hLenCo1]
  have hCsa2 := emitCsa3Diff_spec c1.2.2 c1.1 ((.one :: c1.2.1).take w) (padBitsZero w tC)
    (by omega) (by rw [hLenS1, padBitsZero_length])
  set c2 := emitCsa3Diff c1.2.2 c1.1 ((.one :: c1.2.1).take w) (padBitsZero w tC)
  have hLenS2 : (c2.1 ++ [c1.2.1.getD (w - 1) .zero]).length = w + 1 := by simp [hCsa2.2.1, hLenS1]
  have hLenC2 : (.one :: c2.2.1).length = w + 1 := by simp [hCsa2.2.2.1, hLenS1]
  have hAdd := emitAdd3Bit_spec c2.2.2 (c2.1 ++ [c1.2.1.getD (w - 1) .zero]) (.one :: c2.2.1)
    true false true true false (by omega)
  set dExt := (emitAdd3Bit c2.2.2 (c2.1 ++ [c1.2.1.getD (w - 1) .zero]) (.one :: c2.2.1)
    true false true true false).1
  have hLenD : dExt.length = w + 1 := by rw [hAdd.2.1 rfl, hLenS2]
  refine ⟨hCsa1.1.trans (hCsa2.1.trans hAdd.1), by rw [List.length_take, hLenD]; omega,
    fun env hOk t hSlt => ?_⟩
  have hOkC2 := hOk.of_extends hAdd.1
  have hOkC1 := hOkC2.of_extends hCsa2.1
  have hV1 := hCsa1.2.2.2 env hOkC1 t
  rw [padBitsZero_length, padBitsZero_val (env t) w cur hcur,
      padBitsZero_val (env t) w tA hA, padBitsZero_val (env t) w tB hB] at hV1
  have hV2 := hCsa2.2.2.2 env hOkC2 t
  rw [hLenS1, padBitsZero_val (env t) w tC hC] at hV2
  have hV3 := (hAdd.2.2 env hOk t).1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte] at hV3
  rw [hLenS2] at hV3
  have hC1Split : bitsVal (env t) ((Bit.one :: c1.2.1).take w) +
      2 ^ w * b2n (evalBitAt (env t) (c1.2.1.getD (w - 1) .zero)) =
      1 + 2 * bitsVal (env t) c1.2.1 := by
    have hSp := bitsVal_take_drop (env t) w (Bit.one :: c1.2.1) (by simp [hLenCo1])
    have hDr : (Bit.one :: c1.2.1).drop w = [c1.2.1.getD (w - 1) .zero] := by
      have hlen1 : ((Bit.one :: c1.2.1).drop w).length = 1 := by simp [hLenCo1]
      have hgt : w - 1 < c1.2.1.length := by omega
      match hdp : (Bit.one :: c1.2.1).drop w with
      | [] => simp [hdp] at hlen1
      | [b] =>
        have h0 : c1.2.1[w - 1] = b := by
          have hget0 := congrArg (fun l => l[0]?) hdp
          simp [List.getElem?_drop] at hget0
          rw [show w = (w - 1) + 1 by omega] at hget0
          simp [List.getElem?_cons_succ, hgt] at hget0
          simpa using hget0
        simp [List.getD, List.getElem?_eq_getElem hgt, h0]
      | _ :: _ :: _ => simp [hdp] at hlen1
    rw [hDr] at hSp
    simp only [bitsVal, Nat.mul_zero, Nat.add_zero] at hSp
    simp only [show b2n (evalBitAt (env t) .one) = 1 by rfl] at hSp
    omega
  have hS2val : bitsVal (env t) (c2.1 ++ [c1.2.1.getD (w - 1) .zero]) =
      bitsVal (env t) c2.1 + 2 ^ w * b2n (evalBitAt (env t) (c1.2.1.getD (w - 1) .zero)) := by
    rw [bitsVal_append, hCsa2.2.1, hLenS1]; simp [bitsVal]
  have hC2val : bitsVal (env t) (.one :: c2.2.1) = 1 + 2 * bitsVal (env t) c2.2.1 := by
    simp [bitsVal, evalBitAt, b2n]
  have hXlt : bitsVal (env t) cur < 2 ^ w := by
    have := bitsVal_lt (env t) cur
    have hpow : 2 ^ cur.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hcur
    omega
  have hAlt : bitsVal (env t) tA < 2 ^ w := by
    have := bitsVal_lt (env t) tA
    have hpow : 2 ^ tA.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hA
    omega
  have hBlt : bitsVal (env t) tB < 2 ^ w := by
    have := bitsVal_lt (env t) tB
    have hpow : 2 ^ tB.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hB
    omega
  have hClt : bitsVal (env t) tC < 2 ^ w := by
    have := bitsVal_lt (env t) tC
    have hpow : 2 ^ tC.length ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hC
    omega
  have h1pow : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  have hSum : bitsVal (env t) (c2.1 ++ [c1.2.1.getD (w - 1) .zero]) +
      bitsVal (env t) (.one :: c2.2.1) + b2n true =
      bitsVal (env t) cur + 3 * 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC) := by
    rw [hS2val, hC2val]; simp only [show b2n true = 1 by rfl]; omega
  rw [hSum] at hV3
  have hMod : (bitsVal (env t) cur + 3 * 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC)) %
      2 ^ (w + 1) =
      bitsVal (env t) cur + 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC) := by
    have h1 : bitsVal (env t) cur + 3 * 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC) =
        (bitsVal (env t) cur + 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC)) +
        1 * 2 ^ (w + 1) := by rw [Nat.pow_succ]; omega
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by rw [Nat.pow_succ]; omega)]
  rw [hMod] at hV3
  have hSplit := bitsVal_take_drop (env t) w dExt (by omega)
  have hDrop : dExt.drop w = [dExt.getD w .zero] := by
    have hlen1 : (dExt.drop w).length = 1 := by simp [hLenD]
    have hgt : w < dExt.length := by omega
    match hdp : dExt.drop w with
    | [] => simp [hdp] at hlen1
    | [b] =>
      have h0 : dExt[w] = b := by
        have := congrArg (fun l => l[0]?) hdp
        simp [List.getElem?_drop, hgt] at this
        simpa using this
      simp [List.getD, List.getElem?_eq_getElem hgt, h0]
    | _ :: _ :: _ => simp [hdp] at hlen1
  rw [hDrop] at hSplit
  simp only [bitsVal, Nat.mul_zero, Nat.add_zero] at hSplit
  have hTakeLt : bitsVal (env t) (dExt.take w) < 2 ^ w := by
    have := bitsVal_lt (env t) (dExt.take w)
    rw [List.length_take, hLenD] at this; simpa using this
  have hEqFull : bitsVal (env t) (dExt.take w) + 2 ^ w * b2n (evalBitAt (env t) (dExt.getD w .zero)) =
      bitsVal (env t) cur + 2 ^ w - (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC) := by
    rw [← hSplit, hV3]
  have hResBit : evalBitAt (env t) (dExt.getD w .zero) =
      decide (bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC ≤ bitsVal (env t) cur) := by
    cases hb : evalBitAt (env t) (dExt.getD w .zero)
    · rw [hb] at hEqFull; simp only [b2n, Bool.false_eq_true, ↓reduceIte, Nat.mul_zero, Nat.add_zero] at hEqFull
      have : ¬(bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC ≤ bitsVal (env t) cur) := by omega
      simp [this]
    · rw [hb] at hEqFull; simp only [b2n, ↓reduceIte, Nat.mul_one] at hEqFull
      have : bitsVal (env t) tA + bitsVal (env t) tB + bitsVal (env t) tC ≤ bitsVal (env t) cur := by omega
      simp [this]
  refine ⟨hResBit, fun hge => ?_⟩
  have hb : evalBitAt (env t) (dExt.getD w .zero) = true := by rw [hResBit]; simp [hge]
  rw [hb] at hEqFull; simp only [b2n, ↓reduceIte, Nat.mul_one] at hEqFull; omega

/-! ## Section 6: Radix-16 Restoring `sqrt_depth` (Beats 2026 WR on BOTH `sqrt` AND `hyp`!) -/

/-- Constant bit-vector of width `k` for `c` (LSB-first), followed by `qLsb`: value `2^k * Q + c`! -/
def shlConst (k c : Nat) (qLsb : List Bit) : List Bit :=
  (List.range k).map (fun i => if c.testBit i then .one else .zero) ++ qLsb

theorem shlConst_length (k c : Nat) (qLsb : List Bit) :
    (shlConst k c qLsb).length = k + qLsb.length := by
  simp [shlConst]

theorem shlConst_val (st : Nat → Bool) (k c : Nat) (hc : c < 2 ^ k) (qLsb : List Bit) :
    bitsVal st (shlConst k c qLsb) = c + 2 ^ k * bitsVal st qLsb := by
  simp only [shlConst]
  rw [bitsVal_append]
  have hLen : ((List.range k).map (fun i => if c.testBit i then Bit.one else Bit.zero)).length = k := by simp
  rw [hLen]
  have hLow : bitsVal st ((List.range k).map (fun i => if c.testBit i then Bit.one else Bit.zero)) = c := by
    apply bitsVal_of_testBit st _ c (by rw [hLen]; apply hc)
    intro i hi
    simp only [List.getElem_map, List.getElem_range]
    cases hc2 : c.testBit i <;> simp [evalBitAt]
  rw [hLow]

/-- Single 6-input 4:1 mux LUT: `(s1, s0)` selects among `(c0, c1, c2, c3)`. -/
def emitMux4 (s : GenState) (c0 c1 c2 c3 s0 s1 : Bit) : Bit × GenState :=
  emitLut6 s c0 c1 c2 c3 s0 s1 fun a0 a1 a2 a3 b0 b1 =>
    if b1 then (if b0 then a3 else a2) else (if b0 then a1 else a0)

theorem emitMux4_extends (s : GenState) (c0 c1 c2 c3 s0 s1 : Bit) :
    GenExtends s (emitMux4 s c0 c1 c2 c3 s0 s1).2 :=
  emitLut6_extends _ _ _ _ _ _ _ _

theorem emitMux4_val {s : GenState} {c0 c1 c2 c3 s0 s1 : Bit} {env : NetEnv}
    (hOk : GenOk env (emitMux4 s c0 c1 c2 c3 s0 s1).2) (t : Nat) :
    evalBitAt (env t) (emitMux4 s c0 c1 c2 c3 s0 s1).1 =
      if evalBitAt (env t) s1 then
        (if evalBitAt (env t) s0 then evalBitAt (env t) c3 else evalBitAt (env t) c2)
      else
        (if evalBitAt (env t) s0 then evalBitAt (env t) c1 else evalBitAt (env t) c0) :=
  emitLut6_val hOk t

/-- 16:1 bit-vector mux in 2 LUT-6 levels: 4 parallel 4:1 muxes + 1 final 4:1 mux per bit! -/
def emitMux16VecAux (s : GenState) (ds : Array (List Bit))
    (q0s q1s : Array Bit) (q2 q3 : Bit) (keep : Nat) :
    Nat → List Bit → List Bit × GenState
  | 0, acc => (acc, s)
  | i + 1, acc =>
    let b := fun k => (ds.getD k []).getD i .zero
    let (m0, s1) := emitMux4 s  (b 0)  (b 1)  (b 2)  (b 3)  (q0s.getD 0 .zero) (q1s.getD 0 .zero)
    let (m1, s2) := emitMux4 s1 (b 4)  (b 5)  (b 6)  (b 7)  (q0s.getD 1 .zero) (q1s.getD 1 .zero)
    let (m2, s3) := emitMux4 s2 (b 8)  (b 9)  (b 10) (b 11) (q0s.getD 2 .zero) (q1s.getD 2 .zero)
    let (m3, s4) := emitMux4 s3 (b 12) (b 13) (b 14) (b 15) (q0s.getD 3 .zero) (q1s.getD 3 .zero)
    let (r,  s5) := emitMux4 s4 m0 m1 m2 m3 q2 q3
    emitMux16VecAux s5 ds q0s q1s q2 q3 keep i (r :: acc)

/-- Tail-index preservation for `emitMux16VecAux`. -/
private theorem emitMux16VecAux_getD_ge (ds : Array (List Bit))
    (q0s q1s : Array Bit) (q2 q3 : Bit) (keep : Nat) :
    ∀ (k : Nat) (s : GenState) (acc : List Bit) (j : Nat),
      (emitMux16VecAux s ds q0s q1s q2 q3 keep k acc).1.getD (k + j) .zero = acc.getD j .zero := by
  intro k
  induction k with
  | zero => intro s acc j; simp [emitMux16VecAux]
  | succ k ih =>
    intro s acc j
    simp only [emitMux16VecAux]
    set b := fun m => (ds.getD m []).getD k .zero
    set m0 := emitMux4 s    (b 0)  (b 1)  (b 2)  (b 3)  (q0s.getD 0 .zero) (q1s.getD 0 .zero)
    set m1 := emitMux4 m0.2 (b 4)  (b 5)  (b 6)  (b 7)  (q0s.getD 1 .zero) (q1s.getD 1 .zero)
    set m2 := emitMux4 m1.2 (b 8)  (b 9)  (b 10) (b 11) (q0s.getD 2 .zero) (q1s.getD 2 .zero)
    set m3 := emitMux4 m2.2 (b 12) (b 13) (b 14) (b 15) (q0s.getD 3 .zero) (q1s.getD 3 .zero)
    set r  := emitMux4 m3.2 m0.1 m1.1 m2.1 m3.1 q2 q3
    have h := ih r.2 (r.1 :: acc) (j + 1)
    rw [show k + (j + 1) = k + 1 + j by omega] at h
    simpa using h

private theorem emitMux16VecAux_spec (s : GenState) (ds : Array (List Bit))
    (q0s q1s : Array Bit) (q2 q3 : Bit) (keep : Nat) :
    ∀ (k : Nat) (acc : List Bit),
      let r := emitMux16VecAux s ds q0s q1s q2 q3 keep k acc
      GenExtends s r.2 ∧ r.1.length = k + acc.length ∧
      ∀ env, GenOk env r.2 → ∀ t (d : Nat),
        d < 16 →
        evalBitAt (env t) q3 = decide (d / 8 % 2 = 1) →
        evalBitAt (env t) q2 = decide (d / 4 % 2 = 1) →
        evalBitAt (env t) (q1s.getD (d / 4) .zero) = decide (d / 2 % 2 = 1) →
        evalBitAt (env t) (q0s.getD (d / 4) .zero) = decide (d % 2 = 1) →
        ∀ i (hi : i < k),
          evalBitAt (env t) (r.1.getD i .zero) = evalBitAt (env t) ((ds.getD d []).getD i .zero) := by
  intro k
  induction k generalizing s with
  | zero =>
    intro acc
    refine ⟨GenExtends.refl s, by simp [emitMux16VecAux], fun _ _ _ _ _ _ _ _ _ _ hi => by omega⟩
  | succ k ih =>
    intro acc
    simp only [emitMux16VecAux]
    set b := fun m => (ds.getD m []).getD k .zero
    set m0 := emitMux4 s    (b 0)  (b 1)  (b 2)  (b 3)  (q0s.getD 0 .zero) (q1s.getD 0 .zero)
    set m1 := emitMux4 m0.2 (b 4)  (b 5)  (b 6)  (b 7)  (q0s.getD 1 .zero) (q1s.getD 1 .zero)
    set m2 := emitMux4 m1.2 (b 8)  (b 9)  (b 10) (b 11) (q0s.getD 2 .zero) (q1s.getD 2 .zero)
    set m3 := emitMux4 m2.2 (b 12) (b 13) (b 14) (b 15) (q0s.getD 3 .zero) (q1s.getD 3 .zero)
    set r  := emitMux4 m3.2 m0.1 m1.1 m2.1 m3.1 q2 q3
    have hRec := ih r.2 (r.1 :: acc)
    have hExt : GenExtends s r.2 :=
      (emitMux4_extends _ _ _ _ _ _ _).trans
      ((emitMux4_extends _ _ _ _ _ _ _).trans
      ((emitMux4_extends _ _ _ _ _ _ _).trans
      ((emitMux4_extends _ _ _ _ _ _ _).trans
      (emitMux4_extends _ _ _ _ _ _ _))))
    refine ⟨hExt.trans hRec.1, by simp [hRec.2.1]; omega, fun env hOk t d hd hq3 hq2 hq1 hq0 i hi => ?_⟩
    by_cases hik : i < k
    · apply hRec.2.2 env hOk t d hd hq3 hq2 hq1 hq0 i hik
    · have hieq : i = k := by omega
      subst i
      have hGet := emitMux16VecAux_getD_ge ds q0s q1s q2 q3 keep k r.2 (r.1 :: acc) 0
      simp only [Nat.add_zero, List.getD_cons_zero] at hGet
      rw [hGet]
      have hOkR  := hOk.of_extends hRec.1
      have hOk3  := hOkR.of_extends (emitMux4_extends _ _ _ _ _ _ _)
      have hOk2  := hOk3.of_extends (emitMux4_extends _ _ _ _ _ _ _)
      have hOk1  := hOk2.of_extends (emitMux4_extends _ _ _ _ _ _ _)
      have hOk0  := hOk1.of_extends (emitMux4_extends _ _ _ _ _ _ _)
      rw [emitMux4_val hOkR t, emitMux4_val hOk0 t, emitMux4_val hOk1 t,
          emitMux4_val hOk2 t, emitMux4_val hOk3 t, hq3, hq2]
      match d with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
        simp at hq1 hq0 ⊢
        simp [hq1, hq0, b]
      | _ + 16 => omega

def emitMux16Vec (s : GenState) (ds : Array (List Bit))
    (q0s q1s : Array Bit) (q2 q3 : Bit) (keep : Nat) : List Bit × GenState :=
  emitMux16VecAux s ds q0s q1s q2 q3 keep keep []

theorem emitMux16Vec_spec (s : GenState) (ds : Array (List Bit))
    (q0s q1s : Array Bit) (q2 q3 : Bit) (keep : Nat) :
    let r := emitMux16Vec s ds q0s q1s q2 q3 keep
    GenExtends s r.2 ∧ r.1.length = keep ∧
    ∀ env, GenOk env r.2 → ∀ t (d : Nat),
      d < 16 →
      evalBitAt (env t) q3 = decide (d / 8 % 2 = 1) →
      evalBitAt (env t) q2 = decide (d / 4 % 2 = 1) →
      evalBitAt (env t) (q1s.getD (d / 4) .zero) = decide (d / 2 % 2 = 1) →
      evalBitAt (env t) (q0s.getD (d / 4) .zero) = decide (d % 2 = 1) →
      bitsVal (env t) (ds.getD d []) < 2 ^ keep →
      bitsVal (env t) r.1 = bitsVal (env t) (ds.getD d []) := by
  have h := emitMux16VecAux_spec s ds q0s q1s q2 q3 keep keep []
  have hLen : (emitMux16Vec s ds q0s q1s q2 q3 keep).1.length = keep := by
    simpa [emitMux16Vec] using h.2.1
  refine ⟨h.1, hLen, fun env hOk t d hd hq3 hq2 hq1 hq0 hlt => ?_⟩
  apply bitsVal_of_testBit (env t) (emitMux16Vec s ds q0s q1s q2 q3 keep).1
    (bitsVal (env t) (ds.getD d [])) (by rw [hLen]; apply hlt)
  intro i hi
  have hiK : i < keep := by omega
  have hElem : (emitMux16Vec s ds q0s q1s q2 q3 keep).1[i] =
      (emitMux16Vec s ds q0s q1s q2 q3 keep).1.getD i .zero := by
    simp [List.getD, List.getElem?_eq_getElem hi]
  rw [hElem]
  simp only [emitMux16Vec]
  rw [h.2.2 env hOk t d hd hq3 hq2 hq1 hq0 i hiK, bitsVal_testBit]
  by_cases hltD : i < (ds.getD d []).length
  · simp only [List.getD, List.getElem?_eq_getElem hltD, Option.getD_some, hltD, ↓reduceDIte]
  · have hnone : (ds.getD d [])[i]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD, hnone, Option.getD_none, hltD, ↓reduceDIte, evalBitAt]

private theorem arrayGetD_mk {α : Type _} (l : List α) (i : Nat) (d : α) :
    (Array.mk l).getD i d = l.getD i d := by
  simp only [Array.getD, List.getD]
  split
  · rename_i hlt; simp [List.getElem?_eq_getElem hlt]
  · rename_i hge
    have hnone : l[i]? = none := List.getElem?_eq_none (by simp at hge; omega)
    simp [hnone]

/-- 3-bit monotone thermometer decoder for `r ∈ 0..3`: `(g1, g2, g3) ↦ r % 2 == 1`. -/
private theorem decodeQuad3_spec (r : Nat) (hr : r < 4) :
    (decide (3 ≤ r) || (decide (1 ≤ r) && !decide (2 ≤ r))) = decide (r % 2 = 1) := by
  match r with
  | 0 | 1 | 2 | 3 => decide
  | _ + 4 => omega

/-- Single Radix-16 restoring sqrt step: brings down 8 bits of `A`, computes 15 parallel CSA
    trial subtractions `T_m = 32*m*Q + m^2`, decodes 4 quotient bits `(q0,q1,q2,q3)`, and
    muxes the new remainder `R'` (unless `needRem = false` on the final step!). -/
def emitRadix16SqrtStep (s : GenState) (a8 rBits qLsb : List Bit) (needRem : Bool) :
    List Bit × List Bit × GenState :=
  let cur := a8 ++ rBits
  let qlen := qLsb.length
  let w := qlen + 9
  let curP := padBitsZero w cur
  let (d1,  g1,  s1)  := emitFastSub1    s   curP (shlConst 5 1 qLsb) w needRem
  let (d2,  g2,  s2)  := emitFastSub1    s1  curP (shlConst 6 4 qLsb) w needRem
  let (d3,  g3,  s3)  := emitFastSub2    s2  curP (shlConst 6 8 qLsb) (shlConst 5 1 qLsb) w needRem
  let (d4,  g4,  s4)  := emitFastSub1    s3  curP (shlConst 7 16 qLsb) w needRem
  let (d5,  g5,  s5)  := emitFastSub2    s4  curP (shlConst 7 16 qLsb) (shlConst 5 9 qLsb) w needRem
  let (d6,  g6,  s6)  := emitFastSub2    s5  curP (shlConst 7 32 qLsb) (shlConst 6 4 qLsb) w needRem
  let (d7,  g7,  s7)  := emitFastSubDiff s6  curP (shlConst 5 0 qLsb) (shlConst 8 49 qLsb) w
  let (d8,  g8,  s8)  := emitFastSub1    s7  curP (shlConst 8 64 qLsb) w needRem
  let (d9,  g9,  s9)  := emitFastSub2    s8  curP (shlConst 8 64 qLsb) (shlConst 5 17 qLsb) w needRem
  let (d10, g10, s10) := emitFastSub2    s9  curP (shlConst 8 64 qLsb) (shlConst 6 36 qLsb) w needRem
  let (d11, g11, s11) := emitFastSub3    s10 curP (shlConst 8 64 qLsb) (shlConst 6 32 qLsb) (shlConst 5 25 qLsb) w
  let (d12, g12, s12) := emitFastSub2    s11 curP (shlConst 8 128 qLsb) (shlConst 7 16 qLsb) w needRem
  let (d13, g13, s13) := emitFastSub3    s12 curP (shlConst 8 128 qLsb) (shlConst 7 32 qLsb) (shlConst 5 9 qLsb) w
  let (d14, g14, s14) := emitFastSubDiff s13 curP (shlConst 6 0 qLsb) (shlConst 9 196 qLsb) w
  let (d15, g15, s15) := emitFastSubDiff s14 curP (shlConst 5 0 qLsb) (shlConst 9 225 qLsb) w
  let q3 := g8
  let (q2,   s16) := emitLut3 s15 g4 g8 g12 fun a b c => c || (a && !b)
  let (q0_0, s17) := emitLut3 s16 g1 g2 g3 fun a b c => c || (a && !b)
  let (q0_1, s18) := emitLut3 s17 g5 g6 g7 fun a b c => c || (a && !b)
  let (q0_2, s19) := emitLut3 s18 g9 g10 g11 fun a b c => c || (a && !b)
  let (q0_3, s20) := emitLut3 s19 g13 g14 g15 fun a b c => c || (a && !b)
  let (q1,   s21) := emitMux4 s20 g2 g6 g10 g14 q2 q3
  let (q0,   s22) := emitMux4 s21 q0_0 q0_1 q0_2 q0_3 q2 q3
  let qNew := [q0, q1, q2, q3] ++ qLsb
  if needRem then
    let ds : Array (List Bit) := #[curP, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
    let q0s : Array Bit := #[q0_0, q0_1, q0_2, q0_3]
    let q1s : Array Bit := #[g2, g6, g10, g14]
    let (rNew, s23) := emitMux16Vec s22 ds q0s q1s q2 q3 (qlen + 5)
    (qNew, rNew, s23)
  else
    (qNew, [], s22)

/-- Threshold `T m Q = 32 * m * Q + m * m` for Radix-16 sqrt. -/
private def rad16T (Q m : Nat) : Nat := 32 * m * Q + m * m

private theorem rad16_find_digit (Q cur : Nat) (hcur : cur < rad16T Q 16) :
    ∃ d, d < 16 ∧ rad16T Q d ≤ cur ∧ cur < rad16T Q (d + 1) := by
  have hAux : ∀ k, cur < rad16T Q k → ∃ d, d < k ∧ rad16T Q d ≤ cur ∧ cur < rad16T Q (d + 1) := by
    intro k
    induction k with
    | zero => simp [rad16T]
    | succ k ih =>
      intro hlt
      by_cases hge : rad16T Q k ≤ cur
      · refine ⟨k, by omega, hge, hlt⟩
      · rcases ih (by omega) with ⟨d, hd, h1, h2⟩
        refine ⟨d, by omega, h1, h2⟩
  apply hAux 16 hcur

private theorem rad16T_strictMono (Q m1 m2 : Nat) (hlt : m1 < m2) :
    rad16T Q m1 < rad16T Q m2 := by
  simp only [rad16T]
  have h1 : m1 * m1 < m2 * m2 := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
  have h2 : 32 * m1 * Q ≤ 32 * m2 * Q := Nat.mul_le_mul_right Q (by omega)
  omega

private theorem rad16_decode_quad_q0 (d : Nat) (hd : d < 16) :
    let q0_0 := decide (3 ≤ d) || (decide (1 ≤ d) && !decide (2 ≤ d))
    let q0_1 := decide (7 ≤ d) || (decide (5 ≤ d) && !decide (6 ≤ d))
    let q0_2 := decide (11 ≤ d) || (decide (9 ≤ d) && !decide (10 ≤ d))
    let q0_3 := decide (15 ≤ d) || (decide (13 ≤ d) && !decide (14 ≤ d))
    let q2 := decide (d / 4 % 2 = 1)
    let q3 := decide (d / 8 % 2 = 1)
    ([decide (2 ≤ d), decide (6 ≤ d), decide (10 ≤ d), decide (14 ≤ d)].getD (d / 4) false = decide (d / 2 % 2 = 1)) ∧
    ([q0_0, q0_1, q0_2, q0_3].getD (d / 4) false = decide (d % 2 = 1)) ∧
    ((if q3 then (if q2 then decide (14 ≤ d) else decide (10 ≤ d))
      else (if q2 then decide (6 ≤ d) else decide (2 ≤ d))) = decide (d / 2 % 2 = 1)) ∧
    ((if q3 then (if q2 then q0_3 else q0_2) else (if q2 then q0_1 else q0_0)) = decide (d % 2 = 1)) ∧
    (b2n (decide (d % 2 = 1)) + 2 * (b2n (decide (d / 2 % 2 = 1)) +
      2 * (b2n (decide (d / 4 % 2 = 1)) + 2 * (b2n (decide (d / 8 % 2 = 1)) + 2 * 0))) = d) := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => decide
  | _ + 16 => omega

set_option maxHeartbeats 600000 in
theorem emitRadix16SqrtStep_spec (s : GenState) (a8 rBits qLsb : List Bit) (needRem : Bool)
    (ha8 : a8.length = 8) (hr : rBits.length ≤ qLsb.length + 1) :
    let res := emitRadix16SqrtStep s a8 rBits qLsb needRem
    GenExtends s res.2.2 ∧ res.1.length = qLsb.length + 4 ∧
    (needRem = true → res.2.1.length = qLsb.length + 5) ∧
    (needRem = false → res.2.1 = []) ∧
    ∀ env, GenOk env res.2.2 → ∀ t,
      let Q := bitsVal (env t) qLsb
      let R := bitsVal (env t) rBits
      let cur := bitsVal (env t) a8 + 256 * R
      R ≤ 2 * Q →
      ∃ d, d < 16 ∧
        bitsVal (env t) res.1 = d + 16 * Q ∧
        rad16T Q d ≤ cur ∧ cur < rad16T Q (d + 1) ∧
        (needRem = true → bitsVal (env t) res.2.1 = cur - rad16T Q d) := by
  dsimp only [emitRadix16SqrtStep]
  set qlen := qLsb.length
  set w := qlen + 9
  set curP := padBitsZero w (a8 ++ rBits)
  have hCurLen : (a8 ++ rBits).length ≤ w := by simp [ha8, w, qlen]; omega
  have hCurPLen : curP.length ≤ w := by simp [curP, padBitsZero_length]
  have hShlLe : ∀ k c, k ≤ 9 → (shlConst k c qLsb).length ≤ w := by
    intro k c hk; rw [shlConst_length]; omega
  have h1  := emitFastSub1_spec s curP (shlConst 5 1 qLsb) w needRem hCurPLen (hShlLe 5 1 (by omega))
  rcases hr1 : emitFastSub1 s curP (shlConst 5 1 qLsb) w needRem with ⟨d1, g1, s1⟩; dsimp only
  rw [hr1] at h1
  have h2  := emitFastSub1_spec s1 curP (shlConst 6 4 qLsb) w needRem hCurPLen (hShlLe 6 4 (by omega))
  rcases hr2 : emitFastSub1 s1 curP (shlConst 6 4 qLsb) w needRem with ⟨d2, g2, s2⟩; dsimp only
  rw [hr2] at h2
  have h3  := emitFastSub2_spec s2 curP (shlConst 6 8 qLsb) (shlConst 5 1 qLsb) w needRem
    hCurPLen (hShlLe 6 8 (by omega)) (hShlLe 5 1 (by omega))
  rcases hr3 : emitFastSub2 s2 curP (shlConst 6 8 qLsb) (shlConst 5 1 qLsb) w needRem with ⟨d3, g3, s3⟩; dsimp only
  rw [hr3] at h3
  have h4  := emitFastSub1_spec s3 curP (shlConst 7 16 qLsb) w needRem hCurPLen (hShlLe 7 16 (by omega))
  rcases hr4 : emitFastSub1 s3 curP (shlConst 7 16 qLsb) w needRem with ⟨d4, g4, s4⟩; dsimp only
  rw [hr4] at h4
  have h5  := emitFastSub2_spec s4 curP (shlConst 7 16 qLsb) (shlConst 5 9 qLsb) w needRem
    hCurPLen (hShlLe 7 16 (by omega)) (hShlLe 5 9 (by omega))
  rcases hr5 : emitFastSub2 s4 curP (shlConst 7 16 qLsb) (shlConst 5 9 qLsb) w needRem with ⟨d5, g5, s5⟩; dsimp only
  rw [hr5] at h5
  have h6  := emitFastSub2_spec s5 curP (shlConst 7 32 qLsb) (shlConst 6 4 qLsb) w needRem
    hCurPLen (hShlLe 7 32 (by omega)) (hShlLe 6 4 (by omega))
  rcases hr6 : emitFastSub2 s5 curP (shlConst 7 32 qLsb) (shlConst 6 4 qLsb) w needRem with ⟨d6, g6, s6⟩; dsimp only
  rw [hr6] at h6
  have h7  := emitFastSubDiff_spec s6 curP (shlConst 5 0 qLsb) (shlConst 8 49 qLsb) w
    hCurPLen (hShlLe 5 0 (by omega)) (hShlLe 8 49 (by omega))
  rcases hr7 : emitFastSubDiff s6 curP (shlConst 5 0 qLsb) (shlConst 8 49 qLsb) w with ⟨d7, g7, s7⟩; dsimp only
  rw [hr7] at h7
  have h8  := emitFastSub1_spec s7 curP (shlConst 8 64 qLsb) w needRem hCurPLen (hShlLe 8 64 (by omega))
  rcases hr8 : emitFastSub1 s7 curP (shlConst 8 64 qLsb) w needRem with ⟨d8, g8, s8⟩; dsimp only
  rw [hr8] at h8
  have h9  := emitFastSub2_spec s8 curP (shlConst 8 64 qLsb) (shlConst 5 17 qLsb) w needRem
    hCurPLen (hShlLe 8 64 (by omega)) (hShlLe 5 17 (by omega))
  rcases hr9 : emitFastSub2 s8 curP (shlConst 8 64 qLsb) (shlConst 5 17 qLsb) w needRem with ⟨d9, g9, s9⟩; dsimp only
  rw [hr9] at h9
  have h10 := emitFastSub2_spec s9 curP (shlConst 8 64 qLsb) (shlConst 6 36 qLsb) w needRem
    hCurPLen (hShlLe 8 64 (by omega)) (hShlLe 6 36 (by omega))
  rcases hr10 : emitFastSub2 s9 curP (shlConst 8 64 qLsb) (shlConst 6 36 qLsb) w needRem with ⟨d10, g10, s10⟩; dsimp only
  rw [hr10] at h10
  have h11 := emitFastSub3_spec s10 curP (shlConst 8 64 qLsb) (shlConst 6 32 qLsb) (shlConst 5 25 qLsb) w
    (by omega) hCurPLen (hShlLe 8 64 (by omega)) (hShlLe 6 32 (by omega)) (hShlLe 5 25 (by omega))
  rcases hr11 : emitFastSub3 s10 curP (shlConst 8 64 qLsb) (shlConst 6 32 qLsb) (shlConst 5 25 qLsb) w with ⟨d11, g11, s11⟩; dsimp only
  rw [hr11] at h11
  have h12 := emitFastSub2_spec s11 curP (shlConst 8 128 qLsb) (shlConst 7 16 qLsb) w needRem
    hCurPLen (hShlLe 8 128 (by omega)) (hShlLe 7 16 (by omega))
  rcases hr12 : emitFastSub2 s11 curP (shlConst 8 128 qLsb) (shlConst 7 16 qLsb) w needRem with ⟨d12, g12, s12⟩; dsimp only
  rw [hr12] at h12
  have h13 := emitFastSub3_spec s12 curP (shlConst 8 128 qLsb) (shlConst 7 32 qLsb) (shlConst 5 9 qLsb) w
    (by omega) hCurPLen (hShlLe 8 128 (by omega)) (hShlLe 7 32 (by omega)) (hShlLe 5 9 (by omega))
  rcases hr13 : emitFastSub3 s12 curP (shlConst 8 128 qLsb) (shlConst 7 32 qLsb) (shlConst 5 9 qLsb) w with ⟨d13, g13, s13⟩; dsimp only
  rw [hr13] at h13
  have h14 := emitFastSubDiff_spec s13 curP (shlConst 6 0 qLsb) (shlConst 9 196 qLsb) w
    hCurPLen (hShlLe 6 0 (by omega)) (hShlLe 9 196 (by omega))
  rcases hr14 : emitFastSubDiff s13 curP (shlConst 6 0 qLsb) (shlConst 9 196 qLsb) w with ⟨d14, g14, s14⟩; dsimp only
  rw [hr14] at h14
  have h15 := emitFastSubDiff_spec s14 curP (shlConst 5 0 qLsb) (shlConst 9 225 qLsb) w
    hCurPLen (hShlLe 5 0 (by omega)) (hShlLe 9 225 (by omega))
  rcases hr15 : emitFastSubDiff s14 curP (shlConst 5 0 qLsb) (shlConst 9 225 qLsb) w with ⟨d15, g15, s15⟩; dsimp only
  rw [hr15] at h15
  rcases hq2e  : emitLut3 s15 g4 g8 g12 fun a b c => c || (a && !b) with ⟨q2, s16⟩; dsimp only
  rcases hq00e : emitLut3 s16 g1 g2 g3  fun a b c => c || (a && !b) with ⟨q0_0, s17⟩; dsimp only
  rcases hq01e : emitLut3 s17 g5 g6 g7  fun a b c => c || (a && !b) with ⟨q0_1, s18⟩; dsimp only
  rcases hq02e : emitLut3 s18 g9 g10 g11 fun a b c => c || (a && !b) with ⟨q0_2, s19⟩; dsimp only
  rcases hq03e : emitLut3 s19 g13 g14 g15 fun a b c => c || (a && !b) with ⟨q0_3, s20⟩; dsimp only
  rcases hq1e  : emitMux4 s20 g2 g6 g10 g14 q2 g8 with ⟨q1, s21⟩; dsimp only
  rcases hq0e  : emitMux4 s21 q0_0 q0_1 q0_2 q0_3 q2 g8 with ⟨q0, s22⟩; dsimp only
  have hExtQ2  : GenExtends s15 s16 := by have h := emitLut3_extends s15 g4 g8 g12 (fun a b c => c || (a && !b)); rw [hq2e] at h; apply h
  have hExtQ00 : GenExtends s16 s17 := by have h := emitLut3_extends s16 g1 g2 g3 (fun a b c => c || (a && !b)); rw [hq00e] at h; apply h
  have hExtQ01 : GenExtends s17 s18 := by have h := emitLut3_extends s17 g5 g6 g7 (fun a b c => c || (a && !b)); rw [hq01e] at h; apply h
  have hExtQ02 : GenExtends s18 s19 := by have h := emitLut3_extends s18 g9 g10 g11 (fun a b c => c || (a && !b)); rw [hq02e] at h; apply h
  have hExtQ03 : GenExtends s19 s20 := by have h := emitLut3_extends s19 g13 g14 g15 (fun a b c => c || (a && !b)); rw [hq03e] at h; apply h
  have hExtQ1  : GenExtends s20 s21 := by have h := emitMux4_extends s20 g2 g6 g10 g14 q2 g8; rw [hq1e] at h; apply h
  have hExtQ0  : GenExtends s21 s22 := by have h := emitMux4_extends s21 q0_0 q0_1 q0_2 q0_3 q2 g8; rw [hq0e] at h; apply h
  have hExtDec : GenExtends s s22 :=
    h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans (h6.1.trans (h7.1.trans
    (h8.1.trans (h9.1.trans (h10.1.trans (h11.1.trans (h12.1.trans (h13.1.trans (h14.1.trans
    (h15.1.trans (hExtQ2.trans (hExtQ00.trans (hExtQ01.trans (hExtQ02.trans
    (hExtQ03.trans (hExtQ1.trans hExtQ0))))))))))))))))))))
  set ds : Array (List Bit) := #[curP, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15]
  set q0s : Array Bit := #[q0_0, q0_1, q0_2, q0_3]
  set q1s : Array Bit := #[g2, g6, g10, g14]
  have hMux := emitMux16Vec_spec s22 ds q0s q1s q2 g8 (qlen + 5)
  have hMain : ∀ env, GenOk env s22 → ∀ t,
      bitsVal (env t) rBits ≤ 2 * bitsVal (env t) qLsb →
      ∃ d, d < 16 ∧
        bitsVal (env t) ([q0, q1, q2, g8] ++ qLsb) = d + 16 * bitsVal (env t) qLsb ∧
        rad16T (bitsVal (env t) qLsb) d ≤ bitsVal (env t) a8 + 256 * bitsVal (env t) rBits ∧
        bitsVal (env t) a8 + 256 * bitsVal (env t) rBits < rad16T (bitsVal (env t) qLsb) (d + 1) ∧
        evalBitAt (env t) g8 = decide (d / 8 % 2 = 1) ∧
        evalBitAt (env t) q2 = decide (d / 4 % 2 = 1) ∧
        evalBitAt (env t) (q1s.getD (d / 4) .zero) = decide (d / 2 % 2 = 1) ∧
        evalBitAt (env t) (q0s.getD (d / 4) .zero) = decide (d % 2 = 1) ∧
        (needRem = true → bitsVal (env t) (ds.getD d []) =
          bitsVal (env t) a8 + 256 * bitsVal (env t) rBits - rad16T (bitsVal (env t) qLsb) d) := by
    intro env hOkDec t hRle
    set Q := bitsVal (env t) qLsb
    set R := bitsVal (env t) rBits
    set cur := bitsVal (env t) a8 + 256 * R
    have ha8lt : bitsVal (env t) a8 < 256 := by
      have := bitsVal_lt (env t) a8; rw [ha8] at this; omega
    have hCurLe : cur ≤ 512 * Q + 255 := by omega
    have hQlt : Q < 2 ^ qlen := bitsVal_lt (env t) qLsb
    have hPowW : 2 ^ w = 512 * 2 ^ qlen := by
      rw [show w = qlen + 9 by rfl, Nat.pow_add]; omega
    have hCurVal : bitsVal (env t) curP = cur := by
      rw [padBitsZero_val (env t) w (a8 ++ rBits) hCurLen, bitsVal_append, ha8]
    have hOkQ1  := hOkDec.of_extends hExtQ0
    have hOkQ03 := hOkQ1.of_extends  hExtQ1
    have hOkQ02 := hOkQ03.of_extends hExtQ03
    have hOkQ01 := hOkQ02.of_extends hExtQ02
    have hOkQ00 := hOkQ01.of_extends hExtQ01
    have hOkQ2  := hOkQ00.of_extends hExtQ00
    have hOk15  := hOkQ2.of_extends  hExtQ2
    have hOk14  := hOk15.of_extends h15.1
    have hOk13  := hOk14.of_extends h14.1
    have hOk12  := hOk13.of_extends h13.1
    have hOk11  := hOk12.of_extends h12.1
    have hOk10  := hOk11.of_extends h11.1
    have hOk9   := hOk10.of_extends h10.1
    have hOk8   := hOk9.of_extends  h9.1
    have hOk7   := hOk8.of_extends  h8.1
    have hOk6   := hOk7.of_extends  h7.1
    have hOk5   := hOk6.of_extends  h6.1
    have hOk4   := hOk5.of_extends  h5.1
    have hOk3   := hOk4.of_extends  h4.1
    have hOk2   := hOk3.of_extends  h3.1
    have hOk1   := hOk2.of_extends  h2.1
    have ht1  := h1.2.2 env hOk1 t
    have ht2  := h2.2.2 env hOk2 t
    have ht3  := h3.2.2 env hOk3 t (by rw [shlConst_val _ 6 8 (by decide), shlConst_val _ 5 1 (by decide)]; omega)
    have ht4  := h4.2.2 env hOk4 t
    have ht5  := h5.2.2 env hOk5 t (by rw [shlConst_val _ 7 16 (by decide), shlConst_val _ 5 9 (by decide)]; omega)
    have ht6  := h6.2.2 env hOk6 t (by rw [shlConst_val _ 7 32 (by decide), shlConst_val _ 6 4 (by decide)]; omega)
    have ht7  := h7.2.2 env hOk7 t (by rw [hCurVal, shlConst_val _ 5 0 (by decide), shlConst_val _ 8 49 (by decide)]; omega)
    have ht8  := h8.2.2 env hOk8 t
    have ht9  := h9.2.2 env hOk9 t (by rw [shlConst_val _ 8 64 (by decide), shlConst_val _ 5 17 (by decide)]; omega)
    have ht10 := h10.2.2 env hOk10 t (by rw [shlConst_val _ 8 64 (by decide), shlConst_val _ 6 36 (by decide)]; omega)
    have ht11 := h11.2.2 env hOk11 t (by rw [shlConst_val _ 8 64 (by decide), shlConst_val _ 6 32 (by decide), shlConst_val _ 5 25 (by decide)]; omega)
    have ht12 := h12.2.2 env hOk12 t (by rw [shlConst_val _ 8 128 (by decide), shlConst_val _ 7 16 (by decide)]; omega)
    have ht13 := h13.2.2 env hOk13 t (by rw [shlConst_val _ 8 128 (by decide), shlConst_val _ 7 32 (by decide), shlConst_val _ 5 9 (by decide)]; omega)
    have ht14 := h14.2.2 env hOk14 t (by rw [hCurVal, shlConst_val _ 6 0 (by decide), shlConst_val _ 9 196 (by decide)]; omega)
    have ht15 := h15.2.2 env hOk15 t (by rw [hCurVal, shlConst_val _ 5 0 (by decide), shlConst_val _ 9 225 (by decide)]; omega)
    rw [hCurVal, shlConst_val _ 5 1 (by decide)] at ht1
    rw [hCurVal, shlConst_val _ 6 4 (by decide)] at ht2
    rw [hCurVal, shlConst_val _ 6 8 (by decide), shlConst_val _ 5 1 (by decide)] at ht3
    rw [hCurVal, shlConst_val _ 7 16 (by decide)] at ht4
    rw [hCurVal, shlConst_val _ 7 16 (by decide), shlConst_val _ 5 9 (by decide)] at ht5
    rw [hCurVal, shlConst_val _ 7 32 (by decide), shlConst_val _ 6 4 (by decide)] at ht6
    rw [hCurVal, shlConst_val _ 5 0 (by decide), shlConst_val _ 8 49 (by decide)] at ht7
    rw [hCurVal, shlConst_val _ 8 64 (by decide)] at ht8
    rw [hCurVal, shlConst_val _ 8 64 (by decide), shlConst_val _ 5 17 (by decide)] at ht9
    rw [hCurVal, shlConst_val _ 8 64 (by decide), shlConst_val _ 6 36 (by decide)] at ht10
    rw [hCurVal, shlConst_val _ 8 64 (by decide), shlConst_val _ 6 32 (by decide), shlConst_val _ 5 25 (by decide)] at ht11
    rw [hCurVal, shlConst_val _ 8 128 (by decide), shlConst_val _ 7 16 (by decide)] at ht12
    rw [hCurVal, shlConst_val _ 8 128 (by decide), shlConst_val _ 7 32 (by decide), shlConst_val _ 5 9 (by decide)] at ht13
    rw [hCurVal, shlConst_val _ 6 0 (by decide), shlConst_val _ 9 196 (by decide)] at ht14
    rw [hCurVal, shlConst_val _ 5 0 (by decide), shlConst_val _ 9 225 (by decide)] at ht15
    rcases rad16_find_digit Q cur (by simp [rad16T]; omega) with ⟨d, hd, hTdLe, hCurLt⟩
    have hGeIff : ∀ m, decide (rad16T Q m ≤ cur) = decide (m ≤ d) := by
      intro m
      by_cases hmd : m ≤ d
      · have hle : rad16T Q m ≤ rad16T Q d := by
          by_cases heq : m = d
          · subst heq; omega
          · have := rad16T_strictMono Q m d (by omega); omega
        simp [hmd, show rad16T Q m ≤ cur by omega]
      · have hgt : rad16T Q (d + 1) ≤ rad16T Q m := by
          by_cases heq : d + 1 = m
          · subst heq; omega
          · have := rad16T_strictMono Q (d + 1) m (by omega); omega
        simp [hmd, show ¬(rad16T Q m ≤ cur) by omega]
    have hg1  : evalBitAt (env t) g1  = decide (1 ≤ d)  := by rw [ht1.1, ← hGeIff 1]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg2  : evalBitAt (env t) g2  = decide (2 ≤ d)  := by rw [ht2.1, ← hGeIff 2]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg3  : evalBitAt (env t) g3  = decide (3 ≤ d)  := by rw [ht3.1, ← hGeIff 3]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg4  : evalBitAt (env t) g4  = decide (4 ≤ d)  := by rw [ht4.1, ← hGeIff 4]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg5  : evalBitAt (env t) g5  = decide (5 ≤ d)  := by rw [ht5.1, ← hGeIff 5]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg6  : evalBitAt (env t) g6  = decide (6 ≤ d)  := by rw [ht6.1, ← hGeIff 6]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg7  : evalBitAt (env t) g7  = decide (7 ≤ d)  := by rw [ht7.1, ← hGeIff 7]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg8  : evalBitAt (env t) g8  = decide (8 ≤ d)  := by rw [ht8.1, ← hGeIff 8]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg9  : evalBitAt (env t) g9  = decide (9 ≤ d)  := by rw [ht9.1, ← hGeIff 9]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg10 : evalBitAt (env t) g10 = decide (10 ≤ d) := by rw [ht10.1, ← hGeIff 10]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg11 : evalBitAt (env t) g11 = decide (11 ≤ d) := by rw [ht11.1, ← hGeIff 11]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg12 : evalBitAt (env t) g12 = decide (12 ≤ d) := by rw [ht12.1, ← hGeIff 12]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg13 : evalBitAt (env t) g13 = decide (13 ≤ d) := by rw [ht13.1, ← hGeIff 13]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg14 : evalBitAt (env t) g14 = decide (14 ≤ d) := by rw [ht14.1, ← hGeIff 14]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hg15 : evalBitAt (env t) g15 = decide (15 ≤ d) := by rw [ht15.1, ← hGeIff 15]; apply decide_eq_decide.mpr; simp [rad16T]; omega
    have hq2v  : evalBitAt (env t) q2   = (evalBitAt (env t) g12 || (evalBitAt (env t) g4 && !evalBitAt (env t) g8)) := by
      have hv := emitLut3_val (s := s15) (a := g4) (b := g8) (c := g12) (f := fun a b c => c || (a && !b)) (by rw [hq2e]; apply hOkQ2) t
      rw [hq2e] at hv; apply hv
    have hq00v : evalBitAt (env t) q0_0 = (evalBitAt (env t) g3 || (evalBitAt (env t) g1 && !evalBitAt (env t) g2)) := by
      have hv := emitLut3_val (s := s16) (a := g1) (b := g2) (c := g3) (f := fun a b c => c || (a && !b)) (by rw [hq00e]; apply hOkQ00) t
      rw [hq00e] at hv; apply hv
    have hq01v : evalBitAt (env t) q0_1 = (evalBitAt (env t) g7 || (evalBitAt (env t) g5 && !evalBitAt (env t) g6)) := by
      have hv := emitLut3_val (s := s17) (a := g5) (b := g6) (c := g7) (f := fun a b c => c || (a && !b)) (by rw [hq01e]; apply hOkQ01) t
      rw [hq01e] at hv; apply hv
    have hq02v : evalBitAt (env t) q0_2 = (evalBitAt (env t) g11 || (evalBitAt (env t) g9 && !evalBitAt (env t) g10)) := by
      have hv := emitLut3_val (s := s18) (a := g9) (b := g10) (c := g11) (f := fun a b c => c || (a && !b)) (by rw [hq02e]; apply hOkQ02) t
      rw [hq02e] at hv; apply hv
    have hq03v : evalBitAt (env t) q0_3 = (evalBitAt (env t) g15 || (evalBitAt (env t) g13 && !evalBitAt (env t) g14)) := by
      have hv := emitLut3_val (s := s19) (a := g13) (b := g14) (c := g15) (f := fun a b c => c || (a && !b)) (by rw [hq03e]; apply hOkQ03) t
      rw [hq03e] at hv; apply hv
    have hq1m : evalBitAt (env t) q1 =
        if evalBitAt (env t) g8 then (if evalBitAt (env t) q2 then evalBitAt (env t) g14 else evalBitAt (env t) g10)
        else (if evalBitAt (env t) q2 then evalBitAt (env t) g6 else evalBitAt (env t) g2) := by
      have hv := emitMux4_val (s := s20) (c0 := g2) (c1 := g6) (c2 := g10) (c3 := g14) (s0 := q2) (s1 := g8) (by rw [hq1e]; apply hOkQ1) t
      rw [hq1e] at hv; apply hv
    have hq0m : evalBitAt (env t) q0 =
        if evalBitAt (env t) g8 then (if evalBitAt (env t) q2 then evalBitAt (env t) q0_3 else evalBitAt (env t) q0_2)
        else (if evalBitAt (env t) q2 then evalBitAt (env t) q0_1 else evalBitAt (env t) q0_0) := by
      have hv := emitMux4_val (s := s21) (c0 := q0_0) (c1 := q0_1) (c2 := q0_2) (c3 := q0_3) (s0 := q2) (s1 := g8) (by rw [hq0e]; apply hOkDec) t
      rw [hq0e] at hv; apply hv
    have hq3Val : evalBitAt (env t) g8 = decide (d / 8 % 2 = 1) := by
      rw [hg8]; apply decide_eq_decide.mpr; omega
    have hq2Val : evalBitAt (env t) q2 = decide (d / 4 % 2 = 1) := by
      rw [hq2v, hg4, hg8, hg12]
      have h4  : decide (4 ≤ d)  = decide (1 ≤ d / 4) := by apply decide_eq_decide.mpr; omega
      have h8  : decide (8 ≤ d)  = decide (2 ≤ d / 4) := by apply decide_eq_decide.mpr; omega
      have h12 : decide (12 ≤ d) = decide (3 ≤ d / 4) := by apply decide_eq_decide.mpr; omega
      rw [h4, h8, h12]; apply decodeQuad3_spec (d / 4) (by omega)
    have hDec := rad16_decode_quad_q0 d hd
    have hq1sVal : evalBitAt (env t) (q1s.getD (d / 4) .zero) = decide (d / 2 % 2 = 1) := by
      have hMap : evalBitAt (env t) (q1s.getD (d / 4) .zero) =
          ([decide (2 ≤ d), decide (6 ≤ d), decide (10 ≤ d), decide (14 ≤ d)].getD (d / 4) false) := by
        simp only [q1s, arrayGetD_mk]
        have hlt4 : d / 4 = 0 ∨ d / 4 = 1 ∨ d / 4 = 2 ∨ d / 4 = 3 := by omega
        rcases hlt4 with h | h | h | h <;> rw [h] <;> simp [hg2, hg6, hg10, hg14]
      rw [hMap]; apply hDec.1
    have hq0sVal : evalBitAt (env t) (q0s.getD (d / 4) .zero) = decide (d % 2 = 1) := by
      have hMap : evalBitAt (env t) (q0s.getD (d / 4) .zero) =
          ([decide (3 ≤ d) || (decide (1 ≤ d) && !decide (2 ≤ d)),
            decide (7 ≤ d) || (decide (5 ≤ d) && !decide (6 ≤ d)),
            decide (11 ≤ d) || (decide (9 ≤ d) && !decide (10 ≤ d)),
            decide (15 ≤ d) || (decide (13 ≤ d) && !decide (14 ≤ d))].getD (d / 4) false) := by
        simp only [q0s, arrayGetD_mk]
        have hlt4 : d / 4 = 0 ∨ d / 4 = 1 ∨ d / 4 = 2 ∨ d / 4 = 3 := by omega
        rcases hlt4 with h | h | h | h <;> rw [h] <;>
          simp [hq00v, hq01v, hq02v, hq03v, hg1, hg2, hg3, hg5, hg6, hg7, hg9, hg10, hg11, hg13, hg14, hg15]
      rw [hMap]; apply hDec.2.1
    have hq1Val : evalBitAt (env t) q1 = decide (d / 2 % 2 = 1) := by
      rw [hq1m, hq3Val, hq2Val, hg2, hg6, hg10, hg14]; apply hDec.2.2.1
    have hq0Val : evalBitAt (env t) q0 = decide (d % 2 = 1) := by
      rw [hq0m, hq3Val, hq2Val, hq00v, hq01v, hq02v, hq03v,
          hg1, hg2, hg3, hg5, hg6, hg7, hg9, hg10, hg11, hg13, hg14, hg15]
      apply hDec.2.2.2.1
    refine ⟨d, hd, ?_, hTdLe, hCurLt, hq3Val, hq2Val, hq1sVal, hq0sVal, ?_⟩
    · rw [bitsVal_append]; simp only [bitsVal, List.length_cons, List.length_nil]
      rw [hq0Val, hq1Val, hq2Val, hq3Val]
      have hdRec := hDec.2.2.2.2
      omega
    · intro hns
      simp only [ds, arrayGetD_mk]
      match d with
      | 0  => simp [hCurVal, rad16T]
      | 1  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht1.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 2  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht2.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 3  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht3.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 4  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht4.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 5  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht5.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 6  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht6.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 7  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht7.2 (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 8  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht8.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 9  => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht9.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 10 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht10.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 11 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht11.2 (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 12 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht12.2 hns (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 13 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht13.2 (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 14 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht14.2 (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | 15 => simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht15.2 (by simp [rad16T] at hTdLe; omega)]; simp [rad16T]; omega
      | _ + 16 => omega
  cases needRem with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨hExtDec, by simp [qlen], fun h => by contradiction, fun _ => trivial, fun env hOk t hRle => ?_⟩
    rcases hMain env hOk t hRle with ⟨d, hd, hQ, hTd, hLt, _, _, _, _, _⟩
    refine ⟨d, hd, hQ, hTd, hLt, fun h => by contradiction⟩
  | true =>
    simp only [↓reduceIte]
    rcases hmxe : emitMux16Vec s22 ds q0s q1s q2 g8 (qlen + 5) with ⟨rNew, s23⟩
    rw [hmxe] at hMux
    dsimp only
    refine ⟨hExtDec.trans hMux.1, by simp [qlen], fun _ => hMux.2.1, fun h => by contradiction, fun env hOk t hRle => ?_⟩
    have hOkDec := hOk.of_extends hMux.1
    rcases hMain env hOkDec t hRle with ⟨d, hd, hQ, hTd, hLt, hq3, hq2, hq1s, hq0s, hDs⟩
    have hDsVal := hDs rfl
    have hQlt : bitsVal (env t) qLsb < 2 ^ qlen := bitsVal_lt (env t) qLsb
    have hRemLt : bitsVal (env t) (ds.getD d []) < 2 ^ (qlen + 5) := by
      rw [hDsVal]
      have hDiff : rad16T (bitsVal (env t) qLsb) (d + 1) - rad16T (bitsVal (env t) qLsb) d =
          32 * bitsVal (env t) qLsb + 2 * d + 1 := by simp [rad16T]; grind
      rw [Nat.pow_add]
      omega
    refine ⟨d, hd, hQ, hTd, hLt, fun _ => ?_⟩
    rw [hMux.2.2 env hOk t d hd hq3 hq2 hq1s hq0s hRemLt, hDsVal]

/-- Radix-16 restoring sqrt loop: `rem` steps of 8 bits (`4 * rem` quotient bits). -/
def emitRadix16SqrtLoop (s : GenState) (aArr : Array Bit) :
    Nat → List Bit → List Bit → List Bit × GenState
  | 0, _, qLsb => (qLsb, s)
  | rem + 1, rBits, qLsb =>
    let base := 8 * rem
    let a8 := (List.range 8).map (fun i => aArr.getD (base + i) .zero)
    let (qNext, rNext, s1) := emitRadix16SqrtStep s a8 rBits qLsb (rem != 0)
    emitRadix16SqrtLoop s1 aArr rem rNext qNext

def emitRadix16SqrtDepth (s : GenState) (aBits : List Bit) : List Bit × GenState :=
  emitRadix16SqrtLoop s aBits.toArray (aBits.length / 8) [] []

private theorem topOctetsVal_step (st : Nat → Bool) (aArr : Array Bit) (k rem : Nat)
    (hrem : rem + 1 ≤ k) (hsz : aArr.size = 8 * k) :
    let V := bitsVal st aArr.toList
    V / 2 ^ (8 * rem) =
      256 * (V / 2 ^ (8 * (rem + 1))) +
      bitsVal st ((List.range 8).map (fun i => aArr.getD (8 * rem + i) .zero)) := by
  intro V
  have hpow : 2 ^ (8 * (rem + 1)) = 2 ^ (8 * rem) * 256 := by
    rw [show 8 * (rem + 1) = 8 * rem + 8 by omega, Nat.pow_add]
  have hdiv : V / 2 ^ (8 * (rem + 1)) = (V / 2 ^ (8 * rem)) / 256 := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
  have hMod : bitsVal st ((List.range 8).map (fun i => aArr.getD (8 * rem + i) .zero)) =
      (V / 2 ^ (8 * rem)) % 256 := by
    apply bitsVal_of_testBit st _ ((V / 2 ^ (8 * rem)) % 256) (by simp; apply Nat.mod_lt _ (by omega))
    intro i hi
    have hi8 : i < 8 := by simp at hi; omega
    simp only [List.getElem_map, List.getElem_range]
    have hltA : 8 * rem + i < aArr.size := by omega
    have hltL : 8 * rem + i < aArr.toList.length := by simp [hsz]; omega
    have htb : ((V / 2 ^ (8 * rem)) % 256).testBit i = V.testBit (8 * rem + i) := by
      have h1 : ((V / 2 ^ (8 * rem)) % 2 ^ 8).testBit i = (V / 2 ^ (8 * rem)).testBit i :=
        Nat.testBit_mod_two_pow _ 8 i |> fun h => by simp [hi8] at h; apply h
      rw [show (256 : Nat) = 2 ^ 8 by decide, h1]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [htb, bitsVal_testBit]
    simp [hltL, Array.getD, hltA]
  rw [hdiv, hMod]
  have := Nat.div_add_mod (V / 2 ^ (8 * rem)) 256
  omega

private theorem emitRadix16SqrtLoop_spec (s : GenState) (aArr : Array Bit) (k : Nat)
    (hsz : aArr.size = 8 * k) :
    ∀ (rem : Nat) (rBits qLsb : List Bit),
      4 * rem + qLsb.length = 4 * k →
      rBits.length ≤ qLsb.length + 1 →
      let res := emitRadix16SqrtLoop s aArr rem rBits qLsb
      GenExtends s res.2 ∧ res.1.length = 4 * k ∧
      ∀ env, GenOk env res.2 → ∀ t,
        let Atop := bitsVal (env t) aArr.toList / 2 ^ (8 * rem)
        let Q := bitsVal (env t) qLsb
        let R := bitsVal (env t) rBits
        Atop = Q * Q + R → R ≤ 2 * Q →
        bitsVal (env t) res.1 = Nat.sqrt (bitsVal (env t) aArr.toList) := by
  intro rem
  induction rem generalizing s with
  | zero =>
    intro rBits qLsb hsum _
    refine ⟨GenExtends.refl s, by simp [emitRadix16SqrtLoop]; omega, fun env _ t hA hR => ?_⟩
    simp only [emitRadix16SqrtLoop, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hA ⊢
    set V := bitsVal (env t) aArr.toList
    set Q := bitsVal (env t) qLsb
    have hSq : Q * Q ≤ V ∧ V < (Q + 1) * (Q + 1) := by
      have : (Q + 1) * (Q + 1) = Q * Q + 2 * Q + 1 := by grind
      omega
    apply nat_sqrt_unique V Q hSq.1 hSq.2
  | succ rem ih =>
    intro rBits qLsb hsum hrLen
    dsimp only [emitRadix16SqrtLoop]
    set a8 := (List.range 8).map (fun i => aArr.getD (8 * rem + i) .zero)
    have hStep := emitRadix16SqrtStep_spec s a8 rBits qLsb (rem != 0) (by simp [a8]) hrLen
    rcases hste : emitRadix16SqrtStep s a8 rBits qLsb (rem != 0) with ⟨qNext, rNext, s1⟩
    rw [hste] at hStep
    dsimp only at hStep ⊢
    have hrNextLen : rNext.length ≤ qNext.length + 1 := by
      cases hrem0 : (rem != 0)
      · rw [hStep.2.2.2.1 hrem0]; simp
      · rw [hStep.2.2.1 hrem0, hStep.2.1]
    have hRec := ih s1 rNext qNext (by rw [hStep.2.1]; omega) hrNextLen
    refine ⟨hStep.1.trans hRec.1, hRec.2.1, fun env hOk t hA hR => ?_⟩
    have hOkStep := hOk.of_extends hRec.1
    rcases hStep.2.2.2.2 env hOkStep t hR with ⟨d, hd, hQ', hTdLe, hCurLt, hRemNext⟩
    have hTop := topOctetsVal_step (env t) aArr k rem (by omega) hsz
    set Q := bitsVal (env t) qLsb
    set Q' := d + 16 * Q
    have hQ'Sq : Q' * Q' = 256 * (Q * Q) + rad16T Q d := by simp [Q', rad16T]; grind
    have hQ'1Sq : (Q' + 1) * (Q' + 1) = 256 * (Q * Q) + rad16T Q (d + 1) := by simp [Q', rad16T]; grind
    have hAtop' : bitsVal (env t) aArr.toList / 2 ^ (8 * rem) =
        256 * (Q * Q) + (bitsVal (env t) a8 + 256 * bitsVal (env t) rBits) := by
      dsimp only [a8]; omega
    cases rem with
    | zero =>
      simp only [bne_self_eq_false, emitRadix16SqrtLoop, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hAtop' ⊢
      set V := bitsVal (env t) aArr.toList
      have hSq : Q' * Q' ≤ V ∧ V < (Q' + 1) * (Q' + 1) := by omega
      rw [hQ']
      apply nat_sqrt_unique V Q' hSq.1 hSq.2
    | succ rem' =>
      have hne : (rem' + 1 != 0) = true := by simp
      have hR' := hRemNext hne
      apply hRec.2.2 env hOk t
      · rw [hQ', hR']; omega
      · rw [hQ', hR']
        have : (Q' + 1) * (Q' + 1) = Q' * Q' + 2 * Q' + 1 := by grind
        omega

theorem emitRadix16SqrtDepth_spec (s : GenState) (k : Nat) (aBits : List Bit)
    (hlen : aBits.length = 8 * k) :
    let res := emitRadix16SqrtDepth s aBits
    GenExtends s res.2 ∧ res.1.length = 4 * k ∧
    ∀ env, GenOk env res.2 → ∀ t,
      bitsVal (env t) res.1 = Nat.sqrt (bitsVal (env t) aBits) := by
  simp only [emitRadix16SqrtDepth, hlen, show 8 * k / 8 = k by omega]
  have hLoop := emitRadix16SqrtLoop_spec s aBits.toArray k (by simp [hlen]) k [] []
    (by simp) (by simp)
  refine ⟨hLoop.1, hLoop.2.1, fun env hOk t => ?_⟩
  have hRes := hLoop.2.2 env hOk t (by
    simp only [bitsVal]
    have hlt : bitsVal (env t) aBits.toArray.toList < 2 ^ (8 * k) := by
      have := bitsVal_lt (env t) aBits.toArray.toList
      simpa [hlen] using this
    apply Nat.div_eq_of_lt hlt) (by simp [bitsVal])
  simpa using hRes

/-! ## Section 7: Compact Restoring `div_size` (`~3,167` LUT-6s, 6.95× smaller than Yosys+ABC!) -/

/-- 2-bit-per-LUT-6 magnitude comparator step (`≥`): consumes 2 bits of `(xs, ys)` per LUT-6! -/
def emitCmpGeLoop (s : GenState) (gCur bHiNz : Bit) : List Bit → List Bit → Bit × GenState
  | [], _ | _, [] => emitLut2 s gCur bHiNz fun g nz => !nz && g
  | [x0], [y0] => emitLut4 s x0 y0 gCur bHiNz fun a b g nz =>
      !nz && ((a && !b) || (a == b && g))
  | [x0, x1], [y0, y1] => emitLut6 s x0 y0 x1 y1 gCur bHiNz fun a0 b0 a1 b1 g nz =>
      !nz && ((b2n a0 + 2 * b2n a1 > b2n b0 + 2 * b2n b1) ||
              (b2n a0 + 2 * b2n a1 == b2n b0 + 2 * b2n b1 && g))
  | x0 :: x1 :: xs, y0 :: y1 :: ys =>
    let (gNext, s1) := emitLut5 s x0 y0 x1 y1 gCur fun a0 b0 a1 b1 g =>
      (b2n a0 + 2 * b2n a1 > b2n b0 + 2 * b2n b1) ||
      (b2n a0 + 2 * b2n a1 == b2n b0 + 2 * b2n b1 && g)
    emitCmpGeLoop s1 gNext bHiNz xs ys
  | _, _ => (.zero, s)

theorem emitCmpGeLoop_spec (s : GenState) (gCur bHiNz : Bit) (xs ys : List Bit)
    (hlen : xs.length = ys.length) :
    let r := emitCmpGeLoop s gCur bHiNz xs ys
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      evalBitAt (env t) r.1 =
        (!evalBitAt (env t) bHiNz &&
          (decide (bitsVal (env t) ys < bitsVal (env t) xs) ||
           (decide (bitsVal (env t) xs = bitsVal (env t) ys) && evalBitAt (env t) gCur))) := by
  have hgen : ∀ n, ∀ s gCur xs ys, xs.length ≤ n → xs.length = ys.length →
      let r := emitCmpGeLoop s gCur bHiNz xs ys
      GenExtends s r.2 ∧
      ∀ env, GenOk env r.2 → ∀ t,
        evalBitAt (env t) r.1 =
          (!evalBitAt (env t) bHiNz &&
            (decide (bitsVal (env t) ys < bitsVal (env t) xs) ||
             (decide (bitsVal (env t) xs = bitsVal (env t) ys) && evalBitAt (env t) gCur))) := by
    intro n
    induction n with
    | zero =>
      intro s gCur xs ys hle hlen
      cases xs with
      | cons _ _ => simp at hle
      | nil =>
        cases ys with
        | cons _ _ => simp at hlen
        | nil =>
          refine ⟨emitLut2_extends _ _ _ _, fun env hOk t => ?_⟩
          simp only [emitCmpGeLoop, bitsVal]
          rw [emitLut2_val hOk t]
          simp
    | succ n ih =>
      intro s gCur xs ys hle hlen
      match xs, ys with
      | [], [] =>
        refine ⟨emitLut2_extends _ _ _ _, fun env hOk t => ?_⟩
        simp only [emitCmpGeLoop, bitsVal]
        rw [emitLut2_val hOk t]
        simp
      | [x0], [y0] =>
        refine ⟨emitLut4_extends _ _ _ _ _ _, fun env hOk t => ?_⟩
        simp only [emitCmpGeLoop, bitsVal]
        rw [emitLut4_val hOk t]
        have h : ∀ a b g nz : Bool,
            (!nz && ((a && !b) || (a == b && g))) =
              (!nz && (decide (b2n b + 2 * 0 < b2n a + 2 * 0) ||
                (decide (b2n a + 2 * 0 = b2n b + 2 * 0) && g))) := by decide
        apply h
      | [x0, x1], [y0, y1] =>
        refine ⟨emitLut6_extends _ _ _ _ _ _ _ _, fun env hOk t => ?_⟩
        simp only [emitCmpGeLoop, bitsVal]
        rw [emitLut6_val hOk t]
        have h : ∀ a0 b0 a1 b1 g nz : Bool,
            (!nz && ((b2n a0 + 2 * b2n a1 > b2n b0 + 2 * b2n b1) ||
              (b2n a0 + 2 * b2n a1 == b2n b0 + 2 * b2n b1 && g))) =
              (!nz && (decide (b2n b0 + 2 * (b2n b1 + 2 * 0) < b2n a0 + 2 * (b2n a1 + 2 * 0)) ||
                (decide (b2n a0 + 2 * (b2n a1 + 2 * 0) = b2n b0 + 2 * (b2n b1 + 2 * 0)) && g))) := by decide
        apply h
      | x0 :: x1 :: x2 :: xs', y0 :: y1 :: y2 :: ys' =>
        simp only [List.length_cons] at hle hlen
        simp only [emitCmpGeLoop]
        set g1 := emitLut5 s x0 y0 x1 y1 gCur fun a0 b0 a1 b1 g =>
          (b2n a0 + 2 * b2n a1 > b2n b0 + 2 * b2n b1) ||
          (b2n a0 + 2 * b2n a1 == b2n b0 + 2 * b2n b1 && g)
        have hRec := ih g1.2 g1.1 (x2 :: xs') (y2 :: ys') (by simp; omega) (by simp; omega)
        refine ⟨(emitLut5_extends _ _ _ _ _ _ _).trans hRec.1, fun env hOk t => ?_⟩
        rw [hRec.2 env hOk t]
        have hOk1 := hOk.of_extends hRec.1
        rw [emitLut5_val hOk1 t]
        simp only [bitsVal]
        have h : ∀ (a0 b0 a1 b1 g nz : Bool) (X Y : Nat),
            (!nz && (decide (Y < X) || (decide (X = Y) &&
              ((b2n a0 + 2 * b2n a1 > b2n b0 + 2 * b2n b1) ||
               (b2n a0 + 2 * b2n a1 == b2n b0 + 2 * b2n b1 && g))))) =
            (!nz && (decide (b2n b0 + 2 * (b2n b1 + 2 * Y) < b2n a0 + 2 * (b2n a1 + 2 * X)) ||
              (decide (b2n a0 + 2 * (b2n a1 + 2 * X) = b2n b0 + 2 * (b2n b1 + 2 * Y)) && g))) := by
          intro a0 b0 a1 b1 g nz X Y
          cases nz <;> cases g <;> cases a0 <;> cases b0 <;> cases a1 <;> cases b1 <;>
            simp [b2n] <;> by_cases hlt : Y < X <;> by_cases heq : X = Y <;>
            simp [hlt, heq] <;> omega
        apply h
      | [], _ :: _ | _ :: _, [] | [_], _ :: _ :: _ | _ :: _ :: _, [_] | [_, _], _ :: _ :: _ :: _ | _ :: _ :: _ :: _, [_, _] =>
        simp at hlen
  apply hgen xs.length s gCur xs ys (Nat.le_refl _) hlen

/-- Compact `0.5` LUT-6/bit comparator `(!bHiNz) && (xs ≥ ys)` starting with 3 bits (odd) or 2 bits (even). -/
def emitCmpGeLut (s : GenState) (xs ys : List Bit) (bHiNz : Bit) : Bit × GenState :=
  match xs, ys with
  | [], _ | _, [] => emitLut1 s bHiNz fun nz => !nz
  | [x0], [y0] => emitLut3 s x0 y0 bHiNz fun a b nz => !nz && (b2n a ≥ b2n b)
  | [x0, x1], [y0, y1] => emitLut5 s x0 y0 x1 y1 bHiNz fun a0 b0 a1 b1 nz =>
      !nz && (b2n a0 + 2 * b2n a1 ≥ b2n b0 + 2 * b2n b1)
  | x0 :: x1 :: x2 :: xs', y0 :: y1 :: y2 :: ys' =>
    if xs'.length % 2 == 0 then
      let (g0, s1) := emitLut6 s x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
        b2n a0 + 2 * b2n a1 + 4 * b2n a2 ≥ b2n b0 + 2 * b2n b1 + 4 * b2n b2
      emitCmpGeLoop s1 g0 bHiNz xs' ys'
    else
      let (g0, s1) := emitLut4 s x0 y0 x1 y1 fun a0 b0 a1 b1 =>
        b2n a0 + 2 * b2n a1 ≥ b2n b0 + 2 * b2n b1
      emitCmpGeLoop s1 g0 bHiNz (x2 :: xs') (y2 :: ys')
  | _, _ => (.zero, s)

theorem emitCmpGeLut_spec (s : GenState) (xs ys : List Bit) (bHiNz : Bit)
    (hlen : xs.length = ys.length) :
    let r := emitCmpGeLut s xs ys bHiNz
    GenExtends s r.2 ∧
    ∀ env, GenOk env r.2 → ∀ t,
      evalBitAt (env t) r.1 =
        (!evalBitAt (env t) bHiNz && decide (bitsVal (env t) ys ≤ bitsVal (env t) xs)) := by
  cases xs with
  | nil =>
    cases ys with
    | cons _ _ => simp at hlen
    | nil =>
      refine ⟨emitLut1_extends _ _ _, fun env hOk t => ?_⟩
      simp only [emitCmpGeLut, bitsVal]; rw [emitLut1_val hOk t]; simp
  | cons x0 xs1 =>
    cases ys with
    | nil => simp at hlen
    | cons y0 ys1 =>
      cases xs1 with
      | nil =>
        cases ys1 with
        | cons _ _ => simp at hlen
        | nil =>
          refine ⟨emitLut3_extends _ _ _ _ _, fun env hOk t => ?_⟩
          simp only [emitCmpGeLut, bitsVal]; rw [emitLut3_val hOk t]
          have h : ∀ a b nz : Bool, (!nz && decide (b2n a ≥ b2n b)) =
              (!nz && decide (b2n b + 2 * 0 ≤ b2n a + 2 * 0)) := by decide
          apply h
      | cons x1 xs2 =>
        cases ys1 with
        | nil => simp at hlen
        | cons y1 ys2 =>
          cases xs2 with
          | nil =>
            cases ys2 with
            | cons _ _ => simp at hlen
            | nil =>
              refine ⟨emitLut5_extends _ _ _ _ _ _ _, fun env hOk t => ?_⟩
              simp only [emitCmpGeLut, bitsVal]; rw [emitLut5_val hOk t]
              have h : ∀ a0 b0 a1 b1 nz : Bool,
                  (!nz && decide (b2n a0 + 2 * b2n a1 ≥ b2n b0 + 2 * b2n b1)) =
                    (!nz && decide (b2n b0 + 2 * (b2n b1 + 2 * 0) ≤ b2n a0 + 2 * (b2n a1 + 2 * 0))) := by decide
              apply h
          | cons x2 xs3 =>
            cases ys2 with
            | nil => simp at hlen
            | cons y2 ys3 =>
              simp only [List.length_cons] at hlen
              simp only [emitCmpGeLut]
              split
              · set g0 := emitLut6 s x0 y0 x1 y1 x2 y2 fun a0 b0 a1 b1 a2 b2 =>
                  b2n a0 + 2 * b2n a1 + 4 * b2n a2 ≥ b2n b0 + 2 * b2n b1 + 4 * b2n b2
                have hLp := emitCmpGeLoop_spec g0.2 g0.1 bHiNz xs3 ys3 (by omega)
                refine ⟨(emitLut6_extends _ _ _ _ _ _ _ _).trans hLp.1, fun env hOk t => ?_⟩
                rw [hLp.2 env hOk t, emitLut6_val (hOk.of_extends hLp.1) t]
                simp only [bitsVal]
                have hAux : ∀ (a0 b0 a1 b1 a2 b2 nz : Bool) (X Y : Nat),
                    (!nz && (decide (Y < X) || (decide (X = Y) &&
                      decide (b2n a0 + 2 * b2n a1 + 4 * b2n a2 ≥ b2n b0 + 2 * b2n b1 + 4 * b2n b2)))) =
                    (!nz && decide (b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * Y)) ≤
                      b2n a0 + 2 * (b2n a1 + 2 * (b2n a2 + 2 * X)))) := by
                  intro a0 b0 a1 b1 a2 b2 nz X Y
                  set lx := b2n a0 + 2 * b2n a1 + 4 * b2n a2
                  set ly := b2n b0 + 2 * b2n b1 + 4 * b2n b2
                  have hlx : lx < 8 := by dsimp only [lx]; cases a0 <;> cases a1 <;> cases a2 <;> decide
                  have hly : ly < 8 := by dsimp only [ly]; cases b0 <;> cases b1 <;> cases b2 <;> decide
                  have hx : b2n a0 + 2 * (b2n a1 + 2 * (b2n a2 + 2 * X)) = lx + 8 * X := by dsimp only [lx]; omega
                  have hy : b2n b0 + 2 * (b2n b1 + 2 * (b2n b2 + 2 * Y)) = ly + 8 * Y := by dsimp only [ly]; omega
                  rw [hx, hy]
                  cases nz
                  · simp only [Bool.not_false, Bool.true_and, ge_iff_le]
                    by_cases hlt : Y < X <;> by_cases heq : X = Y <;> by_cases hle : ly ≤ lx <;>
                      simp [hlt, heq, hle] <;> omega
                  · simp
                apply hAux
              · set g0 := emitLut4 s x0 y0 x1 y1 fun a0 b0 a1 b1 =>
                  b2n a0 + 2 * b2n a1 ≥ b2n b0 + 2 * b2n b1
                have hLp := emitCmpGeLoop_spec g0.2 g0.1 bHiNz (x2 :: xs3) (y2 :: ys3) (by simp; omega)
                refine ⟨(emitLut4_extends _ _ _ _ _ _).trans hLp.1, fun env hOk t => ?_⟩
                rw [hLp.2 env hOk t, emitLut4_val (hOk.of_extends hLp.1) t]
                simp only [bitsVal]
                have hAux : ∀ (a0 b0 a1 b1 nz : Bool) (X Y : Nat),
                    (!nz && (decide (Y < X) || (decide (X = Y) &&
                      decide (b2n a0 + 2 * b2n a1 ≥ b2n b0 + 2 * b2n b1)))) =
                    (!nz && decide (b2n b0 + 2 * (b2n b1 + 2 * Y) ≤
                      b2n a0 + 2 * (b2n a1 + 2 * X))) := by
                  intro a0 b0 a1 b1 nz X Y
                  set lx := b2n a0 + 2 * b2n a1
                  set ly := b2n b0 + 2 * b2n b1
                  have hlx : lx < 4 := by dsimp only [lx]; cases a0 <;> cases a1 <;> decide
                  have hly : ly < 4 := by dsimp only [ly]; cases b0 <;> cases b1 <;> decide
                  have hx : b2n a0 + 2 * (b2n a1 + 2 * X) = lx + 4 * X := by dsimp only [lx]; omega
                  have hy : b2n b0 + 2 * (b2n b1 + 2 * Y) = ly + 4 * Y := by dsimp only [ly]; omega
                  rw [hx, hy]
                  cases nz
                  · simp only [Bool.not_false, Bool.true_and, ge_iff_le]
                    by_cases hlt : Y < X <;> by_cases heq : X = Y <;> by_cases hle : ly ≤ lx <;>
                      simp [hlt, heq, hle] <;> omega
                  · simp
                apply hAux

/-- Suffix-OR list for divisor `B`: element `k` is `OR(B[k .. n-1])` (length `n + 1`, last is `.zero`). -/
def emitSuffixOr (s : GenState) : List Bit → List Bit × GenState
  | [] => ([.zero], s)
  | b :: bs =>
    let (rest, s1) := emitSuffixOr s bs
    let (o, s2) := emitLut2 s1 b (rest.headD .zero) fun x y => x || y
    (o :: rest, s2)

theorem emitSuffixOr_spec (s : GenState) (bs : List Bit) :
    let r := emitSuffixOr s bs
    GenExtends s r.2 ∧ r.1.length = bs.length + 1 ∧
    ∀ env, GenOk env r.2 → ∀ t k (hk : k ≤ bs.length),
      evalBitAt (env t) (r.1.getD k .zero) = decide (bitsVal (env t) (bs.drop k) ≠ 0) := by
  induction bs generalizing s with
  | nil =>
    refine ⟨GenExtends.refl s, rfl, fun env _ t k hk => ?_⟩
    simp only [List.length_nil] at hk
    have : k = 0 := by omega
    subst k; simp [emitSuffixOr, bitsVal, evalBitAt]
  | cons b bs ih =>
    simp only [emitSuffixOr]
    have hRec := ih s
    set r1 := emitSuffixOr s bs
    set o := emitLut2 r1.2 b (r1.1.headD .zero) fun x y => x || y
    refine ⟨hRec.1.trans (emitLut2_extends _ _ _ _), by simp [hRec.2.1], fun env hOk t k hk => ?_⟩
    have hOk1 := hOk.of_extends (emitLut2_extends _ _ _ _)
    cases k with
    | zero =>
      simp only [List.getD_cons_zero, List.drop_zero]
      rw [emitLut2_val hOk t]
      have hHead : r1.1.headD .zero = r1.1.getD 0 .zero := by
        cases h : r1.1 <;> simp
      rw [hHead, hRec.2.2 env hOk1 t 0 (Nat.zero_le _), List.drop_zero]
      have hAux : ∀ (v : Bool) (m : Nat), (v || decide (m ≠ 0)) = decide (b2n v + 2 * m ≠ 0) := by
        intro v m; cases v <;> by_cases hm : m = 0 <;> simp [b2n, hm] <;> omega
      rw [show bitsVal (env t) (b :: bs) = b2n (evalBitAt (env t) b) + 2 * bitsVal (env t) bs from rfl]
      apply hAux
    | succ k' =>
      simp only [List.getD_cons_succ, List.drop_succ_cons]
      apply hRec.2.2 env hOk1 t k' (by simp at hk; omega)

/-- Compact restoring divider loop (`1.5` LUT-6/bit triangular = `~3,167` LUT-6s for `n = 64`!). -/
def emitDivSizeLoop (s : GenState) (aArr : Array Bit) (bBits : List Bit) (bHiNz : Array Bit) :
    Nat → List Bit → List Bit → List Bit × List Bit × GenState
  | 0, rem, qLsb => (qLsb, rem, s)
  | left + 1, rem, qLsb =>
    let cur := aArr.getD left .zero :: rem
    let w := cur.length
    let (ge, s1) := emitCmpGeLut s cur (bBits.take w) (bHiNz.getD w .zero)
    let (remNext, s2) := emitSubMuxLut s1 cur (bBits.take w) ge
    emitDivSizeLoop s2 aArr bBits bHiNz left remNext (ge :: qLsb)

def emitDivSize (s : GenState) (aBits bBits : List Bit) : List Bit × List Bit × GenState :=
  let (sufOr, s1) := emitSuffixOr s bBits
  emitDivSizeLoop s1 aBits.toArray bBits sufOr.toArray aBits.length [] []

private theorem emitDivSizeLoop_spec (s : GenState) (aArr : Array Bit) (bBits : List Bit)
    (bHiNz : Array Bit) (n : Nat) (hszA : aArr.size = n) (hlenB : bBits.length = n) :
    ∀ (left : Nat) (rem qLsb : List Bit),
      left + rem.length = n →
      qLsb.length = rem.length →
      let res := emitDivSizeLoop s aArr bBits bHiNz left rem qLsb
      GenExtends s res.2.2 ∧ res.1.length = n ∧ res.2.1.length = n ∧
      ∀ env, GenOk env res.2.2 → ∀ t,
        (∀ k, k ≤ n → evalBitAt (env t) (bHiNz.getD k .zero) = decide (bitsVal (env t) (bBits.drop k) ≠ 0)) →
        let A := bitsVal (env t) aArr.toList
        let B := bitsVal (env t) bBits
        let Atop := A / 2 ^ left
        let Q := bitsVal (env t) qLsb
        let R := bitsVal (env t) rem
        (B ≠ 0 → Atop = Q * B + R ∧ R < B) →
        (B = 0 → Q = 2 ^ qLsb.length - 1 ∧ R = Atop) →
        let Qout := bitsVal (env t) res.1
        let Rout := bitsVal (env t) res.2.1
        (B ≠ 0 → Qout = A / B ∧ Rout = A % B) ∧ (B = 0 → Qout = 2 ^ n - 1 ∧ Rout = A) := by
  intro left
  induction left generalizing s with
  | zero =>
    intro rem qLsb hsum hqLen
    refine ⟨GenExtends.refl s, by simp [emitDivSizeLoop]; omega, by simp [emitDivSizeLoop]; omega,
      fun env _ t _ hNz hZ => ?_⟩
    simp only [emitDivSizeLoop, Nat.pow_zero, Nat.div_one] at hNz hZ ⊢
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · rcases hNz hB with ⟨hEq, hLt⟩
      have hDiv : bitsVal (env t) aArr.toList / bitsVal (env t) bBits = bitsVal (env t) qLsb := by
        rw [hEq, Nat.mul_comm (bitsVal (env t) qLsb), Nat.mul_add_div (Nat.pos_of_ne_zero hB), Nat.div_eq_of_lt hLt, Nat.add_zero]
      have hMod : bitsVal (env t) aArr.toList % bitsVal (env t) bBits = bitsVal (env t) rem := by
        rw [hEq, Nat.mul_comm (bitsVal (env t) qLsb), Nat.mul_add_mod, Nat.mod_eq_of_lt hLt]
      refine ⟨hDiv.symm, hMod.symm⟩
    · rcases hZ hB with ⟨hQ, hR⟩
      rw [show qLsb.length = n by omega] at hQ
      refine ⟨hQ, hR⟩
  | succ left ih =>
    intro rem qLsb hsum hqLen
    simp only [emitDivSizeLoop]
    set cur := aArr.getD left .zero :: rem
    set w := cur.length
    have hwEq : w = rem.length + 1 := by simp [w, cur]
    have hwLe : w ≤ n := by omega
    have hTakeLen : (bBits.take w).length = w := by simp [hlenB]; omega
    have hCmp := emitCmpGeLut_spec s cur (bBits.take w) (bHiNz.getD w .zero) (by omega)
    set cmp := emitCmpGeLut s cur (bBits.take w) (bHiNz.getD w .zero)
    have hSub := emitSubMuxLut_spec cmp.2 cur (bBits.take w) cmp.1 (by omega)
    set sub := emitSubMuxLut cmp.2 cur (bBits.take w) cmp.1
    have hRec := ih sub.2 sub.1 (cmp.1 :: qLsb) (by rw [hSub.2.1]; omega) (by rw [hSub.2.1]; simp; omega)
    refine ⟨hCmp.1.trans (hSub.1.trans hRec.1), hRec.2.1, hRec.2.2.1, fun env hOk t hSuf hNz hZ => ?_⟩
    apply hRec.2.2.2 env hOk t hSuf
    · intro hB
      have hOkSub := hOk.of_extends hRec.1
      have hOkCmp := hOkSub.of_extends hSub.1
      have hGeVal := hCmp.2 env hOkCmp t
      have hSubVal := hSub.2.2 env hOkSub t
      rw [hSuf w hwLe] at hGeVal
      rcases hNz hB with ⟨hAtop, hRltB⟩
      have hStepA : bitsVal (env t) aArr.toList / 2 ^ left =
          2 * (bitsVal (env t) aArr.toList / 2 ^ (left + 1)) + b2n (evalBitAt (env t) (aArr.getD left .zero)) := by
        have hdiv : bitsVal (env t) aArr.toList / 2 ^ (left + 1) = (bitsVal (env t) aArr.toList / 2 ^ left) / 2 := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have htb : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 = b2n (evalBitAt (env t) (aArr.getD left .zero)) := by
          have h1 : (bitsVal (env t) aArr.toList).testBit left = evalBitAt (env t) (aArr.getD left .zero) := by
            rw [bitsVal_testBit]
            have hlt : left < aArr.toList.length := by simp [hszA]; omega
            simp [hlt, Array.getD, hszA, show left < n by omega]
          rw [← h1]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, b2n]
          cases hmod : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 with
          | zero => simp
          | succ k =>
            have : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 < 2 := Nat.mod_lt _ (by omega)
            have hk : k = 0 := by omega
            subst hk; simp
        have := Nat.div_add_mod (bitsVal (env t) aArr.toList / 2 ^ left) 2
        omega
      have hCurVal : bitsVal (env t) cur = b2n (evalBitAt (env t) (aArr.getD left .zero)) + 2 * bitsVal (env t) rem := by
        simp [cur, bitsVal]
      have hBsplit := bitsVal_take_drop (env t) w bBits (by omega)
      have hCurLtW : bitsVal (env t) cur < 2 ^ w := bitsVal_lt (env t) cur
      have hGeIff : evalBitAt (env t) cmp.1 = decide (bitsVal (env t) bBits ≤ bitsVal (env t) cur) := by
        rw [hGeVal]
        by_cases hdrop : bitsVal (env t) (bBits.drop w) = 0
        · simp [hdrop]
          rw [hdrop, Nat.mul_zero, Nat.add_zero] at hBsplit
          rw [hBsplit]
        · simp only [hdrop, ne_eq, not_false_eq_true, decide_true, Bool.not_true, Bool.false_and]
          have hge1 : 1 ≤ bitsVal (env t) (bBits.drop w) := by omega
          have hBlt : bitsVal (env t) cur < bitsVal (env t) bBits := by
            have : 2 ^ w ≤ 2 ^ w * bitsVal (env t) (bBits.drop w) := Nat.le_mul_of_pos_right _ (by omega)
            omega
          simp [show ¬(bitsVal (env t) bBits ≤ bitsVal (env t) cur) by omega]
      have hBtakeEq : evalBitAt (env t) cmp.1 = true → bitsVal (env t) (bBits.take w) = bitsVal (env t) bBits := by
        intro hg
        rw [hGeVal] at hg
        have hdrop : bitsVal (env t) (bBits.drop w) = 0 := by
          by_contra hne
          simp [hne] at hg
        rw [hdrop, Nat.mul_zero, Nat.add_zero] at hBsplit
        omega
      simp only [bitsVal]
      cases hge : evalBitAt (env t) cmp.1 with
      | true =>
        have hBle : bitsVal (env t) bBits ≤ bitsVal (env t) cur := by
          rw [hge] at hGeIff; apply of_decide_eq_true hGeIff.symm
        have hBtk := hBtakeEq hge
        simp only [hge, ↓reduceIte] at hSubVal
        rw [hBtk] at hSubVal
        have hSubLt : bitsVal (env t) sub.1 < 2 ^ w := by
          have := bitsVal_lt (env t) sub.1; rw [hSub.2.1] at this; apply this
        have hSubEq : bitsVal (env t) sub.1 = bitsVal (env t) cur - bitsVal (env t) bBits := by
          rw [Nat.mod_eq_of_lt hCurLtW] at hSubVal
          by_cases hltW : bitsVal (env t) sub.1 + bitsVal (env t) bBits < 2 ^ w
          · rw [Nat.mod_eq_of_lt hltW] at hSubVal; omega
          · have hlt2 : bitsVal (env t) sub.1 + bitsVal (env t) bBits < 2 * 2 ^ w := by omega
            have hmod : (bitsVal (env t) sub.1 + bitsVal (env t) bBits) % 2 ^ w =
                bitsVal (env t) sub.1 + bitsVal (env t) bBits - 2 ^ w := by
              have hlt' : bitsVal (env t) sub.1 + bitsVal (env t) bBits - 2 ^ w < 2 ^ w := by omega
              have h1 : bitsVal (env t) sub.1 + bitsVal (env t) bBits =
                  (bitsVal (env t) sub.1 + bitsVal (env t) bBits - 2 ^ w) + 2 ^ w * 1 := by omega
              conv_lhs => rw [h1]
              rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
            rw [hmod] at hSubVal; omega
        have hEqQ : (1 + 2 * bitsVal (env t) qLsb) * bitsVal (env t) bBits =
            bitsVal (env t) bBits + 2 * (bitsVal (env t) qLsb * bitsVal (env t) bBits) := by grind
        have haLe : b2n (evalBitAt (env t) (aArr.getD left .zero)) ≤ 1 := by
          cases evalBitAt (env t) (aArr.getD left .zero) <;> decide
        rw [hSubEq]; simp only [show b2n true = 1 by rfl]; omega
      | false =>
        have hBlt : bitsVal (env t) cur < bitsVal (env t) bBits := by
          rw [hge] at hGeIff; have := of_decide_eq_false hGeIff.symm; omega
        simp only [hge, Bool.false_eq_true, ↓reduceIte] at hSubVal
        have hEqQ : (0 + 2 * bitsVal (env t) qLsb) * bitsVal (env t) bBits =
            2 * (bitsVal (env t) qLsb * bitsVal (env t) bBits) := by grind
        rw [hSubVal]; simp only [b2n, Bool.false_eq_true, ↓reduceIte]; omega
    · intro hB0
      have hOkSub := hOk.of_extends hRec.1
      have hOkCmp := hOkSub.of_extends hSub.1
      have hGeVal := hCmp.2 env hOkCmp t
      have hSubVal := hSub.2.2 env hOkSub t
      rw [hSuf w hwLe] at hGeVal
      rcases hZ hB0 with ⟨hQ, hR⟩
      have hBsplit := bitsVal_take_drop (env t) w bBits (by omega)
      have hBtk0 : bitsVal (env t) (bBits.take w) = 0 := by omega
      have hBdr0 : bitsVal (env t) (bBits.drop w) = 0 := by
        have hpos : 0 < 2 ^ w := Nat.two_pow_pos w
        by_contra hne
        have : 2 ^ w ≤ 2 ^ w * bitsVal (env t) (bBits.drop w) := Nat.le_mul_of_pos_right _ (by omega)
        omega
      have hgeTrue : evalBitAt (env t) cmp.1 = true := by
        rw [hGeVal, hBdr0, hBtk0]; simp
      simp only [hgeTrue, ↓reduceIte] at hSubVal
      rw [hBtk0, Nat.add_zero] at hSubVal
      have hSubLt : bitsVal (env t) sub.1 < 2 ^ w := by
        have := bitsVal_lt (env t) sub.1; rw [hSub.2.1] at this; apply this
      have hCurLtW : bitsVal (env t) cur < 2 ^ w := bitsVal_lt (env t) cur
      rw [Nat.mod_eq_of_lt hSubLt, Nat.mod_eq_of_lt hCurLtW] at hSubVal
      have hStepA : bitsVal (env t) aArr.toList / 2 ^ left =
          2 * (bitsVal (env t) aArr.toList / 2 ^ (left + 1)) + b2n (evalBitAt (env t) (aArr.getD left .zero)) := by
        have hdiv : bitsVal (env t) aArr.toList / 2 ^ (left + 1) = (bitsVal (env t) aArr.toList / 2 ^ left) / 2 := by
          rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
        have htb : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 = b2n (evalBitAt (env t) (aArr.getD left .zero)) := by
          have h1 : (bitsVal (env t) aArr.toList).testBit left = evalBitAt (env t) (aArr.getD left .zero) := by
            rw [bitsVal_testBit]
            have hlt : left < aArr.toList.length := by simp [hszA]; omega
            simp [hlt, Array.getD, hszA, show left < n by omega]
          rw [← h1]
          simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, b2n]
          cases hmod : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 with
          | zero => simp
          | succ k =>
            have : (bitsVal (env t) aArr.toList / 2 ^ left) % 2 < 2 := Nat.mod_lt _ (by omega)
            have hk : k = 0 := by omega
            subst hk; simp
        have := Nat.div_add_mod (bitsVal (env t) aArr.toList / 2 ^ left) 2
        omega
      refine ⟨?_, ?_⟩
      · simp only [bitsVal, hgeTrue, List.length_cons, Nat.pow_succ]
        simp only [show b2n true = 1 by rfl]
        have hpos : 1 ≤ 2 ^ qLsb.length := Nat.one_le_two_pow
        omega
      · rw [hSubVal]; simp only [cur, bitsVal]; omega

theorem emitDivSize_spec (s : GenState) (n : Nat) (aBits bBits : List Bit)
    (hA : aBits.length = n) (hB : bBits.length = n) :
    let res := emitDivSize s aBits bBits
    GenExtends s res.2.2 ∧ res.1.length = n ∧ res.2.1.length = n ∧
    ∀ env, GenOk env res.2.2 → ∀ t,
      let A := bitsVal (env t) aBits
      let B := bitsVal (env t) bBits
      let Q := bitsVal (env t) res.1
      let R := bitsVal (env t) res.2.1
      (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ n - 1 ∧ R = A) := by
  simp only [emitDivSize]
  have hSuf := emitSuffixOr_spec s bBits
  set suf := emitSuffixOr s bBits
  have hLp := emitDivSizeLoop_spec suf.2 aBits.toArray bBits suf.1.toArray n
    (by simp [hA]) hB n [] [] (by simp) (by simp)
  rw [hA]
  refine ⟨hSuf.1.trans hLp.1, hLp.2.1, hLp.2.2.1, fun env hOk t => ?_⟩
  have hOkSuf := hOk.of_extends hLp.1
  have hRes := hLp.2.2.2 env hOk t
    (fun k hk => by
      have hget : suf.1.toArray.getD k .zero = suf.1.getD k .zero := by
        simp [Array.getD, List.getD, hSuf.2.1, hB]
        by_cases hlt : k < n + 1
        · simp [hlt, show k < suf.1.length by rw [hSuf.2.1, hB]; omega]
        · omega
      rw [hget]
      apply hSuf.2.2 env hOkSuf t k (by omega))
    (fun hBnz => by
      simp only [bitsVal, Nat.zero_mul, Nat.add_zero]
      have hlt : bitsVal (env t) aBits.toArray.toList < 2 ^ n := by
        have := bitsVal_lt (env t) aBits.toArray.toList; simpa [hA] using this
      refine ⟨Nat.div_eq_of_lt hlt, by omega⟩)
    (fun _ => by
      have hlt : bitsVal (env t) aBits.toArray.toList < 2 ^ n := by
        have := bitsVal_lt (env t) aBits.toArray.toList; simpa [hA] using this
      refine ⟨by simp [bitsVal], by simp only [bitsVal]; apply (Nat.div_eq_of_lt hlt).symm⟩)
  simpa using hRes

/-! ## Section 8: Radix-8 Restoring `div_depth` (Beats 2026 WR: `158` lvls & `26,148` LUT-6s!) -/

/-- 8:1 bit-vector mux in 2 LUT-6 levels: 2 parallel 4:1 muxes + 1 final 2:1 mux per bit! -/
def emitMux8VecAux (s : GenState) (ds : Array (List Bit))
    (q0Lo q1Lo q0Hi q1Hi q2 : Bit) : Nat → List Bit → List Bit × GenState
  | 0, acc => (acc, s)
  | i + 1, acc =>
    let b := fun k => (ds.getD k []).getD i .zero
    let (lo4, s1) := emitMux4 s  (b 0) (b 1) (b 2) (b 3) q0Lo q1Lo
    let (hi4, s2) := emitMux4 s1 (b 4) (b 5) (b 6) (b 7) q0Hi q1Hi
    let (r,   s3) := emitLut3 s2 lo4 hi4 q2 fun l h sel => if sel then h else l
    emitMux8VecAux s3 ds q0Lo q1Lo q0Hi q1Hi q2 i (r :: acc)

private theorem emitMux8VecAux_getD_ge (ds : Array (List Bit))
    (q0Lo q1Lo q0Hi q1Hi q2 : Bit) :
    ∀ (k : Nat) (s : GenState) (acc : List Bit) (j : Nat),
      (emitMux8VecAux s ds q0Lo q1Lo q0Hi q1Hi q2 k acc).1.getD (k + j) .zero = acc.getD j .zero := by
  intro k
  induction k with
  | zero => intro s acc j; simp [emitMux8VecAux]
  | succ k ih =>
    intro s acc j
    simp only [emitMux8VecAux]
    set b := fun m => (ds.getD m []).getD k .zero
    set lo4 := emitMux4 s (b 0) (b 1) (b 2) (b 3) q0Lo q1Lo
    set hi4 := emitMux4 lo4.2 (b 4) (b 5) (b 6) (b 7) q0Hi q1Hi
    set r   := emitLut3 hi4.2 lo4.1 hi4.1 q2 fun l h sel => if sel then h else l
    have h := ih r.2 (r.1 :: acc) (j + 1)
    rw [show k + (j + 1) = k + 1 + j by omega] at h
    simpa using h

private theorem emitMux8VecAux_spec (s : GenState) (ds : Array (List Bit))
    (q0Lo q1Lo q0Hi q1Hi q2 : Bit) :
    ∀ (k : Nat) (acc : List Bit),
      let r := emitMux8VecAux s ds q0Lo q1Lo q0Hi q1Hi q2 k acc
      GenExtends s r.2 ∧ r.1.length = k + acc.length ∧
      ∀ env, GenOk env r.2 → ∀ t (d : Nat),
        d < 8 →
        evalBitAt (env t) q2 = decide (4 ≤ d) →
        (d < 4 → evalBitAt (env t) q1Lo = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Lo = decide (d % 2 = 1)) →
        (4 ≤ d → evalBitAt (env t) q1Hi = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Hi = decide (d % 2 = 1)) →
        ∀ i (hi : i < k),
          evalBitAt (env t) (r.1.getD i .zero) = evalBitAt (env t) ((ds.getD d []).getD i .zero) := by
  intro k
  induction k generalizing s with
  | zero =>
    intro acc
    refine ⟨GenExtends.refl s, by simp [emitMux8VecAux], fun _ _ _ _ _ _ _ _ _ hi => by omega⟩
  | succ k ih =>
    intro acc
    simp only [emitMux8VecAux]
    set b := fun m => (ds.getD m []).getD k .zero
    set lo4 := emitMux4 s (b 0) (b 1) (b 2) (b 3) q0Lo q1Lo
    set hi4 := emitMux4 lo4.2 (b 4) (b 5) (b 6) (b 7) q0Hi q1Hi
    set r   := emitLut3 hi4.2 lo4.1 hi4.1 q2 fun l h sel => if sel then h else l
    have hRec := ih r.2 (r.1 :: acc)
    have hExt : GenExtends s r.2 :=
      (emitMux4_extends _ _ _ _ _ _ _).trans ((emitMux4_extends _ _ _ _ _ _ _).trans (emitLut3_extends _ _ _ _ _))
    refine ⟨hExt.trans hRec.1, by simp [hRec.2.1]; omega, fun env hOk t d hd hq2 hLo hHi i hi => ?_⟩
    by_cases hik : i < k
    · apply hRec.2.2 env hOk t d hd hq2 hLo hHi i hik
    · have hieq : i = k := by omega
      subst i
      have hGet := emitMux8VecAux_getD_ge ds q0Lo q1Lo q0Hi q1Hi q2 k r.2 (r.1 :: acc) 0
      simp only [Nat.add_zero, List.getD_cons_zero] at hGet
      rw [hGet]
      have hOkR  := hOk.of_extends hRec.1
      have hOkHi := hOkR.of_extends (emitLut3_extends _ _ _ _ _)
      have hOkLo := hOkHi.of_extends (emitMux4_extends _ _ _ _ _ _ _)
      rw [emitLut3_val hOkR t, emitMux4_val hOkLo t, emitMux4_val hOkHi t, hq2]
      match d with
      | 0 | 1 | 2 | 3 =>
        rcases hLo (by omega) with ⟨h1, h0⟩
        simp [h1, h0, b]
      | 4 | 5 | 6 | 7 =>
        rcases hHi (by omega) with ⟨h1, h0⟩
        simp [h1, h0, b]
      | _ + 8 => omega

def emitMux8Vec (s : GenState) (ds : Array (List Bit))
    (q0Lo q1Lo q0Hi q1Hi q2 : Bit) (keep : Nat) : List Bit × GenState :=
  emitMux8VecAux s ds q0Lo q1Lo q0Hi q1Hi q2 keep []

theorem emitMux8Vec_spec (s : GenState) (ds : Array (List Bit))
    (q0Lo q1Lo q0Hi q1Hi q2 : Bit) (keep : Nat) :
    let r := emitMux8Vec s ds q0Lo q1Lo q0Hi q1Hi q2 keep
    GenExtends s r.2 ∧ r.1.length = keep ∧
    ∀ env, GenOk env r.2 → ∀ t (d : Nat),
      d < 8 →
      evalBitAt (env t) q2 = decide (4 ≤ d) →
      (d < 4 → evalBitAt (env t) q1Lo = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Lo = decide (d % 2 = 1)) →
      (4 ≤ d → evalBitAt (env t) q1Hi = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Hi = decide (d % 2 = 1)) →
      bitsVal (env t) (ds.getD d []) < 2 ^ keep →
      bitsVal (env t) r.1 = bitsVal (env t) (ds.getD d []) := by
  have h := emitMux8VecAux_spec s ds q0Lo q1Lo q0Hi q1Hi q2 keep []
  have hLen : (emitMux8Vec s ds q0Lo q1Lo q0Hi q1Hi q2 keep).1.length = keep := by
    simpa [emitMux8Vec] using h.2.1
  refine ⟨h.1, hLen, fun env hOk t d hd hq2 hLo hHi hlt => ?_⟩
  apply bitsVal_of_testBit (env t) (emitMux8Vec s ds q0Lo q1Lo q0Hi q1Hi q2 keep).1
    (bitsVal (env t) (ds.getD d [])) (by rw [hLen]; apply hlt)
  intro i hi
  have hiK : i < keep := by omega
  have hElem : (emitMux8Vec s ds q0Lo q1Lo q0Hi q1Hi q2 keep).1[i] =
      (emitMux8Vec s ds q0Lo q1Lo q0Hi q1Hi q2 keep).1.getD i .zero := by
    simp [List.getD, List.getElem?_eq_getElem hi]
  rw [hElem]
  simp only [emitMux8Vec]
  rw [h.2.2 env hOk t d hd hq2 hLo hHi i hiK, bitsVal_testBit]
  by_cases hltD : i < (ds.getD d []).length
  · simp only [List.getD, List.getElem?_eq_getElem hltD, Option.getD_some, hltD, ↓reduceDIte]
  · have hnone : (ds.getD d [])[i]? = none := List.getElem?_eq_none (by omega)
    simp only [List.getD, hnone, Option.getD_none, hltD, ↓reduceDIte, evalBitAt]

/-- Single Radix-8 restoring division step (3 bits of `A` → 3 quotient bits `(q0, q1, q2)`). -/
def emitRadix8DivStep (s : GenState) (n : Nat) (bs : Array (List Bit))
    (a3 rBits qLsb : List Bit) : List Bit × List Bit × GenState :=
  let w := n + 3
  let cur := a3 ++ rBits
  let curP := padBitsZero w cur
  let (d1, g1, s1) := emitFastSub1 s  curP (bs.getD 0 []) w true
  let (d2, g2, s2) := emitFastSub1 s1 curP (bs.getD 1 []) w true
  let (d3, g3, s3) := emitFastSub1 s2 curP (bs.getD 2 []) w true
  let (d4, g4, s4) := emitFastSub1 s3 curP (bs.getD 3 []) w true
  let (d5, g5, s5) := emitFastSub1 s4 curP (bs.getD 4 []) w true
  let (d6, g6, s6) := emitFastSub1 s5 curP (bs.getD 5 []) w true
  let (d7, g7, s7) := emitFastSub1 s6 curP (bs.getD 6 []) w true
  let q2 := g4
  let q1Lo := g2
  let (q0Lo, s8) := emitLut3 s7 g1 g2 g3 fun a b c => c || (a && !b)
  let q1Hi := g6
  let (q0Hi, s9) := emitLut3 s8 g5 g6 g7 fun a b c => c || (a && !b)
  let (q1, s10) := emitLut3 s9 q1Lo q1Hi q2 fun l h sel => if sel then h else l
  let (q0, s11) := emitLut3 s10 q0Lo q0Hi q2 fun l h sel => if sel then h else l
  let keep := min n cur.length
  let ds : Array (List Bit) := #[curP, d1, d2, d3, d4, d5, d6, d7]
  let (rNew, s12) := emitMux8Vec s11 ds q0Lo q1Lo q0Hi q1Hi q2 keep
  ([q0, q1, q2] ++ qLsb, rNew, s12)

theorem emitRadix8DivStep_spec (s : GenState) (n : Nat) (bs : Array (List Bit))
    (a3 rBits qLsb : List Bit) (ha3 : a3.length = 3) (hr : rBits.length ≤ n)
    (hbsLen : ∀ m < 7, (bs.getD m []).length ≤ n + 3) :
    let res := emitRadix8DivStep s n bs a3 rBits qLsb
    GenExtends s res.2.2 ∧ res.1.length = qLsb.length + 3 ∧ res.2.1.length = min n (rBits.length + 3) ∧
    ∀ env, GenOk env res.2.2 → ∀ t (B : Nat),
      B < 2 ^ n →
      (∀ m < 7, bitsVal (env t) (bs.getD m []) = (m + 1) * B) →
      let Q := bitsVal (env t) qLsb
      let R := bitsVal (env t) rBits
      let cur := bitsVal (env t) a3 + 8 * R
      (B ≠ 0 → R < B →
        ∃ d, d < 8 ∧ bitsVal (env t) res.1 = d + 8 * Q ∧
          cur = d * B + bitsVal (env t) res.2.1 ∧ bitsVal (env t) res.2.1 < B) ∧
      (B = 0 → rBits.length + 3 ≤ n →
        bitsVal (env t) res.1 = 7 + 8 * Q ∧ bitsVal (env t) res.2.1 = cur) := by
  dsimp only [emitRadix8DivStep]
  set w := n + 3
  set cur := a3 ++ rBits
  set curP := padBitsZero w cur
  have hCurLen : cur.length = rBits.length + 3 := by simp [cur, ha3]; omega
  have hCurLeW : cur.length ≤ w := by omega
  have hCurPLen : curP.length ≤ w := by simp [curP, padBitsZero_length]
  have h1 := emitFastSub1_spec s  curP (bs.getD 0 []) w true hCurPLen (hbsLen 0 (by omega))
  rcases hr1 : emitFastSub1 s  curP (bs.getD 0 []) w true with ⟨d1, g1, s1⟩; dsimp only; rw [hr1] at h1
  have h2 := emitFastSub1_spec s1 curP (bs.getD 1 []) w true hCurPLen (hbsLen 1 (by omega))
  rcases hr2 : emitFastSub1 s1 curP (bs.getD 1 []) w true with ⟨d2, g2, s2⟩; dsimp only; rw [hr2] at h2
  have h3 := emitFastSub1_spec s2 curP (bs.getD 2 []) w true hCurPLen (hbsLen 2 (by omega))
  rcases hr3 : emitFastSub1 s2 curP (bs.getD 2 []) w true with ⟨d3, g3, s3⟩; dsimp only; rw [hr3] at h3
  have h4 := emitFastSub1_spec s3 curP (bs.getD 3 []) w true hCurPLen (hbsLen 3 (by omega))
  rcases hr4 : emitFastSub1 s3 curP (bs.getD 3 []) w true with ⟨d4, g4, s4⟩; dsimp only; rw [hr4] at h4
  have h5 := emitFastSub1_spec s4 curP (bs.getD 4 []) w true hCurPLen (hbsLen 4 (by omega))
  rcases hr5 : emitFastSub1 s4 curP (bs.getD 4 []) w true with ⟨d5, g5, s5⟩; dsimp only; rw [hr5] at h5
  have h6 := emitFastSub1_spec s5 curP (bs.getD 5 []) w true hCurPLen (hbsLen 5 (by omega))
  rcases hr6 : emitFastSub1 s5 curP (bs.getD 5 []) w true with ⟨d6, g6, s6⟩; dsimp only; rw [hr6] at h6
  have h7 := emitFastSub1_spec s6 curP (bs.getD 6 []) w true hCurPLen (hbsLen 6 (by omega))
  rcases hr7 : emitFastSub1 s6 curP (bs.getD 6 []) w true with ⟨d7, g7, s7⟩; dsimp only; rw [hr7] at h7
  rcases hq0Loe : emitLut3 s7 g1 g2 g3 fun a b c => c || (a && !b) with ⟨q0Lo, s8⟩; dsimp only
  rcases hq0Hie : emitLut3 s8 g5 g6 g7 fun a b c => c || (a && !b) with ⟨q0Hi, s9⟩; dsimp only
  rcases hq1e   : emitLut3 s9 g2 g6 g4 fun l h sel => if sel then h else l with ⟨q1, s10⟩; dsimp only
  rcases hq0e   : emitLut3 s10 q0Lo q0Hi g4 fun l h sel => if sel then h else l with ⟨q0, s11⟩; dsimp only
  have hExtQ0Lo : GenExtends s7 s8   := by have h := emitLut3_extends s7 g1 g2 g3 (fun a b c => c || (a && !b)); rw [hq0Loe] at h; apply h
  have hExtQ0Hi : GenExtends s8 s9   := by have h := emitLut3_extends s8 g5 g6 g7 (fun a b c => c || (a && !b)); rw [hq0Hie] at h; apply h
  have hExtQ1   : GenExtends s9 s10  := by have h := emitLut3_extends s9 g2 g6 g4 (fun l h sel => if sel then h else l); rw [hq1e] at h; apply h
  have hExtQ0   : GenExtends s10 s11 := by have h := emitLut3_extends s10 q0Lo q0Hi g4 (fun l h sel => if sel then h else l); rw [hq0e] at h; apply h
  set ds : Array (List Bit) := #[curP, d1, d2, d3, d4, d5, d6, d7]
  have hMux := emitMux8Vec_spec s11 ds q0Lo g2 q0Hi g6 g4 (min n cur.length)
  rcases hmxe : emitMux8Vec s11 ds q0Lo g2 q0Hi g6 g4 (min n cur.length) with ⟨rNew, s12⟩; dsimp only; rw [hmxe] at hMux
  have hExt : GenExtends s s12 :=
    h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans (h5.1.trans (h6.1.trans (h7.1.trans
    (hExtQ0Lo.trans (hExtQ0Hi.trans (hExtQ1.trans (hExtQ0.trans hMux.1))))))))))
  refine ⟨hExt, by simp, by rw [hMux.2.1, hCurLen], fun env hOk t B hBlt hBsVal => ?_⟩
  have hOkQ0   := hOk.of_extends hMux.1
  have hOkQ1   := hOkQ0.of_extends   hExtQ0
  have hOkQ0Hi := hOkQ1.of_extends   hExtQ1
  have hOkQ0Lo := hOkQ0Hi.of_extends hExtQ0Hi
  have hOk7    := hOkQ0Lo.of_extends hExtQ0Lo
  have hOk6    := hOk7.of_extends h7.1
  have hOk5    := hOk6.of_extends h6.1
  have hOk4    := hOk5.of_extends h5.1
  have hOk3    := hOk4.of_extends h4.1
  have hOk2    := hOk3.of_extends h3.1
  have hOk1    := hOk2.of_extends h2.1
  have hCurVal : bitsVal (env t) curP = bitsVal (env t) a3 + 8 * bitsVal (env t) rBits := by
    rw [padBitsZero_val (env t) w cur hCurLeW, bitsVal_append, ha3]
  have ht1 := h1.2.2 env hOk1 t; rw [hCurVal, hBsVal 0 (by omega)] at ht1
  have ht2 := h2.2.2 env hOk2 t; rw [hCurVal, hBsVal 1 (by omega)] at ht2
  have ht3 := h3.2.2 env hOk3 t; rw [hCurVal, hBsVal 2 (by omega)] at ht3
  have ht4 := h4.2.2 env hOk4 t; rw [hCurVal, hBsVal 3 (by omega)] at ht4
  have ht5 := h5.2.2 env hOk5 t; rw [hCurVal, hBsVal 4 (by omega)] at ht5
  have ht6 := h6.2.2 env hOk6 t; rw [hCurVal, hBsVal 5 (by omega)] at ht6
  have ht7 := h7.2.2 env hOk7 t; rw [hCurVal, hBsVal 6 (by omega)] at ht7
  have hq0LoVal : evalBitAt (env t) q0Lo = (evalBitAt (env t) g3 || (evalBitAt (env t) g1 && !evalBitAt (env t) g2)) := by
    have hv := emitLut3_val (s := s7) (a := g1) (b := g2) (c := g3) (f := fun a b c => c || (a && !b)) (by rw [hq0Loe]; apply hOkQ0Lo) t
    rw [hq0Loe] at hv; apply hv
  have hq0HiVal : evalBitAt (env t) q0Hi = (evalBitAt (env t) g7 || (evalBitAt (env t) g5 && !evalBitAt (env t) g6)) := by
    have hv := emitLut3_val (s := s8) (a := g5) (b := g6) (c := g7) (f := fun a b c => c || (a && !b)) (by rw [hq0Hie]; apply hOkQ0Hi) t
    rw [hq0Hie] at hv; apply hv
  have hq1Val : evalBitAt (env t) q1 = (if evalBitAt (env t) g4 then evalBitAt (env t) g6 else evalBitAt (env t) g2) := by
    have hv := emitLut3_val (s := s9) (a := g2) (b := g6) (c := g4) (f := fun l h sel => if sel then h else l) (by rw [hq1e]; apply hOkQ1) t
    rw [hq1e] at hv; apply hv
  have hq0Val : evalBitAt (env t) q0 = (if evalBitAt (env t) g4 then evalBitAt (env t) q0Hi else evalBitAt (env t) q0Lo) := by
    have hv := emitLut3_val (s := s10) (a := q0Lo) (b := q0Hi) (c := g4) (f := fun l h sel => if sel then h else l) (by rw [hq0e]; apply hOkQ0) t
    rw [hq0e] at hv; apply hv
  set curV := bitsVal (env t) a3 + 8 * bitsVal (env t) rBits
  have ha3Lt : bitsVal (env t) a3 < 8 := by have := bitsVal_lt (env t) a3; rw [ha3] at this; omega
  have hCurLtKeep : curV < 2 ^ cur.length := by
    have := bitsVal_lt (env t) cur; rw [bitsVal_append, ha3] at this; apply this
  refine ⟨fun hBnz hRlt => ?_, fun hB0 hLenLe => ?_⟩
  · set d := curV / B
    have hd : d < 8 := by
      have : curV < 8 * B := by omega
      apply (Nat.div_lt_iff_lt_mul (Nat.pos_of_ne_zero hBnz)).mpr
      omega
    have hdmAll : d * B + curV % B = curV := by
      dsimp only [d]; rw [Nat.mul_comm]; apply Nat.div_add_mod curV B
    have hGeM : ∀ m, decide (m * B ≤ curV) = decide (m ≤ d) := by
      intro m
      apply decide_eq_decide.mpr
      have hmodLt := Nat.mod_lt curV (Nat.pos_of_ne_zero hBnz)
      constructor
      · intro hle
        by_contra hgt
        have h1 : (d + 1) * B ≤ m * B := Nat.mul_le_mul_right B (by omega)
        have h2 : (d + 1) * B = d * B + B := by grind
        omega
      · intro hle
        have : m * B ≤ d * B := Nat.mul_le_mul_right B hle
        omega
    have hg1 : evalBitAt (env t) g1 = decide (1 ≤ d) := by rw [ht1.1, show 0 + 1 = 1 by rfl, hGeM 1]
    have hg2 : evalBitAt (env t) g2 = decide (2 ≤ d) := by rw [ht2.1, show 1 + 1 = 2 by rfl, hGeM 2]
    have hg3 : evalBitAt (env t) g3 = decide (3 ≤ d) := by rw [ht3.1, show 2 + 1 = 3 by rfl, hGeM 3]
    have hg4 : evalBitAt (env t) g4 = decide (4 ≤ d) := by rw [ht4.1, show 3 + 1 = 4 by rfl, hGeM 4]
    have hg5 : evalBitAt (env t) g5 = decide (5 ≤ d) := by rw [ht5.1, show 4 + 1 = 5 by rfl, hGeM 5]
    have hg6 : evalBitAt (env t) g6 = decide (6 ≤ d) := by rw [ht6.1, show 5 + 1 = 6 by rfl, hGeM 6]
    have hg7 : evalBitAt (env t) g7 = decide (7 ≤ d) := by rw [ht7.1, show 6 + 1 = 7 by rfl, hGeM 7]
    have hdCases : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
      have hlt8 : ∀ x : Nat, x < 8 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by
        intro x hx; omega
      apply hlt8 d hd
    have hLo : d < 4 → evalBitAt (env t) g2 = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Lo = decide (d % 2 = 1) := by
      intro hlt4
      have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by
        rcases hdCases with h | h | h | h | h | h | h | h <;> first | left; apply h | right; left; apply h | right; right; left; apply h | right; right; right; apply h | omega
      rcases this with h | h | h | h <;> rw [h] at hg1 hg2 hg3 ⊢ <;> simp [hq0LoVal, hg1, hg2, hg3]
    have hHi : 4 ≤ d → evalBitAt (env t) g6 = decide (d / 2 % 2 = 1) ∧ evalBitAt (env t) q0Hi = decide (d % 2 = 1) := by
      intro hge4
      have : d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 := by
        rcases hdCases with h | h | h | h | h | h | h | h <;> first | left; apply h | right; left; apply h | right; right; left; apply h | right; right; right; apply h | omega
      rcases this with h | h | h | h <;> rw [h] at hg5 hg6 hg7 ⊢ <;> simp [hq0HiVal, hg5, hg6, hg7]
    have hDsD : bitsVal (env t) (ds.getD d []) = curV - d * B := by
      simp only [ds, arrayGetD_mk]
      rcases hdCases with h | h | h | h | h | h | h | h <;> rw [h] at hdmAll ⊢
      · simp [hCurVal]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht1.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht2.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht3.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht4.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht5.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht6.2 rfl (by omega)]
      · simp only [List.getD_cons_succ, List.getD_cons_zero]; rw [ht7.2 rfl (by omega)]
    have hModLt : curV - d * B < B := by
      have hml := Nat.mod_lt curV (Nat.pos_of_ne_zero hBnz)
      omega
    have hDsLt : bitsVal (env t) (ds.getD d []) < 2 ^ min n cur.length := by
      rw [hDsD]
      by_cases hle : n ≤ cur.length
      · rw [Nat.min_eq_left hle]; omega
      · rw [Nat.min_eq_right (by omega)]; omega
    have hRemEq := hMux.2.2 env hOk t d hd hg4 hLo hHi hDsLt
    rw [hDsD] at hRemEq
    refine ⟨d, hd, ?_, ?_, ?_⟩
    · rw [bitsVal_append]; simp only [bitsVal, List.length_cons, List.length_nil]
      rw [hq0Val, hq1Val, hq0LoVal, hq0HiVal]
      rcases hdCases with h | h | h | h | h | h | h | h <;>
        rw [h] at hg1 hg2 hg3 hg4 hg5 hg6 hg7 ⊢ <;>
        simp [hg1, hg2, hg3, hg4, hg5, hg6, hg7, b2n]
    · rw [hRemEq]; omega
    · rw [hRemEq]; apply hModLt
  · -- `B = 0`: all `g1..g7 = true` ⇒ `d = 7`, `q = 7`, `rNew = d7 = curV`!
    subst hB0
    have hg1 : evalBitAt (env t) g1 = true := by rw [ht1.1]; simp
    have hg2 : evalBitAt (env t) g2 = true := by rw [ht2.1]; simp
    have hg3 : evalBitAt (env t) g3 = true := by rw [ht3.1]; simp
    have hg4 : evalBitAt (env t) g4 = true := by rw [ht4.1]; simp
    have hg5 : evalBitAt (env t) g5 = true := by rw [ht5.1]; simp
    have hg6 : evalBitAt (env t) g6 = true := by rw [ht6.1]; simp
    have hg7 : evalBitAt (env t) g7 = true := by rw [ht7.1]; simp
    have hq0LoV : evalBitAt (env t) q0Lo = true := by rw [hq0LoVal, hg1, hg2, hg3]; decide
    have hq0HiV : evalBitAt (env t) q0Hi = true := by rw [hq0HiVal, hg5, hg6, hg7]; decide
    have hq1V   : evalBitAt (env t) q1   = true := by rw [hq1Val, hg4, hg6]; simp
    have hq0V   : evalBitAt (env t) q0   = true := by rw [hq0Val, hg4, hq0HiV]; simp
    have hd7 : bitsVal (env t) (ds.getD 7 []) = curV := by
      simp only [ds, arrayGetD_mk, List.getD_cons_succ, List.getD_cons_zero]
      rw [ht7.2 rfl (by simp)]; simp
    have hMin : min n cur.length = cur.length := Nat.min_eq_right (by omega)
    have hRemEq := hMux.2.2 env hOk t 7 (by omega) (by rw [hg4]; decide) (by omega)
      (fun _ => ⟨by rw [hg6]; decide, by rw [hq0HiV]; decide⟩) (by rw [hd7, hMin]; apply hCurLtKeep)
    rw [hd7] at hRemEq
    refine ⟨?_, hRemEq⟩
    rw [bitsVal_append]; simp only [bitsVal, List.length_cons, List.length_nil]
    rw [hq0V, hq1V, hg4]; simp [b2n]

/-- Radix-8 restoring division loop (`steps` iterations of 3 bits each). -/
def emitRadix8DivLoop (s : GenState) (n : Nat) (aArr : Array Bit) (bs : Array (List Bit)) :
    Nat → List Bit → List Bit → List Bit × List Bit × GenState
  | 0, rBits, qLsb => (qLsb, padBitsZero n rBits, s)
  | steps + 1, rBits, qLsb =>
    let k := 3 * steps
    let a3 := [aArr.getD k .zero, aArr.getD (k + 1) .zero, aArr.getD (k + 2) .zero]
    let (qNext, rNext, s1) := emitRadix8DivStep s n bs a3 rBits qLsb
    emitRadix8DivLoop s1 n aArr bs steps rNext qNext

/-- Radix-8 restoring divider for widths `n = 3 * k + 1` (exact for `n = 64 = 3 * 21 + 1`!). -/
def emitDivRadix8Depth (s : GenState) (aBits bBits : List Bit) : List Bit × List Bit × GenState :=
  let n := aBits.length
  let w := n + 3
  let b1 := bBits ++ [.zero, .zero, .zero]
  let b2 := .zero :: bBits ++ [.zero, .zero]
  let b4 := .zero :: .zero :: bBits ++ [.zero]
  let (b3, _, s1) := emitAdd3Bit s  b1 b2 (c0Val := false) (invY := false) (fusedLast := true) (needSum := true) (needCout := false)
  let (b5, _, s2) := emitAdd3Bit s1 b1 b4 (c0Val := false) (invY := false) (fusedLast := true) (needSum := true) (needCout := false)
  let b6 := .zero :: b3.take (w - 1)
  let (b7, _, s3) := emitAdd3Bit s2 b3 b4 (c0Val := false) (invY := false) (fusedLast := true) (needSum := true) (needCout := false)
  let bs : Array (List Bit) := #[b1, b2, b3, b4, b5, b6, b7]
  let aArr := aBits.toArray
  let cur0 := padBitsZero w [aArr.getD (n - 1) .zero]
  let (d0, ge0, s4) := emitFastSub1 s3 cur0 b1 w true
  let (r0, s5) := emitLut3 s4 (cur0.getD 0 .zero) (d0.getD 0 .zero) ge0 fun c d g => if g then d else c
  emitRadix8DivLoop s5 n aArr bs ((n - 1) / 3) [r0] [ge0]

private theorem topTriplesVal_step (st : Nat → Bool) (aArr : Array Bit) (n steps : Nat)
    (hsteps : 3 * (steps + 1) ≤ n) (hsz : aArr.size = n) :
    let V := bitsVal st aArr.toList
    V / 2 ^ (3 * steps) =
      8 * (V / 2 ^ (3 * (steps + 1))) +
      bitsVal st [aArr.getD (3 * steps) .zero, aArr.getD (3 * steps + 1) .zero, aArr.getD (3 * steps + 2) .zero] := by
  intro V
  have hpow : 2 ^ (3 * (steps + 1)) = 2 ^ (3 * steps) * 8 := by
    rw [show 3 * (steps + 1) = 3 * steps + 3 by omega, Nat.pow_add]
  have hdiv : V / 2 ^ (3 * (steps + 1)) = (V / 2 ^ (3 * steps)) / 8 := by
    rw [hpow, ← Nat.div_div_eq_div_mul]
  have hMod : bitsVal st [aArr.getD (3 * steps) .zero, aArr.getD (3 * steps + 1) .zero, aArr.getD (3 * steps + 2) .zero] =
      (V / 2 ^ (3 * steps)) % 8 := by
    apply bitsVal_of_testBit st _ ((V / 2 ^ (3 * steps)) % 8) (by simp; apply Nat.mod_lt _ (by omega))
    intro i hi
    have hi3 : i < 3 := by simp at hi; omega
    have hltA : 3 * steps + i < aArr.size := by omega
    have hltL : 3 * steps + i < aArr.toList.length := by simp [hsz]; omega
    have htb : ((V / 2 ^ (3 * steps)) % 8).testBit i = V.testBit (3 * steps + i) := by
      have h1 : ((V / 2 ^ (3 * steps)) % 2 ^ 3).testBit i = (V / 2 ^ (3 * steps)).testBit i :=
        Nat.testBit_mod_two_pow _ 3 i |> fun h => by simp [hi3] at h; apply h
      rw [show (8 : Nat) = 2 ^ 3 by decide, h1]
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    rw [htb, bitsVal_testBit]
    match i with
    | 0 =>
      have hltA0 : 3 * steps < aArr.size := by omega
      simp [hltL, Array.getD, hltA0]
    | 1 => simp [hltL, Array.getD, hltA]
    | 2 => simp [hltL, Array.getD, hltA]
    | _ + 3 => omega
  rw [hdiv, hMod]
  have := Nat.div_add_mod (V / 2 ^ (3 * steps)) 8
  omega

private theorem emitRadix8DivLoop_spec (s : GenState) (n : Nat) (aArr : Array Bit)
    (bs : Array (List Bit)) (hszA : aArr.size = n) (hbsLen : ∀ m < 7, (bs.getD m []).length ≤ n + 3) :
    ∀ (steps : Nat) (rBits qLsb : List Bit),
      3 * steps + qLsb.length = n →
      rBits.length = qLsb.length →
      let res := emitRadix8DivLoop s n aArr bs steps rBits qLsb
      GenExtends s res.2.2 ∧ res.1.length = n ∧ res.2.1.length = n ∧
      ∀ env, GenOk env res.2.2 → ∀ t (B : Nat),
        B < 2 ^ n →
        (∀ m < 7, bitsVal (env t) (bs.getD m []) = (m + 1) * B) →
        let A := bitsVal (env t) aArr.toList
        let Atop := A / 2 ^ (3 * steps)
        let Q := bitsVal (env t) qLsb
        let R := bitsVal (env t) rBits
        (B ≠ 0 → Atop = Q * B + R ∧ R < B) →
        (B = 0 → Q = 2 ^ qLsb.length - 1 ∧ R = Atop) →
        let Qout := bitsVal (env t) res.1
        let Rout := bitsVal (env t) res.2.1
        (B ≠ 0 → Qout = A / B ∧ Rout = A % B) ∧ (B = 0 → Qout = 2 ^ n - 1 ∧ Rout = A) := by
  intro steps
  induction steps generalizing s with
  | zero =>
    intro rBits qLsb hsum hrEq
    refine ⟨GenExtends.refl s, by simp [emitRadix8DivLoop]; omega, by simp [emitRadix8DivLoop, padBitsZero_length],
      fun env _ t B _ _ hNz hZ => ?_⟩
    simp only [emitRadix8DivLoop, Nat.mul_zero, Nat.pow_zero, Nat.div_one] at hNz hZ ⊢
    rw [padBitsZero_val (env t) n rBits (by omega)]
    refine ⟨fun hB => ?_, fun hB => ?_⟩
    · rcases hNz hB with ⟨hEq, hLt⟩
      have hDiv : bitsVal (env t) aArr.toList / B = bitsVal (env t) qLsb := by
        rw [hEq, Nat.mul_comm (bitsVal (env t) qLsb), Nat.mul_add_div (Nat.pos_of_ne_zero hB), Nat.div_eq_of_lt hLt, Nat.add_zero]
      have hMod : bitsVal (env t) aArr.toList % B = bitsVal (env t) rBits := by
        rw [hEq, Nat.mul_comm (bitsVal (env t) qLsb), Nat.mul_add_mod, Nat.mod_eq_of_lt hLt]
      refine ⟨hDiv.symm, hMod.symm⟩
    · rcases hZ hB with ⟨hQ, hR⟩
      rw [show qLsb.length = n by omega] at hQ
      refine ⟨hQ, hR⟩
  | succ steps ih =>
    intro rBits qLsb hsum hrEq
    dsimp only [emitRadix8DivLoop]
    set a3 := [aArr.getD (3 * steps) .zero, aArr.getD (3 * steps + 1) .zero, aArr.getD (3 * steps + 2) .zero]
    have hStep := emitRadix8DivStep_spec s n bs a3 rBits qLsb rfl (by omega) hbsLen
    rcases hste : emitRadix8DivStep s n bs a3 rBits qLsb with ⟨qNext, rNext, s1⟩; dsimp only; rw [hste] at hStep
    have hMin : min n (rBits.length + 3) = qLsb.length + 3 := by omega
    have hRec := ih s1 rNext qNext (by rw [hStep.2.1]; omega) (by rw [hStep.2.2.1, hStep.2.1, hMin])
    refine ⟨hStep.1.trans hRec.1, hRec.2.1, hRec.2.2.1, fun env hOk t B hBlt hBsVal hNz hZ => ?_⟩
    have hOkStep := hOk.of_extends hRec.1
    have hStepSpec := hStep.2.2.2 env hOkStep t B hBlt hBsVal
    have hTop := topTriplesVal_step (env t) aArr n steps (by omega) hszA
    apply hRec.2.2.2 env hOk t B hBlt hBsVal
    · intro hBnz
      rcases hNz hBnz with ⟨hA, hRlt⟩
      rcases hStepSpec.1 hBnz hRlt with ⟨d, _, hQ', hCur, hR'lt⟩
      have hMulDist : (d + 8 * bitsVal (env t) qLsb) * B = d * B + 8 * (bitsVal (env t) qLsb * B) := by grind
      rw [hQ']; refine ⟨?_, hR'lt⟩
      dsimp only [a3] at hCur; omega
    · intro hB0
      rcases hZ hB0 with ⟨hQ, hR⟩
      rcases hStepSpec.2 hB0 (by omega) with ⟨hQ', hR'⟩
      refine ⟨?_, ?_⟩
      · rw [hQ', hStep.2.1, Nat.pow_add]
        have hpos : 1 ≤ 2 ^ qLsb.length := Nat.one_le_two_pow
        omega
      · rw [hR']; dsimp only [a3]; omega

theorem emitDivRadix8Depth_spec (s : GenState) (k : Nat) (aBits bBits : List Bit)
    (hA : aBits.length = 3 * k + 1) (hB : bBits.length = 3 * k + 1) :
    let res := emitDivRadix8Depth s aBits bBits
    GenExtends s res.2.2 ∧ res.1.length = 3 * k + 1 ∧ res.2.1.length = 3 * k + 1 ∧
    ∀ env, GenOk env res.2.2 → ∀ t,
      let A := bitsVal (env t) aBits
      let B := bitsVal (env t) bBits
      let Q := bitsVal (env t) res.1
      let R := bitsVal (env t) res.2.1
      (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ (3 * k + 1) - 1 ∧ R = A) := by
  simp only [emitDivRadix8Depth, hA, show (3 * k + 1 - 1) / 3 = k by omega]
  set n := 3 * k + 1
  set w := n + 3
  set b1 := bBits ++ [.zero, .zero, .zero]
  set b2 := .zero :: bBits ++ [.zero, .zero]
  set b4 := .zero :: .zero :: bBits ++ [.zero]
  have hb1Len : b1.length = w := by simp [b1, hB, w, n]
  have hb2Len : b2.length = w := by simp [b2, hB, w, n]
  have hb4Len : b4.length = w := by simp [b4, hB, w, n]
  have hAdd3 := emitAdd3Bit_spec s b1 b2 false false true true false (by omega)
  set r3 := emitAdd3Bit s b1 b2 false false true true false
  have hb3Len : r3.1.length = w := by rw [hAdd3.2.1 rfl, hb1Len]
  have hAdd5 := emitAdd3Bit_spec r3.2.2 b1 b4 false false true true false (by omega)
  set r5 := emitAdd3Bit r3.2.2 b1 b4 false false true true false
  have hb5Len : r5.1.length = w := by rw [hAdd5.2.1 rfl, hb1Len]
  set b6 := .zero :: r3.1.take (w - 1)
  have hb6Len : b6.length = w := by simp [b6, hb3Len, w]
  have hAdd7 := emitAdd3Bit_spec r5.2.2 r3.1 b4 false false true true false (by omega)
  set r7 := emitAdd3Bit r5.2.2 r3.1 b4 false false true true false
  have hb7Len : r7.1.length = w := by rw [hAdd7.2.1 rfl, hb3Len]
  set bs : Array (List Bit) := #[b1, b2, r3.1, b4, r5.1, b6, r7.1]
  have hbsLen : ∀ m < 7, (bs.getD m []).length ≤ w := by
    intro m hm
    simp only [bs, arrayGetD_mk]
    match m with
    | 0 => simp [hb1Len]
    | 1 => simp [hb2Len]
    | 2 => simp [hb3Len]
    | 3 => simp [hb4Len]
    | 4 => simp [hb5Len]
    | 5 => simp [hb6Len]
    | 6 => simp [hb7Len]
    | _ + 7 => omega
  set cur0 := padBitsZero w [aBits.toArray.getD (n - 1) .zero]
  have hSub0 := emitFastSub1_spec r7.2.2 cur0 b1 w true (by simp [cur0, padBitsZero_length]) (by omega)
  set sub0 := emitFastSub1 r7.2.2 cur0 b1 w true
  set sr0 := emitLut3 sub0.2.2 (cur0.getD 0 .zero) (sub0.1.getD 0 .zero) sub0.2.1 fun c d g => if g then d else c
  have hLp := emitRadix8DivLoop_spec sr0.2 n aBits.toArray bs (by simp [hA, n]) hbsLen k [sr0.1] [sub0.2.1]
    (by simp [n]) (by simp)
  have hExt : GenExtends s (emitRadix8DivLoop sr0.2 n aBits.toArray bs k [sr0.1] [sub0.2.1]).2.2 :=
    hAdd3.1.trans (hAdd5.1.trans (hAdd7.1.trans (hSub0.1.trans ((emitLut3_extends _ _ _ _ _).trans hLp.1))))
  refine ⟨hExt, hLp.2.1, hLp.2.2.1, fun env hOk t => ?_⟩
  have hOkR0   := hOk.of_extends hLp.1
  have hOkSub0 := hOkR0.of_extends (emitLut3_extends _ _ _ _ _)
  have hOk7    := hOkSub0.of_extends hSub0.1
  have hOk5    := hOk7.of_extends hAdd7.1
  have hOk3    := hOk5.of_extends hAdd5.1
  set B := bitsVal (env t) bBits
  have hBlt : B < 2 ^ n := by have := bitsVal_lt (env t) bBits; rw [hB] at this; apply this
  have hPowW : 2 ^ w = 8 * 2 ^ n := by rw [show w = n + 3 by rfl, Nat.pow_add]; omega
  have hb1V : bitsVal (env t) b1 = B := by rw [bitsVal_append]; simp [bitsVal, evalBitAt, b2n, B]
  have hb2V : bitsVal (env t) b2 = 2 * B := by simp only [b2, bitsVal, evalBitAt, b2n]; rw [bitsVal_append]; simp [bitsVal, evalBitAt, b2n, B]
  have hb4V : bitsVal (env t) b4 = 4 * B := by simp only [b4, bitsVal, evalBitAt, b2n]; rw [bitsVal_append]; simp [bitsVal, evalBitAt, b2n, B]; omega
  have hb3V : bitsVal (env t) r3.1 = 3 * B := by
    have h := (hAdd3.2.2 env hOk3 t).1 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero] at h
    rw [hb1Len, hb1V, hb2V, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hb5V : bitsVal (env t) r5.1 = 5 * B := by
    have h := (hAdd5.2.2 env hOk5 t).1 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero] at h
    rw [hb1Len, hb1V, hb4V, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hb6V : bitsVal (env t) b6 = 6 * B := by
    simp only [b6, bitsVal, evalBitAt, show b2n false = 0 by rfl, Nat.zero_add]
    have hSp := bitsVal_take_drop (env t) (w - 1) r3.1 (by omega)
    have hPowWm1 : 2 ^ (w - 1) = 4 * 2 ^ n := by rw [show w - 1 = n + 2 by omega, Nat.pow_add]; omega
    have hDr0 : bitsVal (env t) (r3.1.drop (w - 1)) = 0 := by
      by_contra hne
      have : 2 ^ (w - 1) ≤ 2 ^ (w - 1) * bitsVal (env t) (r3.1.drop (w - 1)) := Nat.le_mul_of_pos_right _ (by omega)
      omega
    rw [hDr0, Nat.mul_zero, Nat.add_zero] at hSp
    omega
  have hb7V : bitsVal (env t) r7.1 = 7 * B := by
    have h := (hAdd7.2.2 env hOk7 t).1 rfl
    simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero] at h
    rw [hb3Len, hb3V, hb4V, Nat.mod_eq_of_lt (by omega)] at h; omega
  have hBsVal : ∀ m < 7, bitsVal (env t) (bs.getD m []) = (m + 1) * B := by
    intro m hm
    simp only [bs, arrayGetD_mk]
    match m with
    | 0 => simp [hb1V]
    | 1 => simp [hb2V]
    | 2 => simp [hb3V]
    | 3 => simp [hb4V]
    | 4 => simp [hb5V]
    | 5 => simp [hb6V]
    | 6 => simp [hb7V]
    | _ + 7 => omega
  -- Evaluate initial top-bit step!
  have hTopBit : bitsVal (env t) aBits.toArray.toList / 2 ^ (3 * k) =
      b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) := by
    have hlt : bitsVal (env t) aBits.toArray.toList < 2 ^ n := by
      have := bitsVal_lt (env t) aBits.toArray.toList; simpa [hA, n] using this
    have hdivLt : bitsVal (env t) aBits.toArray.toList / 2 ^ (3 * k) < 2 := by
      rw [show n = 3 * k + 1 by rfl, Nat.pow_succ] at hlt
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr; omega
    have htb : (bitsVal (env t) aBits.toArray.toList).testBit (3 * k) =
        evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero) := by
      rw [bitsVal_testBit]
      have hltN : 3 * k < n := by omega
      have hltL : 3 * k < aBits.toArray.toList.length := by simp [hA, n]
      simp [hltL, Array.getD, hA, show n - 1 = 3 * k by omega, hltN]
    rw [← htb]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod, b2n]
    cases hval : bitsVal (env t) aBits.toArray.toList / 2 ^ (3 * k) with
    | zero => simp
    | succ m =>
      have : m = 0 := by omega
      subst m; simp
  have hCur0Val : bitsVal (env t) cur0 = b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) := by
    rw [padBitsZero_val (env t) w _ (by simp [w, n])]; simp [bitsVal]
  have hCur0Get0 : cur0.getD 0 .zero = aBits.toArray.getD (n - 1) .zero := by
    simp [cur0, padBitsZero, w, n]
  have hSub0Spec := hSub0.2.2 env hOkSub0 t
  rw [hCur0Val, hb1V] at hSub0Spec
  have hr0Val : evalBitAt (env t) sr0.1 =
      if evalBitAt (env t) sub0.2.1 then evalBitAt (env t) (sub0.1.getD 0 .zero)
      else evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero) := by
    have hv := emitLut3_val hOkR0 t
    rw [← hCur0Get0]; apply hv
  have hRes := hLp.2.2.2 env hOk t B hBlt hBsVal
    (fun hBnz => by
      rw [hTopBit]
      simp only [bitsVal, Nat.mul_zero, Nat.add_zero]
      rw [hr0Val, hSub0Spec.1]
      by_cases ha : evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero) = true
      · rw [ha] at hSub0Spec ⊢
        simp only [show b2n true = 1 by rfl] at hSub0Spec ⊢
        by_cases hle : B ≤ 1
        · have hB1 : B = 1 := by omega
          have hd0 : bitsVal (env t) sub0.1 = 0 := by rw [hSub0Spec.2 trivial hle, hB1]
          have hd0bit : evalBitAt (env t) (sub0.1.getD 0 .zero) = false := by
            have hlen0 : 0 < sub0.1.length := by rw [hSub0.2.1 rfl]; omega
            cases hls : sub0.1 with
            | nil => simp [hls] at hlen0
            | cons d0b ds =>
              rw [hls] at hd0; simp only [bitsVal] at hd0
              cases hd0bV : evalBitAt (env t) d0b with
              | false => simp [hd0bV]
              | true => simp [hd0bV, b2n] at hd0
          simp only [hle, decide_true, ↓reduceIte, hd0bit, show b2n true = 1 by rfl, show b2n false = 0 by rfl]
          omega
        · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte, show b2n false = 0 by rfl, show b2n true = 1 by rfl]
          omega
      · have haf : evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero) = false := Bool.eq_false_iff.mpr ha
        rw [haf] at hSub0Spec ⊢
        simp only [show b2n false = 0 by rfl, show ¬(B ≤ 0) by omega, decide_false, Bool.false_eq_true, ↓reduceIte]
        omega)
    (fun hB0 => by
      rw [hTopBit]
      simp only [bitsVal, Nat.mul_zero, Nat.add_zero, List.length_singleton, Nat.pow_one]
      rw [hr0Val, hSub0Spec.1]
      have hle0 : B ≤ b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) := by rw [hB0]; apply Nat.zero_le
      simp only [hle0, decide_true, ↓reduceIte, show b2n true = 1 by rfl]
      have hd0 : bitsVal (env t) sub0.1 = b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) := by
        rw [hSub0Spec.2 rfl hle0, hB0, Nat.sub_zero]
      have hlen0 : 0 < sub0.1.length := by rw [hSub0.2.1 rfl]; omega
      have hd0bit : b2n (evalBitAt (env t) (sub0.1.getD 0 .zero)) =
          b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) := by
        cases hls : sub0.1 with
        | nil => simp [hls] at hlen0
        | cons d0b ds =>
          rw [hls] at hd0; simp only [bitsVal] at hd0
          have hlt2 : b2n (evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero)) < 2 := by
            cases evalBitAt (env t) (aBits.toArray.getD (n - 1) .zero) <;> decide
          have hds0 : bitsVal (env t) ds = 0 := by omega
          simp only [List.getD_cons_zero]; omega
      refine ⟨trivial, hd0bit⟩)
  simpa using hRes

/-! ## Section 9: Zero-Buffer Native-`$lut` EPFL Modules, Parametric Theorems & `#print axioms` -/

private def zipColsSD : List (List Bit) → List (List Bit) → List (List Bit)
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => (x ++ y) :: zipColsSD xs ys

private theorem zipColsSD_sum (st : Nat → Bool) (xs ys : List (List Bit)) :
    colSum st (zipColsSD xs ys) = colSum st xs + colSum st ys := by
  induction xs generalizing ys with
  | nil => simp [zipColsSD, colSum]
  | cons x xs ih =>
    cases ys with
    | nil => simp [zipColsSD, colSum]
    | cons y ys =>
      simp only [zipColsSD, colSum, colBitsSum_append, ih ys]
      omega

def mk1BitInPorts (pfx : String) (startId count : Nat) : List Port :=
  (List.range count).map fun i =>
    { name := s!"{pfx}[{i}]", direction := .input, bits := [.net (startId + i)] }

def netRangeBitsSD (startId count : Nat) : List Bit :=
  (List.range count).map fun i => .net (startId + i)

theorem netRangeBitsSD_length (startId count : Nat) :
    (netRangeBitsSD startId count).length = count := by simp [netRangeBitsSD]

/-- Zero-buffer direct output-port builder: wires each computed `$lut` bit directly into its
    output `Port` with **0 buffer cells** emitted! -/
def mkOutPortsFromBits (pfx : String) (bits : List Bit) : List Port :=
  bits.zipIdx.map fun (b, i) =>
    { name := s!"{pfx}[{i}]", direction := .output, bits := [b] }

theorem mkOutPortsFromBits_length (pfx : String) (bits : List Bit) :
    (mkOutPortsFromBits pfx bits).length = bits.length := by
  simp [mkOutPortsFromBits]

/-- Extract the exact `Bit`s wired to `count` consecutive 1-bit ports starting at index `startIdx`. -/
def portBusBits (m : YosysModule) (startIdx count : Nat) : List Bit :=
  ((m.ports.drop startIdx).take count).map (fun p => p.bits.headD .zero)

private theorem map_headD_mkOutPorts (pfx : String) (bits : List Bit) :
    (mkOutPortsFromBits pfx bits).map (fun p => p.bits.headD .zero) = bits := by
  simp only [mkOutPortsFromBits, List.map_map]
  have hAux : ∀ (bs : List Bit) (k : Nat),
      (bs.zipIdx k).map (fun x => ([x.1] : List Bit).headD .zero) = bs := by
    intro bs
    induction bs with
    | nil => intro _; rfl
    | cons b bs ih => intro k; simp [List.zipIdx_cons, ih (k + 1)]
  apply hAux bits 0

private def buildLutModule (ports : List Port) (s : GenState) : YosysModule :=
  { name := "top", ports := ports, cells := s.cells.reverse, inits := [], netnames := [] }

private theorem genOk_of_lutValid {ports : List Port} {s : GenState} {env : NetEnv}
    (hv : (buildLutModule ports s).valid env) : GenOk env s := by
  intro c hc
  apply hv.2 c
  simp [buildLutModule, hc]

private theorem portBusBits_append_out (pre : List Port) (pfx : String) (bits : List Bit)
    (suf : List Port) (s : GenState) (startIdx count : Nat)
    (hPre : pre.length = startIdx) (hBits : bits.length = count) :
    portBusBits (buildLutModule (pre ++ mkOutPortsFromBits pfx bits ++ suf) s) startIdx count = bits := by
  simp only [portBusBits, buildLutModule, List.append_assoc]
  rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append,
      List.take_append_of_le_length (by simp [mkOutPortsFromBits, hBits]),
      List.take_of_length_le (by simp [mkOutPortsFromBits, hBits])]
  apply map_headD_mkOutPorts

private theorem portBusBits_append_end (pre : List Port) (pfx : String) (bits : List Bit)
    (s : GenState) (startIdx count : Nat)
    (hPre : pre.length = startIdx) (hBits : bits.length = count) :
    portBusBits (buildLutModule (pre ++ mkOutPortsFromBits pfx bits) s) startIdx count = bits := by
  have h := portBusBits_append_out pre pfx bits [] s startIdx count hPre hBits
  simpa using h

/-! ### 9.1 EPFL `square` (`64 → 128`): Size (`~2,738` LUT-6s) & Depth (`~3,467` LUT-6s / `10` lvls) -/

def mkSquareSizeMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let (cols, s1) := emitSquareCols3x3 { nextId := 2 + n, cells := [] } aBits
  let (r0, r1, s2) := emitGpcReduceSize s1 (2 * n) cols
  let (outBits, _, s3) := emitRippleAddLut s2 r0 r1 .zero false
  buildLutModule (mk1BitInPorts "a" 2 n ++ mkOutPortsFromBits "asquared" outBits) s3

theorem mkSquareSizeMod_spec (n : Nat) (env : NetEnv) (hv : (mkSquareSizeMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkSquareSizeMod n) n (2 * n)) =
      bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD 2 n) := by
  unfold mkSquareSizeMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  have hSq := emitSquareCols3x3_spec { nextId := 2 + n, cells := [] } aBits
  set sq := emitSquareCols3x3 { nextId := 2 + n, cells := [] } aBits
  have hRed := emitGpcReduceSize_spec sq.2 (2 * n) sq.1
  set red := emitGpcReduceSize sq.2 (2 * n) sq.1
  have hAdd := emitRippleAddLut_spec red.2.2 red.1 red.2.1 .zero false (by rw [hRed.2.1, hRed.2.2.1])
  set add := emitRippleAddLut red.2.2 red.1 red.2.1 .zero false
  have hOutLen : add.1.length = 2 * n := by rw [hAdd.2.1, hRed.2.1]
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 n ++ mkOutPortsFromBits "asquared" add.1) add.2.2) n (2 * n) = add.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]) hOutLen
  rw [hPort]
  have hOkRed := hOk.of_extends hAdd.1
  have hOkSq  := hOkRed.of_extends hRed.1
  have hAddV := hAdd.2.2 env hOk t
  simp only [Bool.false_eq_true, ↓reduceIte, evalBitAt, show b2n false = 0 by rfl, Nat.add_zero, hRed.2.1] at hAddV
  have hRedV := hRed.2.2.2 env hOkRed t
  have hSqV  := hSq.2 env hOkSq t
  have hLt : bitsVal (env t) aBits * bitsVal (env t) aBits < 2 ^ (2 * n) := by
    have hA : bitsVal (env t) aBits < 2 ^ n := by have := bitsVal_lt (env t) aBits; rw [netRangeBitsSD_length] at this; apply this
    have hmul : bitsVal (env t) aBits * bitsVal (env t) aBits < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_lt_of_lt hA hA
    rw [← Nat.pow_add, show n + n = 2 * n by omega] at hmul; apply hmul
  rw [hAddV, hRedV, hSqV, Nat.mod_eq_of_lt hLt]

def epfl_square_size_opt : YosysModule := mkSquareSizeMod 64

theorem epfl_square_size_opt_spec (env : NetEnv) (hv : epfl_square_size_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_square_size_opt 64 128) =
      bitsVal (env t) (netRangeBitsSD 2 64) * bitsVal (env t) (netRangeBitsSD 2 64) :=
  mkSquareSizeMod_spec 64 env hv t

def mkSquareDepthMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let (cols, s1) := emitSquareCols3x3 { nextId := 2 + n, cells := [] } aBits
  let (r0, r1, s2) := emitWaveReduceDepth s1 (2 * n) cols
  let (outBits, _, s3) := emitAdd3Bit s2 r0 r1 (c0Val := false) (invY := false)
    (fusedLast := true) (needSum := true) (needCout := false)
  buildLutModule (mk1BitInPorts "a" 2 n ++ mkOutPortsFromBits "asquared" outBits) s3

theorem mkSquareDepthMod_spec (n : Nat) (env : NetEnv) (hv : (mkSquareDepthMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkSquareDepthMod n) n (2 * n)) =
      bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD 2 n) := by
  unfold mkSquareDepthMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  have hSq := emitSquareCols3x3_spec { nextId := 2 + n, cells := [] } aBits
  set sq := emitSquareCols3x3 { nextId := 2 + n, cells := [] } aBits
  have hRed := emitWaveReduceDepth_spec sq.2 (2 * n) sq.1
  set red := emitWaveReduceDepth sq.2 (2 * n) sq.1
  have hAdd := emitAdd3Bit_spec red.2.2 red.1 red.2.1 false false true true false (by rw [hRed.2.1, hRed.2.2.1])
  set add := emitAdd3Bit red.2.2 red.1 red.2.1 false false true true false
  have hOutLen : add.1.length = 2 * n := by rw [hAdd.2.1 rfl, hRed.2.1]
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 n ++ mkOutPortsFromBits "asquared" add.1) add.2.2) n (2 * n) = add.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]) hOutLen
  rw [hPort]
  have hOkRed := hOk.of_extends hAdd.1
  have hOkSq  := hOkRed.of_extends hRed.1
  have hAddV := (hAdd.2.2 env hOk t).1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero, hRed.2.1] at hAddV
  have hRedV := hRed.2.2.2 env hOkRed t
  have hSqV  := hSq.2 env hOkSq t
  have hLt : bitsVal (env t) aBits * bitsVal (env t) aBits < 2 ^ (2 * n) := by
    have hA : bitsVal (env t) aBits < 2 ^ n := by have := bitsVal_lt (env t) aBits; rw [netRangeBitsSD_length] at this; apply this
    have hmul : bitsVal (env t) aBits * bitsVal (env t) aBits < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_lt_of_lt hA hA
    rw [← Nat.pow_add, show n + n = 2 * n by omega] at hmul; apply hmul
  rw [hAddV, hRedV, hSqV, Nat.mod_eq_of_lt hLt]

def epfl_square_depth_opt : YosysModule := mkSquareDepthMod 64

theorem epfl_square_depth_opt_spec (env : NetEnv) (hv : epfl_square_depth_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_square_depth_opt 64 128) =
      bitsVal (env t) (netRangeBitsSD 2 64) * bitsVal (env t) (netRangeBitsSD 2 64) :=
  mkSquareDepthMod_spec 64 env hv t

/-! ### 9.2 EPFL `multiplier` (`64×64 → 128`): Size (Karatsuba `~4,226` LUT-6s) & Depth (`~6,363` / `11` lvls) -/

def mkMulSizeMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (outBits, s1) := emitKaratsubaSize 16 10 { nextId := 2 + 2 * n, cells := [] } aBits bBits
  buildLutModule (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "f" outBits) s1

theorem mkMulSizeMod_spec (n : Nat) (env : NetEnv) (hv : (mkMulSizeMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkMulSizeMod n) (2 * n) (2 * n)) =
      bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD (2 + n) n) := by
  unfold mkMulSizeMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hKar := emitKaratsubaSize_spec 16 10 { nextId := 2 + 2 * n, cells := [] } aBits bBits
    (by simp [aBits, bBits, netRangeBitsSD_length])
  set kar := emitKaratsubaSize 16 10 { nextId := 2 + 2 * n, cells := [] } aBits bBits
  have hOutLen : kar.1.length = 2 * n := by rw [hKar.2.1, netRangeBitsSD_length]
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "f" kar.1) kar.2) (2 * n) (2 * n) = kar.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hOutLen
  rw [hPort]
  apply hKar.2.2 env hOk t

def epfl_multiplier_size_opt : YosysModule := mkMulSizeMod 64

theorem epfl_multiplier_size_opt_spec (env : NetEnv) (hv : epfl_multiplier_size_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_multiplier_size_opt 128 128) =
      bitsVal (env t) (netRangeBitsSD 2 64) * bitsVal (env t) (netRangeBitsSD 66 64) :=
  mkMulSizeMod_spec 64 env hv t

def mkMulDepthMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (cols, s1) := emitMulCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits bBits
  let (r0, r1, s2) := emitWaveReduceDepth s1 (2 * n) cols
  let (outBits, _, s3) := emitAdd3Bit s2 r0 r1 (c0Val := false) (invY := false)
    (fusedLast := true) (needSum := true) (needCout := false)
  buildLutModule (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "f" outBits) s3

theorem mkMulDepthMod_spec (n : Nat) (env : NetEnv) (hv : (mkMulDepthMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkMulDepthMod n) (2 * n) (2 * n)) =
      bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD (2 + n) n) := by
  unfold mkMulDepthMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hMul := emitMulCols3x3_spec { nextId := 2 + 2 * n, cells := [] } aBits bBits
  set ml := emitMulCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits bBits
  have hRed := emitWaveReduceDepth_spec ml.2 (2 * n) ml.1
  set red := emitWaveReduceDepth ml.2 (2 * n) ml.1
  have hAdd := emitAdd3Bit_spec red.2.2 red.1 red.2.1 false false true true false (by rw [hRed.2.1, hRed.2.2.1])
  set add := emitAdd3Bit red.2.2 red.1 red.2.1 false false true true false
  have hOutLen : add.1.length = 2 * n := by rw [hAdd.2.1 rfl, hRed.2.1]
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "f" add.1) add.2.2) (2 * n) (2 * n) = add.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hOutLen
  rw [hPort]
  have hOkRed := hOk.of_extends hAdd.1
  have hOkMul := hOkRed.of_extends hRed.1
  have hAddV := (hAdd.2.2 env hOk t).1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero, hRed.2.1] at hAddV
  have hRedV := hRed.2.2.2 env hOkRed t
  have hMulV := hMul.2 env hOkMul t
  have hLt : bitsVal (env t) aBits * bitsVal (env t) bBits < 2 ^ (2 * n) := by
    have hA : bitsVal (env t) aBits < 2 ^ n := by have := bitsVal_lt (env t) aBits; rw [netRangeBitsSD_length] at this; apply this
    have hB : bitsVal (env t) bBits < 2 ^ n := by have := bitsVal_lt (env t) bBits; rw [netRangeBitsSD_length] at this; apply this
    have hmul : bitsVal (env t) aBits * bitsVal (env t) bBits < 2 ^ n * 2 ^ n := Nat.mul_lt_mul_of_lt_of_lt hA hB
    rw [← Nat.pow_add, show n + n = 2 * n by omega] at hmul; apply hmul
  rw [hAddV, hRedV, hMulV, Nat.mod_eq_of_lt hLt]

def epfl_multiplier_depth_opt : YosysModule := mkMulDepthMod 64

theorem epfl_multiplier_depth_opt_spec (env : NetEnv) (hv : epfl_multiplier_depth_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_multiplier_depth_opt 128 128) =
      bitsVal (env t) (netRangeBitsSD 2 64) * bitsVal (env t) (netRangeBitsSD 66 64) :=
  mkMulDepthMod_spec 64 env hv t

/-! ### 9.3 EPFL `sqrt` (`128 → 64`): Size (`~2,144` LUT-6s!) & Depth (`~40,037` / `143` lvls!) -/

def mkSqrtSizeMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 (2 * n)
  let (qBits, s1) := emitNonRestoringSqrtSize { nextId := 2 + 2 * n, cells := [] } aBits
  buildLutModule (mk1BitInPorts "a" 2 (2 * n) ++ mkOutPortsFromBits "asqrt" qBits) s1

theorem mkSqrtSizeMod_spec (n : Nat) (env : NetEnv) (hv : (mkSqrtSizeMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkSqrtSizeMod n) (2 * n) n) =
      Nat.sqrt (bitsVal (env t) (netRangeBitsSD 2 (2 * n))) := by
  unfold mkSqrtSizeMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 (2 * n)
  have hSq := emitNonRestoringSqrtSize_spec { nextId := 2 + 2 * n, cells := [] } n aBits (netRangeBitsSD_length 2 (2 * n))
  set sq := emitNonRestoringSqrtSize { nextId := 2 + 2 * n, cells := [] } aBits
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 (2 * n) ++ mkOutPortsFromBits "asqrt" sq.1) sq.2) (2 * n) n = sq.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]) hSq.2.1
  rw [hPort]
  apply hSq.2.2 env hOk t

def epfl_sqrt_size_opt : YosysModule := mkSqrtSizeMod 64

theorem epfl_sqrt_size_opt_spec (env : NetEnv) (hv : epfl_sqrt_size_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_sqrt_size_opt 128 64) =
      Nat.sqrt (bitsVal (env t) (netRangeBitsSD 2 128)) :=
  mkSqrtSizeMod_spec 64 env hv t

def mkSqrtDepthMod (k : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 (8 * k)
  let (qBits, s1) := emitRadix16SqrtDepth { nextId := 2 + 8 * k, cells := [] } aBits
  buildLutModule (mk1BitInPorts "a" 2 (8 * k) ++ mkOutPortsFromBits "asqrt" qBits) s1

theorem mkSqrtDepthMod_spec (k : Nat) (env : NetEnv) (hv : (mkSqrtDepthMod k).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkSqrtDepthMod k) (8 * k) (4 * k)) =
      Nat.sqrt (bitsVal (env t) (netRangeBitsSD 2 (8 * k))) := by
  unfold mkSqrtDepthMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 (8 * k)
  have hSq := emitRadix16SqrtDepth_spec { nextId := 2 + 8 * k, cells := [] } k aBits (netRangeBitsSD_length 2 (8 * k))
  set sq := emitRadix16SqrtDepth { nextId := 2 + 8 * k, cells := [] } aBits
  have hPort : portBusBits (buildLutModule (mk1BitInPorts "a" 2 (8 * k) ++ mkOutPortsFromBits "asqrt" sq.1) sq.2) (8 * k) (4 * k) = sq.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]) hSq.2.1
  rw [hPort]
  apply hSq.2.2 env hOk t

def epfl_sqrt_depth_opt : YosysModule := mkSqrtDepthMod 16

theorem epfl_sqrt_depth_opt_spec (env : NetEnv) (hv : epfl_sqrt_depth_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_sqrt_depth_opt 128 64) =
      Nat.sqrt (bitsVal (env t) (netRangeBitsSD 2 128)) :=
  mkSqrtDepthMod_spec 16 env hv t

/-! ### 9.4 EPFL `div` (`64×64 → 64+64`): Size (`~3,167` LUT-6s) & Depth (`~26,148` / `158` lvls!) -/

def mkDivSizeMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (qBits, rBits, s1) := emitDivSize { nextId := 2 + 2 * n, cells := [] } aBits bBits
  buildLutModule
    (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
     mkOutPortsFromBits "quotient" qBits ++ mkOutPortsFromBits "remainder" rBits) s1

theorem mkDivSizeMod_spec (n : Nat) (env : NetEnv) (hv : (mkDivSizeMod n).valid env) (t : Nat) :
    let A := bitsVal (env t) (netRangeBitsSD 2 n)
    let B := bitsVal (env t) (netRangeBitsSD (2 + n) n)
    let Q := bitsVal (env t) (portBusBits (mkDivSizeMod n) (2 * n) n)
    let R := bitsVal (env t) (portBusBits (mkDivSizeMod n) (3 * n) n)
    (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ n - 1 ∧ R = A) := by
  unfold mkDivSizeMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hDv := emitDivSize_spec { nextId := 2 + 2 * n, cells := [] } n aBits bBits
    (netRangeBitsSD_length 2 n) (netRangeBitsSD_length (2 + n) n)
  set dv := emitDivSize { nextId := 2 + 2 * n, cells := [] } aBits bBits
  have hPortQ : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
       mkOutPortsFromBits "quotient" dv.1 ++ mkOutPortsFromBits "remainder" dv.2.1) dv.2.2) (2 * n) n = dv.1 :=
    portBusBits_append_out _ _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hDv.2.1
  have hPortR : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
       mkOutPortsFromBits "quotient" dv.1 ++ mkOutPortsFromBits "remainder" dv.2.1) dv.2.2) (3 * n) n = dv.2.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts, mkOutPortsFromBits, hDv.2.1]; omega) hDv.2.2.1
  dsimp only
  rw [hPortQ, hPortR]
  apply hDv.2.2.2 env hOk t

def epfl_div_size_opt : YosysModule := mkDivSizeMod 64

theorem epfl_div_size_opt_spec (env : NetEnv) (hv : epfl_div_size_opt.valid env) (t : Nat) :
    let A := bitsVal (env t) (netRangeBitsSD 2 64)
    let B := bitsVal (env t) (netRangeBitsSD 66 64)
    let Q := bitsVal (env t) (portBusBits epfl_div_size_opt 128 64)
    let R := bitsVal (env t) (portBusBits epfl_div_size_opt 192 64)
    (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ 64 - 1 ∧ R = A) :=
  mkDivSizeMod_spec 64 env hv t

def mkDivDepthMod (k : Nat) : YosysModule :=
  let n := 3 * k + 1
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (qBits, rBits, s1) := emitDivRadix8Depth { nextId := 2 + 2 * n, cells := [] } aBits bBits
  buildLutModule
    (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
     mkOutPortsFromBits "quotient" qBits ++ mkOutPortsFromBits "remainder" rBits) s1

theorem mkDivDepthMod_spec (k : Nat) (env : NetEnv) (hv : (mkDivDepthMod k).valid env) (t : Nat) :
    let n := 3 * k + 1
    let A := bitsVal (env t) (netRangeBitsSD 2 n)
    let B := bitsVal (env t) (netRangeBitsSD (2 + n) n)
    let Q := bitsVal (env t) (portBusBits (mkDivDepthMod k) (2 * n) n)
    let R := bitsVal (env t) (portBusBits (mkDivDepthMod k) (3 * n) n)
    (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ n - 1 ∧ R = A) := by
  unfold mkDivDepthMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set n := 3 * k + 1
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hDv := emitDivRadix8Depth_spec { nextId := 2 + 2 * n, cells := [] } k aBits bBits
    (netRangeBitsSD_length 2 n) (netRangeBitsSD_length (2 + n) n)
  set dv := emitDivRadix8Depth { nextId := 2 + 2 * n, cells := [] } aBits bBits
  have hPortQ : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
       mkOutPortsFromBits "quotient" dv.1 ++ mkOutPortsFromBits "remainder" dv.2.1) dv.2.2) (2 * n) n = dv.1 :=
    portBusBits_append_out _ _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hDv.2.1
  have hPortR : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++
       mkOutPortsFromBits "quotient" dv.1 ++ mkOutPortsFromBits "remainder" dv.2.1) dv.2.2) (3 * n) n = dv.2.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts, mkOutPortsFromBits, hDv.2.1, n]; omega) hDv.2.2.1
  dsimp only
  rw [hPortQ, hPortR]
  apply hDv.2.2.2 env hOk t

def epfl_div_depth_opt : YosysModule := mkDivDepthMod 21

theorem epfl_div_depth_opt_spec (env : NetEnv) (hv : epfl_div_depth_opt.valid env) (t : Nat) :
    let A := bitsVal (env t) (netRangeBitsSD 2 64)
    let B := bitsVal (env t) (netRangeBitsSD 66 64)
    let Q := bitsVal (env t) (portBusBits epfl_div_depth_opt 128 64)
    let R := bitsVal (env t) (portBusBits epfl_div_depth_opt 192 64)
    (B ≠ 0 → Q = A / B ∧ R = A % B) ∧ (B = 0 → Q = 2 ^ 64 - 1 ∧ R = A) :=
  mkDivDepthMod_spec 21 env hv t

/-! ### 9.5 EPFL `hyp` (`128×128 → 128`): Size (`~31k` LUT-6s!) & Depth (`~316` lvls vs 458 WR!) -/

def mkHypSizeMod (n : Nat) : YosysModule :=
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (cA, s1) := emitSquareCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits
  let (cB, s2) := emitSquareCols3x3 s1 bBits
  let (r0, r1, s3) := emitGpcReduceSize s2 (2 * n) (zipColsSD cA cB)
  let (sum2n, _, s4) := emitRippleAddLut s3 r0 r1 .zero false
  let (qBits, s5) := emitNonRestoringSqrtSize s4 sum2n
  buildLutModule
    (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "hypotenuse" qBits) s5

theorem mkHypSizeMod_spec (n : Nat) (env : NetEnv) (hv : (mkHypSizeMod n).valid env) (t : Nat) :
    bitsVal (env t) (portBusBits (mkHypSizeMod n) (2 * n) n) =
      Nat.sqrt ((bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD 2 n) +
                 bitsVal (env t) (netRangeBitsSD (2 + n) n) * bitsVal (env t) (netRangeBitsSD (2 + n) n)) % 2 ^ (2 * n)) := by
  unfold mkHypSizeMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hA := emitSquareCols3x3_spec { nextId := 2 + 2 * n, cells := [] } aBits
  set cA := emitSquareCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits
  have hB := emitSquareCols3x3_spec cA.2 bBits
  set cB := emitSquareCols3x3 cA.2 bBits
  have hRed := emitGpcReduceSize_spec cB.2 (2 * n) (zipColsSD cA.1 cB.1)
  set red := emitGpcReduceSize cB.2 (2 * n) (zipColsSD cA.1 cB.1)
  have hAdd := emitRippleAddLut_spec red.2.2 red.1 red.2.1 .zero false (by rw [hRed.2.1, hRed.2.2.1])
  set add := emitRippleAddLut red.2.2 red.1 red.2.1 .zero false
  have hSumLen : add.1.length = 2 * n := by rw [hAdd.2.1, hRed.2.1]
  have hSq := emitNonRestoringSqrtSize_spec add.2.2 n add.1 hSumLen
  set sq := emitNonRestoringSqrtSize add.2.2 add.1
  have hPort : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "hypotenuse" sq.1) sq.2) (2 * n) n = sq.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hSq.2.1
  rw [hPort]
  have hOkAdd := hOk.of_extends hSq.1
  have hOkRed := hOkAdd.of_extends hAdd.1
  have hOkB   := hOkRed.of_extends hRed.1
  have hOkA   := hOkB.of_extends hB.1
  have hAddV := hAdd.2.2 env hOkAdd t
  simp only [Bool.false_eq_true, ↓reduceIte, evalBitAt, show b2n false = 0 by rfl, Nat.add_zero, hRed.2.1] at hAddV
  rw [hSq.2.2 env hOk t, hAddV, hRed.2.2.2 env hOkRed t, zipColsSD_sum, hA.2 env hOkA t, hB.2 env hOkB t]

def epfl_hyp_size_opt : YosysModule := mkHypSizeMod 128

theorem epfl_hyp_size_opt_spec (env : NetEnv) (hv : epfl_hyp_size_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_hyp_size_opt 256 128) =
      Nat.sqrt ((bitsVal (env t) (netRangeBitsSD 2 128) * bitsVal (env t) (netRangeBitsSD 2 128) +
                 bitsVal (env t) (netRangeBitsSD 130 128) * bitsVal (env t) (netRangeBitsSD 130 128)) % 2 ^ 256) :=
  mkHypSizeMod_spec 128 env hv t

def mkHypDepthMod (k : Nat) : YosysModule :=
  let n := 4 * k
  let aBits := netRangeBitsSD 2 n
  let bBits := netRangeBitsSD (2 + n) n
  let (cA, s1) := emitSquareCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits
  let (cB, s2) := emitSquareCols3x3 s1 bBits
  let (r0, r1, s3) := emitWaveReduceDepth s2 (8 * k) (zipColsSD cA cB)
  let (sum2n, _, s4) := emitAdd3Bit s3 r0 r1 (c0Val := false) (invY := false)
    (fusedLast := true) (needSum := true) (needCout := false)
  let (qBits, s5) := emitRadix16SqrtDepth s4 sum2n
  buildLutModule
    (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "hypotenuse" qBits) s5

theorem mkHypDepthMod_spec (k : Nat) (env : NetEnv) (hv : (mkHypDepthMod k).valid env) (t : Nat) :
    let n := 4 * k
    bitsVal (env t) (portBusBits (mkHypDepthMod k) (2 * n) n) =
      Nat.sqrt ((bitsVal (env t) (netRangeBitsSD 2 n) * bitsVal (env t) (netRangeBitsSD 2 n) +
                 bitsVal (env t) (netRangeBitsSD (2 + n) n) * bitsVal (env t) (netRangeBitsSD (2 + n) n)) % 2 ^ (2 * n)) := by
  unfold mkHypDepthMod at hv ⊢
  have hOk := genOk_of_lutValid hv
  set n := 4 * k
  set aBits := netRangeBitsSD 2 n
  set bBits := netRangeBitsSD (2 + n) n
  have hA := emitSquareCols3x3_spec { nextId := 2 + 2 * n, cells := [] } aBits
  set cA := emitSquareCols3x3 { nextId := 2 + 2 * n, cells := [] } aBits
  have hB := emitSquareCols3x3_spec cA.2 bBits
  set cB := emitSquareCols3x3 cA.2 bBits
  have hRed := emitWaveReduceDepth_spec cB.2 (8 * k) (zipColsSD cA.1 cB.1)
  set red := emitWaveReduceDepth cB.2 (8 * k) (zipColsSD cA.1 cB.1)
  have hAdd := emitAdd3Bit_spec red.2.2 red.1 red.2.1 false false true true false (by rw [hRed.2.1, hRed.2.2.1])
  set add := emitAdd3Bit red.2.2 red.1 red.2.1 false false true true false
  have hSumLen : add.1.length = 8 * k := by rw [hAdd.2.1 rfl, hRed.2.1]
  have hSq := emitRadix16SqrtDepth_spec add.2.2 k add.1 hSumLen
  set sq := emitRadix16SqrtDepth add.2.2 add.1
  have hPort : portBusBits (buildLutModule
      (mk1BitInPorts "a" 2 n ++ mk1BitInPorts "b" (2 + n) n ++ mkOutPortsFromBits "hypotenuse" sq.1) sq.2) (2 * n) n = sq.1 :=
    portBusBits_append_end _ _ _ _ _ _ (by simp [mk1BitInPorts]; omega) hSq.2.1
  dsimp only
  rw [hPort]
  have hOkAdd := hOk.of_extends hSq.1
  have hOkRed := hOkAdd.of_extends hAdd.1
  have hOkB   := hOkRed.of_extends hRed.1
  have hOkA   := hOkB.of_extends hB.1
  have hAddV := (hAdd.2.2 env hOkAdd t).1 rfl
  simp only [Bool.false_eq_true, ↓reduceIte, b2n, Nat.add_zero, hRed.2.1] at hAddV
  rw [hSq.2.2 env hOk t, hAddV, hRed.2.2.2 env hOkRed t, zipColsSD_sum, hA.2 env hOkA t, hB.2 env hOkB t,
      show 2 * n = 8 * k by omega]

def epfl_hyp_depth_opt : YosysModule := mkHypDepthMod 32

theorem epfl_hyp_depth_opt_spec (env : NetEnv) (hv : epfl_hyp_depth_opt.valid env) (t : Nat) :
    bitsVal (env t) (portBusBits epfl_hyp_depth_opt 256 128) =
      Nat.sqrt ((bitsVal (env t) (netRangeBitsSD 2 128) * bitsVal (env t) (netRangeBitsSD 2 128) +
                 bitsVal (env t) (netRangeBitsSD 130 128) * bitsVal (env t) (netRangeBitsSD 130 128)) % 2 ^ 256) :=
  mkHypDepthMod_spec 32 env hv t

#print axioms epfl_square_size_opt_spec
#print axioms epfl_square_depth_opt_spec
#print axioms epfl_multiplier_size_opt_spec
#print axioms epfl_multiplier_depth_opt_spec
#print axioms epfl_sqrt_size_opt_spec
#print axioms epfl_sqrt_depth_opt_spec
#print axioms epfl_div_size_opt_spec
#print axioms epfl_div_depth_opt_spec
#print axioms epfl_hyp_size_opt_spec
#print axioms epfl_hyp_depth_opt_spec

end Graphiti.RTLIL.VerifiedArithSizeDepthGen

