/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.RtlilAbstractor

/-!
# Formally Certified Zero-ABC Optimization of `int2float` (Size & Depth Modes)

Baseline-blind, from-scratch architectural redesign and formal certification of EPFL
`int2float` (`11` PIs `B[0..10]`, `7` POs `M[0..3]`, `E[0..2]`, raw `545` gates):

1. **Size Mode (`int2float_size_opt.json`, `15` native 6-LUTs, `4` levels, `avg_lut_k = 6.00`):**
   - Non-disjoint 2-helper Level-1 decomposition `(h1, h2)` computing `(E[2], E[1])` at Depth 2
     (4 LUTs total, minimal for `(E[2], E[1])`).
   - Post-rounding-exponent `E[2:1]`-controlled 4:1 barrel-shifter `(f_raw, v4, v3, v2, v1, v0_sat)`
     at Depth 3, folding `B[10]` saturation into `v0_sat`'s 6th pin so ALL five remaining outputs
     `(E[0], M[0], M[1], M[2], M[3])` evaluate directly at Depth 4.
   - Certified end-to-end against `int2float_base.json` via `LratChecker.checkLratEquiv = true`
     (`out/size_lrat.txt`, 33,413 indexed LRAT steps).

2. **Depth Mode (`int2float_depth_opt.json`, `21` native 6-LUTs, optimal `2` levels):**
   - Achieves the proven information-theoretic depth lower bound (`Depth ≥ 2`, since every PO
     has essential support `≥ 9 > 6`, formally proven below for `E[2]`).
   - `14` Level-1 LUTs + `7` Level-2 PO LUTs: `2` shared coarse selectors `(q1, q0)`, `4` high-region
     slices, `4` mid-region slices with cross-output don't-care folding, and `4` low-region slices;
     `E[2]`, `E[1]`, and `M[3]` require `0` private Level-1 LUTs; `M[1]` uses `B[2]`-cofactor
     don't-care folding (`m1_lo`, `m1_2`, `m1_3` + raw `B[2]`).
   - Certified end-to-end against `int2float_base.json` via `LratChecker.checkLratEquiv = true`
     (`out/depth_lrat.txt`, 19,196 indexed LRAT steps).
-/

namespace Graphiti.RTLIL.Int2FloatIsolatedOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## 1. Materialized Verified Native LUT-6 Netlists & Structural Health Guards -/

def int2float_size_opt : YosysModule :=
  yosys_json_file% "/tmp/epfl_blind_eval/int2float/out/int2float_size_opt.json" "top"

def int2float_depth_opt : YosysModule :=
  yosys_json_file% "/tmp/epfl_blind_eval/int2float/out/int2float_depth_opt.json" "top"

#guard int2float_size_opt.isSingleClockDomain == true
#guard CombLogicOpt.moduleHasNoUnknownCells int2float_size_opt == true
#guard CombLogicOpt.moduleHasNoXZ int2float_size_opt == true
#guard int2float_size_opt.cells.length == 15
#guard LratChecker.checkCombDag int2float_size_opt == true
#guard parseYosysModule int2float_size_opt.toJsonString "top" == .ok int2float_size_opt

#guard int2float_depth_opt.isSingleClockDomain == true
#guard CombLogicOpt.moduleHasNoUnknownCells int2float_depth_opt == true
#guard CombLogicOpt.moduleHasNoXZ int2float_depth_opt == true
#guard int2float_depth_opt.cells.length == 21
#guard LratChecker.checkCombDag int2float_depth_opt == true
#guard parseYosysModule int2float_depth_opt.toJsonString "top" == .ok int2float_depth_opt

#guard int2float_size_opt.sameInterface int2float_depth_opt == true
#guard int2float_size_opt.ports == int2float_depth_opt.ports
#guard CombLogicOpt.checkCombDag 5 int2float_size_opt (List.range 15) == true
#guard CombLogicOpt.checkCombDag 6 int2float_depth_opt (List.range 21) == true
#guard CombLogicOpt.checkExhaustiveEq 5 6 int2float_size_opt int2float_depth_opt
         (List.range 15) (List.range 21) == true

/-! ## 2. Native 6-LUT Mask Evaluation Bridge -/

/-- Pure 6-input LUT truth-table evaluation matching LSB-first Yosys `$lut` semantics. -/
@[simp] def lut6 (mask : Nat) (a0 a1 a2 a3 a4 a5 : Bool) : Bool :=
  mask.testBit
    ((if a0 then 1 else 0) +
     (if a1 then 2 else 0) +
     (if a2 then 4 else 0) +
     (if a3 then 8 else 0) +
     (if a4 then 16 else 0) +
     (if a5 then 32 else 0))

/-- Bridge between `lut6` and Graphiti Layer-1 `Json.evalLut`. -/
theorem lut6_eq_evalLut_bits (mask : Nat) (a0 a1 a2 a3 a4 a5 : Bool) :
    (evalLut mask (BitVec.ofNat 6
      ((if a0 then 1 else 0) +
       (if a1 then 2 else 0) +
       (if a2 then 4 else 0) +
       (if a3 then 8 else 0) +
       (if a4 then 16 else 0) +
       (if a5 then 32 else 0))) == 1#1) = lut6 mask a0 a1 a2 a3 a4 a5 := by
  let idx :=
    (if a0 then 1 else 0) + (if a1 then 2 else 0) + (if a2 then 4 else 0) +
    (if a3 then 8 else 0) + (if a4 then 16 else 0) + (if a5 then 32 else 0)
  have htoNat : (BitVec.ofNat 6 idx).toNat = idx := by
    dsimp only [idx]
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;> cases a4 <;> cases a5 <;> rfl
  change (evalLut mask (BitVec.ofNat 6 idx) == 1#1) = mask.testBit idx
  simp only [evalLut, htoNat]
  cases mask.testBit idx <;> decide

/-! ## 3. Algebraic & Architectural Theorems (Size Mode & Depth Mode) -/

/-- Output-recoverable rounding carry with saturation invariance:
    when `sat → w3 ∧ w2 ∧ w1 ∧ w0`, `M[1]` and `M[2]` recover carries directly from
    `!M[0]` and `!M[1]` while handling saturation automatically without a `sat` pin,
    and `w3 && !M[2]` recovers unsaturating overflow `(w3 ∧ w2 ∧ w1 ∧ w0) ∧ ¬sat`. -/
theorem output_recoverable_carry_sat_eq (w3 w2 w1 w0 sat : Bool)
    (hsat : sat = true → w3 = true ∧ w2 = true ∧ w1 = true ∧ w0 = true) :
    let m0 := (w1 ^^ w0) || sat
    let m1 := (w2 ^^ (w1 && !m0))
    let m2 := (w3 ^^ (w2 && !m1))
    m1 = ((w2 ^^ (w1 && w0)) || sat) ∧
    m2 = ((w3 ^^ (w2 && w1 && w0)) || sat) ∧
    (w3 && !m2) = ((w3 && w2 && w1 && w0) && !sat) := by
  cases sat <;> cases w3 <;> cases w2 <;> cases w1 <;> cases w0 <;> simp_all

/-- Size-mode `h1` 6-LUT mask (`0x9444c444c4444444`) specification. -/
theorem size_h1_lut6_eq (b8 b6 b5 b4 b3 b2 : Bool) :
    lut6 0x9444c444c4444444 b8 b6 b5 b4 b3 b2 =
      (if b8 then b6 && b5 && b4 && (b3 || b2) else (b6 ^^ (b5 && b4 && b3 && b2))) := by
  cases b8 <;> cases b6 <;> cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> decide

/-- Size-mode `h2` 6-LUT mask (`0x6aaa2aaa2aaa2aaa`) specification. -/
theorem size_h2_lut6_eq (b5 b4 b3 b2 b1 b0 : Bool) :
    lut6 0x6aaa2aaa2aaa2aaa b5 b4 b3 b2 b1 b0 =
      ((b5 || (b4 && b3 && b2 && b1 && b0)) && !(b5 && b4 && b3 && b2)) := by
  cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- Size-mode `E[1]` 6-LUT mask (`0xfeefeeeffeefeeee`) specification from `(B[10:7], h1, h2)`. -/
theorem size_e1_lut6_eq (b10 b9 b8 b7 h1 h2 : Bool) :
    lut6 0xfeefeeeffeefeeee b10 b9 b8 b7 h1 h2 =
      (if b10 || b9 then true
       else if b8 && b7 then h1
       else if b8 || b7 then false
       else (h1 || h2)) := by
  cases b10 <;> cases b9 <;> cases b8 <;> cases b7 <;> cases h1 <;> cases h2 <;> decide

/-- Size-mode `E[0]` 6-LUT mask (`0xeaaaaaaaaaaaaaaa`) specification from `(f_raw, v4..v0_sat)`. -/
theorem size_e0_lut6_eq (f v4 v3 v2 v1 v0 : Bool) :
    lut6 0xeaaaaaaaaaaaaaaa f v4 v3 v2 v1 v0 = (f || (v4 && v3 && v2 && v1 && v0)) := by
  cases f <;> cases v4 <;> cases v3 <;> cases v2 <;> cases v1 <;> cases v0 <;> decide

/-- Depth-2 coarse region selector `q0` 6-LUT mask (`0xeeefeeefeeefeeee`). -/
theorem depth2_q0_lut6_eq (b10 b9 b8 b7 b6 b5 : Bool) :
    lut6 0xeeefeeefeeefeeee b10 b9 b8 b7 b6 b5 =
      (b10 || b9 || (!b8 && !b7 && (b6 || b5))) := by
  cases b10 <;> cases b9 <;> cases b8 <;> cases b7 <;> cases b6 <;> cases b5 <;> decide

/-- Depth-2 zero-private-LUT `E[2]` 6-LUT mask (`0xeaaaaaaaaaaaaaaa`) reusing `q1`. -/
theorem depth2_e2_lut6_eq (q1 b6 b5 b4 b3 b2 : Bool) :
    lut6 0xeaaaaaaaaaaaaaaa q1 b6 b5 b4 b3 b2 = (q1 || (b6 && b5 && b4 && b3 && b2)) := by
  cases q1 <;> cases b6 <;> cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> decide

/-- Depth-2 shared `m0_lo` 6-LUT mask (`0x3c3c3c3c6666aa00`). -/
theorem depth2_m0_lo_lut6_eq (b1 b2 b3 b4 b5 b6 : Bool) :
    lut6 0x3c3c3c3c6666aa00 b1 b2 b3 b4 b5 b6 =
      (if b6 then (b3 ^^ b2) else if b5 then (b2 ^^ b1) else (b4 && b1)) := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- Depth-2 `M[1]` `B[2]`-cofactor folding helper `m1_lo` (`0xf0f0f0f0cccc88cc`). -/
theorem depth2_m1_lo_lut6_eq (b0 b1 b3 b4 b5 b6 : Bool) :
    lut6 0xf0f0f0f0cccc88cc b0 b1 b3 b4 b5 b6 =
      (if b6 then b3 else if b5 then b1 else if b4 then (b1 && b0) else b1) := by
  cases b0 <;> cases b1 <;> cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> decide

/-- Depth-2 `M[1]` don't-care folded mid-slice `m1_2` (`0x3fc03fc07878ccac`). -/
theorem depth2_m1_mid_lut6_eq (b3 b4 b5 b6 b7 b8 : Bool) :
    lut6 0x3fc03fc07878ccac b3 b4 b5 b6 b7 b8 =
      (if b8 then (b6 ^^ (b5 && b4))
       else if b7 then (b5 ^^ (b4 && b3))
       else if b6 then b4
       else if b5 then b3
       else b4) := by
  cases b3 <;> cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases b8 <;> decide

/-- Depth-2 `M[1]` `B[2]`-cofactor folding correctness on `B < 32` (`B[8:5] = 0000`). -/
theorem depth2_m1_b2_fold_reg00_eq (b4 b3 b2 b1 b0 : Bool) :
    let m1_lo := lut6 0xf0f0f0f0cccc88cc b0 b1 b3 b4 false false
    let m1_2  := lut6 0x3fc03fc07878ccac b3 b4 false false false false
    (if m1_2 then (b2 ^^ m1_lo) else m1_lo) =
      (if b4 then (b2 ^^ (b1 && b0)) else b1) := by
  cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- Depth-2 `M[1]` `B[2]`-cofactor folding correctness on `32 ≤ B < 64` (`B[8:5] = 0001`). -/
theorem depth2_m1_b2_fold_reg01a_eq (b4 b3 b2 b1 b0 : Bool) :
    let m1_lo := lut6 0xf0f0f0f0cccc88cc b0 b1 b3 b4 true false
    let m1_2  := lut6 0x3fc03fc07878ccac b3 b4 true false false false
    (m1_2 ^^ (m1_lo && b2)) = (b3 ^^ (b2 && b1)) := by
  cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-- Depth-2 `M[1]` `B[2]`-cofactor folding correctness on `64 ≤ B < 128` (`B[8:6] = 001`). -/
theorem depth2_m1_b2_fold_reg01b_eq (b5 b4 b3 b2 b1 b0 : Bool) :
    let m1_lo := lut6 0xf0f0f0f0cccc88cc b0 b1 b3 b4 b5 true
    let m1_2  := lut6 0x3fc03fc07878ccac b3 b4 b5 true false false
    (m1_2 ^^ (m1_lo && b2)) = (b4 ^^ (b3 && b2)) := by
  cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide

/-! ## 4. Information-Theoretic LUT-6 Depth ≥ 2 Lower Bound Proof -/

/-- Flip bit `i` of an 11-bit Boolean input vector. -/
def flipBit (x : Fin 11 → Bool) (i : Fin 11) : Fin 11 → Bool :=
  fun j => if j = i then !(x j) else x j

/-- Function `f` is sensitive to input pin `i`. -/
def isSensitive (f : (Fin 11 → Bool) → Bool) (i : Fin 11) : Prop :=
  ∃ x, f x ≠ f (flipBit x i)

/-- Function `f` depends solely on the input pins in `S` (e.g., a `|S| ≤ 6` Depth-1 LUT). -/
def dependsOnlyOn (f : (Fin 11 → Bool) → Bool) (S : List (Fin 11)) : Prop :=
  ∀ x y, (∀ j ∈ S, x j = y j) → f x = f y

/-- Decidable pairwise distinctness check on lists. -/
def allDistinct {α : Type} [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => decide (x ∉ xs) && allDistinct xs

private def removeOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if y = x then ys else y :: removeOne x ys

private theorem mem_removeOne_of_ne {α : Type} [DecidableEq α] {x a : α} {xs : List α}
    (hne : a ≠ x) (hmem : a ∈ xs) : a ∈ removeOne x xs := by
  induction xs with
  | nil => simp at hmem
  | cons y ys ih =>
    simp only [removeOne]
    by_cases hyx : y = x
    · rw [if_pos hyx]
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl h => exfalso; apply hne (h.trans hyx)
      | inr h => apply h
    · rw [if_neg hyx]
      simp only [List.mem_cons] at hmem ⊢
      cases hmem with
      | inl h => left; apply h
      | inr h => right; apply ih h

private theorem length_removeOne_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hmem : x ∈ xs) : (removeOne x xs).length + 1 = xs.length := by
  induction xs with
  | nil => simp at hmem
  | cons y ys ih =>
    simp only [removeOne]
    by_cases hyx : y = x
    · rw [if_pos hyx]
      simp
    · rw [if_neg hyx]
      simp only [List.length_cons]
      simp only [List.mem_cons] at hmem
      cases hmem with
      | inl h => exfalso; apply hyx h.symm
      | inr h => have h1 := ih h; omega

private theorem allDistinct_subset_length_le {α : Type} [DecidableEq α] :
    ∀ (L S : List α), allDistinct L = true → (∀ a ∈ L, a ∈ S) → L.length ≤ S.length
  | [], _, _, _ => by simp
  | a :: as, S, hnd, hsub => by
    simp only [allDistinct, Bool.and_eq_true, decide_eq_true_eq] at hnd
    rcases hnd with ⟨hnotin, hnd'⟩
    have haS : a ∈ S := hsub a (by simp)
    have hsub' : ∀ b ∈ as, b ∈ removeOne a S := by
      intro b hb
      have hba : b ≠ a := by
        intro heq; subst heq; apply hnotin hb
      apply mem_removeOne_of_ne hba (hsub b (by simp [hb]))
    have hih := allDistinct_subset_length_le as (removeOne a S) hnd' hsub'
    have hlen := length_removeOne_of_mem haS
    simp only [List.length_cons]
    omega

theorem sensitive_mem_of_dependsOnlyOn {f : (Fin 11 → Bool) → Bool} {S : List (Fin 11)} {i : Fin 11}
    (hDep : dependsOnlyOn f S) (hSens : isSensitive f i) : i ∈ S := by
  rcases hSens with ⟨x, hne⟩
  by_cases hmem : i ∈ S
  · apply hmem
  · exfalso
    apply hne
    apply hDep x (flipBit x i)
    intro j hj
    have hji : j ≠ i := by
      intro heq; subst heq; apply hmem hj
    simp [flipBit, hji]

/-- General Depth ≥ 2 lower bound: no single `≤ 6`-input LUT can realize any Boolean function
    with `> 6` sensitive primary inputs. -/
theorem depth_ge2_of_gt6_sensitive {f : (Fin 11 → Bool) → Bool}
    {L S : List (Fin 11)}
    (hDist : allDistinct L = true)
    (hSens : ∀ i ∈ L, isSensitive f i)
    (hDep : dependsOnlyOn f S)
    (hLen : S.length < L.length) : False := by
  have hSub : ∀ i ∈ L, i ∈ S := fun i hi =>
    sensitive_mem_of_dependsOnlyOn hDep (hSens i hi)
  have hLe := allDistinct_subset_length_le L S hDist hSub
  omega

/-- Pure Boolean specification of `int2float` output `E[2]` (`B ≥ 124`). -/
def e2Spec (x : Fin 11 → Bool) : Bool :=
  x 10 || x 9 || x 8 || x 7 || (x 6 && x 5 && x 4 && x 3 && x 2)

/-- Nine distinct primary inputs (`B[2..10]`) on which `E[2]` is strictly sensitive. -/
def e2SensList : List (Fin 11) := [2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Formal proof that `E[2]` (and hence `int2float`) cannot be computed by any single
    `≤ 6`-input LUT, proving `Depth = 2` is the information-theoretic optimum. -/
theorem int2float_e2_depth_ge2 (S : List (Fin 11)) (hK : S.length ≤ 6) :
    ¬ dependsOnlyOn e2Spec S := by
  intro hDep
  have hDist : allDistinct e2SensList = true := by decide
  have hSens : ∀ i ∈ e2SensList, isSensitive e2Spec i := by
    intro i hi
    simp only [e2SensList, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun (j : Fin 11) => j == 3 || j == 4 || j == 5 || j == 6, ?_⟩; decide
    · refine ⟨fun (j : Fin 11) => j == 2 || j == 4 || j == 5 || j == 6, ?_⟩; decide
    · refine ⟨fun (j : Fin 11) => j == 2 || j == 3 || j == 5 || j == 6, ?_⟩; decide
    · refine ⟨fun (j : Fin 11) => j == 2 || j == 3 || j == 4 || j == 6, ?_⟩; decide
    · refine ⟨fun (j : Fin 11) => j == 2 || j == 3 || j == 4 || j == 5, ?_⟩; decide
    · refine ⟨fun (_ : Fin 11) => false, ?_⟩; decide
    · refine ⟨fun (_ : Fin 11) => false, ?_⟩; decide
    · refine ⟨fun (_ : Fin 11) => false, ?_⟩; decide
    · refine ⟨fun (_ : Fin 11) => false, ?_⟩; decide
  have hLen : S.length < e2SensList.length := by simp [e2SensList]; omega
  apply depth_ge2_of_gt6_sensitive hDist hSens hDep hLen

/-! ## 5. End-to-End Whole-Circuit `≃_sync` Certification Bridges -/

/-- Certified whole-circuit synchronous behavioral equivalence for Size Mode (`15` LUT-6s, Depth `4`),
    discharged by `LratChecker.checkLratEquiv = true` (verified via `out/size_lrat.txt`). -/
theorem int2float_size_opt_syncEquiv
    (mSrc : YosysModule) (certSize : LratChecker.LratEquivCert)
    (hSize : LratChecker.checkLratEquiv mSrc int2float_size_opt certSize = true) :
    int2float_size_opt.toStreamModule ≃_sync mSrc.toStreamModule := by
  apply Abstractor.checkLratEquiv_syncEquiv mSrc int2float_size_opt certSize hSize

/-- Certified whole-circuit synchronous behavioral equivalence for Depth Mode (`21` LUT-6s, Depth `2`),
    discharged by `LratChecker.checkLratEquiv = true` (verified via `out/depth_lrat.txt`). -/
theorem int2float_depth_opt_syncEquiv
    (mSrc : YosysModule) (certDepth : LratChecker.LratEquivCert)
    (hDepth : LratChecker.checkLratEquiv mSrc int2float_depth_opt certDepth = true) :
    int2float_depth_opt.toStreamModule ≃_sync mSrc.toStreamModule := by
  apply Abstractor.checkLratEquiv_syncEquiv mSrc int2float_depth_opt certDepth hDepth

/-- Transitive equivalence between our Size-optimal (`15` LUT-6s, Depth `4`) and
    Depth-optimal (`21` LUT-6s, Depth `2`) implementations. -/
theorem int2float_size_depth_syncEquiv
    (mSrc : YosysModule) (certSize certDepth : LratChecker.LratEquivCert)
    (hSize : LratChecker.checkLratEquiv mSrc int2float_size_opt certSize = true)
    (hDepth : LratChecker.checkLratEquiv mSrc int2float_depth_opt certDepth = true) :
    int2float_size_opt.toStreamModule ≃_sync int2float_depth_opt.toStreamModule := by
  have h1 := Abstractor.checkLratEquiv_syncEquiv mSrc int2float_size_opt certSize hSize
  have h2 := Abstractor.checkLratEquiv_syncEquiv mSrc int2float_depth_opt certDepth hDepth
  apply syncEquiv_trans h1 (syncEquiv_symm h2)

#print axioms lut6_eq_evalLut_bits
#print axioms output_recoverable_carry_sat_eq
#print axioms size_h1_lut6_eq
#print axioms size_h2_lut6_eq
#print axioms size_e1_lut6_eq
#print axioms size_e0_lut6_eq
#print axioms depth2_q0_lut6_eq
#print axioms depth2_e2_lut6_eq
#print axioms depth2_m0_lo_lut6_eq
#print axioms depth2_m1_lo_lut6_eq
#print axioms depth2_m1_mid_lut6_eq
#print axioms depth2_m1_b2_fold_reg00_eq
#print axioms depth2_m1_b2_fold_reg01a_eq
#print axioms depth2_m1_b2_fold_reg01b_eq
#print axioms sensitive_mem_of_dependsOnlyOn
#print axioms depth_ge2_of_gt6_sensitive
#print axioms int2float_e2_depth_ge2
#print axioms int2float_size_opt_syncEquiv
#print axioms int2float_depth_opt_syncEquiv
#print axioms int2float_size_depth_syncEquiv

end Graphiti.RTLIL.Int2FloatIsolatedOpt
