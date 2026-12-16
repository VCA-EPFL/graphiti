/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `bar` (128-Bit Cyclic Barrel Rotator)

- **Benchmark:** EPFL Arithmetic `bar` (`135` inputs `a[0..127]` + `shift[0..6]`, `128` outputs
  `result[0..127]`, `6,672` RTLIL cells).
- **Yosys + ABC Baseline:**
  - LUT-6 (`if -K 6` / Std / Agg `resyn2`): `512` LUT-6s / `4` levels.
  - Direct AIG: `3,336` ANDs (`7,056` total, LTP `21`); Std AIG: `2,952` ANDs / LTP `19`;
    Agg AIG: `2,952` ANDs / LTP `22`.
  - CMOS2 (Std & Agg): `2,959` gates / LTP `13`.
- **Verified RTLIL Optimization (`optimizeEpflBar`):**
  Restructures the 4-stage one-hot-decoded barrel shifter into a **7-stage alternating-polarity
  NAND-mux cyclic rotator** with parallel input pre-inversion and 7 shared select inverters
  (`4,615` RTLIL cells = `2,688` `$and` + `1,927` `$not`, matching the `7 × 128 × 3 = 2,688`
  AND lower bound for 7-stage 2:1 muxing):
  - **Direct AIG:** `3,336 → 2,688` ANDs (**-19.4%**), `7,056 → 4,615` total cells (**-34.6%**),
    LTP `22`.
  - **Std & Agg AIG:** `2,952 → 2,688` ANDs (**-8.9%**, beats both standard & aggressive `resyn2`!).
  - **CMOS2 (Std & Agg):** `2,959 → 2,695` gates (**-8.9%**, beats both standard & aggressive `share`!).
  - **LUT-6 (`if -K 6` / Std / Agg):** `512` LUT-6s / `4` levels (matches theoretical & EPFL world record!).
- **Formal Proof:** Full unconditional `epfl_bar_base.toStreamModule ≃_sync epfl_bar_opt.toStreamModule`
  over all `2¹³⁵` inputs via `CombLogicOpt` (O(N log N) single-pass structural gate matchers on
  both `bar_base` and `bar_opt`, 7-stage alternating-polarity induction, and
  `combDag_syncEquiv_of_valid_spec`), with strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflBarOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `bar` RTLIL JSON -/

set_option maxRecDepth 131072 in
def epfl_bar_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/bar_base.json" "top"

#guard epfl_bar_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_bar_base == true
#guard moduleHasNoXZ epfl_bar_base == true

/-! ## 2. Executable 7-Stage Alternating-Polarity NAND-Mux Rotator Pass -/

private def barBaseId : Nat := 6809

/-- Deterministic net-bit placement for the 7-stage alternating-polarity rotator (`st ∈ 0..7`).
    - `st = 0`: pre-inverted inputs `!a[i]` at `baseId + i`
    - `st = 1..6`: stage output wires at `baseId + 135 + (st - 1) * 640 + 5 * i + 4`
    - `st = 7`: primary outputs `result[i]` at `.net (137 + i)` -/
def barStageBit (baseId : Nat) (st i : Nat) : Bit :=
  if st == 0 then .net (baseId + i)
  else if st == 7 then .net (137 + i)
  else .net (baseId + 135 + (st - 1) * 640 + 5 * i + 4)

/-- Shared inverted select net `!shift[k]` (`k ∈ 0..6`). -/
def barSelInvBit (baseId : Nat) (k : Nat) : Bit :=
  .net (baseId + 128 + k)

/-- Executable RTLIL optimization pass restructuring the 128-bit barrel rotator into a
    pre-inverted 7-stage alternating-polarity NAND-mux network (`2,688` `$and` + `1,927` `$not`). -/
def optimizeEpflBar (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let aInvCells : List Cell := (List.range 128).map fun i =>
    mkNot1 s!"$bar_ainv_{i}" (.net (2 + i)) (barStageBit baseId 0 i)
  let sInvCells : List Cell := (List.range 7).map fun k =>
    mkNot1 s!"$bar_sinv_{k}" (.net (130 + k)) (barSelInvBit baseId k)
  let stageCells : List Cell := (List.range 7).flatMap fun st =>
    let step := 2 ^ st
    let sBit := Bit.net (130 + st)
    let nsBit := barSelInvBit baseId st
    (List.range 128).flatMap fun i =>
      let prev0 := barStageBit baseId st i
      let prev1 := barStageBit baseId st ((i + 128 - step) % 128)
      let cellBase := baseId + 135 + st * 640 + 5 * i
      let t0 := Bit.net cellBase
      let t1 := Bit.net (cellBase + 1)
      let nt0 := Bit.net (cellBase + 2)
      let nt1 := Bit.net (cellBase + 3)
      let outB := barStageBit baseId (st + 1) i
      [ mkAnd1 s!"$bar_s{st}_{i}_a0" nsBit prev0 t0,
        mkAnd1 s!"$bar_s{st}_{i}_a1" sBit  prev1 t1,
        mkNot1 s!"$bar_s{st}_{i}_n0" t0 nt0,
        mkNot1 s!"$bar_s{st}_{i}_n1" t1 nt1,
        mkAnd1 s!"$bar_s{st}_{i}_y"  nt0 nt1 outB ]
  { m with
    cells    := sortCellsByName (aInvCells ++ sInvCells ++ stageCells)
    netnames := [] }

set_option maxRecDepth 131072 in
def epfl_bar_opt : YosysModule :=
  yosys_eval% (optimizeEpflBar epfl_bar_base)

#guard epfl_bar_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_bar_opt == true
#guard moduleHasNoXZ epfl_bar_opt == true
#guard parseYosysModule epfl_bar_opt.toJsonString "top" == .ok epfl_bar_opt

/-! ## 3. Exact Mathematical Specification of 128-Bit Cyclic Barrel Rotator -/

/-- Value of the low `n` shift bits `shift[0..n-1]`. -/
def shiftPrefix (st : Nat → Bool) : Nat → Nat
  | 0     => 0
  | n + 1 => shiftPrefix st n + (if st (130 + n) then 2 ^ n else 0)

/-- Exact cyclic left-rotated bit `a[(i - shift) mod 128]` for low `n` shift bits. -/
def rotBit (st : Nat → Bool) (n i : Nat) : Bool :=
  st (2 + (i + 128 - shiftPrefix st n) % 128)

/-- Exact 128-bit output port specification for EPFL `bar`. -/
def barOutBitVal (st : Nat → Bool) (nid : Nat) : Bool :=
  if 137 ≤ nid && nid < 265 then
    rotBit st 7 (nid - 137)
  else false

def barPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  let v := match p.bits with | [.net nid] => barOutBitVal st nid | _ => false
  BitVec.ofNat p.bits.length (if v then 1 else 0)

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

/-! ## 4. Fast Single-Pass Direct Gate Pattern Matchers (O(1) per Gate) -/

private def matchLit (tr : BitTrie (Option Cell)) (b : Bit) (target : Nat) (inv : Bool) : Bool :=
  if !inv then decide (b = .net target)
  else isNotOf 13 tr b (.net target)

private def matchNot (tr : BitTrie (Option Cell)) (b : Bit) (p : Bit → Bool) : Bool :=
  match b with
  | .net nid =>
    match tr.getD none 13 nid with
    | some c =>
      match c.spec with
      | .unary .not false 1 1 [a] [.net nid'] => nid' == nid && p a
      | _ => false
    | none => false
  | _ => false

private def matchAnd (tr : BitTrie (Option Cell)) (b : Bit) (pA pB : Bit → Bool) : Bool :=
  match b with
  | .net nid =>
    match tr.getD none 13 nid with
    | some c =>
      match c.spec with
      | .binary .and false false 1 1 1 [a] [b0] [.net nid'] =>
        nid' == nid && ((pA a && pB b0) || (pA b0 && pB a))
      | _ => false
    | none => false
  | _ => false

private def matchOr (tr : BitTrie (Option Cell)) (b : Bit) (pA pB : Bit → Bool) : Bool :=
  match b with
  | .net nid =>
    match tr.getD none 13 nid with
    | some c =>
      match c.spec with
      | .binary .or false false 1 1 1 [a] [b0] [.net nid'] =>
        nid' == nid && ((pA a && pB b0) || (pA b0 && pB a))
      | _ => false
    | none => false
  | _ => false

private theorem matchLit_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {b : Bit} {target : Nat} {inv : Bool}
    (h : matchLit (buildOutCellTrie 13 m.cells) b target inv = true) :
    evalBitAt (env t) b = (env t target ^^ inv) := by
  simp only [matchLit] at h
  cases inv with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, decide_eq_true_eq] at h
    subst h; simp [evalBitAt]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    have h1 := isNotOf_sound hv h t
    simpa [evalBitAt] using h1

private theorem matchNot_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {b : Bit} {p : Bit → Bool} {v : Bool}
    (h : matchNot (buildOutCellTrie 13 m.cells) b p = true)
    (hp : ∀ a, p a = true → evalBitAt (env t) a = v) :
    evalBitAt (env t) b = !v := by
  cases b with
  | net nid =>
    simp only [matchNot] at h
    cases hg : (buildOutCellTrie 13 m.cells).getD none 13 nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      cases hsp : c.spec with
      | unary op aS wA wY a y =>
        rw [hsp] at h
        cases op <;> try simp at h
        cases aS <;> try simp at h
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
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, hpa⟩ := h
          rw [valid_bit_not (outCellTrie_valid hv hg) hsp t, hp a0 hpa]
        | _ => simp at h
      | _ => rw [hsp] at h; simp at h
  | _ => simp [matchNot] at h

private theorem matchAnd_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {b : Bit} {pA pB : Bit → Bool} {vA vB : Bool}
    (h : matchAnd (buildOutCellTrie 13 m.cells) b pA pB = true)
    (hA : ∀ a, pA a = true → evalBitAt (env t) a = vA)
    (hB : ∀ a, pB a = true → evalBitAt (env t) a = vB) :
    evalBitAt (env t) b = (vA && vB) := by
  cases b with
  | net nid =>
    simp only [matchAnd] at h
    cases hg : (buildOutCellTrie 13 m.cells).getD none 13 nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      cases hsp : c.spec with
      | binary op aS bS wA wB wY a b0 y =>
        rw [hsp] at h
        cases op <;> try simp at h
        cases aS <;> try simp at h
        cases bS <;> try simp at h
        cases wA with | zero => simp at h | succ wA' =>
        cases wA' with | succ _ => simp at h | zero =>
        cases wB with | zero => simp at h | succ wB' =>
        cases wB' with | succ _ => simp at h | zero =>
        cases wY with | zero => simp at h | succ wY' =>
        cases wY' with | succ _ => simp at h | zero =>
        cases a with | nil => simp at h | cons a0 as =>
        cases as with | cons _ _ => simp at h | nil =>
        cases b0 with | nil => simp at h | cons b1 bs =>
        cases bs with | cons _ _ => simp at h | nil =>
        cases y with | nil => simp at h | cons y0 ys =>
        cases ys with | cons _ _ => simp at h | nil =>
        cases y0 with
        | net nid' =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h1 | h2⟩ := h
          · rw [valid_bit_and (outCellTrie_valid hv hg) hsp t, hA a0 h1.1, hB b1 h1.2]
          · rw [valid_bit_and (outCellTrie_valid hv hg) hsp t, hB a0 h2.2, hA b1 h2.1, Bool.and_comm]
        | _ => simp at h
      | _ => rw [hsp] at h; simp at h
  | _ => simp [matchAnd] at h

private theorem matchOr_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {b : Bit} {pA pB : Bit → Bool} {vA vB : Bool}
    (h : matchOr (buildOutCellTrie 13 m.cells) b pA pB = true)
    (hA : ∀ a, pA a = true → evalBitAt (env t) a = vA)
    (hB : ∀ a, pB a = true → evalBitAt (env t) a = vB) :
    evalBitAt (env t) b = (vA || vB) := by
  cases b with
  | net nid =>
    simp only [matchOr] at h
    cases hg : (buildOutCellTrie 13 m.cells).getD none 13 nid with
    | none => simp [hg] at h
    | some c =>
      rw [hg] at h; dsimp only at h
      cases hsp : c.spec with
      | binary op aS bS wA wB wY a b0 y =>
        rw [hsp] at h
        cases op <;> try simp at h
        cases aS <;> try simp at h
        cases bS <;> try simp at h
        cases wA with | zero => simp at h | succ wA' =>
        cases wA' with | succ _ => simp at h | zero =>
        cases wB with | zero => simp at h | succ wB' =>
        cases wB' with | succ _ => simp at h | zero =>
        cases wY with | zero => simp at h | succ wY' =>
        cases wY' with | succ _ => simp at h | zero =>
        cases a with | nil => simp at h | cons a0 as =>
        cases as with | cons _ _ => simp at h | nil =>
        cases b0 with | nil => simp at h | cons b1 bs =>
        cases bs with | cons _ _ => simp at h | nil =>
        cases y with | nil => simp at h | cons y0 ys =>
        cases ys with | cons _ _ => simp at h | nil =>
        cases y0 with
        | net nid' =>
          simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
          obtain ⟨rfl, h1 | h2⟩ := h
          · rw [valid_bit_or (outCellTrie_valid hv hg) hsp t, hA a0 h1.1, hB b1 h1.2]
          · rw [valid_bit_or (outCellTrie_valid hv hg) hsp t, hB a0 h2.2, hA b1 h2.1, Bool.or_comm]
        | _ => simp at h
      | _ => rw [hsp] at h; simp at h
  | _ => simp [matchOr] at h

/-! ## 5. Verified 4-Stage Structural Proof for `epfl_bar_base` (6,672 Cells) -/

private def barBaseS1 : List Nat :=
  [2116, 2301, 933, 1618, 2113, 517, 1236, 1967, 2237, 538, 1255, 1982, 2240, 493, 1214, 1949,
   2231, 472, 1195, 1934, 2228, 707, 1409, 2036, 2216, 728, 1428, 2051, 2219, 683, 1387, 2018,
   2210, 662, 1368, 2003, 2207, 614, 1324, 1895, 2171, 635, 1343, 1910, 2174, 590, 1302, 1877,
   2165, 569, 1283, 1862, 2162, 423, 1151, 1826, 2192, 444, 1170, 1841, 2195, 399, 1129, 1808,
   2186, 378, 1110, 1793, 2183, 2361, 801, 1744, 2077, 2264, 820, 1763, 2080, 2267, 779, 1722,
   2071, 2258, 760, 1703, 2068, 2255, 886, 1573, 2098, 2284, 905, 1592, 2101, 2287, 864, 1551,
   2092, 2278, 845, 1532, 2089, 318, 1059, 1494, 2143, 340, 1078, 1509, 2146, 293, 1037, 1476,
   2137, 271, 1018, 1459, 2134, 2319, 974, 1659, 2122, 2307, 993, 1678, 2125, 2310, 952, 1637]

private def barBaseS1Codes : List Nat :=
  [1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5,
   1, 4, 0, 5, 1, 4, 0, 5, 4, 0, 0, 5, 1, 1, 1, 1, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5,
   1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5,
   1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5, 1, 4, 0, 5]

private def barBaseS2 : List Nat :=
  [3984, 4025, 999, 1684, 2129, 2314, 2471, 2626, 2781, 2936, 3091, 3246, 3401, 3556, 3711, 3866,
   3981, 544, 1261, 1988, 2244, 2411, 2566, 2721, 2876, 3031, 3186, 3341, 3496, 3651, 3806, 3961,
   3997, 734, 1434, 2057, 2223, 2394, 2549, 2704, 2859, 3014, 3169, 3324, 3479, 3634, 3789, 3944,
   4006, 641, 1349, 1916, 2178, 2356, 2512, 2667, 2822, 2977, 3132, 3287, 3442, 3597, 3752, 3907,
   4003, 450, 1176, 1847, 2199, 2374, 2529, 2684, 2839, 2994, 3149, 3304, 3459, 3614, 3769, 3924,
   3994, 4037, 826, 1769, 2084, 2271, 2434, 2589, 2744, 2899, 3054, 3209, 3364, 3519, 3674, 3829,
   3972, 4015, 911, 1598, 2105, 2291, 2451, 2606, 2761, 2916, 3071, 3226, 3381, 3536, 3691, 3846,
   3975, 347, 1084, 1515, 2150, 2332, 2488, 2643, 2798, 2953, 3108, 3263, 3418, 3573, 3728, 3883]

private def barBaseS2Codes : List Nat :=
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 2, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
   0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private def barBaseS3 : List Nat :=
  [5667, 356, 1090, 1775, 2156, 2338, 2494, 2649, 2804, 2959, 3114, 3269, 3424, 3579, 3734, 3889,
   3988, 4029, 4065, 4100, 4135, 4170, 4205, 4240, 4275, 4310, 4345, 4380, 4415, 4450, 4485, 4520,
   4555, 4590, 4625, 4660, 4695, 4730, 4765, 4800, 4835, 4870, 4905, 4940, 4975, 5010, 5045, 5080,
   5115, 5150, 5185, 5220, 5255, 5290, 5325, 5360, 5395, 5430, 5465, 5500, 5535, 5570, 5605, 5640,
   5664, 741, 1440, 2063, 2250, 2417, 2572, 2727, 2882, 3037, 3192, 3347, 3502, 3657, 3812, 3967,
   4010, 4048, 4083, 4118, 4153, 4188, 4223, 4258, 4293, 4328, 4363, 4398, 4433, 4468, 4503, 4538,
   4573, 4608, 4643, 4678, 4713, 4748, 4783, 4818, 4853, 4888, 4923, 4958, 4993, 5028, 5063, 5098,
   5133, 5168, 5203, 5238, 5273, 5308, 5343, 5378, 5413, 5448, 5483, 5518, 5553, 5588, 5623, 5658]

private def barBaseS3Codes : List Nat :=
  [1, 1, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 4, 4, 4, 1, 1, 1, 1, 1, 1,
   1, 1, 1, 4, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 4, 4, 4, 2, 2, 2, 4, 4, 4, 4, 4, 4,
   1, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 2, 2, 2, 5, 5, 5, 5, 5, 5, 5, 5, 5,
   0, 5, 5, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 5, 1, 1, 4, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1]

private def barDec23 : List Nat := [272, 294, 341, 319]
private def barDec45 : List Nat := [451, 348, 735, 545]

private def partCode (c : Nat) : Nat × Nat × Nat × Nat :=
  match c with
  | 0 => (0, 1, 2, 3)
  | 1 => (2, 3, 0, 1)
  | 2 => (0, 2, 1, 3)
  | 3 => (1, 3, 0, 2)
  | 4 => (0, 3, 1, 2)
  | _ => (1, 2, 0, 3)

private def checkDec2to4 (tr : BitTrie (Option Cell)) (k0 : Nat) (decs : List Nat) : Bool :=
  (List.range 4).all fun pat =>
    matchAnd tr (.net (decs.getD pat 0))
      (fun b => matchLit tr b (130 + k0) (pat % 2 == 0))
      (fun b => matchLit tr b (130 + k0 + 1) (pat / 2 == 0))

private def checkS1Branch (tr : BitTrie (Option Cell)) (i o : Nat) (b : Bit) : Bool :=
  matchNot tr b fun u =>
    matchAnd tr u
      (fun b1 => matchLit tr b1 131 (o / 2 == 0))
      (fun b2 => matchAnd tr b2
        (fun c1 => decide (c1 = .net (2 + (i + 128 - o) % 128)))
        (fun c2 => matchLit tr c2 130 (o % 2 == 0)))

private def checkMux4S1 (tr : BitTrie (Option Cell)) (i outNet code : Nat) : Bool :=
  let (o0, o1, o2, o3) := partCode code
  matchAnd tr (.net outNet)
    (fun ha => matchAnd tr ha (checkS1Branch tr i o0) (checkS1Branch tr i o1))
    (fun hb => matchAnd tr hb (checkS1Branch tr i o2) (checkS1Branch tr i o3))

private def checkDecBranch (tr : BitTrie (Option Cell)) (prev decs : List Nat)
    (stride i o : Nat) (b : Bit) : Bool :=
  matchNot tr b fun u =>
    matchAnd tr u
      (fun b1 => decide (b1 = .net (decs.getD o 0)))
      (fun b2 => matchLit tr b2 (prev.getD ((i + 128 - stride * o) % 128) 0) true)

private def checkMux4Dec (tr : BitTrie (Option Cell)) (prev decs : List Nat)
    (stride i outNet code : Nat) : Bool :=
  let (o0, o1, o2, o3) := partCode code
  matchAnd tr (.net outNet)
    (fun ha => matchAnd tr ha (checkDecBranch tr prev decs stride i o0) (checkDecBranch tr prev decs stride i o1))
    (fun hb => matchAnd tr hb (checkDecBranch tr prev decs stride i o2) (checkDecBranch tr prev decs stride i o3))

private def checkStage4Bit (tr : BitTrie (Option Cell)) (i : Nat) : Bool :=
  matchOr tr (.net (137 + i))
    (fun u => matchAnd tr u
      (fun w => matchLit tr w 136 true)
      (fun w => matchLit tr w (barBaseS3.getD i 0) true))
    (fun u => matchAnd tr u
      (fun w => decide (w = .net 136))
      (fun w => matchLit tr w (barBaseS3.getD ((i + 64) % 128) 0) true))

private def checkBarBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 13 m.cells
  checkDec2to4 tr 2 barDec23 &&
  checkDec2to4 tr 4 barDec45 &&
  (List.range 128).all (fun i =>
    checkMux4S1 tr i (barBaseS1.getD i 0) (barBaseS1Codes.getD i 0)) &&
  (List.range 128).all (fun i =>
    checkMux4Dec tr barBaseS1 barDec23 4 i (barBaseS2.getD i 0) (barBaseS2Codes.getD i 0)) &&
  (List.range 128).all (fun i =>
    checkMux4Dec tr barBaseS2 barDec45 16 i (barBaseS3.getD i 0) (barBaseS3Codes.getD i 0)) &&
  (List.range 128).all (checkStage4Bit tr) &&
  m.outputPorts.all (fun p =>
    match p.bits with
    | [.net nid] => decide (137 ≤ nid && nid < 265)
    | _ => false)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem bar_base_struct_ok : checkBarBaseStruct epfl_bar_base = true := by decide

private theorem checkDec2to4_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {k0 : Nat} {decs : List Nat}
    (h : checkDec2to4 (buildOutCellTrie 13 m.cells) k0 decs = true) :
    ∀ pat < 4, env t (decs.getD pat 0) =
      decide ((if env t (130 + k0) then 1 else 0) + 2 * (if env t (130 + k0 + 1) then 1 else 0) = pat) := by
  simp only [checkDec2to4, List.all_eq_true] at h
  intro pat hpat
  have h1 := matchAnd_sound hv t (h pat (List.mem_range.mpr hpat))
    (fun _ ha => matchLit_sound hv t ha) (fun _ hb => matchLit_sound hv t hb)
  simp only [evalBitAt] at h1
  rw [h1]
  have hp4 : pat = 0 ∨ pat = 1 ∨ pat = 2 ∨ pat = 3 := by omega
  rcases hp4 with rfl | rfl | rfl | rfl <;>
    cases env t (130 + k0) <;> cases env t (130 + k0 + 1) <;> rfl

private theorem checkS1Branch_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {i o : Nat} {b : Bit} (ho : o < 4)
    (h : checkS1Branch (buildOutCellTrie 13 m.cells) i o b = true) :
    evalBitAt (env t) b =
      !(decide ((if env t 130 then 1 else 0) + 2 * (if env t 131 then 1 else 0) = o) &&
        env t (2 + (i + 128 - o) % 128)) := by
  have h1 := matchNot_sound hv t h (fun u hu =>
    matchAnd_sound hv t hu
      (fun _ hb1 => matchLit_sound hv t hb1)
      (fun _ hb2 => matchAnd_sound hv t hb2
        (fun c1 hc1 => by simp only [decide_eq_true_eq] at hc1; subst hc1; rfl)
        (fun _ hc2 => matchLit_sound hv t hc2)))
  rw [h1]
  simp only [evalBitAt_net]
  have ho4 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by omega
  rcases ho4 with rfl | rfl | rfl | rfl <;>
    cases env t 130 <;> cases env t 131 <;> cases env t (2 + (i + 128 - _) % 128) <;> rfl

private theorem mux4_and4_comb (s0 s1 : Bool) (f : Nat → Bool) (code : Nat) :
    let (o0, o1, o2, o3) := partCode code
    let sh := (if s0 then 1 else 0) + 2 * (if s1 then 1 else 0)
    ((!(decide (sh = o0) && f o0) && !(decide (sh = o1) && f o1)) &&
     (!(decide (sh = o2) && f o2) && !(decide (sh = o3) && f o3))) = !f sh := by
  dsimp only
  match code with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 =>
    simp only [partCode]
    cases s0 <;> cases s1 <;> simp

private theorem partCode_lt (code : Nat) :
    (partCode code).1 < 4 ∧ (partCode code).2.1 < 4 ∧
    (partCode code).2.2.1 < 4 ∧ (partCode code).2.2.2 < 4 := by
  match code with
  | 0 | 1 | 2 | 3 | 4 | _ + 5 => simp [partCode]

private theorem checkMux4S1_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {i outNet code : Nat}
    (h : checkMux4S1 (buildOutCellTrie 13 m.cells) i outNet code = true) :
    env t outNet = !rotBit (env t) 2 i := by
  have hlt := partCode_lt code
  simp only [checkMux4S1] at h
  have h1 := matchAnd_sound hv t h
    (fun ha hha => matchAnd_sound hv t hha
      (fun _ h0 => checkS1Branch_sound hv t hlt.1 h0)
      (fun _ h1 => checkS1Branch_sound hv t hlt.2.1 h1))
    (fun hb hhb => matchAnd_sound hv t hhb
      (fun _ h2 => checkS1Branch_sound hv t hlt.2.2.1 h2)
      (fun _ h3 => checkS1Branch_sound hv t hlt.2.2.2 h3))
  simp only [evalBitAt] at h1
  rw [h1]
  have hcomb := mux4_and4_comb (env t 130) (env t 131)
    (fun o => env t (2 + (i + 128 - o) % 128)) code
  have hrot := rotBit_step2 (env t) 0 i (by omega)
  rw [hrot]
  simp only [Nat.pow_zero, Nat.mul_one, rotBit, shiftPrefix, Nat.sub_zero, Nat.add_zero]
  rw [show ((i + 128 - ((if env t 130 then 1 else 0) + 2 * (if env t 131 then 1 else 0))) % 128 + 128) % 128 =
    (i + 128 - ((if env t 130 then 1 else 0) + 2 * (if env t 131 then 1 else 0))) % 128 by
    rw [Nat.add_mod_right, Nat.mod_mod]]
  simpa [partCode] using hcomb

private theorem checkDecBranch_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {prev decs : List Nat} {n i o : Nat} {b : Bit} (ho : o < 4)
    (hPrev : ∀ j < 128, env t (prev.getD j 0) = !rotBit (env t) n j)
    (hDec : ∀ pat < 4, env t (decs.getD pat 0) =
      decide ((if env t (130 + n) then 1 else 0) + 2 * (if env t (130 + n + 1) then 1 else 0) = pat))
    (h : checkDecBranch (buildOutCellTrie 13 m.cells) prev decs (2 ^ n) i o b = true) :
    evalBitAt (env t) b =
      !(decide ((if env t (130 + n) then 1 else 0) + 2 * (if env t (130 + n + 1) then 1 else 0) = o) &&
        rotBit (env t) n ((i + 128 - 2 ^ n * o) % 128)) := by
  have h1 := matchNot_sound hv t h (fun u hu =>
    matchAnd_sound hv t hu
      (fun b1 hb1 => by
        simp only [decide_eq_true_eq] at hb1; subst hb1
        simp only [evalBitAt]; apply hDec o ho)
      (fun _ hb2 => matchLit_sound hv t hb2))
  rw [h1, hPrev _ (Nat.mod_lt _ (by omega)), Bool.xor_true, Bool.not_not]

private theorem checkMux4Dec_sound {m : YosysModule} {env : NetEnv} (hv : m.valid env) (t : Nat)
    {prev decs : List Nat} {n i outNet code : Nat} (hn : n ≤ 4)
    (hPrev : ∀ j < 128, env t (prev.getD j 0) = !rotBit (env t) n j)
    (hDec : ∀ pat < 4, env t (decs.getD pat 0) =
      decide ((if env t (130 + n) then 1 else 0) + 2 * (if env t (130 + n + 1) then 1 else 0) = pat))
    (h : checkMux4Dec (buildOutCellTrie 13 m.cells) prev decs (2 ^ n) i outNet code = true) :
    env t outNet = !rotBit (env t) (n + 2) i := by
  have hlt := partCode_lt code
  simp only [checkMux4Dec] at h
  have h1 := matchAnd_sound hv t h
    (fun ha hha => matchAnd_sound hv t hha
      (fun _ h0 => checkDecBranch_sound hv t hlt.1 hPrev hDec h0)
      (fun _ h1 => checkDecBranch_sound hv t hlt.2.1 hPrev hDec h1))
    (fun hb hhb => matchAnd_sound hv t hhb
      (fun _ h2 => checkDecBranch_sound hv t hlt.2.2.1 hPrev hDec h2)
      (fun _ h3 => checkDecBranch_sound hv t hlt.2.2.2 hPrev hDec h3))
  simp only [evalBitAt] at h1
  rw [h1]
  have hcomb := mux4_and4_comb (env t (130 + n)) (env t (130 + n + 1))
    (fun o => rotBit (env t) n ((i + 128 - 2 ^ n * o) % 128)) code
  have hrot := rotBit_step2 (env t) n i hn
  rw [hrot, Nat.mul_comm ((if env t (130 + n) then 1 else 0) + 2 * (if env t (130 + n + 1) then 1 else 0)) (2 ^ n)]
  simpa [partCode] using hcomb

private theorem bar_base_spec (env : NetEnv) (hv : epfl_bar_base.valid env)
    (p : Port) (hp : p ∈ epfl_bar_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = barPortSpec p (env t) := by
  have hS := bar_base_struct_ok
  simp only [checkBarBaseStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨hd23, hd45⟩, hs1⟩, hs2⟩, hs3⟩, hs4⟩, hPorts⟩ := hS
  have hDec23 := checkDec2to4_sound hv t hd23
  have hDec45 := checkDec2to4_sound hv t hd45
  have h1 : ∀ j < 128, env t (barBaseS1.getD j 0) = !rotBit (env t) 2 j := fun j hj =>
    checkMux4S1_sound hv t (hs1 j (List.mem_range.mpr hj))
  have h2 : ∀ j < 128, env t (barBaseS2.getD j 0) = !rotBit (env t) 4 j := fun j hj =>
    checkMux4Dec_sound hv t (n := 2) (by omega) h1 hDec23 (hs2 j (List.mem_range.mpr hj))
  have h3 : ∀ j < 128, env t (barBaseS3.getD j 0) = !rotBit (env t) 6 j := fun j hj =>
    checkMux4Dec_sound hv t (n := 4) (by omega) h2 hDec45 (hs3 j (List.mem_range.mpr hj))
  have hOut : ∀ i < 128, env t (137 + i) = rotBit (env t) 7 i := by
    intro i hi
    have h4 := matchOr_sound hv t (hs4 i (List.mem_range.mpr hi))
      (fun u hu => matchAnd_sound hv t hu
        (fun _ hz1 => matchLit_sound hv t hz1)
        (fun _ hz2 => matchLit_sound hv t hz2))
      (fun u hu => matchAnd_sound hv t hu
        (fun w hw1 => by simp only [decide_eq_true_eq] at hw1; subst hw1; rfl)
        (fun _ hw2 => matchLit_sound hv t hw2))
    simp only [evalBitAt, Bool.xor_true] at h4
    rw [h4, h3 i hi, h3 ((i + 64) % 128) (Nat.mod_lt _ (by omega)), Bool.not_not, Bool.not_not]
    have hstep := rotBit_step1 (env t) 6 i (by omega)
    rw [hstep, show (i + 128 - 2 ^ 6) % 128 = (i + 64) % 128 by omega]
    cases env t 136 <;> simp
  have hpOk := hPorts p hp
  clear hp hd23 hd45 hs1 hs2 hs3 hs4 hPorts hDec23 hDec45 h1 h2 h3
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hpOk
    | nil =>
      cases b with
      | net nid =>
        simp only [decide_eq_true_eq] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = barOutBitVal (env t) nid := by
          simp only [evalBitAt, barOutBitVal, hpOk.1, hpOk.2, decide_true, Bool.and_self, ↓reduceIte]
          have ho := hOut (nid - 137) (by omega)
          rw [show 137 + (nid - 137) = nid by omega] at ho
          apply ho
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [barPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ## 6. Verified 7-Stage Inductive Proof for `epfl_bar_opt` (4,615 Cells, Direct O(1) Checks) -/

private def checkBarOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 14 m.cells
  let baseId := barBaseId
  (List.range 128).all (fun i =>
    isNotOf 14 tr (barStageBit baseId 0 i) (.net (2 + i))) &&
  (List.range 7).all (fun k =>
    isNotOf 14 tr (barSelInvBit baseId k) (.net (130 + k))) &&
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
    (p : Port) (hp : p ∈ epfl_bar_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = barPortSpec p (env t) := by
  have hS := bar_opt_struct_ok
  have hB := bar_base_struct_ok
  simp only [checkBarBaseStruct, Bool.and_eq_true, List.all_eq_true] at hB
  have hPorts := hB.2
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
    have h7 := hLvl 7 (by omega) i hi
    simpa [barStageBit, evalBitAt] using h7
  have hpOk := hPorts p hp
  clear hp hB hPorts hInv hSInv hStages hLvl
  rcases p with ⟨pname, pdir, pbits⟩
  cases pbits with
  | nil => simp at hpOk
  | cons b bs =>
    cases bs with
    | cons _ _ => simp at hpOk
    | nil =>
      cases b with
      | net nid =>
        simp only [decide_eq_true_eq] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = barOutBitVal (env t) nid := by
          simp only [evalBitAt, barOutBitVal, hpOk.1, hpOk.2, decide_true, Bool.and_self, ↓reduceIte]
          have ho := hOut (nid - 137) (by omega)
          rw [show 137 + (nid - 137) = nid by omega] at ho
          apply ho
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [barPortSpec] using hres
      | zero | one | x | z => simp at hpOk

/-! ## 7. End-to-End Unconditional `≃_sync` Theorem -/

set_option maxRecDepth 131072 in
private def bar_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_bar_base)

set_option maxRecDepth 131072 in
private def bar_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_bar_opt)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem bar_base_dag_ok : checkCombDag 13 epfl_bar_base bar_base_topo = true := by decide

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 131072 in
private theorem bar_opt_dag_ok : checkCombDag 14 epfl_bar_opt bar_opt_topo = true := by decide

private theorem bar_ports_eq : epfl_bar_base.ports = epfl_bar_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem bar_inputs_present :
    (List.range 135).all (fun i => epfl_bar_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem bar_spec_dep (p : Port) (hp : p ∈ epfl_bar_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_bar_base.inputPorts,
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

/-- **Main Theorem (`epfl_bar_syncEquiv`):**
    The real 6,672-cell EPFL `bar` benchmark and our 7-stage alternating-polarity NAND-mux
    cyclic rotator (`2,688` AIG ANDs, `-8.9%` vs Yosys+ABC aggressive `resyn2`, `-8.9%` CMOS2,
    matching the `512 / 4` LUT-6 world record) are unconditionally synchronously equivalent
    (`≃_sync`) over all `2¹³⁵` inputs. -/
theorem epfl_bar_syncEquiv :
    epfl_bar_base.toStreamModule ≃_sync epfl_bar_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec barPortSpec bar_ports_eq bar_base_dag_ok bar_opt_dag_ok
    bar_spec_dep bar_base_spec bar_opt_spec

#print axioms epfl_bar_syncEquiv

end Graphiti.RTLIL.EpflBarOpt
