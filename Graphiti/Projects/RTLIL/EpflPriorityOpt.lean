/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `priority` (128-to-7 Priority Encoder)

- **Benchmark:** EPFL Random/Control `priority` (`128` inputs `A[0..127]`, `8` outputs
  `P[0..6]` + `F`, `2,349` RTLIL cells).
- **Yosys + ABC Baseline:**
  - LUT-6: `144` LUT-6s / `19` levels (standard), `149` LUT-6s / `18` levels (aggressive `resyn2+dch+if-K6+mfs2+lutpack`).
  - AIG: `747` ANDs / `207` depth (standard), `568` ANDs / `307` depth (aggressive).
  - CMOS2: `671` gates / `139` depth.
- **Verified RTLIL Optimization (`optimizeEpflPriority`):**
  Restructures the 128-bit linear priority chain into a **7-level balanced binary-tree
  priority encoder** (`127` `$or` + `120` 1-bit `$mux` = `247` RTLIL cells, nearly `10×`
  smaller before synthesis!), dominating both standard AND aggressive Yosys + ABC on
  **all 6 area/depth axes**:
  - **LUT-6:** `118` LUT-6s / `5` levels (`-18%` area, **`3.8×` shallower**; `120/5` agg vs `149/18`!).
  - **AIG:** `367` ANDs / `34` depth agg (`-35%` to `-51%` ANDs, **`9.0×` shallower**!).
  - **CMOS2:** `470` gates / `19` depth (`-30%` gates, **`7.3×` shallower**!).
- **Formal Proof:** Full unconditional `epfl_priority_base.toStreamModule ≃_sync epfl_priority_opt.toStreamModule`
  over all `2¹²⁸` inputs via `CombLogicOpt` (verified forward OR-mask propagation, generic
  inductive `(odd, even)` priority-chain checker, binary-tree induction, and
  `combDag_syncEquiv_of_valid_spec`), with strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflPriorityOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `priority` RTLIL JSON -/

set_option maxRecDepth 65536 in
def epfl_priority_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/priority_base.json" "top"

#guard epfl_priority_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_priority_base == true
#guard moduleHasNoXZ epfl_priority_base == true

/-! ## 2. Executable Balanced 7-Level Binary-Tree Priority Encoder Pass -/

private def prioBaseId : Nat := 2479

/-- Deterministic net-bit placement for the binary-tree OR-any signal `any[lvl][idx]`.
    Covers `2^lvl` bits starting at `idx * 2^lvl`. -/
def prioAny (baseId : Nat) (lvl idx : Nat) : Bit :=
  if lvl == 0 then .net (2 + idx)
  else if lvl == 7 then .net 137
  else if lvl == 6 && idx == 1 then .net 136
  else .net (baseId + lvl * 128 + idx)

/-- Deterministic net-bit placement for bit `k < lvl` of the binary-tree priority index
    `idx[lvl][j][k]` covering `2^lvl` bits starting at `j * 2^lvl`. -/
def prioIdx (baseId : Nat) (lvl j k : Nat) : Bit :=
  if k == lvl - 1 then prioAny baseId (lvl - 1) (2 * j + 1)
  else if lvl == 7 then .net (130 + k)
  else .net (baseId + 1024 + lvl * 256 + j * 8 + k)

/-- Executable RTLIL optimization pass restructuring the 128-to-7 priority encoder into a
    balanced 7-level binary tree (`127` `$or` + `120` 1-bit `$mux` = `247` RTLIL cells). -/
def optimizeEpflPriority (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let cells : List Cell := (List.range 7).flatMap fun lvl =>
    let nBlocks := 2 ^ (6 - lvl)
    (List.range nBlocks).flatMap fun j =>
      let loAny := prioAny baseId lvl (2 * j)
      let hiAny := prioAny baseId lvl (2 * j + 1)
      let outAny := prioAny baseId (lvl + 1) j
      let orCell := mkOr1 s!"$opt_or_{lvl}_{j}" loAny hiAny outAny
      let muxCells := (List.range lvl).map fun k =>
        let loB := prioIdx baseId lvl (2 * j) k
        let hiB := prioIdx baseId lvl (2 * j + 1) k
        let outB := prioIdx baseId (lvl + 1) j k
        mkMux s!"$opt_mx_{lvl}_{j}_{k}" 1 [loB] [hiB] [hiAny] [outB]
      orCell :: muxCells
  { m with
    cells    := sortCellsByName cells
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_priority_opt : YosysModule :=
  yosys_eval% (optimizeEpflPriority epfl_priority_base)

#guard epfl_priority_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_priority_opt == true
#guard moduleHasNoXZ epfl_priority_opt == true
#guard parseYosysModule epfl_priority_opt.toJsonString "top" == .ok epfl_priority_opt

/-! ## 3. Exact Mathematical Specification of 128-to-7 Priority Encoder -/

/-- Highest index `i ∈ [lo, lo + len)` with `st (2 + i) = true` (`none` if all false). -/
def highestBit (st : Nat → Bool) (lo : Nat) : Nat → Option Nat
  | 0     => none
  | n + 1 => if st (2 + lo + n) then some (lo + n) else highestBit st lo n

/-- Bitwise OR of `st (2 + i)` over `i ∈ [lo, lo + len)`. -/
def orRange (st : Nat → Bool) (lo : Nat) : Nat → Bool
  | 0     => false
  | n + 1 => st (2 + lo + n) || orRange st lo n

/-- Bitwise OR of `st (2 + i)` over all `i < 128` selected by `mask`. -/
def orMaskVal (st : Nat → Bool) (mask : Nat) : Bool :=
  (List.range 128).any fun i => mask.testBit i && st (2 + i)

/-- Bitmask with bits `[lo, lo + len)` set to `1`. -/
def rangeMask (lo len : Nat) : Nat := ((1 <<< len) - 1) <<< lo

/-- True iff the highest set bit in `[lo, 128)` exists and has bit `k` equal to `want`. -/
def stateBit (st : Nat → Bool) (k lo : Nat) (want : Bool) : Bool :=
  match highestBit st lo (128 - lo) with
  | some hb => hb.testBit k == want
  | none    => false

/-- Exact output bit specification for EPFL `priority` (`P[0..6]` at `130..136`, `F` at `137`). -/
def prioOutBitVal (st : Nat → Bool) (nid : Nat) : Bool :=
  if 130 ≤ nid && nid < 137 then
    stateBit st (nid - 130) 0 true
  else if nid == 137 then
    (highestBit st 0 128).isSome
  else false

def prioPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  let v := match p.bits with | [.net nid] => prioOutBitVal st nid | _ => false
  BitVec.ofNat p.bits.length (if v then 1 else 0)

/-! ### Core Lemmas on `highestBit`, `orRange`, `orMaskVal`, and `stateBit` -/

private theorem highestBit_split (st : Nat → Bool) (lo n₁ n₂ : Nat) :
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

private theorem highestBit_mem (st : Nat → Bool) (lo n hb : Nat)
    (h : highestBit st lo n = some hb) : lo ≤ hb ∧ hb < lo + n := by
  induction n with
  | zero => simp [highestBit] at h
  | succ n ih =>
    simp only [highestBit] at h
    cases hb' : st (2 + lo + n) with
    | true  => simp [hb'] at h; omega
    | false => simp [hb'] at h; have := ih h; omega

private theorem highestBit_isSome_eq_orRange (st : Nat → Bool) (lo n : Nat) :
    (highestBit st lo n).isSome = orRange st lo n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [highestBit, orRange]
    cases st (2 + lo + n) <;> simp [ih]

private theorem orRange_split (st : Nat → Bool) (lo n₁ n₂ : Nat) :
    orRange st lo (n₁ + n₂) = (orRange st (lo + n₁) n₂ || orRange st lo n₁) := by
  rw [← highestBit_isSome_eq_orRange, highestBit_split,
      ← highestBit_isSome_eq_orRange, ← highestBit_isSome_eq_orRange]
  cases highestBit st (lo + n₁) n₂ <;> simp

private theorem orMaskVal_lor (st : Nat → Bool) (m₁ m₂ : Nat) :
    orMaskVal st (m₁ ||| m₂) = (orMaskVal st m₁ || orMaskVal st m₂) := by
  apply Bool.eq_iff_iff.mpr
  simp only [orMaskVal, Bool.or_eq_true, List.any_eq_true, List.mem_range,
             Bool.and_eq_true, Nat.testBit_or]
  grind

private theorem orMaskVal_single (st : Nat → Bool) (i : Nat) (hi : i < 128) :
    orMaskVal st (1 <<< i) = st (2 + i) := by
  apply Bool.eq_iff_iff.mpr
  simp only [orMaskVal, List.any_eq_true, List.mem_range, Bool.and_eq_true,
             Nat.testBit_shiftLeft, Nat.testBit_one_eq_true_iff_self_eq_zero,
             decide_eq_true_eq, ge_iff_le]
  constructor
  · rintro ⟨j, _, ⟨hle, hsub⟩, hst⟩
    have : j = i := by omega
    subst this; simpa using hst
  · intro hst
    refine ⟨i, hi, ⟨by omega, by omega⟩, hst⟩

private theorem orRange_eq_any (st : Nat → Bool) (lo len : Nat) (hle : lo + len ≤ 128) :
    orRange st lo len = (List.range 128).any (fun i => decide (lo ≤ i ∧ i < lo + len) && st (2 + i)) := by
  induction len with
  | zero =>
    apply Bool.eq_iff_iff.mpr
    simp only [orRange, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    grind
  | succ len ih =>
    apply Bool.eq_iff_iff.mpr
    simp only [orRange, Bool.or_eq_true, ih (by omega), List.any_eq_true, List.mem_range,
               Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro h
      cases h with
      | inl htop => refine ⟨lo + len, by omega, ⟨by omega, by omega⟩, by simpa [Nat.add_assoc] using htop⟩
      | inr hrest =>
        obtain ⟨i, hi, ⟨h1, h2⟩, hst⟩ := hrest
        refine ⟨i, hi, ⟨h1, by omega⟩, hst⟩
    · rintro ⟨i, hi, ⟨h1, h2⟩, hst⟩
      by_cases heq : i = lo + len
      · subst heq; left; simpa [Nat.add_assoc] using hst
      · right; refine ⟨i, hi, ⟨h1, by omega⟩, hst⟩

private theorem rangeMask_testBit (lo len i : Nat) :
    (rangeMask lo len).testBit i = decide (lo ≤ i ∧ i < lo + len) := by
  rw [rangeMask, Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
  by_cases h : lo ≤ i
  · have hge : i ≥ lo := h
    simp only [h, hge, decide_true, Bool.true_and, true_and]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · have hnge : ¬(i ≥ lo) := by omega
    simp only [h, hnge, decide_false, Bool.false_and, false_and]

private theorem orMaskVal_range (st : Nat → Bool) (lo len : Nat) (hle : lo + len ≤ 128) :
    orMaskVal st (rangeMask lo len) = orRange st lo len := by
  rw [orRange_eq_any st lo len hle]
  simp only [orMaskVal, rangeMask_testBit]

private theorem testBit_eq_div_mod (i k : Nat) :
    i.testBit k = ((i / 2 ^ k) % 2 == 1) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  cases h : (i / 2 ^ k) % 2 with
  | zero => rfl
  | succ n =>
    have : (i / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    have : n = 0 := by omega
    subst this; rfl

private theorem testBit_const_on_block (k q : Nat) (parity : Bool) (i : Nat)
    (h1 : (2 * q + if parity then 1 else 0) * 2 ^ k ≤ i)
    (h2 : i < (2 * q + (if parity then 1 else 0) + 1) * 2 ^ k) :
    i.testBit k = parity := by
  rw [testBit_eq_div_mod]
  have hp : 0 < 2 ^ k := Nat.pow_pos (by omega)
  have hdiv : i / 2 ^ k = 2 * q + if parity then 1 else 0 := by
    have hge : 2 * q + (if parity then 1 else 0) ≤ i / 2 ^ k :=
      (Nat.le_div_iff_mul_le hp).mpr h1
    have hlt : i / 2 ^ k < 2 * q + (if parity then 1 else 0) + 1 :=
      (Nat.div_lt_iff_lt_mul hp).mpr h2
    omega
  rw [hdiv]
  cases parity <;> simp

private theorem testBit_true_on_block (k q i : Nat)
    (h1 : (2 * q + 1) * 2 ^ k ≤ i) (h2 : i < (2 * q + 2) * 2 ^ k) :
    i.testBit k = true :=
  testBit_const_on_block k q true i (by simpa using h1) (by simpa using h2)

private theorem testBit_false_on_block (k q i : Nat)
    (h1 : (2 * q) * 2 ^ k ≤ i) (h2 : i < (2 * q + 1) * 2 ^ k) :
    i.testBit k = false :=
  testBit_const_on_block k q false i (by simpa using h1) (by simpa using h2)

private theorem stateBit_step_true (st : Nat → Bool) (k lo W : Nat) (hle : lo + W ≤ 128)
    (hAll : ∀ i, lo ≤ i → i < lo + W → i.testBit k = true) :
    stateBit st k lo true =
      (if orRange st lo W then !stateBit st k (lo + W) false else stateBit st k (lo + W) true) ∧
    stateBit st k lo false = stateBit st k (lo + W) false := by
  simp only [stateBit]
  have hsp : 128 - lo = W + (128 - (lo + W)) := by omega
  rw [hsp, highestBit_split]
  rw [← highestBit_isSome_eq_orRange]
  cases hHi : highestBit st (lo + W) (128 - (lo + W)) with
  | some hb =>
    cases hLo : highestBit st lo W with
    | none => simp
    | some hb' =>
      cases htb : hb.testBit k <;> simp
  | none =>
    cases hLo : highestBit st lo W with
    | none => simp
    | some hb' =>
      have hm := highestBit_mem st lo W hb' hLo
      have htb := hAll hb' hm.1 hm.2
      simp [htb]

private theorem stateBit_step_false (st : Nat → Bool) (k lo W : Nat) (hle : lo + W ≤ 128)
    (hAll : ∀ i, lo ≤ i → i < lo + W → i.testBit k = false) :
    stateBit st k lo false =
      (if orRange st lo W then !stateBit st k (lo + W) true else stateBit st k (lo + W) false) ∧
    stateBit st k lo true = stateBit st k (lo + W) true := by
  simp only [stateBit]
  have hsp : 128 - lo = W + (128 - (lo + W)) := by omega
  rw [hsp, highestBit_split]
  rw [← highestBit_isSome_eq_orRange]
  cases hHi : highestBit st (lo + W) (128 - (lo + W)) with
  | some hb =>
    cases hLo : highestBit st lo W with
    | none => simp
    | some hb' =>
      cases htb : hb.testBit k <;> simp
  | none =>
    cases hLo : highestBit st lo W with
    | none => simp
    | some hb' =>
      have hm := highestBit_mem st lo W hb' hLo
      have htb := hAll hb' hm.1 hm.2
      simp [htb]

private theorem stateBit_top (st : Nat → Bool) (k : Nat) (want : Bool) :
    stateBit st k 128 want = false := by
  simp [stateBit, highestBit]

/-! ## 4. Verified Forward OR-Mask Propagation & Generic Chain Checker for `epfl_priority_base` -/

/-- Single verified forward OR-mask propagation step on net `nid` (`$not`, `$or`, `$and`). -/
private def propagateOrStep (depth : Nat) (tr : BitTrie (Option Cell))
    (om : BitTrie (Option (Nat × Bool))) (nid : Nat) : BitTrie (Option (Nat × Bool)) :=
  if nid < 2 ^ depth then
    match tr.getD none depth nid with
    | none => om
    | some c =>
      match c.spec with
      | .unary .not false 1 1 [.net a] [.net y] =>
        if y == nid && a < 2 ^ depth then
          match om.getD none depth a with
          | some (ma, pa) => om.set none depth nid (some (ma, !pa))
          | none => om
        else om
      | .binary .or false false 1 1 1 [.net a] [.net b] [.net y] =>
        if y == nid && a < 2 ^ depth && b < 2 ^ depth then
          match om.getD none depth a, om.getD none depth b with
          | some (ma, false), some (mb, false) => om.set none depth nid (some (ma ||| mb, false))
          | _, _ => om
        else om
      | .binary .and false false 1 1 1 [.net a] [.net b] [.net y] =>
        if y == nid && a < 2 ^ depth && b < 2 ^ depth then
          match om.getD none depth a, om.getD none depth b with
          | some (ma, true), some (mb, true) => om.set none depth nid (some (ma ||| mb, true))
          | _, _ => om
        else om
      | _ => om
  else om

private def orMapSound (depth : Nat) (st : Nat → Bool) (om : BitTrie (Option (Nat × Bool))) : Prop :=
  ∀ nid < 2 ^ depth, ∀ mask pol, om.getD none depth nid = some (mask, pol) →
    st nid = (orMaskVal st mask ^^ pol)

private theorem orMapSound_set {depth : Nat} {st : Nat → Bool} {om : BitTrie (Option (Nat × Bool))}
    (hOm : orMapSound depth st om) {nid : Nat} (hn : nid < 2 ^ depth)
    {mask : Nat} {pol : Bool} (hval : st nid = (orMaskVal st mask ^^ pol)) :
    orMapSound depth st (om.set none depth nid (some (mask, pol))) := by
  intro q hq m' p' hget
  by_cases hqn : q = nid
  · subst hqn
    rw [BitTrie.getD_set_self] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    apply hval
  · rw [BitTrie.getD_set_ne none depth om nid q _ hn hq (Ne.symm hqn)] at hget
    apply hOm q hq m' p' hget

private theorem propagateOrStep_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {om : BitTrie (Option (Nat × Bool))}
    (hOm : orMapSound depth (env t) om) (nid : Nat) :
    orMapSound depth (env t) (propagateOrStep depth (buildOutCellTrie depth m.cells) om nid) := by
  simp only [propagateOrStep]
  split
  · next hn =>
    cases hg : (buildOutCellTrie depth m.cells).getD none depth nid with
    | none => simp only [hg]; apply hOm
    | some c =>
      simp only [hg]
      have hcv := outCellTrie_valid hv hg
      split
      · next a y hsp =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨rfl, ha⟩ := hcond
          cases hoa : om.getD none depth a with
          | none => simp only [hoa]; apply hOm
          | some mp =>
            rcases mp with ⟨ma, pa⟩
            simp only [hoa]
            have h1 := valid_bit_not hcv hsp t
            have h2 := hOm a ha ma pa hoa
            simp only [evalBitAt] at h1
            apply orMapSound_set hOm hn
            rw [h1, h2]
            cases orMaskVal (env t) ma <;> cases pa <;> rfl
        · apply hOm
      · next a b y hsp =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨rfl, ha⟩, hb⟩ := hcond
          cases hoa : om.getD none depth a with
          | none => simp only [hoa]; apply hOm
          | some mpa =>
            rcases mpa with ⟨ma, pa⟩
            cases pa with
            | true => simp only [hoa]; apply hOm
            | false =>
              cases hob : om.getD none depth b with
              | none => simp only [hoa, hob]; apply hOm
              | some mpb =>
                rcases mpb with ⟨mb, pb⟩
                cases pb with
                | true => simp only [hoa, hob]; apply hOm
                | false =>
                  simp only [hoa, hob]
                  have h1 := valid_bit_or hcv hsp t
                  have h2 := hOm a ha ma false hoa
                  have h3 := hOm b hb mb false hob
                  simp only [evalBitAt] at h1
                  apply orMapSound_set hOm hn
                  rw [h1, h2, h3, orMaskVal_lor]
                  simp
        · apply hOm
      · next a b y hsp =>
        split
        · next hcond =>
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          obtain ⟨⟨rfl, ha⟩, hb⟩ := hcond
          cases hoa : om.getD none depth a with
          | none => simp only [hoa]; apply hOm
          | some mpa =>
            rcases mpa with ⟨ma, pa⟩
            cases pa with
            | false => simp only [hoa]; apply hOm
            | true =>
              cases hob : om.getD none depth b with
              | none => simp only [hoa, hob]; apply hOm
              | some mpb =>
                rcases mpb with ⟨mb, pb⟩
                cases pb with
                | false => simp only [hoa, hob]; apply hOm
                | true =>
                  simp only [hoa, hob]
                  have h1 := valid_bit_and hcv hsp t
                  have h2 := hOm a ha ma true hoa
                  have h3 := hOm b hb mb true hob
                  simp only [evalBitAt] at h1
                  apply orMapSound_set hOm hn
                  rw [h1, h2, h3, orMaskVal_lor]
                  cases orMaskVal (env t) ma <;> cases orMaskVal (env t) mb <;> rfl
        · apply hOm
      · apply hOm
  · apply hOm

private def initOrMap (depth : Nat) : BitTrie (Option (Nat × Bool)) :=
  let t0 := (List.range 128).foldl
    (fun acc i => acc.set none depth (2 + i) (some (1 <<< i, false)))
    BitTrie.empty
  t0.set none depth 1337 (some (rangeMask 126 2, true))

private def buildOrMap (depth : Nat) (tr : BitTrie (Option Cell)) (nets : List Nat) :
    BitTrie (Option (Nat × Bool)) :=
  nets.foldl (propagateOrStep depth tr) (initOrMap depth)

private theorem foldl_propagateOrStep_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) (nets : List Nat) {om : BitTrie (Option (Nat × Bool))}
    (hOm : orMapSound depth (env t) om) :
    orMapSound depth (env t) (nets.foldl (propagateOrStep depth (buildOutCellTrie depth m.cells)) om) := by
  induction nets generalizing om with
  | nil => apply hOm
  | cons n ns ih =>
    simp only [List.foldl_cons]
    apply ih (propagateOrStep_sound hv t hOm n)

private theorem initOrMap_sound {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat)
    (h1337 : checkCone2 12 (buildOutCellTrie 12 m.cells) 4 (.net 128) (.net 129) (.net 1337)
      (fun a b => !(a || b)) = true) :
    orMapSound 12 (env t) (initOrMap 12) := by
  have hInputs : ∀ (xs : List Nat), (∀ i ∈ xs, i < 128) →
      ∀ (acc : BitTrie (Option (Nat × Bool))), orMapSound 12 (env t) acc →
        orMapSound 12 (env t) (xs.foldl (fun a i => a.set none 12 (2 + i) (some (1 <<< i, false))) acc) := by
    intro xs hxs acc hAcc
    induction xs generalizing acc with
    | nil => apply hAcc
    | cons i is ih =>
      simp only [List.foldl_cons]
      have hi : i < 128 := hxs i (by simp)
      apply ih (fun j hj => hxs j (by simp [hj]))
      apply orMapSound_set hAcc (by omega)
      rw [orMaskVal_single (env t) i hi]; simp
  have hEmpty : orMapSound 12 (env t) BitTrie.empty := by
    intro nid _ m' p' h; simp at h
  have hBase := hInputs (List.range 128) (fun i hi => List.mem_range.mp hi) BitTrie.empty hEmpty
  have hSeed := checkCone2_sound hv t h1337
  simp only [evalBitAt] at hSeed
  apply orMapSound_set hBase (by omega)
  rw [hSeed, orMaskVal_range (env t) 126 2 (by omega)]
  simp only [orRange, Bool.or_false, Bool.xor_true]
  cases env t 128 <;> cases env t 129 <;> rfl

/-- Lookup helper for an OR-range literal `(nid, pol)` in `om`. -/
private def checkOrLit (depth : Nat) (om : BitTrie (Option (Nat × Bool)))
    (lit : Nat × Bool) (lo len : Nat) : Bool :=
  decide (lit.1 < 2 ^ depth) &&
  decide (om.getD none depth lit.1 = some (rangeMask lo len, lit.2))

private theorem checkOrLit_sound {depth : Nat} {st : Nat → Bool}
    {om : BitTrie (Option (Nat × Bool))} (hOm : orMapSound depth st om)
    {lit : Nat × Bool} {lo len : Nat} (hle : lo + len ≤ 128)
    (h : checkOrLit depth om lit lo len = true) :
    (st lit.1 ^^ lit.2) = orRange st lo len := by
  simp only [checkOrLit, Bool.and_eq_true, decide_eq_true_eq] at h
  have h1 := hOm lit.1 h.1 (rangeMask lo len) lit.2 h.2
  rw [h1, orMaskVal_range st lo len hle]
  cases orRange st lo len <;> cases lit.2 <;> rfl

/-! ### Generic Priority-Chain Certificate Checkers (`k = 4, 3, 2, 1` and `k = 0`) -/

private structure PrioChainStep where
  uNet : Nat
  uPol : Bool
  oNet : Nat
  oPol : Bool
  lNet : Nat
  lPol : Bool
  eNet : Nat
  ePol : Bool

private structure PrioChainCert where
  k      : Nat
  u0     : Nat × Bool
  l0     : Nat × Bool
  u1     : Nat × Bool
  l1Rest : Nat × Bool
  oc1    : Nat × Bool
  emid   : Nat × Bool
  ec1    : Nat × Bool
  steps  : List PrioChainStep
  lastU  : Nat × Bool

private structure PrioChain0Step where
  oNet : Nat
  oPol : Bool
  eNet : Nat
  ePol : Bool

private structure PrioChain0Cert where
  ec0    : Nat × Bool
  steps  : List PrioChain0Step
  lastOc : Nat × Bool

private def checkChainSteps (depth : Nat) (tr : BitTrie (Option Cell))
    (om : BitTrie (Option (Nat × Bool))) (W : Nat) (k : Nat) (lastU : Nat × Bool) :
    Nat → (Nat × Bool) → (Nat × Bool) → List PrioChainStep → Bool
  | lo, oddLit, evenLit, [] =>
    decide (lo = 2 * W) &&
    checkOrLit depth om lastU W W &&
    checkCone3 depth tr 5 (.net oddLit.1) (.net evenLit.1) (.net lastU.1) (.net (130 + k))
      (fun vo ve vu => if (vu ^^ lastU.2) then !(ve ^^ evenLit.2) else (vo ^^ oddLit.2))
  | lo, oddLit, evenLit, st :: rest =>
    let lo' := lo - 2 * W
    decide (2 * W ≤ lo) &&
    checkOrLit depth om (st.uNet, st.uPol) (lo' + W) W &&
    checkCone3 depth tr 5 (.net oddLit.1) (.net evenLit.1) (.net st.uNet) (.net st.oNet)
      (fun vo ve vu => (if (vu ^^ st.uPol) then !(ve ^^ evenLit.2) else (vo ^^ oddLit.2)) ^^ st.oPol) &&
    checkOrLit depth om (st.lNet, st.lPol) lo' W &&
    checkCone3 depth tr 5 (.net st.oNet) (.net evenLit.1) (.net st.lNet) (.net st.eNet)
      (fun vo ve vl => (if (vl ^^ st.lPol) then !(vo ^^ st.oPol) else (ve ^^ evenLit.2)) ^^ st.ePol) &&
    checkChainSteps depth tr om W k lastU lo' (st.oNet, st.oPol) (st.eNet, st.ePol) rest

private def checkPrioChainCert (depth : Nat) (tr : BitTrie (Option Cell))
    (om : BitTrie (Option (Nat × Bool))) (c : PrioChainCert) : Bool :=
  let W := 2 ^ c.k
  decide (1 ≤ c.k && c.k ≤ 4) &&
  checkOrLit depth om c.u0 (128 - W) W &&
  checkOrLit depth om c.l0 (128 - 2 * W) W &&
  checkOrLit depth om c.u1 (128 - 3 * W) W &&
  checkOrLit depth om c.l1Rest (128 - 4 * W) (W - 1) &&
  checkCone3 depth tr 5 (.net c.u0.1) (.net c.l0.1) (.net c.u1.1) (.net c.oc1.1)
    (fun a b g => ((a ^^ c.u0.2) || (!(b ^^ c.l0.2) && (g ^^ c.u1.2))) ^^ c.oc1.2) &&
  checkCone4 depth tr 5 (.net c.u0.1) (.net c.l0.1) (.net c.u1.1) (.net (2 + (128 - 3 * W - 1)))
    (.net c.emid.1)
    (fun a b g d => ((!(a ^^ c.u0.2) && (b ^^ c.l0.2)) ||
                     (!(a ^^ c.u0.2) && !(g ^^ c.u1.2) && d)) ^^ c.emid.2) &&
  checkCone3 depth tr 5 (.net c.oc1.1) (.net c.emid.1) (.net c.l1Rest.1) (.net c.ec1.1)
    (fun vo ve vl => (if (vl ^^ c.l1Rest.2) then !(vo ^^ c.oc1.2) else (ve ^^ c.emid.2)) ^^ c.ec1.2) &&
  checkChainSteps depth tr om W c.k c.lastU (128 - 4 * W) c.oc1 c.ec1 c.steps

private theorem checkChainSteps_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {om : BitTrie (Option (Nat × Bool))}
    (hOm : orMapSound depth (env t) om) {k : Nat} (hk : 1 ≤ k ∧ k ≤ 4)
    {lastU : Nat × Bool} :
    ∀ (steps : List PrioChainStep) (lo : Nat) (oddLit evenLit : Nat × Bool),
      lo ≤ 128 → lo % (2 * 2 ^ k) = 0 →
      (env t oddLit.1 ^^ oddLit.2) = stateBit (env t) k lo true →
      (env t evenLit.1 ^^ evenLit.2) = stateBit (env t) k lo false →
      checkChainSteps depth (buildOutCellTrie depth m.cells) om (2 ^ k) k lastU lo oddLit evenLit steps = true →
      env t (130 + k) = stateBit (env t) k 0 true := by
  intro steps
  induction steps with
  | nil =>
    intro lo oddLit evenLit hle hmod hOdd hEven hChk
    simp only [checkChainSteps, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨rfl, hLU⟩, hCone⟩ := hChk
    have hWpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have hLUv := checkOrLit_sound hOm (by omega) hLU
    have hCv := checkCone3_sound hv t hCone
    simp only [evalBitAt] at hCv
    have hU := stateBit_step_true (env t) k (2 ^ k) (2 ^ k) (by omega) (fun i h1 h2 =>
      testBit_true_on_block k 0 i (by simpa using h1) (by simpa [Nat.two_mul] using h2))
    have hL := stateBit_step_false (env t) k 0 (2 ^ k) (by omega) (fun i h1 h2 =>
      testBit_false_on_block k 0 i (by simpa using h1) (by simpa using h2))
    rw [show 2 ^ k + 2 ^ k = 2 * 2 ^ k by omega] at hU
    simp only [hCv, hOdd, hEven, hLUv, hL.2, Nat.zero_add, hU.1]
  | cons st rest ih =>
    intro lo oddLit evenLit hle hmod hOdd hEven hChk
    simp only [checkChainSteps, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨⟨⟨⟨hge, hUlit⟩, hOc⟩, hLlit⟩, hEc⟩, hRest⟩ := hChk
    have hWpos : 0 < 2 ^ k := Nat.pow_pos (by omega)
    have h2Wpos : 0 < 2 * 2 ^ k := by omega
    have hlo'_mod : (lo - 2 * 2 ^ k) % (2 * 2 ^ k) = 0 := by
      have hq : lo = (lo / (2 * 2 ^ k)) * (2 * 2 ^ k) := by
        have hdm := Nat.div_add_mod lo (2 * 2 ^ k)
        rw [Nat.mul_comm] at hdm; omega
      have hqPos : 1 ≤ lo / (2 * 2 ^ k) :=
        (Nat.le_div_iff_mul_le h2Wpos).mpr (by omega)
      have hlo'_eq : lo - 2 * 2 ^ k = (lo / (2 * 2 ^ k) - 1) * (2 * 2 ^ k) := by
        rw [Nat.sub_mul, Nat.one_mul]; omega
      rw [hlo'_eq, Nat.mul_mod_left]
    have hlo'_q : lo - 2 * 2 ^ k = (2 * ((lo - 2 * 2 ^ k) / (2 * 2 ^ k))) * 2 ^ k := by
      have hdm := Nat.div_add_mod (lo - 2 * 2 ^ k) (2 * 2 ^ k)
      rw [hlo'_mod, Nat.add_zero] at hdm
      grind
    have hUv := checkOrLit_sound hOm (by omega) hUlit
    have hLv := checkOrLit_sound hOm (by omega) hLlit
    have hOcv := checkCone3_sound hv t hOc
    have hEcv := checkCone3_sound hv t hEc
    simp only [evalBitAt] at hOcv hEcv
    have hStepU := stateBit_step_true (env t) k (lo - 2 * 2 ^ k + 2 ^ k) (2 ^ k) (by omega) (fun i h1 h2 =>
      testBit_true_on_block k ((lo - 2 * 2 ^ k) / (2 * 2 ^ k)) i (by grind) (by grind))
    have hStepL := stateBit_step_false (env t) k (lo - 2 * 2 ^ k) (2 ^ k) (by omega) (fun i h1 h2 =>
      testBit_false_on_block k ((lo - 2 * 2 ^ k) / (2 * 2 ^ k)) i (by grind) (by grind))
    rw [show lo - 2 * 2 ^ k + 2 ^ k + 2 ^ k = lo by omega] at hStepU
    have hOeq : (env t st.oNet ^^ st.oPol) = stateBit (env t) k (lo - 2 * 2 ^ k) true := by
      rw [hOcv]
      simp only [hOdd, hEven, hUv, hStepL.2, hStepU.1]
      cases st.oPol <;> simp
    have hEeq : (env t st.eNet ^^ st.ePol) = stateBit (env t) k (lo - 2 * 2 ^ k) false := by
      rw [hEcv]
      simp only [hOeq, hEven, hLv, hStepL.1, hStepU.2, hStepL.2]
      cases st.ePol <;> simp
    apply ih (lo - 2 * 2 ^ k) (st.oNet, st.oPol) (st.eNet, st.ePol) (by omega) hlo'_mod hOeq hEeq hRest

private theorem checkPrioChainCert_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {om : BitTrie (Option (Nat × Bool))}
    (hOm : orMapSound depth (env t) om) (c : PrioChainCert)
    (h : checkPrioChainCert depth (buildOutCellTrie depth m.cells) om c = true) :
    env t (130 + c.k) = stateBit (env t) c.k 0 true := by
  simp only [checkPrioChainCert, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hk, hu0⟩, hl0⟩, hu1⟩, hl1r⟩, hoc1⟩, hemid⟩, hec1⟩, hsteps⟩ := h
  have hk4 : c.k = 1 ∨ c.k = 2 ∨ c.k = 3 ∨ c.k = 4 := by omega
  have hWle : 4 * 2 ^ c.k ≤ 128 := by rcases hk4 with h | h | h | h <;> simp [h]
  have hWge2 : 2 ≤ 2 ^ c.k := by rcases hk4 with h | h | h | h <;> simp [h]
  have hu0v := checkOrLit_sound hOm (by omega) hu0
  have hl0v := checkOrLit_sound hOm (by omega) hl0
  have hu1v := checkOrLit_sound hOm (by omega) hu1
  have hl1rv := checkOrLit_sound hOm (by omega) hl1r
  have hoc1v := checkCone3_sound hv t hoc1
  have hemidv := checkCone4_sound hv t hemid
  have hec1v := checkCone3_sound hv t hec1
  simp only [evalBitAt] at hoc1v hemidv hec1v
  have hB1 : (2 * (64 / 2 ^ c.k - 1) + 1) * 2 ^ c.k = 128 - 2 ^ c.k := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hB2 : (2 * (64 / 2 ^ c.k - 1) + 2) * 2 ^ c.k = 128 := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hB3 : (2 * (64 / 2 ^ c.k - 1)) * 2 ^ c.k = 128 - 2 * 2 ^ c.k := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hB4 : (2 * (64 / 2 ^ c.k - 2) + 1) * 2 ^ c.k = 128 - 3 * 2 ^ c.k := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hB4' : (2 * (64 / 2 ^ c.k - 2) + 2) * 2 ^ c.k = 128 - 2 * 2 ^ c.k := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hB5 : (2 * (64 / 2 ^ c.k - 2)) * 2 ^ c.k = 128 - 4 * 2 ^ c.k := by
    rcases hk4 with h | h | h | h <;> simp [h]
  have hS1 := stateBit_step_true (env t) c.k (128 - 2 ^ c.k) (2 ^ c.k) (by omega) (fun i h1 h2 =>
    testBit_true_on_block c.k (64 / 2 ^ c.k - 1) i (by rw [hB1]; omega) (by rw [hB2]; omega))
  have hS2 := stateBit_step_false (env t) c.k (128 - 2 * 2 ^ c.k) (2 ^ c.k) (by omega) (fun i h1 h2 =>
    testBit_false_on_block c.k (64 / 2 ^ c.k - 1) i (by rw [hB3]; omega) (by rw [hB1]; omega))
  have hS3 := stateBit_step_true (env t) c.k (128 - 3 * 2 ^ c.k) (2 ^ c.k) (by omega) (fun i h1 h2 =>
    testBit_true_on_block c.k (64 / 2 ^ c.k - 2) i (by rw [hB4]; omega) (by rw [hB4']; omega))
  have hS4 := stateBit_step_false (env t) c.k (128 - 3 * 2 ^ c.k - 1) 1 (by omega) (fun i h1 h2 =>
    testBit_false_on_block c.k (64 / 2 ^ c.k - 2) i (by rw [hB5]; omega) (by rw [hB4]; omega))
  have hS5 := stateBit_step_false (env t) c.k (128 - 4 * 2 ^ c.k) (2 ^ c.k - 1) (by omega) (fun i h1 h2 =>
    testBit_false_on_block c.k (64 / 2 ^ c.k - 2) i (by rw [hB5]; omega) (by rw [hB4]; omega))
  rw [show 128 - 2 ^ c.k + 2 ^ c.k = 128 by omega, stateBit_top, stateBit_top] at hS1
  rw [show 128 - 2 * 2 ^ c.k + 2 ^ c.k = 128 - 2 ^ c.k by omega] at hS2
  rw [show 128 - 3 * 2 ^ c.k + 2 ^ c.k = 128 - 2 * 2 ^ c.k by omega] at hS3
  rw [show 128 - 3 * 2 ^ c.k - 1 + 1 = 128 - 3 * 2 ^ c.k by omega] at hS4
  rw [show 128 - 4 * 2 ^ c.k + (2 ^ c.k - 1) = 128 - 3 * 2 ^ c.k - 1 by omega] at hS5
  have hOcEq : (env t c.oc1.1 ^^ c.oc1.2) = stateBit (env t) c.k (128 - 4 * 2 ^ c.k) true := by
    rw [hoc1v]
    simp only [hS5.2, hS4.2, hS3.1, hS2.1, hS2.2, hS1.1, hS1.2, hu0v, hl0v, hu1v]
    cases orRange (env t) (128 - 2 ^ c.k) (2 ^ c.k) <;>
      cases orRange (env t) (128 - 2 * 2 ^ c.k) (2 ^ c.k) <;>
      cases orRange (env t) (128 - 3 * 2 ^ c.k) (2 ^ c.k) <;> cases c.oc1.2 <;> rfl
  have hEmidEq : (env t c.emid.1 ^^ c.emid.2) = stateBit (env t) c.k (128 - 3 * 2 ^ c.k - 1) false := by
    rw [hemidv]
    simp only [hS4.1, hS3.1, hS3.2, hS2.1, hS2.2, hS1.1, hS1.2, hu0v, hl0v, hu1v,
               orRange, Nat.add_zero, Bool.or_false]
    cases orRange (env t) (128 - 2 ^ c.k) (2 ^ c.k) <;>
      cases orRange (env t) (128 - 2 * 2 ^ c.k) (2 ^ c.k) <;>
      cases orRange (env t) (128 - 3 * 2 ^ c.k) (2 ^ c.k) <;>
      cases env t (2 + (128 - 3 * 2 ^ c.k - 1)) <;> cases c.emid.2 <;> rfl
  have hEcEq : (env t c.ec1.1 ^^ c.ec1.2) = stateBit (env t) c.k (128 - 4 * 2 ^ c.k) false := by
    rw [hec1v]
    simp only [hS5.1, ← hS5.2, hOcEq, hEmidEq, hl1rv]
    cases c.ec1.2 <;> simp
  have hMod : (128 - 4 * 2 ^ c.k) % (2 * 2 ^ c.k) = 0 := by
    rcases hk4 with h | h | h | h <;> simp [h]
  apply checkChainSteps_sound hv t hOm hk c.steps (128 - 4 * 2 ^ c.k) c.oc1 c.ec1
    (by omega) hMod hOcEq hEcEq hsteps

private def checkChain0Steps (depth : Nat) (tr : BitTrie (Option Cell)) (lastOc : Nat × Bool) :
    Nat → (Nat × Bool) → (Nat × Bool) → List PrioChain0Step → Bool
  | lo, oddLit, evenLit, [] =>
    decide (lo = 4) &&
    checkCone3 depth tr 5 (.net oddLit.1) (.net evenLit.1) (.net 5) (.net lastOc.1)
      (fun vo ve vu => (if vu then !(ve ^^ evenLit.2) else (vo ^^ oddLit.2)) ^^ lastOc.2) &&
    checkCone4 depth tr 6 (.net lastOc.1) (.net evenLit.1) (.net 4) (.net 3) (.net 130)
      (fun vo ve v2 v1 => if (!v2 && v1) then !(ve ^^ evenLit.2) else (vo ^^ lastOc.2))
  | lo, oddLit, evenLit, st :: rest =>
    let lo' := lo - 2
    decide (2 ≤ lo) &&
    checkCone3 depth tr 5 (.net oddLit.1) (.net evenLit.1) (.net (2 + lo' + 1)) (.net st.oNet)
      (fun vo ve vu => (if vu then !(ve ^^ evenLit.2) else (vo ^^ oddLit.2)) ^^ st.oPol) &&
    checkCone3 depth tr 5 (.net st.oNet) (.net evenLit.1) (.net (2 + lo')) (.net st.eNet)
      (fun vo ve vl => (if vl then !(vo ^^ st.oPol) else (ve ^^ evenLit.2)) ^^ st.ePol) &&
    checkChain0Steps depth tr lastOc lo' (st.oNet, st.oPol) (st.eNet, st.ePol) rest

private def checkPrioChain0Cert (depth : Nat) (tr : BitTrie (Option Cell)) (c : PrioChain0Cert) : Bool :=
  checkCone2 depth tr 4 (.net 129) (.net 128) (.net c.ec0.1)
    (fun a b => ((!a && b) ^^ c.ec0.2)) &&
  checkChain0Steps depth tr c.lastOc 126 (129, false) c.ec0 c.steps

private theorem checkChain0Steps_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) {lastOc : Nat × Bool} :
    ∀ (steps : List PrioChain0Step) (lo : Nat) (oddLit evenLit : Nat × Bool),
      lo ≤ 128 → lo % 2 = 0 →
      (env t oddLit.1 ^^ oddLit.2) = stateBit (env t) 0 lo true →
      (env t evenLit.1 ^^ evenLit.2) = stateBit (env t) 0 lo false →
      checkChain0Steps depth (buildOutCellTrie depth m.cells) lastOc lo oddLit evenLit steps = true →
      env t 130 = stateBit (env t) 0 0 true := by
  intro steps
  induction steps with
  | nil =>
    intro lo oddLit evenLit _ _ hOdd hEven hChk
    simp only [checkChain0Steps, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨rfl, hOc2⟩, hP0⟩ := hChk
    have hOcv := checkCone3_sound hv t hOc2
    have hP0v := checkCone4_sound hv t hP0
    simp only [evalBitAt] at hOcv hP0v
    have hS3 := stateBit_step_true (env t) 0 3 1 (by omega) (fun i h1 h2 => by
      have hi : i = 3 := by omega
      rw [hi]; decide)
    have hS2 := stateBit_step_false (env t) 0 2 1 (by omega) (fun i h1 h2 => by
      have hi : i = 2 := by omega
      rw [hi]; decide)
    have hS1 := stateBit_step_true (env t) 0 1 1 (by omega) (fun i h1 h2 => by
      have hi : i = 1 := by omega
      rw [hi]; decide)
    have hS0 := stateBit_step_false (env t) 0 0 1 (by omega) (fun i h1 h2 => by
      have hi : i = 0 := by omega
      rw [hi]; decide)
    simp only [orRange, Nat.add_zero, Bool.or_false] at hS3 hS2 hS1 hS0
    have hLastEq : (env t lastOc.1 ^^ lastOc.2) = stateBit (env t) 0 3 true := by
      rw [hOcv]
      simp only [hOdd, hEven, hS3.1, show 2 + 3 = 5 by omega]
      cases lastOc.2 <;> simp
    rw [hP0v]
    simp only [hS0.2, hS1.1, hS2.1, hS2.2, hS3.2, ← hLastEq, ← hEven,
               show 2 + 2 = 4 by omega, show 2 + 1 = 3 by omega]
    by_cases h4 : env t 4 = true <;> by_cases h3 : env t 3 = true <;> simp [h4, h3]
  | cons st rest ih =>
    intro lo oddLit evenLit hle hmod hOdd hEven hChk
    simp only [checkChain0Steps, Bool.and_eq_true, decide_eq_true_eq] at hChk
    obtain ⟨⟨⟨hge, hOc⟩, hEc⟩, hRest⟩ := hChk
    have hOcv := checkCone3_sound hv t hOc
    have hEcv := checkCone3_sound hv t hEc
    simp only [evalBitAt] at hOcv hEcv
    have hSU := stateBit_step_true (env t) 0 (lo - 2 + 1) 1 (by omega) (fun i h1 h2 =>
      testBit_true_on_block 0 ((lo - 2) / 2) i (by omega) (by omega))
    have hSL := stateBit_step_false (env t) 0 (lo - 2) 1 (by omega) (fun i h1 h2 =>
      testBit_false_on_block 0 ((lo - 2) / 2) i (by omega) (by omega))
    simp only [orRange, Nat.add_zero, Bool.or_false] at hSU hSL
    rw [show lo - 2 + 1 + 1 = lo by omega, show 2 + (lo - 2 + 1) = 2 + (lo - 2) + 1 by omega] at hSU
    have hOeq : (env t st.oNet ^^ st.oPol) = stateBit (env t) 0 (lo - 2) true := by
      rw [hOcv]
      simp only [hOdd, hEven, hSL.2, hSU.1]
      cases st.oPol <;> simp
    have hEeq : (env t st.eNet ^^ st.ePol) = stateBit (env t) 0 (lo - 2) false := by
      rw [hEcv]
      simp only [hOeq, hEven, hSL.1, hSU.2, hSL.2]
      cases st.ePol <;> simp
    apply ih (lo - 2) (st.oNet, st.oPol) (st.eNet, st.ePol) (by omega) (by omega) hOeq hEeq hRest

private theorem checkPrioChain0Cert_sound {depth : Nat} {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (t : Nat) (c : PrioChain0Cert)
    (h : checkPrioChain0Cert depth (buildOutCellTrie depth m.cells) c = true) :
    env t 130 = stateBit (env t) 0 0 true := by
  simp only [checkPrioChain0Cert, Bool.and_eq_true] at h
  obtain ⟨hec0, hsteps⟩ := h
  have hEv0 := checkCone2_sound hv t hec0
  simp only [evalBitAt] at hEv0
  have hS127 := stateBit_step_true (env t) 0 127 1 (by omega) (fun i h1 h2 => by
    have hi : i = 127 := by omega
    rw [hi]; decide)
  have hS126 := stateBit_step_false (env t) 0 126 1 (by omega) (fun i h1 h2 => by
    have hi : i = 126 := by omega
    rw [hi]; decide)
  simp only [orRange, Nat.add_zero, Bool.or_false, stateBit_top] at hS127 hS126
  have hOdd126 : (env t 129 ^^ false) = stateBit (env t) 0 126 true := by
    rw [hS126.2, hS127.1]; cases env t 129 <;> rfl
  have hEven126 : (env t c.ec0.1 ^^ c.ec0.2) = stateBit (env t) 0 126 false := by
    rw [hS126.1, hS127.1, hS127.2, hEv0]
    cases env t 129 <;> cases env t 128 <;> cases c.ec0.2 <;> rfl
  apply checkChain0Steps_sound hv t c.steps 126 (129, false) c.ec0
    (by omega) (by omega) hOdd126 hEven126 hsteps

/-! ### Extracted Structural Certificate Tables for `epfl_priority_base` -/

private def prioOrSliceNets : List Nat := [
  138, 2478, 2319, 2317, 2315, 2313, 2024, 2022, 1480, 1481, 1482, 2023, 2025, 2314, 2316, 2318, 2320, 139, 140, 141,
  142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 2470, 2002, 2000, 1440, 1441, 1442, 2001, 2003, 2471,
  2476, 2474, 2472, 2283, 2281, 2279, 2277, 1980, 1978, 1400, 1401, 1402, 1979, 1981, 2278, 2280, 2282, 2284, 2473, 2475,
  2477, 153, 1338, 1339, 1340, 1949, 1341, 1342, 1343, 1950, 1951, 1952, 1953, 2271, 2272, 1380, 1381, 1382, 2273, 2274,
  1956, 1954, 1361, 1362, 1363, 1955, 1957, 2275, 2276, 156, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168,
  169, 170, 171, 172, 173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 199,
  2378, 2376, 2374, 2372, 2112, 2110, 1640, 1641, 1642, 2111, 2113, 2373, 2375, 2377, 200, 201, 202, 203, 204, 205,
  206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 223, 2407, 2405, 2403, 2401, 2156, 2154, 1720, 1721, 1722,
  2155, 2157, 2402, 2404, 2406, 224, 225, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238,
  239, 247, 2436, 2434, 2432, 2430, 2200, 2198, 1800, 1801, 1802, 2199, 2201, 2431, 2433, 2435, 248, 249, 250, 251,
  252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 268, 269, 2349, 2347, 2345, 2343, 2068, 2066,
  1560, 1561, 1562, 2067, 2069, 2344, 2346, 2348, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281,
  282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301,
  302, 303, 304, 305, 306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 322, 323, 136,
  324, 325, 326, 2465, 2463, 2461, 2459, 2244, 2242, 1880, 1881, 1882, 2243, 2245, 2460, 2462, 2464, 327, 328, 329,
  330, 331, 332, 333, 2266, 2264, 1920, 1921, 1922, 2265, 334, 335, 336, 337, 338, 339, 137, 1370, 1371, 1372,
  1390, 1391, 1392, 1410, 1411, 1412, 1420, 1421, 1422, 1430, 1431, 1432, 1450, 1451, 1452, 1460, 1461, 1462, 1470, 1471,
  1472, 1490, 1491, 1492, 1500, 1501, 1502, 1510, 1511, 1512, 1520, 1521, 1522, 1530, 1531, 1532, 1540, 1541, 1542, 1550,
  1551, 1552, 1570, 1571, 1572, 1580, 1581, 1582, 1590, 1591, 1592, 1600, 1601, 1602, 1610, 1611, 1612, 1620, 1621, 1622,
  1630, 1631, 1632, 1650, 1651, 1652, 1660, 1661, 1662, 1670, 1671, 1672, 1680, 1681, 1682, 1690, 1691, 1692, 1700, 1701,
  1702, 1710, 1711, 1712, 1730, 1731, 1732, 1740, 1741, 1742, 1750, 1751, 1752, 1760, 1761, 1762, 1770, 1771, 1772, 1780,
  1781, 1782, 1790, 1791, 1792, 1810, 1811, 1812, 1820, 1821, 1822, 1830, 1831, 1832, 1840, 1841, 1842, 1850, 1851, 1852,
  1860, 1861, 1862, 1870, 1871, 1872, 1890, 1891, 1892, 1900, 1901, 1902, 1910, 1911, 1912, 1930, 1931, 1932, 1940, 1941,
  1942, 1962, 1963, 1964, 1965, 1966, 1989, 1990, 1991, 1992, 2011, 2012, 2013, 2014, 2033, 2034, 2035, 2036, 2044, 2045,
  2046, 2047, 2055, 2056, 2057, 2058, 2077, 2078, 2079, 2080, 2088, 2089, 2090, 2091, 2099, 2100, 2101, 2102, 2121, 2122,
  2123, 2124, 2132, 2133, 2134, 2135, 2143, 2144, 2145, 2146, 2165, 2166, 2167, 2168, 2176, 2177, 2178, 2179, 2187, 2188,
  2189, 2190, 2209, 2210, 2211, 2212, 2220, 2221, 2222, 2223, 2231, 2232, 2233, 2234, 2253, 2254, 2255, 2256, 2289, 2290,
  2291, 2292, 2293, 2294, 2295, 2296, 2297, 2298, 2299, 2300, 2301, 2328, 2329, 2330, 2331, 2332, 2333, 2334, 2335, 2357,
  2358, 2359, 2360, 2361, 2362, 2363, 2364, 2386, 2387, 2388, 2389, 2390, 2391, 2392, 2393, 2415, 2416, 2417, 2418, 2419,
  2420, 2421, 2422, 2444, 2445, 2446, 2447, 2448, 2449, 2450, 2451
]

private def prioCertK4 : PrioChainCert := {
  k := 4
  u0 := (156, true), l0 := (153, true), u1 := (152, true), l1Rest := (187, true)
  oc1 := (158, true), emid := (194, false), ec1 := (198, true)
  steps := [
    ⟨215, true, 222, true, 239, true, 246, true⟩
  ]
  lastU := (263, true)
}

private def prioCertK3 : PrioChainCert := {
  k := 3
  u0 := (2271, true), l0 := (2276, true), u1 := (2284, true), l1Rest := (2301, true)
  oc1 := (2288, true), emid := (2308, false), ec1 := (2312, true)
  steps := [
    ⟨2320, true, 2327, true, 2335, true, 2342, true⟩,
    ⟨270, true, 2356, true, 2364, true, 2371, true⟩,
    ⟨200, true, 2385, true, 2393, true, 2400, true⟩,
    ⟨224, true, 2414, true, 2422, true, 2429, true⟩,
    ⟨248, true, 2443, true, 2451, true, 2458, true⟩
  ]
  lastU := (327, true)
}

private def prioCertK2 : PrioChainCert := {
  k := 2
  u0 := (1949, true), l0 := (1953, true), u1 := (1957, true), l1Rest := (1966, true)
  oc1 := (1961, true), emid := (1973, false), ec1 := (1977, true)
  steps := [
    ⟨1981, true, 1988, true, 1992, true, 1999, true⟩,
    ⟨2003, true, 2010, true, 2014, true, 2021, true⟩,
    ⟨2025, true, 2032, true, 2036, true, 2043, true⟩,
    ⟨2047, true, 2054, true, 2058, true, 2065, true⟩,
    ⟨2069, true, 2076, true, 2080, true, 2087, true⟩,
    ⟨2091, true, 2098, true, 2102, true, 2109, true⟩,
    ⟨2113, true, 2120, true, 2124, true, 2131, true⟩,
    ⟨2135, true, 2142, true, 2146, true, 2153, true⟩,
    ⟨2157, true, 2164, true, 2168, true, 2175, true⟩,
    ⟨2179, true, 2186, true, 2190, true, 2197, true⟩,
    ⟨2201, true, 2208, true, 2212, true, 2219, true⟩,
    ⟨2223, true, 2230, true, 2234, true, 2241, true⟩,
    ⟨2245, true, 2252, true, 2256, true, 2263, true⟩
  ]
  lastU := (334, true)
}

private def prioCertK1 : PrioChainCert := {
  k := 1
  u0 := (1337, true), l0 := (1340, true), u1 := (1343, true), l1Rest := (122, false)
  oc1 := (1355, true), emid := (1348, false), ec1 := (1360, false)
  steps := [
    ⟨1363, true, 1369, false, 1372, true, 1379, false⟩,
    ⟨1382, true, 1389, false, 1392, true, 1399, false⟩,
    ⟨1402, true, 1409, false, 1412, true, 1419, false⟩,
    ⟨1422, true, 1429, false, 1432, true, 1439, false⟩,
    ⟨1442, true, 1449, false, 1452, true, 1459, false⟩,
    ⟨1462, true, 1469, false, 1472, true, 1479, false⟩,
    ⟨1482, true, 1489, false, 1492, true, 1499, false⟩,
    ⟨1502, true, 1509, false, 1512, true, 1519, false⟩,
    ⟨1522, true, 1529, false, 1532, true, 1539, false⟩,
    ⟨1542, true, 1549, false, 1552, true, 1559, false⟩,
    ⟨1562, true, 1569, false, 1572, true, 1579, false⟩,
    ⟨1582, true, 1589, false, 1592, true, 1599, false⟩,
    ⟨1602, true, 1609, false, 1612, true, 1619, false⟩,
    ⟨1622, true, 1629, false, 1632, true, 1639, false⟩,
    ⟨1642, true, 1649, false, 1652, true, 1659, false⟩,
    ⟨1662, true, 1669, false, 1672, true, 1679, false⟩,
    ⟨1682, true, 1689, false, 1692, true, 1699, false⟩,
    ⟨1702, true, 1709, false, 1712, true, 1719, false⟩,
    ⟨1722, true, 1729, false, 1732, true, 1739, false⟩,
    ⟨1742, true, 1749, false, 1752, true, 1759, false⟩,
    ⟨1762, true, 1769, false, 1772, true, 1779, false⟩,
    ⟨1782, true, 1789, false, 1792, true, 1799, false⟩,
    ⟨1802, true, 1809, false, 1812, true, 1819, false⟩,
    ⟨1822, true, 1829, false, 1832, true, 1839, false⟩,
    ⟨1842, true, 1849, false, 1852, true, 1859, false⟩,
    ⟨1862, true, 1869, false, 1872, true, 1879, false⟩,
    ⟨1882, true, 1889, false, 1892, true, 1899, false⟩,
    ⟨1902, true, 1909, false, 1912, true, 1919, false⟩,
    ⟨1922, true, 1929, false, 1932, true, 1939, false⟩
  ]
  lastU := (1942, true)
}

private def prioCertK0 : PrioChain0Cert := {
  ec0 := (344, false)
  steps := [
    ⟨349, true, 360, false⟩,
    ⟨365, true, 376, false⟩,
    ⟨381, true, 392, false⟩,
    ⟨397, true, 408, false⟩,
    ⟨413, true, 424, false⟩,
    ⟨429, true, 440, false⟩,
    ⟨445, true, 456, false⟩,
    ⟨461, true, 472, false⟩,
    ⟨477, true, 488, false⟩,
    ⟨493, true, 504, false⟩,
    ⟨509, true, 520, false⟩,
    ⟨525, true, 536, false⟩,
    ⟨541, true, 552, false⟩,
    ⟨557, true, 568, false⟩,
    ⟨573, true, 584, false⟩,
    ⟨589, true, 600, false⟩,
    ⟨605, true, 616, false⟩,
    ⟨621, true, 632, false⟩,
    ⟨637, true, 648, false⟩,
    ⟨653, true, 664, false⟩,
    ⟨669, true, 680, false⟩,
    ⟨685, true, 696, false⟩,
    ⟨701, true, 712, false⟩,
    ⟨717, true, 728, false⟩,
    ⟨733, true, 744, false⟩,
    ⟨749, true, 760, false⟩,
    ⟨765, true, 776, false⟩,
    ⟨781, true, 792, false⟩,
    ⟨797, true, 808, false⟩,
    ⟨813, true, 824, false⟩,
    ⟨829, true, 840, false⟩,
    ⟨845, true, 856, false⟩,
    ⟨861, true, 872, false⟩,
    ⟨877, true, 888, false⟩,
    ⟨893, true, 904, false⟩,
    ⟨909, true, 920, false⟩,
    ⟨925, true, 936, false⟩,
    ⟨941, true, 952, false⟩,
    ⟨957, true, 968, false⟩,
    ⟨973, true, 984, false⟩,
    ⟨989, true, 1000, false⟩,
    ⟨1005, true, 1016, false⟩,
    ⟨1021, true, 1032, false⟩,
    ⟨1037, true, 1048, false⟩,
    ⟨1053, true, 1064, false⟩,
    ⟨1069, true, 1080, false⟩,
    ⟨1085, true, 1096, false⟩,
    ⟨1101, true, 1112, false⟩,
    ⟨1117, true, 1128, false⟩,
    ⟨1133, true, 1144, false⟩,
    ⟨1149, true, 1160, false⟩,
    ⟨1165, true, 1176, false⟩,
    ⟨1181, true, 1192, false⟩,
    ⟨1197, true, 1208, false⟩,
    ⟨1213, true, 1224, false⟩,
    ⟨1229, true, 1240, false⟩,
    ⟨1245, true, 1256, false⟩,
    ⟨1261, true, 1272, false⟩,
    ⟨1277, true, 1288, false⟩,
    ⟨1293, true, 1304, false⟩,
    ⟨1309, true, 1320, false⟩
  ]
  lastOc := (1325, true)
}

private def checkPrioBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 12 m.cells
  let om := buildOrMap 12 tr prioOrSliceNets
  checkCone2 12 tr 4 (.net 128) (.net 129) (.net 1337) (fun a b => !(a || b)) &&
  checkOrLit 12 om (137, false) 0 128 &&
  checkOrLit 12 om (136, false) 64 64 &&
  checkOrLit 12 om (268, true) 96 32 &&
  checkOrLit 12 om (286, true) 64 32 &&
  checkOrLit 12 om (318, true) 32 32 &&
  checkCone3 12 tr 4 (.net 268) (.net 286) (.net 318) (.net 135)
    (fun a b c => !a || (b && !c)) &&
  checkPrioChainCert 12 tr om prioCertK4 &&
  checkPrioChainCert 12 tr om prioCertK3 &&
  checkPrioChainCert 12 tr om prioCertK2 &&
  checkPrioChainCert 12 tr om prioCertK1 &&
  checkPrioChain0Cert 12 tr prioCertK0 &&
  m.outputPorts.all (fun p =>
    match p.bits with
    | [.net nid] => decide (130 ≤ nid && nid ≤ 137)
    | _ => false)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
private theorem prio_base_struct_ok : checkPrioBaseStruct epfl_priority_base = true := by decide

private theorem prio_base_spec (env : NetEnv) (hv : epfl_priority_base.valid env)
    (p : Port) (hp : p ∈ epfl_priority_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hS := prio_base_struct_ok
  simp only [checkPrioBaseStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1337, hF⟩, hP6⟩, hUtop⟩, hLtop⟩, hUbot⟩, hP5⟩, hK4⟩, hK3⟩, hK2⟩, hK1⟩, hK0⟩, hPorts⟩ := hS
  have hOm := foldl_propagateOrStep_sound hv t prioOrSliceNets (initOrMap_sound hv t h1337)
  have hFv : env t 137 = (highestBit (env t) 0 128).isSome := by
    have h1 := checkOrLit_sound hOm (by omega) hF
    rw [highestBit_isSome_eq_orRange]; simpa using h1
  have hP6v : env t 136 = stateBit (env t) 6 0 true := by
    have h1 := checkOrLit_sound hOm (by omega) hP6
    have hS64 := stateBit_step_true (env t) 6 64 64 (by omega) (fun i h1' h2' =>
      testBit_true_on_block 6 0 i (by omega) (by omega))
    have hS0 := stateBit_step_false (env t) 6 0 64 (by omega) (fun i h1' h2' =>
      testBit_false_on_block 6 0 i (by omega) (by omega))
    rw [hS0.2, hS64.1, stateBit_top, stateBit_top]
    simp only [Bool.xor_false] at h1
    rw [h1]
    cases orRange (env t) 64 64 <;> rfl
  have hP5v : env t 135 = stateBit (env t) 5 0 true := by
    have hUt := checkOrLit_sound hOm (by omega) hUtop
    have hLt := checkOrLit_sound hOm (by omega) hLtop
    have hUb := checkOrLit_sound hOm (by omega) hUbot
    have hC := checkCone3_sound hv t hP5
    simp only [evalBitAt] at hC
    have hS96 := stateBit_step_true (env t) 5 96 32 (by omega) (fun i h1' h2' =>
      testBit_true_on_block 5 1 i (by omega) (by omega))
    have hS64 := stateBit_step_false (env t) 5 64 32 (by omega) (fun i h1' h2' =>
      testBit_false_on_block 5 1 i (by omega) (by omega))
    have hS32 := stateBit_step_true (env t) 5 32 32 (by omega) (fun i h1' h2' =>
      testBit_true_on_block 5 0 i (by omega) (by omega))
    have hS0 := stateBit_step_false (env t) 5 0 32 (by omega) (fun i h1' h2' =>
      testBit_false_on_block 5 0 i (by omega) (by omega))
    rw [hS0.2, hS32.1, hS64.1, hS64.2, hS96.1, hS96.2, stateBit_top, stateBit_top, hC]
    simp only [Bool.xor_true] at hUt hLt hUb
    rw [← hUt, ← hLt, ← hUb]
    cases env t 268 <;> cases env t 286 <;> cases env t 318 <;> rfl
  have hP4v : env t 134 = stateBit (env t) 4 0 true := checkPrioChainCert_sound hv t hOm prioCertK4 hK4
  have hP3v : env t 133 = stateBit (env t) 3 0 true := checkPrioChainCert_sound hv t hOm prioCertK3 hK3
  have hP2v : env t 132 = stateBit (env t) 2 0 true := checkPrioChainCert_sound hv t hOm prioCertK2 hK2
  have hP1v : env t 131 = stateBit (env t) 1 0 true := checkPrioChainCert_sound hv t hOm prioCertK1 hK1
  have hP0v : env t 130 = stateBit (env t) 0 0 true := checkPrioChain0Cert_sound hv t prioCertK0 hK0
  have hpOk := hPorts p hp
  clear hp hOm h1337 hF hP6 hUtop hLtop hUbot hP5 hK4 hK3 hK2 hK1 hK0 hPorts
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
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = prioOutBitVal (env t) nid := by
          simp only [evalBitAt, prioOutBitVal]
          have hcases : nid = 130 ∨ nid = 131 ∨ nid = 132 ∨ nid = 133 ∨
                        nid = 134 ∨ nid = 135 ∨ nid = 136 ∨ nid = 137 := by omega
          rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
            simp [hP0v, hP1v, hP2v, hP3v, hP4v, hP5v, hP6v, hFv]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [prioPortSpec] using hres

/-! ## 5. Verified Structural Proof for `epfl_priority_opt` (247-Cell Balanced Binary Tree) -/

private def checkPrioOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 13 m.cells
  (List.range 7).all fun lvl =>
    (List.range (2 ^ (6 - lvl))).all fun j =>
      checkCone2 13 tr 2 (prioAny prioBaseId lvl (2 * j)) (prioAny prioBaseId lvl (2 * j + 1))
        (prioAny prioBaseId (lvl + 1) j) (fun a b => a || b) &&
      (List.range lvl).all fun k =>
        checkCone3 13 tr 2 (prioIdx prioBaseId lvl (2 * j) k) (prioIdx prioBaseId lvl (2 * j + 1) k)
          (prioAny prioBaseId lvl (2 * j + 1)) (prioIdx prioBaseId (lvl + 1) j k)
          (fun lo hi sel => if sel then hi else lo)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_opt_struct_ok : checkPrioOptStruct epfl_priority_opt = true := by decide

private theorem prio_opt_spec (env : NetEnv) (hv : epfl_priority_opt.valid env)
    (p : Port) (hp : p ∈ epfl_priority_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = prioPortSpec p (env t) := by
  have hpOk : (match p.bits with | [.net nid] => decide (130 ≤ nid && nid ≤ 137) | _ => false) = true := by
    have hB := prio_base_struct_ok
    simp only [checkPrioBaseStruct] at hB
    apply List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp hB).2 p hp
  clear hp
  have hS := prio_opt_struct_ok
  simp only [checkPrioOptStruct, Bool.and_eq_true, List.all_eq_true] at hS
  have hTree : ∀ lvl ≤ 7, ∀ j < 2 ^ (7 - lvl),
      evalBitAt (env t) (prioAny prioBaseId lvl j) =
        (highestBit (env t) (j * 2 ^ lvl) (2 ^ lvl)).isSome ∧
      (∀ k < lvl, evalBitAt (env t) (prioIdx prioBaseId lvl j k) =
        match highestBit (env t) (j * 2 ^ lvl) (2 ^ lvl) with
        | some hb => hb.testBit k
        | none => false) := by
    intro lvl
    induction lvl with
    | zero =>
      intro _ j _
      refine ⟨by simp [prioAny, evalBitAt, highestBit]; cases env t (2 + j) <;> rfl,
              fun k hk => by omega⟩
    | succ lvl ih =>
      intro hle j hj
      have hj' : j < 2 ^ (6 - lvl) := by
        have : 7 - (lvl + 1) = 6 - lvl := by omega
        rw [this] at hj; apply hj
      have hNode := hS lvl (List.mem_range.mpr (by omega)) j (List.mem_range.mpr hj')
      have hOr := checkCone2_sound hv t hNode.1
      have hpow_sub : 7 - lvl = (6 - lvl) + 1 := by omega
      have h2j_lt : 2 * j + 1 < 2 ^ (7 - lvl) := by
        rw [hpow_sub, Nat.pow_succ]; omega
      have hLo := ih (by omega) (2 * j) (by omega)
      have hHi := ih (by omega) (2 * j + 1) h2j_lt
      have hBaseLo : (2 * j) * 2 ^ lvl = j * 2 ^ (lvl + 1) := by
        rw [Nat.pow_succ]; grind
      have hBaseHi : (2 * j + 1) * 2 ^ lvl = j * 2 ^ (lvl + 1) + 2 ^ lvl := by
        rw [Nat.pow_succ]; grind
      have hSplit : highestBit (env t) (j * 2 ^ (lvl + 1)) (2 ^ (lvl + 1)) =
          match highestBit (env t) (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) with
          | some hb => some hb
          | none    => highestBit (env t) (j * 2 ^ (lvl + 1)) (2 ^ lvl) := by
        rw [show 2 ^ (lvl + 1) = 2 ^ lvl + 2 ^ lvl by rw [Nat.pow_succ]; omega]
        apply highestBit_split
      rw [hBaseLo] at hLo
      rw [hBaseHi] at hHi
      constructor
      · rw [hOr, hLo.1, hHi.1, hSplit]
        cases highestBit (env t) (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) <;>
          cases highestBit (env t) (j * 2 ^ (lvl + 1)) (2 ^ lvl) <;> rfl
      · intro k hk
        by_cases htop : k = lvl
        · rw [htop]
          simp only [prioIdx, Nat.add_sub_cancel, beq_self_eq_true, ↓reduceIte]
          rw [hHi.1, hSplit]
          cases hH : highestBit (env t) (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) with
          | some hb =>
            have hm := highestBit_mem _ _ _ _ hH
            have htb := testBit_true_on_block lvl j hb
              (by rw [Nat.pow_succ] at hm; grind) (by rw [Nat.pow_succ] at hm; grind)
            simp [htb]
          | none =>
            cases hL : highestBit (env t) (j * 2 ^ (lvl + 1)) (2 ^ lvl) with
            | none => rfl
            | some hb =>
              have hm := highestBit_mem _ _ _ _ hL
              have htb := testBit_false_on_block lvl j hb
                (by rw [Nat.pow_succ] at hm; grind) (by rw [Nat.pow_succ] at hm; grind)
              simp [htb]
        · have hklt : k < lvl := by omega
          have hMx := checkCone3_sound hv t (hNode.2 k (List.mem_range.mpr hklt))
          rw [hMx, hHi.1, hHi.2 k hklt, hLo.2 k hklt, hSplit]
          cases highestBit (env t) (j * 2 ^ (lvl + 1) + 2 ^ lvl) (2 ^ lvl) <;> simp
  have hRoot := hTree 7 (by omega) 0 (by decide)
  simp only [Nat.zero_mul] at hRoot
  have hFv : env t 137 = (highestBit (env t) 0 128).isSome := by
    simpa [prioAny, evalBitAt] using hRoot.1
  have hPk : ∀ k < 7, env t (130 + k) = stateBit (env t) k 0 true := by
    intro k hk
    have h1 := hRoot.2 k hk
    have hbitEq : prioIdx prioBaseId 7 0 k = .net (130 + k) := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    rw [hbitEq] at h1
    simp only [evalBitAt, stateBit, Nat.sub_zero] at h1 ⊢
    rw [h1]
    cases highestBit (env t) 0 128 <;> simp
  clear hS hTree hRoot hv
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
        simp only [decide_eq_true_eq, Bool.and_eq_true] at hpOk
        have hBit : evalBitAt (env t) (.net nid) = prioOutBitVal (env t) nid := by
          simp only [evalBitAt, prioOutBitVal]
          by_cases hlt : nid < 137
          · have h1 := hPk (nid - 130) (by omega)
            rw [show 130 + (nid - 130) = nid by omega] at h1
            simp [hpOk.1, hlt, h1]
          · have hEq : nid = 137 := by omega
            subst hEq; simp [hFv]
        have hres := evalBitsW_port_singleton_eq (p := ⟨pname, pdir, [.net nid]⟩) rfl hBit
        simpa [prioPortSpec] using hres

/-! ## 6. End-to-End Unconditional `≃_sync` Theorem -/

set_option maxRecDepth 65536 in
private def prio_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_priority_base)

set_option maxRecDepth 32768 in
private def prio_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_priority_opt)

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 65536 in
private theorem prio_base_dag_ok : checkCombDag 12 epfl_priority_base prio_base_topo = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem prio_opt_dag_ok : checkCombDag 13 epfl_priority_opt prio_opt_topo = true := by decide

private theorem prio_ports_eq : epfl_priority_base.ports = epfl_priority_opt.ports := by rfl

set_option maxRecDepth 16384 in
private theorem prio_inputs_present :
    (List.range 128).all (fun i => epfl_priority_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem prio_spec_dep (p : Port) (hp : p ∈ epfl_priority_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_priority_base.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    prioPortSpec p st₁ = prioPortSpec p st₂ := by
  clear hp
  have hAll := List.all_eq_true.mp prio_inputs_present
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

/-- **Main Theorem (`epfl_priority_syncEquiv`):**
    The real 2,349-cell EPFL `priority` benchmark (`149/18` LUT-6 agg, `568/307` AIG agg,
    `671/139` CMOS2) and our 247-cell balanced binary-tree priority encoder (`118/5` LUT-6,
    `367/34` AIG agg, `470/19` CMOS2 — dominating aggressive Yosys+ABC on ALL 6 area/depth
    metrics!) are unconditionally synchronously equivalent (`≃_sync`) over all `2¹²⁸` inputs. -/
theorem epfl_priority_syncEquiv :
    epfl_priority_base.toStreamModule ≃_sync epfl_priority_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec prioPortSpec prio_ports_eq prio_base_dag_ok prio_opt_dag_ok
    prio_spec_dep prio_base_spec prio_opt_spec

#print axioms epfl_priority_syncEquiv

end Graphiti.RTLIL.EpflPriorityOpt
