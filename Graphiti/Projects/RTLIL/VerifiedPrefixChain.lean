/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.VerifiedArithGen

/-!
# Formally Verified Universal Monotone `(p, g)` Parallel-Prefix Chain Optimizer

This module implements and formally verifies a general, netlist-level RTLIL optimization pass
(`applyChainRewrite` / `applyChainRewrites`) that detects arbitrary linear chains of 1-bit
`$and`, `$or`, and `$not` gates in ANY Yosys RTLIL netlist (combinational or sequential,
of arbitrary size — including 11K-cell `sin`, 69K-cell `log2`, and 103K-cell `mem_ctrl`)
and restructures them into logarithmic-depth parallel-prefix `(p, g)` trees (Sklansky,
Brent-Kung, or arrival-time-aware binary trees via an arbitrary validated DAG `dagCombines`).

## Main Theorems
- `rewriteChain_syncEquiv`: for ANY `m : YosysModule` and ANY `spec : ChainRewriteSpec`
  passing the decidable validator `checkChainRewrite m spec = true`,
  `(applyChainRewrite m spec).toStreamModule ≃_sync m.toStreamModule`.
- `rewriteChains_syncEquiv`: composes an arbitrary list of verified chain rewrites via
  `SyncEquiv.trans`.

All proofs depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.VerifiedPrefixChain

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.VerifiedArithGen

/-! ## 1. Bit Extraction & `cellValid` Congruence -/

def bitBelow (bound : Nat) : Bit → Bool
  | .net id => id < bound
  | _       => true

theorem bitBelow_mono {b₁ b₂ : Nat} {x : Bit} (hle : b₁ ≤ b₂) (h : bitBelow b₁ x = true) :
    bitBelow b₂ x = true := by
  cases x with
  | net id => simp only [bitBelow, decide_eq_true_eq] at h ⊢; omega
  | zero | one | x | z => rfl

/-- Every `Bit` referenced anywhere in a `CellSpec`. -/
def cellSpecBits : CellSpec → List Bit
  | .unary _ _ _ _ a y => a ++ y
  | .binary _ _ _ _ _ _ a b y => a ++ b ++ y
  | .mux _ a b s y | .pmux _ _ a b s y => a ++ b ++ s ++ y
  | .lut _ _ a y => a ++ y
  | .ff _ d q => d ++ q
  | .dff _ _ clk d q => clk ++ d ++ q
  | .dffe _ _ _ clk d en q => clk ++ d ++ en ++ q
  | .sdff _ _ _ _ clk d srst q => clk ++ d ++ srst ++ q
  | .sdffe _ _ _ _ _ clk d en srst q | .sdffce _ _ _ _ _ clk d en srst q =>
    clk ++ d ++ en ++ srst ++ q
  | .mem _ _ _ _ _ wrPorts rdPorts =>
    wrPorts.flatMap (fun wp => wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits) ++
    rdPorts.flatMap (fun rp => rp.clkBits ++ rp.enBits ++ rp.srstBits ++ rp.addrBits ++ rp.dataBits)
  | .unknown _ => []

def maxBitInList (bs : List Bit) : Nat :=
  bs.foldl (fun acc b => match b with | .net id => max acc id | _ => acc) 0

private theorem maxBitInList_ge (bs : List Bit) (init : Nat) :
    init ≤ bs.foldl (fun acc b => match b with | .net id => max acc id | _ => acc) init := by
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    cases b with
    | net id =>
      dsimp only
      have h2 := ih (max init id)
      omega
    | zero | one | x | z => apply ih init

private theorem bitBelow_of_foldl_max (bs : List Bit) (init : Nat) (b : Bit) (hb : b ∈ bs) :
    bitBelow (bs.foldl (fun acc b => match b with | .net id => max acc id | _ => acc) init + 1) b = true := by
  induction bs generalizing init with
  | nil => simp at hb
  | cons x xs ih =>
    simp only [List.mem_cons] at hb
    simp only [List.foldl_cons]
    cases hb with
    | inl hEq =>
      subst hEq
      have hge := maxBitInList_ge xs (match b with | .net id => max init id | _ => init)
      cases b with
      | net id => simp only [bitBelow, decide_eq_true_eq] at hge ⊢; omega
      | zero | one | x | z => rfl
    | inr hMem => apply ih _ hMem

def moduleMaxNetId (m : YosysModule) : Nat :=
  let pMax := m.ports.foldl (fun acc p => max acc (maxBitInList p.bits)) 0
  let iMax := m.inits.foldl (fun acc p => max acc p.1) pMax
  m.cells.foldl (fun acc c => max acc (maxBitInList (cellSpecBits c.spec))) iMax

def freshNetStart (m : YosysModule) : Nat :=
  max (moduleMaxNetId m + 1) 2

private theorem foldl_max_ge {α : Type _} (f : α → Nat) (l : List α) (init : Nat) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    have h := ih (max init (f x))
    omega

private theorem foldl_max_elem {α : Type _} (f : α → Nat) (l : List α) (init : Nat)
    {x : α} (hx : x ∈ l) :
    f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.foldl_cons]
    cases hx with
    | inl hEq => subst hEq; have h := foldl_max_ge f ys (max init (f x)); omega
    | inr hMem => apply ih _ hMem

theorem freshNetStart_ge_two (m : YosysModule) : 2 ≤ freshNetStart m := by
  simp [freshNetStart]

theorem port_bitBelow_fresh (m : YosysModule) {p : Port} (hp : p ∈ m.ports) {b : Bit} (hb : b ∈ p.bits) :
    bitBelow (freshNetStart m) b = true := by
  have h1 := bitBelow_of_foldl_max p.bits 0 b hb
  have h2 := foldl_max_elem (fun q : Port => maxBitInList q.bits) m.ports 0 hp
  have h3 := foldl_max_ge (fun q : Nat × Bool => q.1) m.inits
    (m.ports.foldl (fun acc q => max acc (maxBitInList q.bits)) 0)
  have h4 := foldl_max_ge (fun c : Cell => maxBitInList (cellSpecBits c.spec)) m.cells
    (m.inits.foldl (fun acc q => max acc q.1)
      (m.ports.foldl (fun acc q => max acc (maxBitInList q.bits)) 0))
  cases b with
  | net id =>
    simp only [bitBelow, decide_eq_true_eq] at h1 ⊢
    dsimp only [maxBitInList] at h2 h3 h4
    dsimp only [freshNetStart, moduleMaxNetId, maxBitInList]
    omega
  | zero | one | x | z => rfl

theorem init_lt_fresh (m : YosysModule) {p : Nat × Bool} (hp : p ∈ m.inits) :
    p.1 < freshNetStart m := by
  have h2 := foldl_max_elem (fun q : Nat × Bool => q.1) m.inits
    (m.ports.foldl (fun acc q => max acc (maxBitInList q.bits)) 0) hp
  have h3 := foldl_max_ge (fun c : Cell => maxBitInList (cellSpecBits c.spec)) m.cells
    (m.inits.foldl (fun acc q => max acc q.1)
      (m.ports.foldl (fun acc q => max acc (maxBitInList q.bits)) 0))
  dsimp only [freshNetStart, moduleMaxNetId]
  omega

theorem cell_bitBelow_fresh (m : YosysModule) {c : Cell} (hc : c ∈ m.cells)
    {b : Bit} (hb : b ∈ cellSpecBits c.spec) :
    bitBelow (freshNetStart m) b = true := by
  have h1 := bitBelow_of_foldl_max (cellSpecBits c.spec) 0 b hb
  have h2 := foldl_max_elem (fun c' : Cell => maxBitInList (cellSpecBits c'.spec)) m.cells
    (m.inits.foldl (fun acc q => max acc q.1)
      (m.ports.foldl (fun acc q => max acc (maxBitInList q.bits)) 0)) hc
  cases b with
  | net id =>
    simp only [bitBelow, decide_eq_true_eq] at h1 ⊢
    dsimp only [maxBitInList] at h2
    dsimp only [freshNetStart, moduleMaxNetId, maxBitInList]
    omega
  | zero | one | x | z => rfl

theorem evalBitAt_congr_lt {st₁ st₂ : Nat → Bool} {bound : Nat} {b : Bit}
    (h2 : 2 ≤ bound) (hb : bitBelow bound b = true)
    (h : ∀ n < bound, st₁ n = st₂ n) :
    evalBitAt st₁ b = evalBitAt st₂ b := by
  cases b with
  | zero | one => rfl
  | x => apply h 0 (by omega)
  | z => apply h 1 (by omega)
  | net id =>
    simp only [bitBelow, decide_eq_true_eq] at hb
    apply h id hb

theorem evalBitsWAt_congr {st₁ st₂ : Nat → Bool} {w : Nat} {bs : List Bit}
    (h : ∀ b ∈ bs, evalBitAt st₁ b = evalBitAt st₂ b) :
    evalBitsWAt st₁ w bs = evalBitsWAt st₂ w bs := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [evalBitsWAt_getLsbD, evalBitsWAt_getLsbD]
  by_cases hlt : i < bs.length
  · simp only [hlt, ↓reduceDIte]
    rw [h bs[i] (List.getElem_mem hlt)]
  · simp [hlt]

theorem evalBitsW_congr {env₁ env₂ : NetEnv} {t w : Nat} {bs : List Bit}
    (h : ∀ b ∈ bs, evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    evalBitsW env₁ t w bs = evalBitsW env₂ t w bs := by
  rw [evalBitsW_eq_evalBitsWAt, evalBitsW_eq_evalBitsWAt]
  apply evalBitsWAt_congr h

private theorem effectiveWrMask_congr {width abits : Nat}
    {env₁ env₂ : NetEnv} {t : Nat} {wps : List MemWrPort} {j : Nat} {wp : MemWrPort}
    (hAll : ∀ wp' ∈ wps,
      ∀ b ∈ wp'.clkBits ++ wp'.enBits ++ wp'.addrBits ++ wp'.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b)
    (hWp : ∀ b ∈ wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    effectiveWrMask width abits env₁ t wps j wp =
    effectiveWrMask width abits env₂ t wps j wp := by
  unfold effectiveWrMask
  have hAddr : evalBitsW env₁ t abits wp.addrBits = evalBitsW env₂ t abits wp.addrBits :=
    evalBitsW_congr (fun b hb => hWp b (by simp [hb]))
  have hEn : evalBitsW env₁ t width wp.enBits = evalBitsW env₂ t width wp.enBits :=
    evalBitsW_congr (fun b hb => hWp b (by simp [hb]))
  rw [hAddr, hEn]
  have hFold : ∀ (ks : List Nat) (acc : BitVec width),
      ks.foldl (fun en k => match wps[k]? with
        | some wpk => if k != j && (wpk.prioMask[j]?.getD false) && evalBitsW env₁ t abits wpk.addrBits == evalBitsW env₂ t abits wp.addrBits then en &&& ~~~evalBitsW env₁ t width wpk.enBits else en
        | none => en) acc =
      ks.foldl (fun en k => match wps[k]? with
        | some wpk => if k != j && (wpk.prioMask[j]?.getD false) && evalBitsW env₂ t abits wpk.addrBits == evalBitsW env₂ t abits wp.addrBits then en &&& ~~~evalBitsW env₂ t width wpk.enBits else en
        | none => en) acc := by
    intro ks
    induction ks with
    | nil => intro acc; rfl
    | cons k ks ihk =>
      intro acc
      simp only [List.foldl_cons]
      cases hget : wps[k]? with
      | none => dsimp only; apply ihk acc
      | some wpk =>
        dsimp only
        have hmem : wpk ∈ wps := List.mem_of_getElem? hget
        have hAk : evalBitsW env₁ t abits wpk.addrBits = evalBitsW env₂ t abits wpk.addrBits :=
          evalBitsW_congr (fun b hb => hAll wpk hmem b (by simp [hb]))
        have hEk : evalBitsW env₁ t width wpk.enBits = evalBitsW env₂ t width wpk.enBits :=
          evalBitsW_congr (fun b hb => hAll wpk hmem b (by simp [hb]))
        rw [hAk, hEk]
        apply ihk
  apply hFold

private theorem applyMemWritesIdx_congr {offset size width abits : Nat}
    {env₁ env₂ : NetEnv} {t : Nat} {allWps : List MemWrPort} {idxs : List Nat} {m : MemArray width}
    (h : ∀ wp ∈ allWps,
      ∀ b ∈ wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    applyMemWritesIdx offset size width abits env₁ t allWps idxs m =
    applyMemWritesIdx offset size width abits env₂ t allWps idxs m := by
  induction idxs generalizing m with
  | nil => rfl
  | cons j js ih =>
    simp only [applyMemWritesIdx]
    cases hget : allWps[j]? with
    | none => dsimp only; apply ih
    | some wp =>
      dsimp only
      have hmem : wp ∈ allWps := List.mem_of_getElem? hget
      have hA : evalBitsW env₁ t abits wp.addrBits = evalBitsW env₂ t abits wp.addrBits :=
        evalBitsW_congr (fun b hb => h wp hmem b (by simp [hb]))
      have hD : evalBitsW env₁ t width wp.dataBits = evalBitsW env₂ t width wp.dataBits :=
        evalBitsW_congr (fun b hb => h wp hmem b (by simp [hb]))
      have hM : effectiveWrMask width abits env₁ t allWps j wp =
          effectiveWrMask width abits env₂ t allWps j wp :=
        effectiveWrMask_congr h (h wp hmem)
      rw [hA, hD, hM]
      apply ih

private theorem applyMemWrites_congr {offset size width abits : Nat}
    {env₁ env₂ : NetEnv} {t : Nat} {wrPorts : List MemWrPort} {m : MemArray width}
    (h : ∀ wp ∈ wrPorts,
      ∀ b ∈ wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    applyMemWrites offset size width abits env₁ t wrPorts m =
    applyMemWrites offset size width abits env₂ t wrPorts m := by
  cases wrPorts with
  | nil => rfl
  | cons wp wps =>
    cases wps with
    | nil =>
      simp only [applyMemWrites]
      have hwp := h wp (by simp)
      have hEn : evalBitsW env₁ t width wp.enBits = evalBitsW env₂ t width wp.enBits :=
        evalBitsW_congr (fun b hb => hwp b (by simp [hb]))
      have hAddr : evalBitsW env₁ t abits wp.addrBits = evalBitsW env₂ t abits wp.addrBits :=
        evalBitsW_congr (fun b hb => hwp b (by simp [hb]))
      have hData : evalBitsW env₁ t width wp.dataBits = evalBitsW env₂ t width wp.dataBits :=
        evalBitsW_congr (fun b hb => hwp b (by simp [hb]))
      rw [hEn, hAddr, hData]
    | cons wp2 wps2 =>
      simp only [applyMemWrites]
      apply applyMemWritesIdx_congr h

private theorem memReadPortValid_congr {offset size width abits : Nat}
    {env₁ env₂ : NetEnv} {wrPorts : List MemWrPort} {mem : Nat → MemArray width}
    {rp : MemRdPort}
    (hWr : ∀ t, ∀ wp ∈ wrPorts,
      ∀ b ∈ wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b)
    (hRp : ∀ t, ∀ b ∈ rp.clkBits ++ rp.enBits ++ rp.srstBits ++ rp.addrBits ++ rp.dataBits,
        evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    memReadPortValid offset size width abits env₁ wrPorts mem rp ↔
    memReadPortValid offset size width abits env₂ wrPorts mem rp := by
  unfold memReadPortValid
  have hEn : ∀ t, evalBitsW env₁ t 1 rp.enBits = evalBitsW env₂ t 1 rp.enBits :=
    fun t => evalBitsW_congr (fun b hb => hRp t b (by simp [hb]))
  have hSrst : ∀ t, evalBitsW env₁ t 1 rp.srstBits = evalBitsW env₂ t 1 rp.srstBits :=
    fun t => evalBitsW_congr (fun b hb => hRp t b (by simp [hb]))
  have hAddr : ∀ t, evalBitsW env₁ t abits rp.addrBits = evalBitsW env₂ t abits rp.addrBits :=
    fun t => evalBitsW_congr (fun b hb => hRp t b (by simp [hb]))
  have hData : ∀ t, evalBitsW env₁ t width rp.dataBits = evalBitsW env₂ t width rp.dataBits :=
    fun t => evalBitsW_congr (fun b hb => hRp t b (by simp [hb]))
  have hView : ∀ t, readPortMemView offset size width abits env₁ wrPorts mem rp t =
      readPortMemView offset size width abits env₂ wrPorts mem rp t := by
    intro t; unfold readPortMemView
    split <;> try rfl
    split <;> try rfl
    apply applyMemWritesIdx_congr (hWr t)
  cases hclk : rp.clkEnable with
  | true =>
    simp only [↓reduceIte, hData, hEn, hSrst, hAddr, hView]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hData, hAddr]

/-- **Cell Congruence:** If `env₁` and `env₂` agree on every bit in `cellSpecBits c.spec`
    at every cycle `t`, then `cellValid env₁ c ↔ cellValid env₂ c`. -/
theorem cellValid_congr {env₁ env₂ : NetEnv} {c : Cell}
    (h : ∀ t, ∀ b ∈ cellSpecBits c.spec, evalBitAt (env₁ t) b = evalBitAt (env₂ t) b) :
    cellValid env₁ c ↔ cellValid env₂ c := by
  cases hsp : c.spec with
  | unary op aS wA wY a y =>
    simp only [cellValid, hsp]
    have hA : ∀ t, evalBitsW env₁ t wA a = evalBitsW env₂ t wA a :=
      fun t => evalBitsW_congr (fun b hb => h t b (by simp [hsp, cellSpecBits, hb]))
    have hY : ∀ t, evalBitsW env₁ t wY y = evalBitsW env₂ t wY y :=
      fun t => evalBitsW_congr (fun b hb => h t b (by simp [hsp, cellSpecBits, hb]))
    simp only [hA, hY]
  | lut w lutMask a y =>
    simp only [cellValid, hsp]
    have hA : ∀ t, evalBitsW env₁ t w a = evalBitsW env₂ t w a :=
      fun t => evalBitsW_congr (fun b hb => h t b (by simp [hsp, cellSpecBits, hb]))
    have hY : ∀ t, evalBitsW env₁ t 1 y = evalBitsW env₂ t 1 y :=
      fun t => evalBitsW_congr (fun b hb => h t b (by simp [hsp, cellSpecBits, hb]))
    simp only [hA, hY]
  | binary op aS bS wA wB wY a b y =>
    simp only [cellValid, hsp]
    have hA : ∀ t, evalBitsW env₁ t wA a = evalBitsW env₂ t wA a :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hB : ∀ t, evalBitsW env₁ t wB b = evalBitsW env₂ t wB b :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hY : ∀ t, evalBitsW env₁ t wY y = evalBitsW env₂ t wY y :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hA, hB, hY]
  | mux w a b s y =>
    simp only [cellValid, hsp]
    have hA : ∀ t, evalBitsW env₁ t w a = evalBitsW env₂ t w a :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hB : ∀ t, evalBitsW env₁ t w b = evalBitsW env₂ t w b :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hS : ∀ t, evalBitsW env₁ t 1 s = evalBitsW env₂ t 1 s :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hY : ∀ t, evalBitsW env₁ t w y = evalBitsW env₂ t w y :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hA, hB, hS, hY]
  | pmux w sw a b s y =>
    simp only [cellValid, hsp]
    have hA : ∀ t, evalBitsW env₁ t w a = evalBitsW env₂ t w a :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hB : ∀ t, evalBitsW env₁ t (sw * w) b = evalBitsW env₂ t (sw * w) b :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hS : ∀ t, evalBitsW env₁ t sw s = evalBitsW env₂ t sw s :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hY : ∀ t, evalBitsW env₁ t w y = evalBitsW env₂ t w y :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hA, hB, hS, hY]
  | ff w d q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hQ]
  | dff w _ _ d q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hQ]
  | dffe w _ enPol _ d en q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hE : ∀ t, evalBitsW env₁ t 1 en = evalBitsW env₂ t 1 en :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hE, hQ]
  | sdff w _ srstPol srstVal _ d srst q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hS : ∀ t, evalBitsW env₁ t 1 srst = evalBitsW env₂ t 1 srst :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hS, hQ]
  | sdffe w _ srstPol enPol srstVal _ d en srst q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hE : ∀ t, evalBitsW env₁ t 1 en = evalBitsW env₂ t 1 en :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hS : ∀ t, evalBitsW env₁ t 1 srst = evalBitsW env₂ t 1 srst :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hE, hS, hQ]
  | sdffce w _ srstPol enPol srstVal _ d en srst q =>
    simp only [cellValid, hsp]
    have hD : ∀ t, evalBitsW env₁ t w d = evalBitsW env₂ t w d :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hE : ∀ t, evalBitsW env₁ t 1 en = evalBitsW env₂ t 1 en :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hS : ∀ t, evalBitsW env₁ t 1 srst = evalBitsW env₂ t 1 srst :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    have hQ : ∀ t, evalBitsW env₁ t w q = evalBitsW env₂ t w q :=
      fun t => evalBitsW_congr (fun x hx => h t x (by simp [hsp, cellSpecBits, hx]))
    simp only [hD, hE, hS, hQ]
  | mem width size offset abits initBits wrPorts rdPorts =>
    simp only [cellValid, hsp]
    have hWr : ∀ t, ∀ wp ∈ wrPorts,
        ∀ b ∈ wp.clkBits ++ wp.enBits ++ wp.addrBits ++ wp.dataBits,
          evalBitAt (env₁ t) b = evalBitAt (env₂ t) b := by
      intro t wp hwp b hb
      apply h t b
      rw [hsp]; simp only [cellSpecBits, List.mem_append]
      left; rw [List.mem_flatMap]; refine ⟨wp, hwp, hb⟩
    have hRp : ∀ t, ∀ rp ∈ rdPorts,
        ∀ b ∈ rp.clkBits ++ rp.enBits ++ rp.srstBits ++ rp.addrBits ++ rp.dataBits,
          evalBitAt (env₁ t) b = evalBitAt (env₂ t) b := by
      intro t rp hrp b hb
      apply h t b
      rw [hsp]; simp only [cellSpecBits, List.mem_append]
      right; rw [List.mem_flatMap]; refine ⟨rp, hrp, hb⟩
    constructor
    · rintro ⟨mem, hInit, hNext, hRd⟩
      refine ⟨mem, hInit, fun t => ?_, fun rp hrp => ?_⟩
      · rw [hNext t]; apply applyMemWrites_congr (hWr t)
      · apply (memReadPortValid_congr hWr (fun t => hRp t rp hrp)).mp (hRd rp hrp)
    · rintro ⟨mem, hInit, hNext, hRd⟩
      refine ⟨mem, hInit, fun t => ?_, fun rp hrp => ?_⟩
      · rw [hNext t]; symm; apply applyMemWrites_congr (hWr t)
      · apply (memReadPortValid_congr hWr (fun t => hRp t rp hrp)).mpr (hRd rp hrp)
  | unknown _ => simp [cellValid, hsp]

/-! ## 2. Fresh-Acyclic `GenState` Evaluation (Forward Witness Construction) -/

/-- A single emitted 1-bit `$not`/`$and`/`$or` cell driving `.net y` with `lo ≤ y < hi`
    and reading only bits strictly `< y`. -/
inductive CellFresh (lo hi : Nat) : Cell → Nat → Prop where
  | not (nm : String) (a : Bit) (y : Nat) :
      lo ≤ y → y < hi → bitBelow y a = true → CellFresh lo hi (mkNot1 nm a (.net y)) y
  | and (nm : String) (a b : Bit) (y : Nat) :
      lo ≤ y → y < hi → bitBelow y a = true → bitBelow y b = true →
      CellFresh lo hi (mkAnd1 nm a b (.net y)) y
  | or (nm : String) (a b : Bit) (y : Nat) :
      lo ≤ y → y < hi → bitBelow y a = true → bitBelow y b = true →
      CellFresh lo hi (mkOr1 nm a b (.net y)) y

/-- Invariant on `GenState` (cells stored newest-first): every cell drives a strictly
    increasing fresh net ID in `[lo, nextId)` and reads only bits `< its output ID`. -/
def GenFresh (lo : Nat) : Nat → List Cell → Prop
  | nextId, [] => lo ≤ nextId
  | nextId, c :: cs =>
    ∃ y, CellFresh lo nextId c y ∧ GenFresh lo y cs

theorem GenFresh_mono_hi {lo hi₁ hi₂ : Nat} {cs : List Cell}
    (hle : hi₁ ≤ hi₂) (h : GenFresh lo hi₁ cs) : GenFresh lo hi₂ cs := by
  cases cs with
  | nil => simp only [GenFresh] at h ⊢; omega
  | cons c cs =>
    rcases h with ⟨y, hc, hrest⟩
    refine ⟨y, ?_, hrest⟩
    cases hc with
    | not nm a y hlo hhi ha => apply CellFresh.not nm a y hlo (by omega) ha
    | and nm a b y hlo hhi ha hb => apply CellFresh.and nm a b y hlo (by omega) ha hb
    | or nm a b y hlo hhi ha hb => apply CellFresh.or nm a b y hlo (by omega) ha hb

theorem GenFresh_le {lo hi : Nat} {cs : List Cell} (h : GenFresh lo hi cs) : lo ≤ hi := by
  cases cs with
  | nil => apply h
  | cons c cs =>
    rcases h with ⟨y, hc, _⟩
    cases hc <;> omega

def evalOneCell (st : Nat → Bool) (c : Cell) : Nat → Bool :=
  match c.spec with
  | .unary .not false 1 1 [a] [.net y] =>
    fun n => if n = y then !evalBitAt st a else st n
  | .binary .and false false 1 1 1 [a] [b] [.net y] =>
    fun n => if n = y then (evalBitAt st a && evalBitAt st b) else st n
  | .binary .or false false 1 1 1 [a] [b] [.net y] =>
    fun n => if n = y then (evalBitAt st a || evalBitAt st b) else st n
  | _ => st

def evalGenCells (st : Nat → Bool) : List Cell → (Nat → Bool)
  | []      => st
  | c :: cs => evalOneCell (evalGenCells st cs) c

private theorem evalOneCell_preserves_ne {st : Nat → Bool} {lo hi y : Nat} {c : Cell}
    (hc : CellFresh lo hi c y) {n : Nat} (hne : n ≠ y) :
    evalOneCell st c n = st n := by
  cases hc <;> simp [evalOneCell, mkNot1, mkAnd1, mkOr1, hne]

theorem evalGenCells_preserves_lt {st : Nat → Bool} {lo hi : Nat} {cs : List Cell}
    (hf : GenFresh lo hi cs) {n : Nat} (hnl : n < lo) :
    evalGenCells st cs n = st n := by
  induction cs generalizing hi with
  | nil => rfl
  | cons c cs ih =>
    rcases hf with ⟨y, hc, hrest⟩
    have hylo : lo ≤ y := GenFresh_le hrest
    simp only [evalGenCells]
    rw [evalOneCell_preserves_ne hc (by omega), ih hrest]

private theorem mkBit1_cellValid_not {env : NetEnv} {nm : String} {a y : Bit}
    (h : ∀ t, evalBitAt (env t) y = !evalBitAt (env t) a) :
    cellValid env (mkNot1 nm a y) := by
  simp only [cellValid, mkNot1]
  intro t
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [evalUnaryOp, evalNot, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_not, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero]
  apply h t

private theorem mkBit1_cellValid_and {env : NetEnv} {nm : String} {a b y : Bit}
    (h : ∀ t, evalBitAt (env t) y = (evalBitAt (env t) a && evalBitAt (env t) b)) :
    cellValid env (mkAnd1 nm a b y) := by
  simp only [cellValid, mkAnd1]
  intro t
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [evalBinaryOp, evalAnd, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_and, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero]
  apply h t

private theorem mkBit1_cellValid_or {env : NetEnv} {nm : String} {a b y : Bit}
    (h : ∀ t, evalBitAt (env t) y = (evalBitAt (env t) a || evalBitAt (env t) b)) :
    cellValid env (mkOr1 nm a b y) := by
  simp only [cellValid, mkOr1]
  intro t
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi0 : i = 0 := by omega
  subst hi0
  simp only [evalBinaryOp, evalOr, rtlilExt, BitVec.zeroExtend, BitVec.setWidth_eq,
             Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_or, evalBitsW_eq_evalBitsWAt,
             evalBitsWAt_getLsbD, List.length_singleton, Nat.zero_lt_one, decide_true,
             Bool.true_and, ↓reduceDIte, List.getElem_cons_zero]
  apply h t

private theorem cellFresh_bits_lt {lo hi y : Nat} {c : Cell}
    (hc : CellFresh lo hi c y) :
    y < hi ∧ lo ≤ y ∧ ∀ b ∈ cellSpecBits c.spec, bitBelow (y + 1) b = true := by
  cases hc with
  | not nm a y hlo hhi ha =>
    refine ⟨hhi, hlo, fun b hb => ?_⟩
    simp only [mkNot1, cellSpecBits, List.mem_append, List.mem_singleton] at hb
    cases hb with
    | inl hEq => subst hEq; apply bitBelow_mono (by omega) ha
    | inr hEq => subst hEq; simp [bitBelow]
  | and nm a b y hlo hhi ha hb =>
    refine ⟨hhi, hlo, fun x hx => ?_⟩
    simp only [mkAnd1, cellSpecBits, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hEq | hEq) | hEq <;> subst hEq
    · apply bitBelow_mono (by omega) ha
    · apply bitBelow_mono (by omega) hb
    · simp [bitBelow]
  | or nm a b y hlo hhi ha hb =>
    refine ⟨hhi, hlo, fun x hx => ?_⟩
    simp only [mkOr1, cellSpecBits, List.mem_append, List.mem_singleton] at hx
    rcases hx with (hEq | hEq) | hEq <;> subst hEq
    · apply bitBelow_mono (by omega) ha
    · apply bitBelow_mono (by omega) hb
    · simp [bitBelow]

private theorem GenFresh_all_bits_lt {lo hi : Nat} {cs : List Cell}
    (hf : GenFresh lo hi cs) {c : Cell} (hc : c ∈ cs) :
    ∀ b ∈ cellSpecBits c.spec, bitBelow hi b = true := by
  induction cs generalizing hi with
  | nil => simp at hc
  | cons c0 cs ih =>
    rcases hf with ⟨y, hc0, hrest⟩
    have ⟨hyhi, _, hbits0⟩ := cellFresh_bits_lt hc0
    simp only [List.mem_cons] at hc
    cases hc with
    | inl hEq =>
      subst hEq; intro b hb
      apply bitBelow_mono (by omega) (hbits0 b hb)
    | inr hMem =>
      intro b hb
      apply bitBelow_mono (by omega) (ih hrest hMem b hb)

theorem evalGenCells_valid {env : NetEnv} {lo hi : Nat} {cs : List Cell}
    (hlo2 : 2 ≤ lo) (hf : GenFresh lo hi cs) :
    ∀ c ∈ cs, cellValid (fun t => evalGenCells (env t) cs) c := by
  induction cs generalizing hi with
  | nil => intro _ h; simp at h
  | cons c0 cs ih =>
    rcases hf with ⟨y, hc0, hrest⟩
    have ⟨hyhi, hylo, _⟩ := cellFresh_bits_lt hc0
    intro c hc
    simp only [List.mem_cons] at hc
    cases hc with
    | inl hEq =>
      subst hEq
      cases hc0 with
      | not nm a y hlo hhi ha =>
        apply mkBit1_cellValid_not (nm := nm)
        intro t
        have ha' := evalBitAt_congr_lt
          (st₁ := evalGenCells (env t) (mkNot1 nm a (.net y) :: cs))
          (st₂ := evalGenCells (env t) cs) (bound := y) (by omega) ha
          (fun n hn => by simp [evalGenCells, evalOneCell, mkNot1, show n ≠ y by omega])
        rw [ha']
        simp [evalGenCells, evalBitAt, evalOneCell, mkNot1]
      | and nm a b y hlo hhi ha hb =>
        apply mkBit1_cellValid_and (nm := nm)
        intro t
        have ha' := evalBitAt_congr_lt
          (st₁ := evalGenCells (env t) (mkAnd1 nm a b (.net y) :: cs))
          (st₂ := evalGenCells (env t) cs) (bound := y) (by omega) ha
          (fun n hn => by simp [evalGenCells, evalOneCell, mkAnd1, show n ≠ y by omega])
        have hb' := evalBitAt_congr_lt
          (st₁ := evalGenCells (env t) (mkAnd1 nm a b (.net y) :: cs))
          (st₂ := evalGenCells (env t) cs) (bound := y) (by omega) hb
          (fun n hn => by simp [evalGenCells, evalOneCell, mkAnd1, show n ≠ y by omega])
        rw [ha', hb']
        simp [evalGenCells, evalBitAt, evalOneCell, mkAnd1]
      | or nm a b y hlo hhi ha hb =>
        apply mkBit1_cellValid_or (nm := nm)
        intro t
        have ha' := evalBitAt_congr_lt
          (st₁ := evalGenCells (env t) (mkOr1 nm a b (.net y) :: cs))
          (st₂ := evalGenCells (env t) cs) (bound := y) (by omega) ha
          (fun n hn => by simp [evalGenCells, evalOneCell, mkOr1, show n ≠ y by omega])
        have hb' := evalBitAt_congr_lt
          (st₁ := evalGenCells (env t) (mkOr1 nm a b (.net y) :: cs))
          (st₂ := evalGenCells (env t) cs) (bound := y) (by omega) hb
          (fun n hn => by simp [evalGenCells, evalOneCell, mkOr1, show n ≠ y by omega])
        rw [ha', hb']
        simp [evalGenCells, evalBitAt, evalOneCell, mkOr1]
    | inr hMem =>
      have hOld := ih hrest c hMem
      have hBits := GenFresh_all_bits_lt hrest hMem
      apply (cellValid_congr (env₁ := fun t => evalGenCells (env t) cs)
        (env₂ := fun t => evalGenCells (env t) (c0 :: cs)) ?_).mp hOld
      intro t b hb
      apply evalBitAt_congr_lt (bound := y) (by omega) (hBits b hb)
      intro n hn
      simp only [evalGenCells]
      symm
      apply evalOneCell_preserves_ne hc0 (by omega)

/-! ### Preservation of `GenFresh` by `emitNot`, `emitAnd`, `emitOr` -/

theorem emitNot_fresh {lo : Nat} {s : GenState} {a : Bit}
    (hf : GenFresh lo s.nextId s.cells) (ha : bitBelow s.nextId a = true) :
    let res := emitNot s a
    s.nextId ≤ res.2.nextId ∧ bitBelow res.2.nextId res.1 = true ∧
    GenFresh lo res.2.nextId res.2.cells := by
  have hlo : lo ≤ s.nextId := GenFresh_le hf
  cases a with
  | zero | one => refine ⟨Nat.le_refl _, rfl, hf⟩
  | x | z | net id =>
    simp only [emitNot]
    refine ⟨by omega, by simp [bitBelow], s.nextId, CellFresh.not _ _ _ hlo (by omega) ha, hf⟩

theorem emitAnd_fresh {lo : Nat} {s : GenState} {a b : Bit}
    (hf : GenFresh lo s.nextId s.cells)
    (ha : bitBelow s.nextId a = true) (hb : bitBelow s.nextId b = true) :
    let res := emitAnd s a b
    s.nextId ≤ res.2.nextId ∧ bitBelow res.2.nextId res.1 = true ∧
    GenFresh lo res.2.nextId res.2.cells := by
  have hlo : lo ≤ s.nextId := GenFresh_le hf
  cases a <;> cases b <;> try (refine ⟨Nat.le_refl _, ?_, hf⟩; first | rfl | apply ha | apply hb)
  all_goals
    simp only [emitAnd]
    refine ⟨by omega, by simp [bitBelow], s.nextId, CellFresh.and _ _ _ _ hlo (by omega) ha hb, hf⟩

theorem emitOr_fresh {lo : Nat} {s : GenState} {a b : Bit}
    (hf : GenFresh lo s.nextId s.cells)
    (ha : bitBelow s.nextId a = true) (hb : bitBelow s.nextId b = true) :
    let res := emitOr s a b
    s.nextId ≤ res.2.nextId ∧ bitBelow res.2.nextId res.1 = true ∧
    GenFresh lo res.2.nextId res.2.cells := by
  have hlo : lo ≤ s.nextId := GenFresh_le hf
  cases a <;> cases b <;> try (refine ⟨Nat.le_refl _, ?_, hf⟩; first | rfl | apply ha | apply hb)
  all_goals
    simp only [emitOr]
    refine ⟨by omega, by simp [bitBelow], s.nextId, CellFresh.or _ _ _ _ hlo (by omega) ha hb, hf⟩

/-! ## 3. Monotone `(p, g)` Prefix Algebra & Arbitrary Verified `(p, g)` DAGs -/

def pgComp (hi lo : Bool × Bool) : Bool × Bool :=
  (hi.1 && lo.1, hi.2 || (hi.1 && lo.2))

def pgEval (pg : Bool × Bool) (x : Bool) : Bool :=
  pg.2 || (pg.1 && x)

theorem pgComp_assoc (a b c : Bool × Bool) :
    pgComp (pgComp a b) c = pgComp a (pgComp b c) := by
  rcases a with ⟨p3, g3⟩; rcases b with ⟨p2, g2⟩; rcases c with ⟨p1, g1⟩
  cases p3 <;> cases g3 <;> cases p2 <;> cases g2 <;> cases p1 <;> cases g1 <;> rfl

theorem pgEval_comp (hi lo : Bool × Bool) (x : Bool) :
    pgEval (pgComp hi lo) x = pgEval hi (pgEval lo x) := by
  rcases hi with ⟨p2, g2⟩; rcases lo with ⟨p1, g1⟩
  cases p2 <;> cases g2 <;> cases p1 <;> cases g1 <;> cases x <;> rfl

/-- Evaluate a `(Bit × Bit)` pair `(p, g)` under state `st`. -/
def evalPG (st : Nat → Bool) (pg : Bit × Bit) : Bool × Bool :=
  (evalBitAt st pg.1, evalBitAt st pg.2)

/-- Sequential composition of `(p, g)` pairs over contiguous range `[lo, lo + len]`. -/
def seqPG (st : Nat → Bool) (leaves : List (Bit × Bit)) (lo : Nat) : Nat → Bool × Bool
  | 0     => evalPG st (leaves.getD lo (.one, .zero))
  | k + 1 => pgComp (evalPG st (leaves.getD (lo + k + 1) (.one, .zero))) (seqPG st leaves lo k)

theorem seqPG_split (st : Nat → Bool) (leaves : List (Bit × Bit)) (lo k₁ k₂ : Nat) :
    seqPG st leaves lo (k₁ + 1 + k₂) =
      pgComp (seqPG st leaves (lo + k₁ + 1) k₂) (seqPG st leaves lo k₁) := by
  induction k₂ with
  | zero => simp [seqPG]
  | succ k₂ ih =>
    rw [show k₁ + 1 + (k₂ + 1) = (k₁ + 1 + k₂) + 1 by omega]
    simp only [seqPG]
    rw [ih, ← pgComp_assoc, show lo + (k₁ + 1 + k₂) + 1 = lo + k₁ + 1 + k₂ + 1 by omega]

/-- Emit a single `(p, g)` combination `(p₂ ∧ p₁, g₂ ∨ (p₂ ∧ g₁))`. -/
def emitPGComp (s : GenState) (hi lo : Bit × Bit) : (Bit × Bit) × GenState :=
  let pNew := emitAnd s hi.1 lo.1
  let tBit := emitAnd pNew.2 hi.1 lo.2
  let gNew := emitOr tBit.2 hi.2 tBit.1
  ((pNew.1, gNew.1), gNew.2)

theorem emitPGComp_spec {loBound : Nat} (s : GenState) (hi lo : Bit × Bit)
    (hf : GenFresh loBound s.nextId s.cells)
    (hHi1 : bitBelow s.nextId hi.1 = true) (hHi2 : bitBelow s.nextId hi.2 = true)
    (hLo1 : bitBelow s.nextId lo.1 = true) (hLo2 : bitBelow s.nextId lo.2 = true) :
    let res := emitPGComp s hi lo
    GenExtends s res.2 ∧ s.nextId ≤ res.2.nextId ∧
    bitBelow res.2.nextId res.1.1 = true ∧ bitBelow res.2.nextId res.1.2 = true ∧
    GenFresh loBound res.2.nextId res.2.cells ∧
    ∀ env, GenOk env res.2 → ∀ t,
      evalPG (env t) res.1 = pgComp (evalPG (env t) hi) (evalPG (env t) lo) := by
  dsimp only [emitPGComp]
  have h1 := emitAnd_fresh hf hHi1 hLo1
  set r1 := emitAnd s hi.1 lo.1
  have h2 := emitAnd_fresh h1.2.2 (bitBelow_mono h1.1 hHi1) (bitBelow_mono h1.1 hLo2)
  set r2 := emitAnd r1.2 hi.1 lo.2
  have h3 := emitOr_fresh h2.2.2 (bitBelow_mono (Nat.le_trans h1.1 h2.1) hHi2) h2.2.1
  set r3 := emitOr r2.2 hi.2 r2.1
  refine ⟨(emitAnd_extends _ _ _).trans ((emitAnd_extends _ _ _).trans (emitOr_extends _ _ _)),
          by omega, bitBelow_mono (Nat.le_trans h2.1 h3.1) h1.2.1, h3.2.1, h3.2.2,
          fun env hOk t => ?_⟩
  have hG := emitOr_val hOk t
  have hT := emitAnd_val (hOk.of_extends (emitOr_extends _ _ _)) t
  have hP := emitAnd_val (hOk.of_extends ((emitAnd_extends _ _ _).trans (emitOr_extends _ _ _))) t
  dsimp only [r1, r2, r3] at hG hT hP ⊢
  simp only [evalPG, pgComp, hP, hG, hT]

/-- Emit `evalPG pg x = g ∨ (p ∧ x)`. -/
def emitPGEval (s : GenState) (pg : Bit × Bit) (x : Bit) : Bit × GenState :=
  let tBit := emitAnd s pg.1 x
  emitOr tBit.2 pg.2 tBit.1

theorem emitPGEval_spec {loBound : Nat} (s : GenState) (pg : Bit × Bit) (x : Bit)
    (hf : GenFresh loBound s.nextId s.cells)
    (hp : bitBelow s.nextId pg.1 = true) (hg : bitBelow s.nextId pg.2 = true)
    (hx : bitBelow s.nextId x = true) :
    let res := emitPGEval s pg x
    GenExtends s res.2 ∧ s.nextId ≤ res.2.nextId ∧
    bitBelow res.2.nextId res.1 = true ∧
    GenFresh loBound res.2.nextId res.2.cells ∧
    ∀ env, GenOk env res.2 → ∀ t,
      evalBitAt (env t) res.1 = pgEval (evalPG (env t) pg) (evalBitAt (env t) x) := by
  dsimp only [emitPGEval]
  have h1 := emitAnd_fresh hf hp hx
  set r1 := emitAnd s pg.1 x
  have h2 := emitOr_fresh h1.2.2 (bitBelow_mono h1.1 hg) h1.2.1
  refine ⟨(emitAnd_extends _ _ _).trans (emitOr_extends _ _ _),
          by omega, h2.2.1, h2.2.2, fun env hOk t => ?_⟩
  have hO := emitOr_val hOk t
  have hA := emitAnd_val (hOk.of_extends (emitOr_extends _ _ _)) t
  dsimp only [r1] at hO hA ⊢
  simp only [pgEval, evalPG, hO, hA]

/-- Execute a DAG of `(hiIdx, loIdx)` combinations over an initial array of `(p, g)` entries,
    returning `(entries, ranges, finalState)`. Each entry `i` tracks its contiguous interval `(lo, hi)`. -/
def emitPGDagAux (s : GenState) (entries : Array (Bit × Bit)) (ranges : Array (Nat × Nat)) :
    List (Nat × Nat) → Array (Bit × Bit) × Array (Nat × Nat) × GenState
  | [] => (entries, ranges, s)
  | (hiIdx, loIdx) :: rest =>
    let hiPG := entries.getD hiIdx (.one, .zero)
    let loPG := entries.getD loIdx (.one, .zero)
    let hiR := ranges.getD hiIdx (0, 0)
    let loR := ranges.getD loIdx (0, 0)
    let res := emitPGComp s hiPG loPG
    emitPGDagAux res.2 (entries.push res.1) (ranges.push (loR.1, hiR.2)) rest

/-- Decidable check that every `(hiIdx, loIdx)` pair in `dagCombines` combines two existing
    adjacent intervals `[loR.1, loR.2]` and `[loR.2 + 1, hiR.2]`. -/
def checkPGDagAux (ranges : Array (Nat × Nat)) : List (Nat × Nat) → Bool
  | [] => true
  | (hiIdx, loIdx) :: rest =>
    if hiIdx < ranges.size && loIdx < ranges.size then
      let hiR := ranges.getD hiIdx (0, 0)
      let loR := ranges.getD loIdx (0, 0)
      if loR.1 ≤ loR.2 && hiR.1 ≤ hiR.2 && hiR.1 == loR.2 + 1 then
        checkPGDagAux (ranges.push (loR.1, hiR.2)) rest
      else false
    else false

private theorem getD_push_lt {α : Type _} (a : Array α) (v d : α) {i : Nat} (h : i < a.size) :
    (a.push v).getD i d = a.getD i d := by
  simp [Array.getD, h, show i < a.size + 1 by omega, Array.getElem_push_lt]

private theorem getD_push_eq {α : Type _} (a : Array α) (v d : α) :
    (a.push v).getD a.size d = v := by
  simp [Array.getD]

private theorem emitPGDagAux_spec {loBound : Nat} (leaves : List (Bit × Bit))
    (combines : List (Nat × Nat)) :
    ∀ (s : GenState) (entries : Array (Bit × Bit)) (ranges : Array (Nat × Nat)),
      entries.size = ranges.size →
      GenFresh loBound s.nextId s.cells →
      (∀ i < entries.size,
        bitBelow s.nextId (entries.getD i (.one, .zero)).1 = true ∧
        bitBelow s.nextId (entries.getD i (.one, .zero)).2 = true) →
      (∀ i < entries.size,
        let r := ranges.getD i (0, 0)
        r.1 ≤ r.2 ∧
        ∀ env, GenOk env s → ∀ t,
          evalPG (env t) (entries.getD i (.one, .zero)) = seqPG (env t) leaves r.1 (r.2 - r.1)) →
      checkPGDagAux ranges combines = true →
      let res := emitPGDagAux s entries ranges combines
      GenExtends s res.2.2 ∧ s.nextId ≤ res.2.2.nextId ∧
      res.1.size = res.2.1.size ∧
      GenFresh loBound res.2.2.nextId res.2.2.cells ∧
      (∀ i < res.1.size,
        bitBelow res.2.2.nextId (res.1.getD i (.one, .zero)).1 = true ∧
        bitBelow res.2.2.nextId (res.1.getD i (.one, .zero)).2 = true) ∧
      (∀ i < res.1.size,
        let r := res.2.1.getD i (0, 0)
        r.1 ≤ r.2 ∧
        ∀ env, GenOk env res.2.2 → ∀ t,
          evalPG (env t) (res.1.getD i (.one, .zero)) = seqPG (env t) leaves r.1 (r.2 - r.1)) := by
  induction combines with
  | nil =>
    intro s entries ranges hSz hf hBel hInv _
    refine ⟨GenExtends.refl s, Nat.le_refl _, hSz, hf, hBel, hInv⟩
  | cons pair rest ih =>
    rcases pair with ⟨hiIdx, loIdx⟩
    intro s entries ranges hSz hf hBel hInv hChk
    simp only [checkPGDagAux] at hChk
    split at hChk <;> try cases hChk
    next hBounds =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hBounds
      split at hChk <;> try cases hChk
      next hAdj =>
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hAdj
        have hHiLt : hiIdx < entries.size := by omega
        have hLoLt : loIdx < entries.size := by omega
        have hC := emitPGComp_spec s (entries.getD hiIdx (.one, .zero))
          (entries.getD loIdx (.one, .zero)) hf
          (hBel hiIdx hHiLt).1 (hBel hiIdx hHiLt).2
          (hBel loIdx hLoLt).1 (hBel loIdx hLoLt).2
        set cRes := emitPGComp s (entries.getD hiIdx (.one, .zero)) (entries.getD loIdx (.one, .zero))
        set loR := ranges.getD loIdx (0, 0)
        set hiR := ranges.getD hiIdx (0, 0)
        have hNewBel : ∀ i < (entries.push cRes.1).size,
            bitBelow cRes.2.nextId ((entries.push cRes.1).getD i (.one, .zero)).1 = true ∧
            bitBelow cRes.2.nextId ((entries.push cRes.1).getD i (.one, .zero)).2 = true := by
          intro i hi
          simp only [Array.size_push] at hi
          by_cases hlt : i < entries.size
          · rw [getD_push_lt _ _ _ hlt]
            refine ⟨bitBelow_mono hC.2.1 (hBel i hlt).1, bitBelow_mono hC.2.1 (hBel i hlt).2⟩
          · have hEq : i = entries.size := by omega
            subst hEq; rw [getD_push_eq]; refine ⟨hC.2.2.1, hC.2.2.2.1⟩
        have hNewInv : ∀ i < (entries.push cRes.1).size,
            let r := (ranges.push (loR.1, hiR.2)).getD i (0, 0)
            r.1 ≤ r.2 ∧
            ∀ env, GenOk env cRes.2 → ∀ t,
              evalPG (env t) ((entries.push cRes.1).getD i (.one, .zero)) =
                seqPG (env t) leaves r.1 (r.2 - r.1) := by
          intro i hi
          simp only [Array.size_push] at hi
          by_cases hlt : i < entries.size
          · have hltR : i < ranges.size := by omega
            rw [getD_push_lt _ _ _ hlt, getD_push_lt _ _ _ hltR]
            have hOld := hInv i hlt
            refine ⟨hOld.1, fun env hOk t => hOld.2 env (hOk.of_extends hC.1) t⟩
          · have hEq : i = entries.size := by omega
            subst hEq
            have hEqR : entries.size = ranges.size := hSz
            rw [getD_push_eq, hEqR, getD_push_eq]
            refine ⟨by omega, fun env hOk t => ?_⟩
            have hEvalC := hC.2.2.2.2.2 env hOk t
            have hEvalHi := (hInv hiIdx hHiLt).2 env (hOk.of_extends hC.1) t
            have hEvalLo := (hInv loIdx hLoLt).2 env (hOk.of_extends hC.1) t
            rw [hEvalC, hEvalHi, hEvalLo]
            have hSplit := seqPG_split (env t) leaves loR.1 (loR.2 - loR.1) (hiR.2 - hiR.1)
            have hSub1 : loR.1 + (loR.2 - loR.1) + 1 = hiR.1 := by omega
            have hSub2 : (loR.2 - loR.1) + 1 + (hiR.2 - hiR.1) = hiR.2 - loR.1 := by omega
            rw [hSub1, hSub2] at hSplit
            symm; apply hSplit
        have hRec := ih cRes.2 (entries.push cRes.1) (ranges.push (loR.1, hiR.2))
          (by simp [hSz]) hC.2.2.2.2.1 hNewBel hNewInv hChk
        dsimp only [emitPGDagAux]
        refine ⟨hC.1.trans hRec.1, Nat.le_trans hC.2.1 hRec.2.1,
                hRec.2.2.1, hRec.2.2.2.1, hRec.2.2.2.2.1, hRec.2.2.2.2.2⟩

/-! ## 4. Monotone Chain Specification, Validator, Rewriter & `≃_sync` Proof -/

inductive ChainStepKind where
  | not
  | andA
  | andB
  | orA
  | orB
  deriving Repr, DecidableEq, BEq, Inhabited

structure ChainStep where
  cellName : String
  kind     : ChainStepKind
  side     : Bit
  outNet   : Nat
  tapped   : Bool
  dagIdx   : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

structure ChainRewriteSpec where
  baseWire    : Bit
  steps       : List ChainStep
  dagCombines : List (Nat × Nat)
  deriving Repr, DecidableEq, BEq, Inhabited

def expectedStepCell (prev : Bit) (st : ChainStep) : Cell :=
  match st.kind with
  | .not  => mkNot1 st.cellName prev (.net st.outNet)
  | .andA => mkAnd1 st.cellName prev st.side (.net st.outNet)
  | .andB => mkAnd1 st.cellName st.side prev (.net st.outNet)
  | .orA  => mkOr1  st.cellName prev st.side (.net st.outNet)
  | .orB  => mkOr1  st.cellName st.side prev (.net st.outNet)

def expectedChainCells (prev : Bit) : List ChainStep → List Cell
  | [] => []
  | st :: rest => expectedStepCell prev st :: expectedChainCells (.net st.outNet) rest

/-- Boolean evaluation of one chain step given previous bit value `prevVal`. -/
def evalStepBool (env_t : Nat → Bool) (prevVal : Bool) (st : ChainStep) : Bool :=
  match st.kind with
  | .not  => !prevVal
  | .andA => prevVal && evalBitAt env_t st.side
  | .andB => evalBitAt env_t st.side && prevVal
  | .orA  => prevVal || evalBitAt env_t st.side
  | .orB  => evalBitAt env_t st.side || prevVal

theorem expectedStepCell_val {env : NetEnv} {prev : Bit} {st : ChainStep}
    (hcv : cellValid env (expectedStepCell prev st)) (t : Nat) :
    env t st.outNet = evalStepBool (env t) (evalBitAt (env t) prev) st := by
  cases hk : st.kind with
  | not =>
    simp only [expectedStepCell, hk] at hcv
    have h := valid_bit_not hcv rfl t
    simpa [evalBitAt, evalStepBool, hk] using h
  | andA =>
    simp only [expectedStepCell, hk] at hcv
    have h := valid_bit_and hcv rfl t
    simpa [evalBitAt, evalStepBool, hk] using h
  | andB =>
    simp only [expectedStepCell, hk] at hcv
    have h := valid_bit_and hcv rfl t
    simpa [evalBitAt, evalStepBool, hk] using h
  | orA =>
    simp only [expectedStepCell, hk] at hcv
    have h := valid_bit_or hcv rfl t
    simpa [evalBitAt, evalStepBool, hk] using h
  | orB =>
    simp only [expectedStepCell, hk] at hcv
    have h := valid_bit_or hcv rfl t
    simpa [evalBitAt, evalStepBool, hk] using h

theorem expectedStepCell_of_val {env : NetEnv} {prev : Bit} {st : ChainStep}
    (h : ∀ t, env t st.outNet = evalStepBool (env t) (evalBitAt (env t) prev) st) :
    cellValid env (expectedStepCell prev st) := by
  cases hk : st.kind with
  | not =>
    simp only [expectedStepCell, hk]
    apply mkBit1_cellValid_not (fun t => by simpa [evalBitAt, evalStepBool, hk] using h t)
  | andA =>
    simp only [expectedStepCell, hk]
    apply mkBit1_cellValid_and (fun t => by simpa [evalBitAt, evalStepBool, hk] using h t)
  | andB =>
    simp only [expectedStepCell, hk]
    apply mkBit1_cellValid_and (fun t => by simpa [evalBitAt, evalStepBool, hk] using h t)
  | orA =>
    simp only [expectedStepCell, hk]
    apply mkBit1_cellValid_or (fun t => by simpa [evalBitAt, evalStepBool, hk] using h t)
  | orB =>
    simp only [expectedStepCell, hk]
    apply mkBit1_cellValid_or (fun t => by simpa [evalBitAt, evalStepBool, hk] using h t)

/-- Convert chain steps into monotone `(p, g)` leaves via De Morgan polarity tracking,
    recording `(outNet, pgCountSoFar, pol, dagIdx)` for every tapped step! -/
def emitChainLeaves (s : GenState) (pol : Bool) (pgIdx : Nat) :
    List ChainStep → List (Bit × Bit) × List (Nat × Nat × Bool × Nat) × GenState
  | [] => ([], [], s)
  | st :: rest =>
    match st.kind with
    | .not =>
      let pol' := !pol
      let tail := emitChainLeaves s pol' pgIdx rest
      let taps := if st.tapped then (st.outNet, pgIdx, pol', st.dagIdx) :: tail.2.1 else tail.2.1
      (tail.1, taps, tail.2.2)
    | .andA | .andB =>
      let (pg, s1) :=
        if !pol then ((st.side, .zero), s)
        else
          let ns := emitNot s st.side
          ((.one, ns.1), ns.2)
      let tail := emitChainLeaves s1 pol (pgIdx + 1) rest
      let taps := if st.tapped then (st.outNet, pgIdx + 1, pol, st.dagIdx) :: tail.2.1 else tail.2.1
      (pg :: tail.1, taps, tail.2.2)
    | .orA | .orB =>
      let (pg, s1) :=
        if !pol then ((.one, st.side), s)
        else
          let ns := emitNot s st.side
          ((ns.1, .zero), ns.2)
      let tail := emitChainLeaves s1 pol (pgIdx + 1) rest
      let taps := if st.tapped then (st.outNet, pgIdx + 1, pol, st.dagIdx) :: tail.2.1 else tail.2.1
      (pg :: tail.1, taps, tail.2.2)

/-- Purely Boolean De Morgan recurrence matching `emitChainLeaves`:
    given starting value `curVal` and current parity `pol`, stepping through `steps` produces
    the exact same `(curVal ^^ pol)` as applying `seqPG` to `(curVal ^^ pol)`! -/
private def evalChainTaps (st : Nat → Bool) (curVal : Bool) (pol : Bool) (pgIdx : Nat) :
    List ChainStep → List (Nat × Bool)
  | [] => []
  | step :: rest =>
    let nxtVal := evalStepBool st curVal step
    let pol' := if step.kind == .not then !pol else pol
    let pgIdx' := if step.kind == .not then pgIdx else pgIdx + 1
    let tl := evalChainTaps st nxtVal pol' pgIdx' rest
    if step.tapped then (step.outNet, nxtVal) :: tl else tl

/-- Evaluate `pg` prefix `[0 .. k-1]` applied to `x` (`k = 0` means identity `x`). -/
def evalPrefixVal (st : Nat → Bool) (leaves : List (Bit × Bit)) (x : Bool) : Nat → Bool
  | 0     => x
  | k + 1 => pgEval (seqPG st leaves 0 k) x

private theorem emitChainLeaves_extends (steps : List ChainStep) :
    ∀ (s : GenState) (pol : Bool) (pgIdx : Nat),
      GenExtends s (emitChainLeaves s pol pgIdx steps).2.2 := by
  induction steps with
  | nil => intro s _ _; apply GenExtends.refl s
  | cons st rest ih =>
    intro s pol pgIdx
    cases hk : st.kind with
    | not =>
      simp only [emitChainLeaves, hk]
      apply ih s (!pol) pgIdx
    | andA | andB | orA | orB =>
      cases pol with
      | false =>
        simp only [emitChainLeaves, hk, Bool.not_false, ↓reduceIte]
        apply ih s false (pgIdx + 1)
      | true =>
        simp only [emitChainLeaves, hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        apply (emitNot_extends s st.side).trans (ih _ true (pgIdx + 1))

private theorem emitChainLeaves_fresh {loBound : Nat} (steps : List ChainStep) :
    ∀ (s : GenState) (pol : Bool) (pgIdx : Nat),
      GenFresh loBound s.nextId s.cells →
      (∀ st ∈ steps, st.kind ≠ .not → bitBelow s.nextId st.side = true) →
      let res := emitChainLeaves s pol pgIdx steps
      GenExtends s res.2.2 ∧ s.nextId ≤ res.2.2.nextId ∧
      GenFresh loBound res.2.2.nextId res.2.2.cells ∧
      ∀ pg ∈ res.1, bitBelow res.2.2.nextId pg.1 = true ∧ bitBelow res.2.2.nextId pg.2 = true := by
  induction steps with
  | nil =>
    intro s pol pgIdx hf _
    refine ⟨GenExtends.refl s, Nat.le_refl _, hf, fun _ h => by simp [emitChainLeaves] at h⟩
  | cons st rest ih =>
    intro s pol pgIdx hf hSides
    have hRestSides : ∀ s' ∈ rest, s'.kind ≠ .not → bitBelow s.nextId s'.side = true :=
      fun s' hm hk => hSides s' (by simp [hm]) hk
    cases hk : st.kind with
    | not =>
      simp only [emitChainLeaves, hk]
      apply ih s (!pol) pgIdx hf hRestSides
    | andA | andB =>
      have hSide : bitBelow s.nextId st.side = true := hSides st (by simp) (by simp [hk])
      simp only [emitChainLeaves, hk]
      cases pol with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hRec := ih s false (pgIdx + 1) hf hRestSides
        refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, fun pg hpg => ?_⟩
        simp only [List.mem_cons] at hpg
        cases hpg with
        | inl hEq => subst hEq; refine ⟨bitBelow_mono hRec.2.1 hSide, rfl⟩
        | inr hMem => apply hRec.2.2.2 pg hMem
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hN := emitNot_fresh hf hSide
        set ns := emitNot s st.side
        have hRec := ih ns.2 true (pgIdx + 1) hN.2.2
          (fun s' hm hk' => bitBelow_mono hN.1 (hRestSides s' hm hk'))
        refine ⟨(emitNot_extends s st.side).trans hRec.1, Nat.le_trans hN.1 hRec.2.1,
                hRec.2.2.1, fun pg hpg => ?_⟩
        simp only [List.mem_cons] at hpg
        cases hpg with
        | inl hEq => subst hEq; refine ⟨rfl, bitBelow_mono hRec.2.1 hN.2.1⟩
        | inr hMem => apply hRec.2.2.2 pg hMem
    | orA | orB =>
      have hSide : bitBelow s.nextId st.side = true := hSides st (by simp) (by simp [hk])
      simp only [emitChainLeaves, hk]
      cases pol with
      | false =>
        simp only [Bool.not_false, ↓reduceIte]
        have hRec := ih s false (pgIdx + 1) hf hRestSides
        refine ⟨hRec.1, hRec.2.1, hRec.2.2.1, fun pg hpg => ?_⟩
        simp only [List.mem_cons] at hpg
        cases hpg with
        | inl hEq => subst hEq; refine ⟨rfl, bitBelow_mono hRec.2.1 hSide⟩
        | inr hMem => apply hRec.2.2.2 pg hMem
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hN := emitNot_fresh hf hSide
        set ns := emitNot s st.side
        have hRec := ih ns.2 true (pgIdx + 1) hN.2.2
          (fun s' hm hk' => bitBelow_mono hN.1 (hRestSides s' hm hk'))
        refine ⟨(emitNot_extends s st.side).trans hRec.1, Nat.le_trans hN.1 hRec.2.1,
                hRec.2.2.1, fun pg hpg => ?_⟩
        simp only [List.mem_cons] at hpg
        cases hpg with
        | inl hEq => subst hEq; refine ⟨bitBelow_mono hRec.2.1 hN.2.1, rfl⟩
        | inr hMem => apply hRec.2.2.2 pg hMem

/-- Helper: `seqPG` on `pg :: rest` starting at `0` for `k + 1` steps splits off `pg` at index 0. -/
private theorem seqPG_cons_succ (st : Nat → Bool) (pg : Bit × Bit) (rest : List (Bit × Bit)) (k : Nat) :
    seqPG st (pg :: rest) 0 (k + 1) = pgComp (seqPG st rest 0 k) (evalPG st pg) := by
  have h := seqPG_split st (pg :: rest) 0 0 k
  simp only [Nat.zero_add, seqPG, List.getD, List.getElem?_cons_zero, Option.getD_some] at h
  have hShift : ∀ n, seqPG st (pg :: rest) 1 n = seqPG st rest 0 n := by
    intro n
    induction n with
    | zero => simp [seqPG, List.getD]
    | succ n ihn =>
      simp only [seqPG, ihn, Nat.zero_add]
      have hIdx : (1 + n + 1) = (n + 1) + 1 := by omega
      rw [hIdx]; simp [List.getD]
  rw [hShift k] at h
  rw [show k + 1 = 1 + k by omega]
  apply h

/-- **Core De Morgan Monotonicity Soundness Lemma:**
    Starting from any prefix `pfx` and current state `curVal` with `curVal ^^ pol = evalPrefixVal st pfx baseVal pfx.length`,
    every tapped step emitted by `emitChainLeaves` satisfies:
    `evalBitAt st (.net outNet) = evalPrefixVal st (pfx ++ leaves) baseVal tapPgIdx ^^ tapPol`! -/
private theorem emitChainLeaves_sound (steps : List ChainStep) :
    ∀ (s : GenState) (pol : Bool) (pfx : List (Bit × Bit)) (baseVal curVal : Bool)
      (env : NetEnv) (t : Nat),
      let res := emitChainLeaves s pol pfx.length steps
      GenOk env res.2.2 →
      (curVal ^^ pol) = evalPrefixVal (env t) pfx baseVal pfx.length →
      ∀ (prevBit : Bit),
        evalBitAt (env t) prevBit = curVal →
        (∀ c ∈ expectedChainCells prevBit steps, cellValid env c) →
        ∀ (tap : Nat × Nat × Bool × Nat), tap ∈ res.2.1 →
          env t tap.1 =
            (evalPrefixVal (env t) (pfx ++ res.1) baseVal tap.2.1 ^^ tap.2.2.1) := by
  induction steps with
  | nil =>
    intro _ _ _ _ _ _ _
    dsimp only
    intro _ _ _ _ _ _ hmem
    simp [emitChainLeaves] at hmem
  | cons st rest ih =>
    intro s pol pfx baseVal curVal env t
    dsimp only
    intro hOk hCur prevBit hPrev hChain tap hTap
    have hCell0 : cellValid env (expectedStepCell prevBit st) := hChain _ (by simp [expectedChainCells])
    have hRestCells : ∀ c ∈ expectedChainCells (.net st.outNet) rest, cellValid env c :=
      fun c hc => hChain c (by simp [expectedChainCells, hc])
    have hVal0 : env t st.outNet = evalStepBool (env t) curVal st := by
      rw [← hPrev]; apply expectedStepCell_val hCell0 t
    -- Helper lemma: appending to pfx preserves evalPrefixVal for indices ≤ pfx.length
    have hPrefixStable : ∀ (extra : List (Bit × Bit)) (k : Nat), k ≤ pfx.length →
        evalPrefixVal (env t) (pfx ++ extra) baseVal k = evalPrefixVal (env t) pfx baseVal k := by
      intro extra k hk
      cases k with
      | zero => rfl
      | succ k' =>
        simp only [evalPrefixVal]
        congr 1
        have hSeq : ∀ m, m < pfx.length → seqPG (env t) (pfx ++ extra) 0 m = seqPG (env t) pfx 0 m := by
          intro m hm
          induction m with
          | zero =>
            simp only [seqPG, List.getD, List.getElem?_append_left hm]
          | succ m ihm =>
            simp only [seqPG, Nat.zero_add, ihm (by omega), List.getD, List.getElem?_append_left hm]
        apply hSeq k' (by omega)
    cases hk : st.kind with
    | not =>
      simp only [emitChainLeaves, hk] at hOk hTap ⊢
      have hNxt : (env t st.outNet ^^ !pol) = evalPrefixVal (env t) pfx baseVal pfx.length := by
        rw [hVal0, evalStepBool, hk]; cases curVal <;> cases pol <;> simp at hCur ⊢ <;> apply hCur
      have hRec := ih s (!pol) pfx baseVal (env t st.outNet) env t hOk hNxt (.net st.outNet) rfl hRestCells
      by_cases hT : st.tapped = true
      · simp only [hT, ↓reduceIte, List.mem_cons] at hTap
        cases hTap with
        | inl hEq =>
          subst hEq
          rw [hPrefixStable _ pfx.length (Nat.le_refl _), ← hNxt]
          cases env t st.outNet <;> cases pol <;> rfl
        | inr hMem => apply hRec tap hMem
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hTap
        apply hRec tap hTap
    | andA | andB | orA | orB =>
      -- Unified treatment for all 4 binary gate kinds!
      -- Define the single new (p, g) leaf and state s1
      have hStepPG :
          let (pg, s1) : (Bit × Bit) × GenState :=
            match st.kind with
            | .andA | .andB =>
              if !pol then ((st.side, .zero), s) else let ns := emitNot s st.side; ((.one, ns.1), ns.2)
            | .orA | .orB =>
              if !pol then ((.one, st.side), s) else let ns := emitNot s st.side; ((ns.1, .zero), ns.2)
            | .not => ((.one, .zero), s)
          GenExtends s s1 ∧
          (GenOk env s1 →
            (env t st.outNet ^^ pol) = pgEval (evalPG (env t) pg) (curVal ^^ pol)) := by
        cases pol with
        | false =>
          simp only [hk, Bool.not_false, ↓reduceIte]
          refine ⟨GenExtends.refl s, fun _ => ?_⟩
          rw [hVal0]; simp only [evalStepBool, hk, pgEval, evalPG]
          have h0 : evalBitAt (env t) Bit.zero = false := rfl
          have h1 : evalBitAt (env t) Bit.one = true := rfl
          simp only [h0, h1]
          cases curVal <;> cases evalBitAt (env t) st.side <;> rfl
        | true =>
          simp only [hk, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          refine ⟨emitNot_extends s st.side, fun hOk1 => ?_⟩
          have hN := emitNot_val hOk1 t
          rw [hVal0]; simp only [evalStepBool, hk, pgEval, evalPG]
          rw [hN]
          have h0 : evalBitAt (env t) Bit.zero = false := rfl
          have h1 : evalBitAt (env t) Bit.one = true := rfl
          simp only [h0, h1]
          cases curVal <;> cases evalBitAt (env t) st.side <;> rfl
      -- Now match emitChainLeaves on hk
      set pg_s1 : (Bit × Bit) × GenState :=
        match st.kind with
        | .andA | .andB =>
          if !pol then ((st.side, .zero), s) else let ns := emitNot s st.side; ((.one, ns.1), ns.2)
        | .orA | .orB =>
          if !pol then ((.one, st.side), s) else let ns := emitNot s st.side; ((ns.1, .zero), ns.2)
        | .not => ((.one, .zero), s)
      have hResEq : emitChainLeaves s pol pfx.length (st :: rest) =
          let tail := emitChainLeaves pg_s1.2 pol (pfx.length + 1) rest
          let taps := if st.tapped then (st.outNet, pfx.length + 1, pol, st.dagIdx) :: tail.2.1 else tail.2.1
          (pg_s1.1 :: tail.1, taps, tail.2.2) := by
        cases pol <;> simp [emitChainLeaves, pg_s1, hk]
      rw [hResEq] at hOk hTap ⊢
      set tail := emitChainLeaves pg_s1.2 pol (pfx.length + 1) rest
      have hRecExt : GenExtends pg_s1.2 tail.2.2 := emitChainLeaves_extends rest pg_s1.2 pol (pfx.length + 1)
      have hOk1 : GenOk env pg_s1.2 := hOk.of_extends hRecExt
      have hEvalOne := hStepPG.2 hOk1
      have hPfxAppend : evalPrefixVal (env t) (pfx ++ [pg_s1.1]) baseVal (pfx.length + 1) =
          pgEval (evalPG (env t) pg_s1.1) (evalPrefixVal (env t) pfx baseVal pfx.length) := by
        cases hLen : pfx.length with
        | zero =>
          cases pfx with
          | nil => simp [evalPrefixVal, seqPG, List.getD]
          | cons _ _ => simp at hLen
        | succ k =>
          simp only [evalPrefixVal, seqPG, Nat.zero_add]
          have hLast : (pfx ++ [pg_s1.1]).getD (k + 1) (.one, .zero) = pg_s1.1 := by
            simp [List.getD, List.getElem?_append_right (by omega : pfx.length ≤ k + 1), hLen]
          have hPrevSeq : seqPG (env t) (pfx ++ [pg_s1.1]) 0 k = seqPG (env t) pfx 0 k := by
            have hS : ∀ m, m < pfx.length → seqPG (env t) (pfx ++ [pg_s1.1]) 0 m = seqPG (env t) pfx 0 m := by
              intro m hm
              induction m with
              | zero => simp only [seqPG, List.getD, List.getElem?_append_left hm]
              | succ m ihm => simp only [seqPG, Nat.zero_add, ihm (by omega), List.getD, List.getElem?_append_left hm]
            apply hS k (by omega)
          rw [hLast, hPrevSeq, pgEval_comp]
      have hNxt : (env t st.outNet ^^ pol) =
          evalPrefixVal (env t) (pfx ++ [pg_s1.1]) baseVal (pfx ++ [pg_s1.1]).length := by
        simp only [List.length_append, List.length_singleton]
        rw [hPfxAppend, ← hCur, hEvalOne]
      have hRec := ih pg_s1.2 pol (pfx ++ [pg_s1.1]) baseVal (env t st.outNet) env t
        (by simpa [List.length_append, List.length_singleton] using hOk)
        hNxt (.net st.outNet) rfl hRestCells
      have hAssoc : pfx ++ (pg_s1.1 :: tail.1) = (pfx ++ [pg_s1.1]) ++ tail.1 := by simp
      rw [hAssoc]
      by_cases hT : st.tapped = true
      · simp only [hT, ↓reduceIte, List.mem_cons] at hTap
        cases hTap with
        | inl hEq =>
          subst hEq
          have hStab : evalPrefixVal (env t) ((pfx ++ [pg_s1.1]) ++ tail.1) baseVal (pfx.length + 1) =
              evalPrefixVal (env t) (pfx ++ [pg_s1.1]) baseVal (pfx.length + 1) := by
            have hS : ∀ m, m < (pfx ++ [pg_s1.1]).length →
                seqPG (env t) ((pfx ++ [pg_s1.1]) ++ tail.1) 0 m = seqPG (env t) (pfx ++ [pg_s1.1]) 0 m := by
              intro m hm
              induction m with
              | zero => simp only [seqPG, List.getD, List.getElem?_append_left hm]
              | succ m ihm => simp only [seqPG, Nat.zero_add, ihm (by omega), List.getD, List.getElem?_append_left hm]
            simp only [evalPrefixVal]
            rw [hS pfx.length (by simp)]
          rw [hStab]
          have hNxt' : (env t st.outNet ^^ pol) = evalPrefixVal (env t) (pfx ++ [pg_s1.1]) baseVal (pfx.length + 1) := by
            simpa [List.length_append, List.length_singleton] using hNxt
          rw [← hNxt']
          cases env t st.outNet <;> cases pol <;> rfl
        | inr hMem =>
          have hT' := hRec tap (by simpa [List.length_append, List.length_singleton] using hMem)
          simpa [List.length_append, List.length_singleton] using hT'
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hTap
        have hT' := hRec tap (by simpa [List.length_append, List.length_singleton] using hTap)
        simpa [List.length_append, List.length_singleton] using hT'

/-- Emit tap driver cells driving each tapped original `outNet` from its DAG entry evaluated on `baseWire`. -/
def emitTapDrivers (s : GenState) (baseWire : Bit) (entries : Array (Bit × Bit)) (tag idx : Nat) :
    List (Nat × Nat × Bool × Nat) → List Cell × GenState
  | [] => ([], s)
  | (outNet, pgCount, pol, dagIdx) :: rest =>
    let (valBit, s1) :=
      if pgCount == 0 then (baseWire, s)
      else emitPGEval s (entries.getD dagIdx (.one, .zero)) baseWire
    let drvCell :=
      if pol then mkNot1 s!"$pdrv_{tag}_{idx}" valBit (.net outNet)
      else mkOr1 s!"$pdrv_{tag}_{idx}" valBit .zero (.net outNet)
    let tail := emitTapDrivers s1 baseWire entries tag (idx + 1) rest
    (drvCell :: tail.1, tail.2)

private theorem emitTapDrivers_extends (baseWire : Bit) (entries : Array (Bit × Bit))
    (taps : List (Nat × Nat × Bool × Nat)) :
    ∀ (s : GenState) (tag idx : Nat),
      GenExtends s (emitTapDrivers s baseWire entries tag idx taps).2 := by
  induction taps with
  | nil => intro s _ _; apply GenExtends.refl s
  | cons tp rs ihr =>
    rcases tp with ⟨o', p', pl', d'⟩
    intro s tag idx
    dsimp only [emitTapDrivers]
    by_cases hz' : p' = 0
    · subst hz'; simp only [beq_self_eq_true, ↓reduceIte]; apply ihr s tag (idx + 1)
    · have hne' : (p' == 0) = false := by simp [hz']
      simp only [hne', Bool.false_eq_true, ↓reduceIte]
      have hExt1 : GenExtends s (emitPGEval s (entries.getD d' (.one, .zero)) baseWire).2 :=
        (emitAnd_extends _ _ _).trans (emitOr_extends _ _ _)
      apply hExt1.trans (ihr _ tag (idx + 1))

private theorem emitTapDrivers_fresh {loBound : Nat} (baseWire : Bit) (entries : Array (Bit × Bit))
    (taps : List (Nat × Nat × Bool × Nat)) :
    ∀ (s : GenState) (tag idx : Nat),
      GenFresh loBound s.nextId s.cells →
      bitBelow s.nextId baseWire = true →
      (∀ i < entries.size,
        bitBelow s.nextId (entries.getD i (.one, .zero)).1 = true ∧
        bitBelow s.nextId (entries.getD i (.one, .zero)).2 = true) →
      (∀ tap ∈ taps, tap.2.1 = 0 ∨ tap.2.2.2 < entries.size) →
      let res := emitTapDrivers s baseWire entries tag idx taps
      GenExtends s res.2 ∧ s.nextId ≤ res.2.nextId ∧
      GenFresh loBound res.2.nextId res.2.cells := by
  induction taps with
  | nil =>
    intro s _ _ hf _ _ _
    refine ⟨GenExtends.refl s, Nat.le_refl _, hf⟩
  | cons tap rest ih =>
    rcases tap with ⟨outNet, pgCount, pol, dagIdx⟩
    intro s tag idx hf hBase hEnt hTaps
    dsimp only [emitTapDrivers]
    have hTap0 := hTaps (outNet, pgCount, pol, dagIdx) (by simp)
    have hRestTaps : ∀ tp ∈ rest, tp.2.1 = 0 ∨ tp.2.2.2 < entries.size :=
      fun tp hm => hTaps tp (by simp [hm])
    by_cases hz : pgCount = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte]
      apply ih s tag (idx + 1) hf hBase hEnt hRestTaps
    · have hne : (pgCount == 0) = false := by simp [hz]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have hDagLt : dagIdx < entries.size := by
        cases hTap0 with
        | inl h0 => contradiction
        | inr hlt => apply hlt
      have hE := emitPGEval_spec s (entries.getD dagIdx (.one, .zero)) baseWire
        hf (hEnt dagIdx hDagLt).1 (hEnt dagIdx hDagLt).2 hBase
      set eRes := emitPGEval s (entries.getD dagIdx (.one, .zero)) baseWire
      have hRec := ih eRes.2 tag (idx + 1) hE.2.2.2.1 (bitBelow_mono hE.2.1 hBase)
        (fun i hi => ⟨bitBelow_mono hE.2.1 (hEnt i hi).1, bitBelow_mono hE.2.1 (hEnt i hi).2⟩)
        hRestTaps
      refine ⟨hE.1.trans hRec.1, Nat.le_trans hE.2.1 hRec.2.1, hRec.2.2⟩

private theorem emitTapDrivers_forward_valid (baseWire : Bit) (leaves : List (Bit × Bit))
    (entries : Array (Bit × Bit)) (ranges : Array (Nat × Nat))
    (taps : List (Nat × Nat × Bool × Nat)) :
    ∀ (s : GenState) (tag idx : Nat) (env : NetEnv),
      let res := emitTapDrivers s baseWire entries tag idx taps
      GenOk env res.2 →
      (∀ i < entries.size,
        let r := ranges.getD i (0, 0)
        r.1 ≤ r.2 ∧
        ∀ t, evalPG (env t) (entries.getD i (.one, .zero)) = seqPG (env t) leaves r.1 (r.2 - r.1)) →
      (∀ tap ∈ taps,
        (tap.2.1 = 0 ∨ (tap.2.2.2 < entries.size ∧ ranges.getD tap.2.2.2 (0, 0) = (0, tap.2.1 - 1))) ∧
        ∀ t, env t tap.1 = (evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) tap.2.1 ^^ tap.2.2.1)) →
      ∀ c ∈ res.1, cellValid env c := by
  induction taps with
  | nil => intro _ _ _ _; dsimp only; intro _ _ _ _ hc; simp [emitTapDrivers] at hc
  | cons tap rest ih =>
    rcases tap with ⟨outNet, pgCount, pol, dagIdx⟩
    intro s tag idx env; dsimp only; intro hOk hEnt hTaps c hc
    dsimp only [emitTapDrivers] at hOk hc
    have ⟨hTap0R, hTap0Val⟩ := hTaps (outNet, pgCount, pol, dagIdx) (by simp)
    have hRestTaps : ∀ tp ∈ rest,
        (tp.2.1 = 0 ∨ (tp.2.2.2 < entries.size ∧ ranges.getD tp.2.2.2 (0, 0) = (0, tp.2.1 - 1))) ∧
        ∀ t, env t tp.1 = (evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) tp.2.1 ^^ tp.2.2.1) :=
      fun tp hm => hTaps tp (by simp [hm])
    by_cases hz : pgCount = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte, List.mem_cons] at hOk hc
      cases hc with
      | inl hEq =>
        subst hEq
        cases pol with
        | true =>
          simp only [↓reduceIte]
          apply mkBit1_cellValid_not
          intro t
          have hv := hTap0Val t
          simp only [evalPrefixVal, evalBitAt] at hv ⊢
          cases evalBitAt (env t) baseWire <;> simp at hv ⊢ <;> apply hv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply mkBit1_cellValid_or
          intro t
          have hv := hTap0Val t
          simp only [evalPrefixVal, evalBitAt, Bool.or_false] at hv ⊢
          simpa using hv
      | inr hMem => apply ih s tag (idx + 1) env hOk hEnt hRestTaps c hMem
    · have hne : (pgCount == 0) = false := by simp [hz]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hOk hc
      set eRes := emitPGEval s (entries.getD dagIdx (.one, .zero)) baseWire
      cases hc with
      | inl hEq =>
        subst hEq
        have ⟨hDagLt, hRng⟩ : dagIdx < entries.size ∧ ranges.getD dagIdx (0, 0) = (0, pgCount - 1) := by
          cases hTap0R with
          | inl h0 => contradiction
          | inr h => apply h
        have hRecExt : GenExtends eRes.2 (emitTapDrivers eRes.2 baseWire entries tag (idx + 1) rest).2 :=
          emitTapDrivers_extends baseWire entries rest eRes.2 tag (idx + 1)
        have hOkE : GenOk env eRes.2 := hOk.of_extends hRecExt
        have hEvalVal : ∀ t, evalBitAt (env t) eRes.1 =
            evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) pgCount := by
          intro t
          have hO := emitOr_val hOkE t
          have hA := emitAnd_val (hOkE.of_extends (emitOr_extends _ _ _)) t
          have hPG := (hEnt dagIdx hDagLt).2 t
          rw [hRng] at hPG
          simp only [Nat.sub_zero] at hPG
          cases hpg : pgCount with
          | zero => contradiction
          | succ k =>
            simp only [hpg, Nat.add_sub_cancel] at hPG
            simp only [eRes, emitPGEval, evalPrefixVal, pgEval, hO, hA]
            have hPG1 : evalBitAt (env t) (entries.getD dagIdx (.one, .zero)).1 = (seqPG (env t) leaves 0 k).1 := by
              have := congrArg Prod.fst hPG; simpa [evalPG] using this
            have hPG2 : evalBitAt (env t) (entries.getD dagIdx (.one, .zero)).2 = (seqPG (env t) leaves 0 k).2 := by
              have := congrArg Prod.snd hPG; simpa [evalPG] using this
            rw [hPG1, hPG2]
        cases pol with
        | true =>
          simp only [↓reduceIte]
          apply mkBit1_cellValid_not
          intro t
          have hv := hTap0Val t
          rw [hEvalVal t]
          simp only [evalBitAt] at hv ⊢
          cases evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) pgCount <;> simp at hv ⊢ <;> apply hv
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          apply mkBit1_cellValid_or
          intro t
          have hv := hTap0Val t
          rw [hEvalVal t]
          simp only [evalBitAt, Bool.or_false] at hv ⊢
          simpa using hv
      | inr hMem => apply ih eRes.2 tag (idx + 1) env hOk hEnt hRestTaps c hMem

private theorem emitTapDrivers_backward_val (baseWire : Bit) (leaves : List (Bit × Bit))
    (entries : Array (Bit × Bit)) (ranges : Array (Nat × Nat))
    (taps : List (Nat × Nat × Bool × Nat)) :
    ∀ (s : GenState) (tag idx : Nat) (env : NetEnv),
      let res := emitTapDrivers s baseWire entries tag idx taps
      GenOk env res.2 →
      (∀ c ∈ res.1, cellValid env c) →
      (∀ i < entries.size,
        let r := ranges.getD i (0, 0)
        r.1 ≤ r.2 ∧
        ∀ t, evalPG (env t) (entries.getD i (.one, .zero)) = seqPG (env t) leaves r.1 (r.2 - r.1)) →
      (∀ tap ∈ taps,
        tap.2.1 = 0 ∨ (tap.2.2.2 < entries.size ∧ ranges.getD tap.2.2.2 (0, 0) = (0, tap.2.1 - 1))) →
      ∀ tap ∈ taps, ∀ t,
        env t tap.1 = (evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) tap.2.1 ^^ tap.2.2.1) := by
  induction taps with
  | nil => intro _ _ _ _; dsimp only; intro _ _ _ _ _ hm; simp at hm
  | cons tap rest ih =>
    rcases tap with ⟨outNet, pgCount, pol, dagIdx⟩
    intro s tag idx env; dsimp only; intro hOk hDrv hEnt hTaps tp htp t
    dsimp only [emitTapDrivers] at hOk hDrv
    have hTap0R := hTaps (outNet, pgCount, pol, dagIdx) (by simp)
    have hRestTaps : ∀ t' ∈ rest,
        t'.2.1 = 0 ∨ (t'.2.2.2 < entries.size ∧ ranges.getD t'.2.2.2 (0, 0) = (0, t'.2.1 - 1)) :=
      fun t' hm => hTaps t' (by simp [hm])
    simp only [List.mem_cons] at htp
    by_cases hz : pgCount = 0
    · subst hz
      simp only [beq_self_eq_true, ↓reduceIte] at hOk hDrv
      cases htp with
      | inl hEq =>
        subst hEq
        have hc0 := hDrv _ List.mem_cons_self
        cases pol with
        | true =>
          simp only [↓reduceIte] at hc0
          have h := valid_bit_not hc0 rfl t
          simp only [evalBitAt, evalPrefixVal] at h ⊢
          cases evalBitAt (env t) baseWire <;> simp at h ⊢ <;> apply h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hc0
          have h := valid_bit_or hc0 rfl t
          simp only [evalBitAt, evalPrefixVal, Bool.or_false] at h ⊢
          simpa using h
      | inr hMem =>
        apply ih s tag (idx + 1) env hOk (fun c hc => hDrv c (by simp [hc])) hEnt hRestTaps tp hMem t
    · have hne : (pgCount == 0) = false := by simp [hz]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at hOk hDrv
      set eRes := emitPGEval s (entries.getD dagIdx (.one, .zero)) baseWire
      cases htp with
      | inl hEq =>
        subst hEq
        have hc0 := hDrv _ List.mem_cons_self
        have ⟨hDagLt, hRng⟩ : dagIdx < entries.size ∧ ranges.getD dagIdx (0, 0) = (0, pgCount - 1) := by
          cases hTap0R with
          | inl h0 => contradiction
          | inr h => apply h
        have hRecExt : GenExtends eRes.2 (emitTapDrivers eRes.2 baseWire entries tag (idx + 1) rest).2 :=
          emitTapDrivers_extends baseWire entries rest eRes.2 tag (idx + 1)
        have hOkE : GenOk env eRes.2 := hOk.of_extends hRecExt
        have hEvalVal : evalBitAt (env t) eRes.1 =
            evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) pgCount := by
          have hO := emitOr_val hOkE t
          have hA := emitAnd_val (hOkE.of_extends (emitOr_extends _ _ _)) t
          have hPG := (hEnt dagIdx hDagLt).2 t
          rw [hRng] at hPG
          simp only [Nat.sub_zero] at hPG
          cases hpg : pgCount with
          | zero => contradiction
          | succ k =>
            simp only [hpg, Nat.add_sub_cancel] at hPG
            simp only [eRes, emitPGEval, evalPrefixVal, pgEval, hO, hA]
            have hPG1 : evalBitAt (env t) (entries.getD dagIdx (.one, .zero)).1 = (seqPG (env t) leaves 0 k).1 := by
              have := congrArg Prod.fst hPG; simpa [evalPG] using this
            have hPG2 : evalBitAt (env t) (entries.getD dagIdx (.one, .zero)).2 = (seqPG (env t) leaves 0 k).2 := by
              have := congrArg Prod.snd hPG; simpa [evalPG] using this
            rw [hPG1, hPG2]
        cases pol with
        | true =>
          simp only [↓reduceIte] at hc0
          have h := valid_bit_not hc0 rfl t
          rw [hEvalVal] at h
          simp only [evalBitAt] at h ⊢
          cases evalPrefixVal (env t) leaves (evalBitAt (env t) baseWire) pgCount <;> simp at h ⊢ <;> apply h
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hc0
          have h := valid_bit_or hc0 rfl t
          rw [hEvalVal] at h
          simp only [evalBitAt, Bool.or_false] at h ⊢
          simpa using h
      | inr hMem =>
        apply ih eRes.2 tag (idx + 1) env hOk (fun c hc => hDrv c (by simp [hc])) hEnt hRestTaps tp hMem t

/-! ### Backward Witness: Evaluating Untapped Chain Steps Sequentially -/

def evalUntappedSteps (st : Nat → Bool) (prev : Bit) : List ChainStep → (Nat → Bool)
  | [] => st
  | step :: rest =>
    let st1 :=
      if step.tapped then st
      else fun n => if n = step.outNet then evalStepBool st (evalBitAt st prev) step else st n
    evalUntappedSteps st1 (.net step.outNet) rest

def bitNotIn (nets : List Nat) : Bit → Bool
  | .net id => !nets.contains id
  | _       => true

def listNodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && listNodupBool xs

private theorem contains_eq_true_iff {α : Type _} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = true ↔ a ∈ l := List.contains_iff_mem

private theorem contains_eq_false_iff {α : Type _} [BEq α] [LawfulBEq α] {l : List α} {a : α} :
    l.contains a = false ↔ a ∉ l := by
  rw [← Bool.not_eq_true, List.contains_iff_mem]

theorem listNodupBool_sound {l : List Nat} (h : listNodupBool l = true) : l.Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [listNodupBool, Bool.and_eq_true, Bool.not_eq_true', contains_eq_false_iff] at h
    apply List.nodup_cons.mpr ⟨h.1, ih h.2⟩

def untappedNets (steps : List ChainStep) : List Nat :=
  (steps.filter (fun st => !st.tapped)).map (·.outNet)

theorem evalUntappedSteps_preserves_not_mem (st : Nat → Bool) (prev : Bit) (steps : List ChainStep)
    {n : Nat} (hn : n ∉ untappedNets steps) :
    evalUntappedSteps st prev steps n = st n := by
  induction steps generalizing st prev with
  | nil => rfl
  | cons step rest ih =>
    simp only [evalUntappedSteps]
    have hRest : n ∉ untappedNets rest := by
      intro hm; apply hn
      dsimp only [untappedNets] at hm ⊢
      simp only [List.filter_cons]
      cases ht : step.tapped <;> simp [hm]
    rw [ih _ (.net step.outNet) hRest]
    cases ht : step.tapped with
    | true => rfl
    | false =>
      have hne : n ≠ step.outNet := by
        intro hEq; subst hEq; apply hn
        simp [untappedNets, ht]
      simp [hne]

theorem evalBitAt_congr_not_mem {st₁ st₂ : Nat → Bool} {nets : List Nat} {b : Bit}
    (hge2 : ∀ k ∈ nets, 2 ≤ k) (hb : bitNotIn nets b = true)
    (h : ∀ n, n ∉ nets → st₁ n = st₂ n) :
    evalBitAt st₁ b = evalBitAt st₂ b := by
  cases b with
  | zero | one => rfl
  | x => apply h 0 (fun hm => by have := hge2 0 hm; omega)
  | z => apply h 1 (fun hm => by have := hge2 1 hm; omega)
  | net id =>
    simp only [bitNotIn, Bool.not_eq_true', contains_eq_false_iff] at hb
    apply h id hb

private theorem taps_outNet_mem (steps : List ChainStep) :
    ∀ (s : GenState) (pol : Bool) (pgIdx : Nat) (tap : Nat × Nat × Bool × Nat),
      tap ∈ (emitChainLeaves s pol pgIdx steps).2.1 →
      tap.1 ∈ steps.map (·.outNet) := by
  induction steps with
  | nil => intro _ _ _ _ h; simp [emitChainLeaves] at h
  | cons step rest ih =>
    intro s pol pgIdx tap hTap
    cases hk : step.kind with
    | not =>
      simp only [emitChainLeaves, hk] at hTap
      by_cases hT : step.tapped = true
      · simp only [hT, ↓reduceIte, List.mem_cons] at hTap
        cases hTap with
        | inl hEq => subst hEq; simp
        | inr hMem => simp [ih s (!pol) pgIdx tap hMem]
      · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hTap
        simp [ih s (!pol) pgIdx tap hTap]
    | andA | andB | orA | orB =>
      simp only [emitChainLeaves, hk] at hTap
      cases pol <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hTap
      all_goals
        by_cases hT : step.tapped = true
        · simp only [hT, ↓reduceIte, List.mem_cons] at hTap
          cases hTap with
          | inl hEq => subst hEq; simp
          | inr hMem => simp [ih _ _ (pgIdx + 1) tap hMem]
        · simp only [hT, Bool.false_eq_true, ↓reduceIte] at hTap
          simp [ih _ _ (pgIdx + 1) tap hTap]

private theorem bitNotIn_cons_tail {x : Nat} {xs : List Nat} {b : Bit}
    (h : bitNotIn (x :: xs) b = true) :
    bitNotIn xs b = true ∧ b ≠ .net x := by
  cases b with
  | zero | one | x | z => simp [bitNotIn]
  | net id =>
    simp only [bitNotIn, Bool.not_eq_true', contains_eq_false_iff, List.mem_cons, not_or] at h ⊢
    refine ⟨h.2, fun hEq => h.1 (by injection hEq)⟩

private theorem evalPrefixVal_append_prefix (st : Nat → Bool) (pfx extra : List (Bit × Bit))
    (baseVal : Bool) (k : Nat) (hk : k ≤ pfx.length) :
    evalPrefixVal st (pfx ++ extra) baseVal k = evalPrefixVal st pfx baseVal k := by
  cases k with
  | zero => rfl
  | succ k' =>
    simp only [evalPrefixVal]
    congr 1
    have hS : ∀ m, m < pfx.length → seqPG st (pfx ++ extra) 0 m = seqPG st pfx 0 m := by
      intro m hm
      induction m with
      | zero => simp only [seqPG, List.getD, List.getElem?_append_left hm]
      | succ m ihm => simp only [seqPG, Nat.zero_add, ihm (by omega), List.getD, List.getElem?_append_left hm]
    apply hS k' (by omega)

private theorem evalPrefixVal_snoc (st : Nat → Bool) (pfx : List (Bit × Bit)) (pg : Bit × Bit)
    (baseVal : Bool) :
    evalPrefixVal st (pfx ++ [pg]) baseVal (pfx.length + 1) =
      pgEval (evalPG st pg) (evalPrefixVal st pfx baseVal pfx.length) := by
  cases hLen : pfx.length with
  | zero =>
    cases pfx with
    | nil => simp [evalPrefixVal, seqPG, List.getD]
    | cons _ _ => simp at hLen
  | succ k =>
    simp only [evalPrefixVal, seqPG, Nat.zero_add]
    have hLast : (pfx ++ [pg]).getD (k + 1) (.one, .zero) = pg := by
      simp [List.getD, List.getElem?_append_right (by omega : pfx.length ≤ k + 1), hLen]
    have hPrevSeq : seqPG st (pfx ++ [pg]) 0 k = seqPG st pfx 0 k := by
      have hS : ∀ m, m < pfx.length → seqPG st (pfx ++ [pg]) 0 m = seqPG st pfx 0 m := by
        intro m hm
        induction m with
        | zero => simp only [seqPG, List.getD, List.getElem?_append_left hm]
        | succ m ihm => simp only [seqPG, Nat.zero_add, ihm (by omega), List.getD, List.getElem?_append_left hm]
      apply hS k (by omega)
    rw [hLast, hPrevSeq, pgEval_comp]

private def stepCellHoldsAt (st : Nat → Bool) (c : Cell) : Prop :=
  match c.spec with
  | .unary .not false 1 1 [a] [.net y] => st y = !evalBitAt st a
  | .binary .and false false 1 1 1 [a] [b] [.net y] => st y = (evalBitAt st a && evalBitAt st b)
  | .binary .or false false 1 1 1 [a] [b] [.net y] => st y = (evalBitAt st a || evalBitAt st b)
  | _ => True

private theorem stepCellHoldsAt_iff_evalStepBool (st : Nat → Bool) (prev : Bit) (step : ChainStep) :
    stepCellHoldsAt st (expectedStepCell prev step) ↔
      st step.outNet = evalStepBool st (evalBitAt st prev) step := by
  cases hk : step.kind <;> simp [stepCellHoldsAt, expectedStepCell, evalStepBool, mkNot1, mkAnd1, mkOr1, hk]

/-- **Backward Chain Validity Lemma:**
    Starting from state `st0` where every tapped `outNet` already holds its De Morgan prefix
    value under `env_orig t`, running `evalUntappedSteps` produces a state satisfying EVERY
    chain step cell in `expectedChainCells`! -/
private theorem evalUntappedSteps_valid (steps : List ChainStep) :
    ∀ (s : GenState) (pol : Bool) (pfx : List (Bit × Bit)) (baseVal : Bool)
      (st0 : Nat → Bool) (prev : Bit) (env_orig : NetEnv) (t : Nat),
      let leafRes := emitChainLeaves s pol pfx.length steps
      GenOk env_orig leafRes.2.2 →
      (∀ k ∈ steps.map (·.outNet), 2 ≤ k) →
      (steps.map (·.outNet)).Nodup →
      bitNotIn (steps.map (·.outNet)) prev = true →
      (∀ step ∈ steps, step.kind ≠ .not →
        bitNotIn (steps.map (·.outNet)) step.side = true ∧
        evalBitAt st0 step.side = evalBitAt (env_orig t) step.side) →
      (evalBitAt st0 prev ^^ pol) = evalPrefixVal (env_orig t) pfx baseVal pfx.length →
      (∀ tap ∈ leafRes.2.1,
        st0 tap.1 = (evalPrefixVal (env_orig t) (pfx ++ leafRes.1) baseVal tap.2.1 ^^ tap.2.2.1)) →
      let stFin := evalUntappedSteps st0 prev steps
      ∀ c ∈ expectedChainCells prev steps, stepCellHoldsAt stFin c := by
  induction steps with
  | nil => intro _ _ _ _ _ _ _ _; dsimp only; intro _ _ _ _ _ _ _ _ hc; simp [expectedChainCells] at hc
  | cons step rest ih =>
    intro s pol pfx baseVal st0 prev env_orig t
    dsimp only
    intro hOkLeaf hGe2 hNodup hPrevNot hSides hCur hTaps c hc
    have hGe2Rest : ∀ k ∈ rest.map (·.outNet), 2 ≤ k := fun k hk => hGe2 k (by simp [hk])
    have hGe2UntapRest : ∀ k ∈ untappedNets rest, 2 ≤ k := by
      intro k hk; apply hGe2Rest k
      simp only [untappedNets, List.mem_map, List.mem_filter] at hk
      rcases hk with ⟨x, ⟨hx, _⟩, rfl⟩
      simp only [List.mem_map]; refine ⟨x, hx, rfl⟩
    have hNodupCons : step.outNet ∉ rest.map (·.outNet) ∧ (rest.map (·.outNet)).Nodup := by
      simp only [List.map_cons, List.nodup_cons] at hNodup; apply hNodup
    have hOutNotUntapRest : step.outNet ∉ untappedNets rest := by
      intro hm; apply hNodupCons.1
      simp only [untappedNets, List.mem_map, List.mem_filter] at hm
      rcases hm with ⟨x, ⟨hx, _⟩, hEq⟩
      simp only [List.mem_map]; refine ⟨x, hx, hEq⟩
    have hOutNotInRest : bitNotIn (rest.map (·.outNet)) (.net step.outNet) = true := by
      simp [bitNotIn, hNodupCons.1]
    have hPrevNot' : bitNotIn (step.outNet :: rest.map (·.outNet)) prev = true := by
      simpa [List.map_cons] using hPrevNot
    have ⟨hPrevNotRest, hPrevNeOut⟩ := bitNotIn_cons_tail hPrevNot'
    set st1 : Nat → Bool :=
      if step.tapped then st0
      else fun n => if n = step.outNet then evalStepBool st0 (evalBitAt st0 prev) step else st0 n
    have hSt1Ne : ∀ n, n ≠ step.outNet → st1 n = st0 n := by
      intro n hne; dsimp only [st1]; cases step.tapped <;> simp [hne]
    have hBitSt1 : ∀ b : Bit, b ≠ .net step.outNet → evalBitAt st1 b = evalBitAt st0 b := by
      intro b hne
      cases b with
      | zero | one => rfl
      | x => apply hSt1Ne 0 (by have := hGe2 step.outNet (by simp); omega)
      | z => apply hSt1Ne 1 (by have := hGe2 step.outNet (by simp); omega)
      | net id => apply hSt1Ne id (fun hEq => hne (congrArg Bit.net hEq))
    have hSidesRest : ∀ s' ∈ rest, s'.kind ≠ .not →
        bitNotIn (rest.map (·.outNet)) s'.side = true ∧
        evalBitAt st1 s'.side = evalBitAt (env_orig t) s'.side := by
      intro s' hm hk
      have ⟨hNot, hEq⟩ := hSides s' (by simp [hm]) hk
      have hNot' : bitNotIn (step.outNet :: rest.map (·.outNet)) s'.side = true := by
        simpa [List.map_cons] using hNot
      have ⟨hTail, hNe⟩ := bitNotIn_cons_tail hNot'
      refine ⟨hTail, by rw [hBitSt1 s'.side hNe, hEq]⟩
    -- Prove step's output value in st1 AND its De Morgan invariant!
    have hStepValAndInv :
        st1 step.outNet = evalStepBool st0 (evalBitAt st0 prev) step ∧
        ∀ (pol' : Bool) (pfx' : List (Bit × Bit)) (s1 : GenState)
          (hOkRec : GenOk env_orig (emitChainLeaves s1 pol' pfx'.length rest).2.2),
          (pol' = if step.kind = .not then !pol else pol) →
          (match step.kind with
           | .not => pfx' = pfx ∧ s1 = s
           | .andA | .andB =>
             let p := if !pol then ((step.side, Bit.zero), s) else let ns := emitNot s step.side; ((Bit.one, ns.1), ns.2)
             pfx' = pfx ++ [p.1] ∧ s1 = p.2
           | .orA | .orB =>
             let p := if !pol then ((Bit.one, step.side), s) else let ns := emitNot s step.side; ((ns.1, Bit.zero), ns.2)
             pfx' = pfx ++ [p.1] ∧ s1 = p.2) →
          (st1 step.outNet ^^ pol') = evalPrefixVal (env_orig t) pfx' baseVal pfx'.length := by
      -- First prove the single-step De Morgan transition on `evalStepBool st0 (evalBitAt st0 prev) step`!
      have hStepRec : ∀ (pol' : Bool) (pfx' : List (Bit × Bit)) (s1 : GenState),
          GenOk env_orig s1 →
          (pol' = if step.kind = .not then !pol else pol) →
          (match step.kind with
           | .not => pfx' = pfx ∧ s1 = s
           | .andA | .andB =>
             let p := if !pol then ((step.side, Bit.zero), s) else let ns := emitNot s step.side; ((Bit.one, ns.1), ns.2)
             pfx' = pfx ++ [p.1] ∧ s1 = p.2
           | .orA | .orB =>
             let p := if !pol then ((Bit.one, step.side), s) else let ns := emitNot s step.side; ((ns.1, Bit.zero), ns.2)
             pfx' = pfx ++ [p.1] ∧ s1 = p.2) →
          (evalStepBool st0 (evalBitAt st0 prev) step ^^ pol') =
            evalPrefixVal (env_orig t) pfx' baseVal pfx'.length := by
        intro pol' pfx' s1 hOk1 hPol' hPfx'
        cases hk : step.kind with
        | not =>
          simp only [hk, ↓reduceIte] at hPol' hPfx'
          rcases hPfx' with ⟨rfl, rfl⟩
          rw [hPol']; simp only [evalStepBool, hk]
          rw [← hCur]; cases evalBitAt st0 prev <;> cases pol <;> rfl
        | andA | andB | orA | orB =>
          have ⟨_, hSideEq⟩ := hSides step (by simp) (by simp [hk])
          simp only [hk, reduceCtorEq, ↓reduceIte] at hPol' hPfx'
          rw [hPol']
          cases pol with
          | false =>
            simp only [Bool.not_false, ↓reduceIte] at hPfx'
            rcases hPfx' with ⟨rfl, rfl⟩
            simp only [List.length_append, List.length_singleton, evalPrefixVal_snoc, ← hCur]
            simp only [evalStepBool, hk, pgEval, evalPG, hSideEq]
            have h0 : evalBitAt (env_orig t) Bit.zero = false := rfl
            have h1 : evalBitAt (env_orig t) Bit.one = true := rfl
            simp only [h0, h1]
            cases evalBitAt st0 prev <;> cases evalBitAt (env_orig t) step.side <;> rfl
          | true =>
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hPfx'
            rcases hPfx' with ⟨rfl, rfl⟩
            have hN := emitNot_val hOk1 t
            simp only [List.length_append, List.length_singleton, evalPrefixVal_snoc, ← hCur]
            simp only [evalStepBool, hk, pgEval, evalPG, hSideEq, hN]
            have h0 : evalBitAt (env_orig t) Bit.zero = false := rfl
            have h1 : evalBitAt (env_orig t) Bit.one = true := rfl
            simp only [h0, h1]
            cases evalBitAt st0 prev <;> cases evalBitAt (env_orig t) step.side <;> rfl
      -- Now derive st1 step.outNet = evalStepBool st0 (evalBitAt st0 prev) step for both tapped & untapped!
      have hValEq : st1 step.outNet = evalStepBool st0 (evalBitAt st0 prev) step := by
        cases hT : step.tapped with
        | false => simp [st1, hT]
        | true =>
          simp only [st1, hT, ↓reduceIte]
          cases hk : step.kind with
          | not =>
            have hMemTap : (step.outNet, pfx.length, !pol, step.dagIdx) ∈ (emitChainLeaves s pol pfx.length (step :: rest)).2.1 := by
              simp [emitChainLeaves, hk, hT]
            have hTap0 := hTaps _ hMemTap
            have hStab := evalPrefixVal_append_prefix (env_orig t) pfx
              (emitChainLeaves s (!pol) pfx.length rest).1 baseVal pfx.length (Nat.le_refl _)
            simp only [emitChainLeaves, hk] at hTap0
            rw [hStab] at hTap0
            have hRec0 := hStepRec (!pol) pfx s (hOkLeaf.of_extends (by simp [emitChainLeaves, hk]; apply emitChainLeaves_extends)) (by simp [hk]) (by simp [hk])
            rw [← hRec0] at hTap0
            rw [hTap0]; cases evalStepBool st0 (evalBitAt st0 prev) step <;> cases pol <;> rfl
          | andA | andB | orA | orB =>
            set p := match step.kind with
              | .andA | .andB => if !pol then ((step.side, Bit.zero), s) else let ns := emitNot s step.side; ((Bit.one, ns.1), ns.2)
              | .orA | .orB => if !pol then ((Bit.one, step.side), s) else let ns := emitNot s step.side; ((ns.1, Bit.zero), ns.2)
              | .not => ((Bit.one, Bit.zero), s)
            have hResEq : emitChainLeaves s pol pfx.length (step :: rest) =
                let r := emitChainLeaves p.2 pol (pfx.length + 1) rest
                (p.1 :: r.1, (step.outNet, pfx.length + 1, pol, step.dagIdx) :: r.2.1, r.2.2) := by
              cases pol <;> simp [emitChainLeaves, p, hk, hT]
            have hTap0 := hTaps (step.outNet, pfx.length + 1, pol, step.dagIdx) (by rw [hResEq]; simp)
            rw [hResEq] at hOkLeaf hTap0
            dsimp only at hOkLeaf hTap0
            have hOk1 : GenOk env_orig p.2 := hOkLeaf.of_extends (emitChainLeaves_extends rest p.2 pol (pfx.length + 1))
            have hAssoc : pfx ++ p.1 :: (emitChainLeaves p.2 pol (pfx.length + 1) rest).1 =
                (pfx ++ [p.1]) ++ (emitChainLeaves p.2 pol (pfx.length + 1) rest).1 := by simp
            rw [hAssoc, evalPrefixVal_append_prefix (env_orig t) (pfx ++ [p.1]) _ baseVal (pfx.length + 1) (by simp)] at hTap0
            have hRec0 := hStepRec pol (pfx ++ [p.1]) p.2 hOk1 (by simp [hk]) (by cases pol <;> simp [p, hk])
            simp only [List.length_append, List.length_singleton] at hRec0
            rw [← hRec0] at hTap0
            rw [hTap0]; cases evalStepBool st0 (evalBitAt st0 prev) step <;> cases pol <;> rfl
      refine ⟨hValEq, fun pol' pfx' s1 hOkRec hPol' hPfx' => ?_⟩
      rw [hValEq]
      apply hStepRec pol' pfx' s1 (hOkRec.of_extends (emitChainLeaves_extends rest s1 pol' pfx'.length)) hPol' hPfx'
    -- Split `c ∈ expectedChainCells prev (step :: rest)` into head cell vs tail cells!
    simp only [expectedChainCells, List.mem_cons] at hc
    cases hc with
    | inl hEq =>
      subst hEq
      rw [stepCellHoldsAt_iff_evalStepBool]
      simp only [evalUntappedSteps]
      have hFinOut : evalUntappedSteps st1 (.net step.outNet) rest step.outNet = st1 step.outNet :=
        evalUntappedSteps_preserves_not_mem st1 (.net step.outNet) rest hOutNotUntapRest
      have hFinPrev : evalBitAt (evalUntappedSteps st1 (.net step.outNet) rest) prev = evalBitAt st0 prev := by
        have h1 : evalBitAt (evalUntappedSteps st1 (.net step.outNet) rest) prev = evalBitAt st1 prev := by
          apply evalBitAt_congr_not_mem hGe2UntapRest
          · cases prev with
            | zero | one | x | z => rfl
            | net id =>
              simp only [bitNotIn, Bool.not_eq_true', contains_eq_false_iff] at hPrevNotRest ⊢
              intro hm; apply hPrevNotRest
              simp only [untappedNets, List.mem_map, List.mem_filter] at hm
              rcases hm with ⟨x, ⟨hx, _⟩, rfl⟩; simp only [List.mem_map]; refine ⟨x, hx, rfl⟩
          · intro n hn; apply evalUntappedSteps_preserves_not_mem st1 (.net step.outNet) rest hn
        rw [h1, hBitSt1 prev hPrevNeOut]
      rw [hFinOut, hFinPrev, hStepValAndInv.1]
      cases hk : step.kind with
      | not => simp [evalStepBool, hk]
      | andA | andB | orA | orB =>
        have ⟨hSideNot, _⟩ := hSides step (by simp) (by simp [hk])
        have hSideNot' : bitNotIn (step.outNet :: rest.map (·.outNet)) step.side = true := by
          simpa [List.map_cons] using hSideNot
        have ⟨hSideNotRest, hSideNeOut⟩ := bitNotIn_cons_tail hSideNot'
        have hFinSide : evalBitAt (evalUntappedSteps st1 (.net step.outNet) rest) step.side = evalBitAt st0 step.side := by
          have h1 : evalBitAt (evalUntappedSteps st1 (.net step.outNet) rest) step.side = evalBitAt st1 step.side := by
            apply evalBitAt_congr_not_mem hGe2UntapRest
            · cases hs : step.side with
              | zero | one | x | z => rfl
              | net id =>
                simp only [hs, bitNotIn, Bool.not_eq_true', contains_eq_false_iff] at hSideNotRest ⊢
                intro hm; apply hSideNotRest
                simp only [untappedNets, List.mem_map, List.mem_filter] at hm
                rcases hm with ⟨x, ⟨hx, _⟩, rfl⟩; simp only [List.mem_map]; refine ⟨x, hx, rfl⟩
            · intro n hn; apply evalUntappedSteps_preserves_not_mem st1 (.net step.outNet) rest hn
          rw [h1, hBitSt1 step.side hSideNeOut]
        have hFinSide' : evalBitAt (evalUntappedSteps
            (if step.tapped = true then st0
             else fun n => if n = step.outNet then evalStepBool st0 (evalBitAt st0 prev) step else st0 n)
            (.net step.outNet) rest) step.side = evalBitAt st0 step.side := hFinSide
        simp only [evalStepBool, hk] at hFinSide' ⊢
        rw [hFinSide']
    | inr hMem =>
      simp only [evalUntappedSteps]
      cases hk : step.kind with
      | not =>
        have hOkR : GenOk env_orig (emitChainLeaves s (!pol) pfx.length rest).2.2 := by
          simpa [emitChainLeaves, hk] using hOkLeaf
        have hCurR : (evalBitAt st1 (.net step.outNet) ^^ !pol) =
            evalPrefixVal (env_orig t) pfx baseVal pfx.length :=
          hStepValAndInv.2 (!pol) pfx s hOkR (by simp [hk]) (by simp [hk])
        have hTapsR : ∀ tap ∈ (emitChainLeaves s (!pol) pfx.length rest).2.1,
            st1 tap.1 = (evalPrefixVal (env_orig t) (pfx ++ (emitChainLeaves s (!pol) pfx.length rest).1) baseVal tap.2.1 ^^ tap.2.2.1) := by
          intro tap htp
          have hne : tap.1 ≠ step.outNet := fun hEq => hNodupCons.1 (hEq ▸ taps_outNet_mem rest s (!pol) pfx.length tap htp)
          rw [hSt1Ne tap.1 hne]
          have hMemAll : tap ∈ (emitChainLeaves s pol pfx.length (step :: rest)).2.1 := by
            simp only [emitChainLeaves, hk]
            cases step.tapped <;> simp [htp]
          simpa [emitChainLeaves, hk] using hTaps tap hMemAll
        apply ih s (!pol) pfx baseVal st1 (.net step.outNet) env_orig t hOkR hGe2Rest hNodupCons.2 hOutNotInRest hSidesRest hCurR hTapsR c hMem
      | andA | andB | orA | orB =>
        set p := match step.kind with
          | .andA | .andB => if !pol then ((step.side, Bit.zero), s) else let ns := emitNot s step.side; ((Bit.one, ns.1), ns.2)
          | .orA | .orB => if !pol then ((Bit.one, step.side), s) else let ns := emitNot s step.side; ((ns.1, Bit.zero), ns.2)
          | .not => ((Bit.one, Bit.zero), s)
        have hResEq : emitChainLeaves s pol pfx.length (step :: rest) =
            let r := emitChainLeaves p.2 pol (pfx.length + 1) rest
            let taps := if step.tapped then (step.outNet, pfx.length + 1, pol, step.dagIdx) :: r.2.1 else r.2.1
            (p.1 :: r.1, taps, r.2.2) := by
          cases pol <;> simp [emitChainLeaves, p, hk]
        have hOkR : GenOk env_orig (emitChainLeaves p.2 pol (pfx ++ [p.1]).length rest).2.2 := by
          rw [hResEq] at hOkLeaf
          simpa [List.length_append, List.length_singleton] using hOkLeaf
        have hCurR : (evalBitAt st1 (.net step.outNet) ^^ pol) =
            evalPrefixVal (env_orig t) (pfx ++ [p.1]) baseVal (pfx ++ [p.1]).length :=
          hStepValAndInv.2 pol (pfx ++ [p.1]) p.2 hOkR (by simp [hk]) (by cases pol <;> simp [p, hk])
        have hTapsR : ∀ tap ∈ (emitChainLeaves p.2 pol (pfx ++ [p.1]).length rest).2.1,
            st1 tap.1 = (evalPrefixVal (env_orig t) ((pfx ++ [p.1]) ++ (emitChainLeaves p.2 pol (pfx ++ [p.1]).length rest).1) baseVal tap.2.1 ^^ tap.2.2.1) := by
          intro tap htp
          have htp' : tap ∈ (emitChainLeaves p.2 pol (pfx.length + 1) rest).2.1 := by
            simpa [List.length_append, List.length_singleton] using htp
          have hne : tap.1 ≠ step.outNet := fun hEq => hNodupCons.1 (hEq ▸ taps_outNet_mem rest p.2 pol (pfx.length + 1) tap htp')
          rw [hSt1Ne tap.1 hne]
          have hMemAll : tap ∈ (emitChainLeaves s pol pfx.length (step :: rest)).2.1 := by
            rw [hResEq]; dsimp only; cases step.tapped <;> simp [htp']
          have hT := hTaps tap hMemAll
          rw [hResEq] at hT
          simpa [List.length_append, List.length_singleton, List.append_assoc] using hT
        apply ih p.2 pol (pfx ++ [p.1]) baseVal st1 (.net step.outNet) env_orig t hOkR hGe2Rest hNodupCons.2 hOutNotInRest hSidesRest hCurR hTapsR c hMem

/-! ## 5. Executable Validator, Rewriter & Universal `≃_sync` Theorems -/

private def listMemDec {α : Type _} [DecidableEq α] (l : List α) (x : α) : Bool :=
  l.any (fun y => decide (y = x))

private theorem listMemDec_eq_true {α : Type _} [DecidableEq α] {l : List α} {x : α} :
    listMemDec l x = true ↔ x ∈ l := by
  simp only [listMemDec, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩; apply hy
  · intro hx; refine ⟨x, hx, rfl⟩

private theorem listMemDec_eq_false {α : Type _} [DecidableEq α] {l : List α} {x : α} :
    listMemDec l x = false ↔ x ∉ l := by
  rw [← Bool.not_eq_true, listMemDec_eq_true]

/-- Decidable soundness check for applying `spec` to `m`. -/
def checkChainRewrite (m : YosysModule) (spec : ChainRewriteSpec) : Bool :=
  let freshStart := freshNetStart m
  let removed := expectedChainCells spec.baseWire spec.steps
  let allOuts := spec.steps.map (·.outNet)
  let untap := untappedNets spec.steps
  let kept := m.cells.filter (fun c => !listMemDec removed c)
  let leafRes := emitChainLeaves { nextId := freshStart, cells := [] } false 0 spec.steps
  let initRanges := ((List.range leafRes.1.length).map (fun i => (i, i))).toArray
  let dagRes := emitPGDagAux leafRes.2.2 leafRes.1.toArray initRanges spec.dagCombines
  let finalRanges := dagRes.2.1
  removed.all (fun rc => listMemDec m.cells rc) &&
  allOuts.all (fun n => decide (2 ≤ n)) &&
  listNodupBool allOuts &&
  bitNotIn allOuts spec.baseWire &&
  bitBelow freshStart spec.baseWire &&
  spec.steps.all (fun st =>
    decide (st.kind = .not) || (bitNotIn allOuts st.side && bitBelow freshStart st.side)) &&
  m.ports.all (fun p => p.bits.all (bitNotIn untap)) &&
  m.inits.all (fun q => !untap.contains q.1) &&
  kept.all (fun c => (cellSpecBits c.spec).all (bitNotIn untap)) &&
  checkPGDagAux initRanges spec.dagCombines &&
  leafRes.2.1.all (fun tap =>
    tap.2.1 == 0 ||
    (decide (tap.2.2.2 < finalRanges.size) && finalRanges.getD tap.2.2.2 (0, 0) == (0, tap.2.1 - 1)))

/-- Executable verified monotone `(p, g)` parallel-prefix chain rewrite pass! -/
def applyChainRewrite (m : YosysModule) (spec : ChainRewriteSpec) : YosysModule :=
  let freshStart := freshNetStart m
  let removed := expectedChainCells spec.baseWire spec.steps
  let kept := m.cells.filter (fun c => !listMemDec removed c)
  let leafRes := emitChainLeaves { nextId := freshStart, cells := [] } false 0 spec.steps
  let initRanges := ((List.range leafRes.1.length).map (fun i => (i, i))).toArray
  let dagRes := emitPGDagAux leafRes.2.2 leafRes.1.toArray initRanges spec.dagCombines
  let drvRes := emitTapDrivers dagRes.2.2 spec.baseWire dagRes.1 freshStart 0 leafRes.2.1
  { m with
    cells    := kept ++ drvRes.2.cells.reverse ++ drvRes.1
    netnames := [] }

/-- **Master Theorem (`rewriteChain_syncEquiv`):**
    For ANY Yosys RTLIL module `m` (combinational or sequential, of arbitrary size!) and
    ANY monotone `(p, g)` chain rewrite specification `spec` passing `checkChainRewrite m spec = true`,
    `applyChainRewrite m spec` is unconditionally synchronously equivalent (`≃_sync`) to `m`! -/
theorem rewriteChain_syncEquiv (m : YosysModule) (spec : ChainRewriteSpec)
    (hOk : checkChainRewrite m spec = true) :
    (applyChainRewrite m spec).toStreamModule ≃_sync m.toStreamModule := by
  set freshStart := freshNetStart m
  set removed := expectedChainCells spec.baseWire spec.steps
  set allOuts := spec.steps.map (·.outNet)
  set untap := untappedNets spec.steps
  set kept := m.cells.filter (fun c => !listMemDec removed c)
  set leafRes := emitChainLeaves { nextId := freshStart, cells := [] } false 0 spec.steps
  set initRanges := ((List.range leafRes.1.length).map (fun i => (i, i))).toArray
  set dagRes := emitPGDagAux leafRes.2.2 leafRes.1.toArray initRanges spec.dagCombines
  set drvRes := emitTapDrivers dagRes.2.2 spec.baseWire dagRes.1 freshStart 0 leafRes.2.1
  -- Unpack all 11 boolean conditions from `hOk`
  simp only [checkChainRewrite, Bool.and_eq_true] at hOk
  rcases hOk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hRemInM, hOutsGe2⟩, hNodupB⟩, hBaseNot⟩, hBaseBel⟩,
                    hSidesB⟩, hPortsNot⟩, hInitsNot⟩, hKeptNot⟩, hDagChk⟩, hTapsChk⟩
  simp only [List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.and_eq_true,
             beq_iff_eq, Bool.not_eq_true', listMemDec_eq_true, listMemDec_eq_false,
             contains_eq_false_iff] at hRemInM hOutsGe2 hSidesB hPortsNot hInitsNot hKeptNot hTapsChk
  have hNodup : allOuts.Nodup := listNodupBool_sound hNodupB
  have hFreshGe2 : 2 ≤ freshStart := freshNetStart_ge_two m
  have hUntapGe2 : ∀ k ∈ untap, 2 ≤ k := by
    intro k hk
    apply hOutsGe2 k
    simp only [untap, untappedNets, List.mem_map, List.mem_filter] at hk
    rcases hk with ⟨x, ⟨hx, _⟩, rfl⟩
    simp only [allOuts, List.mem_map]; refine ⟨x, hx, rfl⟩
  -- Establish GenFresh + DAG soundness across leafRes -> dagRes -> drvRes
  have hLeafFresh := emitChainLeaves_fresh (loBound := freshStart) spec.steps
    { nextId := freshStart, cells := [] } false 0 (Nat.le_refl freshStart)
    (fun st hst hne => by
      have h := hSidesB st hst
      cases h with
      | inl hk => contradiction
      | inr hpair => apply hpair.2)
  have hDagSpec := emitPGDagAux_spec (loBound := freshStart) leafRes.1 spec.dagCombines
    leafRes.2.2 leafRes.1.toArray initRanges
    (by simp [initRanges]) hLeafFresh.2.2.1
    (fun i hi => by
      simp only [List.size_toArray] at hi
      have hGet : leafRes.1.toArray.getD i (.one, .zero) = leafRes.1[i] := by
        simp only [Array.getD, List.size_toArray, hi, ↓reduceDIte]; rfl
      rw [hGet]; apply hLeafFresh.2.2.2 _ (List.getElem_mem hi))
    (fun i hi => by
      simp only [List.size_toArray] at hi
      have hR : initRanges.getD i (0, 0) = (i, i) := by
        simp [initRanges, Array.getD, hi]
      rw [hR]
      refine ⟨Nat.le_refl i, fun _ _ t => ?_⟩
      simp only [Nat.sub_self, seqPG, Array.getD, List.getD, List.size_toArray, hi, ↓reduceDIte,
                 List.getElem?_eq_getElem hi, Option.getD_some]
      rfl)
    hDagChk
  have hDrvFresh := emitTapDrivers_fresh (loBound := freshStart) spec.baseWire dagRes.1 leafRes.2.1
    dagRes.2.2 freshStart 0 hDagSpec.2.2.2.1
    (bitBelow_mono (Nat.le_trans hLeafFresh.2.1 hDagSpec.2.1) hBaseBel)
    hDagSpec.2.2.2.2.1
    (fun tap htap => by
      have h := hTapsChk tap htap
      cases h with
      | inl hz => left; apply hz
      | inr hpair => right; rw [hDagSpec.2.2.1]; apply hpair.1)
  have hPortsEq : (applyChainRewrite m spec).ports = m.ports := rfl
  have hSame1 : (applyChainRewrite m spec).sameInterface m = true := by
    unfold YosysModule.sameInterface; simp [hPortsEq]
  have hSame2 : m.sameInterface (applyChainRewrite m spec) = true := by
    unfold YosysModule.sameInterface; simp [hPortsEq]
  constructor
  · -- Backward direction: (applyChainRewrite m spec) refines m
    apply toStreamModule_syncRefines (hIface := hSame1)
    intro env' hv'
    set env : NetEnv := fun t => evalUntappedSteps (env' t) spec.baseWire spec.steps
    have hAgreeNotUntap : ∀ t n, n ∉ untap → env t n = env' t n :=
      fun t n hn => evalUntappedSteps_preserves_not_mem (env' t) spec.baseWire spec.steps hn
    have hOkDrvCells : GenOk env' drvRes.2 := fun c hc =>
      hv'.2 c (by simp only [applyChainRewrite, List.mem_append, List.mem_reverse]; left; right; apply hc)
    have hDrvValid : ∀ c ∈ drvRes.1, cellValid env' c := fun c hc =>
      hv'.2 c (by simp only [applyChainRewrite, List.mem_append]; right; apply hc)
    have hOkDag : GenOk env' dagRes.2.2 := hOkDrvCells.of_extends hDrvFresh.1
    have hOkLeaf : GenOk env' leafRes.2.2 := hOkDag.of_extends hDagSpec.1
    have hTapsBack := emitTapDrivers_backward_val spec.baseWire leafRes.1 dagRes.1 dagRes.2.1 leafRes.2.1
      dagRes.2.2 freshStart 0 env' hOkDrvCells hDrvValid
      (fun i hi => let h := hDagSpec.2.2.2.2.2 i hi; ⟨h.1, fun t => h.2 env' hOkDag t⟩)
      (fun tap htap => by
        have h := hTapsChk tap htap
        cases h with
        | inl hz => left; apply hz
        | inr hpair => right; refine ⟨by rw [hDagSpec.2.2.1]; apply hpair.1, hpair.2⟩)
    -- Show `m.valid env`
    have hv : m.valid env := by
      constructor
      · intro p hp
        rw [hAgreeNotUntap 0 p.1 (hInitsNot p hp)]
        apply hv'.1 p hp
      · intro c hc
        by_cases hRem : c ∈ removed
        · -- c is in the rewritten chain: holds by evalUntappedSteps_valid!
          have hAt : ∀ t, stepCellHoldsAt (env t) c := by
            intro t
            apply evalUntappedSteps_valid spec.steps { nextId := freshStart, cells := [] } false []
              (evalBitAt (env' t) spec.baseWire) (env' t) spec.baseWire env' t
              hOkLeaf hOutsGe2 hNodup hBaseNot
              (fun st hst hne => by
                have h := hSidesB st hst
                cases h with
                | inl hk => contradiction
                | inr hpair => refine ⟨hpair.1, rfl⟩)
              (by simp [evalPrefixVal])
              (fun tap htap => by simpa using hTapsBack tap htap t)
              c hRem
          -- Lift stepCellHoldsAt across all t to cellValid env c!
          have hAllChain : ∀ prev (sts : List ChainStep), c ∈ expectedChainCells prev sts →
              (∀ t, stepCellHoldsAt (env t) c) → cellValid env c := by
            intro prev sts hcm hhold
            induction sts generalizing prev with
            | nil => simp [expectedChainCells] at hcm
            | cons st' rst' ihs =>
              simp only [expectedChainCells, List.mem_cons] at hcm
              cases hcm with
              | inl hEq =>
                subst hEq
                apply expectedStepCell_of_val
                intro t; apply (stepCellHoldsAt_iff_evalStepBool (env t) prev st').mp (hhold t)
              | inr hM => apply ihs (.net st'.outNet) hM
          apply hAllChain spec.baseWire spec.steps hRem hAt
        · -- c is in kept: untouched nets!
          have hKeptMem : c ∈ kept := by
            simp only [kept, List.mem_filter, Bool.not_eq_true', listMemDec_eq_false]
            refine ⟨hc, hRem⟩
          have hc' : cellValid env' c :=
            hv'.2 c (by simp only [applyChainRewrite, List.mem_append]; left; left; apply hKeptMem)
          apply (cellValid_congr (env₁ := env') (env₂ := env) ?_).mp hc'
          intro t b hb
          symm
          apply evalBitAt_congr_not_mem hUntapGe2 (hKeptNot c hKeptMem b hb) (hAgreeNotUntap t)
    refine ⟨env, hv, ?_, ?_⟩
    · apply List.forall₂_same.mpr
      intro p hp t
      apply evalBitsW_congr
      intro b hb
      symm
      apply evalBitAt_congr_not_mem hUntapGe2
        (hPortsNot p (by simp only [YosysModule.inputPorts, List.mem_filter] at hp; apply hp.1) b hb)
        (hAgreeNotUntap t)
    · apply List.forall₂_same.mpr
      intro p hp t
      apply evalBitsW_congr
      intro b hb
      symm
      apply evalBitAt_congr_not_mem hUntapGe2
        (hPortsNot p (by simp only [YosysModule.outputPorts, List.mem_filter] at hp; apply hp.1) b hb)
        (hAgreeNotUntap t)
  · -- Forward direction: m refines (applyChainRewrite m spec)
    apply toStreamModule_syncRefines (hIface := hSame2)
    intro env hv
    set env' : NetEnv := fun t => evalGenCells (env t) drvRes.2.cells
    have hAgreeLt : ∀ t n, n < freshStart → env' t n = env t n :=
      fun t n hn => evalGenCells_preserves_lt hDrvFresh.2.2 hn
    have hOkDrvCells : GenOk env' drvRes.2 := evalGenCells_valid hFreshGe2 hDrvFresh.2.2
    have hOkDag : GenOk env' dagRes.2.2 := hOkDrvCells.of_extends hDrvFresh.1
    have hOkLeaf : GenOk env' leafRes.2.2 := hOkDag.of_extends hDagSpec.1
    have hRemValid' : ∀ c ∈ removed, cellValid env' c := by
      intro c hc
      have hcInM : c ∈ m.cells := hRemInM c hc
      apply (cellValid_congr (env₁ := env) (env₂ := env') ?_).mp (hv.2 c hcInM)
      intro t b hb
      symm
      apply evalBitAt_congr_lt hFreshGe2 (cell_bitBelow_fresh m hcInM hb) (hAgreeLt t)
    have hTapsFwd : ∀ tap ∈ leafRes.2.1, ∀ t,
        env' t tap.1 = (evalPrefixVal (env' t) leafRes.1 (evalBitAt (env' t) spec.baseWire) tap.2.1 ^^ tap.2.2.1) := by
      intro tap htap t
      have h := emitChainLeaves_sound spec.steps { nextId := freshStart, cells := [] } false []
        (evalBitAt (env' t) spec.baseWire) (evalBitAt (env' t) spec.baseWire) env' t
        hOkLeaf (by simp [evalPrefixVal]) spec.baseWire rfl hRemValid' tap htap
      simpa using h
    have hDrvValid' : ∀ c ∈ drvRes.1, cellValid env' c :=
      emitTapDrivers_forward_valid spec.baseWire leafRes.1 dagRes.1 dagRes.2.1 leafRes.2.1
        dagRes.2.2 freshStart 0 env' hOkDrvCells
        (fun i hi => let h := hDagSpec.2.2.2.2.2 i hi; ⟨h.1, fun t => h.2 env' hOkDag t⟩)
        (fun tap htap => by
          refine ⟨?_, hTapsFwd tap htap⟩
          have h := hTapsChk tap htap
          cases h with
          | inl hz => left; apply hz
          | inr hpair => right; refine ⟨by rw [hDagSpec.2.2.1]; apply hpair.1, hpair.2⟩)
    have hv' : (applyChainRewrite m spec).valid env' := by
      constructor
      · intro p hp
        rw [hAgreeLt 0 p.1 (init_lt_fresh m hp)]
        apply hv.1 p hp
      · intro c hc
        simp only [applyChainRewrite, List.mem_append, List.mem_reverse] at hc
        rcases hc with (hK | hGen) | hDrv
        · have hcInM : c ∈ m.cells := (List.mem_filter.mp hK).1
          apply (cellValid_congr (env₁ := env) (env₂ := env') ?_).mp (hv.2 c hcInM)
          intro t b hb
          symm
          apply evalBitAt_congr_lt hFreshGe2 (cell_bitBelow_fresh m hcInM hb) (hAgreeLt t)
        · apply hOkDrvCells c hGen
        · apply hDrvValid' c hDrv
    refine ⟨env', hv', ?_, ?_⟩
    · apply List.forall₂_same.mpr
      intro p hp t
      apply evalBitsW_congr
      intro b hb
      symm
      apply evalBitAt_congr_lt hFreshGe2
        (port_bitBelow_fresh m (by simp only [YosysModule.inputPorts, List.mem_filter] at hp; apply hp.1) hb)
        (hAgreeLt t)
    · apply List.forall₂_same.mpr
      intro p hp t
      apply evalBitsW_congr
      intro b hb
      symm
      apply evalBitAt_congr_lt hFreshGe2
        (port_bitBelow_fresh m (by simp only [YosysModule.outputPorts, List.mem_filter] at hp; apply hp.1) hb)
        (hAgreeLt t)

/-- Compose an arbitrary sequence of verified `(p, g)` prefix-chain rewrites! -/
def checkChainRewrites (m : YosysModule) : List ChainRewriteSpec → Bool
  | [] => true
  | spec :: rest =>
    checkChainRewrite m spec && checkChainRewrites (applyChainRewrite m spec) rest

def applyChainRewrites (m : YosysModule) : List ChainRewriteSpec → YosysModule
  | [] => m
  | spec :: rest => applyChainRewrites (applyChainRewrite m spec) rest

/-- **Master Composition Theorem (`rewriteChains_syncEquiv`):**
    Any validated sequence of monotone `(p, g)` parallel-prefix chain rewrites preserves
    exact synchronous equivalence `≃_sync`! -/
theorem rewriteChains_syncEquiv (m : YosysModule) (specs : List ChainRewriteSpec)
    (hOk : checkChainRewrites m specs = true) :
    (applyChainRewrites m specs).toStreamModule ≃_sync m.toStreamModule := by
  induction specs generalizing m with
  | nil => apply syncEquiv_refl
  | cons spec rest ih =>
    simp only [checkChainRewrites, Bool.and_eq_true] at hOk
    simp only [applyChainRewrites]
    have h1 := rewriteChain_syncEquiv m spec hOk.1
    have h2 := ih (applyChainRewrite m spec) hOk.2
    apply syncEquiv_trans h2 h1

#print axioms rewriteChain_syncEquiv
#print axioms rewriteChains_syncEquiv

end Graphiti.RTLIL.VerifiedPrefixChain

