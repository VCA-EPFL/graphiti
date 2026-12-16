/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.CombinationalStream
import Graphiti.Projects.RTLIL.TimedJson

/-!
# Gap 3 Bridge: Connecting Layer-3 RTLIL STA to `Graphiti.Projects.CombinationalStream`

Bridges our `TimedJson` Layer-3 semantics to Graphiti's existing ns-scale prefix-stream
framework ([CombinationalStream.lean](file:///home/bthom/git/graphiti/Graphiti/Projects/CombinationalStream.lean)):

1. **Gate & Flip-Flop Bridge (`CombinationalStream` → `TimedBridge` / `TimedJson`):**
   - `combStream_not_hasCombDelay` & `combStream_nand_hasCombDelay`: prefix-stream gates
     (`not_m`, `nand_m`, `delayN`) satisfy `HasCombDelay`.
   - `et_flip_flop_spec_window` & `et_flip_flop_spec_to_regTimedValid`: any waveform
     satisfying `CombinationalStream.FlipFlop.et_flip_flop_spec` (`filtered_eq (dff_filter ...)
     (dff_raw ...)`) on a clean clock satisfies our `RegTimedValid` contract with
     `etFFTiming = ⟨tSu := 2, tHd := 0, tCqMax := 4, holdQ := 0⟩`. Combined with
     `CombModule.FlipFlop.Refinement.refines` (NAND-latch `et_flip_flop_m ⊑ et_flip_flop_spec`),
     this links gate-level latches all the way up to Layer-1 RTLIL.
2. **Module-Level Prefix-Stream Lifting (`toPrefixTimedModule ⊑ toLayer1PrefixSpec`):**
   - Lifts any STA-closed `YosysModule` into a `CombinationalStream`-compatible growing-prefix
     `StringModule` (`s <<: tt` on every port) and proves native Graphiti refinement (`⊑`)
     to a cycle-abstracted Layer-1 prefix spec (glitch-free inside every STA output window,
     arbitrary glitches outside) for composition with CDC synchronizers / async FIFOs.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.CombStreamBridge

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Timed
open Graphiti.CombModule

/-! ## Finite Prefixes of Infinite ns-Scale Waveforms -/

/-- Length-`n` prefix `[sig 0, sig 1, ..., sig (n - 1)]` of an ns-scale signal. -/
def sigPrefix {α : Type} (sig : NsSignal α) (n : Nat) : List α :=
  List.ofFn (fun i : Fin n => sig i.1)

@[simp] theorem length_sigPrefix {α : Type} (sig : NsSignal α) (n : Nat) :
    (sigPrefix sig n).length = n := by
  simp [sigPrefix]

@[simp] theorem getElem_sigPrefix {α : Type} (sig : NsSignal α) (n i : Nat)
    (hi : i < (sigPrefix sig n).length) :
    (sigPrefix sig n)[i]'hi = sig i := by
  simp [sigPrefix]

theorem getElem?_sigPrefix {α : Type} (sig : NsSignal α) (n i : Nat) :
    (sigPrefix sig n)[i]? = if i < n then some (sig i) else none := by
  by_cases h : i < n
  · simp [sigPrefix, h]
  · simp [sigPrefix, h]

theorem sigPrefix_succ {α : Type} (sig : NsSignal α) (n : Nat) :
    sigPrefix sig (n + 1) = sigPrefix sig n ++ [sig n] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [getElem_sigPrefix, List.getElem_append, length_sigPrefix]
    split
    · simp
    · rename_i hlt
      simp only [length_sigPrefix] at h1
      have hi : i = n := by omega
      subst hi
      simp

theorem sigPrefix_prefix_of_le {α : Type} (sig : NsSignal α) {m n : Nat} (h : m ≤ n) :
    sigPrefix sig m <+: sigPrefix sig n := by
  refine ⟨List.ofFn (fun i : Fin (n - m) => sig (m + i.1)), ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.getElem_append, length_sigPrefix, getElem_sigPrefix]
    split
    · simp
    · rename_i hlt
      simp only [List.getElem_ofFn]
      congr 1
      omega

theorem sigPrefix_strict_prefix_of_lt {α : Type} (sig : NsSignal α) {m n : Nat} (h : m < n) :
    CombModule.List.strict_prefix (sigPrefix sig m) (sigPrefix sig n) := by
  refine ⟨by simp [h], ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp [List.getElem_take]

private theorem sigPrefix_take_one {α : Type} (sig : NsSignal α) {n : Nat} (hn : 0 < n) :
    (sigPrefix sig n).take 1 = [sig 0] := by
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    simp only [List.length_singleton] at h2
    have hi : i = 0 := by omega
    subst hi
    simp [List.getElem_take]

/-! ## Part 1a: `CombinationalStream` Combinational Gate Bridges -/

/-- Any waveform pair matching `CombinationalStream`'s `not_m` (`not (delay false a)`)
    satisfies `HasCombDelay 1 1 Bool.not`. -/
theorem combStream_not_hasCombDelay (a y : NsSignal Bool)
    (h : ∀ n, sigPrefix y (n + 1) = CombModule.List.not (CombModule.List.delay false (sigPrefix a n))) :
    HasCombDelay 1 1 Bool.not a y := by
  intro v lo hi hs t ht1 ht2
  have hn := congrArg (fun l => l[t]?) (h t)
  have htpos : 1 ≤ t := by omega
  have hlen : t - 1 < t := by omega
  have ha : a (t - 1) = v := hs (t - 1) (by omega) (by omega)
  cases ht : t with
  | zero => omega
  | succ t' =>
    simp only [ht, getElem?_sigPrefix, Nat.lt_succ_self, ↓reduceIte,
      CombModule.List.not, CombModule.List.delay, List.map_cons,
      List.getElem?_cons_succ, List.getElem?_map, Option.map_some, Option.some.injEq] at hn
    simp only [ht, Nat.add_sub_cancel] at ha
    grind

/-- Any waveform triple matching `CombinationalStream`'s `nand_m` (`delay false (nand a b)`)
    satisfies `HasCombDelay 1 1 (fun p => !(p.1 && p.2))`. -/
theorem combStream_nand_hasCombDelay (a b y : NsSignal Bool)
    (h : ∀ n, sigPrefix y (n + 1) =
      CombModule.List.delay false (CombModule.List.nand (sigPrefix a n) (sigPrefix b n))) :
    HasCombDelay 1 1 (fun p : Bool × Bool => !(p.1 && p.2)) (fun t => (a t, b t)) y := by
  intro v lo hi hs t ht1 ht2
  have hn := congrArg (fun l => l[t]?) (h t)
  have hab : (a (t - 1), b (t - 1)) = v := hs (t - 1) (by omega) (by omega)
  cases ht : t with
  | zero => omega
  | succ t' =>
    simp only [ht, getElem?_sigPrefix, Nat.lt_succ_self, ↓reduceIte,
      CombModule.List.delay, CombModule.List.nand, CombModule.List.not, CombModule.List.and,
      List.getElem?_cons_succ, List.getElem?_map, List.getElem?_zipWith,
      Option.map_some, Option.some.injEq] at hn
    simp only [ht, Nat.add_sub_cancel] at hab
    grind

/-- Any waveform pair matching `CombinationalStream`'s `delayN d init` satisfies
    `HasCombDelay d d id`. -/
theorem combStream_delayN_hasCombDelay {α : Type} (d : Nat) (init : α) (a y : NsSignal α)
    (h : ∀ n, sigPrefix y (n + d) = CombModule.List.delayN d init (sigPrefix a n)) :
    HasCombDelay d d id a y := by
  intro v lo hi hs t ht1 ht2
  have hn := congrArg (fun l => l[t]?) (h (t - d + 1))
  have ha : a (t - d) = v := hs (t - d) (by omega) (by omega)
  have hlt1 : t < t - d + 1 + d := by omega
  have hge : d ≤ t := by omega
  have hlt2 : t - d < t - d + 1 := by omega
  rw [getElem?_sigPrefix, if_pos hlt1] at hn
  simp only [CombModule.List.delayN, List.getElem?_append_right (by simp; omega : (List.replicate d init).length ≤ t),
    List.length_replicate, getElem?_sigPrefix, hlt2, ↓reduceIte, Option.some.injEq] at hn
  grind

/-! ## Part 1b: `CombinationalStream.FlipFlop.et_flip_flop_spec` → `RegTimedValid` -/

/-- Exact `RegTiming` parameters of `CombinationalStream.FlipFlop.et_flip_flop_spec`:
    - `tSu = 2`, `tHd = 0` (`filter_window 3` checks `[edge k - 2, edge k]`),
    - `tCqMax = 4` (`delay_filter` blanks ticks `edge k .. edge k + 3`),
    - `holdQ = 0` (`delay_filter` is valid through `edge (k + 1) - 1`). -/
def etFFTiming : RegTiming where
  tSu    := 2
  tHd    := 0
  tCqMax := 4
  holdQ  := 0

/-- Consecutive constant-value run length of a boolean signal ending at tick `t` (1-indexed). -/
@[simp] def runLen (sig : NsSignal Bool) : Nat → Nat
  | 0     => 1
  | t + 1 => if sig (t + 1) == sig t then runLen sig t + 1 else 1

/-- Ticks elapsed since the most recent rising edge of `sig` (matching `delay_filter_step`). -/
@[simp] def sinceRise (sig : NsSignal Bool) : Nat → Nat
  | 0     => if sig 0 then 0 else 1
  | t + 1 => if sig (t + 1) && !sig t then 0 else sinceRise sig t + 1

/-- Clean clock waveform matching `ClockDomain` `clk` and meeting `CombinationalStream`'s
    `error_filter` minimum pulse width (`≥ 3` ticks per half-cycle). -/
structure CleanClock (clk : ClockDomain) (clkSig : NsSignal Bool) : Prop where
  init_false : clkSig 0 = false
  edges_iff  : ∀ t, isRisingEdge clkSig t ↔ ∃ k, t = clk.edge k
  edge_lt    : ∀ k, clk.edge k < clk.edge (k + 1)
  min_pulse  : ∀ t, clkSig (t + 1) ≠ clkSig t → 3 ≤ runLen clkSig t

private theorem no_rising_between {clk : ClockDomain} {clkSig : NsSignal Bool}
    (hc : CleanClock clk clkSig) {k t : Nat}
    (hlo : clk.edge k < t) (hhi : t < clk.edge (k + 1)) :
    ¬ isRisingEdge clkSig t := by
  intro hr
  obtain ⟨j, hj⟩ := (hc.edges_iff t).mp hr
  have hmono : ∀ a b, a < b → clk.edge a < clk.edge b := by
    intro a b hab
    induction hab with
    | refl => apply hc.edge_lt
    | @step m _ ih => have := hc.edge_lt m; simp only [Nat.succ_eq_add_one] at *; omega
  by_cases hjk : j ≤ k
  · by_cases heq : j = k
    · subst heq; omega
    · have := hmono j k (by omega); omega
  · by_cases heq : j = k + 1
    · subst heq; omega
    · have := hmono (k + 1) j (by omega); omega

private theorem error_filter_scanl_eq (clk : ClockDomain) (clkSig : NsSignal Bool)
    (hc : CleanClock clk clkSig) (n t : Nat) (ht : t < n) :
    (CombModule.List.scanl_drop (FlipFlop.error_filter_step 3) (false, some 0) (sigPrefix clkSig n))[t]'(by
      rw [CombModule.List.length_scanl_drop, length_sigPrefix]; assumption) =
    (clkSig t, some (runLen clkSig t)) := by
  induction t with
  | zero =>
    rw [CombModule.List.getElem_scanl_drop, sigPrefix_take_one clkSig ht]
    simp [FlipFlop.error_filter_step, hc.init_false]
  | succ t ih =>
    have ht' : t < n := by omega
    rw [CombModule.List.getElem_succ_scanl_drop]
    rw [ih ht']
    simp only [getElem_sigPrefix, FlipFlop.error_filter_step, runLen]
    by_cases heq : clkSig (t + 1) = clkSig t
    · simp [heq]
    · have hmin := hc.min_pulse t heq
      have hbeq : (clkSig (t + 1) == clkSig t) = false := beq_false_of_ne heq
      simp [hbeq, hmin]

theorem error_filter_true_of_clean (clk : ClockDomain) (clkSig : NsSignal Bool)
    (hc : CleanClock clk clkSig) (n t : Nat) (ht : t < n) :
    (FlipFlop.error_filter (sigPrefix clkSig n))[t]? = some true := by
  have hlen : t < (FlipFlop.error_filter (sigPrefix clkSig n)).length := by
    simp [FlipFlop.error_filter, CombModule.List.length_scanl_drop, ht]
  rw [List.getElem?_eq_getElem hlen]
  simp only [FlipFlop.error_filter, List.getElem_map]
  rw [error_filter_scanl_eq clk clkSig hc n t ht]
  simp

private theorem delay_filter_scanl_eq (clkSig : NsSignal Bool) (n t : Nat) (ht : t < n) :
    (CombModule.List.scanl_drop FlipFlop.delay_filter_step (false, 0) (sigPrefix clkSig n))[t]'(by
      rw [CombModule.List.length_scanl_drop, length_sigPrefix]; assumption) =
    (clkSig t, sinceRise clkSig t) := by
  induction t with
  | zero =>
    rw [CombModule.List.getElem_scanl_drop, sigPrefix_take_one clkSig ht]
    simp [FlipFlop.delay_filter_step]
  | succ t ih =>
    have ht' : t < n := by omega
    rw [CombModule.List.getElem_succ_scanl_drop]
    rw [ih ht']
    simp [FlipFlop.delay_filter_step]

private theorem sinceRise_ge_sub {clk : ClockDomain} {clkSig : NsSignal Bool}
    (hc : CleanClock clk clkSig) {k t : Nat}
    (hlo : clk.edge k ≤ t) (hhi : t < clk.edge (k + 1)) :
    t - clk.edge k ≤ sinceRise clkSig t := by
  induction t with
  | zero => omega
  | succ j ih =>
    by_cases heq : clk.edge k = j + 1
    · omega
    · have hlt : clk.edge k < j + 1 := by omega
      have hnr := no_rising_between hc hlt hhi
      have hnotrise : (clkSig (j + 1) && !clkSig j) = false := by
        cases h1 : clkSig (j + 1) <;> cases h0 : clkSig j <;> simp
        exfalso
        apply hnr
        refine ⟨by omega, h0, h1⟩
      have hih := ih (by omega) (by omega)
      simp only [sinceRise, hnotrise, Bool.false_eq_true, ↓reduceIte]
      omega

theorem delay_filter_true_of_clean (clk : ClockDomain) (clkSig : NsSignal Bool)
    (hc : CleanClock clk clkSig) (k n t : Nat)
    (hlo : clk.edge k + 4 ≤ t) (hhi : t < clk.edge (k + 1)) (ht : t < n) :
    (FlipFlop.delay_filter (sigPrefix clkSig n))[t]? = some true := by
  have hlen : t < (FlipFlop.delay_filter (sigPrefix clkSig n)).length := by
    simp [FlipFlop.delay_filter, CombModule.List.length_scanl_drop, ht]
  rw [List.getElem?_eq_getElem hlen]
  simp only [FlipFlop.delay_filter, List.getElem_map]
  rw [delay_filter_scanl_eq clkSig n t ht]
  have hge := sinceRise_ge_sub hc (by omega : clk.edge k ≤ t) hhi
  simp only [Option.some.injEq, decide_eq_true_eq, ge_iff_le]
  omega

private theorem filter_window_true_of_stable (d : NsSignal Bool) (v : Bool) (n r : Nat)
    (hr3 : 3 ≤ r) (hrn : r < n) (hs : StableOn d v (r - 2) r) :
    (CombModule.List.filter_window 3 (sigPrefix d n))[r]'(by
      rw [CombModule.List.length_filter_window, length_sigPrefix]; assumption) = true := by
  rw [CombModule.List.filter_window_get 3 (sigPrefix d n) r (by simp [hrn])]
  simp only [ge_iff_le, hr3, decide_true, Bool.true_and, List.all_eq_true, beq_iff_eq]
  intro x hx
  rw [List.mem_iff_getElem] at hx
  obtain ⟨j, hj, rfl⟩ := hx
  simp only [List.getElem_drop, List.getElem_take, getElem_sigPrefix]
  rw [getElem?_sigPrefix, if_pos hrn]
  have hlen : (r + 1 - 3) + j ≤ r := by
    simp only [List.length_drop, List.length_take, length_sigPrefix] at hj
    omega
  have h1 := hs ((r + 1 - 3) + j) (by omega) hlen
  have h2 := hs r (by omega) (by omega)
  grind

private theorem setup_hold_scanl_fst (clkSig d : NsSignal Bool) (n t : Nat) (ht : t < n) :
    ((CombModule.List.scanl_drop FlipFlop.setup_hold_filter_step (false, false)
      ((sigPrefix clkSig n).zip (CombModule.List.filter_window 3 (sigPrefix d n))))[t]'(by
        simp [CombModule.List.length_scanl_drop, List.length_zip,
              CombModule.List.length_filter_window, ht])).1 =
    clkSig t := by
  induction t with
  | zero =>
    rw [CombModule.List.getElem_scanl_drop]
    have htake : ((sigPrefix clkSig n).zip (CombModule.List.filter_window 3 (sigPrefix d n))).take 1 =
        [(clkSig 0, (CombModule.List.filter_window 3 (sigPrefix d n))[0]'(by
          simp [CombModule.List.length_filter_window, ht]))] := by
      apply List.ext_getElem
      · simp [CombModule.List.length_filter_window]; omega
      · intro i h1 h2
        simp only [List.length_singleton] at h2
        have hi : i = 0 := by omega
        subst hi
        simp [List.getElem_take, List.getElem_zip]
    rw [htake]
    simp [FlipFlop.setup_hold_filter_step]
  | succ j _ =>
    rw [CombModule.List.getElem_succ_scanl_drop]
    simp [FlipFlop.setup_hold_filter_step]

private theorem setup_hold_scanl_eq {clk : ClockDomain} {clkSig d : NsSignal Bool}
    (hc : CleanClock clk clkSig) {k n t : Nat} {v : Bool}
    (hr3 : 3 ≤ clk.edge k)
    (hs : StableOn d v (clk.edge k - 2) (clk.edge k))
    (hlo : clk.edge k ≤ t) (hhi : t < clk.edge (k + 1)) (ht : t < n) :
    (CombModule.List.scanl_drop FlipFlop.setup_hold_filter_step (false, false)
      ((sigPrefix clkSig n).zip (CombModule.List.filter_window 3 (sigPrefix d n))))[t]'(by
        simp [CombModule.List.length_scanl_drop, List.length_zip,
              CombModule.List.length_filter_window, ht]) =
    (clkSig t, true) := by
  induction t with
  | zero => omega
  | succ j ih =>
    have hprev1 := setup_hold_scanl_fst clkSig d n j (by omega)
    by_cases heq : clk.edge k = j + 1
    · rw [CombModule.List.getElem_succ_scanl_drop]
      simp only [FlipFlop.setup_hold_filter_step, List.getElem_zip, getElem_sigPrefix]
      rw [hprev1]
      have hrise : isRisingEdge clkSig (j + 1) := (hc.edges_iff (j + 1)).mpr ⟨k, heq.symm⟩
      have htrue : clkSig (j + 1) = true := hrise.2.2
      have hfalse : clkSig j = false := by simpa using hrise.2.1
      have hfw := filter_window_true_of_stable d v n (j + 1) (by omega) ht (by simpa [heq] using hs)
      simp [htrue, hfalse, hfw]
    · rw [CombModule.List.getElem_succ_scanl_drop]
      rw [ih (by omega) (by omega) (by omega)]
      simp only [FlipFlop.setup_hold_filter_step, List.getElem_zip, getElem_sigPrefix]
      have hnr := no_rising_between hc (by omega) hhi
      have hnotrise : (clkSig (j + 1) && !clkSig j) = false := by
        cases h1 : clkSig (j + 1) <;> cases h0 : clkSig j <;> simp
        exfalso
        apply hnr
        refine ⟨by omega, h0, h1⟩
      simp [hnotrise]

theorem setup_hold_filter_true_of_clean (clk : ClockDomain) (clkSig d : NsSignal Bool)
    (hc : CleanClock clk clkSig) {k n t : Nat} {v : Bool}
    (hr3 : 3 ≤ clk.edge k)
    (hs : StableOn d v (clk.edge k - 2) (clk.edge k))
    (hlo : clk.edge k ≤ t) (hhi : t < clk.edge (k + 1)) (ht : t < n) :
    (FlipFlop.setup_hold_filter (sigPrefix clkSig n) (sigPrefix d n))[t]? = some true := by
  have hlen : t < (FlipFlop.setup_hold_filter (sigPrefix clkSig n) (sigPrefix d n)).length := by
    simp [FlipFlop.setup_hold_filter, CombModule.List.length_scanl_drop,
          CombModule.List.length_filter_window, ht]
  rw [List.getElem?_eq_getElem hlen]
  simp only [FlipFlop.setup_hold_filter, List.getElem_map]
  rw [setup_hold_scanl_eq hc hr3 hs hlo hhi ht]

private theorem dff_raw_scanl_snd (clkSig d : NsSignal Bool) (n t : Nat) (ht : t < n) :
    ((CombModule.List.scanl_drop FlipFlop.dff_step (false, false)
      ((sigPrefix clkSig n).zip (sigPrefix d n)))[t]'(by
        simp [CombModule.List.length_scanl_drop, List.length_zip, ht])).2 =
    clkSig t := by
  induction t with
  | zero =>
    rw [CombModule.List.getElem_scanl_drop]
    have htake : ((sigPrefix clkSig n).zip (sigPrefix d n)).take 1 = [(clkSig 0, d 0)] := by
      apply List.ext_getElem
      · simp; omega
      · intro i h1 h2
        simp only [List.length_singleton] at h2
        have hi : i = 0 := by omega
        subst hi
        simp [List.getElem_take, List.getElem_zip]
    rw [htake]
    simp [FlipFlop.dff_step]
  | succ j _ =>
    rw [CombModule.List.getElem_succ_scanl_drop]
    simp [FlipFlop.dff_step]

private theorem dff_raw_scanl_eq {clk : ClockDomain} {clkSig d : NsSignal Bool}
    (hc : CleanClock clk clkSig) {k n t : Nat} {v : Bool}
    (hd : d (clk.edge k) = v)
    (hlo : clk.edge k ≤ t) (hhi : t < clk.edge (k + 1)) (ht : t < n) :
    (CombModule.List.scanl_drop FlipFlop.dff_step (false, false)
      ((sigPrefix clkSig n).zip (sigPrefix d n)))[t]'(by
        simp [CombModule.List.length_scanl_drop, List.length_zip, ht]) =
    (v, clkSig t) := by
  induction t with
  | zero =>
    have hr := (hc.edges_iff 0).mpr ⟨k, by omega⟩
    have := hr.1
    omega
  | succ j ih =>
    by_cases heq : clk.edge k = j + 1
    · rw [CombModule.List.getElem_succ_scanl_drop]
      simp only [FlipFlop.dff_step, List.getElem_zip, getElem_sigPrefix]
      rw [dff_raw_scanl_snd clkSig d n j (by omega)]
      have hrise : isRisingEdge clkSig (j + 1) := (hc.edges_iff (j + 1)).mpr ⟨k, heq.symm⟩
      have htrue : clkSig (j + 1) = true := hrise.2.2
      have hfalse : clkSig j = false := by simpa using hrise.2.1
      have hdj : d (j + 1) = v := by rw [← heq]; assumption
      simp [htrue, hfalse, hdj]
    · rw [CombModule.List.getElem_succ_scanl_drop]
      rw [ih (by omega) (by omega) (by omega)]
      simp only [FlipFlop.dff_step, List.getElem_zip, getElem_sigPrefix]
      have hnr := no_rising_between hc (by omega) hhi
      have hnotrise : (clkSig (j + 1) && !clkSig j) = false := by
        cases h1 : clkSig (j + 1) <;> cases h0 : clkSig j <;> simp
        exfalso
        apply hnr
        refine ⟨by omega, h0, h1⟩
      simp [hnotrise]

theorem dff_raw_eq_of_clean (clk : ClockDomain) (clkSig d : NsSignal Bool)
    (hc : CleanClock clk clkSig) {k n t : Nat} {v : Bool}
    (hd : d (clk.edge k) = v)
    (hlo : clk.edge k ≤ t) (hhi : t < clk.edge (k + 1)) (ht : t < n) :
    (FlipFlop.dff_raw (sigPrefix clkSig n) (sigPrefix d n))[t]? = some v := by
  have hlen : t < (FlipFlop.dff_raw (sigPrefix clkSig n) (sigPrefix d n)).length := by
    rw [FlipFlop.length_dff_raw, length_sigPrefix, length_sigPrefix]; omega
  rw [List.getElem?_eq_getElem hlen]
  simp only [FlipFlop.dff_raw, List.getElem_map]
  rw [dff_raw_scanl_eq hc hd hlo hhi ht]

/-- **Core `CombinationalStream.et_flip_flop_spec` Bridge Theorem:**
    Whenever `(clkSig, d, q)` satisfy `et_flip_flop_spec`'s output relation (`filtered_eq
    (dff_filter ...) (dff_raw ...)`) on all finite prefixes for a `CleanClock`, then whenever
    `d` is stable at `v` across `[clk.edge k - 2, clk.edge k]`, `q` is guaranteed stable at `v`
    across `[clk.edge k + 4, clk.edge (k + 1) - 1]` — matching `etFFTiming = ⟨2, 0, 4, 0⟩`. -/
theorem et_flip_flop_spec_window (clk : ClockDomain) (clkSig d q : NsSignal Bool)
    (hc : CleanClock clk clkSig)
    (h3 : 3 ≤ clk.firstEdge)
    (hSpec : ∀ n, CombModule.List.filtered_eq
      (FlipFlop.dff_filter (sigPrefix clkSig n) (sigPrefix d n))
      (FlipFlop.dff_raw (sigPrefix clkSig n) (sigPrefix d n))
      (sigPrefix q n)) :
    ∀ k v,
      StableOn d v (clk.edge k - 2) (clk.edge k) →
      StableOn q v (clk.edge k + 4) (clk.edge (k + 1) - 1) := by
  intro k v hs t ht1 ht2
  have hge3All : ∀ m, 3 ≤ clk.edge m := by
    intro m
    induction m with
    | zero => have := clk.first_ge; omega
    | succ j ih => have := hc.edge_lt j; omega
  have hge3 : 3 ≤ clk.edge k := hge3All k
  have hltNext : t < clk.edge (k + 1) := by
    have := hc.edge_lt k
    omega
  let n := t + 1
  have ht : t < n := Nat.lt_succ_self t
  have hfeq := (hSpec n).2.2 t
  have hdel := delay_filter_true_of_clean clk clkSig hc k n t ht1 hltNext ht
  have herr := error_filter_true_of_clean clk clkSig hc n t ht
  have hsh := setup_hold_filter_true_of_clean clk clkSig d hc hge3 hs (by omega) hltNext ht
  have hfilt : (FlipFlop.dff_filter (sigPrefix clkSig n) (sigPrefix d n))[t]? = some true := by
    simp only [FlipFlop.dff_filter, CombModule.List.and3, List.getElem?_zipWith]
    rw [hdel, herr, hsh]
    rfl
  have hraw := dff_raw_eq_of_clean clk clkSig d hc (hs (clk.edge k) (by omega) (by omega))
    (by omega) hltNext ht
  have hq := hfeq hfilt
  rw [hraw, getElem?_sigPrefix, if_pos ht] at hq
  grind

/-- Shift a `ClockDomain` forward by dropping edge `0` and rebasing time origin at `t₀`
    (e.g. `t₀ = clk.edge 0 + 4`, right after a resetless flip-flop captures its initial value). -/
def _root_.Graphiti.RTLIL.Timed.ClockDomain.dropFirstAt (clk : ClockDomain) (t₀ firstMargin : Nat)
    (h0 : t₀ + firstMargin ≤ clk.edge 1) : ClockDomain where
  edge      := fun k => clk.edge (k + 1) - t₀
  period    := clk.period
  firstEdge := firstMargin
  first_ge  := by simp only [Nat.zero_add]; omega
  period_ge := by
    intro k
    have h1 := clk.period_ge (k + 1)
    have hgeAll : ∀ m, t₀ ≤ clk.edge (m + 1) := by
      intro m
      induction m with
      | zero => simp only [Nat.zero_add]; omega
      | succ j ih => have := clk.period_ge (j + 1); omega
    have hge := hgeAll k
    omega

/-- **Full `et_flip_flop_spec` → `RegTimedValid` Corollary:**
    After the power-on capture at `clk.edge 0` settles at `t₀ := clk.edge 0 + 4`, the shifted
    waveforms `(d', q')` of `CombinationalStream.FlipFlop.et_flip_flop_spec` satisfy our
    Layer-3 `RegTimedValid` contract with `etFFTiming = ⟨2, 0, 4, 0⟩`. -/
theorem et_flip_flop_spec_to_regTimedValid (clk : ClockDomain) (clkSig d q : NsSignal Bool)
    (hc : CleanClock clk clkSig)
    (h3 : 3 ≤ clk.firstEdge)
    (hPer : 6 ≤ clk.period)
    (hSpec : ∀ n, CombModule.List.filtered_eq
      (FlipFlop.dff_filter (sigPrefix clkSig n) (sigPrefix d n))
      (FlipFlop.dff_raw (sigPrefix clkSig n) (sigPrefix d n))
      (sigPrefix q n))
    (v₀ : Bool)
    (hInitCap : StableOn d v₀ (clk.edge 0 - 2) (clk.edge 0)) :
    let t₀ := clk.edge 0 + 4
    let clk' := clk.dropFirstAt t₀ (clk.period - 4) (by have := clk.period_ge 0; simp only [Nat.zero_add] at this; omega)
    RegTimedValid clk' etFFTiming (fun _ v => v)
      (fun t => d (t + t₀)) (fun t => q (t + t₀)) := by
  intro t₀ clk'
  have hWin := et_flip_flop_spec_window clk clkSig d q hc h3 hSpec
  have h0Stab' : StableOn q v₀ (clk.edge 0 + 4) (clk.edge 1 - 1) := by simpa using hWin 0 v₀ hInitCap
  have hper0 : clk.edge 0 + clk.period ≤ clk.edge 1 := by simpa using clk.period_ge 0
  have hq0 : q t₀ = v₀ := h0Stab' t₀ (by omega) (by omega)
  have hEdgeGe : ∀ m, t₀ + 2 ≤ clk.edge (m + 1) := by
    intro m
    induction m with
    | zero => simp only [Nat.zero_add]; omega
    | succ j ih => have := clk.period_ge (j + 1); omega
  refine ⟨?_, ?_⟩
  · intro t ht1 ht2
    simp only [etFFTiming, clk', ClockDomain.dropFirstAt, Nat.zero_add] at ht2
    have hres := h0Stab' (t + t₀) (by omega) (by omega)
    grind
  · intro k v hs t ht1 ht2
    have hge := hEdgeGe k
    have hperK := clk.period_ge (k + 1)
    have hsOrig : StableOn d v (clk.edge (k + 1) - 2) (clk.edge (k + 1)) := by
      intro u hu1 hu2
      have hge2 : t₀ ≤ u := by omega
      have hu := hs (u - t₀) (by simp only [etFFTiming, clk', ClockDomain.dropFirstAt]; omega)
        (by simp only [etFFTiming, clk', ClockDomain.dropFirstAt]; omega)
      have hadd : u - t₀ + t₀ = u := by omega
      simpa [hadd] using hu
    have hqK := hWin (k + 1) v hsOrig
    simp only [etFFTiming, clk', ClockDomain.dropFirstAt] at ht1 ht2
    apply hqK (t + t₀) (by omega) (by omega)

/-! ## Part 2: Lifting STA-Closed `YosysModule`s into `CombinationalStream` `StringModule`s (`⊑`) -/

/-- State of a growing-prefix `CombinationalStream`-style module for a `YosysModule`:
    tracks the latest prefix `List (BitVec p.bits.length)` accepted on each port `p`. -/
abbrev PrefixPortState := (p : Port) → List (BitVec p.bits.length)

private def updatePrefixState (st : PrefixPortState) (p : Port)
    (tt : List (BitVec p.bits.length)) : PrefixPortState :=
  fun q => if h : q = p then h ▸ tt else st q

/-- **Layer-3 Timed Prefix-Stream `StringModule`** for any `YosysModule` `m`:
    uses `CombinationalStream.lean`'s exact growing-prefix port protocol (`s <<: tt`),
    emitting output prefixes produced by any Layer-3 valid execution `nsEnv` consistent
    with the accepted input prefixes. -/
def toPrefixTimedModule (m : YosysModule) (timing : CellTiming) (clk : ClockDomain)
    (inTiming : String → Option NetTiming) : StringModule PrefixPortState where
  inputs := (m.inputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨List (BitVec p.bits.length), fun st tt st' =>
        CombModule.List.strict_prefix (st p) tt ∧ st' = updatePrefixState st p tt⟩)).toAssocList
  outputs := (m.outputPorts.map fun q =>
    ((↑q.name : InternalPort String),
      ⟨List (BitVec q.bits.length), fun st tt st' =>
        st' = st ∧
        ∃ nsEnv : NsNetEnv,
          m.timedValid timing clk nsEnv ∧
          SyncInputsValid m clk inTiming nsEnv ∧
          (∀ p ∈ m.inputPorts, st p = sigPrefix (fun t => evalBits nsEnv t p.bits) (st p).length) ∧
          tt = sigPrefix (fun t => evalBits nsEnv t q.bits) tt.length⟩)).toAssocList
  init_state := fun st => ∀ p, st p = []

/-- **Layer-1 Cycle-Abstracted Prefix-Stream Spec `StringModule`** for `YosysModule` `m`:
    same `CombinationalStream`-compatible growing-prefix interface, where output prefixes
    only reference pure Layer-1 validity (`m.valid env`) — exact cycle-`k` value inside
    every STA stability window `netWindow clk (outTiming q.name) k`, and arbitrary glitches
    outside (the `BitVec` analogue of `CombinationalStream.List.filtered_eq`). -/
def toLayer1PrefixSpec (m : YosysModule) (clk : ClockDomain)
    (inTiming : String → Option NetTiming) (outTiming : String → NetTiming) :
    StringModule PrefixPortState where
  inputs := (m.inputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨List (BitVec p.bits.length), fun st tt st' =>
        CombModule.List.strict_prefix (st p) tt ∧ st' = updatePrefixState st p tt⟩)).toAssocList
  outputs := (m.outputPorts.map fun q =>
    ((↑q.name : InternalPort String),
      ⟨List (BitVec q.bits.length), fun st tt st' =>
        st' = st ∧
        ∃ env : NetEnv,
          m.valid env ∧
          (∀ p ∈ m.inputPorts, ∀ nt, inTiming p.name = some nt →
            ∀ k t, (netWindow clk nt k).1 ≤ t → t ≤ (netWindow clk nt k).2 →
              t < (st p).length → (st p)[t]? = some (evalBits env k p.bits)) ∧
          (∀ k t, (netWindow clk (outTiming q.name) k).1 ≤ t →
            t ≤ (netWindow clk (outTiming q.name) k).2 →
            t < tt.length → tt[t]? = some (evalBits env k q.bits))⟩)).toAssocList
  init_state := fun st => ∀ p, st p = []

private theorem mapVal_outputs_eq (ps : List Port)
    (f₁ f₂ : (q : Port) → PrefixPortState → List (BitVec q.bits.length) → PrefixPortState → Prop)
    (ident : InternalPort String) :
    (((ps.map fun q => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₁ q⟩ : RelIO PrefixPortState))).toAssocList).mapVal
        (fun _ => Sigma.fst)).find? ident =
    (((ps.map fun q => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₂ q⟩ : RelIO PrefixPortState))).toAssocList).mapVal
        (fun _ => Sigma.fst)).find? ident := by
  induction ps with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, List.toAssocList, AssocList.mapVal, AssocList.find?]
    cases ((↑q.name : InternalPort String) == ident) with
    | true => rfl
    | false => apply ih

private theorem getIO_of_find?_imp {r₁ r₂ : Option (RelIO PrefixPortState)}
    (h : match r₁, r₂ with
         | none, none => True
         | some a, some b => ∃ hT : a.1 = b.1, ∀ st v st', a.2 st v st' → b.2 st (hT.mp v) st'
         | _, _ => False)
    (hTy : (r₁.getD ⟨PUnit, fun _ _ _ => False⟩).1 = (r₂.getD ⟨PUnit, fun _ _ _ => False⟩).1)
    (st st' : PrefixPortState)
    (v : (r₁.getD ⟨PUnit, fun _ _ _ => False⟩).1)
    (hrule : (r₁.getD ⟨PUnit, fun _ _ _ => False⟩).2 st v st') :
    (r₂.getD ⟨PUnit, fun _ _ _ => False⟩).2 st (hTy.mp v) st' := by
  cases r₁ <;> cases r₂ <;> simp at h hrule ⊢
  obtain ⟨_, himp⟩ := h
  apply himp st v st' hrule

private theorem find?_outputs_rel (ps : List Port)
    (f₁ f₂ : (q : Port) → PrefixPortState → List (BitVec q.bits.length) → PrefixPortState → Prop)
    (himp : ∀ q ∈ ps, ∀ st tt st', f₁ q st tt st' → f₂ q st tt st')
    (ident : InternalPort String) :
    match (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₁ q⟩ : RelIO PrefixPortState))).toAssocList.find? ident,
          (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₂ q⟩ : RelIO PrefixPortState))).toAssocList.find? ident with
    | none, none => True
    | some a, some b => ∃ hT : a.1 = b.1, ∀ st v st', a.2 st v st' → b.2 st (hT.mp v) st'
    | _, _ => False := by
  induction ps with
  | nil => simp [List.toAssocList, AssocList.find?]
  | cons q qs ih =>
    simp only [List.map_cons, List.toAssocList, AssocList.find?]
    cases ((↑q.name : InternalPort String) == ident) with
    | true =>
      refine ⟨rfl, fun st v st' hr => himp q (List.mem_cons_self ..) st v st' hr⟩
    | false =>
      apply ih (fun q' hq' => himp q' (List.mem_cons_of_mem _ hq'))

private theorem getIO_outputs_imp (ps : List Port)
    (f₁ f₂ : (q : Port) → PrefixPortState → List (BitVec q.bits.length) → PrefixPortState → Prop)
    (himp : ∀ q ∈ ps, ∀ st tt st', f₁ q st tt st' → f₂ q st tt st')
    (ident : InternalPort String) (st st' : PrefixPortState)
    (hTy : (PortMap.getIO (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₁ q⟩ : RelIO PrefixPortState))).toAssocList ident).1 =
      (PortMap.getIO (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₂ q⟩ : RelIO PrefixPortState))).toAssocList ident).1)
    (v : (PortMap.getIO (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₁ q⟩ : RelIO PrefixPortState))).toAssocList ident).1)
    (hrule : (PortMap.getIO (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₁ q⟩ : RelIO PrefixPortState))).toAssocList ident).2 st v st') :
    (PortMap.getIO (ps.map fun q : Port => ((↑q.name : InternalPort String),
        (⟨List (BitVec q.bits.length), f₂ q⟩ : RelIO PrefixPortState))).toAssocList ident).2 st
      (hTy.mp v) st' :=
  getIO_of_find?_imp (find?_outputs_rel ps f₁ f₂ himp ident) hTy st st' v hrule

/-- **Native Graphiti `⊑` Bridge Theorem (Gap 3):**
    For any `YosysModule` `m` closing STA (`checkSTA = true`) with output timing bounds `outTiming`,
    its Layer-3 timed prefix-stream module natively refines (`⊑`) its Layer-1 cycle-abstracted
    prefix-stream specification. By Graphiti's `refines_product`/`refines_connect`, `m` can be
    dropped straight into multi-clock `CombinationalStream` compositions (e.g., around async FIFOs). -/
theorem toPrefixTimedModule_refines_layer1PrefixSpec
    (m : YosysModule) (timing : CellTiming) (clk : ClockDomain)
    {firstEdge period : Nat}
    (inTiming : String → Option NetTiming) (cert : STACert)
    (outTiming : String → NetTiming)
    (hSTA : checkSTA m timing firstEdge period inTiming cert = true)
    (hFirstLe : firstEdge ≤ clk.firstEdge)
    (hPerLe : period ≤ clk.period)
    (hOuts : ∀ q ∈ m.outputPorts, checkPortTiming cert q.bits (outTiming q.name) = true) :
    toPrefixTimedModule m timing clk inTiming ⊑
    toLayer1PrefixSpec m clk inTiming outTiming := by
  have hmi : MatchInterface (toPrefixTimedModule m timing clk inTiming)
      (toLayer1PrefixSpec m clk inTiming outTiming) := by
    apply MatchInterface_simpler
    · intro ident; rfl
    · intro ident
      apply mapVal_outputs_eq
  refine ⟨hmi, Eq, ?_, ?_⟩
  · intro st _ hEq
    subst hEq
    refine ⟨?_, ?_, ?_⟩
    · intro ident mid v hrule
      refine ⟨mid, mid, ?_, .done _, rfl⟩
      rw [show (hmi.input_types ident).mp v = v from rfl]
      apply hrule
    · intro ident mid v hrule
      refine ⟨st, mid, .done _, ?_, rfl⟩
      apply getIO_outputs_imp m.outputPorts
        (fun q st tt st' =>
          st' = st ∧
          ∃ nsEnv : NsNetEnv,
            m.timedValid timing clk nsEnv ∧
            SyncInputsValid m clk inTiming nsEnv ∧
            (∀ p ∈ m.inputPorts, st p = sigPrefix (fun t => evalBits nsEnv t p.bits) (st p).length) ∧
            tt = sigPrefix (fun t => evalBits nsEnv t q.bits) tt.length)
        (fun q st tt st' =>
          st' = st ∧
          ∃ env : NetEnv,
            m.valid env ∧
            (∀ p ∈ m.inputPorts, ∀ nt, inTiming p.name = some nt →
              ∀ k t, (netWindow clk nt k).1 ≤ t → t ≤ (netWindow clk nt k).2 →
                t < (st p).length → (st p)[t]? = some (evalBits env k p.bits)) ∧
            (∀ k t, (netWindow clk (outTiming q.name) k).1 ≤ t →
              t ≤ (netWindow clk (outTiming q.name) k).2 →
              t < tt.length → tt[t]? = some (evalBits env k q.bits)))
        (by
          intro q hq st₀ tt st' ⟨hst', nsEnv, hTimed, hInSync, hInPref, hOutPref⟩
          obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction m timing clk inTiming cert nsEnv
            hSTA hFirstLe hPerLe hTimed hInSync
          have hOutSync := yosys_sta_output_timing hAll q.bits (outTiming q.name) (hOuts q hq)
          refine ⟨hst', samplePreEdge clk nsEnv, hValid, ?_, ?_⟩
          · intro p hp nt hnt k t ht1 ht2 htlen
            have hpref := hInPref p hp
            have hst : evalBits nsEnv t p.bits = evalBits (samplePreEdge clk nsEnv) k p.bits :=
              hInSync p hp nt hnt k t ht1 ht2
            rw [hpref, getElem?_sigPrefix, if_pos htlen, hst]
          · intro k t ht1 ht2 htlen
            have hst : evalBits nsEnv t q.bits = evalBits (samplePreEdge clk nsEnv) k q.bits :=
              hOutSync k t ht1 ht2
            rw [hOutPref, getElem?_sigPrefix, if_pos htlen, hst])
        ident st mid (hmi.output_types ident) v hrule
    · intro r _ hr
      simp [toPrefixTimedModule] at hr
  · intro st hinit
    refine ⟨st, hinit, rfl⟩

end Graphiti.RTLIL.CombStreamBridge
