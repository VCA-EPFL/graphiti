/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics

/-!
# Layer 3: Bridge Down to ns-Scale Timed Streams (Static Timing Abstraction)

Connects single-clock-domain RTLIL semantics (`StreamSemantics`, `Nat → BitVec w`)
to sub-cycle / ns-scale timed streams with explicit clock edges, gate propagation
and contamination delays `[dMin, dMax]`, and flip-flop setup/hold/clock-to-Q timing.

The main theorem (`static_timing_abstraction`) proves once and for all that any
synchronous feedback circuit meeting textbook Static Timing Analysis (STA):
- Setup: `max tCqMax tInMax + dMax + tSu ≤ period`
- Hold:  `tHd ≤ min tCqMin tInMin + dMin`

samples to the exact Layer 1 single-clock-domain signal at every clock edge.
This lets single-clock RTLIL islands be verified at Layer 1 and then lifted into
ns-scale multi-clock compositions (e.g., around CDC synchronizers / async FIFOs).
-/

namespace Graphiti.RTLIL.Timed

/-- A sub-cycle (ns-scale) signal indexed by fine-grained ticks `t : Nat`. -/
abbrev NsSignal (α : Type) := Nat → α

/-- Signal `sig` holds constant value `v` throughout the closed interval `[lo, hi]`. -/
def StableOn {α : Type} (sig : NsSignal α) (v : α) (lo hi : Nat) : Prop :=
  ∀ t, lo ≤ t → t ≤ hi → sig t = v

theorem StableOn.mono {α : Type} {sig : NsSignal α} {v : α} {lo lo' hi hi' : Nat}
    (h : StableOn sig v lo hi) (hlo : lo ≤ lo') (hhi : hi' ≤ hi) :
    StableOn sig v lo' hi' := by
  intro t ht1 ht2
  apply h t <;> omega

theorem StableOn.pair {α β : Type} {s₁ : NsSignal α} {s₂ : NsSignal β}
    {v₁ : α} {v₂ : β} {lo₁ hi₁ lo₂ hi₂ : Nat}
    (h₁ : StableOn s₁ v₁ lo₁ hi₁) (h₂ : StableOn s₂ v₂ lo₂ hi₂) :
    StableOn (fun t => (s₁ t, s₂ t)) (v₁, v₂) (max lo₁ lo₂) (min hi₁ hi₂) := by
  intro t ht1 ht2
  have e1 : s₁ t = v₁ := h₁ t (by omega) (by omega)
  have e2 : s₂ t = v₂ := h₂ t (by omega) (by omega)
  grind

/-! ## Delayed Combinational Gates & Static Timing Contracts -/

/-- Constant ns-scale signal. -/
def nsConst {Y : Type} (v : Y) : NsSignal Y := fun _ => v

/-- Fixed-delay unary combinational gate (ns-scale analogue of `delayN`). -/
def nsComb1 {A Y : Type} [Inhabited Y] (d : Nat) (f : A → Y) (a : NsSignal A) : NsSignal Y :=
  fun t => if d ≤ t then f (a (t - d)) else default

/-- Fixed-delay binary combinational gate. -/
def nsComb2 {A B Y : Type} [Inhabited Y] (d : Nat) (f : A → B → Y)
    (a : NsSignal A) (b : NsSignal B) : NsSignal Y :=
  fun t => if d ≤ t then f (a (t - d)) (b (t - d)) else default

/-- Fixed-delay ternary combinational gate (e.g., `$mux`). -/
def nsComb3 {A B C Y : Type} [Inhabited Y] (d : Nat) (f : A → B → C → Y)
    (a : NsSignal A) (b : NsSignal B) (c : NsSignal C) : NsSignal Y :=
  fun t => if d ≤ t then f (a (t - d)) (b (t - d)) (c (t - d)) else default

/-- Combinational timing contract with contamination delay `dMin` and propagation delay `dMax`:
    if the input is stable at `v` on `[lo, hi]`, the output is stable at `f v` on
    `[lo + dMax, hi + dMin]` (allowing arbitrary glitches during `[lo + dMin, lo + dMax)`). -/
def HasCombDelay {I O : Type} (dMin dMax : Nat) (f : I → O)
    (inp : NsSignal I) (out : NsSignal O) : Prop :=
  ∀ v lo hi, StableOn inp v lo hi → StableOn out (f v) (lo + dMax) (hi + dMin)

theorem hasCombDelay_nsConst {I Y : Type} (v : Y) (inp : NsSignal I) :
    HasCombDelay 0 0 (fun _ => v) inp (nsConst v) := by
  intro _ _ _ _ t _ _
  rfl

theorem hasCombDelay_id {A : Type} (sig : NsSignal A) :
    HasCombDelay 0 0 id sig sig := by
  intro v lo hi hs t ht1 ht2
  apply hs t <;> omega

theorem hasCombDelay_nsComb1 {A Y : Type} [Inhabited Y] (d : Nat) (f : A → Y) (a : NsSignal A) :
    HasCombDelay d d f a (nsComb1 d f a) := by
  intro v lo hi hs t ht1 ht2
  unfold nsComb1
  have hge : d ≤ t := by omega
  have ha : a (t - d) = v := hs (t - d) (by omega) (by omega)
  simp [hge, ha]

theorem hasCombDelay_nsComb2 {A B Y : Type} [Inhabited Y] (d : Nat) (f : A → B → Y)
    (a : NsSignal A) (b : NsSignal B) :
    HasCombDelay d d (fun p : A × B => f p.1 p.2) (fun t => (a t, b t)) (nsComb2 d f a b) := by
  intro v lo hi hs t ht1 ht2
  unfold nsComb2
  have hge : d ≤ t := by omega
  have hab : (a (t - d), b (t - d)) = v := hs (t - d) (by omega) (by omega)
  have ha : a (t - d) = v.1 := by grind
  have hb : b (t - d) = v.2 := by grind
  simp [hge, ha, hb]

theorem hasCombDelay_nsComb3 {A B C Y : Type} [Inhabited Y] (d : Nat) (f : A → B → C → Y)
    (a : NsSignal A) (b : NsSignal B) (c : NsSignal C) :
    HasCombDelay d d (fun p : A × B × C => f p.1 p.2.1 p.2.2)
      (fun t => (a t, b t, c t)) (nsComb3 d f a b c) := by
  intro v lo hi hs t ht1 ht2
  unfold nsComb3
  have hge : d ≤ t := by omega
  have habc : (a (t - d), b (t - d), c (t - d)) = v := hs (t - d) (by omega) (by omega)
  have ha : a (t - d) = v.1 := by grind
  have hb : b (t - d) = v.2.1 := by grind
  have hc : c (t - d) = v.2.2 := by grind
  simp [hge, ha, hb, hc]

/-- Serial composition of combinational timing contracts adds both min and max delays. -/
theorem HasCombDelay.comp {A B C : Type} {d1Min d1Max d2Min d2Max : Nat}
    {f : A → B} {g : B → C} {x : NsSignal A} {y : NsSignal B} {z : NsSignal C}
    (h1 : HasCombDelay d1Min d1Max f x y) (h2 : HasCombDelay d2Min d2Max g y z) :
    HasCombDelay (d1Min + d2Min) (d1Max + d2Max) (fun a => g (f a)) x z := by
  intro v lo hi hs
  have hy := h1 v lo hi hs
  have hz := h2 (f v) (lo + d1Max) (hi + d1Min) hy
  apply StableOn.mono hz <;> omega

/-- Parallel composition of combinational timing contracts takes min of `dMin` and max of `dMax`. -/
theorem HasCombDelay.prod {A B C : Type} {d1Min d1Max d2Min d2Max : Nat}
    {f : A → B} {g : A → C} {x : NsSignal A} {y : NsSignal B} {z : NsSignal C}
    (h1 : HasCombDelay d1Min d1Max f x y) (h2 : HasCombDelay d2Min d2Max g x z) :
    HasCombDelay (min d1Min d2Min) (max d1Max d2Max) (fun a => (f a, g a)) x (fun t => (y t, z t)) := by
  intro v lo hi hs
  have hy := h1 v lo hi hs
  have hz := h2 v lo hi hs
  apply StableOn.mono (StableOn.pair hy hz) <;> omega

/-- Weakening a timing contract to looser delay bounds. -/
theorem HasCombDelay.weaken {I O : Type} {dMin dMax dMin' dMax' : Nat}
    {f : I → O} {inp : NsSignal I} {out : NsSignal O}
    (h : HasCombDelay dMin dMax f inp out) (hmin : dMin' ≤ dMin) (hmax : dMax ≤ dMax') :
    HasCombDelay dMin' dMax' f inp out := by
  intro v lo hi hs
  apply StableOn.mono (h v lo hi hs) <;> omega

/-! ## Clock Domain, Flip-Flop Timing, and Static Timing Abstraction (Bridge 2) -/

/-- Rising-edge predicate on a boolean clock waveform (matching `CombinationalStream`). -/
def isRisingEdge (clk : NsSignal Bool) (t : Nat) : Prop :=
  0 < t ∧ clk (t - 1) = false ∧ clk t = true

/-- A clock domain defined by its sequence of rising-edge timestamps `edge k`
    with minimum period `period` and first-edge margin `firstEdge`. -/
structure ClockDomain where
  edge      : Nat → Nat
  period    : Nat
  firstEdge : Nat
  first_ge  : firstEdge ≤ edge 0
  period_ge : ∀ k, edge k + period ≤ edge (k + 1)

/-- Flip-flop timing parameters (in fine-grained ns/gate ticks). -/
structure FFTiming where
  tSu    : Nat
  tHd    : Nat
  tCqMin : Nat
  tCqMax : Nat
  cq_le  : tCqMin ≤ tCqMax

/-- An ns-scale register `(d, q)` satisfies timing `tm` on clock domain `clk` for
    Moore register spec `spec`: when `d` meets setup/hold around rising edge `k`,
    `q` captures `spec.next (st k) v` and remains stable across the next cycle. -/
structure SatisfiesRegTiming {S I O : Type}
    (clk : ClockDomain) (tm : FFTiming) (spec : RegSpec S I O)
    (d : NsSignal I) (q : NsSignal O) where
  st          : Nat → S
  init_valid  : spec.init (st 0)
  init_stable : StableOn q (spec.out (st 0)) 0 (clk.edge 0 + tm.tCqMin)
  step_capture : ∀ k v,
    StableOn d v (clk.edge k - tm.tSu) (clk.edge k + tm.tHd) →
    st (k + 1) = spec.next (st k) v ∧
    StableOn q (spec.out (st (k + 1))) (clk.edge k + tm.tCqMax) (clk.edge (k + 1) + tm.tCqMin)

/-- External input timing contract relative to `clk`: `inp` matches cycle-level
    `inpCycle k` after arrival time `tInMax` and holds for `tInMin` after edge `k`. -/
structure SyncInputTiming {In : Type} (clk : ClockDomain) (tInMin tInMax : Nat)
    (inpCycle : Stream.Signal In) (inp : NsSignal In) : Prop where
  init_stable : StableOn inp (inpCycle 0) 0 (clk.edge 0 + tInMin)
  cycle_stable : ∀ k,
    StableOn inp (inpCycle (k + 1)) (clk.edge k + tInMax) (clk.edge (k + 1) + tInMin)

/-- Valid stability window for register output `q` during cycle `k`. -/
@[simp] def regValidWindow (clk : ClockDomain) (tm : FFTiming) (k : Nat) : Nat × Nat :=
  match k with
  | 0     => (0, clk.edge 0 + tm.tCqMin)
  | k + 1 => (clk.edge k + tm.tCqMax, clk.edge (k + 1) + tm.tCqMin)

/-- **Bridge 2 (Static Timing Abstraction Theorem):**
    For any synchronous feedback loop (`reg` + combinational logic `comb` with delay `[dMin, dMax]`
    + synchronized external input `inp`), if the textbook STA setup and hold inequalities hold:
    1. `dMax + tm.tSu ≤ clk.firstEdge`
    2. `max tm.tCqMax tInMax + dMax + tm.tSu ≤ clk.period`
    3. `tm.tHd ≤ min tm.tCqMin tInMin + dMin`

    then at every cycle `k`, the ns-scale register captures the exact Layer 1 next state and
    `q` is stable at `spec.out (reg.st k)` across its cycle-`k` valid window. -/
theorem static_timing_abstraction {S In D Q : Type}
    (clk : ClockDomain) (tm : FFTiming)
    (spec : RegSpec S D Q) (comb : Q × In → D)
    {dMin dMax tInMin tInMax : Nat}
    (inpCycle : Stream.Signal In)
    (inp : NsSignal In) (d : NsSignal D) (q : NsSignal Q)
    (hReg  : SatisfiesRegTiming clk tm spec d q)
    (hComb : HasCombDelay dMin dMax comb (fun t => (q t, inp t)) d)
    (hInp  : SyncInputTiming clk tInMin tInMax inpCycle inp)
    (hFirst : dMax + tm.tSu ≤ clk.firstEdge)
    (hSetup : max tm.tCqMax tInMax + dMax + tm.tSu ≤ clk.period)
    (hHold  : tm.tHd ≤ min tm.tCqMin tInMin + dMin) :
    ∀ k,
      StableOn q (spec.out (hReg.st k)) (regValidWindow clk tm k).1 (regValidWindow clk tm k).2 ∧
      hReg.st (k + 1) = spec.next (hReg.st k) (comb (spec.out (hReg.st k), inpCycle k)) := by
  have hMain : ∀ k,
      StableOn q (spec.out (hReg.st k)) (regValidWindow clk tm k).1 (regValidWindow clk tm k).2 := by
    intro k
    induction k with
    | zero => simpa [regValidWindow] using hReg.init_stable
    | succ k ih =>
      have hPair : StableOn (fun t => (q t, inp t)) (spec.out (hReg.st k), inpCycle k)
          (match k with | 0 => 0 | j + 1 => clk.edge j + max tm.tCqMax tInMax)
          (clk.edge k + min tm.tCqMin tInMin) := by
        cases k with
        | zero =>
          apply StableOn.mono (StableOn.pair ih hInp.init_stable) <;> simp <;> omega
        | succ j =>
          apply StableOn.mono (StableOn.pair ih (hInp.cycle_stable j)) <;> simp <;> omega
      have hD := hComb _ _ _ hPair
      have hDwin : StableOn d (comb (spec.out (hReg.st k), inpCycle k))
          (clk.edge k - tm.tSu) (clk.edge k + tm.tHd) := by
        apply StableOn.mono hD
        · cases k with
          | zero => have := clk.first_ge; simp; omega
          | succ j => have := clk.period_ge j; simp; omega
        · omega
      apply (hReg.step_capture k _ hDwin).2
  intro k
  refine ⟨hMain k, ?_⟩
  have hPair : StableOn (fun t => (q t, inp t)) (spec.out (hReg.st k), inpCycle k)
      (match k with | 0 => 0 | j + 1 => clk.edge j + max tm.tCqMax tInMax)
      (clk.edge k + min tm.tCqMin tInMin) := by
    cases k with
    | zero =>
      apply StableOn.mono (StableOn.pair (hMain 0) hInp.init_stable) <;> simp <;> omega
    | succ j =>
      apply StableOn.mono (StableOn.pair (hMain (j + 1)) (hInp.cycle_stable j)) <;> simp <;> omega
  have hD := hComb _ _ _ hPair
  have hDwin : StableOn d (comb (spec.out (hReg.st k), inpCycle k))
      (clk.edge k - tm.tSu) (clk.edge k + tm.tHd) := by
    apply StableOn.mono hD
    · cases k with
      | zero => have := clk.first_ge; simp; omega
      | succ j => have := clk.period_ge j; simp; omega
    · omega
  apply (hReg.step_capture k _ hDwin).1

/-- Corollary: Under STA closure, sampling the ns-scale register output `q` at every
    rising edge `clk.edge k` yields the exact Layer 1 synchronous signal `Stream.reg1`. -/
theorem static_timing_samples_to_layer1 {S In D Q : Type}
    (clk : ClockDomain) (tm : FFTiming)
    (spec : RegSpec S D Q) (comb : Q × In → D)
    {dMin dMax tInMin tInMax : Nat}
    (inpCycle : Stream.Signal In)
    (inp : NsSignal In) (d : NsSignal D) (q : NsSignal Q)
    (hReg  : SatisfiesRegTiming clk tm spec d q)
    (hComb : HasCombDelay dMin dMax comb (fun t => (q t, inp t)) d)
    (hInp  : SyncInputTiming clk tInMin tInMax inpCycle inp)
    (hFirst : dMax + tm.tSu ≤ clk.firstEdge)
    (hSetup : max tm.tCqMax tInMax + dMax + tm.tSu ≤ clk.period)
    (hHold  : tm.tHd ≤ min tm.tCqMin tInMin + dMin) :
    Stream.syncValid (Stream.reg1 spec)
      (hReg.st, fun k => comb (spec.out (hReg.st k), inpCycle k)) ∧
    ∀ k, q (clk.edge k) = spec.out (hReg.st k) := by
  have hAbs := static_timing_abstraction clk tm spec comb inpCycle inp d q
    hReg hComb hInp hFirst hSetup hHold
  refine ⟨?_, ?_⟩
  · simp only [Stream.syncValid, Stream.reg1, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨hReg.init_valid, fun k => (hAbs k).2⟩
  · intro k
    have hStab := (hAbs k).1
    cases k with
    | zero =>
      apply hStab (clk.edge 0) <;> simp [regValidWindow]
    | succ j =>
      have hper := clk.period_ge j
      apply hStab (clk.edge (j + 1)) <;> simp [regValidWindow] <;> omega

end Graphiti.RTLIL.Timed
