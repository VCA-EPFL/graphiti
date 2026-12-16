/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.PipeAdderExample
import Graphiti.Projects.RTLIL.TimedJson
import Graphiti.Projects.RTLIL.CombStreamBridge

/-!
# End-to-End Layer-3 STA & `CombinationalStream` Bridge Demonstrations

Exercises all three Layer-3 gaps end-to-end on real Yosys RTLIL JSON netlists and
`CombinationalStream.lean` primitives:

1. **Same graph, two semantics on `pipe_adder` & `pipe_adder_opt`** (`TimedJson.lean`):
   - Per-gate delay library (`pipeTiming`: `$not` = 1ns, `$and` = 1ns, `$or`/`$mux` = 1–2ns,
     `$add` = 2–5ns, `$dffe` = `tSu=2, tHd=1, tCq=1..3`).
   - Automatic STA certificate generation (`computeSTA`) + kernel-checked `checkSTA = true`
     by `decide` on both the original `pipe_adder` (13 cells, 5 FFs, depth-3 combinational
     output `in_ready`) and the optimized `pipe_adder_opt` (`foldFeedbackMuxPass`).
   - Shows path-specific STA tightening: `pipe_adder_opt` closes STA at `period = 11` whereas
     unoptimized `pipe_adder` requires `period = 12` (due to `$add` → `$mux` → `$dffe`).
   - Composes Layer-3 STA abstraction (`yosys_sta_abstraction`) with Layer-1 ready/valid
     refinement (`pipe_adder_refines_service_rv`) so the **ns-scale glitchy timed circuit**
     samples directly to the nondeterministic Graphiti `adderServiceSpec`!
2. **Native Graphiti `⊑` prefix-stream lifting (`CombStreamBridge.lean`):**
   - `pipe_adder_prefix_refines_layer1`: `toPrefixTimedModule pipe_adder ... ⊑ toLayer1PrefixSpec ...`
     in `CombinationalStream`'s growing-prefix `StringModule` model.
3. **End-to-end `CombinationalStream.FlipFlop.et_flip_flop_spec` + `not_m` toggle circuit:**
   - Instantiates a 1-bit toggle `YosysModule` with Yann's `et_flip_flop_spec` (`holdQ = 0`)
     and `not_m` (`delay = 1`) on a concrete periodic `CleanClock` (`period = 8`), closing
     hold (`1 ≤ 0 + 1`) and setup (`4 + 1 + 2 ≤ 8`) via `yosys_sta_abstraction` to prove
     exact alternating `false, true, false, true, ...` cycle behavior!
-/

namespace Graphiti.RTLIL.TimedPipeAdderExample

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.RV
open Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Timed
open Graphiti.RTLIL.CombStreamBridge
open Graphiti.RTLIL.PipeAdderExample
open Graphiti.CombModule

/-! ## Part 1: Realistic Cell Timing Library & Automatic STA on `pipe_adder` / `pipe_adder_opt` -/

/-- Realistic CMOS-style FF timing: `tSu = 2`, `tHd = 1`, `tCqMin = 1`, `tCqMax = 3`. -/
def pipeFFTiming : FFTiming where
  tSu    := 2
  tHd    := 1
  tCqMin := 1
  tCqMax := 3
  cq_le  := by omega

/-- Realistic per-cell delay library for `pipe_adder` and `pipe_adder_opt`:
    - `$not`: `[1, 1]`
    - `$and`: `[1, 1]`
    - `$or`:  `[1, 2]`
    - `$mux`: `[1, 2]`
    - `$add`: `[2, 5]`
    - `$dffe` (all registers): `pipeFFTiming.toRegTiming` (`tSu = 2, tHd = 1, tCqMax = 3, holdQ = 2`). -/
def pipeTiming : CellTiming where
  combDelay := fun c =>
    match c.spec with
    | .unary .not _ _ _ _ _          => (1, 1)
    | .binary .and _ _ _ _ _ _ _ _   => (1, 1)
    | .binary .or _ _ _ _ _ _ _ _    => (1, 2)
    | .binary .add _ _ _ _ _ _ _ _   => (2, 5)
    | .mux _ _ _ _ _                 => (1, 2)
    | _                              => (1, 2)
  regTiming := fun _ => pipeFFTiming.toRegTiming

/-- Synchronized primary data-input timing (`clk` returns `none`; all data/control inputs
    arrive within 2 ticks after the previous edge and hold 1 tick past the next edge). -/
def pipeInTiming : String → Option NetTiming
  | "clk"       => none
  | "in_valid"  => some (NetTiming.ofSyncInput 1 2)
  | "in_a"      => some (NetTiming.ofSyncInput 1 2)
  | "in_b"      => some (NetTiming.ofSyncInput 1 2)
  | "out_ready" => some (NetTiming.ofSyncInput 1 2)
  | _           => none

/-- Automatically computed path-specific STA certificates for `pipe_adder` and `pipe_adder_opt`
    (materialized at elaboration time via `sta_cert_eval%`, verified by kernel `decide` in `checkSTA`). -/
def pipeCert    : STACert := sta_cert_eval% (computeSTA pipe_adder     pipeTiming pipeInTiming)
def pipeOptCert : STACert := sta_cert_eval% (computeSTA pipe_adder_opt pipeTiming pipeInTiming)

/-- Computed output port timing contracts (notice `in_ready` is a depth-3 combinational output,
    whereas `out_valid` and `out_y` are registered outputs!). -/
def pipeOutTiming (name : String) : NetTiming :=
  computePortTiming pipe_adder pipeCert name

def pipeOptOutTiming (name : String) : NetTiming :=
  computePortTiming pipe_adder_opt pipeOptCert name

-- Observe path-specific STA tightening from `foldFeedbackMuxPass`:
-- `pipe_adder` has `$dffe -> $add (+5) -> $mux (+2) -> $dffe (tSu=2)` = 3 + 5 + 2 + 2 = 12 ns!
-- `pipe_adder_opt` folds `$mux$s2_sum` away, closing STA at `period = 11` ns!
#guard checkSTA pipe_adder     pipeTiming 11 11 pipeInTiming pipeCert    == false
#guard checkSTA pipe_adder     pipeTiming 12 12 pipeInTiming pipeCert    == true
#guard checkSTA pipe_adder_opt pipeTiming 11 11 pipeInTiming pipeOptCert == true

-- Inspect the computed timing of combinational `in_ready` vs. registered `out_valid`/`out_y`:
#guard pipeOutTiming "in_ready"  == ⟨5, 8, 4⟩
#guard pipeOutTiming "out_valid" == ⟨0, 3, 2⟩
#guard pipeOutTiming "out_y"     == ⟨0, 3, 2⟩

/-- Kernel-verified STA closure for `pipe_adder` at `firstEdge = 12, period = 12`. -/
theorem pipe_adder_sta_ok :
    checkSTA pipe_adder pipeTiming 12 12 pipeInTiming pipeCert = true := by decide

/-- Kernel-verified STA closure for `pipe_adder_opt` at a tighter `firstEdge = 11, period = 11`. -/
theorem pipe_adder_opt_sta_ok :
    checkSTA pipe_adder_opt pipeTiming 11 11 pipeInTiming pipeOptCert = true := by decide

theorem pipe_adder_hold_ge1 : checkAllHoldGe1 pipeCert = true := by decide
theorem pipe_adder_opt_hold_ge1 : checkAllHoldGe1 pipeOptCert = true := by decide

theorem pipe_adder_outputs_sta_ok :
    ∀ q ∈ pipe_adder.outputPorts, checkPortTiming pipeCert q.bits (pipeOutTiming q.name) = true := by
  decide

theorem pipe_adder_opt_outputs_sta_ok :
    ∀ q ∈ pipe_adder_opt.outputPorts,
      checkPortTiming pipeOptCert q.bits (pipeOptOutTiming q.name) = true := by
  decide

/-! ## Part 2: End-to-End Theorem — ns-Scale `pipe_adder` Samples to Layer-1 & `adderServiceSpec` -/

/-- **End-to-End Layer 3 → Layer 1 → High-Level Graphiti Spec (`pipe_adder`):**
    For ANY clock domain `clk` with `firstEdge ≥ 12` and `period ≥ 12` (allowing arbitrary
    clock jitter!), and ANY valid ns-scale glitchy execution `nsEnv` of `pipe_adder`:
    1. Sampling `nsEnv` at `clk.edge k - 1` yields a valid Layer-1 execution `pipe_adder.valid env`.
    2. Sampling directly at `clk.edge k` yields the exact same port values on every external port.
    3. The combinational output `in_ready` automatically satisfies `SyncPortTiming` with
       `⟨arr0 := 5, arr := 8, hold := 4⟩` (and `out_valid`/`out_y` with `⟨0, 3, 2⟩`).
    4. The sampled ready/valid port streams are admitted by `downliftRV adderServiceSpec`! -/
theorem pipe_adder_timed_end_to_end
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 12 ≤ clk.firstEdge)
    (hPer   : 12 ≤ clk.period)
    (hTimed : pipe_adder.timedValid pipeTiming clk nsEnv)
    (hIn    : SyncInputsValid pipe_adder clk pipeInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    pipe_adder.valid env ∧
    SyncPortTiming clk ⟨5, 8, 4⟩ (pipe_adder.portBits "in_ready") nsEnv ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (pipe_adder.portBits "in_ready") =
          evalBits env k (pipe_adder.portBits "in_ready")) ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (pipe_adder.portBits "out_y") =
          evalBits env k (pipe_adder.portBits "out_y")) ∧
    ∃ sSpec,
      syncValid (downliftRV adderServiceSpec) sSpec ∧
      (∀ p v, portIn  (toRVStreamModule pipe_adder pipeAdderRV) env p v →
              portIn  (downliftRV adderServiceSpec) sSpec p v) ∧
      (∀ p v, portOut (toRVStreamModule pipe_adder pipeAdderRV) env p v →
              portOut (downliftRV adderServiceSpec) sSpec p v) := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction pipe_adder pipeTiming clk
    pipeInTiming pipeCert nsEnv pipe_adder_sta_ok hFirst hPer hTimed hIn
  have hInRStab : SyncPortTiming clk ⟨5, 8, 4⟩ (pipe_adder.portBits "in_ready") nsEnv :=
    yosys_sta_output_timing hAll _ _ (by decide)
  have hInREdge : ∀ k, evalBits (sampleAtEdge clk nsEnv) k (pipe_adder.portBits "in_ready") =
      evalBits (samplePreEdge clk nsEnv) k (pipe_adder.portBits "in_ready") :=
    evalBits_sampleAtEdge_eq_samplePreEdge pipe_adder_sta_ok hFirst hPer
      pipe_adder_hold_ge1 hAll _ (by decide)
  have hOutYEdge : ∀ k, evalBits (sampleAtEdge clk nsEnv) k (pipe_adder.portBits "out_y") =
      evalBits (samplePreEdge clk nsEnv) k (pipe_adder.portBits "out_y") :=
    evalBits_sampleAtEdge_eq_samplePreEdge pipe_adder_sta_ok hFirst hPer
      pipe_adder_hold_ge1 hAll _ (by decide)
  have hRef := pipe_adder_refines_service_rv.2 (samplePreEdge clk nsEnv)
    (by simp [syncValid, toRVStreamModule, hValid])
  obtain ⟨sSpec, hsSpec, hInP, hOutP⟩ := hRef
  refine ⟨hValid, hInRStab, hInREdge, hOutYEdge, sSpec, hsSpec, hInP, hOutP⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement (Gap 3) on `pipe_adder`:**
    Ready to compose directly inside multi-clock `CombinationalStream` networks (e.g. around
    an async FIFO / CDC synchronizer). -/
theorem pipe_adder_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 12 ≤ clk.firstEdge) (hPer : 12 ≤ clk.period) :
    toPrefixTimedModule pipe_adder pipeTiming clk pipeInTiming ⊑
    toLayer1PrefixSpec pipe_adder clk pipeInTiming pipeOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec pipe_adder pipeTiming clk
    pipeInTiming pipeCert pipeOutTiming pipe_adder_sta_ok hFirst hPer pipe_adder_outputs_sta_ok

/-- Tighter-period (`period ≥ 11`) native Graphiti `⊑` prefix-stream refinement on `pipe_adder_opt`. -/
theorem pipe_adder_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 11 ≤ clk.firstEdge) (hPer : 11 ≤ clk.period) :
    toPrefixTimedModule pipe_adder_opt pipeTiming clk pipeInTiming ⊑
    toLayer1PrefixSpec pipe_adder_opt clk pipeInTiming pipeOptOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec pipe_adder_opt pipeTiming clk
    pipeInTiming pipeOptCert pipeOptOutTiming pipe_adder_opt_sta_ok hFirst hPer
    pipe_adder_opt_outputs_sta_ok

/-! ## Part 3: Full Chain From `CombinationalStream.et_flip_flop_spec` + `not_m` to Layer-1 RTLIL

A 1-bit synchronous toggle circuit (`q_next = ~q`) built from:
- `CombinationalStream.FlipFlop.et_flip_flop_spec` (`tSu = 2, tHd = 0, tCqMax = 4, holdQ = 0`),
  which is itself proved refined by the gate-level NAND-latch circuit `et_flip_flop_m` in
  `CombinationalStream.lean`, AND
- `CombinationalStream.not_m` (`HasCombDelay 1 1 Bool.not`).

Notice how the STA hold check `tHd + 1 ≤ holdQ + dMin` (`0 + 1 ≤ 0 + 1`) closes *specifically*
because `not_m` contributes 1 tick of contamination delay (`dMin = 1`) on top of `et_flip_flop_spec`'s
`holdQ = 0`!
-/

/-- 1-bit toggle circuit as a `YosysModule` (nets: `2 = clk`, `3 = q`, `4 = d = ~q`). -/
def toggleYosys : YosysModule where
  name := "toggle"
  ports := [
    ⟨"clk", .input,  [.net 2]⟩,
    ⟨"q",   .output, [.net 3]⟩
  ]
  cells := [
    ⟨"$not$1", .unary .not false 1 1 [.net 3] [.net 4]⟩,
    ⟨"$dff$1", .dff 1 true [.net 2] [.net 4] [.net 3]⟩
  ]
  inits := [(3, false)]

/-- Timing library matching `CombinationalStream.not_m` (`[1, 1]`) and `et_flip_flop_spec` (`etFFTiming`). -/
def etffNotTiming : CellTiming := CellTiming.uniform 1 1 etFFTiming

def toggleInTiming : String → Option NetTiming := fun _ => none

def toggleCert : STACert := computeSTA toggleYosys etffNotTiming toggleInTiming

-- Notice: `et_flip_flop_spec` + `not_m` has critical path `tCqMax (4) + dNot (1) + tSu (2) = 7`!
-- After shifting by `t₀ = edge 0 + 4` on a period-8 clock, `firstEdge' = 8 - 4 = 4`:
--   - `q` has `arr0 = 0`, `arr = 4`, `hold = 0`
--   - `d = ~q` has `arr0 = 1`, `arr = 5`, `hold = 1`
--   - Setup: `5 + 2 = 7 ≤ 8`, First-edge: `1 + 2 = 3 ≤ 4`, Hold: `0 + 1 ≤ 1`!
#guard checkSTA toggleYosys etffNotTiming 4 8 toggleInTiming toggleCert == true

theorem toggle_etff_sta_ok :
    checkSTA toggleYosys etffNotTiming 4 8 toggleInTiming toggleCert = true := by decide

/-- Concrete periodic 50%-duty-cycle clock waveform with period 8 (`4` low, `4` high;
    rising edges at `t = 4, 12, 20, ...`). -/
def period8ClkSig : NsSignal Bool := fun t => (t / 4) % 2 == 1

def period8ClkDomain : ClockDomain where
  edge      := fun k => 8 * k + 4
  period    := 8
  firstEdge := 4
  first_ge  := by omega
  period_ge := by intro k; omega

private theorem period8_runLen (t : Nat) :
    runLen period8ClkSig t = t % 4 + 1 := by
  induction t with
  | zero => simp [period8ClkSig]
  | succ t ih =>
    simp only [runLen, period8ClkSig, ih]
    by_cases h3 : t % 4 = 3
    · have hneq : (((t + 1) / 4 % 2 == 1) == (t / 4 % 2 == 1)) = false := by
        cases h1 : ((t + 1) / 4 % 2 == 1) <;> cases h2 : (t / 4 % 2 == 1) <;> simp_all <;> omega
      simp [hneq]
      omega
    · have heq : (((t + 1) / 4 % 2 == 1) == (t / 4 % 2 == 1)) = true := by
        cases h1 : ((t + 1) / 4 % 2 == 1) <;> cases h2 : (t / 4 % 2 == 1) <;> simp_all <;> omega
      simp [heq]
      omega

theorem period8_clean : CleanClock period8ClkDomain period8ClkSig where
  init_false := by decide
  edges_iff  := by
    intro t
    simp only [isRisingEdge, period8ClkSig, period8ClkDomain]
    constructor
    · rintro ⟨hpos, h0, h1⟩
      refine ⟨(t - 4) / 8, ?_⟩
      simp only [beq_eq_false_iff_ne, beq_iff_eq] at h0 h1
      omega
    · rintro ⟨k, rfl⟩
      refine ⟨by omega, ?_, ?_⟩ <;> simp <;> omega
  edge_lt   := by intro k; simp [period8ClkDomain]
  min_pulse := by
    intro t hne
    rw [period8_runLen]
    simp only [period8ClkSig, ne_eq] at hne
    have : t % 4 = 3 := by
      by_contra h
      apply hne
      cases h1 : ((t + 1) / 4 % 2 == 1) <;> cases h2 : (t / 4 % 2 == 1) <;> simp_all <;> omega
    omega

private theorem bv1_evalNot_eq (v : BitVec 1) :
    BitVec.ofBool (!v[0]) = ~~~v := by
  revert v; decide

private theorem bv1_ofBool_lsb (v : BitVec 1) :
    BitVec.ofBool v[0] = v := by
  revert v; decide

/-- **Complete NAND-Latch / `CombinationalStream` → Layer-1 Toggle Theorem:**
    Given ANY waveforms `(d, q)` satisfying:
    - `CombinationalStream.FlipFlop.et_flip_flop_spec` on `period8ClkSig` (`filtered_eq (dff_filter ...) (dff_raw ...)`),
    - `CombinationalStream.not_m` (`not (delay false q)`) on the feedback path after `t₀ = 8`,
    - power-on reset capture `d = false` around the first rising edge `t = 4`,

    sampling `q` just before each rising edge (`t = 8 * (k + 1) + 3`) alternates
    `false, true, false, true, ...` (`(k % 2 == 1)`) for every cycle `k`! -/
theorem etff_not_toggle_matches_layer1 (d q : NsSignal Bool)
    (hFF : ∀ n, CombModule.List.filtered_eq
      (FlipFlop.dff_filter (sigPrefix period8ClkSig n) (sigPrefix d n))
      (FlipFlop.dff_raw (sigPrefix period8ClkSig n) (sigPrefix d n))
      (sigPrefix q n))
    (hInitCap : StableOn d false 2 4)
    (hNot : ∀ n, sigPrefix (fun t => d (t + 8)) (n + 1) =
      CombModule.List.not (CombModule.List.delay false (sigPrefix (fun t => q (t + 8)) n))) :
    ∀ k, q (8 * (k + 1) + 3) = (k % 2 == 1) := by
  let clk' := period8ClkDomain.dropFirstAt 8 4 (by simp [period8ClkDomain])
  let q' : NsSignal Bool := fun t => q (t + 8)
  let d' : NsSignal Bool := fun t => d (t + 8)
  have hReg : RegTimedValid clk' etFFTiming (fun _ v => v) d' q' :=
    et_flip_flop_spec_to_regTimedValid period8ClkDomain period8ClkSig d q
      period8_clean (by simp [period8ClkDomain]) (by simp [period8ClkDomain])
      hFF false (by simpa [period8ClkDomain] using hInitCap)
  have hComb : HasCombDelay 1 1 Bool.not q' d' :=
    combStream_not_hasCombDelay q' d' hNot
  -- Pack `(q', d')` into `NsNetEnv` (`nid 3 = q'`, `nid 4 = d'`)
  let nsEnv : NsNetEnv := fun t nid =>
    if nid == 3 then q' t else if nid == 4 then d' t else false
  have hq0 : q' 0 = false := by
    have hwin := et_flip_flop_spec_window period8ClkDomain period8ClkSig d q
      period8_clean (by simp [period8ClkDomain]) hFF 0 false (by simpa [period8ClkDomain] using hInitCap)
    simpa [q', period8ClkDomain] using hwin 8 (by simp [period8ClkDomain]) (by simp [period8ClkDomain])
  have hTimed : toggleYosys.timedValid etffNotTiming clk' nsEnv := by
    refine ⟨?_, ?_⟩
    · intro p hp
      simp only [toggleYosys, List.mem_singleton] at hp
      subst hp
      simpa [nsEnv] using hq0
    · intro c hc
      simp only [toggleYosys, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · -- `$not$1`
        intro v lo hi hs t ht1 ht2
        have hqStab : StableOn q' (v.getLsbD 0) lo hi := by
          intro u hu1 hu2
          have hu := hs u hu1 hu2
          have hbit := congrArg (fun bv : BitVec 1 => bv.getLsbD 0) hu
          simpa [evalBitsW_singleton, evalBit, nsEnv] using hbit
        have hdStab := hComb (v.getLsbD 0) lo hi hqStab t ht1 ht2
        have hres : evalBitsW nsEnv t 1 [.net 4] = BitVec.ofBool (!(v.getLsbD 0)) := by
          simpa [evalBitsW_singleton, evalBit, nsEnv] using congrArg BitVec.ofBool hdStab
        simpa [evalUnaryOp, evalNot, bv1_evalNot_eq] using hres
      · -- `$dff$1`
        refine ⟨?_, ?_⟩
        · intro t ht1 ht2
          have ht' := hReg.init_stable t ht1 ht2
          simpa [evalBitsW_singleton, evalBit, nsEnv] using congrArg BitVec.ofBool ht'
        · intro k v hs t ht1 ht2
          have hdStab : StableOn d' (v.getLsbD 0) (clk'.edge k - 2) (clk'.edge k + 0) := by
            intro u hu1 hu2
            have hu := hs u hu1 hu2
            have hbit := congrArg (fun bv : BitVec 1 => bv.getLsbD 0) hu
            simpa [evalBitsW_singleton, evalBit, nsEnv] using hbit
          have hqStab := hReg.step_capture k (v.getLsbD 0) hdStab t ht1 ht2
          have hres : evalBitsW nsEnv t 1 [.net 3] = BitVec.ofBool (v.getLsbD 0) := by
            simpa [evalBitsW_singleton, evalBit, nsEnv] using congrArg BitVec.ofBool hqStab
          simpa [bv1_ofBool_lsb] using hres
  have hIn : SyncInputsValid toggleYosys clk' toggleInTiming nsEnv := by
    intro p _ nt hnt
    simp [toggleInTiming] at hnt
  have ⟨_, hValid⟩ := yosys_sta_abstraction toggleYosys etffNotTiming clk'
    toggleInTiming toggleCert nsEnv toggle_etff_sta_ok
    (by simp [clk', ClockDomain.dropFirstAt]) (by simp [clk', ClockDomain.dropFirstAt, period8ClkDomain])
    hTimed hIn
  -- Extract Layer-1 equations directly from `hValid : toggleYosys.valid (samplePreEdge clk' nsEnv)`!
  have hInit : samplePreEdge clk' nsEnv 0 3 = false := hValid.1 (3, false) (by simp [toggleYosys])
  have hNotEq : ∀ k, evalBitsW (samplePreEdge clk' nsEnv) k 1 [.net 4] =
      evalUnaryOp .not false 1 (evalBitsW (samplePreEdge clk' nsEnv) k 1 [.net 3]) := by
    simpa [toggleYosys] using hValid.cell "$not$1"
  have hDffEq : ∀ k, evalBitsW (samplePreEdge clk' nsEnv) (k + 1) 1 [.net 3] =
      evalBitsW (samplePreEdge clk' nsEnv) k 1 [.net 4] := by
    simpa [toggleYosys] using hValid.cell "$dff$1"
  have hAlt : ∀ k, samplePreEdge clk' nsEnv k 3 = (k % 2 == 1) := by
    intro k
    induction k with
    | zero => simpa using hInit
    | succ k ih =>
      have h1 := hDffEq k
      have h2 := hNotEq k
      rw [h2] at h1
      simp only [evalBitsW_singleton, evalBit, evalUnaryOp, ih] at h1
      cases hmod : (k % 2 == 1) <;> simp_all
      · have : (k + 1) % 2 = 1 := by omega
        simp [this]
        revert h1; cases samplePreEdge clk' nsEnv (k + 1) 3 <;> decide
      · have : (k + 1) % 2 = 0 := by omega
        simp [this]
        revert h1; cases samplePreEdge clk' nsEnv (k + 1) 3 <;> decide
  intro k
  have hk := hAlt k
  simp only [samplePreEdge, nsEnv, q', clk', ClockDomain.dropFirstAt, period8ClkDomain,
    beq_self_eq_true, ↓reduceIte] at hk
  have hidx : 8 * (k + 1) - 4 - 1 + 8 = 8 * (k + 1) + 3 := by omega
  simpa [hidx] using hk

/-! ## Axiom Audit -/

#print axioms yosys_sta_abstraction
#print axioms et_flip_flop_spec_to_regTimedValid
#print axioms toPrefixTimedModule_refines_layer1PrefixSpec
#print axioms pipe_adder_timed_end_to_end
#print axioms pipe_adder_prefix_refines_layer1
#print axioms pipe_adder_opt_prefix_refines_layer1
#print axioms etff_not_toggle_matches_layer1

end Graphiti.RTLIL.TimedPipeAdderExample
