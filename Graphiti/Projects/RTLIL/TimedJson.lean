/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.TimedBridge

/-!
# Layer 3 Graph-Level Semantics & Automatic Static Timing Analysis for `YosysModule`

Closes Gaps 1 and 2 of the Layer-3 bridge:
1. **Same graph, two interpretations (`YosysModule.timedValid` & `toTimedModule`):**
   Interprets the exact same Yosys RTLIL AST (`YosysModule` from `JsonImport.lean`) as
   both Layer-1 cycle-indexed semantics (`JsonSemantics.toStreamModule`) and Layer-3
   ns-scale timed semantics (`toTimedModule`), where every combinational cell enforces
   `HasCombDelay dMin dMax` and every register enforces `RegTimedValid` (`tSu`, `tHd`,
   `tCqMax`, `holdQ`).
2. **Multi-FF netlist-wide path-specific STA (`STACert`, `computeSTA`, `checkSTA`):**
   - Computes per-net topological rank and path-specific arrival/hold bounds `(arr0, arr, hold)`.
   - Handles arbitrary multi-register DAGs, bit-slicing, fanout, constants, and
     combinational outputs (including direct input-to-output combinational paths).
   - `checkSTA` is a purely decidable boolean checker (`by decide`), independent of the
     concrete `ClockDomain` waveform (only taking `firstEdge` and `period`).
3. **General STA Abstraction Theorem (`yosys_sta_abstraction`):**
   Proves once and for all that for any `YosysModule` passing `checkSTA`, every valid
   Layer-3 ns-scale execution samples to a valid Layer-1 `NetEnv` (`m.valid`), AND every
   output port (registered or combinational) automatically satisfies its computed
   ns-scale stability window (`SyncPortTiming`).
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.Timed

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## Ns-Scale Net Environment & Clock-Edge Sampling -/

/-- Fine-grained (ns-scale) boolean assignment to Yosys net-bit IDs (`nsEnv tick netId`).
    Uses the same carrier type as Layer-1 `NetEnv`, so `evalBit`/`evalBits`/`evalBitsW`
    work unchanged. -/
abbrev NsNetEnv := Nat → Nat → Bool

/-- Sample an ns-scale net environment just before each rising edge (`clk.edge k - 1`).
    Works both for textbook CMOS FFs (`holdQ = tCqMin + 1`) and conservative-blanking FFs
    such as `CombinationalStream.et_flip_flop_spec` (`holdQ = 0`, valid up to `edge k - 1`). -/
def samplePreEdge (clk : ClockDomain) (nsEnv : NsNetEnv) : NetEnv :=
  fun k nid => nsEnv (clk.edge k - 1) nid

/-- Sample an ns-scale net environment directly at each rising edge `clk.edge k`.
    Coincides with `samplePreEdge` whenever every net has `hold ≥ 1` (standard `tCqMin ≥ 0`). -/
def sampleAtEdge (clk : ClockDomain) (nsEnv : NsNetEnv) : NetEnv :=
  fun k nid => nsEnv (clk.edge k) nid

/-- Physical clock-wire consistency predicate: the Yosys clock net `clkNet` in `nsEnv`
    has rising edges at exactly `clk.edge k`. -/
def ClockNetMatches (clk : ClockDomain) (nsEnv : NsNetEnv) (clkNet : Nat) : Prop :=
  ∀ t, isRisingEdge (fun t => nsEnv t clkNet) t ↔ ∃ k, t = clk.edge k

/-! ## Per-Net & Per-Cell Timing Specifications -/

/-- Path-specific STA window bounds for a single net-bit relative to a `ClockDomain`:
    - Cycle `0`:   stable on `[arr0, (clk.edge 0 - 1) + hold]`
    - Cycle `j+1`: stable on `[clk.edge j + arr, (clk.edge (j + 1) - 1) + hold]`

    Convention for `hold` (measured from `clk.edge k - 1`):
    - `hold = 0` means valid up to `clk.edge k - 1` (matches `CombinationalStream.et_flip_flop_spec`).
    - `hold = tCqMin + 1` means valid up to `clk.edge k + tCqMin` (textbook `FFTiming`). -/
structure NetTiming where
  arr0 : Nat
  arr  : Nat
  hold : Nat
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Cycle-`k` stability window `[lo, hi]` for a net with timing `nt` on clock `clk`. -/
@[simp] def netWindow (clk : ClockDomain) (nt : NetTiming) (k : Nat) : Nat × Nat :=
  match k with
  | 0     => (nt.arr0, (clk.edge 0 - 1) + nt.hold)
  | j + 1 => (clk.edge j + nt.arr, (clk.edge (j + 1) - 1) + nt.hold)

/-- Register timing parameters unifying textbook `FFTiming` (`holdQ = tCqMin + 1`) and
    `CombinationalStream.et_flip_flop_spec` (`holdQ = 0`). -/
structure RegTiming where
  tSu    : Nat
  tHd    : Nat
  tCqMax : Nat
  holdQ  : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

/-- Convert textbook `FFTiming` to `RegTiming` (`holdQ = tm.tCqMin + 1`). -/
@[simp] def FFTiming.toRegTiming (tm : FFTiming) : RegTiming where
  tSu    := tm.tSu
  tHd    := tm.tHd
  tCqMax := tm.tCqMax
  holdQ  := tm.tCqMin + 1

/-- Convert textbook input timing `(tInMin, tInMax)` to `NetTiming` (`arr0 = 0`, `hold = tInMin + 1`). -/
@[simp] def NetTiming.ofSyncInput (tInMin tInMax : Nat) : NetTiming where
  arr0 := 0
  arr  := tInMax
  hold := tInMin + 1

/-- Cell timing library: assigns `[dMin, dMax]` to combinational cells and `RegTiming` to
    sequential cells (and memories). -/
structure CellTiming where
  combDelay       : Cell → Nat × Nat
  regTiming       : Cell → RegTiming
  memAsyncRdDelay : Cell → Nat × Nat := fun _ => (1, 1)

/-- Uniform timing library giving every combinational cell `[dMin, dMax]` and every FF `rt`. -/
def CellTiming.uniform (dMin dMax : Nat) (rt : RegTiming) : CellTiming where
  combDelay       := fun _ => (dMin, dMax)
  regTiming       := fun _ => rt
  memAsyncRdDelay := fun _ => (dMin, dMax)

/-! ## Layer-3 Timed Cell Semantics for `YosysModule` -/

/-- Layer-3 timed contract for a Moore register (`inpSig` → `qSig`) on clock domain `clk`
    with timing `rt : RegTiming` and state update `nextFn : Q → I → Q`. -/
structure RegTimedValid {I Q : Type} (clk : ClockDomain) (rt : RegTiming)
    (nextFn : Q → I → Q) (inpSig : NsSignal I) (qSig : NsSignal Q) : Prop where
  init_stable : StableOn qSig (qSig 0) 0 ((clk.edge 0 - 1) + rt.holdQ)
  step_capture : ∀ k v,
    StableOn inpSig v (clk.edge k - rt.tSu) (clk.edge k + rt.tHd) →
    StableOn qSig (nextFn (qSig (clk.edge k - 1)) v)
      (clk.edge k + rt.tCqMax) ((clk.edge (k + 1) - 1) + rt.holdQ)

/-- Layer-3 timed contract for a `$mem_v2` cell (synchronous write ports, synchronous or
    asynchronous read ports). -/
def memTimedValid (clk : ClockDomain) (rt : RegTiming) (asyncDelay : Nat × Nat)
    (width size offset abits : Nat) (initBits : List (Nat × Nat × Bool))
    (wrPorts : List MemWrPort) (rdPorts : List MemRdPort) (nsEnv : NsNetEnv) : Prop :=
  ∃ (mem : Nat → MemArray width) (memNs : NsSignal (MemArray width)),
    (∀ ib ∈ initBits, (mem 0 (offset + ib.1)).getLsbD ib.2.1 = ib.2.2) ∧
    StableOn memNs (mem 0) 0 ((clk.edge 0 - 1) + rt.holdQ) ∧
    (∀ k,
      (∀ wp ∈ wrPorts,
        StableOn (fun t => (evalBitsW nsEnv t abits wp.addrBits,
                            evalBitsW nsEnv t width wp.dataBits,
                            evalBitsW nsEnv t width wp.enBits))
          (evalBitsW (samplePreEdge clk nsEnv) k abits wp.addrBits,
           evalBitsW (samplePreEdge clk nsEnv) k width wp.dataBits,
           evalBitsW (samplePreEdge clk nsEnv) k width wp.enBits)
          (clk.edge k - rt.tSu) (clk.edge k + rt.tHd)) →
      mem (k + 1) = applyMemWrites offset size width abits (samplePreEdge clk nsEnv) k wrPorts (mem k) ∧
      StableOn memNs (mem (k + 1)) (clk.edge k + rt.tCqMax) ((clk.edge (k + 1) - 1) + rt.holdQ)) ∧
    (∀ rp ∈ rdPorts,
      if rp.clkEnable then
        (∀ ib ∈ rp.initBits, (evalBitsW nsEnv 0 width rp.dataBits).getLsbD ib.1 = ib.2) ∧
        StableOn (fun t => evalBitsW nsEnv t width rp.dataBits)
          (evalBitsW nsEnv 0 width rp.dataBits) 0 ((clk.edge 0 - 1) + rt.holdQ) ∧
        (∀ k,
          StableOn (fun t => (evalBitsW nsEnv t abits rp.addrBits,
                              evalBitsW nsEnv t 1 rp.enBits,
                              evalBitsW nsEnv t 1 rp.srstBits))
            (evalBitsW (samplePreEdge clk nsEnv) k abits rp.addrBits,
             evalBitsW (samplePreEdge clk nsEnv) k 1 rp.enBits,
             evalBitsW (samplePreEdge clk nsEnv) k 1 rp.srstBits)
            (clk.edge k - rt.tSu) (clk.edge k + rt.tHd) →
          (∀ wp ∈ wrPorts,
            StableOn (fun t => (evalBitsW nsEnv t abits wp.addrBits,
                                evalBitsW nsEnv t width wp.dataBits,
                                evalBitsW nsEnv t width wp.enBits))
              (evalBitsW (samplePreEdge clk nsEnv) k abits wp.addrBits,
               evalBitsW (samplePreEdge clk nsEnv) k width wp.dataBits,
               evalBitsW (samplePreEdge clk nsEnv) k width wp.enBits)
              (clk.edge k - rt.tSu) (clk.edge k + rt.tHd)) →
          let env := samplePreEdge clk nsEnv
          let src := readPortMemView offset size width abits env wrPorts mem rp k
          let en  := evalBitsW env k 1 rp.enBits == 1#1
          let rst := evalBitsW env k 1 rp.srstBits == 1#1
          let srstVal := BitVec.ofNat width rp.srstVal
          let nextVal :=
            if rp.ceOverSrst then
              if en then (if rst then srstVal else src (evalBitsW env k abits rp.addrBits).toNat)
              else evalBitsW env k width rp.dataBits
            else
              if rst then srstVal
              else if en then src (evalBitsW env k abits rp.addrBits).toNat
              else evalBitsW env k width rp.dataBits
          StableOn (fun t => evalBitsW nsEnv t width rp.dataBits) nextVal
            (clk.edge k + rt.tCqMax) ((clk.edge (k + 1) - 1) + rt.holdQ))
      else
        HasCombDelay asyncDelay.1 asyncDelay.2
          (fun p : MemArray width × BitVec abits => p.1 p.2.toNat)
          (fun t => (memNs t, evalBitsW nsEnv t abits rp.addrBits))
          (fun t => evalBitsW nsEnv t width rp.dataBits))

/-- Layer-3 ns-scale constraint imposed by a decoded Yosys cell `c` on `nsEnv : NsNetEnv`.
    Interprets the exact same `CellSpec` AST as Layer-1 `cellValid`. -/
@[simp] def cellTimedValid (timing : CellTiming) (clk : ClockDomain)
    (nsEnv : NsNetEnv) (c : Cell) : Prop :=
  match c.spec with
  | .unary op aS wA wY a y =>
    let d := timing.combDelay c
    HasCombDelay d.1 d.2 (evalUnaryOp op aS wY)
      (fun t => evalBitsW nsEnv t wA a)
      (fun t => evalBitsW nsEnv t wY y)
  | .binary op aS bS wA wB wY a b y =>
    let d := timing.combDelay c
    HasCombDelay d.1 d.2 (fun p => evalBinaryOp op aS bS wY p.1 p.2)
      (fun t => (evalBitsW nsEnv t wA a, evalBitsW nsEnv t wB b))
      (fun t => evalBitsW nsEnv t wY y)
  | .mux w a b s y =>
    let d := timing.combDelay c
    HasCombDelay d.1 d.2 (fun p => evalMux p.1 p.2.1 p.2.2)
      (fun t => (evalBitsW nsEnv t w a, evalBitsW nsEnv t w b, evalBitsW nsEnv t 1 s))
      (fun t => evalBitsW nsEnv t w y)
  | .pmux w sw a b s y =>
    let d := timing.combDelay c
    HasCombDelay d.1 d.2 (fun p => evalPmux p.1 p.2.1 p.2.2)
      (fun t => (evalBitsW nsEnv t w a, evalBitsW nsEnv t (sw * w) b, evalBitsW nsEnv t sw s))
      (fun t => evalBitsW nsEnv t w y)
  | .lut w lutMask a y =>
    let d := timing.combDelay c
    HasCombDelay d.1 d.2 (evalLut lutMask)
      (fun t => evalBitsW nsEnv t w a)
      (fun t => evalBitsW nsEnv t 1 y)
  | .ff w d q =>
    RegTimedValid clk (timing.regTiming c) (fun _ d => d)
      (fun t => evalBitsW nsEnv t w d) (fun t => evalBitsW nsEnv t w q)
  | .dff w _ _ d q =>
    RegTimedValid clk (timing.regTiming c) (fun _ d => d)
      (fun t => evalBitsW nsEnv t w d) (fun t => evalBitsW nsEnv t w q)
  | .dffe w _ enPol _ d en q =>
    RegTimedValid clk (timing.regTiming c) (dffeSpec w enPol).next
      (fun t => (evalBitsW nsEnv t w d, evalBitsW nsEnv t 1 en))
      (fun t => evalBitsW nsEnv t w q)
  | .sdff w _ srstPol srstVal _ d srst q =>
    RegTimedValid clk (timing.regTiming c) (sdffSpec w (BitVec.ofNat w srstVal) srstPol).next
      (fun t => (evalBitsW nsEnv t w d, evalBitsW nsEnv t 1 srst))
      (fun t => evalBitsW nsEnv t w q)
  | .sdffe w _ srstPol enPol srstVal _ d en srst q =>
    RegTimedValid clk (timing.regTiming c)
      (sdffeSpec w (BitVec.ofNat w srstVal) srstPol enPol).next
      (fun t => (evalBitsW nsEnv t w d, evalBitsW nsEnv t 1 en, evalBitsW nsEnv t 1 srst))
      (fun t => evalBitsW nsEnv t w q)
  | .sdffce w _ srstPol enPol srstVal _ d en srst q =>
    RegTimedValid clk (timing.regTiming c)
      (sdffceSpec w (BitVec.ofNat w srstVal) srstPol enPol).next
      (fun t => (evalBitsW nsEnv t w d, evalBitsW nsEnv t 1 en, evalBitsW nsEnv t 1 srst))
      (fun t => evalBitsW nsEnv t w q)
  | .mem width size offset abits initBits wrPorts rdPorts =>
    memTimedValid clk (timing.regTiming c) (timing.memAsyncRdDelay c)
      width size offset abits initBits wrPorts rdPorts nsEnv
  | .unknown _ => True

/-- Layer-3 timed validity of a `YosysModule`: all net `init` attributes hold at tick `0`,
    and every cell satisfies its ns-scale timing contract. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.timedValid (m : YosysModule) (timing : CellTiming)
    (clk : ClockDomain) (nsEnv : NsNetEnv) : Prop :=
  (∀ p ∈ m.inits, nsEnv 0 p.1 = p.2) ∧
  ∀ c ∈ m.cells, cellTimedValid timing clk nsEnv c

/-- Lift any `YosysModule` into a Layer-3 Graphiti `StringModule NsNetEnv` with the exact same
    port names and widths as `YosysModule.toStreamModule`, where every port carries an
    `NsSignal (BitVec p.bits.length)`. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.toTimedModule (m : YosysModule) (timing : CellTiming)
    (clk : ClockDomain) : StringModule NsNetEnv where
  inputs := (m.inputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨NsSignal (BitVec p.bits.length), fun nsEnv tok nsEnv' =>
        nsEnv' = nsEnv ∧ tok = fun t => evalBits nsEnv t p.bits⟩)).toAssocList
  outputs := (m.outputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨NsSignal (BitVec p.bits.length), fun nsEnv tok nsEnv' =>
        nsEnv' = nsEnv ∧ tok = fun t => evalBits nsEnv t p.bits⟩)).toAssocList
  init_state := fun nsEnv => m.timedValid timing clk nsEnv

private theorem assocStateless_of_timedPortMap (ps : List Port) :
    AssocStateless (ps.map fun p =>
      ((↑p.name : InternalPort String),
        (⟨NsSignal (BitVec p.bits.length), fun nsEnv tok nsEnv' =>
          nsEnv' = nsEnv ∧ tok = fun t => evalBits nsEnv t p.bits⟩ : RelIO NsNetEnv))).toAssocList := by
  induction ps with
  | nil => simp [List.toAssocList]
  | cons p ps ih =>
    simp only [List.map_cons, List.toAssocList, AssocStateless]
    refine ⟨by grind, ih⟩

/-- Every Layer-3 timed `YosysModule` is `StatelessIO`, matching Layer-1 `toStreamModule`. -/
instance statelessIO_toTimedModule (m : YosysModule) (timing : CellTiming) (clk : ClockDomain) :
    StatelessIO (m.toTimedModule timing clk) where
  inputs_stateless := stateless_of_assoc _ (assocStateless_of_timedPortMap m.inputPorts)
  outputs_stateless := stateless_of_assoc _ (assocStateless_of_timedPortMap m.outputPorts)

@[simp] theorem syncValid_toTimedModule {m : YosysModule} {timing : CellTiming}
    {clk : ClockDomain} {nsEnv : NsNetEnv} :
    syncValid (m.toTimedModule timing clk) nsEnv ↔ m.timedValid timing clk nsEnv := by
  simp [syncValid, YosysModule.toTimedModule]

/-- Port-level timing stability contract: every cycle `k`, the ns-scale port signal is stable
    at its cycle-`k` sampled value throughout `netWindow clk nt k`. -/
def SyncPortTiming (clk : ClockDomain) (nt : NetTiming) (bits : List Bit)
    (nsEnv : NsNetEnv) : Prop :=
  ∀ k, StableOn (fun t => evalBits nsEnv t bits)
         (evalBits (samplePreEdge clk nsEnv) k bits)
         (netWindow clk nt k).1 (netWindow clk nt k).2

/-- Input timing hypothesis for all data input ports of `m` assigned timing by `inTiming`
    (clock ports return `none` so they are not required to stay constant across edges). -/
def SyncInputsValid (m : YosysModule) (clk : ClockDomain)
    (inTiming : String → Option NetTiming) (nsEnv : NsNetEnv) : Prop :=
  ∀ p ∈ m.inputPorts, ∀ nt, inTiming p.name = some nt →
    SyncPortTiming clk nt p.bits nsEnv

/-- Per-net stability predicate at cycle `k` around `clk.edge k - 1`. -/
def NetStable (clk : ClockDomain) (nt : NetTiming) (nsEnv : NsNetEnv) (k nid : Nat) : Prop :=
  StableOn (fun t => nsEnv t nid) (nsEnv (clk.edge k - 1) nid)
    (netWindow clk nt k).1 (netWindow clk nt k).2

/-! ## Bit-Level ↔ Word-Level Stability Lemmas -/

private theorem clock_edge_pos (clk : ClockDomain) (hFirst : 1 ≤ clk.firstEdge) :
    ∀ k, 1 ≤ clk.edge k := by
  intro k
  induction k with
  | zero => have := clk.first_ge; omega
  | succ j ih => have := clk.period_ge j; omega

private theorem preEdge_in_netWindow (clk : ClockDomain) (nt : NetTiming)
    (hFirst : 1 ≤ clk.firstEdge)
    (hArr0 : nt.arr0 + 1 ≤ clk.firstEdge)
    (hArr : nt.arr + 1 ≤ clk.period) (k : Nat) :
    (netWindow clk nt k).1 ≤ clk.edge k - 1 ∧
    clk.edge k - 1 ≤ (netWindow clk nt k).2 := by
  have hpos := clock_edge_pos clk hFirst k
  cases k with
  | zero =>
    have := clk.first_ge
    simp only [netWindow]
    omega
  | succ j =>
    have := clk.period_ge j
    simp only [netWindow]
    omega

private theorem atEdge_in_netWindow (clk : ClockDomain) (nt : NetTiming)
    (hFirst : 1 ≤ clk.firstEdge)
    (hArr0 : nt.arr0 ≤ clk.firstEdge)
    (hArr : nt.arr ≤ clk.period)
    (hHold : 1 ≤ nt.hold) (k : Nat) :
    (netWindow clk nt k).1 ≤ clk.edge k ∧
    clk.edge k ≤ (netWindow clk nt k).2 := by
  have hpos := clock_edge_pos clk hFirst k
  cases k with
  | zero =>
    have := clk.first_ge
    simp only [netWindow]
    omega
  | succ j =>
    have := clk.period_ge j
    simp only [netWindow]
    omega

/-- Bit-level stability of all `.net` bits in `bits.take w` lifts to word-level stability
    of `evalBitsW`. -/
theorem stableOn_evalBitsW_of_nets {w : Nat} (nsEnv : NsNetEnv) (env : NetEnv)
    (k lo hi : Nat) (bits : List Bit)
    (hbits : ∀ b ∈ bits.take w,
      match b with
      | .zero | .one => True
      | .net nid => StableOn (fun t => nsEnv t nid) (env k nid) lo hi
      | .x | .z => False) :
    StableOn (fun t => evalBitsW nsEnv t w bits) (evalBitsW env k w bits) lo hi := by
  intro t ht1 ht2
  apply BitVec.eq_of_getElem_eq
  intro i hi'
  rw [← BitVec.getLsbD_eq_getElem hi', ← BitVec.getLsbD_eq_getElem hi',
      evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi', decide_true, Bool.true_and]
  by_cases hlen : i < bits.length
  · rw [dif_pos hlen, dif_pos hlen]
    have hmem : bits[i] ∈ bits.take w := by
      have hlt : i < (bits.take w).length := by simp [List.length_take]; omega
      have hget : (bits.take w)[i]'hlt = bits[i] := List.getElem_take
      rw [← hget]
      apply List.getElem_mem hlt
    have hb := hbits bits[i] hmem
    cases hbi : bits[i] with
    | zero | one => simp [evalBit]
    | x | z => simp [hbi] at hb
    | net nid =>
      simp only [hbi] at hb
      simp [evalBit, hb t ht1 ht2]
  · rw [dif_neg hlen, dif_neg hlen]

/-- Word-level stability of `evalBitsW` projects down to every `.net` bit inside width `w`. -/
theorem stableOn_net_of_evalBitsW {w : Nat} (nsEnv : NsNetEnv) (v : BitVec w)
    (lo hi : Nat) (bits : List Bit) (i nid : Nat)
    (hs : StableOn (fun t => evalBitsW nsEnv t w bits) v lo hi)
    (hiw : i < w) (hilen : i < bits.length) (hbit : bits[i] = .net nid) :
    StableOn (fun t => nsEnv t nid) (v.getLsbD i) lo hi := by
  intro t ht1 ht2
  have heq := congrArg (fun bv => bv.getLsbD i) (hs t ht1 ht2)
  rw [evalBitsW_getLsbD] at heq
  simp only [hiw, decide_true, Bool.true_and, dif_pos hilen, hbit, evalBit] at heq
  grind

/-- Word-level stability of `evalBits` (full port width) projects to every `.net` bit in `bits`. -/
theorem stableOn_net_of_evalBits (nsEnv : NsNetEnv) (bits : List Bit)
    (v : BitVec bits.length) (lo hi : Nat) (i nid : Nat)
    (hs : StableOn (fun t => evalBits nsEnv t bits) v lo hi)
    (hilen : i < bits.length) (hbit : bits[i] = .net nid) :
    StableOn (fun t => nsEnv t nid) (v.getLsbD i) lo hi :=
  stableOn_net_of_evalBitsW nsEnv v lo hi bits i nid hs hilen hilen hbit

/-! ## Certificate-Based Multi-FF Path-Specific STA Checker & Generator -/

/-- Per-net STA certificate entry: topological combinational depth `rank` (`0` for primary
    inputs and sequential outputs; `> max input rank` for combinational outputs) and
    path-specific timing window `timing`. -/
structure NetEntry where
  rank   : Nat
  timing : NetTiming
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- STA certificate mapping net-bit IDs to `(rank, NetTiming)`. -/
structure STACert where
  entries : List (Nat × NetEntry)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Look up the STA certificate entry for net-bit `nid`. -/
def STACert.findEntry? (cert : STACert) (nid : Nat) : Option NetEntry :=
  (cert.entries.find? (fun kv => kv.1 == nid)).map Prod.snd

/-- List of `(width, bits)` input operands read by a combinational cell (empty for seq/unknown). -/
def _root_.Graphiti.RTLIL.Json.CellSpec.combInputs : CellSpec → List (Nat × List Bit)
  | .unary _ _ wA _ a _         => [(wA, a)]
  | .binary _ _ _ wA wB _ a b _ => [(wA, a), (wB, b)]
  | .mux w a b s _              => [(w, a), (w, b), (1, s)]
  | .pmux w sw a b s _          => [(w, a), (sw * w, b), (sw, s)]
  | .lut w _ a _                => [(w, a)]
  | _                           => []

/-- Output `(width, bits)` driven by a combinational cell, if any. -/
def _root_.Graphiti.RTLIL.Json.CellSpec.combOutput? : CellSpec → Option (Nat × List Bit)
  | .unary _ _ _ wY _ y       => some (wY, y)
  | .binary _ _ _ _ _ wY _ _ y => some (wY, y)
  | .mux w _ _ _ y            => some (w, y)
  | .pmux w _ _ _ _ y         => some (w, y)
  | .lut _ _ _ y              => some (1, y)
  | _                         => none

/-- Data/control input operands (excluding `clk`) of a sequential register cell. -/
def _root_.Graphiti.RTLIL.Json.CellSpec.regInputs : CellSpec → List (Nat × List Bit)
  | .ff w d _                  => [(w, d)]
  | .dff w _ _ d _             => [(w, d)]
  | .dffe w _ _ _ d en _       => [(w, d), (1, en)]
  | .sdff w _ _ _ _ d srst _   => [(w, d), (1, srst)]
  | .sdffe w _ _ _ _ _ d en srst _ => [(w, d), (1, en), (1, srst)]
  | .sdffce w _ _ _ _ _ d en srst _ => [(w, d), (1, en), (1, srst)]
  | _                          => []

/-- Output `(width, bits)` driven by a sequential register cell, if any. -/
def _root_.Graphiti.RTLIL.Json.CellSpec.regOutput? : CellSpec → Option (Nat × List Bit)
  | .ff w _ q                   => some (w, q)
  | .dff w _ _ _ q              => some (w, q)
  | .dffe w _ _ _ _ _ q         => some (w, q)
  | .sdff w _ _ _ _ _ _ q       => some (w, q)
  | .sdffe w _ _ _ _ _ _ _ _ q  => some (w, q)
  | .sdffce w _ _ _ _ _ _ _ _ q => some (w, q)
  | _                           => none

/-- Check whether `.net nid` occurs within the first `w` bits of `bits`. -/
def netInBitsW (w : Nat) (bits : List Bit) (nid : Nat) : Bool :=
  (bits.take w).any (fun b => decide (b = .net nid))

/-- Check that every bit in `bits.take w` is a constant (`.zero`/`.one`) or a certified `.net`
    satisfying `pred`. -/
def bitsAllCert (cert : STACert) (w : Nat) (bits : List Bit) (pred : NetEntry → Bool) : Bool :=
  (bits.take w).all fun b =>
    match b with
    | .zero | .one => true
    | .net nid =>
      match cert.findEntry? nid with
      | some e => pred e
      | none   => false
    | .x | .z => false

/-- Check that every input operand `(w, bits)` in `ops` satisfies `bitsAllCert`. -/
def opsAllCert (cert : STACert) (ops : List (Nat × List Bit)) (pred : NetEntry → Bool) : Bool :=
  ops.all fun op => bitsAllCert cert op.1 op.2 pred

/-- Decidable check that `nid` (with rank-0 entry `e`) is driven by a primary input port
    with compatible `inTiming`. -/
def isInputDriven (m : YosysModule) (inTiming : String → Option NetTiming)
    (nid : Nat) (e : NetEntry) : Bool :=
  m.inputPorts.any fun p =>
    match inTiming p.name with
    | some nt =>
      p.bits.any (fun b => decide (b = .net nid)) &&
      decide (nt.arr0 ≤ e.timing.arr0) &&
      decide (nt.arr ≤ e.timing.arr) &&
      decide (e.timing.hold ≤ nt.hold)
    | none => false

/-- Decidable check that `nid` (with rank-0 entry `e`) is driven by a sequential cell output
    (FF or sync memory read port) with compatible `regTiming`. -/
def isRegDriven (m : YosysModule) (timing : CellTiming) (nid : Nat) (e : NetEntry) : Bool :=
  m.cells.any fun c =>
    let rt := timing.regTiming c
    match c.spec.regOutput? with
    | some (w, q) =>
      netInBitsW w q nid &&
      decide (rt.tCqMax ≤ e.timing.arr) &&
      decide (e.timing.hold ≤ rt.holdQ)
    | none =>
      match c.spec with
      | .mem width _ _ _ _ _ rdPorts =>
        rdPorts.any fun rp =>
          rp.clkEnable &&
          netInBitsW width rp.dataBits nid &&
          decide (rt.tCqMax ≤ e.timing.arr) &&
          decide (e.timing.hold ≤ rt.holdQ)
      | _ => false

/-- Decidable check that `nid` (with rank `> 0` entry `e`) is driven by a combinational cell
    (or async memory read port) whose inputs have strictly smaller rank and propagate within
    `e.timing`. -/
def isCombDriven (m : YosysModule) (timing : CellTiming) (cert : STACert)
    (nid : Nat) (e : NetEntry) : Bool :=
  m.cells.any fun c =>
    match c.spec.combOutput? with
    | some (wY, y) =>
      let d := timing.combDelay c
      netInBitsW wY y nid &&
      decide (d.2 ≤ e.timing.arr0) &&
      decide (d.2 ≤ e.timing.arr) &&
      opsAllCert cert c.spec.combInputs fun eIn =>
        decide (eIn.rank < e.rank) &&
        decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
        decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
        decide (e.timing.hold ≤ eIn.timing.hold + d.1)
    | none =>
      match c.spec with
      | .mem width _ _ abits _ _ rdPorts =>
        let rt := timing.regTiming c
        let d := timing.memAsyncRdDelay c
        rdPorts.any fun rp =>
          !rp.clkEnable &&
          netInBitsW width rp.dataBits nid &&
          decide (d.2 ≤ e.timing.arr0) &&
          decide (rt.tCqMax + d.2 ≤ e.timing.arr) &&
          decide (e.timing.hold ≤ rt.holdQ + d.1) &&
          bitsAllCert cert abits rp.addrBits fun eIn =>
            decide (eIn.rank < e.rank) &&
            decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
            decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
            decide (e.timing.hold ≤ eIn.timing.hold + d.1)
      | _ => false

/-- Decidable STA check for a single cell `c` against clock bounds `(firstEdge, period)`. -/
def checkCellSTA (timing : CellTiming) (firstEdge period : Nat) (cert : STACert)
    (c : Cell) : Bool :=
  match c.spec.combOutput? with
  | some _ =>
    let d := timing.combDelay c
    decide (d.2 + 1 ≤ firstEdge) &&
    decide (d.2 + 1 ≤ period) &&
    opsAllCert cert c.spec.combInputs fun eIn =>
      decide (eIn.timing.arr0 + d.2 + 1 ≤ firstEdge) &&
      decide (eIn.timing.arr + d.2 + 1 ≤ period)
  | none =>
    match c.spec.regOutput? with
    | some _ =>
      let rt := timing.regTiming c
      decide (rt.tCqMax + 1 ≤ period) &&
      decide (rt.tSu ≤ firstEdge) &&
      decide (rt.tSu ≤ period) &&
      opsAllCert cert c.spec.regInputs fun eIn =>
        decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
        decide (eIn.timing.arr + rt.tSu ≤ period) &&
        decide (rt.tHd + 1 ≤ eIn.timing.hold)
    | none =>
      match c.spec with
      | .mem width _ _ abits _ wrPorts rdPorts =>
        let rt := timing.regTiming c
        let d := timing.memAsyncRdDelay c
        let wrOk := wrPorts.all fun wp =>
          opsAllCert cert [(abits, wp.addrBits), (width, wp.dataBits), (width, wp.enBits)] fun eIn =>
            decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
            decide (eIn.timing.arr + rt.tSu ≤ period) &&
            decide (rt.tHd + 1 ≤ eIn.timing.hold)
        let rdOk := rdPorts.all fun rp =>
          if rp.clkEnable then
            opsAllCert cert [(abits, rp.addrBits), (1, rp.enBits), (1, rp.srstBits)] fun eIn =>
              decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
              decide (eIn.timing.arr + rt.tSu ≤ period) &&
              decide (rt.tHd + 1 ≤ eIn.timing.hold)
          else
            decide (d.2 + 1 ≤ firstEdge) &&
            decide (rt.tCqMax + d.2 + 1 ≤ period) &&
            bitsAllCert cert abits rp.addrBits fun eIn =>
              decide (eIn.timing.arr0 + d.2 + 1 ≤ firstEdge) &&
              decide (eIn.timing.arr + d.2 + 1 ≤ period)
        decide (rt.tCqMax + 1 ≤ period) &&
        decide (rt.tSu ≤ firstEdge) &&
        decide (rt.tSu ≤ period) &&
        wrOk && rdOk
      | _ => true

/-- **Decidable netlist-wide STA checker** for any `YosysModule`.
    Independent of the concrete `ClockDomain` waveform (only checks `firstEdge` and `period`),
    so concrete Yosys JSON circuits close STA by `decide`. -/
def checkSTA (m : YosysModule) (timing : CellTiming) (firstEdge period : Nat)
    (inTiming : String → Option NetTiming) (cert : STACert) : Bool :=
  decide (1 ≤ firstEdge) &&
  -- Every certified net has a valid pre-edge window and a valid driver
  (cert.entries.all fun kv =>
    let nid := kv.1
    let e := kv.2
    decide (e.timing.arr0 + 1 ≤ firstEdge) &&
    decide (e.timing.arr + 1 ≤ period) &&
    if e.rank == 0 then
      isInputDriven m inTiming nid e || isRegDriven m timing nid e
    else
      isCombDriven m timing cert nid e) &&
  -- Every cell satisfies its combinational arrival or FF setup/hold timing
  (m.cells.all fun c => checkCellSTA timing firstEdge period cert c) &&
  -- Every power-on initialized net is certified with `arr0 = 0`
  (m.inits.all fun kv =>
    match cert.findEntry? kv.1 with
    | some e => e.timing.arr0 == 0
    | none   => false)

/-- Check that every certified net has `hold ≥ 1` (so sampling at `clk.edge k` directly equals
    sampling at `clk.edge k - 1`). -/
def checkAllHoldGe1 (cert : STACert) : Bool :=
  cert.entries.all fun kv => decide (1 ≤ kv.2.timing.hold)

/-- Check that all bits of port `bits` are certified (or constants) within `outNt`. -/
def checkPortTiming (cert : STACert) (bits : List Bit) (outNt : NetTiming) : Bool :=
  bitsAllCert cert bits.length bits fun e =>
    decide (e.timing.arr0 ≤ outNt.arr0) &&
    decide (e.timing.arr ≤ outNt.arr) &&
    decide (outNt.hold ≤ e.timing.hold)

/-! ## Untrusted Automatic STA Certificate Generator (`computeSTA`) -/

private def upsertEntry (entries : List (Nat × NetEntry)) (nid : Nat) (e : NetEntry) :
    List (Nat × NetEntry) :=
  if entries.any (fun kv => kv.1 == nid) then entries else (nid, e) :: entries

private def addBitsW (entries : List (Nat × NetEntry)) (w : Nat) (bits : List Bit)
    (e : NetEntry) : List (Nat × NetEntry) :=
  (bits.take w).foldl (fun acc b =>
    match b with
    | .net nid => upsertEntry acc nid e
    | _        => acc) entries

private def opsNetIds (ops : List (Nat × List Bit)) : List Nat :=
  ops.flatMap fun op =>
    (op.2.take op.1).filterMap fun b =>
      match b with
      | .net nid => some nid
      | _        => none

private def lookupEntry? (entries : List (Nat × NetEntry)) (nid : Nat) : Option NetEntry :=
  (entries.find? (fun kv => kv.1 == nid)).map Prod.snd

private def computeCombEntry? (entries : List (Nat × NetEntry)) (defaultHold : Nat)
    (dMin dMax : Nat) (inNids : List Nat) : Option NetEntry :=
  match inNids with
  | [] => some ⟨1, ⟨dMax, dMax, defaultHold⟩⟩
  | _  =>
    let resolved := inNids.filterMap (lookupEntry? entries)
    if resolved.length == inNids.length then
      let maxRank := resolved.foldl (fun acc e => max acc e.rank) 0
      let maxArr0 := resolved.foldl (fun acc e => max acc e.timing.arr0) 0
      let maxArr  := resolved.foldl (fun acc e => max acc e.timing.arr) 0
      let minHold := match resolved with
        | [] => defaultHold
        | e0 :: es => es.foldl (fun acc e => min acc e.timing.hold) e0.timing.hold
      some ⟨maxRank + 1, ⟨maxArr0 + dMax, maxArr + dMax, minHold + dMin⟩⟩
    else none

/-- Automatically compute a path-specific `STACert` for any `YosysModule` by seeding primary
    inputs and register outputs at rank `0` and iterating topological relaxation across
    combinational cells (and async memory read ports). Verified independently by `checkSTA`. -/
def computeSTA (m : YosysModule) (timing : CellTiming)
    (inTiming : String → Option NetTiming) (defaultHold : Nat := 100) : STACert :=
  -- Seed rank-0 primary data inputs
  let s0 : List (Nat × NetEntry) :=
    m.inputPorts.foldl (fun acc p =>
      match inTiming p.name with
      | some nt => addBitsW acc p.bits.length p.bits ⟨0, nt⟩
      | none    => acc) []
  -- Seed rank-0 sequential outputs (FFs and sync memory read ports)
  let s1 : List (Nat × NetEntry) :=
    m.cells.foldl (fun acc c =>
      let rt := timing.regTiming c
      match c.spec.regOutput? with
      | some (w, q) => addBitsW acc w q ⟨0, ⟨0, rt.tCqMax, rt.holdQ⟩⟩
      | none =>
        match c.spec with
        | .mem width _ _ _ _ _ rdPorts =>
          rdPorts.foldl (fun acc' rp =>
            if rp.clkEnable then
              addBitsW acc' width rp.dataBits ⟨0, ⟨0, rt.tCqMax, rt.holdQ⟩⟩
            else acc') acc
        | _ => acc) s0
  -- Topological relaxation over combinational cells (`m.cells.length` rounds suffice for any DAG)
  let final := (List.range m.cells.length).foldl (fun acc _ =>
    m.cells.foldl (fun acc' c =>
      match c.spec.combOutput? with
      | some (wY, y) =>
        let d := timing.combDelay c
        match computeCombEntry? acc' defaultHold d.1 d.2 (opsNetIds c.spec.combInputs) with
        | some eOut => addBitsW acc' wY y eOut
        | none      => acc'
      | none =>
        match c.spec with
        | .mem width _ _ abits _ _ rdPorts =>
          let rt := timing.regTiming c
          let d := timing.memAsyncRdDelay c
          rdPorts.foldl (fun acc'' rp =>
            if !rp.clkEnable then
              let addrNids := opsNetIds [(abits, rp.addrBits)]
              match computeCombEntry? acc'' defaultHold d.1 d.2 addrNids with
              | some eOut =>
                let eMem : NetEntry :=
                  ⟨eOut.rank, ⟨eOut.timing.arr0, max (rt.tCqMax + d.2) eOut.timing.arr,
                               min (rt.holdQ + d.1) eOut.timing.hold⟩⟩
                addBitsW acc'' width rp.dataBits eMem
              | none => acc''
            else acc'') acc'
        | _ => acc') acc) s1
  ⟨final⟩

/-- Evaluate a `STACert` term (typically `computeSTA ...`) at elaboration time into a plain
    kernel-reducible literal `STACert`, mirroring `yosys_eval%`. Soundness still relies solely
    on the kernel-checked `checkSTA ... = true` proof (no `native_decide`). -/
syntax (name := staCertEvalTerm) "sta_cert_eval% " term : term

open Lean Elab Term Meta in
@[term_elab staCertEvalTerm]
def elabSTACertEval : TermElab
  | `(sta_cert_eval% $t:term), _ => do
    let e ← elabTerm t (some (mkConst ``STACert))
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let cert ← unsafe evalExpr STACert (mkConst ``STACert) e
    return toExpr cert
  | _, _ => throwUnsupportedSyntax

/-- Compute the tightest output `NetTiming` for a named port of `m` from a computed `STACert`. -/
def computePortTiming (m : YosysModule) (cert : STACert) (portName : String)
    (defaultHold : Nat := 100) : NetTiming :=
  let bits := m.portBits portName
  let entries := bits.filterMap fun b =>
    match b with
    | .net nid => cert.findEntry? nid
    | _        => none
  let maxArr0 := entries.foldl (fun acc e => max acc e.timing.arr0) 0
  let maxArr  := entries.foldl (fun acc e => max acc e.timing.arr) 0
  let minHold := match entries with
    | []       => defaultHold
    | e0 :: es => es.foldl (fun acc e => min acc e.timing.hold) e0.timing.hold
  ⟨maxArr0, maxArr, minHold⟩

/-! ## General Multi-FF STA Abstraction Theorem (Bridge 2 at Graph Level) -/

private theorem netInBitsW_iff {w : Nat} {bits : List Bit} {nid : Nat} :
    netInBitsW w bits nid = true ↔
      ∃ i, i < w ∧ ∃ hlen : i < bits.length, bits[i] = .net nid := by
  simp only [netInBitsW, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨b, hmem, rfl⟩
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hlt, hget⟩ := hmem
    have hiw : i < w := by simp [List.length_take] at hlt; omega
    have hilen : i < bits.length := by simp [List.length_take] at hlt; omega
    rw [List.getElem_take] at hget
    refine ⟨i, hiw, hilen, hget⟩
  · rintro ⟨i, hiw, hilen, hget⟩
    have hlt : i < (bits.take w).length := by simp [List.length_take]; omega
    refine ⟨(bits.take w)[i]'hlt, List.getElem_mem hlt, ?_⟩
    rw [List.getElem_take, hget]

private theorem stableOn_of_bitsAllCert {cert : STACert} {clk : ClockDomain} {nsEnv : NsNetEnv}
    {w k lo hi : Nat} {bits : List Bit} {pred : NetEntry → Bool}
    (hcert : bitsAllCert cert w bits pred = true)
    (hstab : ∀ nid e, cert.findEntry? nid = some e → pred e = true →
      NetStable clk e.timing nsEnv k nid ∧
      lo ≥ (netWindow clk e.timing k).1 ∧
      hi ≤ (netWindow clk e.timing k).2) :
    StableOn (fun t => evalBitsW nsEnv t w bits)
      (evalBitsW (samplePreEdge clk nsEnv) k w bits) lo hi := by
  apply stableOn_evalBitsW_of_nets
  intro b hb
  simp only [bitsAllCert, List.all_eq_true] at hcert
  have hcb := hcert b hb
  cases b with
  | zero | one => trivial
  | x | z => simp at hcb
  | net nid =>
    cases hfind : cert.findEntry? nid with
    | none => simp [hfind] at hcb
    | some e =>
      simp only [hfind] at hcb
      obtain ⟨hns, hlo, hhi⟩ := hstab nid e hfind hcb
      apply StableOn.mono hns hlo hhi

private theorem StableOn.pairSame {α β : Type} {s₁ : NsSignal α} {s₂ : NsSignal β}
    {v₁ : α} {v₂ : β} {lo hi : Nat}
    (h₁ : StableOn s₁ v₁ lo hi) (h₂ : StableOn s₂ v₂ lo hi) :
    StableOn (fun t => (s₁ t, s₂ t)) (v₁, v₂) lo hi := by
  intro t ht1 ht2
  have e1 := h₁ t ht1 ht2
  have e2 := h₂ t ht1 ht2
  grind

private theorem evalBitsNat_samplePreEdge (clk : ClockDomain) (nsEnv : NsNetEnv)
    (k : Nat) (bits : List Bit) :
    evalBitsNat nsEnv (clk.edge k - 1) bits = evalBitsNat (samplePreEdge clk nsEnv) k bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [evalBitsNat, evalBit, samplePreEdge, ih] <;> rfl

private theorem evalBitsW_samplePreEdge (clk : ClockDomain) (nsEnv : NsNetEnv)
    (k w : Nat) (bits : List Bit) :
    evalBitsW nsEnv (clk.edge k - 1) w bits = evalBitsW (samplePreEdge clk nsEnv) k w bits := by
  simp [evalBitsW, evalBitsNat_samplePreEdge]

private theorem findEntry?_mem {cert : STACert} {nid : Nat} {e : NetEntry}
    (h : cert.findEntry? nid = some e) :
    (nid, e) ∈ cert.entries := by
  simp only [STACert.findEntry?, Option.map_eq_some_iff] at h
  obtain ⟨⟨nid', e'⟩, hfind, rfl⟩ := h
  have hmem := List.mem_of_find?_eq_some hfind
  have heq := List.find?_some hfind
  simp only [beq_iff_eq] at heq
  subst heq
  simpa using hmem

@[simp] private def combLo (clk : ClockDomain) (target : NetTiming) (dMax : Nat) : Nat → Nat
  | 0     => target.arr0 - dMax
  | j + 1 => clk.edge j + (target.arr - dMax)

private theorem stableOn_evalBitsW_comb_of_cert {cert : STACert} {clk : ClockDomain}
    {nsEnv : NsNetEnv} {w k lo hi : Nat} {bits : List Bit}
    (hcert : bitsAllCert cert w bits (fun eIn =>
      decide ((netWindow clk eIn.timing k).1 ≤ lo) &&
      decide (hi ≤ (netWindow clk eIn.timing k).2)) = true)
    (hAll : ∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) :
    StableOn (fun t => evalBitsW nsEnv t w bits)
      (evalBitsW (samplePreEdge clk nsEnv) k w bits) lo hi := by
  apply stableOn_of_bitsAllCert hcert
  intro nid e hfind hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  refine ⟨hAll nid e hfind, hpred.1, hpred.2⟩

/-- Helper: given `NetStable` for all certified nets with `rank < r`, any input list of a
    combinational cell `c` whose inputs satisfy `opsAllCert` with `eIn.rank < r` and arrival/hold
    bounds gives `StableOn` on the target window `[lo, hi]`. -/
private theorem stableOn_combOperand_of_rank {cert : STACert} {clk : ClockDomain}
    {nsEnv : NsNetEnv} {w k r : Nat} {bits : List Bit} {dMin dMax : Nat}
    {target : NetTiming}
    (hcert : bitsAllCert cert w bits (fun eIn =>
      decide (eIn.rank < r) &&
      decide (eIn.timing.arr0 + dMax ≤ target.arr0) &&
      decide (eIn.timing.arr + dMax ≤ target.arr) &&
      decide (target.hold ≤ eIn.timing.hold + dMin)) = true)
    (hRank : ∀ nid e, cert.findEntry? nid = some e → e.rank < r →
      NetStable clk e.timing nsEnv k nid) :
    StableOn (fun t => evalBitsW nsEnv t w bits)
      (evalBitsW (samplePreEdge clk nsEnv) k w bits)
      (combLo clk target dMax k)
      ((clk.edge k - 1) + (target.hold - dMin)) := by
  apply stableOn_of_bitsAllCert hcert
  intro nid e hfind hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨⟨⟨hr, ha0⟩, ha⟩, hh⟩ := hpred
  refine ⟨hRank nid e hfind hr, ?_, ?_⟩
  · cases k with
    | zero => simp [netWindow, combLo]; omega
    | succ j => simp [netWindow, combLo]; omega
  · cases k with
    | zero => simp [netWindow]; omega
    | succ j => simp [netWindow]; omega

private theorem stableOn_combCell_at_preEdge {cert : STACert} {clk : ClockDomain}
    {nsEnv : NsNetEnv} {w k dMax : Nat} {bits : List Bit}
    (hFirst : 1 ≤ clk.firstEdge)
    (hcert : bitsAllCert cert w bits (fun eIn =>
      decide (eIn.timing.arr0 + dMax + 1 ≤ clk.firstEdge) &&
      decide (eIn.timing.arr + dMax + 1 ≤ clk.period)) = true)
    (hAll : ∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) :
    StableOn (fun t => evalBitsW nsEnv t w bits)
      (evalBitsW (samplePreEdge clk nsEnv) k w bits)
      (clk.edge k - 1 - dMax) (clk.edge k - 1) := by
  apply stableOn_of_bitsAllCert hcert
  intro nid e hfind hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  have hpos := clock_edge_pos clk hFirst k
  refine ⟨hAll nid e hfind, ?_, ?_⟩
  · cases k with
    | zero => have := clk.first_ge; simp [netWindow]; omega
    | succ j => have := clk.period_ge j; simp [netWindow]; omega
  · cases k with
    | zero => simp [netWindow]
    | succ j => simp [netWindow]

private theorem stableOn_regOperand_of_all {cert : STACert} {clk : ClockDomain}
    {nsEnv : NsNetEnv} {w k : Nat} {bits : List Bit} {rt : RegTiming}
    (hFirst : 1 ≤ clk.firstEdge)
    (hcert : bitsAllCert cert w bits (fun eIn =>
      decide (eIn.timing.arr0 + rt.tSu ≤ clk.firstEdge) &&
      decide (eIn.timing.arr + rt.tSu ≤ clk.period) &&
      decide (rt.tHd + 1 ≤ eIn.timing.hold)) = true)
    (hAll : ∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) :
    StableOn (fun t => evalBitsW nsEnv t w bits)
      (evalBitsW (samplePreEdge clk nsEnv) k w bits)
      (clk.edge k - rt.tSu) (clk.edge k + rt.tHd) := by
  apply stableOn_of_bitsAllCert hcert
  intro nid e hfind hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨⟨ha0, ha⟩, hh⟩ := hpred
  have hpos := clock_edge_pos clk hFirst k
  refine ⟨hAll nid e hfind, ?_, ?_⟩
  · cases k with
    | zero => have := clk.first_ge; simp [netWindow]; omega
    | succ j => have := clk.period_ge j; simp [netWindow]; omega
  · cases k with
    | zero => simp [netWindow]; omega
    | succ j => simp [netWindow]; omega

/-- Helper: lift `bitsAllCert` from concrete clock spec `(firstEdge, period)` to any
    `ClockDomain` with `firstEdge ≤ clk.firstEdge` and `period ≤ clk.period`. -/
private theorem bitsAllCert_mono {cert : STACert} {w : Nat} {bits : List Bit}
    {p q : NetEntry → Bool}
    (h : bitsAllCert cert w bits p = true)
    (himp : ∀ e, p e = true → q e = true) :
    bitsAllCert cert w bits q = true := by
  simp only [bitsAllCert, List.all_eq_true] at h ⊢
  intro b hb
  have hcb := h b hb
  cases b with
  | zero | one => simp
  | x | z => simp at hcb
  | net nid =>
    cases hfind : cert.findEntry? nid with
    | none => simp [hfind] at hcb
    | some e =>
      simp only [hfind] at hcb ⊢
      apply himp e hcb

private theorem netStable_of_word_stable {clk : ClockDomain} {nt : NetTiming}
    {nsEnv : NsNetEnv} {k w i nid : Nat} {bits : List Bit} {v : BitVec w}
    (hFirst : 1 ≤ clk.firstEdge)
    (hArr0 : nt.arr0 + 1 ≤ clk.firstEdge)
    (hArr : nt.arr + 1 ≤ clk.period)
    (hs : StableOn (fun t => evalBitsW nsEnv t w bits) v
            (netWindow clk nt k).1 (netWindow clk nt k).2)
    (hiw : i < w) (hilen : i < bits.length) (hbit : bits[i] = .net nid) :
    NetStable clk nt nsEnv k nid := by
  have hbitStab := stableOn_net_of_evalBitsW nsEnv v _ _ bits i nid hs hiw hilen hbit
  have hpre := preEdge_in_netWindow clk nt hFirst hArr0 hArr k
  have hval : nsEnv (clk.edge k - 1) nid = v.getLsbD i := hbitStab (clk.edge k - 1) hpre.1 hpre.2
  rw [NetStable, hval]
  simpa using hbitStab

private theorem eval_comb_cell_step {cert : STACert} {timing : CellTiming} {clk : ClockDomain}
    {nsEnv : NsNetEnv} {k r : Nat} {e : NetEntry} {c : Cell}
    (hFirst : 1 ≤ clk.firstEdge)
    (hArr0 : e.timing.arr0 + 1 ≤ clk.firstEdge)
    (hArr : e.timing.arr + 1 ≤ clk.period)
    (hcell : cellTimedValid timing clk nsEnv c)
    (hRank : ∀ nid' e', cert.findEntry? nid' = some e' → e'.rank < r →
      NetStable clk e'.timing nsEnv k nid')
    {wY : Nat} {y : List Bit} (hout : c.spec.combOutput? = some (wY, y))
    (hd0 : (timing.combDelay c).2 ≤ e.timing.arr0)
    (hd1 : (timing.combDelay c).2 ≤ e.timing.arr)
    (hops : opsAllCert cert c.spec.combInputs (fun eIn =>
      decide (eIn.rank < r) &&
      decide (eIn.timing.arr0 + (timing.combDelay c).2 ≤ e.timing.arr0) &&
      decide (eIn.timing.arr + (timing.combDelay c).2 ≤ e.timing.arr) &&
      decide (e.timing.hold ≤ eIn.timing.hold + (timing.combDelay c).1)) = true) :
    ∃ v : BitVec wY,
      StableOn (fun t => evalBitsW nsEnv t wY y) v
        (netWindow clk e.timing k).1 (netWindow clk e.timing k).2 := by
  let d := timing.combDelay c
  have hwin : ∀ lo hi,
      lo = combLo clk e.timing d.2 k →
      hi = (clk.edge k - 1) + (e.timing.hold - d.1) →
      lo + d.2 ≤ (netWindow clk e.timing k).1 ∧
      (netWindow clk e.timing k).2 ≤ hi + d.1 := by
    intro lo hi hlo hhi
    dsimp only [d] at hlo hhi ⊢
    cases k with
    | zero => simp [netWindow, combLo] at hlo hhi ⊢; omega
    | succ j => simp [netWindow, combLo] at hlo hhi ⊢; omega
  cases hspec : c.spec with
  | unary op aS wA wY' a y' =>
    simp only [hspec, CellSpec.combOutput?, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    simp only [hspec, CellSpec.combInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true] at hops
    simp only [cellTimedValid, hspec] at hcell
    have ha := stableOn_combOperand_of_rank hops hRank
    have hy := hcell _ _ _ ha
    have hw := hwin _ _ rfl rfl
    refine ⟨_, StableOn.mono hy hw.1 hw.2⟩
  | binary op aS bS wA wB wY' a b y' =>
    simp only [hspec, CellSpec.combOutput?, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    simp only [hspec, CellSpec.combInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hops
    simp only [cellTimedValid, hspec] at hcell
    have ha := stableOn_combOperand_of_rank hops.1 hRank
    have hb := stableOn_combOperand_of_rank hops.2 hRank
    have hab := StableOn.pairSame ha hb
    have hy := hcell _ _ _ hab
    have hw := hwin _ _ rfl rfl
    refine ⟨_, StableOn.mono hy hw.1 hw.2⟩
  | mux w a b s y' =>
    simp only [hspec, CellSpec.combOutput?, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    simp only [hspec, CellSpec.combInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hops
    simp only [cellTimedValid, hspec] at hcell
    have ha := stableOn_combOperand_of_rank hops.1 hRank
    have hb := stableOn_combOperand_of_rank hops.2.1 hRank
    have hs := stableOn_combOperand_of_rank hops.2.2 hRank
    have habs := StableOn.pairSame ha (StableOn.pairSame hb hs)
    have hy := hcell _ _ _ habs
    have hw := hwin _ _ rfl rfl
    refine ⟨_, StableOn.mono hy hw.1 hw.2⟩
  | pmux w sw a b s y' =>
    simp only [hspec, CellSpec.combOutput?, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    simp only [hspec, CellSpec.combInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
      Bool.and_eq_true] at hops
    simp only [cellTimedValid, hspec] at hcell
    have ha := stableOn_combOperand_of_rank hops.1 hRank
    have hb := stableOn_combOperand_of_rank hops.2.1 hRank
    have hs := stableOn_combOperand_of_rank hops.2.2 hRank
    have habs := StableOn.pairSame ha (StableOn.pairSame hb hs)
    have hy := hcell _ _ _ habs
    have hw := hwin _ _ rfl rfl
    refine ⟨_, StableOn.mono hy hw.1 hw.2⟩
  | lut w lutMask a y' =>
    simp only [hspec, CellSpec.combOutput?, Option.some.injEq, Prod.mk.injEq] at hout
    obtain ⟨rfl, rfl⟩ := hout
    simp only [hspec, CellSpec.combInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true] at hops
    simp only [cellTimedValid, hspec] at hcell
    have ha := stableOn_combOperand_of_rank hops hRank
    have hy := hcell _ _ _ ha
    have hw := hwin _ _ rfl rfl
    refine ⟨_, StableOn.mono hy hw.1 hw.2⟩
  | ff _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _ | sdff _ _ _ _ _ _ _ _
  | sdffe _ _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _ _ | mem _ _ _ _ _ _ _ | unknown _ =>
    simp [hspec, CellSpec.combOutput?] at hout

@[simp] private def regLo (clk : ClockDomain) (tCqMax : Nat) : Nat → Nat
  | 0     => 0
  | j + 1 => clk.edge j + tCqMax

/-- **General Graph-Level Static Timing Abstraction Theorem (Gaps 1 & 2):**
    For any `YosysModule` `m` (arbitrary multi-FF netlist, combinational DAGs, bit-slicing,
    memories, and combinational outputs), if:
    1. `checkSTA m timing firstEdge period inTiming cert = true` (proved by `decide`!),
    2. `clk` meets `firstEdge ≤ clk.firstEdge` and `period ≤ clk.period`,
    3. `nsEnv` is a valid Layer-3 ns-scale execution (`m.timedValid timing clk nsEnv`), and
    4. data input ports satisfy `SyncInputsValid m clk inTiming nsEnv`,

    then:
    - Every certified net `nid` satisfies `NetStable clk e.timing nsEnv k nid` at every cycle `k`,
    - **Layer-1 Soundness:** sampling every net at `clk.edge k - 1` produces a valid Layer-1
      `NetEnv` (`m.valid (samplePreEdge clk nsEnv)`). -/
theorem yosys_sta_abstraction
    (m : YosysModule) (timing : CellTiming) (clk : ClockDomain)
    {firstEdge period : Nat}
    (inTiming : String → Option NetTiming) (cert : STACert)
    (nsEnv : NsNetEnv)
    (hSTA : checkSTA m timing firstEdge period inTiming cert = true)
    (hFirstLe : firstEdge ≤ clk.firstEdge)
    (hPerLe : period ≤ clk.period)
    (hTimed : m.timedValid timing clk nsEnv)
    (hInputs : SyncInputsValid m clk inTiming nsEnv) :
    (∀ k nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) ∧
    m.valid (samplePreEdge clk nsEnv) := by
  simp only [checkSTA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hSTA
  obtain ⟨⟨⟨hFirst1, hEntries⟩, hCells⟩, hInits⟩ := hSTA
  have hClkFirst1 : 1 ≤ clk.firstEdge := by omega
  -- Helper: extract per-entry properties from `cert.findEntry? nid = some e`
  have hEntryProp : ∀ nid e, cert.findEntry? nid = some e →
      (e.timing.arr0 + 1 ≤ clk.firstEdge) ∧
      (e.timing.arr + 1 ≤ clk.period) ∧
      (if e.rank == 0 then
         isInputDriven m inTiming nid e = true ∨ isRegDriven m timing nid e = true
       else
         isCombDriven m timing cert nid e = true) := by
    intro nid e hfind
    have hmem := findEntry?_mem hfind
    have hp := hEntries (nid, e) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    refine ⟨by omega, by omega, ?_⟩
    cases hr0 : (e.rank == 0)
    · simp only [hr0, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      simpa using hp.2
    · simp only [hr0, ↓reduceIte, Bool.or_eq_true] at hp ⊢
      simpa using hp.2
  -- Helper: rank-0 nets + inductive combinational DAG closure at a fixed cycle `k`
  have hCombClosure : ∀ k,
      (∀ c ∈ m.cells,
        match c.spec with
        | .mem width size offset abits initBits wrPorts rdPorts =>
          ∃ mem : Nat → MemArray width, ∃ memNs : NsSignal (MemArray width),
            StableOn memNs (mem k)
              (regLo clk (timing.regTiming c).tCqMax k)
              ((clk.edge k - 1) + (timing.regTiming c).holdQ) ∧
            ∀ rp ∈ rdPorts, !rp.clkEnable →
              HasCombDelay (timing.memAsyncRdDelay c).1 (timing.memAsyncRdDelay c).2
                (fun p : MemArray width × BitVec abits => p.1 p.2.toNat)
                (fun t => (memNs t, evalBitsW nsEnv t abits rp.addrBits))
                (fun t => evalBitsW nsEnv t width rp.dataBits)
        | _ => True) →
      (∀ nid e, cert.findEntry? nid = some e → e.rank = 0 → NetStable clk e.timing nsEnv k nid) →
      (∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) := by
    intro k hMemK hRank0 nid e hfind
    suffices hStrong : ∀ r nid' e', cert.findEntry? nid' = some e' → e'.rank ≤ r →
        NetStable clk e'.timing nsEnv k nid' from
      hStrong e.rank nid e hfind (Nat.le_refl _)
    intro r
    induction r with
    | zero =>
      intro nid' e' hfind' hr
      apply hRank0 nid' e' hfind' (by omega)
    | succ r ih =>
      intro nid' e' hfind' hr
      by_cases hle : e'.rank ≤ r
      · apply ih nid' e' hfind' hle
      · have hgt : e'.rank ≠ 0 := by omega
        obtain ⟨ha0, ha, hdriv⟩ := hEntryProp nid' e' hfind'
        have hbeq : (e'.rank == 0) = false := beq_false_of_ne hgt
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hdriv
        simp only [isCombDriven, List.any_eq_true] at hdriv
        obtain ⟨c, hcmem, hcdriv⟩ := hdriv
        have hRankLt : ∀ n'' e'', cert.findEntry? n'' = some e'' → e''.rank < e'.rank →
            NetStable clk e''.timing nsEnv k n'' := by
          intro n'' e'' hf'' hlt
          apply ih n'' e'' hf'' (by omega)
        cases hout : c.spec.combOutput? with
        | some wy =>
          obtain ⟨wY, y⟩ := wy
          simp only [hout, Bool.and_eq_true, decide_eq_true_eq] at hcdriv
          obtain ⟨⟨⟨hin, hd0⟩, hd1⟩, hops⟩ := hcdriv
          obtain ⟨i, hiw, hilen, hbit⟩ := netInBitsW_iff.mp hin
          obtain ⟨v, hv⟩ := eval_comb_cell_step hClkFirst1 ha0 ha (hTimed.2 c hcmem)
            hRankLt hout hd0 hd1 hops
          apply netStable_of_word_stable hClkFirst1 ha0 ha hv hiw hilen hbit
        | none =>
          simp only [hout] at hcdriv
          cases hcs : c.spec with
          | mem width size offset abits initBits wrPorts rdPorts =>
            simp only [hcs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcdriv
            obtain ⟨rp, hrpmem, ⟨⟨⟨⟨⟨hasync, hin⟩, hd0⟩, htcq⟩, hhq⟩, haddr⟩⟩ := hcdriv
            obtain ⟨i, hiw, hilen, hbit⟩ := netInBitsW_iff.mp hin
            have hmk := hMemK c hcmem
            simp only [hcs] at hmk
            obtain ⟨mem, memNs, hmemStab, hAsyncComb⟩ := hmk
            have hcomb := hAsyncComb rp hrpmem hasync
            let d := timing.memAsyncRdDelay c
            have hAddrStab := stableOn_combOperand_of_rank haddr hRankLt
            have hMemWin : StableOn memNs (mem k)
                (combLo clk e'.timing d.2 k)
                ((clk.edge k - 1) + (e'.timing.hold - d.1)) := by
              apply StableOn.mono hmemStab
              · dsimp only [d]; cases k with | zero => simp [regLo, combLo] | succ j => simp [regLo, combLo]; omega
              · dsimp only [d]; omega
            have hPair := StableOn.pairSame hMemWin hAddrStab
            have hOut := hcomb _ _ _ hPair
            have hOutWin : StableOn (fun t => evalBitsW nsEnv t width rp.dataBits)
                (mem k (evalBitsW (samplePreEdge clk nsEnv) k abits rp.addrBits).toNat)
                (netWindow clk e'.timing k).1 (netWindow clk e'.timing k).2 := by
              apply StableOn.mono hOut
              · dsimp only [d]; cases k with | zero => simp [netWindow, combLo]; omega | succ j => simp [netWindow, combLo]; omega
              · dsimp only [d]; cases k with | zero => simp [netWindow]; omega | succ j => simp [netWindow]; omega
            apply netStable_of_word_stable hClkFirst1 ha0 ha hOutWin hiw hilen hbit
          | unary _ _ _ _ _ _ | binary _ _ _ _ _ _ _ _ _ | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | lut _ _ _ _
          | ff _ _ _ | dff _ _ _ _ _ | dffe _ _ _ _ _ _ _ | sdff _ _ _ _ _ _ _ _
          | sdffe _ _ _ _ _ _ _ _ _ _ | sdffce _ _ _ _ _ _ _ _ _ _ | unknown _ =>
            simp [hcs] at hcdriv
  -- Helper: primary input nets are always stable at any cycle `k`
  have hInputNetStable : ∀ k nid e, cert.findEntry? nid = some e →
      isInputDriven m inTiming nid e = true → NetStable clk e.timing nsEnv k nid := by
    intro k nid e hfind hinp
    obtain ⟨ha0, ha, _⟩ := hEntryProp nid e hfind
    simp only [isInputDriven, List.any_eq_true] at hinp
    obtain ⟨p, hpmem, hpin⟩ := hinp
    cases hnt : inTiming p.name with
    | none => simp [hnt] at hpin
    | some nt =>
      simp only [hnt, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at hpin
      obtain ⟨⟨⟨⟨b, hbmem, rfl⟩, hle0⟩, hle1⟩, hleh⟩ := hpin
      rw [List.mem_iff_getElem] at hbmem
      obtain ⟨i, hilen, hbit⟩ := hbmem
      have hpStab := hInputs p hpmem nt hnt k
      have hMono : StableOn (fun t => evalBits nsEnv t p.bits)
          (evalBits (samplePreEdge clk nsEnv) k p.bits)
          (netWindow clk e.timing k).1 (netWindow clk e.timing k).2 := by
        apply StableOn.mono hpStab
        · cases k with | zero => simp [netWindow]; omega | succ j => simp [netWindow]; omega
        · cases k with | zero => simp [netWindow]; omega | succ j => simp [netWindow]; omega
      apply netStable_of_word_stable hClkFirst1 ha0 ha hMono hilen hilen hbit
  -- Main outer induction on cycle `k`: prove every sequential output (and memory array) is
  -- stable at cycle `k`, hence every certified net is stable at cycle `k`.
  have hSeqAndAll : ∀ k,
      (∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid) ∧
      (∀ c ∈ m.cells,
        match c.spec with
        | .mem width size offset abits initBits wrPorts rdPorts =>
          ∃ mem : Nat → MemArray width, ∃ memNs : NsSignal (MemArray width),
            StableOn memNs (mem k)
              (regLo clk (timing.regTiming c).tCqMax k)
              ((clk.edge k - 1) + (timing.regTiming c).holdQ) ∧
            ∀ rp ∈ rdPorts, !rp.clkEnable →
              HasCombDelay (timing.memAsyncRdDelay c).1 (timing.memAsyncRdDelay c).2
                (fun p : MemArray width × BitVec abits => p.1 p.2.toNat)
                (fun t => (memNs t, evalBitsW nsEnv t abits rp.addrBits))
                (fun t => evalBitsW nsEnv t width rp.dataBits)
        | _ => True) := by
    -- Helper: extract setup/hold satisfaction for any FF cell once all certified nets are stable at `k`
    have hMemAtK : ∀ k,
        (∀ j, j < k → ∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv j nid) →
        ∀ c ∈ m.cells,
          match c.spec with
          | .mem width size offset abits initBits wrPorts rdPorts =>
            ∃ mem : Nat → MemArray width, ∃ memNs : NsSignal (MemArray width),
              (∀ ib ∈ initBits, (mem 0 (offset + ib.1)).getLsbD ib.2.1 = ib.2.2) ∧
              (∀ j, j < k →
                mem (j + 1) = applyMemWrites offset size width abits (samplePreEdge clk nsEnv) j wrPorts (mem j)) ∧
              StableOn memNs (mem k)
                (regLo clk (timing.regTiming c).tCqMax k)
                ((clk.edge k - 1) + (timing.regTiming c).holdQ) ∧
              (∀ rp ∈ rdPorts, rp.clkEnable →
                ∃ v : BitVec width,
                  StableOn (fun t => evalBitsW nsEnv t width rp.dataBits) v
                    (regLo clk (timing.regTiming c).tCqMax k)
                    ((clk.edge k - 1) + (timing.regTiming c).holdQ)) ∧
              (∀ rp ∈ rdPorts, !rp.clkEnable →
                HasCombDelay (timing.memAsyncRdDelay c).1 (timing.memAsyncRdDelay c).2
                  (fun p : MemArray width × BitVec abits => p.1 p.2.toNat)
                  (fun t => (memNs t, evalBitsW nsEnv t abits rp.addrBits))
                  (fun t => evalBitsW nsEnv t width rp.dataBits))
          | _ => True := by
      intro k hPrev c hcmem
      cases hcs : c.spec with
      | mem width size offset abits initBits wrPorts rdPorts =>
        have hct := hTimed.2 c hcmem
        simp only [cellTimedValid, hcs, memTimedValid] at hct
        obtain ⟨mem, memNs, hinitM, hstab0, hwrStep, hrdPorts⟩ := hct
        have hcc := hCells c hcmem
        simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
          Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcc
        obtain ⟨⟨⟨⟨_, _⟩, _⟩, hwrOk⟩, hrdOk⟩ := hcc
        have hWrStab : ∀ j, j < k → ∀ wp ∈ wrPorts,
            StableOn (fun t => (evalBitsW nsEnv t abits wp.addrBits,
                                evalBitsW nsEnv t width wp.dataBits,
                                evalBitsW nsEnv t width wp.enBits))
              (evalBitsW (samplePreEdge clk nsEnv) j abits wp.addrBits,
               evalBitsW (samplePreEdge clk nsEnv) j width wp.dataBits,
               evalBitsW (samplePreEdge clk nsEnv) j width wp.enBits)
              (clk.edge j - (timing.regTiming c).tSu)
              (clk.edge j + (timing.regTiming c).tHd) := by
          intro j hj wp hwpmem
          have hwo := hwrOk wp hwpmem
          simp only [opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwo
          have hlift : ∀ w bits,
              bitsAllCert cert w bits (fun eIn =>
                decide (eIn.timing.arr0 + (timing.regTiming c).tSu ≤ firstEdge) &&
                decide (eIn.timing.arr + (timing.regTiming c).tSu ≤ period) &&
                decide ((timing.regTiming c).tHd + 1 ≤ eIn.timing.hold)) = true →
              StableOn (fun t => evalBitsW nsEnv t w bits)
                (evalBitsW (samplePreEdge clk nsEnv) j w bits)
                (clk.edge j - (timing.regTiming c).tSu)
                (clk.edge j + (timing.regTiming c).tHd) := by
            intro w bits hb
            apply stableOn_regOperand_of_all hClkFirst1
              (bitsAllCert_mono hb (by intro eIn he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega))
              (hPrev j hj)
          have h1 := hlift _ _ hwo.1
          have h2 := hlift _ _ hwo.2.1
          have h3 := hlift _ _ hwo.2.2
          apply StableOn.pairSame h1 (StableOn.pairSame h2 h3)
        refine ⟨mem, memNs, hinitM, ?_, ?_, ?_, ?_⟩
        · intro j hj
          apply (hwrStep j (hWrStab j hj)).1
        · cases k with
          | zero => assumption
          | succ j => apply (hwrStep j (hWrStab j (Nat.lt_succ_self j))).2
        · intro rp hrpmem hsync
          have hrp := hrdPorts rp hrpmem
          simp only [hsync, ↓reduceIte] at hrp
          obtain ⟨_, hrp0, hrpStep⟩ := hrp
          cases k with
          | zero => refine ⟨_, hrp0⟩
          | succ j =>
            have hro := hrdOk rp hrpmem
            simp only [hsync, ↓reduceIte, opsAllCert, List.all_cons, List.all_nil,
              Bool.and_true, Bool.and_eq_true] at hro
            have hlift : ∀ w bits,
                bitsAllCert cert w bits (fun eIn =>
                  decide (eIn.timing.arr0 + (timing.regTiming c).tSu ≤ firstEdge) &&
                  decide (eIn.timing.arr + (timing.regTiming c).tSu ≤ period) &&
                  decide ((timing.regTiming c).tHd + 1 ≤ eIn.timing.hold)) = true →
                StableOn (fun t => evalBitsW nsEnv t w bits)
                  (evalBitsW (samplePreEdge clk nsEnv) j w bits)
                  (clk.edge j - (timing.regTiming c).tSu)
                  (clk.edge j + (timing.regTiming c).tHd) := by
              intro w bits hb
              apply stableOn_regOperand_of_all hClkFirst1
                (bitsAllCert_mono hb (by intro eIn he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega))
                (hPrev j (Nat.lt_succ_self j))
            have h1 := hlift _ _ hro.1
            have h2 := hlift _ _ hro.2.1
            have h3 := hlift _ _ hro.2.2
            have hPair := StableOn.pairSame h1 (StableOn.pairSame h2 h3)
            refine ⟨_, hrpStep j hPair (hWrStab j (Nat.lt_succ_self j))⟩
        · intro rp hrpmem hasync
          have hrp := hrdPorts rp hrpmem
          have hfalse : rp.clkEnable = false := by revert hasync; cases rp.clkEnable <;> simp
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hrp
          assumption
      | _ => trivial
    -- Prove `∀ k, ...` by strong induction on `k`
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hPrev : ∀ j, j < k → ∀ nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv j nid :=
        fun j hj => (ih j hj).1
      have hMemKFull := hMemAtK k hPrev
      have hMemK : ∀ c ∈ m.cells,
          match c.spec with
          | .mem width size offset abits initBits wrPorts rdPorts =>
            ∃ mem : Nat → MemArray width, ∃ memNs : NsSignal (MemArray width),
              StableOn memNs (mem k)
                (regLo clk (timing.regTiming c).tCqMax k)
                ((clk.edge k - 1) + (timing.regTiming c).holdQ) ∧
              ∀ rp ∈ rdPorts, !rp.clkEnable →
                HasCombDelay (timing.memAsyncRdDelay c).1 (timing.memAsyncRdDelay c).2
                  (fun p : MemArray width × BitVec abits => p.1 p.2.toNat)
                  (fun t => (memNs t, evalBitsW nsEnv t abits rp.addrBits))
                  (fun t => evalBitsW nsEnv t width rp.dataBits)
          | _ => True := by
        intro c hcmem
        have hm := hMemKFull c hcmem
        cases hcs : c.spec with
        | mem width size offset abits initBits wrPorts rdPorts =>
          simp only [hcs] at hm
          obtain ⟨mem, memNs, _, _, hstab, _, hasync⟩ := hm
          refine ⟨mem, memNs, hstab, hasync⟩
        | _ => trivial
      refine ⟨hCombClosure k hMemK ?_, hMemK⟩
      -- Prove every rank-0 certified net is stable at cycle `k`
      intro nid e hfind hr0
      obtain ⟨ha0, ha, hdriv⟩ := hEntryProp nid e hfind
      simp only [hr0, beq_self_eq_true, ↓reduceIte] at hdriv
      rcases hdriv with hinp | hreg
      · apply hInputNetStable k nid e hfind hinp
      · simp only [isRegDriven, List.any_eq_true] at hreg
        obtain ⟨c, hcmem, hcreg⟩ := hreg
        cases hro : c.spec.regOutput? with
        | some wq =>
          obtain ⟨w, q⟩ := wq
          simp only [hro, Bool.and_eq_true, decide_eq_true_eq] at hcreg
          obtain ⟨⟨hin, htcq⟩, hhq⟩ := hcreg
          obtain ⟨i, hiw, hilen, hbit⟩ := netInBitsW_iff.mp hin
          have hct := hTimed.2 c hcmem
          have hcc := hCells c hcmem
          -- Obtain word-level stability of `q` on `[(0 or edge j + tCqMax), (edge k - 1) + holdQ]`
          have hqStab : ∃ v : BitVec w,
              StableOn (fun t => evalBitsW nsEnv t w q) v
                (regLo clk (timing.regTiming c).tCqMax k)
                ((clk.edge k - 1) + (timing.regTiming c).holdQ) := by
            have hMonoW : ∀ (I : Type) (nextFn : BitVec w → I → BitVec w)
                (inpSig : NsSignal I),
                RegTimedValid clk (timing.regTiming c) nextFn inpSig (fun t => evalBitsW nsEnv t w q) →
                (∀ j, j < k → ∃ vIn, StableOn inpSig vIn
                  (clk.edge j - (timing.regTiming c).tSu) (clk.edge j + (timing.regTiming c).tHd)) →
                ∃ v : BitVec w,
                  StableOn (fun t => evalBitsW nsEnv t w q) v
                    (regLo clk (timing.regTiming c).tCqMax k)
                    ((clk.edge k - 1) + (timing.regTiming c).holdQ) := by
              intro I nextFn inpSig hrv hIn
              cases k with
              | zero => refine ⟨_, hrv.init_stable⟩
              | succ j =>
                obtain ⟨vIn, hvIn⟩ := hIn j (Nat.lt_succ_self j)
                refine ⟨_, hrv.step_capture j vIn hvIn⟩
            have hOpStab : ∀ wOp bitsOp j, j < k →
                bitsAllCert cert wOp bitsOp (fun eIn =>
                  decide (eIn.timing.arr0 + (timing.regTiming c).tSu ≤ firstEdge) &&
                  decide (eIn.timing.arr + (timing.regTiming c).tSu ≤ period) &&
                  decide ((timing.regTiming c).tHd + 1 ≤ eIn.timing.hold)) = true →
                StableOn (fun t => evalBitsW nsEnv t wOp bitsOp)
                  (evalBitsW (samplePreEdge clk nsEnv) j wOp bitsOp)
                  (clk.edge j - (timing.regTiming c).tSu)
                  (clk.edge j + (timing.regTiming c).tHd) := by
              intro wOp bitsOp j hj hb
              apply stableOn_regOperand_of_all hClkFirst1
                (bitsAllCert_mono hb (by intro eIn he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega))
                (hPrev j hj)
            cases hcs : c.spec with
            | ff w' d q' | dff w' _ _ d q' =>
              simp only [CellSpec.regOutput?, hcs, Option.some.injEq, Prod.mk.injEq] at hro
              obtain ⟨rfl, rfl⟩ := hro
              simp only [cellTimedValid, hcs] at hct
              simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
                CellSpec.regInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hcc
              apply hMonoW _ _ _ hct
              intro j hj
              refine ⟨_, hOpStab _ _ j hj hcc.2⟩
            | dffe w' _ enPol _ d en q' =>
              simp only [CellSpec.regOutput?, hcs, Option.some.injEq, Prod.mk.injEq] at hro
              obtain ⟨rfl, rfl⟩ := hro
              simp only [cellTimedValid, hcs] at hct
              simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
                CellSpec.regInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hcc
              apply hMonoW _ _ _ hct
              intro j hj
              have h1 := hOpStab _ _ j hj hcc.2.1
              have h2 := hOpStab _ _ j hj hcc.2.2
              refine ⟨_, StableOn.pairSame h1 h2⟩
            | sdff w' _ srstPol srstVal _ d srst q' =>
              simp only [CellSpec.regOutput?, hcs, Option.some.injEq, Prod.mk.injEq] at hro
              obtain ⟨rfl, rfl⟩ := hro
              simp only [cellTimedValid, hcs] at hct
              simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
                CellSpec.regInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hcc
              apply hMonoW _ _ _ hct
              intro j hj
              have h1 := hOpStab _ _ j hj hcc.2.1
              have h2 := hOpStab _ _ j hj hcc.2.2
              refine ⟨_, StableOn.pairSame h1 h2⟩
            | sdffe w' _ srstPol enPol srstVal _ d en srst q' =>
              simp only [CellSpec.regOutput?, hcs, Option.some.injEq, Prod.mk.injEq] at hro
              obtain ⟨rfl, rfl⟩ := hro
              simp only [cellTimedValid, hcs] at hct
              simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
                CellSpec.regInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hcc
              apply hMonoW _ _ _ hct
              intro j hj
              have h1 := hOpStab _ _ j hj hcc.2.1
              have h2 := hOpStab _ _ j hj hcc.2.2.1
              have h3 := hOpStab _ _ j hj hcc.2.2.2
              refine ⟨_, StableOn.pairSame h1 (StableOn.pairSame h2 h3)⟩
            | sdffce w' _ srstPol enPol srstVal _ d en srst q' =>
              simp only [CellSpec.regOutput?, hcs, Option.some.injEq, Prod.mk.injEq] at hro
              obtain ⟨rfl, rfl⟩ := hro
              simp only [cellTimedValid, hcs] at hct
              simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
                CellSpec.regInputs, opsAllCert, List.all_cons, List.all_nil, Bool.and_true,
                Bool.and_eq_true] at hcc
              apply hMonoW _ _ _ hct
              intro j hj
              have h1 := hOpStab _ _ j hj hcc.2.1
              have h2 := hOpStab _ _ j hj hcc.2.2.1
              have h3 := hOpStab _ _ j hj hcc.2.2.2
              refine ⟨_, StableOn.pairSame h1 (StableOn.pairSame h2 h3)⟩
            | unary _ _ _ _ _ _ | binary _ _ _ _ _ _ _ _ _ | mux _ _ _ _ _ | pmux _ _ _ _ _ _ | lut _ _ _ _
            | mem _ _ _ _ _ _ _ | unknown _ =>
              simp [CellSpec.regOutput?, hcs] at hro
          obtain ⟨v, hv⟩ := hqStab
          have hvMono : StableOn (fun t => evalBitsW nsEnv t w q) v
              (netWindow clk e.timing k).1 (netWindow clk e.timing k).2 := by
            apply StableOn.mono hv
            · cases k with | zero => simp [netWindow, regLo] | succ j => simp [netWindow, regLo]; omega
            · cases k with | zero => simp [netWindow, regLo]; omega | succ j => simp [netWindow, regLo]; omega
          apply netStable_of_word_stable hClkFirst1 ha0 ha hvMono hiw hilen hbit
        | none =>
          simp only [hro] at hcreg
          cases hcs : c.spec with
          | mem width size offset abits initBits wrPorts rdPorts =>
            simp only [hcs, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hcreg
            obtain ⟨rp, hrpmem, ⟨⟨⟨hsync, hin⟩, htcq⟩, hhq⟩⟩ := hcreg
            obtain ⟨i, hiw, hilen, hbit⟩ := netInBitsW_iff.mp hin
            have hm := hMemKFull c hcmem
            simp only [hcs] at hm
            obtain ⟨_, _, _, _, _, hSyncRd, _⟩ := hm
            obtain ⟨v, hv⟩ := hSyncRd rp hrpmem hsync
            have hvMono : StableOn (fun t => evalBitsW nsEnv t width rp.dataBits) v
                (netWindow clk e.timing k).1 (netWindow clk e.timing k).2 := by
              apply StableOn.mono hv
              · cases k with | zero => simp [netWindow, regLo] | succ j => simp [netWindow, regLo]; omega
              · cases k with | zero => simp [netWindow, regLo]; omega | succ j => simp [netWindow, regLo]; omega
            apply netStable_of_word_stable hClkFirst1 ha0 ha hvMono hiw hilen hbit
          | _ => simp [hcs] at hcreg
  have hAllStable : ∀ k nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid :=
    fun k => (hSeqAndAll k).1
  refine ⟨hAllStable, ?_, ?_⟩
  -- 1. Layer-1 `m.inits` at cycle 0
  · intro p hpmem
    have hi := hInits p hpmem
    cases hfind : cert.findEntry? p.1 with
    | none => simp [hfind] at hi
    | some e =>
      simp only [hfind, beq_iff_eq] at hi
      have hst := hAllStable 0 p.1 e hfind
      have h0 := hst 0 (by simp [netWindow, hi]) (by simp [netWindow])
      have hinit0 := hTimed.1 p hpmem
      simp only [samplePreEdge]
      grind
  -- 2. Layer-1 `cellValid` for every cell `c ∈ m.cells`
  · intro c hcmem
    have hct := hTimed.2 c hcmem
    have hcc := hCells c hcmem
    have hCombOp : ∀ k wOp bitsOp dMax,
        bitsAllCert cert wOp bitsOp (fun eIn =>
          decide (eIn.timing.arr0 + dMax + 1 ≤ firstEdge) &&
          decide (eIn.timing.arr + dMax + 1 ≤ period)) = true →
        StableOn (fun t => evalBitsW nsEnv t wOp bitsOp)
          (evalBitsW (samplePreEdge clk nsEnv) k wOp bitsOp)
          (clk.edge k - 1 - dMax) (clk.edge k - 1) := by
      intro k wOp bitsOp dMax hb
      apply stableOn_combCell_at_preEdge hClkFirst1
        (bitsAllCert_mono hb (by intro eIn he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega))
        (hAllStable k)
    have hRegOp : ∀ k wOp bitsOp (rt : RegTiming),
        bitsAllCert cert wOp bitsOp (fun eIn =>
          decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
          decide (eIn.timing.arr + rt.tSu ≤ period) &&
          decide (rt.tHd + 1 ≤ eIn.timing.hold)) = true →
        StableOn (fun t => evalBitsW nsEnv t wOp bitsOp)
          (evalBitsW (samplePreEdge clk nsEnv) k wOp bitsOp)
          (clk.edge k - rt.tSu) (clk.edge k + rt.tHd) := by
      intro k wOp bitsOp rt hb
      apply stableOn_regOperand_of_all hClkFirst1
        (bitsAllCert_mono hb (by intro eIn he; simp only [Bool.and_eq_true, decide_eq_true_eq] at he ⊢; omega))
        (hAllStable k)
    have hEvalPre : ∀ k w bits,
        evalBitsW nsEnv (clk.edge k - 1) w bits = evalBitsW (samplePreEdge clk nsEnv) k w bits :=
      evalBitsW_samplePreEdge clk nsEnv
    cases hcs : c.spec with
    | unary op aS wA wY a y =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.combInputs, opsAllCert,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have ha := hCombOp k _ _ _ hcc.2
      have hy := hct _ _ _ ha
      have hpos := clock_edge_pos clk hClkFirst1 k
      have hle : (timing.combDelay c).2 ≤ clk.edge k - 1 := by
        cases k with
        | zero => have := clk.first_ge; omega
        | succ j => have := clk.period_ge j; omega
      have h1 := hy (clk.edge k - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | binary op aS bS wA wB wY a b y =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.combInputs, opsAllCert,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have ha := hCombOp k _ _ _ hcc.2.1
      have hb := hCombOp k _ _ _ hcc.2.2
      have hab := StableOn.pairSame ha hb
      have hy := hct _ _ _ hab
      have hpos := clock_edge_pos clk hClkFirst1 k
      have hle : (timing.combDelay c).2 ≤ clk.edge k - 1 := by
        cases k with
        | zero => have := clk.first_ge; omega
        | succ j => have := clk.period_ge j; omega
      have h1 := hy (clk.edge k - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | mux w a b s y =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.combInputs, opsAllCert,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have ha := hCombOp k _ _ _ hcc.2.1
      have hb := hCombOp k _ _ _ hcc.2.2.1
      have hs := hCombOp k _ _ _ hcc.2.2.2
      have habs := StableOn.pairSame ha (StableOn.pairSame hb hs)
      have hy := hct _ _ _ habs
      have hpos := clock_edge_pos clk hClkFirst1 k
      have hle : (timing.combDelay c).2 ≤ clk.edge k - 1 := by
        cases k with
        | zero => have := clk.first_ge; omega
        | succ j => have := clk.period_ge j; omega
      have h1 := hy (clk.edge k - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | pmux w sw a b s y =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.combInputs, opsAllCert,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have ha := hCombOp k _ _ _ hcc.2.1
      have hb := hCombOp k _ _ _ hcc.2.2.1
      have hs := hCombOp k _ _ _ hcc.2.2.2
      have habs := StableOn.pairSame ha (StableOn.pairSame hb hs)
      have hy := hct _ _ _ habs
      have hpos := clock_edge_pos clk hClkFirst1 k
      have hle : (timing.combDelay c).2 ≤ clk.edge k - 1 := by
        cases k with
        | zero => have := clk.first_ge; omega
        | succ j => have := clk.period_ge j; omega
      have h1 := hy (clk.edge k - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | lut w lutMask a y =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.combInputs, opsAllCert,
        List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have ha := hCombOp k _ _ _ hcc.2
      have hy := hct _ _ _ ha
      have hpos := clock_edge_pos clk hClkFirst1 k
      have hle : (timing.combDelay c).2 ≤ clk.edge k - 1 := by
        cases k with
        | zero => have := clk.first_ge; omega
        | succ j => have := clk.period_ge j; omega
      have h1 := hy (clk.edge k - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | ff w d q | dff w _ _ d q =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?, CellSpec.regInputs,
        opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have hd := hRegOp k _ _ _ hcc.2
      have hq := hct.step_capture k _ hd
      have hper := clk.period_ge k
      have h1 := hq (clk.edge (k + 1) - 1) (by omega) (by omega)
      simpa [hEvalPre] using h1
    | dffe w _ enPol _ d en q =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?, CellSpec.regInputs,
        opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have h1 := hRegOp k _ _ _ hcc.2.1
      have h2 := hRegOp k _ _ _ hcc.2.2
      have hq := hct.step_capture k _ (StableOn.pairSame h1 h2)
      have hper := clk.period_ge k
      have hres := hq (clk.edge (k + 1) - 1) (by omega) (by omega)
      simpa [hEvalPre] using hres
    | sdff w _ srstPol srstVal _ d srst q =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?, CellSpec.regInputs,
        opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have h1 := hRegOp k _ _ _ hcc.2.1
      have h2 := hRegOp k _ _ _ hcc.2.2
      have hq := hct.step_capture k _ (StableOn.pairSame h1 h2)
      have hper := clk.period_ge k
      have hres := hq (clk.edge (k + 1) - 1) (by omega) (by omega)
      simpa [hEvalPre] using hres
    | sdffe w _ srstPol enPol srstVal _ d en srst q =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?, CellSpec.regInputs,
        opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have h1 := hRegOp k _ _ _ hcc.2.1
      have h2 := hRegOp k _ _ _ hcc.2.2.1
      have h3 := hRegOp k _ _ _ hcc.2.2.2
      have hq := hct.step_capture k _
        (StableOn.pairSame h1 (StableOn.pairSame h2 h3))
      have hper := clk.period_ge k
      have hres := hq (clk.edge (k + 1) - 1) (by omega) (by omega)
      simpa [hEvalPre] using hres
    | sdffce w _ srstPol enPol srstVal _ d en srst q =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs] at hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?, CellSpec.regInputs,
        opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hcc
      intro k
      have h1 := hRegOp k _ _ _ hcc.2.1
      have h2 := hRegOp k _ _ _ hcc.2.2.1
      have h3 := hRegOp k _ _ _ hcc.2.2.2
      have hq := hct.step_capture k _
        (StableOn.pairSame h1 (StableOn.pairSame h2 h3))
      have hper := clk.period_ge k
      have hres := hq (clk.edge (k + 1) - 1) (by omega) (by omega)
      simpa [hEvalPre] using hres
    | mem width size offset abits initBits wrPorts rdPorts =>
      simp only [cellValid, hcs]
      simp only [cellTimedValid, hcs, memTimedValid] at hct
      obtain ⟨mem, memNs, hinitM, hstab0, hwrStep, hrdPorts⟩ := hct
      simp only [checkCellSTA, hcs, CellSpec.combOutput?, CellSpec.regOutput?,
        Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hcc
      obtain ⟨⟨⟨⟨htcqPer, _⟩, _⟩, hwrOk⟩, hrdOk⟩ := hcc
      have hWrStab : ∀ k, ∀ wp ∈ wrPorts,
          StableOn (fun t => (evalBitsW nsEnv t abits wp.addrBits,
                              evalBitsW nsEnv t width wp.dataBits,
                              evalBitsW nsEnv t width wp.enBits))
            (evalBitsW (samplePreEdge clk nsEnv) k abits wp.addrBits,
             evalBitsW (samplePreEdge clk nsEnv) k width wp.dataBits,
             evalBitsW (samplePreEdge clk nsEnv) k width wp.enBits)
            (clk.edge k - (timing.regTiming c).tSu)
            (clk.edge k + (timing.regTiming c).tHd) := by
        intro k wp hwpmem
        have hwo := hwrOk wp hwpmem
        simp only [opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hwo
        have h1 := hRegOp k _ _ _ hwo.1
        have h2 := hRegOp k _ _ _ hwo.2.1
        have h3 := hRegOp k _ _ _ hwo.2.2
        apply StableOn.pairSame h1 (StableOn.pairSame h2 h3)
      refine ⟨mem, hinitM, fun k => (hwrStep k (hWrStab k)).1, ?_⟩
      intro rp hrpmem
      have hrp := hrdPorts rp hrpmem
      have hro := hrdOk rp hrpmem
      simp only [memReadPortValid]
      split
      · rename_i hsync
        simp only [hsync, ↓reduceIte] at hrp hro
        obtain ⟨hrpInit, hrp0, hrpStep⟩ := hrp
        simp only [opsAllCert, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hro
        refine ⟨?_, ?_⟩
        · intro ib hib
          have h0 := hrp0 (clk.edge 0 - 1) (by omega) (by omega)
          have h0' : evalBitsW (samplePreEdge clk nsEnv) 0 width rp.dataBits =
              evalBitsW nsEnv 0 width rp.dataBits := by
            rw [← evalBitsW_samplePreEdge clk nsEnv 0 width rp.dataBits]
            apply h0
          rw [h0']
          apply hrpInit ib hib
        · intro k
          have h1 := hRegOp k _ _ _ hro.1
          have h2 := hRegOp k _ _ _ hro.2.1
          have h3 := hRegOp k _ _ _ hro.2.2
          have hst := hrpStep k (StableOn.pairSame h1 (StableOn.pairSame h2 h3))
            (hWrStab k)
          have hper := clk.period_ge k
          have hres := hst (clk.edge (k + 1) - 1) (by omega) (by omega)
          simpa [hEvalPre] using hres
      · rename_i hasync
        have hfalse : rp.clkEnable = false := by revert hasync; cases rp.clkEnable <;> simp
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hrp hro
        intro k
        have hAddr := hCombOp k _ _ _ hro.2
        have hMemStabK : StableOn memNs (mem k)
            (clk.edge k - 1 - (timing.memAsyncRdDelay c).2) (clk.edge k - 1) := by
          cases k with
          | zero =>
            have := clk.first_ge
            apply StableOn.mono hstab0 (by omega) (by omega)
          | succ j =>
            have := clk.period_ge j
            apply StableOn.mono (hwrStep j (hWrStab j)).2 (by omega) (by omega)
        have hPair := StableOn.pairSame hMemStabK hAddr
        have hOut := hrp _ _ _ hPair
        have hpos := clock_edge_pos clk hClkFirst1 k
        have hle : (timing.memAsyncRdDelay c).2 ≤ clk.edge k - 1 := by
          cases k with
          | zero => have := clk.first_ge; omega
          | succ j => have := clk.period_ge j; omega
        have hres := hOut (clk.edge k - 1) (by omega) (by omega)
        simpa [hEvalPre] using hres
    | unknown _ => simp [cellValid, hcs]

/-! ## Corollaries: Output Timing Composition & At-Edge Sampling -/

/-- Every output port (whether registered or combinational!) whose bits pass `checkPortTiming`
    automatically satisfies `SyncPortTiming` with its path-specific `outNt`.
    This allows chaining two synchronous `YosysModule` islands (`M₁ → M₂`) compositionally. -/
theorem yosys_sta_output_timing
    {clk : ClockDomain} {cert : STACert} {nsEnv : NsNetEnv}
    (hAll : ∀ k nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid)
    (bits : List Bit) (outNt : NetTiming)
    (hPort : checkPortTiming cert bits outNt = true) :
    SyncPortTiming clk outNt bits nsEnv := by
  intro k
  apply stableOn_of_bitsAllCert hPort
  intro nid e hfind hpred
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpred
  obtain ⟨⟨ha0, ha⟩, hh⟩ := hpred
  refine ⟨hAll k nid e hfind, ?_, ?_⟩
  · cases k with | zero => simp [netWindow]; omega | succ j => simp [netWindow]; omega
  · cases k with | zero => simp [netWindow]; omega | succ j => simp [netWindow]; omega

/-- When every certified net has `hold ≥ 1` (true for all standard CMOS `FFTiming` with
    `tCqMin ≥ 0`), sampling at `clk.edge k` coincides with sampling at `clk.edge k - 1`
    on every certified net-bit. -/
theorem sampleAtEdge_eq_samplePreEdge
    {m : YosysModule} {timing : CellTiming} {clk : ClockDomain}
    {firstEdge period : Nat} {inTiming : String → Option NetTiming} {cert : STACert}
    {nsEnv : NsNetEnv}
    (hSTA : checkSTA m timing firstEdge period inTiming cert = true)
    (hFirstLe : firstEdge ≤ clk.firstEdge)
    (hPerLe : period ≤ clk.period)
    (hHold1 : checkAllHoldGe1 cert = true)
    (hAll : ∀ k nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid)
    (k nid : Nat) (hCert : (cert.findEntry? nid).isSome = true) :
    sampleAtEdge clk nsEnv k nid = samplePreEdge clk nsEnv k nid := by
  simp only [checkSTA, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hSTA
  simp only [checkAllHoldGe1, List.all_eq_true, decide_eq_true_eq] at hHold1
  cases hfind : cert.findEntry? nid with
  | none => simp [hfind] at hCert
  | some e =>
    have hmem := findEntry?_mem hfind
    have hp := hSTA.1.1.2 (nid, e) hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    have hh1 := hHold1 (nid, e) hmem
    have hClk1 : 1 ≤ clk.firstEdge := by omega
    have hWin := atEdge_in_netWindow clk e.timing hClk1 (by omega) (by omega) hh1 k
    apply hAll k nid e hfind (clk.edge k) hWin.1 hWin.2

/-- Corollary for any port whose bits are all certified (or constants):
    under `checkAllHoldGe1`, sampling the port at `clk.edge k` matches `samplePreEdge` at every cycle. -/
theorem evalBits_sampleAtEdge_eq_samplePreEdge
    {m : YosysModule} {timing : CellTiming} {clk : ClockDomain}
    {firstEdge period : Nat} {inTiming : String → Option NetTiming} {cert : STACert}
    {nsEnv : NsNetEnv}
    (hSTA : checkSTA m timing firstEdge period inTiming cert = true)
    (hFirstLe : firstEdge ≤ clk.firstEdge)
    (hPerLe : period ≤ clk.period)
    (hHold1 : checkAllHoldGe1 cert = true)
    (hAll : ∀ k nid e, cert.findEntry? nid = some e → NetStable clk e.timing nsEnv k nid)
    (bits : List Bit) (hCert : bitsAllCert cert bits.length bits (fun _ => true) = true) (k : Nat) :
    evalBits (sampleAtEdge clk nsEnv) k bits = evalBits (samplePreEdge clk nsEnv) k bits := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBits_getLsbD, evalBits_getLsbD, dif_pos hi, dif_pos hi]
  simp only [bitsAllCert, List.take_length, List.all_eq_true] at hCert
  have hcb := hCert bits[i] (List.getElem_mem hi)
  cases hb : bits[i] with
  | zero | one => simp [evalBit]
  | x | z => simp [hb] at hcb
  | net nid =>
    cases hfind : cert.findEntry? nid with
    | none => simp [hb, hfind] at hcb
    | some e =>
      simp only [evalBit]
      apply sampleAtEdge_eq_samplePreEdge hSTA hFirstLe hPerLe hHold1 hAll k nid (by simp [hfind])

end Graphiti.RTLIL.Timed
