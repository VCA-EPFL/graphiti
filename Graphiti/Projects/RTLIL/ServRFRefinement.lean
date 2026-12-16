/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.TimedJson
import Graphiti.Projects.RTLIL.CombStreamBridge

/-!
# Hierarchical RTL Register File Refinement & Layer-3 STA for Pure-RV32I SERV

End-to-end formal refinement and Static Timing Analysis for the synthesizable
bit-serial RV32I Register File (`serv_rf_rtl.v`, 25 Yosys cells including a
32×32 dual-read / dual-write `$mem_v2` array) wired to upstream `serv_top`
(`WITH_CSR=0, COMPRESSED=0, MDU=0, W=1`):

1. **Direct Yosys JSON Ingestion (`yosys_json_file%`):**
   - Imports `serv_rf_rtl.json` (15 ports, 25 cells, 1 `$mem_v2`, 2 `$sdff`).
   - Verifies single-clock domain, zero `.unknown` cells, zero `x`/`z` bits,
     and lossless JSON export round-trip (`toJsonString` → `parseYosysModule`).
2. **Abstract Architectural Lean RF Model (`ServRFModelState`, `servRFSpec`):**
   - Cycle-indexed architectural register file `regs : Nat → (BitVec 5 → BitVec 32)`
     with hardwired `x0 = 0#32`, 5-bit serial bit cursor `bitIdx`, and 1-bit
     read-request handshake register `rreqR`.
   - Proves `StatelessIO servRFSpec` and **bidirectional cycle-exact wire-level
     equivalence** (`serv_rf_rtl.toStreamModule ≃_sync servRFSpec`).
3. **32-Cycle Word-Level RF Transaction Lemmas (`servRFSpec`):**
   - `servRFSpec_32cycle_read`: over any 32-cycle active window following a
     ready pulse (`o_ready T = 1#1`), `o_rdata0` and `o_rdata1` stream the exact
     32 bits of `regs (T + 1) r0` and `regs (T + 1) r1` (with `x0` hardwired `0`),
     even under simultaneous in-place writes (`rd = r0` or `rd = r1`)!
   - `servRFSpec_32cycle_write`: streaming a 32-bit word `wval` over 32 active
     cycles with `i_wen0 = 1#1, i_wen1 = 0#1, i_wreg0 = rd` atomically updates
     `regs (T + 33) rd = (if rd == 0#5 then 0#32 else wval)` and preserves every
     other register `r ≠ rd`.
4. **Layer-3 STA (`TimedJson`) & Prefix-Stream Bridge (`CombStreamBridge`):**
   - Closes kernel-checked STA (`checkSTA = true`) on the `$mem_v2`-backed
     `serv_rf_rtl` netlist, proves `yosys_sta_abstraction` composing Layer-3
     timed semantics directly to `servRFSpec`, and establishes native Graphiti
     `⊑` prefix-stream refinement (`toPrefixTimedModule ... ⊑ toLayer1PrefixSpec ...`).
-/

namespace Graphiti.RTLIL.ServRFRefinement

open Batteries (AssocList)
open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Timed
open Graphiti.RTLIL.CombStreamBridge

/-! ## Part 1: Direct Yosys JSON Ingestion & Static Well-Formedness Checks -/

/-- Real Yosys 0.71 RTLIL JSON for `serv_rf_rtl.v` (15 ports, 25 cells, 1 `$mem_v2`). -/
def serv_rf_rtl : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_rf_rtl.json" "serv_rf_rtl"

/-- Decidable check that a `YosysModule` contains zero `.unknown` cells. -/
def hasNoUnknownCells (m : YosysModule) : Bool :=
  m.cells.all fun c => match c.spec with | .unknown _ => false | _ => true

/-- Decidable check that a `List Bit` contains zero `.x` or `.z` bits. -/
def bitsNoXZ (bs : List Bit) : Bool :=
  bs.all fun
    | .x | .z => false
    | _ => true

/-- Decidable check that every port and every cell connection in `m` has zero `.x`/`.z` bits. -/
def hasNoXZBits (m : YosysModule) : Bool :=
  m.ports.all (fun p => bitsNoXZ p.bits) &&
  m.cells.all fun c =>
    match c.spec with
    | .unary _ _ _ _ a y => bitsNoXZ a && bitsNoXZ y
    | .binary _ _ _ _ _ _ a b y => bitsNoXZ a && bitsNoXZ b && bitsNoXZ y
    | .mux _ a b s y => bitsNoXZ a && bitsNoXZ b && bitsNoXZ s && bitsNoXZ y
    | .pmux _ _ a b s y => bitsNoXZ a && bitsNoXZ b && bitsNoXZ s && bitsNoXZ y
    | .lut _ _ a y => bitsNoXZ a && bitsNoXZ y
    | .ff _ d q => bitsNoXZ d && bitsNoXZ q
    | .dff _ _ clk d q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ q
    | .dffe _ _ _ clk d en q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ en && bitsNoXZ q
    | .sdff _ _ _ _ clk d srst q => bitsNoXZ clk && bitsNoXZ d && bitsNoXZ srst && bitsNoXZ q
    | .sdffe _ _ _ _ _ clk d en srst q =>
      bitsNoXZ clk && bitsNoXZ d && bitsNoXZ en && bitsNoXZ srst && bitsNoXZ q
    | .sdffce _ _ _ _ _ clk d en srst q =>
      bitsNoXZ clk && bitsNoXZ d && bitsNoXZ en && bitsNoXZ srst && bitsNoXZ q
    | .mem _ _ _ _ _ wps rps =>
      wps.all (fun wp => bitsNoXZ wp.clkBits && bitsNoXZ wp.addrBits &&
                         bitsNoXZ wp.dataBits && bitsNoXZ wp.enBits) &&
      rps.all (fun rp => bitsNoXZ rp.clkBits && bitsNoXZ rp.addrBits &&
                         bitsNoXZ rp.dataBits && bitsNoXZ rp.enBits && bitsNoXZ rp.srstBits)
    | .unknown _ => false

#guard serv_rf_rtl.ports.length == 15
#guard serv_rf_rtl.cells.length == 25
#guard serv_rf_rtl.isSingleClockDomain == true
#guard hasNoUnknownCells serv_rf_rtl == true
#guard hasNoXZBits serv_rf_rtl == true
#guard parseYosysModule serv_rf_rtl.toJsonString "serv_rf_rtl" == .ok serv_rf_rtl

/-! ## Part 2: Abstract Architectural Lean RF Model (`ServRFModelState` & `servRFSpec`) -/

/-- Set bit `idx` of a 32-bit word to the 1-bit value `b`, preserving all other 31 bits. -/
def setBit32 (word : BitVec 32) (idx : BitVec 5) (b : BitVec 1) : BitVec 32 :=
  applyBitMask word (b.zeroExtend 32 <<< idx.toNat) ((1#32) <<< idx.toNat)

/-- Single bit-serial RF write port: writes `wdata` to bit `idx` of `rf wreg`
    when `wen = 1#1` and `wreg ≠ 0#5` (hardwiring `x0` read-only zero). -/
@[simp] def rfWritePort (rf : BitVec 5 → BitVec 32) (idx : BitVec 5)
    (wen : BitVec 1) (wreg : BitVec 5) (wdata : BitVec 1) : BitVec 5 → BitVec 32 :=
  fun r =>
    if wen == 1#1 && wreg != 0#5 && r == wreg then
      setBit32 (rf r) idx wdata
    else
      rf r

/-- Full dual-port architectural RF update at bit index `idx` (port 1 has priority over
    port 0 if both write the same register on the same cycle). -/
@[simp] def rfStep (rf : BitVec 5 → BitVec 32) (idx : BitVec 5)
    (wen0 : BitVec 1) (wreg0 : BitVec 5) (wdata0 : BitVec 1)
    (wen1 : BitVec 1) (wreg1 : BitVec 5) (wdata1 : BitVec 1) : BitVec 5 → BitVec 32 :=
  rfWritePort (rfWritePort rf idx wen0 wreg0 wdata0) idx wen1 wreg1 wdata1

/-- Architectural state & external port trace of the abstract SERV Register File model. -/
structure ServRFModelState where
  /-- Cycle-indexed architectural 32×32 register file (`regs t 0#5 = 0#32`). -/
  regs     : Nat → (BitVec 5 → BitVec 32)
  /-- Cycle-indexed 5-bit serial bit cursor (`0..31`). -/
  bitIdx   : Nat → BitVec 5
  /-- 1-bit registered `i_rreq` handshake state (`o_ready = rreqR ||| i_wreq`). -/
  rreqR    : Nat → BitVec 1
  -- External input port traces (exact port match with `serv_rf_rtl`)
  clk      : BVSignal 1
  i_rst    : BVSignal 1
  i_rreq   : BVSignal 1
  i_wreq   : BVSignal 1
  i_wreg0  : BVSignal 5
  i_wreg1  : BVSignal 5
  i_wen0   : BVSignal 1
  i_wen1   : BVSignal 1
  i_wdata0 : BVSignal 1
  i_wdata1 : BVSignal 1
  i_rreg0  : BVSignal 5
  i_rreg1  : BVSignal 5

/-- Output `o_ready` signal of the abstract RF model (`rreqR ||| i_wreq`). -/
@[simp] def ServRFModelState.o_ready (s : ServRFModelState) : BVSignal 1 :=
  fun t => s.rreqR t ||| s.i_wreq t

/-- Output `o_rdata0` signal of the abstract RF model (bit `bitIdx` of `regs t (i_rreg0 t)`). -/
@[simp] def ServRFModelState.o_rdata0 (s : ServRFModelState) : BVSignal 1 :=
  fun t => BitVec.ofBool ((s.regs t (s.i_rreg0 t)).getLsbD (s.bitIdx t).toNat)

/-- Output `o_rdata1` signal of the abstract RF model (bit `bitIdx` of `regs t (i_rreg1 t)`). -/
@[simp] def ServRFModelState.o_rdata1 (s : ServRFModelState) : BVSignal 1 :=
  fun t => BitVec.ofBool ((s.regs t (s.i_rreg1 t)).getLsbD (s.bitIdx t).toNat)

/-- Cycle-by-cycle architectural validity predicate for `ServRFModelState`. -/
def ServRFModelState.valid (s : ServRFModelState) : Prop :=
  s.rreqR 0 = 0#1 ∧
  s.bitIdx 0 = 0#5 ∧
  s.regs 0 0#5 = 0#32 ∧
  (∀ t, s.rreqR (t + 1) = if s.i_rst t == 1#1 then 0#1 else s.i_rreq t) ∧
  (∀ t, s.bitIdx (t + 1) =
    if s.i_rst t == 1#1 || (s.rreqR t ||| s.i_wreq t) == 1#1 then 0#5
    else s.bitIdx t + 1#5) ∧
  (∀ t, s.regs (t + 1) =
    rfStep (s.regs t) (s.bitIdx t)
      (s.i_wen0 t) (s.i_wreg0 t) (s.i_wdata0 t)
      (s.i_wen1 t) (s.i_wreg1 t) (s.i_wdata1 t))

/-- Build a stateless observational `PortMap` from a list of `(name, width, signal)` entries. -/
private def mkBVPortMap {S : Type} (ps : List (String × Σ w : Nat, S → BVSignal w)) :
    PortMap String (RelIO S) :=
  (ps.map fun ⟨name, ⟨w, f⟩⟩ =>
    ((↑name : InternalPort String),
      (⟨BVSignal w, fun s tok s' => s' = s ∧ tok = f s⟩ : RelIO S))).toAssocList

/-- Input port descriptor table of `servRFSpec` (exact alphabetical order matching `serv_rf_rtl.inputPorts`). -/
private def servRFSpecInputs : List (String × Σ w : Nat, ServRFModelState → BVSignal w) := [
  ("clk",      ⟨1, ServRFModelState.clk⟩),
  ("i_rreg0",  ⟨5, ServRFModelState.i_rreg0⟩),
  ("i_rreg1",  ⟨5, ServRFModelState.i_rreg1⟩),
  ("i_rreq",   ⟨1, ServRFModelState.i_rreq⟩),
  ("i_rst",    ⟨1, ServRFModelState.i_rst⟩),
  ("i_wdata0", ⟨1, ServRFModelState.i_wdata0⟩),
  ("i_wdata1", ⟨1, ServRFModelState.i_wdata1⟩),
  ("i_wen0",   ⟨1, ServRFModelState.i_wen0⟩),
  ("i_wen1",   ⟨1, ServRFModelState.i_wen1⟩),
  ("i_wreg0",  ⟨5, ServRFModelState.i_wreg0⟩),
  ("i_wreg1",  ⟨5, ServRFModelState.i_wreg1⟩),
  ("i_wreq",   ⟨1, ServRFModelState.i_wreq⟩)
]

/-- Output port descriptor table of `servRFSpec` (exact alphabetical order matching `serv_rf_rtl.outputPorts`). -/
private def servRFSpecOutputs : List (String × Σ w : Nat, ServRFModelState → BVSignal w) := [
  ("o_rdata0", ⟨1, ServRFModelState.o_rdata0⟩),
  ("o_rdata1", ⟨1, ServRFModelState.o_rdata1⟩),
  ("o_ready",  ⟨1, ServRFModelState.o_ready⟩)
]

/-- Abstract architectural SERV Register File as a Graphiti `StringModule`. -/
def servRFSpec : StringModule ServRFModelState where
  inputs     := mkBVPortMap servRFSpecInputs
  outputs    := mkBVPortMap servRFSpecOutputs
  init_state := ServRFModelState.valid

private theorem assocStateless_mkBVPortMap {S : Type}
    (ps : List (String × Σ w : Nat, S → BVSignal w)) :
    AssocStateless (mkBVPortMap ps) := by
  induction ps with
  | nil => simp [mkBVPortMap, List.toAssocList]
  | cons p ps ih =>
    rcases p with ⟨name, ⟨w, f⟩⟩
    simp only [mkBVPortMap, List.map_cons, List.toAssocList, AssocStateless]
    refine ⟨by grind, ih⟩

/-- `servRFSpec` is `StatelessIO`, ready for compositional `product` / `connect'` with `serv_top`. -/
instance statelessIO_servRFSpec : StatelessIO servRFSpec where
  inputs_stateless  := stateless_of_assoc _ (assocStateless_mkBVPortMap servRFSpecInputs)
  outputs_stateless := stateless_of_assoc _ (assocStateless_mkBVPortMap servRFSpecOutputs)

@[simp] theorem syncValid_servRFSpec {s : ServRFModelState} :
    syncValid servRFSpec s ↔ s.valid := by
  simp [syncValid, servRFSpec]

/-- Architectural invariant: register `x0` (`0#5`) is ALWAYS `0#32` at every cycle `t`. -/
@[simp] theorem servRFModel_x0_zero {s : ServRFModelState} (hv : s.valid) (t : Nat) :
    s.regs t 0#5 = 0#32 := by
  obtain ⟨_, _, hx0, _, _, hregs⟩ := hv
  induction t with
  | zero => assumption
  | succ t ih => simp [hregs t, rfStep, rfWritePort, ih]; grind

/-! ## Part 3: Bitvector & `$mem_v2` Algebraic Helper Lemmas -/

section BitVecHelpers

theorem setBit32_getLsbD (word : BitVec 32) (idx : BitVec 5) (b : BitVec 1)
    (k : Nat) (hk : k < 32) :
    (setBit32 word idx b).getLsbD k =
      if k = idx.toNat then b.getLsbD 0 else word.getLsbD k := by
  have hlt : idx.toNat < 32 := idx.isLt
  simp only [setBit32, applyBitMask, BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hk,
    decide_true, Bool.true_and]
  by_cases heq : k = idx.toNat
  · subst heq
    simp
  · by_cases hlt' : k < idx.toNat
    · simp [heq, hlt']
    · have h1 : (1#32).getLsbD (k - idx.toNat) = false := by
        cases hm : (k - idx.toNat) with
        | zero => omega
        | succ m =>
          rw [BitVec.getLsbD_ofNat]
          simp [Nat.testBit_succ]
      simp [heq, hlt', h1]

private theorem applyBitMask_two_ports {w : Nat} (old d0 e0 d1 e1 : BitVec w) :
    applyBitMask (applyBitMask old d0 (e0 &&& ~~~e1)) d1 e1 =
      applyBitMask (applyBitMask old d0 e0) d1 e1 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  simp only [applyBitMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, hi,
    decide_true, Bool.true_and]
  cases old.getLsbD i <;> cases d0.getLsbD i <;> cases e0.getLsbD i <;>
    cases d1.getLsbD i <;> cases e1.getLsbD i <;> decide

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv1_ofBool_getLsbD0 (x : BitVec 1) : BitVec.ofBool (x.getLsbD 0) = x := by
  revert x; decide

private theorem bv1_and_ofBool (a : BitVec 1) (p : Bool) :
    (a &&& BitVec.ofBool p == 1#1) = (a == 1#1 && p) := by
  revert a p; decide

private theorem ofBool_eq_one_iff (p : Bool) : BitVec.ofBool p = 1#1 ↔ p = true := by
  cases p <;> decide

/-- Simplify `applyMemWritesIdx` on a 2-write-port `$mem_v2` where port 1 has priority over port 0. -/
private theorem applyMemWritesIdx_two_prio1 (offset size width abits : Nat) (env : NetEnv) (t : Nat)
    (wp0 wp1 : MemWrPort) (m : MemArray width)
    (hp0 : wp0.prioMask = [false, false]) (hp1 : wp1.prioMask = [true, false]) :
    applyMemWritesIdx offset size width abits env t [wp0, wp1] (List.range 2) m =
      let a0 := evalBitsW env t abits wp0.addrBits
      let d0 := evalBitsW env t width wp0.dataBits
      let e0 := evalBitsW env t width wp0.enBits
      let a1 := evalBitsW env t abits wp1.addrBits
      let d1 := evalBitsW env t width wp1.dataBits
      let e1 := evalBitsW env t width wp1.enBits
      let eff0 := if a1 == a0 then e0 &&& ~~~e1 else e0
      memWritePort offset size (memWritePort offset size m a0 d0 eff0) a1 d1 e1 := by
  have hr : List.range 2 = [0, 1] := rfl
  simp only [applyMemWritesIdx, effectiveWrMask, List.length_cons, List.length_nil,
    hr, List.foldl_cons, List.foldl_nil, List.getElem?_cons_zero, List.getElem?_cons_succ, hp0, hp1]
  simp

private theorem bv1_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by
  revert x; decide

private theorem bv1_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by
  revert x; decide

private theorem evalBitsW_reduceOr_pair (env : NetEnv) (t : Nat) (b0 b1 : Bit) :
    BitVec.ofBool (evalBitsW env t 2 [b0, b1] != 0#2) =
      BitVec.ofBool (evalBitsW env t 1 [b0] == 1#1 || evalBitsW env t 1 [b1] == 1#1) := by
  simp only [evalBitsW, evalBitsNat]
  cases evalBit env t b0 <;> cases evalBit env t b1 <;> decide

private theorem shr_getLsbD0 (w : BitVec 32) (idx : BitVec 5) :
    (w >>> idx.toNat).getLsbD 0 = w.getLsbD idx.toNat := by
  simp

private theorem evalBitsW_head_bit {w : Nat} (hw : 0 < w) (env : NetEnv) (t : Nat)
    (b : Bit) (bs : List Bit) :
    evalBitsW env t 1 [b] = BitVec.ofBool ((evalBitsW env t w (b :: bs)).getLsbD 0) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]
  simp [hw]

private theorem bitvec5_toNat_eq_iff (a b : BitVec 5) :
    a.toNat = b.toNat ↔ a = b :=
  ⟨BitVec.eq_of_toNat_eq, fun h => by subst h; rfl⟩

/-- Key equivalence between Yosys's 2-write-port `$mem_v2` update (`WR_PRIORITY_MASK = "0100"`)
    and `rfStep` on non-zero registers `r ≠ 0#5`. -/
private theorem mem2port_step_eq_rfStep (mem : MemArray 32) (idx : BitVec 5)
    (wen0 : BitVec 1) (wreg0 : BitVec 5) (wdata0 : BitVec 1)
    (wen1 : BitVec 1) (wreg1 : BitVec 5) (wdata1 : BitVec 1)
    (r : BitVec 5) (hr : r ≠ 0#5) :
    let we0 := wen0 &&& BitVec.ofBool (wreg0 != 0#5)
    let we1 := wen1 &&& BitVec.ofBool (wreg1 != 0#5)
    let mask := (1#32) <<< idx.toNat
    let a0 := if we0 == 1#1 then wreg0 else 0#5
    let d0 := if we0 == 1#1 then wdata0.zeroExtend 32 <<< idx.toNat else 0#32
    let e0 := if we0 == 1#1 then mask else 0#32
    let a1 := if we1 == 1#1 then wreg1 else 0#5
    let d1 := if we1 == 1#1 then wdata1.zeroExtend 32 <<< idx.toNat else 0#32
    let e1 := if we1 == 1#1 then mask else 0#32
    let eff0 := if a1 == a0 then e0 &&& ~~~e1 else e0
    memWritePort 0 32 (memWritePort 0 32 mem a0 d0 eff0) a1 d1 e1 r.toNat =
      rfStep (fun x => if x == 0#5 then 0#32 else mem x.toNat) idx
        wen0 wreg0 wdata0 wen1 wreg1 wdata1 r := by
  intro we0 we1 mask a0 d0 e0 a1 d1 e1 eff0
  have hwe0 : (we0 == 1#1) = (wen0 == 1#1 && wreg0 != 0#5) := bv1_and_ofBool wen0 (wreg0 != 0#5)
  have hwe1 : (we1 == 1#1) = (wen1 == 1#1 && wreg1 != 0#5) := bv1_and_ofBool wen1 (wreg1 != 0#5)
  have hrlt : r.toNat < 32 := r.isLt
  have hrne0 : (r == 0#5) = false := beq_false_of_ne hr
  have hrnatne0 : r.toNat ≠ 0 := by
    intro h; apply hr; apply BitVec.eq_of_toNat_eq; simpa using h
  -- First eliminate `eff0` vs `e0`!
  have hstep_eff :
      memWritePort 0 32 (memWritePort 0 32 mem a0 d0 eff0) a1 d1 e1 r.toNat =
      memWritePort 0 32 (memWritePort 0 32 mem a0 d0 e0) a1 d1 e1 r.toNat := by
    simp only [eff0]
    by_cases ha : a1 = a0
    · simp only [ha, beq_self_eq_true, ↓reduceIte, memWritePort, Nat.zero_le, Nat.zero_add,
        hrlt, true_and]
      by_cases hra : r.toNat = a0.toNat
      · simp only [hra, ↓reduceIte]; apply applyBitMask_two_ports
      · simp [hra]
    · simp [beq_false_of_ne ha]
  rw [hstep_eff]
  simp only [memWritePort, rfStep, rfWritePort, setBit32, Nat.zero_le, Nat.zero_add, hrlt,
    true_and, hrne0, Bool.false_eq_true, ↓reduceIte, a0, d0, e0, a1, d1, e1, mask, hwe0, hwe1]
  cases h0 : (wen0 == 1#1 && wreg0 != 0#5) <;> cases h1 : (wen1 == 1#1 && wreg1 != 0#5)
  · simp [hrnatne0]
  · by_cases hreq1 : r = wreg1
    · subst hreq1; simp [hrnatne0]
    · have hne1 : r.toNat ≠ wreg1.toNat := fun h => hreq1 (BitVec.eq_of_toNat_eq h)
      simp [hrnatne0, hne1, beq_false_of_ne hreq1]
  · by_cases hreq0 : r = wreg0
    · subst hreq0; simp [hrnatne0]
    · have hne0 : r.toNat ≠ wreg0.toNat := fun h => hreq0 (BitVec.eq_of_toNat_eq h)
      simp [hrnatne0, hne0, beq_false_of_ne hreq0]
  · by_cases hreq0 : r = wreg0 <;> by_cases hreq1 : r = wreg1
    · subst hreq0; subst hreq1; simp
    · subst hreq0
      have hne1 : r.toNat ≠ wreg1.toNat := fun h => hreq1 (BitVec.eq_of_toNat_eq h)
      simp [hne1, beq_false_of_ne hreq1]
    · subst hreq1
      have hne0 : r.toNat ≠ wreg0.toNat := fun h => hreq0 (BitVec.eq_of_toNat_eq h)
      simp [hne0, beq_false_of_ne hreq0]
    · have hne0 : r.toNat ≠ wreg0.toNat := fun h => hreq0 (BitVec.eq_of_toNat_eq h)
      have hne1 : r.toNat ≠ wreg1.toNat := fun h => hreq1 (BitVec.eq_of_toNat_eq h)
      simp [hne0, hne1, beq_false_of_ne hreq0, beq_false_of_ne hreq1]

end BitVecHelpers

/-! ## Part 4: Interface & Port-Transfer Helpers (`YosysModule.toStreamModule` ↔ `mkBVPortMap`) -/

section PortMapBridge

private def yosysPortMap (ps : List Port) : PortMap String (RelIO NetEnv) :=
  (ps.map fun p =>
    ((↑p.name : InternalPort String),
      (⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩ : RelIO NetEnv))).toAssocList

private theorem yosys_mkBV_mapVal_eq {S : Type} :
    ∀ (ps₁ : List Port) (ps₂ : List (String × Σ w : Nat, S → BVSignal w)),
      (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.1, p.2.1)) →
      ∀ ident,
        ((yosysPortMap ps₁).mapVal (fun _ => Sigma.fst)).find? ident =
        ((mkBVPortMap ps₂).mapVal (fun _ => Sigma.fst)).find? ident
  | [], [], _, _ => rfl
  | p₁ :: ps₁, ⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂, h, ident => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hname, hlen⟩, htl⟩ := h
    simp only [yosysPortMap, mkBVPortMap, List.map_cons, List.toAssocList,
      AssocList.mapVal, AssocList.find?]
    rw [hname]
    cases ((↑name₂ : InternalPort String) == ident) with
    | true => simp [hlen]
    | false => apply yosys_mkBV_mapVal_eq ps₁ ps₂ htl ident

private theorem cast_bvSignal_transfer {w₁ w₂ : Nat} {T : Type}
    (hw : w₁ = w₂) (hT : BVSignal w₁ = T)
    (v : T) (s₁ : BVSignal w₁) (s₂ : BVSignal w₂)
    (hs : ∀ t, s₁ t = (s₂ t).cast hw.symm)
    (hv : cast hT.symm v = s₁) :
    cast (by rwa [← hw] : BVSignal w₂ = T).symm v = s₂ := by
  subst hw; subst hT
  funext t
  simpa [hs t] using congrFun hv t

private theorem evalBits_eq_cast_of_evalBitsW {w : Nat} (env : NetEnv) (t : Nat)
    (bits : List Bit) (v : BitVec w) (hlen : bits.length = w)
    (heq : evalBitsW env t w bits = v) :
    evalBits env t bits = v.cast hlen.symm := by
  subst hlen
  simpa [evalBitsW_length] using heq

private def obsPort {S : Type} (pm : PortMap String (RelIO S))
    (ident : InternalPort String) (s : S) (v : Σ T : Type, T) : Prop :=
  ∃ h : (pm.getIO ident).1 = v.1, (pm.getIO ident).2 s (h.mpr v.2) s

private theorem obsPort_yosys_to_spec {S : Type} :
    ∀ (ps₁ : List Port) (ps₂ : List (String × Σ w : Nat, S → BVSignal w))
      (env : NetEnv) (s : S),
      (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.1, p.2.1)) →
      List.Forall₂
        (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
        ps₁ ps₂ →
      ∀ ident v,
        obsPort (yosysPortMap ps₁) ident env v →
        obsPort (mkBVPortMap ps₂) ident s v
  | [], [], _, _, _, _, ident, v, hp => by
    have hget : (yosysPortMap []).getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
      simp [yosysPortMap, List.toAssocList, PortMap.getIO]
    unfold obsPort at hp; rw [hget] at hp; obtain ⟨_, h⟩ := hp; cases h
  | p₁ :: ps₁, ⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂, env, s, hsig, hrel, ident, v, hp => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsig
    obtain ⟨⟨hname, hlen⟩, htl⟩ := hsig
    cases hrel with
    | cons hhd hrel_tl =>
      unfold obsPort at hp ⊢
      by_cases heq : (↑p₁.name : InternalPort String) = ident
      · have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = true := beq_iff_eq.mpr heq
        have hbeq2 : ((↑name₂ : InternalPort String) == ident) = true := by rwa [← hname]
        have hg1 : (yosysPortMap (p₁ :: ps₁)).getIO ident =
            ⟨BVSignal p₁.bits.length, fun env tok env' =>
              env' = env ∧ tok = fun t => evalBits env t p₁.bits⟩ := by
          simp [yosysPortMap, List.toAssocList, PortMap.getIO, hbeq1]
        have hg2 : (mkBVPortMap (⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂)).getIO ident =
            ⟨BVSignal w₂, fun s tok s' => s' = s ∧ tok = f₂ s⟩ := by
          simp [mkBVPortMap, List.toAssocList, PortMap.getIO, hbeq2]
        rw [hg1] at hp; rw [hg2]
        obtain ⟨hT, _, hv'⟩ := hp
        have hT' : BVSignal w₂ = v.1 := by rwa [← hlen]
        refine ⟨hT', rfl, ?_⟩
        apply cast_bvSignal_transfer hlen hT v.2 (fun t => evalBits env t p₁.bits) (f₂ s)
        · intro t
          apply evalBits_eq_cast_of_evalBitsW env t p₁.bits (f₂ s t) hlen (hhd t)
        · assumption
      · have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = false := beq_false_of_ne heq
        have hbeq2 : ((↑name₂ : InternalPort String) == ident) = false := by rwa [← hname]
        have hg1 : (yosysPortMap (p₁ :: ps₁)).getIO ident = (yosysPortMap ps₁).getIO ident := by
          simp [yosysPortMap, List.toAssocList, PortMap.getIO, hbeq1]
        have hg2 : (mkBVPortMap (⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂)).getIO ident =
            (mkBVPortMap ps₂).getIO ident := by
          simp [mkBVPortMap, List.toAssocList, PortMap.getIO, hbeq2]
        rw [hg1] at hp; rw [hg2]
        apply obsPort_yosys_to_spec ps₁ ps₂ env s htl hrel_tl ident v hp

private theorem obsPort_spec_to_yosys {S : Type} :
    ∀ (ps₁ : List Port) (ps₂ : List (String × Σ w : Nat, S → BVSignal w))
      (env : NetEnv) (s : S),
      (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.1, p.2.1)) →
      List.Forall₂
        (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
        ps₁ ps₂ →
      ∀ ident v,
        obsPort (mkBVPortMap ps₂) ident s v →
        obsPort (yosysPortMap ps₁) ident env v
  | [], [], _, _, _, _, ident, v, hp => by
    have hget : (mkBVPortMap (S := S) []).getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
      simp [mkBVPortMap, List.toAssocList, PortMap.getIO]
    unfold obsPort at hp; rw [hget] at hp; obtain ⟨_, h⟩ := hp; cases h
  | p₁ :: ps₁, ⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂, env, s, hsig, hrel, ident, v, hp => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsig
    obtain ⟨⟨hname, hlen⟩, htl⟩ := hsig
    cases hrel with
    | cons hhd hrel_tl =>
      unfold obsPort at hp ⊢
      by_cases heq : (↑name₂ : InternalPort String) = ident
      · have hbeq2 : ((↑name₂ : InternalPort String) == ident) = true := beq_iff_eq.mpr heq
        have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = true := by rwa [hname]
        have hg1 : (yosysPortMap (p₁ :: ps₁)).getIO ident =
            ⟨BVSignal p₁.bits.length, fun env tok env' =>
              env' = env ∧ tok = fun t => evalBits env t p₁.bits⟩ := by
          simp [yosysPortMap, List.toAssocList, PortMap.getIO, hbeq1]
        have hg2 : (mkBVPortMap (⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂)).getIO ident =
            ⟨BVSignal w₂, fun s tok s' => s' = s ∧ tok = f₂ s⟩ := by
          simp [mkBVPortMap, List.toAssocList, PortMap.getIO, hbeq2]
        rw [hg2] at hp; rw [hg1]
        obtain ⟨hT, _, hv'⟩ := hp
        have hT' : BVSignal p₁.bits.length = v.1 := by rwa [hlen]
        refine ⟨hT', rfl, ?_⟩
        apply cast_bvSignal_transfer hlen.symm hT v.2 (f₂ s) (fun t => evalBits env t p₁.bits)
        · intro t
          have h1 := evalBits_eq_cast_of_evalBitsW env t p₁.bits (f₂ s t) hlen (hhd t)
          subst hlen
          simpa using h1.symm
        · assumption
      · have hbeq2 : ((↑name₂ : InternalPort String) == ident) = false := beq_false_of_ne heq
        have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = false := by rwa [hname]
        have hg1 : (yosysPortMap (p₁ :: ps₁)).getIO ident = (yosysPortMap ps₁).getIO ident := by
          simp [yosysPortMap, List.toAssocList, PortMap.getIO, hbeq1]
        have hg2 : (mkBVPortMap (⟨name₂, ⟨w₂, f₂⟩⟩ :: ps₂)).getIO ident =
            (mkBVPortMap ps₂).getIO ident := by
          simp [mkBVPortMap, List.toAssocList, PortMap.getIO, hbeq2]
        rw [hg2] at hp; rw [hg1]
        apply obsPort_spec_to_yosys ps₁ ps₂ env s htl hrel_tl ident v hp

end PortMapBridge

/-! ## Part 5: Bidirectional Cycle-Exact Equivalence (`serv_rf_rtl.toStreamModule ≃_sync servRFSpec`) -/

private theorem serv_rf_rtl_in_sig :
    (serv_rf_rtl.inputPorts.map fun p => (p.name, p.bits.length)) =
      (servRFSpecInputs.map fun p => (p.1, p.2.1)) := rfl

private theorem serv_rf_rtl_out_sig :
    (serv_rf_rtl.outputPorts.map fun p => (p.name, p.bits.length)) =
      (servRFSpecOutputs.map fun p => (p.1, p.2.1)) := rfl

theorem serv_rf_rtl_matchInterface_spec :
    MatchInterface serv_rf_rtl.toStreamModule servRFSpec := by
  apply MatchInterface_simpler
  · intro ident
    apply yosys_mkBV_mapVal_eq serv_rf_rtl.inputPorts servRFSpecInputs serv_rf_rtl_in_sig ident
  · intro ident
    apply yosys_mkBV_mapVal_eq serv_rf_rtl.outputPorts servRFSpecOutputs serv_rf_rtl_out_sig ident

theorem serv_rf_spec_matchInterface_rtl :
    MatchInterface servRFSpec serv_rf_rtl.toStreamModule := by
  apply MatchInterface_simpler
  · intro ident
    symm
    apply yosys_mkBV_mapVal_eq serv_rf_rtl.inputPorts servRFSpecInputs serv_rf_rtl_in_sig ident
  · intro ident
    symm
    apply yosys_mkBV_mapVal_eq serv_rf_rtl.outputPorts servRFSpecOutputs serv_rf_rtl_out_sig ident

/-- **Forward Refinement (`serv_rf_rtl ⊑_sync servRFSpec`):**
    Every valid execution of the real Yosys-synthesized `$mem_v2` RTL register file
    is matched cycle-for-cycle on all 15 ports by a valid architectural `ServRFModelState`. -/
theorem serv_rf_rtl_refines_spec :
    serv_rf_rtl.toStreamModule ⊑_sync servRFSpec := by
  refine ⟨serv_rf_rtl_matchInterface_spec, fun env hv => ?_⟩
  rw [syncValid_toStreamModule] at hv
  -- Extract all 25 cell constraints and power-on init attributes from `serv_rf_rtl.valid env`
  have hBitIdx0 : serv_rf_rtl.netSig env "bit_idx" 5 0 = 0#5 :=
    evalBitsW_zero_of_inits (serv_rf_rtl.netBits "bit_idx") (0#5) hv
  have hRreqR0 : serv_rf_rtl.netSig env "rreq_r" 1 0 = 0#1 :=
    evalBitsW_zero_of_inits (serv_rf_rtl.netBits "rreq_r") (0#1) hv
  have hDffBit := hv.cell "$auto$ff.cc:337:slice$70"
  have hDffReq := hv.cell "$auto$ff.cc:337:slice$73"
  have hRstOr  := hv.cell "$auto$simple.cc:256:combine_resets$72"
  have hMux37  := hv.cell "$procmux$37"
  have hMux40  := hv.cell "$procmux$40"
  have hMux43  := hv.cell "$procmux$43"
  have hMux46  := hv.cell "$procmux$46"
  have hMux49  := hv.cell "$procmux$49"
  have hMux52  := hv.cell "$procmux$52"
  have hOrRdy  := hv.cell "$serv_rf_rtl.v:44$or$3"
  have hAnd0   := hv.cell "$serv_rf_rtl.v:46$and$5"
  have hNe0    := hv.cell "$serv_rf_rtl.v:46$ne$4"
  have hAnd1   := hv.cell "$serv_rf_rtl.v:47$and$7"
  have hNe1    := hv.cell "$serv_rf_rtl.v:47$ne$6"
  have hAdd    := hv.cell "$serv_rf_rtl.v:55$add$15"
  have hShl20  := hv.cell "$serv_rf_rtl.v:59$shl$20"
  have hShl25  := hv.cell "$serv_rf_rtl.v:61$shl$25"
  have hShl26  := hv.cell "$serv_rf_rtl.v:61$shl$26"
  have hShr28  := hv.cell "$serv_rf_rtl.v:64$shr$28"
  have hShr30  := hv.cell "$serv_rf_rtl.v:65$shr$30"
  have hEq31   := hv.cell "$serv_rf_rtl.v:67$eq$31"
  have hMux32  := hv.cell "$serv_rf_rtl.v:67$ternary$32"
  have hEq33   := hv.cell "$serv_rf_rtl.v:68$eq$33"
  have hMux34  := hv.cell "$serv_rf_rtl.v:68$ternary$34"
  have hMem    := hv.cell "regs"
  yosys_simp [serv_rf_rtl] at hBitIdx0 hRreqR0 hDffBit hDffReq hRstOr
  yosys_simp [serv_rf_rtl] at hMux37 hMux40 hMux43 hMux46 hMux49 hMux52
  yosys_simp [serv_rf_rtl] at hOrRdy hAnd0 hNe0 hAnd1 hNe1 hAdd hShl20 hShl25 hShl26
  yosys_simp [serv_rf_rtl] at hShr28 hShr30 hEq31 hMux32 hEq33 hMux34 hMem
  obtain ⟨mem, hMemStep, hRd0, hRd1⟩ := hMem
  let s : ServRFModelState := {
    regs     := fun t r => if r == 0#5 then 0#32 else mem t r.toNat
    bitIdx   := serv_rf_rtl.netSig env "bit_idx" 5
    rreqR    := serv_rf_rtl.netSig env "rreq_r" 1
    clk      := serv_rf_rtl.portSig env "clk" 1
    i_rst    := serv_rf_rtl.portSig env "i_rst" 1
    i_rreq   := serv_rf_rtl.portSig env "i_rreq" 1
    i_wreq   := serv_rf_rtl.portSig env "i_wreq" 1
    i_wreg0  := serv_rf_rtl.portSig env "i_wreg0" 5
    i_wreg1  := serv_rf_rtl.portSig env "i_wreg1" 5
    i_wen0   := serv_rf_rtl.portSig env "i_wen0" 1
    i_wen1   := serv_rf_rtl.portSig env "i_wen1" 1
    i_wdata0 := serv_rf_rtl.portSig env "i_wdata0" 1
    i_wdata1 := serv_rf_rtl.portSig env "i_wdata1" 1
    i_rreg0  := serv_rf_rtl.portSig env "i_rreg0" 5
    i_rreg1  := serv_rf_rtl.portSig env "i_rreg1" 5
  }
  have hValidS : s.valid := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · yosys_simp [serv_rf_rtl, s]; assumption
    · yosys_simp [serv_rf_rtl, s]; assumption
    · simp [s]
    · intro t
      yosys_simp [serv_rf_rtl, s]
      apply hDffReq t
    · intro t
      yosys_simp [serv_rf_rtl, s]
      rw [hDffBit t, hAdd t, hRstOr t, evalBitsW_reduceOr_pair, hOrRdy t]
      simp [ofBool_eq_one_iff]
    · intro t
      funext r
      by_cases hr0 : r = 0#5
      · subst hr0; simp [s, rfStep, rfWritePort]; grind
      · have hr0b : (r == 0#5) = false := beq_false_of_ne hr0
        simp only [s, hr0b, Bool.false_eq_true, ↓reduceIte]
        have hstep := congrFun (hMemStep t) r.toNat
        rw [applyMemWritesIdx_two_prio1 _ _ _ _ _ _ _ _ _ rfl rfl] at hstep
        dsimp only at hstep
        rw [hstep, hMux52 t, hMux49 t, hMux46 t, hMux43 t, hMux40 t, hMux37 t,
            hAnd0 t, hNe0 t, hAnd1 t, hNe1 t, hShl20 t, hShl25 t, hShl26 t]
        dsimp only [YosysModule.portSig, YosysModule.netSig, serv_rf_rtl,
          YosysModule.portBits, YosysModule.netBits, YosysModule.findPort?, YosysModule.findNet?]
        simp only [evalMux]
        apply mem2port_step_eq_rfStep (mem t) _ _ _ _ _ _ _ r hr0
  have hOutEq : List.Forall₂
      (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
      serv_rf_rtl.outputPorts servRFSpecOutputs := by
    dsimp only [serv_rf_rtl, servRFSpecOutputs, YosysModule.outputPorts, List.filter]
    refine List.Forall₂.cons ?_ (List.Forall₂.cons ?_ (List.Forall₂.cons ?_ List.Forall₂.nil))
    · intro t
      yosys_simp [serv_rf_rtl, s]
      rw [hMux32 t, hEq31 t, evalBitsW_head_bit (w := 32) (by omega), hShr28 t, hRd0 t]
      by_cases hr : evalBitsW env t 5 [.net 21, .net 22, .net 23, .net 24, .net 25] = 0#5
      · simp [evalMux, hr]
      · simp [evalMux, hr, beq_false_of_ne hr]
    · intro t
      yosys_simp [serv_rf_rtl, s]
      rw [hMux34 t, hEq33 t, evalBitsW_head_bit (w := 32) (by omega), hShr30 t, hRd1 t]
      by_cases hr : evalBitsW env t 5 [.net 26, .net 27, .net 28, .net 29, .net 30] = 0#5
      · simp [evalMux, hr]
      · simp [evalMux, hr, beq_false_of_ne hr]
    · intro t
      yosys_simp [serv_rf_rtl, s]
      apply hOrRdy t
  have hInEq : List.Forall₂
      (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
      serv_rf_rtl.inputPorts servRFSpecInputs := by
    dsimp only [serv_rf_rtl, servRFSpecInputs, YosysModule.inputPorts, List.filter]
    repeat' (first | constructor | (intro t; rfl))
  refine ⟨s, syncValid_servRFSpec.mpr hValidS, ?_, ?_⟩
  · intro ident v hp
    apply obsPort_yosys_to_spec serv_rf_rtl.inputPorts servRFSpecInputs env s
      serv_rf_rtl_in_sig hInEq ident v hp
  · intro ident v hp
    apply obsPort_yosys_to_spec serv_rf_rtl.outputPorts servRFSpecOutputs env s
      serv_rf_rtl_out_sig hOutEq ident v hp

/-- Explicit NetEnv witness constructing all 411 net bits of `serv_rf_rtl` directly from
    any abstract `ServRFModelState`, arranged as a balanced decision tree for fast evaluation. -/
private def mkRFEnv (s : ServRFModelState) : NetEnv := fun t nid =>
  let oReady  := s.o_ready t
  let bitIdx  := s.bitIdx t
  let bitMask := (1#32) <<< bitIdx.toNat
  let ne0     := BitVec.ofBool (s.i_wreg0 t != 0#5)
  let ne1     := BitVec.ofBool (s.i_wreg1 t != 0#5)
  let we0     := s.i_wen0 t &&& ne0
  let we1     := s.i_wen1 t &&& ne1
  let wsh0    := (s.i_wdata0 t).zeroExtend 32 <<< bitIdx.toNat
  let wsh1    := (s.i_wdata1 t).zeroExtend 32 <<< bitIdx.toNat
  let rword0  := s.regs t (s.i_rreg0 t)
  let rword1  := s.regs t (s.i_rreg1 t)
  let rshift0 := rword0 >>> bitIdx.toNat
  let rshift1 := rword1 >>> bitIdx.toNat
  let eq0     := BitVec.ofBool (s.i_rreg0 t == 0#5)
  let eq1     := BitVec.ofBool (s.i_rreg1 t == 0#5)
  if nid < 179 then
    if nid < 33 then
      if nid < 17 then
        if nid < 7 then
          if nid = 2 then (s.clk t).getLsbD 0
          else if nid = 3 then (s.i_rst t).getLsbD 0
          else if nid = 4 then (s.i_rreq t).getLsbD 0
          else if nid = 5 then (s.i_wreq t).getLsbD 0
          else if nid = 6 then oReady.getLsbD 0
          else false
        else if nid < 12 then (s.i_wreg0 t).getLsbD (nid - 7)
        else (s.i_wreg1 t).getLsbD (nid - 12)
      else if nid < 26 then
        if nid < 21 then
          if nid = 17 then (s.i_wen0 t).getLsbD 0
          else if nid = 18 then (s.i_wen1 t).getLsbD 0
          else if nid = 19 then (s.i_wdata0 t).getLsbD 0
          else (s.i_wdata1 t).getLsbD 0
        else (s.i_rreg0 t).getLsbD (nid - 21)
      else if nid < 31 then (s.i_rreg1 t).getLsbD (nid - 26)
      else if nid = 31 then (s.o_rdata0 t).getLsbD 0
      else (s.o_rdata1 t).getLsbD 0
    else if nid < 78 then
      if nid < 43 then
        if nid < 38 then (bitIdx + 1#5).getLsbD (nid - 33)
        else bitIdx.getLsbD (nid - 38)
      else if nid < 45 then
        if nid = 43 then (BitVec.ofBool (s.i_rst t == 1#1 || oReady == 1#1)).getLsbD 0
        else (s.rreqR t).getLsbD 0
      else if nid < 77 then bitMask.getLsbD (nid - 45)
      else we1.getLsbD 0
    else if nid < 142 then
      if nid < 110 then (if we1 == 1#1 then bitMask else 0#32).getLsbD (nid - 78)
      else wsh1.getLsbD (nid - 110)
    else if nid < 174 then (if we1 == 1#1 then wsh1 else 0#32).getLsbD (nid - 142)
    else (if we1 == 1#1 then s.i_wreg1 t else 0#5).getLsbD (nid - 174)
  else if nid < 283 then
    if nid < 212 then
      if nid = 179 then we0.getLsbD 0
      else (if we0 == 1#1 then bitMask else 0#32).getLsbD (nid - 180)
    else if nid < 276 then
      if nid < 244 then wsh0.getLsbD (nid - 212)
      else (if we0 == 1#1 then wsh0 else 0#32).getLsbD (nid - 244)
    else if nid < 281 then (if we0 == 1#1 then s.i_wreg0 t else 0#5).getLsbD (nid - 276)
    else if nid = 281 then ne0.getLsbD 0
    else ne1.getLsbD 0
  else if nid < 379 then
    if nid < 347 then
      if nid < 315 then rword0.getLsbD (nid - 283)
      else rshift0.getLsbD (nid - 315)
    else rword1.getLsbD (nid - 347)
  else if nid < 411 then rshift1.getLsbD (nid - 379)
  else if nid = 411 then eq0.getLsbD 0
  else if nid = 412 then eq1.getLsbD 0
  else false

private theorem evalBitsW_of_range {w lo : Nat} (env : NetEnv) (t : Nat)
    (bits : List Bit) (v : BitVec w)
    (hbits : bits = (List.range w).map (fun i => Bit.net (lo + i)) := by rfl)
    (henv : ∀ i, i < w → env t (lo + i) = v.getLsbD i) :
    evalBitsW env t w bits = v := by
  subst hbits
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and, List.length_map, List.length_range, ↓reduceDIte,
    List.getElem_map, List.getElem_range, evalBit]
  apply henv i hi

private theorem evalBitsW_single_net (env : NetEnv) (t nid : Nat) (v : BitVec 1)
    (henv : env t nid = v.getLsbD 0) :
    evalBitsW env t 1 [.net nid] = v := by
  rw [evalBitsW_singleton, evalBit, henv, bv1_ofBool_getLsbD0]

private theorem mkRFEnv_eval_range {w lo : Nat} (s : ServRFModelState) (t : Nat)
    (bits : List Bit) (v : BitVec w)
    (hbits : bits = (List.range w).map (fun i => Bit.net (lo + i)) := by rfl)
    (henv : ∀ i, i < w → mkRFEnv s t (lo + i) = v.getLsbD i) :
    evalBitsW (mkRFEnv s) t w bits = v :=
  evalBitsW_of_range (mkRFEnv s) t bits v hbits henv

private theorem ite_true_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := by
  simp [h]

private theorem ite_false_eq {α : Type} {c : Prop} [Decidable c] {a b : α} (h : ¬c) :
    (if c then a else b) = b := by
  simp [h]

/-- Linearly evaluate `mkRFEnv s t (lo + i)` down the depth-5 decision tree. -/
macro "eval_mkRFEnv_range" : tactic =>
  `(tactic| (
    intro i hi
    dsimp only [mkRFEnv]
    repeat (first
      | rw [ite_true_eq (by omega)]
      | rw [ite_false_eq (by omega)])
    simp only [Nat.add_sub_cancel_left]
  ))

/-- **Reverse Refinement (`servRFSpec ⊑_sync serv_rf_rtl`):**
    Every valid architectural trace of `servRFSpec` is realized cycle-for-cycle by a
    valid `NetEnv` of the Yosys-synthesized `$mem_v2` RTL register file. -/
theorem serv_rf_spec_refines_rtl :
    servRFSpec ⊑_sync serv_rf_rtl.toStreamModule := by
  refine ⟨serv_rf_spec_matchInterface_rtl, fun s hv => ?_⟩
  rw [syncValid_servRFSpec] at hv
  let env := mkRFEnv s
  -- Clean bus evaluation lemmas for every contiguous net range in `mkRFEnv s`
  have eClk  : ∀ t, evalBitsW env t 1 [.net 2] = s.clk t :=
    fun t => evalBitsW_single_net env t 2 _ (by simp [env, mkRFEnv])
  have eRst  : ∀ t, evalBitsW env t 1 [.net 3] = s.i_rst t :=
    fun t => evalBitsW_single_net env t 3 _ (by simp [env, mkRFEnv])
  have eRreq : ∀ t, evalBitsW env t 1 [.net 4] = s.i_rreq t :=
    fun t => evalBitsW_single_net env t 4 _ (by simp [env, mkRFEnv])
  have eWreq : ∀ t, evalBitsW env t 1 [.net 5] = s.i_wreq t :=
    fun t => evalBitsW_single_net env t 5 _ (by simp [env, mkRFEnv])
  have eRdy  : ∀ t, evalBitsW env t 1 [.net 6] = s.o_ready t :=
    fun t => evalBitsW_single_net env t 6 _ (by simp [env, mkRFEnv])
  have eWreg0 : ∀ t, evalBitsW env t 5 [.net 7, .net 8, .net 9, .net 10, .net 11] = s.i_wreg0 t :=
    fun t => mkRFEnv_eval_range (lo := 7) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWreg1 : ∀ t, evalBitsW env t 5 [.net 12, .net 13, .net 14, .net 15, .net 16] = s.i_wreg1 t :=
    fun t => mkRFEnv_eval_range (lo := 12) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWen0 : ∀ t, evalBitsW env t 1 [.net 17] = s.i_wen0 t :=
    fun t => evalBitsW_single_net env t 17 _ (by simp [env, mkRFEnv])
  have eWen1 : ∀ t, evalBitsW env t 1 [.net 18] = s.i_wen1 t :=
    fun t => evalBitsW_single_net env t 18 _ (by simp [env, mkRFEnv])
  have eWdat0 : ∀ t, evalBitsW env t 1 [.net 19] = s.i_wdata0 t :=
    fun t => evalBitsW_single_net env t 19 _ (by simp [env, mkRFEnv])
  have eWdat1 : ∀ t, evalBitsW env t 1 [.net 20] = s.i_wdata1 t :=
    fun t => evalBitsW_single_net env t 20 _ (by simp [env, mkRFEnv])
  have eRreg0 : ∀ t, evalBitsW env t 5 [.net 21, .net 22, .net 23, .net 24, .net 25] = s.i_rreg0 t :=
    fun t => mkRFEnv_eval_range (lo := 21) s t _ _ rfl (by eval_mkRFEnv_range)
  have eRreg1 : ∀ t, evalBitsW env t 5 [.net 26, .net 27, .net 28, .net 29, .net 30] = s.i_rreg1 t :=
    fun t => mkRFEnv_eval_range (lo := 26) s t _ _ rfl (by eval_mkRFEnv_range)
  have eRdat0 : ∀ t, evalBitsW env t 1 [.net 31] = s.o_rdata0 t :=
    fun t => evalBitsW_single_net env t 31 _ (by simp [env, mkRFEnv])
  have eRdat1 : ∀ t, evalBitsW env t 1 [.net 32] = s.o_rdata1 t :=
    fun t => evalBitsW_single_net env t 32 _ (by simp [env, mkRFEnv])
  have eInc : ∀ t, evalBitsW env t 5 [.net 33, .net 34, .net 35, .net 36, .net 37] = s.bitIdx t + 1#5 :=
    fun t => mkRFEnv_eval_range (lo := 33) s t _ _ rfl (by eval_mkRFEnv_range)
  have eBitIdx : ∀ t, evalBitsW env t 5 [.net 38, .net 39, .net 40, .net 41, .net 42] = s.bitIdx t :=
    fun t => mkRFEnv_eval_range (lo := 38) s t _ _ rfl (by eval_mkRFEnv_range)
  have eSrst : ∀ t, evalBitsW env t 1 [.net 43] =
      BitVec.ofBool (s.i_rst t == 1#1 || s.o_ready t == 1#1) :=
    fun t => evalBitsW_single_net env t 43 _ (by simp [env, mkRFEnv])
  have eRreqR : ∀ t, evalBitsW env t 1 [.net 44] = s.rreqR t :=
    fun t => evalBitsW_single_net env t 44 _ (by simp [env, mkRFEnv])
  have eMask : ∀ t, evalBitsW env t 32
      [.net 45, .net 46, .net 47, .net 48, .net 49, .net 50, .net 51, .net 52,
       .net 53, .net 54, .net 55, .net 56, .net 57, .net 58, .net 59, .net 60,
       .net 61, .net 62, .net 63, .net 64, .net 65, .net 66, .net 67, .net 68,
       .net 69, .net 70, .net 71, .net 72, .net 73, .net 74, .net 75, .net 76] =
      (1#32) <<< (s.bitIdx t).toNat :=
    fun t => mkRFEnv_eval_range (lo := 45) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWe1 : ∀ t, evalBitsW env t 1 [.net 77] = s.i_wen1 t &&& BitVec.ofBool (s.i_wreg1 t != 0#5) :=
    fun t => evalBitsW_single_net env t 77 _ (by simp [env, mkRFEnv])
  have eWrEn1 : ∀ t, evalBitsW env t 32
      [.net 78, .net 79, .net 80, .net 81, .net 82, .net 83, .net 84, .net 85,
       .net 86, .net 87, .net 88, .net 89, .net 90, .net 91, .net 92, .net 93,
       .net 94, .net 95, .net 96, .net 97, .net 98, .net 99, .net 100, .net 101,
       .net 102, .net 103, .net 104, .net 105, .net 106, .net 107, .net 108, .net 109] =
      if (s.i_wen1 t &&& BitVec.ofBool (s.i_wreg1 t != 0#5)) == 1#1 then
        (1#32) <<< (s.bitIdx t).toNat else 0#32 :=
    fun t => mkRFEnv_eval_range (lo := 78) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWsh1 : ∀ t, evalBitsW env t 32
      [.net 110, .net 111, .net 112, .net 113, .net 114, .net 115, .net 116, .net 117,
       .net 118, .net 119, .net 120, .net 121, .net 122, .net 123, .net 124, .net 125,
       .net 126, .net 127, .net 128, .net 129, .net 130, .net 131, .net 132, .net 133,
       .net 134, .net 135, .net 136, .net 137, .net 138, .net 139, .net 140, .net 141] =
      (s.i_wdata1 t).zeroExtend 32 <<< (s.bitIdx t).toNat :=
    fun t => mkRFEnv_eval_range (lo := 110) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWrDat1 : ∀ t, evalBitsW env t 32
      [.net 142, .net 143, .net 144, .net 145, .net 146, .net 147, .net 148, .net 149,
       .net 150, .net 151, .net 152, .net 153, .net 154, .net 155, .net 156, .net 157,
       .net 158, .net 159, .net 160, .net 161, .net 162, .net 163, .net 164, .net 165,
       .net 166, .net 167, .net 168, .net 169, .net 170, .net 171, .net 172, .net 173] =
      if (s.i_wen1 t &&& BitVec.ofBool (s.i_wreg1 t != 0#5)) == 1#1 then
        (s.i_wdata1 t).zeroExtend 32 <<< (s.bitIdx t).toNat else 0#32 :=
    fun t => mkRFEnv_eval_range (lo := 142) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWrAdr1 : ∀ t, evalBitsW env t 5 [.net 174, .net 175, .net 176, .net 177, .net 178] =
      if (s.i_wen1 t &&& BitVec.ofBool (s.i_wreg1 t != 0#5)) == 1#1 then s.i_wreg1 t else 0#5 :=
    fun t => mkRFEnv_eval_range (lo := 174) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWe0 : ∀ t, evalBitsW env t 1 [.net 179] = s.i_wen0 t &&& BitVec.ofBool (s.i_wreg0 t != 0#5) :=
    fun t => evalBitsW_single_net env t 179 _ (by simp [env, mkRFEnv])
  have eWrEn0 : ∀ t, evalBitsW env t 32
      [.net 180, .net 181, .net 182, .net 183, .net 184, .net 185, .net 186, .net 187,
       .net 188, .net 189, .net 190, .net 191, .net 192, .net 193, .net 194, .net 195,
       .net 196, .net 197, .net 198, .net 199, .net 200, .net 201, .net 202, .net 203,
       .net 204, .net 205, .net 206, .net 207, .net 208, .net 209, .net 210, .net 211] =
      if (s.i_wen0 t &&& BitVec.ofBool (s.i_wreg0 t != 0#5)) == 1#1 then
        (1#32) <<< (s.bitIdx t).toNat else 0#32 :=
    fun t => mkRFEnv_eval_range (lo := 180) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWsh0 : ∀ t, evalBitsW env t 32
      [.net 212, .net 213, .net 214, .net 215, .net 216, .net 217, .net 218, .net 219,
       .net 220, .net 221, .net 222, .net 223, .net 224, .net 225, .net 226, .net 227,
       .net 228, .net 229, .net 230, .net 231, .net 232, .net 233, .net 234, .net 235,
       .net 236, .net 237, .net 238, .net 239, .net 240, .net 241, .net 242, .net 243] =
      (s.i_wdata0 t).zeroExtend 32 <<< (s.bitIdx t).toNat :=
    fun t => mkRFEnv_eval_range (lo := 212) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWrDat0 : ∀ t, evalBitsW env t 32
      [.net 244, .net 245, .net 246, .net 247, .net 248, .net 249, .net 250, .net 251,
       .net 252, .net 253, .net 254, .net 255, .net 256, .net 257, .net 258, .net 259,
       .net 260, .net 261, .net 262, .net 263, .net 264, .net 265, .net 266, .net 267,
       .net 268, .net 269, .net 270, .net 271, .net 272, .net 273, .net 274, .net 275] =
      if (s.i_wen0 t &&& BitVec.ofBool (s.i_wreg0 t != 0#5)) == 1#1 then
        (s.i_wdata0 t).zeroExtend 32 <<< (s.bitIdx t).toNat else 0#32 :=
    fun t => mkRFEnv_eval_range (lo := 244) s t _ _ rfl (by eval_mkRFEnv_range)
  have eWrAdr0 : ∀ t, evalBitsW env t 5 [.net 276, .net 277, .net 278, .net 279, .net 280] =
      if (s.i_wen0 t &&& BitVec.ofBool (s.i_wreg0 t != 0#5)) == 1#1 then s.i_wreg0 t else 0#5 :=
    fun t => mkRFEnv_eval_range (lo := 276) s t _ _ rfl (by eval_mkRFEnv_range)
  have eNe0 : ∀ t, evalBitsW env t 1 [.net 281] = BitVec.ofBool (s.i_wreg0 t != 0#5) :=
    fun t => evalBitsW_single_net env t 281 _ (by simp [env, mkRFEnv])
  have eNe1 : ∀ t, evalBitsW env t 1 [.net 282] = BitVec.ofBool (s.i_wreg1 t != 0#5) :=
    fun t => evalBitsW_single_net env t 282 _ (by simp [env, mkRFEnv])
  have eRw0 : ∀ t, evalBitsW env t 32
      [.net 283, .net 284, .net 285, .net 286, .net 287, .net 288, .net 289, .net 290,
       .net 291, .net 292, .net 293, .net 294, .net 295, .net 296, .net 297, .net 298,
       .net 299, .net 300, .net 301, .net 302, .net 303, .net 304, .net 305, .net 306,
       .net 307, .net 308, .net 309, .net 310, .net 311, .net 312, .net 313, .net 314] =
      s.regs t (s.i_rreg0 t) :=
    fun t => mkRFEnv_eval_range (lo := 283) s t _ _ rfl (by eval_mkRFEnv_range)
  have eRsh0 : ∀ t, evalBitsW env t 32
      [.net 315, .net 316, .net 317, .net 318, .net 319, .net 320, .net 321, .net 322,
       .net 323, .net 324, .net 325, .net 326, .net 327, .net 328, .net 329, .net 330,
       .net 331, .net 332, .net 333, .net 334, .net 335, .net 336, .net 337, .net 338,
       .net 339, .net 340, .net 341, .net 342, .net 343, .net 344, .net 345, .net 346] =
      s.regs t (s.i_rreg0 t) >>> (s.bitIdx t).toNat :=
    fun t => mkRFEnv_eval_range (lo := 315) s t _ _ rfl (by eval_mkRFEnv_range)
  have eRw1 : ∀ t, evalBitsW env t 32
      [.net 347, .net 348, .net 349, .net 350, .net 351, .net 352, .net 353, .net 354,
       .net 355, .net 356, .net 357, .net 358, .net 359, .net 360, .net 361, .net 362,
       .net 363, .net 364, .net 365, .net 366, .net 367, .net 368, .net 369, .net 370,
       .net 371, .net 372, .net 373, .net 374, .net 375, .net 376, .net 377, .net 378] =
      s.regs t (s.i_rreg1 t) :=
    fun t => mkRFEnv_eval_range (lo := 347) s t _ _ rfl (by eval_mkRFEnv_range)
  have eRsh1 : ∀ t, evalBitsW env t 32
      [.net 379, .net 380, .net 381, .net 382, .net 383, .net 384, .net 385, .net 386,
       .net 387, .net 388, .net 389, .net 390, .net 391, .net 392, .net 393, .net 394,
       .net 395, .net 396, .net 397, .net 398, .net 399, .net 400, .net 401, .net 402,
       .net 403, .net 404, .net 405, .net 406, .net 407, .net 408, .net 409, .net 410] =
      s.regs t (s.i_rreg1 t) >>> (s.bitIdx t).toNat :=
    fun t => mkRFEnv_eval_range (lo := 379) s t _ _ rfl (by eval_mkRFEnv_range)
  have eEq0 : ∀ t, evalBitsW env t 1 [.net 411] = BitVec.ofBool (s.i_rreg0 t == 0#5) :=
    fun t => evalBitsW_single_net env t 411 _ (by simp [env, mkRFEnv])
  have eEq1 : ∀ t, evalBitsW env t 1 [.net 412] = BitVec.ofBool (s.i_rreg1 t == 0#5) :=
    fun t => evalBitsW_single_net env t 412 _ (by simp [env, mkRFEnv])
  have eRsh0Bit : ∀ t, evalBitsW env t 1 [.net 315] =
      BitVec.ofBool ((s.regs t (s.i_rreg0 t)).getLsbD (s.bitIdx t).toNat) := by
    intro t
    apply evalBitsW_single_net env t 315
    simp [env, mkRFEnv]
  have eRsh1Bit : ∀ t, evalBitsW env t 1 [.net 379] =
      BitVec.ofBool ((s.regs t (s.i_rreg1 t)).getLsbD (s.bitIdx t).toNat) := by
    intro t
    apply evalBitsW_single_net env t 379
    simp [env, mkRFEnv]
  obtain ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ := hv
  have hvEnv : serv_rf_rtl.valid env := by
    refine ⟨?_, ?_⟩
    · -- Net inits: bit_idx [38..42] = 00000 and rreq_r [44] = 0
      intro p hp
      simp only [serv_rf_rtl, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals simp [env, mkRFEnv, hb0, hr0]
    · -- All 25 cells
      intro c hc
      simp only [serv_rf_rtl, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl
      · -- [0] $sdff bit_idx
        yosys_simp []
        intro t; rw [eBitIdx (t + 1), eInc t, eSrst t, hbNext t]; simp [ofBool_eq_one_iff]
      · -- [1] $sdff rreq_r
        yosys_simp []
        intro t; rw [eRreqR (t + 1), eRreq t, eRst t, hrNext t]; simp
      · -- [2] $reduce_or [3, 6] -> [43]
        yosys_simp []
        intro t; rw [eSrst t, evalBitsW_reduceOr_pair, eRst t, eRdy t]
      · -- [3] $procmux$37 wr_en1
        yosys_simp []
        intro t; rw [eWrEn1 t, eMask t, eWe1 t]; simp [evalMux]
      · -- [4] $procmux$40 wr_data1
        yosys_simp []
        intro t; rw [eWrDat1 t, eWsh1 t, eWe1 t]; simp [evalMux]
      · -- [5] $procmux$43 wr_addr1
        yosys_simp []
        intro t; rw [eWrAdr1 t, eWreg1 t, eWe1 t]; simp [evalMux]
      · -- [6] $procmux$46 wr_en0
        yosys_simp []
        intro t; rw [eWrEn0 t, eMask t, eWe0 t]; simp [evalMux]
      · -- [7] $procmux$49 wr_data0
        yosys_simp []
        intro t; rw [eWrDat0 t, eWsh0 t, eWe0 t]; simp [evalMux]
      · -- [8] $procmux$52 wr_addr0
        yosys_simp []
        intro t; rw [eWrAdr0 t, eWreg0 t, eWe0 t]; simp [evalMux]
      · -- [9] $or o_ready
        yosys_simp []
        intro t; rw [eRdy t, eRreqR t, eWreq t]; rfl
      · -- [10] $and we0
        yosys_simp []
        intro t; rw [eWe0 t, eWen0 t, eNe0 t]
      · -- [11] $reduce_bool i_wreg0 != 0
        yosys_simp []
        intro t; rw [eNe0 t, eWreg0 t]
      · -- [12] $and we1
        yosys_simp []
        intro t; rw [eWe1 t, eWen1 t, eNe1 t]
      · -- [13] $reduce_bool i_wreg1 != 0
        yosys_simp []
        intro t; rw [eNe1 t, eWreg1 t]
      · -- [14] $add bit_idx + 1
        yosys_simp []
        intro t; rw [eInc t, eBitIdx t]
      · -- [15] $shl i_wdata0 << bit_idx
        yosys_simp []
        intro t; rw [eWsh0 t, eWdat0 t, eBitIdx t]
      · -- [16] $shl i_wdata1 << bit_idx
        yosys_simp []
        intro t; rw [eWsh1 t, eWdat1 t, eBitIdx t]
      · -- [17] $shl 1 << bit_idx
        yosys_simp []
        intro t; rw [eMask t, eBitIdx t]
      · -- [18] $shr rword0 >> bit_idx
        yosys_simp []
        intro t; rw [eRsh0 t, eRw0 t, eBitIdx t]
      · -- [19] $shr rword1 >> bit_idx
        yosys_simp []
        intro t; rw [eRsh1 t, eRw1 t, eBitIdx t]
      · -- [20] $logic_not i_rreg0 == 0
        yosys_simp []
        intro t; rw [eEq0 t, eRreg0 t]
      · -- [21] $mux o_rdata0
        yosys_simp []
        intro t
        rw [eRdat0 t, eRsh0Bit t, eEq0 t]
        simp only [evalMux, ServRFModelState.o_rdata0]
        by_cases h0 : s.i_rreg0 t = 0#5
        · simp [h0, servRFModel_x0_zero ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ t]
        · simp [beq_false_of_ne h0]
      · -- [22] $logic_not i_rreg1 == 0
        yosys_simp []
        intro t; rw [eEq1 t, eRreg1 t]
      · -- [23] $mux o_rdata1
        yosys_simp []
        intro t
        rw [eRdat1 t, eRsh1Bit t, eEq1 t]
        simp only [evalMux, ServRFModelState.o_rdata1]
        by_cases h0 : s.i_rreg1 t = 0#5
        · simp [h0, servRFModel_x0_zero ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ t]
        · simp [beq_false_of_ne h0]
      · -- [24] $mem_v2 regs
        yosys_simp []
        refine ⟨fun t i => if i < 32 then s.regs t (BitVec.ofNat 5 i) else 0#32, ?_, ?_, ?_⟩
        · intro t
          rw [applyMemWritesIdx_two_prio1 _ _ _ _ _ _ _ _ _ rfl rfl]
          funext i
          dsimp only
          rw [eWrAdr0 t, eWrDat0 t, eWrEn0 t, eWrAdr1 t, eWrDat1 t, eWrEn1 t]
          by_cases hi : i < 32
          · simp only [hi, ↓reduceIte]
            by_cases hi0 : i = 0
            · subst hi0
              have hx0_next := servRFModel_x0_zero ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ (t + 1)
              have hx0_cur  := servRFModel_x0_zero ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ t
              simp only [hx0_next]
              -- Neither port can write index 0 with nonzero mask (`we0/we1` require `wreg != 0#5`)
              have hwe0 := bv1_and_ofBool (s.i_wen0 t) (s.i_wreg0 t != 0#5)
              have hwe1 := bv1_and_ofBool (s.i_wen1 t) (s.i_wreg1 t != 0#5)
              cases hw0 : (s.i_wen0 t &&& BitVec.ofBool (s.i_wreg0 t != 0#5) == 1#1) <;>
                cases hw1 : (s.i_wen1 t &&& BitVec.ofBool (s.i_wreg1 t != 0#5) == 1#1)
              · simp [memWritePort, hx0_cur]
              · have hne1 : (s.i_wreg1 t).toNat ≠ 0 := by
                  rw [hwe1, Bool.and_eq_true, bne_iff_ne] at hw1
                  intro h; apply hw1.2; apply BitVec.eq_of_toNat_eq; simpa using h
                simp [memWritePort, hx0_cur, hne1.symm]
              · have hne0 : (s.i_wreg0 t).toNat ≠ 0 := by
                  rw [hwe0, Bool.and_eq_true, bne_iff_ne] at hw0
                  intro h; apply hw0.2; apply BitVec.eq_of_toNat_eq; simpa using h
                simp [memWritePort, hx0_cur, hne0.symm]
              · have hne0 : (s.i_wreg0 t).toNat ≠ 0 := by
                  rw [hwe0, Bool.and_eq_true, bne_iff_ne] at hw0
                  intro h; apply hw0.2; apply BitVec.eq_of_toNat_eq; simpa using h
                have hne1 : (s.i_wreg1 t).toNat ≠ 0 := by
                  rw [hwe1, Bool.and_eq_true, bne_iff_ne] at hw1
                  intro h; apply hw1.2; apply BitVec.eq_of_toNat_eq; simpa using h
                simp [memWritePort, hx0_cur, hne0.symm, hne1.symm]
            · let r : BitVec 5 := BitVec.ofNat 5 i
              have hr_toNat : r.toNat = i := by simp [r, Nat.mod_eq_of_lt hi]
              have hr_ne0 : r ≠ 0#5 := by
                intro h; apply hi0; rw [← hr_toNat, h]; rfl
              rw [← hr_toNat]
              have hEqMem := mem2port_step_eq_rfStep
                (fun j => if j < 32 then s.regs t (BitVec.ofNat 5 j) else 0#32)
                (s.bitIdx t) (s.i_wen0 t) (s.i_wreg0 t) (s.i_wdata0 t)
                (s.i_wen1 t) (s.i_wreg1 t) (s.i_wdata1 t) r hr_ne0
              have hRfEq : (fun x : BitVec 5 =>
                  if x == 0#5 then 0#32
                  else if x.toNat < 32 then s.regs t (BitVec.ofNat 5 x.toNat) else 0#32) = s.regs t := by
                funext x
                by_cases hx : x = 0#5
                · subst hx
                  symm
                  simp [servRFModel_x0_zero ⟨hr0, hb0, hx0, hrNext, hbNext, hregsNext⟩ t]
                · simp [beq_false_of_ne hx, x.isLt]
              rw [hRfEq] at hEqMem
              rw [hEqMem, ← hregsNext t]
              simp
          · simp only [hi, ↓reduceIte, memWritePort, Nat.zero_add, Nat.zero_le, true_and]
            simp
        · intro t
          rw [eRw0 t, eRreg0 t]
          have hlt : (s.i_rreg0 t).toNat < 32 := (s.i_rreg0 t).isLt
          simp [hlt]
        · intro t
          rw [eRw1 t, eRreg1 t]
          have hlt : (s.i_rreg1 t).toNat < 32 := (s.i_rreg1 t).isLt
          simp [hlt]
  have hInEq : List.Forall₂
      (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
      serv_rf_rtl.inputPorts servRFSpecInputs := by
    dsimp only [serv_rf_rtl, servRFSpecInputs, YosysModule.inputPorts, List.filter]
    refine List.Forall₂.cons eClk (List.Forall₂.cons eRreg0 (List.Forall₂.cons eRreg1
      (List.Forall₂.cons eRreq (List.Forall₂.cons eRst (List.Forall₂.cons eWdat0
      (List.Forall₂.cons eWdat1 (List.Forall₂.cons eWen0 (List.Forall₂.cons eWen1
      (List.Forall₂.cons eWreg0 (List.Forall₂.cons eWreg1 (List.Forall₂.cons eWreq
        List.Forall₂.nil)))))))))))
  have hOutEq : List.Forall₂
      (fun p₁ p₂ => ∀ t, evalBitsW env t p₂.2.1 p₁.bits = p₂.2.2 s t)
      serv_rf_rtl.outputPorts servRFSpecOutputs := by
    dsimp only [serv_rf_rtl, servRFSpecOutputs, YosysModule.outputPorts, List.filter]
    refine List.Forall₂.cons eRdat0 (List.Forall₂.cons eRdat1 (List.Forall₂.cons eRdy
      List.Forall₂.nil))
  refine ⟨env, syncValid_toStreamModule.mpr hvEnv, ?_, ?_⟩
  · intro ident v hp
    apply obsPort_spec_to_yosys serv_rf_rtl.inputPorts servRFSpecInputs env s
      serv_rf_rtl_in_sig hInEq ident v hp
  · intro ident v hp
    apply obsPort_spec_to_yosys serv_rf_rtl.outputPorts servRFSpecOutputs env s
      serv_rf_rtl_out_sig hOutEq ident v hp

/-- **Bidirectional Cycle-Exact Wire-Level Equivalence:**
    The Yosys-synthesized `$mem_v2` RTL register file (`serv_rf_rtl`) and the abstract
    architectural Lean RF model (`servRFSpec`) are observably indistinguishable on all
    15 ports at every clock cycle. -/
theorem serv_rf_rtl_equiv_spec :
    serv_rf_rtl.toStreamModule ≃_sync servRFSpec :=
  ⟨serv_rf_rtl_refines_spec, serv_rf_spec_refines_rtl⟩

/-! ## Part 6: 32-Cycle Word-Level RF Transaction Lemmas on `servRFSpec` -/

/-- Handshake timing for read requests: an `i_rreq` pulse on cycle `T` (with `i_rst T = 0#1`)
    asserts `o_ready (T + 1) = 1#1` on the next cycle. -/
theorem servRFSpec_o_ready_of_rreq {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (hRreq : s.i_rreq T = 1#1) (hNoRst : s.i_rst T = 0#1) :
    s.o_ready (T + 1) = 1#1 := by
  rw [syncValid_servRFSpec] at hs
  obtain ⟨_, _, _, hrNext, _, _⟩ := hs
  simp [ServRFModelState.o_ready, hrNext T, hRreq, hNoRst, bv1_one_or]

/-- Handshake timing for write requests: `i_wreq T = 1#1` asserts `o_ready T = 1#1` immediately. -/
theorem servRFSpec_o_ready_of_wreq (s : ServRFModelState) (T : Nat)
    (hWreq : s.i_wreq T = 1#1) :
    s.o_ready T = 1#1 := by
  simp [ServRFModelState.o_ready, hWreq, bv1_or_one]

/-- Serial bit-cursor progression over a 32-cycle active window:
    after `o_ready T = 1#1` (with `i_rst = 0#1` and `o_ready = 0#1` during the first 31
    active cycles `T + 1 .. T + 31`), `bitIdx (T + 1 + k) = BitVec.ofNat 5 k` for all `k < 32`. -/
theorem servRFSpec_bitIdx_window {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1) :
    ∀ k, k < 32 → s.bitIdx (T + 1 + k) = BitVec.ofNat 5 k := by
  rw [syncValid_servRFSpec] at hs
  obtain ⟨_, _, _, _, hbNext, _⟩ := hs
  intro k hk
  induction k with
  | zero =>
    have h0 := hbNext T
    simp only [ServRFModelState.o_ready] at hReady
    simpa [hReady] using h0
  | succ k ih =>
    have hk31 : k < 31 := by omega
    have ⟨hrst, hrdy⟩ := hActive k hk31
    have ihk := ih (by omega)
    have hstep := hbNext (T + 1 + k)
    simp only [ServRFModelState.o_ready] at hrdy
    have hidx : T + 1 + (k + 1) = (T + 1 + k) + 1 := by omega
    rw [hidx, hstep, hrst, hrdy, ihk]
    simp [BitVec.ofNat_add]

/-- Every single-cycle RF step only modifies bit `bitIdx t`: all bits `k ≠ (bitIdx t).toNat`
    of EVERY register are preserved unconditionally! -/
private theorem rfStep_getLsbD_ne_idx (rf : BitVec 5 → BitVec 32) (idx : BitVec 5)
    (wen0 : BitVec 1) (wreg0 : BitVec 5) (wdata0 : BitVec 1)
    (wen1 : BitVec 1) (wreg1 : BitVec 5) (wdata1 : BitVec 1)
    (r : BitVec 5) (k : Nat) (hk : k < 32) (hne : k ≠ idx.toNat) :
    (rfStep rf idx wen0 wreg0 wdata0 wen1 wreg1 wdata1 r).getLsbD k = (rf r).getLsbD k := by
  simp only [rfStep, rfWritePort]
  split_ifs <;> simp only [setBit32_getLsbD, hk, hne, ↓reduceIte]

/-- **32-Cycle Word-Level RF Read (`servRFSpec_32cycle_read`):**
    Following a ready pulse on cycle `T` (`s.o_ready T = 1#1`, arising from either
    `i_rreq (T - 1) = 1#1` or `i_wreq T = 1#1`), across all 32 active cycles `T + 1 + k`
    (`k < 32`), `o_rdata0` and `o_rdata1` stream bit `k` of the architectural words
    `regs (T + 1) r0` and `regs (T + 1) r1` (with `x0` hardwired `0#32`) — even under
    simultaneous in-place writes (`rd = r0` or `rd = r1`)! -/
theorem servRFSpec_32cycle_read {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (r0 r1 : BitVec 5)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1)
    (hR0 : ∀ k, k < 32 → s.i_rreg0 (T + 1 + k) = r0)
    (hR1 : ∀ k, k < 32 → s.i_rreg1 (T + 1 + k) = r1) :
    ∀ k, k < 32 →
      s.o_rdata0 (T + 1 + k) =
        BitVec.ofBool ((if r0 == 0#5 then 0#32 else s.regs (T + 1) r0).getLsbD k) ∧
      s.o_rdata1 (T + 1 + k) =
        BitVec.ofBool ((if r1 == 0#5 then 0#32 else s.regs (T + 1) r1).getLsbD k) := by
  have hIdx := servRFSpec_bitIdx_window hs T hReady hActive
  rw [syncValid_servRFSpec] at hs
  have hv := hs
  obtain ⟨_, _, _, _, _, hregsNext⟩ := hs
  -- During cycles `T + 1 .. T + 1 + m`, only bits `< m` are modified; bits `≥ m` are unchanged!
  have hUpperPres : ∀ m, m < 32 → ∀ r k, m ≤ k → k < 32 →
      (s.regs (T + 1 + m) r).getLsbD k = (s.regs (T + 1) r).getLsbD k := by
    intro m
    induction m with
    | zero => intro _ r k _ _; simp
    | succ m ih =>
      intro hm r k hmk hk
      have hidx : T + 1 + (m + 1) = (T + 1 + m) + 1 := by omega
      have hbm : (s.bitIdx (T + 1 + m)).toNat = m := by
        rw [hIdx m (by omega)]
        simp [Nat.mod_eq_of_lt (show m < 32 by omega)]
      rw [hidx, hregsNext (T + 1 + m), rfStep_getLsbD_ne_idx _ _ _ _ _ _ _ _ r k hk (by omega)]
      apply ih (by omega) r k (by omega) hk
  intro k hk
  have hbk : (s.bitIdx (T + 1 + k)).toNat = k := by
    rw [hIdx k hk]
    simp [Nat.mod_eq_of_lt hk]
  have hx0 := servRFModel_x0_zero hv (T + 1)
  have hreg_ite : ∀ r, (if r == 0#5 then 0#32 else s.regs (T + 1) r) = s.regs (T + 1) r := by
    intro r
    by_cases h : r = 0#5
    · subst h; simp [hx0]
    · simp [beq_false_of_ne h]
  simp only [ServRFModelState.o_rdata0, ServRFModelState.o_rdata1, hR0 k hk, hR1 k hk, hbk,
    hreg_ite, hUpperPres k hk _ k (Nat.le_refl k) hk, and_self]

/-- Convenience corollary for an `i_rreq` fetch handshake on cycle `T`:
    `o_ready` pulses at `T + 1`, and the 32 read bits stream on cycles `T + 2 .. T + 33`. -/
theorem servRFSpec_32cycle_read_after_rreq {s : ServRFModelState} (hs : syncValid servRFSpec s)
    (T : Nat) (r0 r1 : BitVec 5)
    (hRreq : s.i_rreq T = 1#1) (hNoRst : s.i_rst T = 0#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 2 + j) = 0#1 ∧ s.o_ready (T + 2 + j) = 0#1)
    (hR0 : ∀ k, k < 32 → s.i_rreg0 (T + 2 + k) = r0)
    (hR1 : ∀ k, k < 32 → s.i_rreg1 (T + 2 + k) = r1) :
    ∀ k, k < 32 →
      s.o_rdata0 (T + 2 + k) =
        BitVec.ofBool ((if r0 == 0#5 then 0#32 else s.regs (T + 2) r0).getLsbD k) ∧
      s.o_rdata1 (T + 2 + k) =
        BitVec.ofBool ((if r1 == 0#5 then 0#32 else s.regs (T + 2) r1).getLsbD k) := by
  have hReady := servRFSpec_o_ready_of_rreq hs T hRreq hNoRst
  simpa [Nat.add_assoc] using servRFSpec_32cycle_read hs (T + 1) r0 r1 hReady
    (by simpa [Nat.add_assoc] using hActive)
    (by simpa [Nat.add_assoc] using hR0)
    (by simpa [Nat.add_assoc] using hR1)

/-- **32-Cycle Word-Level RF Write (`servRFSpec_32cycle_write`):**
    Following a ready pulse on cycle `T` (`s.o_ready T = 1#1`), streaming the 32 bits of
    `wval` into port 0 (`i_wen0 = 1#1`, `i_wreg0 = rd`, `i_wdata0 = wval[k]`, `i_wen1 = 0#1`)
    across cycles `T + 1 .. T + 32` updates `regs (T + 33) rd = (if rd == 0#5 then 0#32 else wval)`
    and preserves every other register `r ≠ rd`! -/
theorem servRFSpec_32cycle_write {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (rd : BitVec 5) (wval : BitVec 32)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1)
    (hWen0 : ∀ k, k < 32 → s.i_wen0 (T + 1 + k) = 1#1)
    (hWreg0 : ∀ k, k < 32 → s.i_wreg0 (T + 1 + k) = rd)
    (hWdat0 : ∀ k, k < 32 → s.i_wdata0 (T + 1 + k) = BitVec.ofBool (wval.getLsbD k))
    (hWen1 : ∀ k, k < 32 → s.i_wen1 (T + 1 + k) = 0#1) :
    s.regs (T + 33) rd = (if rd == 0#5 then 0#32 else wval) ∧
    ∀ r, r ≠ rd → s.regs (T + 33) r = s.regs (T + 1) r := by
  have hIdx := servRFSpec_bitIdx_window hs T hReady hActive
  rw [syncValid_servRFSpec] at hs
  have hv := hs
  obtain ⟨_, _, _, _, _, hregsNext⟩ := hs
  -- Invariant after `m` cycles (`0 ≤ m ≤ 32`):
  --   * if `rd ≠ 0#5`, bits `< m` of `regs (T + 1 + m) rd` equal `wval`'s bits `< m`
  --   * all other registers `r ≠ rd` equal `regs (T + 1) r`
  have hInv : ∀ m, m ≤ 32 →
      (rd ≠ 0#5 → ∀ j, j < m → (s.regs (T + 1 + m) rd).getLsbD j = wval.getLsbD j) ∧
      (∀ r, r ≠ rd → s.regs (T + 1 + m) r = s.regs (T + 1) r) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨fun _ j hj => by omega, fun r _ => by simp⟩
    | succ m ih =>
      have ⟨ihRd, ihOther⟩ := ih (by omega)
      have hm32 : m < 32 := by omega
      have hbm : (s.bitIdx (T + 1 + m)).toNat = m := by
        rw [hIdx m hm32]
        simp [Nat.mod_eq_of_lt hm32]
      have hstep : T + 1 + (m + 1) = (T + 1 + m) + 1 := by omega
      refine ⟨?_, ?_⟩
      · intro hrd j hj
        have hj32 : j < 32 := by omega
        rw [hstep, hregsNext (T + 1 + m)]
        simp [rfStep, rfWritePort, hWen1 m hm32, hWen0 m hm32, hWreg0 m hm32, hWdat0 m hm32, hrd]
        rw [setBit32_getLsbD _ _ _ j hj32, hbm]
        by_cases hjm : j = m
        · subst hjm; simp
        · simp [hjm, ihRd hrd j (by omega)]
      · intro r hne
        rw [hstep, hregsNext (T + 1 + m)]
        simp [rfStep, rfWritePort, hWen1 m hm32, hWen0 m hm32, hWreg0 m hm32, hne]
        apply ihOther r hne
  have ⟨hRd32, hOther32⟩ := hInv 32 (Nat.le_refl 32)
  have h33 : T + 33 = T + 1 + 32 := by omega
  rw [h33]
  refine ⟨?_, hOther32⟩
  by_cases hrd : rd = 0#5
  · subst hrd
    simp [servRFModel_x0_zero hv (T + 1 + 32)]
  · simp only [beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte]
    apply BitVec.eq_of_getElem_eq
    intro j hj
    rw [← BitVec.getLsbD_eq_getElem hj, ← BitVec.getLsbD_eq_getElem hj]
    apply hRd32 hrd j hj

/-- Preservation lemma: when both write enables are deasserted over `n` cycles, the entire
    architectural register file is unchanged. -/
theorem servRFSpec_preserve_no_write {s : ServRFModelState} (hs : syncValid servRFSpec s)
    (T n : Nat)
    (hNoW0 : ∀ k, k < n → s.i_wen0 (T + k) = 0#1)
    (hNoW1 : ∀ k, k < n → s.i_wen1 (T + k) = 0#1) :
    s.regs (T + n) = s.regs T := by
  rw [syncValid_servRFSpec] at hs
  obtain ⟨_, _, _, _, _, hregsNext⟩ := hs
  induction n with
  | zero => simp
  | succ n ih =>
    have hstep : T + (n + 1) = (T + n) + 1 := by omega
    rw [hstep, hregsNext (T + n)]
    have h0 := hNoW0 n (by omega)
    have h1 := hNoW1 n (by omega)
    have hnoop : rfStep (s.regs (T + n)) (s.bitIdx (T + n))
        (s.i_wen0 (T + n)) (s.i_wreg0 (T + n)) (s.i_wdata0 (T + n))
        (s.i_wen1 (T + n)) (s.i_wreg1 (T + n)) (s.i_wdata1 (T + n)) = s.regs (T + n) := by
      funext r; simp [rfStep, rfWritePort, h0, h1]
    rw [hnoop]
    apply ih (fun k hk => hNoW0 k (by omega)) (fun k hk => hNoW1 k (by omega))

/-! ## Part 7: Layer-3 STA (`TimedJson`) & Prefix-Stream Bridge on `$mem_v2`-Backed `serv_rf_rtl` -/

section FastMemBSTSTA

/-- Driver hint for `O(N log N)` kernel-verified STA (including `$mem_v2` cells). -/
inductive DriverHint where
  | inp  (idx : Nat)
  | cell (idx : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Balanced BST mapping net-bit IDs (`Nat`) to payloads for `O(log N)` kernel lookup. -/
inductive NetBST (α : Type) where
  | leaf
  | node (k : Nat) (v : α) (l r : NetBST α)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

def NetBST.lookup {α : Type} : NetBST α → Nat → Option α
  | .leaf, _ => none
  | .node k v l r, x =>
    if x < k then l.lookup x
    else if k < x then r.lookup x
    else some v

def NetBST.toListAcc {α : Type} : NetBST α → List (Nat × α) → List (Nat × α)
  | .leaf, acc => acc
  | .node k v l r, acc => l.toListAcc ((k, v) :: r.toListAcc acc)

def NetBST.all {α : Type} (p : Nat → α → Bool) : NetBST α → Bool
  | .leaf => true
  | .node k v l r => p k v && l.all p && r.all p

def optLtLo (lo : Option Nat) (k : Nat) : Bool :=
  match lo with | none => true | some m => decide (m < k)

def optLtHi (k : Nat) (hi : Option Nat) : Bool :=
  match hi with | none => true | some m => decide (k < m)

def NetBST.isSorted {α : Type} (lo hi : Option Nat) : NetBST α → Bool
  | .leaf => true
  | .node k _ l r =>
    optLtLo lo k && optLtHi k hi &&
    l.isSorted lo (some k) && r.isSorted (some k) hi

def NetBST.ofSortedSlice {α : Type} (xs : Array (Nat × α)) (lo hi : Nat) : NetBST α :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    match xs[mid]? with
    | some (k, v) => .node k v (ofSortedSlice xs lo mid) (ofSortedSlice xs (mid + 1) hi)
    | none => .leaf
  else .leaf
termination_by hi - lo

def NetBST.ofList {α : Type} (xs : List (Nat × α)) : NetBST α :=
  let sorted := xs.mergeSort (fun a b => a.1 ≤ b.1)
  let dedup := sorted.foldr (fun kv acc =>
    match acc with
    | (k', _) :: _ => if kv.1 == k' then acc else kv :: acc
    | [] => [kv]) []
  let arr := dedup.toArray
  NetBST.ofSortedSlice arr 0 arr.size

private theorem NetBST.toListAcc_eq {α : Type} (t : NetBST α) (acc : List (Nat × α)) :
    t.toListAcc acc = t.toListAcc [] ++ acc := by
  induction t generalizing acc with
  | leaf => simp [NetBST.toListAcc]
  | node k v l r ihl ihr =>
    simp only [NetBST.toListAcc]
    rw [ihl ((k, v) :: r.toListAcc acc), ihl ((k, v) :: r.toListAcc []), ihr acc]
    simp [List.append_assoc]

private theorem NetBST.mem_bounds {α : Type} {t : NetBST α} {lo hi : Option Nat}
    (hs : t.isSorted lo hi = true) :
    ∀ kv ∈ t.toListAcc [], optLtLo lo kv.1 = true ∧ optLtHi kv.1 hi = true := by
  induction t generalizing lo hi with
  | leaf => simp [NetBST.toListAcc]
  | node k v l r ihl ihr =>
    simp only [NetBST.isSorted, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hlo, hhi⟩, hsl⟩, hsr⟩ := hs
    intro kv hmem
    rw [NetBST.toListAcc, NetBST.toListAcc_eq] at hmem
    simp only [List.mem_append, List.mem_cons] at hmem
    rcases hmem with hl | rfl | hr
    · have ⟨h1, h2⟩ := ihl hsl kv hl
      simp only [optLtLo, optLtHi, decide_eq_true_eq] at hlo hhi h1 h2 ⊢
      cases hi <;> (simp_all; try omega)
    · refine ⟨hlo, hhi⟩
    · have ⟨h1, h2⟩ := ihr hsr kv hr
      simp only [optLtLo, optLtHi, decide_eq_true_eq] at hlo hhi h1 h2 ⊢
      cases lo <;> (simp_all; try omega)

private theorem list_find?_append_of_none {α : Type} {p : α → Bool} {l₁ l₂ : List α}
    (h : ∀ x ∈ l₁, p x = false) :
    (l₁ ++ l₂).find? p = l₂.find? p := by
  induction l₁ with
  | nil => rfl
  | cons a as ih =>
    simp only [List.cons_append, List.find?_cons, h a (List.mem_cons_self ..)]
    apply ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem list_find?_append_of_some {α : Type} {p : α → Bool} {l₁ l₂ : List α} {a : α}
    (h : l₁.find? p = some a) :
    (l₁ ++ l₂).find? p = some a := by
  induction l₁ with
  | nil => simp at h
  | cons x xs ih =>
    simp only [List.cons_append, List.find?_cons] at h ⊢
    cases hx : p x <;> simp_all

private theorem NetBST.find?_of_lookup {α : Type} {t : NetBST α} {lo hi : Option Nat}
    (hs : t.isSorted lo hi = true) (x : Nat) (v : α)
    (hlook : t.lookup x = some v) :
    (t.toListAcc []).find? (fun kv => kv.1 == x) = some (x, v) := by
  induction t generalizing lo hi with
  | leaf => simp [NetBST.lookup] at hlook
  | node k w l r ihl ihr =>
    simp only [NetBST.isSorted, Bool.and_eq_true] at hs
    obtain ⟨⟨⟨hlo, hhi⟩, hsl⟩, hsr⟩ := hs
    rw [NetBST.toListAcc, NetBST.toListAcc_eq]
    simp only [NetBST.lookup] at hlook
    by_cases hlt : x < k
    · simp only [hlt, ↓reduceIte] at hlook
      apply list_find?_append_of_some (ihl hsl hlook)
    · by_cases hgt : k < x
      · simp only [hlt, hgt, ↓reduceIte] at hlook
        have hnone : ∀ kv ∈ l.toListAcc [], (kv.1 == x) = false := by
          intro kv hkv
          have ⟨_, h2⟩ := NetBST.mem_bounds hsl kv hkv
          simp only [optLtHi, decide_eq_true_eq] at h2
          simp only [beq_eq_false_iff_ne]; omega
        rw [list_find?_append_of_none hnone, List.find?_cons]
        have hne : (k == x) = false := by simp only [beq_eq_false_iff_ne]; omega
        rw [hne]
        apply ihr hsr hlook
      · have heq : x = k := by omega
        subst heq
        simp only [hlt, ↓reduceIte, Option.some.injEq] at hlook
        subst hlook
        have hnone : ∀ kv ∈ l.toListAcc [], (kv.1 == x) = false := by
          intro kv hkv
          have ⟨_, h2⟩ := NetBST.mem_bounds hsl kv hkv
          simp only [optLtHi, decide_eq_true_eq] at h2
          simp only [beq_eq_false_iff_ne]; omega
        rw [list_find?_append_of_none hnone, List.find?_cons]
        simp

private theorem NetBST.all_toList {α : Type} {t : NetBST α} {p : Nat → α → Bool}
    (h : t.all p = true) :
    (t.toListAcc []).all (fun kv => p kv.1 kv.2) = true := by
  induction t with
  | leaf => simp [NetBST.toListAcc]
  | node k v l r ihl ihr =>
    simp only [NetBST.all, Bool.and_eq_true] at h
    rw [NetBST.toListAcc, NetBST.toListAcc_eq]
    simp [ihl h.1.2, ihr h.2, h.1.1]

/-- Balanced positional index tree for `O(log N)` port/cell lookup. -/
inductive IdxTree (α : Type) where
  | empty
  | leaf (x : α)
  | node (leftLen : Nat) (l r : IdxTree α)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

def IdxTree.get? {α : Type} : IdxTree α → Nat → Option α
  | .empty, _      => none
  | .leaf x, 0     => some x
  | .leaf _, _ + 1 => none
  | .node n l r, i => if i < n then l.get? i else r.get? (i - n)

def IdxTree.toListAcc {α : Type} : IdxTree α → List α → List α
  | .empty, acc      => acc
  | .leaf x, acc     => x :: acc
  | .node _ l r, acc => l.toListAcc (r.toListAcc acc)

private theorem IdxTree.toListAcc_eq {α : Type} (t : IdxTree α) (acc : List α) :
    t.toListAcc acc = t.toListAcc [] ++ acc := by
  induction t generalizing acc with
  | empty => simp [IdxTree.toListAcc]
  | leaf x => simp [IdxTree.toListAcc]
  | node n l r ihl ihr =>
    simp only [IdxTree.toListAcc]
    rw [ihl (r.toListAcc acc), ihl (r.toListAcc []), ihr acc]
    simp [List.append_assoc]

private theorem IdxTree.mem_of_get? {α : Type} {t : IdxTree α} {i : Nat} {x : α}
    (h : t.get? i = some x) : x ∈ t.toListAcc [] := by
  induction t generalizing i with
  | empty => simp [IdxTree.get?] at h
  | leaf y =>
    cases i with
    | zero => simp [IdxTree.get?] at h; subst h; simp [IdxTree.toListAcc]
    | succ _ => simp [IdxTree.get?] at h
  | node n l r ihl ihr =>
    rw [IdxTree.toListAcc, IdxTree.toListAcc_eq]
    simp only [IdxTree.get?] at h
    split at h
    · apply List.mem_append_left _ (ihl h)
    · apply List.mem_append_right _ (ihr h)

def IdxTree.ofSlice {α : Type} (xs : Array α) (lo hi : Nat) : IdxTree α :=
  if _h : lo < hi then
    if _h1 : hi - lo ≤ 1 then
      match xs[lo]? with | some x => .leaf x | none => .empty
    else
      let mid := (lo + hi) / 2
      .node (mid - lo) (ofSlice xs lo mid) (ofSlice xs mid hi)
  else .empty
termination_by hi - lo
decreasing_by all_goals omega

def IdxTree.ofList {α : Type} (xs : List α) : IdxTree α :=
  let arr := xs.toArray
  IdxTree.ofSlice arr 0 arr.size

abbrev CertTree := NetBST (NetEntry × DriverHint)

def certOfTree (tree : CertTree) : STACert :=
  ⟨(tree.toListAcc []).map fun kv => (kv.1, kv.2.1)⟩

private theorem findEntry?_of_treeLookup {tree : CertTree}
    (hs : tree.isSorted none none = true) {nid : Nat} {v : NetEntry × DriverHint}
    (hl : tree.lookup nid = some v) :
    (certOfTree tree).findEntry? nid = some v.1 := by
  have hf := NetBST.find?_of_lookup hs nid v hl
  simp only [STACert.findEntry?, certOfTree]
  have hmap : ((tree.toListAcc []).map fun kv => (kv.1, kv.2.1)).find? (fun kv => kv.1 == nid) =
      ((tree.toListAcc []).find? (fun kv => kv.1 == nid)).map (fun kv => (kv.1, kv.2.1)) := by
    induction (tree.toListAcc []) with
    | nil => rfl
    | cons a as ih =>
      simp only [List.map_cons, List.find?_cons]
      cases (a.1 == nid) <;> simp [ih]
  rw [hmap, hf]
  rfl

def bitsAllTree (tree : CertTree) (w : Nat) (bits : List Bit) (pred : NetEntry → Bool) : Bool :=
  (bits.take w).all fun b =>
    match b with
    | .zero | .one => true
    | .net nid => match tree.lookup nid with | some (e, _) => pred e | none => false
    | .x | .z => false

def opsAllTree (tree : CertTree) (ops : List (Nat × List Bit)) (pred : NetEntry → Bool) : Bool :=
  ops.all fun op => bitsAllTree tree op.1 op.2 pred

private theorem bitsAllCert_of_bitsAllTree {tree : CertTree} (hs : tree.isSorted none none = true)
    {w : Nat} {bits : List Bit} {pred : NetEntry → Bool}
    (h : bitsAllTree tree w bits pred = true) :
    bitsAllCert (certOfTree tree) w bits pred = true := by
  simp only [bitsAllTree, List.all_eq_true] at h
  simp only [bitsAllCert, List.all_eq_true]
  intro b hb
  have h1 := h b hb
  cases b with
  | zero | one => rfl
  | x | z => simp at h1
  | net nid =>
    cases hl : tree.lookup nid with
    | none => simp [hl] at h1
    | some v =>
      simp only [hl] at h1
      simp only [findEntry?_of_treeLookup hs hl]
      assumption

private theorem opsAllCert_of_opsAllTree {tree : CertTree} (hs : tree.isSorted none none = true)
    {ops : List (Nat × List Bit)} {pred : NetEntry → Bool}
    (h : opsAllTree tree ops pred = true) :
    opsAllCert (certOfTree tree) ops pred = true := by
  simp only [opsAllTree, List.all_eq_true] at h
  simp only [opsAllCert, List.all_eq_true]
  intro op hop
  apply bitsAllCert_of_bitsAllTree hs (h op hop)

/-- `$mem_v2`-aware `O(log N)` cell STA checker. -/
def checkCellSTATree (timing : CellTiming) (firstEdge period : Nat) (tree : CertTree)
    (c : Cell) : Bool :=
  match c.spec.combOutput? with
  | some _ =>
    let d := timing.combDelay c
    decide (d.2 + 1 ≤ firstEdge) &&
    decide (d.2 + 1 ≤ period) &&
    opsAllTree tree c.spec.combInputs fun eIn =>
      decide (eIn.timing.arr0 + d.2 + 1 ≤ firstEdge) &&
      decide (eIn.timing.arr + d.2 + 1 ≤ period)
  | none =>
    match c.spec.regOutput? with
    | some _ =>
      let rt := timing.regTiming c
      decide (rt.tCqMax + 1 ≤ period) &&
      decide (rt.tSu ≤ firstEdge) &&
      decide (rt.tSu ≤ period) &&
      opsAllTree tree c.spec.regInputs fun eIn =>
        decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
        decide (eIn.timing.arr + rt.tSu ≤ period) &&
        decide (rt.tHd + 1 ≤ eIn.timing.hold)
    | none =>
      match c.spec with
      | .mem width _ _ abits _ wrPorts rdPorts =>
        let rt := timing.regTiming c
        let d := timing.memAsyncRdDelay c
        let wrOk := wrPorts.all fun wp =>
          opsAllTree tree [(abits, wp.addrBits), (width, wp.dataBits), (width, wp.enBits)] fun eIn =>
            decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
            decide (eIn.timing.arr + rt.tSu ≤ period) &&
            decide (rt.tHd + 1 ≤ eIn.timing.hold)
        let rdOk := rdPorts.all fun rp =>
          if rp.clkEnable then
            opsAllTree tree [(abits, rp.addrBits), (1, rp.enBits), (1, rp.srstBits)] fun eIn =>
              decide (eIn.timing.arr0 + rt.tSu ≤ firstEdge) &&
              decide (eIn.timing.arr + rt.tSu ≤ period) &&
              decide (rt.tHd + 1 ≤ eIn.timing.hold)
          else
            decide (d.2 + 1 ≤ firstEdge) &&
            decide (rt.tCqMax + d.2 + 1 ≤ period) &&
            bitsAllTree tree abits rp.addrBits fun eIn =>
              decide (eIn.timing.arr0 + d.2 + 1 ≤ firstEdge) &&
              decide (eIn.timing.arr + d.2 + 1 ≤ period)
        decide (rt.tCqMax + 1 ≤ period) &&
        decide (rt.tSu ≤ firstEdge) &&
        decide (rt.tSu ≤ period) &&
        wrOk && rdOk
      | _ => true

private theorem checkCellSTA_of_tree {timing : CellTiming} {firstEdge period : Nat}
    {tree : CertTree} (hs : tree.isSorted none none = true) {c : Cell}
    (h : checkCellSTATree timing firstEdge period tree c = true) :
    checkCellSTA timing firstEdge period (certOfTree tree) c = true := by
  unfold checkCellSTATree at h
  unfold checkCellSTA
  cases hc : c.spec.combOutput? with
  | some _ =>
    simp only [hc, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, opsAllCert_of_opsAllTree hs h.2⟩
  | none =>
    simp only [hc] at h ⊢
    cases hr : c.spec.regOutput? with
    | some _ =>
      simp only [hr, Bool.and_eq_true] at h ⊢
      refine ⟨h.1, opsAllCert_of_opsAllTree hs h.2⟩
    | none =>
      simp only [hr] at h ⊢
      cases hspec : c.spec with
      | mem width size offset abits initBits wrPorts rdPorts =>
        simp only [hspec, Bool.and_eq_true, List.all_eq_true] at h ⊢
        obtain ⟨⟨h1, hwr⟩, hrd⟩ := h
        refine ⟨⟨h1, fun wp hwp => opsAllCert_of_opsAllTree hs (hwr wp hwp)⟩, fun rp hrp => ?_⟩
        have h1rp := hrd rp hrp
        cases hce : rp.clkEnable with
        | true =>
          simp only [hce, ↓reduceIte] at h1rp ⊢
          apply opsAllCert_of_opsAllTree hs h1rp
        | false =>
          simp only [hce, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at h1rp ⊢
          refine ⟨h1rp.1, bitsAllCert_of_bitsAllTree hs h1rp.2⟩
      | _ => simp [hspec] at h ⊢

/-- `$mem_v2`-aware `O(log N)` driver-hint checker. -/
def checkDriverHint (timing : CellTiming) (inTiming : String → Option NetTiming)
    (portTree : IdxTree Port) (cellTree : IdxTree Cell) (tree : CertTree)
    (nid : Nat) (e : NetEntry) (hint : DriverHint) : Bool :=
  if e.rank == 0 then
    match hint with
    | .inp idx =>
      match portTree.get? idx with
      | some p =>
        match inTiming p.name with
        | some nt =>
          p.bits.any (fun b => decide (b = .net nid)) &&
          decide (nt.arr0 ≤ e.timing.arr0) &&
          decide (nt.arr ≤ e.timing.arr) &&
          decide (e.timing.hold ≤ nt.hold)
        | none => false
      | none => false
    | .cell idx =>
      match cellTree.get? idx with
      | some c =>
        let rt := timing.regTiming c
        match c.spec.regOutput? with
        | some (w, q) =>
          netInBitsW w q nid &&
          decide (rt.tCqMax ≤ e.timing.arr) &&
          decide (e.timing.hold ≤ rt.holdQ)
        | none => false
      | none => false
  else
    match hint with
    | .cell idx =>
      match cellTree.get? idx with
      | some c =>
        match c.spec.combOutput? with
        | some (wY, y) =>
          let d := timing.combDelay c
          netInBitsW wY y nid &&
          decide (d.2 ≤ e.timing.arr0) &&
          decide (d.2 ≤ e.timing.arr) &&
          opsAllTree tree c.spec.combInputs fun eIn =>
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
              bitsAllTree tree abits rp.addrBits fun eIn =>
                decide (eIn.rank < e.rank) &&
                decide (eIn.timing.arr0 + d.2 ≤ e.timing.arr0) &&
                decide (eIn.timing.arr + d.2 ≤ e.timing.arr) &&
                decide (e.timing.hold ≤ eIn.timing.hold + d.1)
          | _ => false
      | none => false
    | .inp _ => false

/-- `O(N log N)` BST-guided STA checker supporting combinational, FF, and `$mem_v2` cells. -/
def fastCheckSTA (m : YosysModule) (timing : CellTiming) (firstEdge period : Nat)
    (inTiming : String → Option NetTiming)
    (portTree : IdxTree Port) (cellTree : IdxTree Cell) (tree : CertTree) : Bool :=
  decide (1 ≤ firstEdge) &&
  tree.isSorted none none &&
  tree.all (fun nid v =>
    let e := v.1
    decide (e.timing.arr0 + 1 ≤ firstEdge) &&
    decide (e.timing.arr + 1 ≤ period) &&
    checkDriverHint timing inTiming portTree cellTree tree nid e v.2) &&
  m.cells.all (fun c => checkCellSTATree timing firstEdge period tree c) &&
  m.inits.all (fun kv =>
    match tree.lookup kv.1 with
    | some (e, _) => e.timing.arr0 == 0
    | none        => false)

/-- Soundness of `fastCheckSTA`: implies `TimedJson.checkSTA = true` with zero extra axioms. -/
theorem checkSTA_of_fastCheckSTA
    (m : YosysModule) (timing : CellTiming) (firstEdge period : Nat)
    (inTiming : String → Option NetTiming)
    (portTree : IdxTree Port) (cellTree : IdxTree Cell) (tree : CertTree)
    (hPorts : portTree.toListAcc [] = m.inputPorts)
    (hCells : cellTree.toListAcc [] = m.cells)
    (hFast  : fastCheckSTA m timing firstEdge period inTiming portTree cellTree tree = true) :
    checkSTA m timing firstEdge period inTiming (certOfTree tree) = true := by
  simp only [fastCheckSTA, Bool.and_eq_true] at hFast
  obtain ⟨⟨⟨⟨hfe, hs⟩, hEntries⟩, hCellAll⟩, hInits⟩ := hFast
  simp only [checkSTA, Bool.and_eq_true]
  refine ⟨⟨⟨hfe, ?_⟩, ?_⟩, ?_⟩
  · have hall := NetBST.all_toList hEntries
    simp only [List.all_eq_true] at hall ⊢
    intro kv hkv
    simp only [certOfTree, List.mem_map] at hkv
    obtain ⟨⟨nid, e, hint⟩, hmem, rfl⟩ := hkv
    have h1 := hall (nid, (e, hint)) hmem
    simp only [Bool.and_eq_true] at h1 ⊢
    refine ⟨h1.1, ?_⟩
    have hd := h1.2
    unfold checkDriverHint at hd
    cases hr : (e.rank == 0)
    · simp only [hr, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      cases hint with
      | inp _ => simp at hd
      | cell idx =>
        cases hget : cellTree.get? idx with
        | none => simp [hget] at hd
        | some c =>
          simp only [hget] at hd
          have hcmem : c ∈ m.cells := by rw [← hCells]; apply IdxTree.mem_of_get? hget
          simp only [isCombDriven, List.any_eq_true]
          refine ⟨c, hcmem, ?_⟩
          cases hco : c.spec.combOutput? with
          | some out =>
            simp only [hco, Bool.and_eq_true] at hd ⊢
            refine ⟨hd.1, opsAllCert_of_opsAllTree hs hd.2⟩
          | none =>
            simp only [hco] at hd ⊢
            cases hspec : c.spec with
            | mem width size offset abits initBits wrPorts rdPorts =>
              simp only [hspec, List.any_eq_true, Bool.and_eq_true] at hd ⊢
              obtain ⟨rp, hrp, hcond, hbits⟩ := hd
              refine ⟨rp, hrp, hcond, bitsAllCert_of_bitsAllTree hs hbits⟩
            | _ => simp [hspec] at hd
    · simp only [hr, ↓reduceIte, Bool.or_eq_true] at hd ⊢
      cases hint with
      | inp idx =>
        left
        cases hget : portTree.get? idx with
        | none => simp [hget] at hd
        | some p =>
          simp only [hget] at hd
          have hpmem : p ∈ m.inputPorts := by rw [← hPorts]; apply IdxTree.mem_of_get? hget
          simp only [isInputDriven, List.any_eq_true]
          refine ⟨p, hpmem, hd⟩
      | cell idx =>
        right
        cases hget : cellTree.get? idx with
        | none => simp [hget] at hd
        | some c =>
          simp only [hget] at hd
          have hcmem : c ∈ m.cells := by rw [← hCells]; apply IdxTree.mem_of_get? hget
          simp only [isRegDriven, List.any_eq_true]
          refine ⟨c, hcmem, ?_⟩
          cases hro : c.spec.regOutput? with
          | none => simp [hro] at hd
          | some out => simp only [hro] at hd ⊢; assumption
  · simp only [List.all_eq_true] at hCellAll ⊢
    intro c hc
    apply checkCellSTA_of_tree hs (hCellAll c hc)
  · simp only [List.all_eq_true] at hInits ⊢
    intro kv hkv
    have hi := hInits kv hkv
    cases hl : tree.lookup kv.1 with
    | none => simp [hl] at hi
    | some v =>
      simp only [hl] at hi
      simp only [findEntry?_of_treeLookup hs hl]
      assumption

theorem checkAllHoldGe1_of_tree {tree : CertTree}
    (h : tree.all (fun _ v => decide (1 ≤ v.1.timing.hold)) = true) :
    checkAllHoldGe1 (certOfTree tree) = true := by
  have hall := NetBST.all_toList h
  simp only [List.all_eq_true] at hall
  simp only [checkAllHoldGe1, certOfTree, List.all_eq_true, List.mem_map]
  rintro _ ⟨kv, hmem, rfl⟩
  apply hall kv hmem

def computePortTimingTree (m : YosysModule) (tree : CertTree) (portName : String)
    (defaultHold : Nat := 100) : NetTiming :=
  let bits := m.portBits portName
  let entries := bits.filterMap fun b =>
    match b with
    | .net nid => (tree.lookup nid).map Prod.fst
    | _        => none
  let maxArr0 := entries.foldl (fun acc e => max acc e.timing.arr0) 0
  let maxArr  := entries.foldl (fun acc e => max acc e.timing.arr) 0
  let minHold := match entries with
    | []       => defaultHold
    | e0 :: es => es.foldl (fun acc e => min acc e.timing.hold) e0.timing.hold
  ⟨maxArr0, maxArr, minHold⟩

def checkPortTimingTree (tree : CertTree) (bits : List Bit) (outNt : NetTiming) : Bool :=
  bitsAllTree tree bits.length bits fun e =>
    decide (e.timing.arr0 ≤ outNt.arr0) &&
    decide (e.timing.arr ≤ outNt.arr) &&
    decide (outNt.hold ≤ e.timing.hold)

theorem checkAllOutputs_of_tree {m : YosysModule} {tree : CertTree}
    {outTiming : String → NetTiming}
    (hs : tree.isSorted none none = true)
    (h : m.outputPorts.all (fun q => checkPortTimingTree tree q.bits (outTiming q.name)) = true) :
    ∀ q ∈ m.outputPorts, checkPortTiming (certOfTree tree) q.bits (outTiming q.name) = true := by
  simp only [List.all_eq_true] at h
  intro q hq
  apply bitsAllCert_of_bitsAllTree hs (h q hq)

/-- Untrusted certificate + driver-hint builder (including `$mem_v2` async read ports),
    verified independently by `fastCheckSTA`. -/
def computeCertTree (m : YosysModule) (timing : CellTiming)
    (inTiming : String → Option NetTiming) : CertTree :=
  let cert := computeSTA m timing inTiming
  let inPorts := m.inputPorts
  let cells := m.cells
  let pairs := cert.entries.map fun (nid, e) =>
    let hint : DriverHint :=
      if e.rank == 0 then
        match inPorts.findIdx? (fun p =>
          match inTiming p.name with
          | some nt =>
            p.bits.any (fun b => decide (b = .net nid)) &&
            decide (nt.arr0 ≤ e.timing.arr0) &&
            decide (nt.arr ≤ e.timing.arr) &&
            decide (e.timing.hold ≤ nt.hold)
          | none => false) with
        | some idx => .inp idx
        | none =>
          match cells.findIdx? (fun c =>
            let rt := timing.regTiming c
            match c.spec.regOutput? with
            | some (w, q) =>
              netInBitsW w q nid &&
              decide (rt.tCqMax ≤ e.timing.arr) &&
              decide (e.timing.hold ≤ rt.holdQ)
            | none => false) with
          | some idx => .cell idx
          | none => .cell 0
      else
        match cells.findIdx? (fun c =>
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
            | _ => false) with
        | some idx => .cell idx
        | none => .cell 0
    (nid, (e, hint))
  NetBST.ofList pairs

scoped syntax (name := rfCertTreeEvalTerm) "rf_cert_tree_eval% " term : term
scoped syntax (name := rfPortTreeEvalTerm) "rf_port_tree_eval% " term : term
scoped syntax (name := rfCellTreeEvalTerm) "rf_cell_tree_eval% " term : term

open Lean Elab Term Meta in
@[term_elab rfCertTreeEvalTerm]
def elabRFCertTreeEval : TermElab
  | `(rf_cert_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``NetBST)
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``NetEntry) (mkConst ``DriverHint))
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr CertTree ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab rfPortTreeEvalTerm]
def elabRFPortTreeEval : TermElab
  | `(rf_port_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``IdxTree) (mkConst ``Port)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr (IdxTree Port) ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab rfCellTreeEvalTerm]
def elabRFCellTreeEval : TermElab
  | `(rf_cell_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``IdxTree) (mkConst ``Cell)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr (IdxTree Cell) ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

end FastMemBSTSTA

/-- Realistic CMOS register & `$mem_v2` write-port timing (`tSu=2, tHd=1, tCq=1..3`). -/
def rfFFTiming : FFTiming where
  tSu    := 2
  tHd    := 1
  tCqMin := 1
  tCqMax := 3
  cq_le  := by omega

/-- Realistic per-cell timing library for `serv_rf_rtl`:
    - `$and` / `$or`: `[1, 1]`
    - `$reduce_or` / `$logic_not` / `$mux`: `[1, 2]`
    - `$add` / `$shl` / `$shr`: `[2, 4]`
    - `$sdff` & `$mem_v2` write ports: `rfFFTiming.toRegTiming` (`tSu=2, tHd=1, tCqMax=3, holdQ=2`)
    - `$mem_v2` async read ports: `[1, 3]`. -/
def rfTiming : CellTiming where
  combDelay := fun c =>
    match c.spec with
    | .binary .and _ _ _ _ _ _ _ _  => (1, 1)
    | .binary .or _ _ _ _ _ _ _ _   => (1, 1)
    | .unary .reduceOr _ _ _ _ _    => (1, 2)
    | .unary .logicNot _ _ _ _ _    => (1, 2)
    | .mux _ _ _ _ _                => (1, 2)
    | .binary .add _ _ _ _ _ _ _ _  => (2, 4)
    | .binary .shl _ _ _ _ _ _ _ _  => (2, 4)
    | .binary .shr _ _ _ _ _ _ _ _  => (2, 4)
    | _                             => (1, 2)
  regTiming       := fun _ => rfFFTiming.toRegTiming
  memAsyncRdDelay := fun _ => (1, 3)

/-- Synchronized primary data/control input timing (`clk` returns `none`; all 11 RF inputs
    arrive within 2 ticks after the previous edge and hold 1 tick past the next edge). -/
def rfInTiming : String → Option NetTiming
  | "clk" => none
  | _     => some (NetTiming.ofSyncInput 1 2)

/-- Materialized STA certificate (`sta_cert_eval%`) + balanced BST witness (`rf_cert_tree_eval%`)
    for all 410 non-clock net bits across the 25 cells (including the 32×32 `$mem_v2` array). -/
def rfRawCert  : STACert      := sta_cert_eval% (computeSTA serv_rf_rtl rfTiming rfInTiming)
def rfPortTree : IdxTree Port := rf_port_tree_eval% (IdxTree.ofList serv_rf_rtl.inputPorts)
def rfCellTree : IdxTree Cell := rf_cell_tree_eval% (IdxTree.ofList serv_rf_rtl.cells)
def rfCertTree : CertTree     := rf_cert_tree_eval% (computeCertTree serv_rf_rtl rfTiming rfInTiming)
def rfCert     : STACert      := certOfTree rfCertTree

/-- Computed output port timing contracts for `o_ready`, `o_rdata0`, and `o_rdata1`. -/
def rfOutTiming (name : String) : NetTiming :=
  computePortTimingTree serv_rf_rtl rfCertTree name

-- Verify tight STA boundary on BOTH the flat `sta_cert_eval%` certificate and the BST witness:
-- closes at `(firstEdge = 10, period = 13)`, fails at `period = 12`!
#guard checkSTA serv_rf_rtl rfTiming 10 12 rfInTiming rfRawCert == false
#guard checkSTA serv_rf_rtl rfTiming 10 13 rfInTiming rfRawCert == true
#guard fastCheckSTA serv_rf_rtl rfTiming 10 12 rfInTiming rfPortTree rfCellTree rfCertTree == false
#guard fastCheckSTA serv_rf_rtl rfTiming 10 13 rfInTiming rfPortTree rfCellTree rfCertTree == true
#guard rfOutTiming "o_ready"  == ⟨1, 4, 3⟩
#guard rfOutTiming "o_rdata0" == ⟨9, 12, 4⟩
#guard rfOutTiming "o_rdata1" == ⟨9, 12, 4⟩

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure on the `$mem_v2`-backed `serv_rf_rtl` at `(firstEdge = 10, period = 13)`. -/
theorem serv_rf_rtl_sta_ok :
    checkSTA serv_rf_rtl rfTiming 10 13 rfInTiming rfCert = true :=
  checkSTA_of_fastCheckSTA serv_rf_rtl rfTiming 10 13 rfInTiming
    rfPortTree rfCellTree rfCertTree rfl rfl (by decide)

theorem serv_rf_rtl_tree_sorted : rfCertTree.isSorted none none = true := by decide

theorem serv_rf_rtl_hold_ge1 :
    checkAllHoldGe1 rfCert = true :=
  checkAllHoldGe1_of_tree (by decide)

theorem serv_rf_rtl_outputs_sta_ok :
    ∀ q ∈ serv_rf_rtl.outputPorts,
      checkPortTiming rfCert q.bits (rfOutTiming q.name) = true :=
  checkAllOutputs_of_tree serv_rf_rtl_tree_sorted (by decide)

/-- **End-to-End Layer-3 → Layer-1 → Abstract Architectural RF Theorem (`serv_rf_rtl`):**
    For ANY clock domain `clk` with `firstEdge ≥ 10` and `period ≥ 13`, and ANY valid
    ns-scale glitchy execution `nsEnv` of `serv_rf_rtl` (including `$mem_v2` setup/hold &
    async-read propagation delays):
    1. Pre-edge sampling yields a valid Layer-1 execution `serv_rf_rtl.valid env`.
    2. Every output port (`o_ready`, `o_rdata0`, `o_rdata1`) satisfies its computed
       `SyncPortTiming` stability window.
    3. Direct rising-edge sampling (`sampleAtEdge`) coincides with `samplePreEdge` on every
       output port.
    4. The sampled trace is matched on all 15 ports by a valid abstract architectural
       `ServRFModelState` (`syncValid servRFSpec s`)! -/
theorem serv_rf_rtl_timed_end_to_end
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 10 ≤ clk.firstEdge)
    (hPer   : 13 ≤ clk.period)
    (hTimed : serv_rf_rtl.timedValid rfTiming clk nsEnv)
    (hIn    : SyncInputsValid serv_rf_rtl clk rfInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    serv_rf_rtl.valid env ∧
    (∀ q ∈ serv_rf_rtl.outputPorts,
      SyncPortTiming clk (rfOutTiming q.name) q.bits nsEnv) ∧
    (∀ q ∈ serv_rf_rtl.outputPorts, ∀ k,
      evalBits (sampleAtEdge clk nsEnv) k q.bits = evalBits env k q.bits) ∧
    ∃ s : ServRFModelState,
      syncValid servRFSpec s ∧
      (∀ p v, portIn  serv_rf_rtl.toStreamModule env p v → portIn  servRFSpec s p v) ∧
      (∀ p v, portOut serv_rf_rtl.toStreamModule env p v → portOut servRFSpec s p v) := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction serv_rf_rtl rfTiming clk
    rfInTiming rfCert nsEnv serv_rf_rtl_sta_ok hFirst hPer hTimed hIn
  have hOutStab : ∀ q ∈ serv_rf_rtl.outputPorts,
      SyncPortTiming clk (rfOutTiming q.name) q.bits nsEnv :=
    fun q hq => yosys_sta_output_timing hAll q.bits (rfOutTiming q.name)
      (serv_rf_rtl_outputs_sta_ok q hq)
  have hEdgeEq : ∀ q ∈ serv_rf_rtl.outputPorts, ∀ k,
      evalBits (sampleAtEdge clk nsEnv) k q.bits =
        evalBits (samplePreEdge clk nsEnv) k q.bits := by
    intro q hq k
    apply evalBits_sampleAtEdge_eq_samplePreEdge serv_rf_rtl_sta_ok hFirst hPer
      serv_rf_rtl_hold_ge1 hAll q.bits _ k
    have hpt := serv_rf_rtl_outputs_sta_ok q hq
    unfold checkPortTiming at hpt
    simp only [bitsAllCert, List.all_eq_true] at hpt ⊢
    intro b hb
    have h1 := hpt b hb
    cases b with
    | zero | one | x | z => assumption
    | net nid =>
      cases hf : rfCert.findEntry? nid with
      | none => simp [hf] at h1
      | some _ => simp [hf]
  obtain ⟨s, hs, hInP, hOutP⟩ :=
    serv_rf_rtl_refines_spec.2 (samplePreEdge clk nsEnv) (syncValid_toStreamModule.mpr hValid)
  refine ⟨hValid, hOutStab, hEdgeEq, s, hs, hInP, hOutP⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement (`serv_rf_rtl`):**
    Lifts Layer-3 STA directly into `CombinationalStream`'s growing-prefix `StringModule` model. -/
theorem serv_rf_rtl_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 10 ≤ clk.firstEdge) (hPer : 13 ≤ clk.period) :
    toPrefixTimedModule serv_rf_rtl rfTiming clk rfInTiming ⊑
    toLayer1PrefixSpec serv_rf_rtl clk rfInTiming rfOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec serv_rf_rtl rfTiming clk
    rfInTiming rfCert rfOutTiming serv_rf_rtl_sta_ok hFirst hPer serv_rf_rtl_outputs_sta_ok

/-! ## Part 8: Axiom Audit -/

#print axioms serv_rf_rtl_equiv_spec
#print axioms servRFSpec_32cycle_read
#print axioms servRFSpec_32cycle_write
#print axioms serv_rf_rtl_sta_ok
#print axioms serv_rf_rtl_timed_end_to_end
#print axioms serv_rf_rtl_prefix_refines_layer1

end Graphiti.RTLIL.ServRFRefinement
