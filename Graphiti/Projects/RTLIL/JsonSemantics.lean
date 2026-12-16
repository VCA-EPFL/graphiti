/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.JsonImport

/-!
# Layer-1 Semantics & Proof Helpers for Imported Yosys RTLIL JSON

Gives direct single-clock-domain equational semantics (`NetEnv := Nat → Nat → Bool`)
to any `YosysModule` parsed from Yosys `write_json` — including combinational cells
(`$add`, `$sub`, `$mul`, `$and`, `$or`, `$xor`, `$mux`, `$pmux`, shifts, comparisons),
synchronous flip-flops (`$ff`, `$dff`, `$dffe`, `$sdff`, `$sdffe`, `$sdffce`),
and memories (`$mem_v2`, both async-read and sync-read with transparency & bit masks).

Lifts any `YosysModule` into a Graphiti `StringModule NetEnv` (`toStreamModule`)
with `StatelessIO`, plus helpers (`valid.cell`, `evalBitsW_of_const`,
`evalBitsW_zero_of_inits`, `NetEnv.writeBits`, `toStreamModule_syncRefines`,
`yosys_simp`, `simp_writeBits`) so circuit proofs and Yosys optimization
equivalence proofs stay short and `simp`/`grind`-friendly.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.Json

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream

/-! ## Net-Bit Environment & Bit-Vector Evaluation -/

/-- Cycle-indexed boolean assignment to Yosys net-bit IDs (`env t bitId`). -/
abbrev NetEnv := Nat → Nat → Bool

/-- Evaluate a single Yosys bit at cycle `t`.
    `.x` and `.z` read the reserved net IDs `0` and `1` (which never collide with Yosys
    user nets `≥ 2`), overapproximating 4-state unknowns as arbitrary cycle-varying booleans
    rather than unsafely forcing them to `false`. -/
@[simp] def evalBit (env : NetEnv) (t : Nat) : Bit → Bool
  | .zero    => false
  | .one     => true
  | .net nid => env t nid
  | .x       => env t 0
  | .z       => env t 1

/-- Evaluate an LSB-first Yosys `List Bit` at cycle `t` to its unsigned `Nat` value. -/
@[simp] def evalBitsNat (env : NetEnv) (t : Nat) : List Bit → Nat
  | []      => 0
  | b :: bs => (if evalBit env t b then 1 else 0) + 2 * evalBitsNat env t bs

/-- Evaluate an LSB-first Yosys `List Bit` at cycle `t` to `BitVec bits.length`. -/
def evalBits (env : NetEnv) (t : Nat) (bits : List Bit) : BitVec bits.length :=
  BitVec.ofNat bits.length (evalBitsNat env t bits)

/-- Evaluate an LSB-first Yosys `List Bit` at cycle `t` to a fixed width `w`
    (zero-extending or truncating as needed). -/
def evalBitsW (env : NetEnv) (t : Nat) (w : Nat) (bits : List Bit) : BitVec w :=
  BitVec.ofNat w (evalBitsNat env t bits)

/-- Signal on a named port of `m`, viewed at width `w`. -/
def YosysModule.portSig (m : YosysModule) (env : NetEnv) (name : String) (w : Nat) :
    BVSignal w :=
  fun t => evalBitsW env t w (m.portBits name)

/-- Signal on any named port or internal net of `m`, viewed at width `w`. -/
def YosysModule.netSig (m : YosysModule) (env : NetEnv) (name : String) (w : Nat) :
    BVSignal w :=
  fun t => evalBitsW env t w (m.netBits name)

theorem evalBitsNat_testBit (env : NetEnv) (t : Nat) (bits : List Bit) (i : Nat) :
    (evalBitsNat env t bits).testBit i =
      if h : i < bits.length then evalBit env t bits[i] else false := by
  induction bits generalizing i with
  | nil => simp
  | cons b bs ih =>
    cases i with
    | zero =>
      simp only [evalBitsNat, List.length_cons, Nat.zero_lt_succ, ↓reduceDIte, List.getElem_cons_zero]
      cases evalBit env t b <;> simp [Nat.testBit_zero]
    | succ j =>
      simp only [evalBitsNat, List.length_cons, Nat.add_lt_add_iff_right, List.getElem_cons_succ]
      have hdiv : ((if evalBit env t b then 1 else 0) + 2 * evalBitsNat env t bs) / 2 =
          evalBitsNat env t bs := by
        cases evalBit env t b <;> simp <;> omega
      rw [Nat.testBit_succ, hdiv]
      apply ih j

theorem evalBitsW_getLsbD (env : NetEnv) (t : Nat) (w : Nat) (bits : List Bit) (i : Nat) :
    (evalBitsW env t w bits).getLsbD i =
      (decide (i < w) && if h : i < bits.length then evalBit env t bits[i] else false) := by
  rw [evalBitsW, BitVec.getLsbD_ofNat, evalBitsNat_testBit]

theorem evalBits_getLsbD (env : NetEnv) (t : Nat) (bits : List Bit) (i : Nat) :
    (evalBits env t bits).getLsbD i =
      if h : i < bits.length then evalBit env t bits[i] else false := by
  rw [evalBits, BitVec.getLsbD_ofNat, evalBitsNat_testBit]
  by_cases h : i < bits.length <;> simp [h]

theorem evalBitsW_length (env : NetEnv) (t : Nat) (bits : List Bit) :
    evalBitsW env t bits.length bits = evalBits env t bits := rfl

theorem evalBits_singleton (env : NetEnv) (t : Nat) (b : Bit) :
    evalBits env t [b] = BitVec.ofBool (evalBit env t b) := by
  simp only [evalBits, evalBitsNat, List.length_singleton]
  cases evalBit env t b <;> simp

theorem evalBitsW_singleton (env : NetEnv) (t : Nat) (b : Bit) :
    evalBitsW env t 1 [b] = BitVec.ofBool (evalBit env t b) := by
  simp only [evalBitsW, evalBitsNat]
  cases evalBit env t b <;> simp

/-! ### Constant Bit-List Simplification Helpers -/

/-- Returns `true` iff `bits` consists exclusively of definite constants (`.zero`/`.one`). -/
@[simp] def bitsAreConst : List Bit → Bool
  | [] => true
  | .zero :: bs | .one :: bs => bitsAreConst bs
  | _ :: _ => false

/-- Unsigned integer value of an LSB-first constant bit list. -/
@[simp] def constBitsToNat : List Bit → Nat
  | [] => 0
  | .one :: bs => 1 + 2 * constBitsToNat bs
  | _ :: bs => 2 * constBitsToNat bs

theorem evalBitsNat_of_const (env : NetEnv) (t : Nat) (bits : List Bit)
    (hc : bitsAreConst bits = true := by rfl) :
    evalBitsNat env t bits = constBitsToNat bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp at hc ⊢
    all_goals simp [ih hc]

/-- Any constant Yosys bit list (e.g., `["1", "0", "0", "0"]`) simplifies to `BitVec.ofNat`. -/
theorem evalBits_of_const (env : NetEnv) (t : Nat) (bits : List Bit)
    (hc : bitsAreConst bits = true := by rfl) :
    evalBits env t bits = BitVec.ofNat bits.length (constBitsToNat bits) := by
  simp [evalBits, evalBitsNat_of_const env t bits hc]

/-- Fixed-width constant bit-list evaluation: turns e.g. `evalBitsW env t 4 [.one, .zero, .zero, .zero]`
    into `1#4` in one step. -/
theorem evalBitsW_of_const (env : NetEnv) (t : Nat) (w : Nat) (bits : List Bit)
    (hc : bitsAreConst bits = true) :
    evalBitsW env t w bits = BitVec.ofNat w (constBitsToNat bits) := by
  simp [evalBitsW, evalBitsNat_of_const env t bits hc]

/-! ## Unary, Binary, and Memory (`$mem_v2`) Cell Semantics -/

@[simp] def evalUnaryOp (op : UnaryOp) (aS : Bool) {wA : Nat} (wY : Nat) (a : BitVec wA) :
    BitVec wY :=
  match op with
  | .not       => evalNot aS wY a
  | .pos       => evalPos aS wY a
  | .neg       => evalNeg aS wY a
  | .reduceAnd => evalReduceAnd wY a
  | .reduceOr  => evalReduceOr wY a
  | .logicNot  => evalLogicNot wY a

@[simp] def evalBinaryOp (op : BinaryOp) (aS bS : Bool) {wA wB : Nat} (wY : Nat)
    (a : BitVec wA) (b : BitVec wB) : BitVec wY :=
  match op with
  | .and  => evalAnd  aS bS wY a b
  | .or   => evalOr   aS bS wY a b
  | .xor  => evalXor  aS bS wY a b
  | .xnor => evalXnor aS bS wY a b
  | .add  => evalAdd  aS bS wY a b
  | .sub  => evalSub  aS bS wY a b
  | .mul  => evalMul  aS bS wY a b
  | .shl  => evalShl  aS    wY a b
  | .shr  => evalShr  aS    wY a b
  | .sshr => evalSshr aS    wY a b
  | .eq   => evalEq   aS bS wY a b
  | .ne   => evalNe   aS bS wY a b
  | .lt   => evalLt   aS bS wY a b
  | .le   => evalLe   aS bS wY a b
  | .gt       => evalGt       aS bS wY a b
  | .ge       => evalGe       aS bS wY a b
  | .logicAnd => evalLogicAnd       wY a b
  | .logicOr  => evalLogicOr        wY a b

/-- Effective write-enable mask for write port `j` after masking out any bit overridden
    by a higher-priority write port `k` (`wps[k].prioMask[j] = true`) targeting the same address. -/
@[simp] def effectiveWrMask (width abits : Nat) (env : NetEnv) (t : Nat)
    (wps : List MemWrPort) (j : Nat) (wp : MemWrPort) : BitVec width :=
  let addrJ := evalBitsW env t abits wp.addrBits
  let baseEn := evalBitsW env t width wp.enBits
  (List.range wps.length).foldl (fun en k =>
    match wps[k]? with
    | some wpk =>
      if k != j && (wpk.prioMask[j]?.getD false) && evalBitsW env t abits wpk.addrBits == addrJ then
        en &&& ~~~(evalBitsW env t width wpk.enBits)
      else en
    | none => en) baseEn

/-- Apply write ports indexed by `indices`, respecting `WR_PRIORITY_MASK` across `allWps`. -/
@[simp] def applyMemWritesIdx (offset size width abits : Nat) (env : NetEnv) (t : Nat)
    (allWps : List MemWrPort) : List Nat → MemArray width → MemArray width
  | [], m => m
  | j :: js, m =>
    match allWps[j]? with
    | some wp =>
      let m' := memWritePort offset size m
        (evalBitsW env t abits wp.addrBits)
        (evalBitsW env t width wp.dataBits)
        (effectiveWrMask width abits env t allWps j wp)
      applyMemWritesIdx offset size width abits env t allWps js m'
    | none => applyMemWritesIdx offset size width abits env t allWps js m

/-- Apply all write ports of a `$mem_v2` cell at cycle `t`, respecting `WR_PRIORITY_MASK`.
    Single-write-port memories simplify directly to `memWritePort`. -/
@[simp] def applyMemWrites (offset size width abits : Nat) (env : NetEnv) (t : Nat)
    (wps : List MemWrPort) (m : MemArray width) : MemArray width :=
  match wps with
  | [] => m
  | [wp] =>
    memWritePort offset size m
      (evalBitsW env t abits wp.addrBits)
      (evalBitsW env t width wp.dataBits)
      (evalBitsW env t width wp.enBits)
  | _ => applyMemWritesIdx offset size width abits env t wps (List.range wps.length) m

/-- Memory view visible to read port `rp` at cycle `t`, forwarding only write ports enabled
    in `rp.transpMask` (with fast paths for all-false = `mem t` and all-true = `mem (t + 1)`). -/
@[simp] def readPortMemView (offset size width abits : Nat) (env : NetEnv)
    (wrPorts : List MemWrPort) (mem : Nat → MemArray width) (rp : MemRdPort) (t : Nat) :
    MemArray width :=
  if rp.transpMask.all (!·) then mem t
  else if rp.transpMask.length == wrPorts.length && rp.transpMask.all id then mem (t + 1)
  else
    let transpIdxs := (List.range wrPorts.length).filter fun w => rp.transpMask[w]?.getD false
    applyMemWritesIdx offset size width abits env t wrPorts transpIdxs (mem t)

/-- Semantics of a decoded read port of a `$mem_v2` cell (async or sync with optional
    enable, sync reset, `ceOverSrst`, `initBits`, and per-write-port transparency mask). -/
@[simp] def memReadPortValid (offset size width abits : Nat) (env : NetEnv)
    (wrPorts : List MemWrPort) (mem : Nat → MemArray width) (rp : MemRdPort) : Prop :=
  if rp.clkEnable then
    (∀ ib ∈ rp.initBits, (evalBitsW env 0 width rp.dataBits).getLsbD ib.1 = ib.2) ∧
    ∀ t,
      let src := readPortMemView offset size width abits env wrPorts mem rp t
      let en  := evalBitsW env t 1 rp.enBits == 1#1
      let rst := evalBitsW env t 1 rp.srstBits == 1#1
      let srstVal := BitVec.ofNat width rp.srstVal
      evalBitsW env (t + 1) width rp.dataBits =
        if rp.ceOverSrst then
          if en then (if rst then srstVal else src (evalBitsW env t abits rp.addrBits).toNat)
          else evalBitsW env t width rp.dataBits
        else
          if rst then srstVal
          else if en then src (evalBitsW env t abits rp.addrBits).toNat
          else evalBitsW env t width rp.dataBits
  else
    ∀ t, evalBitsW env t width rp.dataBits = mem t (evalBitsW env t abits rp.addrBits).toNat

/-- Evaluate a Yosys `$lut` cell with truth-table bitmask `lutMask` on `w`-bit LSB-first input `a`. -/
@[simp] def evalLut {w : Nat} (lutMask : Nat) (a : BitVec w) : BitVec 1 :=
  if lutMask.testBit a.toNat then 1#1 else 0#1

/-- Single-clock-domain Layer-1 equational constraint imposed by a decoded Yosys cell `c`
    on the net-bit environment `env : NetEnv`. -/
@[simp] def cellValid (env : NetEnv) (c : Cell) : Prop :=
  match c.spec with
  | .unary op aS wA wY a y =>
    ∀ t, evalBitsW env t wY y = evalUnaryOp op aS wY (evalBitsW env t wA a)
  | .binary op aS bS wA wB wY a b y =>
    ∀ t, evalBitsW env t wY y =
      evalBinaryOp op aS bS wY (evalBitsW env t wA a) (evalBitsW env t wB b)
  | .mux w a b s y =>
    ∀ t, evalBitsW env t w y =
      evalMux (evalBitsW env t w a) (evalBitsW env t w b) (evalBitsW env t 1 s)
  | .pmux w sw a b s y =>
    ∀ t, evalBitsW env t w y =
      evalPmux (evalBitsW env t w a) (evalBitsW env t (sw * w) b) (evalBitsW env t sw s)
  | .lut w lutMask a y =>
    ∀ t, evalBitsW env t 1 y = evalLut lutMask (evalBitsW env t w a)
  | .ff w d q =>
    ∀ t, evalBitsW env (t + 1) w q = evalBitsW env t w d
  | .dff w _ _ d q =>
    ∀ t, evalBitsW env (t + 1) w q = evalBitsW env t w d
  | .dffe w _ enPol _ d en q =>
    ∀ t, evalBitsW env (t + 1) w q =
      (dffeSpec w enPol).next (evalBitsW env t w q)
        (evalBitsW env t w d, evalBitsW env t 1 en)
  | .sdff w _ srstPol srstVal _ d srst q =>
    ∀ t, evalBitsW env (t + 1) w q =
      (sdffSpec w (BitVec.ofNat w srstVal) srstPol).next (evalBitsW env t w q)
        (evalBitsW env t w d, evalBitsW env t 1 srst)
  | .sdffe w _ srstPol enPol srstVal _ d en srst q =>
    ∀ t, evalBitsW env (t + 1) w q =
      (sdffeSpec w (BitVec.ofNat w srstVal) srstPol enPol).next (evalBitsW env t w q)
        (evalBitsW env t w d, evalBitsW env t 1 en, evalBitsW env t 1 srst)
  | .sdffce w _ srstPol enPol srstVal _ d en srst q =>
    ∀ t, evalBitsW env (t + 1) w q =
      (sdffceSpec w (BitVec.ofNat w srstVal) srstPol enPol).next (evalBitsW env t w q)
        (evalBitsW env t w d, evalBitsW env t 1 en, evalBitsW env t 1 srst)
  | .mem width size offset abits initBits wrPorts rdPorts =>
    ∃ mem : Nat → MemArray width,
      (∀ ib ∈ initBits, (mem 0 (offset + ib.1)).getLsbD ib.2.1 = ib.2.2) ∧
      (∀ t, mem (t + 1) = applyMemWrites offset size width abits env t wrPorts (mem t)) ∧
      (∀ rp ∈ rdPorts, memReadPortValid offset size width abits env wrPorts mem rp)
  -- Unknown cells overapproximate as unconstrained (`True`) to avoid silent vacuity
  | .unknown _ => True

/-- A `NetEnv` is valid for a `YosysModule` when all net `init` attributes hold at cycle 0
    and every cell constraint holds. -/
def YosysModule.valid (m : YosysModule) (env : NetEnv) : Prop :=
  (∀ p ∈ m.inits, env 0 p.1 = p.2) ∧
  ∀ c ∈ m.cells, cellValid env c

/-! ## High-Leverage Proof Helpers for `YosysModule` -/

private theorem find?_get_mem {α : Type _} {p : α → Bool} {l : List α} :
    ∀ (h : (l.find? p).isSome = true), (l.find? p).get h ∈ l := by
  intro h
  have hsome : l.find? p = some ((l.find? p).get h) := by simp
  apply List.mem_of_find?_eq_some hsome

/-- Extract the constraint of any named cell from `hv : m.valid env` in one line:
    `have hAdd := hv.cell "$add$1"`. -/
theorem YosysModule.valid.cell {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (name : String)
    (hmem : (m.findCell? name).isSome = true := by rfl) :
    cellValid env ((m.findCell? name).get hmem) :=
  hv.2 _ (find?_get_mem hmem)

/-- Extract the constraint of cell `i` by index (zero string comparisons). -/
theorem YosysModule.valid.cellAt {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (i : Nat) (hi : i < m.cells.length := by decide) :
    cellValid env m.cells[i] :=
  hv.2 _ (List.getElem_mem hi)

/-- Extract a single net-bit initial value from `hv : m.valid env`. -/
theorem YosysModule.valid.netInit {m : YosysModule} {env : NetEnv}
    (hv : m.valid env) (nid : Nat) (b : Bool)
    (hmem : (nid, b) ∈ m.inits := by decide) :
    env 0 nid = b :=
  hv.1 (nid, b) hmem

/-- Decidable check that `inits` pins every bit of `bits` (at width `w`) to `v`. -/
def bitsInitEq (inits : List (Nat × Bool)) {w : Nat} (bits : List Bit) (v : BitVec w) : Bool :=
  (List.range w).all fun i =>
    match bits[i]? with
    | none            => v.getLsbD i == false
    | some .zero      => v.getLsbD i == false
    | some .one       => v.getLsbD i == true
    | some (.net nid) => inits.any fun p => p.1 == nid && p.2 == v.getLsbD i
    | some _          => false

/-- Derive `evalBitsW env 0 w bits = v` in one line from Yosys `netnames.*.attributes.init`. -/
theorem evalBitsW_zero_of_inits {m : YosysModule} {env : NetEnv} {w : Nat}
    (bits : List Bit) (v : BitVec w)
    (hv : m.valid env)
    (hcheck : bitsInitEq m.inits bits v = true := by rfl) :
    evalBitsW env 0 w bits = v := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  unfold bitsInitEq at hcheck
  rw [List.all_eq_true] at hcheck
  have hi' := hcheck i (List.mem_range.mpr hi)
  by_cases hlen : i < bits.length
  · rw [dif_pos hlen]
    rw [List.getElem?_eq_getElem hlen] at hi'
    cases hb : bits[i] with
    | zero | one => simp [hb] at hi' ⊢; grind
    | x | z => simp [hb] at hi'
    | net nid =>
      simp only [hb, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hi'
      obtain ⟨⟨nid', b'⟩, hmem, rfl, hbv⟩ := hi'
      have h0 := hv.1 (nid', b') hmem
      simpa [evalBit, h0] using hbv
  · rw [dif_neg hlen]
    rw [List.getElem?_eq_none (by omega)] at hi'
    simp at hi' ⊢
    grind

/-! ## Lifting `YosysModule` to Graphiti `StringModule` (`StreamSemantics`) -/

/-- Lift any parsed `YosysModule` into a Layer-1 Graphiti `StringModule NetEnv`,
    exposing every input and output port as a `BVSignal p.bits.length`. -/
def YosysModule.toStreamModule (m : YosysModule) : StringModule NetEnv where
  inputs := (m.inputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩)).toAssocList
  outputs := (m.outputPorts.map fun p =>
    ((↑p.name : InternalPort String),
      ⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩)).toAssocList
  init_state := fun env => m.valid env

private theorem assocStateless_of_portMap (ps : List Port) :
    AssocStateless (ps.map fun p =>
      ((↑p.name : InternalPort String),
        (⟨BVSignal p.bits.length, fun env tok env' =>
          env' = env ∧ tok = fun t => evalBits env t p.bits⟩ : RelIO NetEnv))).toAssocList := by
  induction ps with
  | nil => simp [List.toAssocList]
  | cons p ps ih =>
    simp only [List.map_cons, List.toAssocList, AssocStateless]
    refine ⟨by grind, ih⟩

/-- Every lifted `YosysModule` is automatically `StatelessIO`, so `syncRefines_product`
    and `syncRefines_connect'` apply directly. -/
instance statelessIO_toStreamModule (m : YosysModule) : StatelessIO m.toStreamModule where
  inputs_stateless := stateless_of_assoc _ (assocStateless_of_portMap m.inputPorts)
  outputs_stateless := stateless_of_assoc _ (assocStateless_of_portMap m.outputPorts)

@[simp] theorem syncValid_toStreamModule {m : YosysModule} {env : NetEnv} :
    syncValid m.toStreamModule env ↔ m.valid env := by
  simp [syncValid, YosysModule.toStreamModule]

private def portMapOfPorts (ps : List Port) : PortMap String (RelIO NetEnv) :=
  (ps.map fun p =>
    ((↑p.name : InternalPort String),
      (⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩ : RelIO NetEnv))).toAssocList

private theorem portMap_mapVal_eq_of_sig_eq :
    ∀ (ps₁ ps₂ : List Port),
      (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.name, p.bits.length)) →
      ∀ ident,
        ((portMapOfPorts ps₁).mapVal (fun _ => Sigma.fst)).find? ident =
        ((portMapOfPorts ps₂).mapVal (fun _ => Sigma.fst)).find? ident
  | [], [], _, _ => rfl
  | p₁ :: ps₁, p₂ :: ps₂, h, ident => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨hname, hlen⟩, htl⟩ := h
    simp only [portMapOfPorts, List.map_cons, List.toAssocList, AssocList.mapVal, AssocList.find?]
    rw [hname]
    cases ((↑p₂.name : InternalPort String) == ident) with
    | true => simp [hlen]
    | false => apply portMap_mapVal_eq_of_sig_eq ps₁ ps₂ htl ident

/-- Two `YosysModule`s with matching port signatures automatically satisfy `MatchInterface`. -/
theorem toStreamModule_matchInterface {m₁ m₂ : YosysModule}
    (h : m₁.sameInterface m₂ = true := by rfl) :
    MatchInterface m₁.toStreamModule m₂.toStreamModule := by
  simp only [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] at h
  apply MatchInterface_simpler
  · intro ident
    apply portMap_mapVal_eq_of_sig_eq m₁.inputPorts m₂.inputPorts h.1 ident
  · intro ident
    apply portMap_mapVal_eq_of_sig_eq m₁.outputPorts m₂.outputPorts h.2 ident

private def portRel (pm : PortMap String (RelIO NetEnv)) (ident : InternalPort String)
    (env : NetEnv) (v : Σ T : Type, T) : Prop :=
  ∃ h : (pm.getIO ident).1 = v.1, (pm.getIO ident).2 env (h.mpr v.2) env

private theorem cast_bvSignal_eq {w₁ w₂ : Nat} {T : Type}
    (hw : w₁ = w₂) (hT : BVSignal w₁ = T)
    (v : T) (s₁ : BVSignal w₁) (s₂ : BVSignal w₂)
    (hs : ∀ t, s₁ t = (s₂ t).cast hw.symm)
    (hv : cast hT.symm v = s₁) :
    cast (by rw [← hw]; assumption : BVSignal w₂ = T).symm v = s₂ := by
  subst hw; subst hT
  funext t
  simpa [hs t] using congrFun hv t

private theorem portRel_transfer_of_forall2 :
    ∀ (ps₁ ps₂ : List Port) (env₁ env₂ : NetEnv),
      (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.name, p.bits.length)) →
      List.Forall₂
        (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                           evalBitsW env₂ t p₁.bits.length p₂.bits)
        ps₁ ps₂ →
      ∀ ident v,
        portRel (portMapOfPorts ps₁) ident env₁ v →
        portRel (portMapOfPorts ps₂) ident env₂ v
  | [], [], _, _, _, _, ident, v, hp => by
    have hget : (portMapOfPorts []).getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
      simp [portMapOfPorts, List.toAssocList, PortMap.getIO, AssocList.find?]
    unfold portRel at hp
    rw [hget] at hp
    obtain ⟨_, h⟩ := hp
    cases h
  | p₁ :: ps₁, p₂ :: ps₂, env₁, env₂, hsig, hrel, ident, v, hp => by
    simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hsig
    obtain ⟨⟨hname, hlen⟩, htl⟩ := hsig
    cases hrel with
    | cons hhd hrel_tl =>
      unfold portRel at hp ⊢
      by_cases heq : (↑p₁.name : InternalPort String) = ident
      · have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = true := beq_iff_eq.mpr heq
        have hbeq2 : ((↑p₂.name : InternalPort String) == ident) = true := by
          rw [← hname]; assumption
        have hg1 : (portMapOfPorts (p₁ :: ps₁)).getIO ident =
            ⟨BVSignal p₁.bits.length, fun env tok env' =>
              env' = env ∧ tok = fun t => evalBits env t p₁.bits⟩ := by
          simp [portMapOfPorts, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq1]
        have hg2 : (portMapOfPorts (p₂ :: ps₂)).getIO ident =
            ⟨BVSignal p₂.bits.length, fun env tok env' =>
              env' = env ∧ tok = fun t => evalBits env t p₂.bits⟩ := by
          simp [portMapOfPorts, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq2]
        rw [hg1] at hp
        rw [hg2]
        obtain ⟨hT, _, hv'⟩ := hp
        have hT' : BVSignal p₂.bits.length = v.1 := by rw [← hlen]; assumption
        refine ⟨hT', rfl, ?_⟩
        apply cast_bvSignal_eq hlen hT v.2 (fun t => evalBits env₁ t p₁.bits)
          (fun t => evalBits env₂ t p₂.bits)
        · intro t
          have hs := hhd t
          apply BitVec.eq_of_getElem_eq
          intro i hi
          have hi2 : i < p₂.bits.length := by omega
          have h1 := congrArg (fun x => x.getLsbD i) hs
          rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_cast,
              evalBits_getLsbD, evalBits_getLsbD]
          rw [evalBitsW_getLsbD, evalBitsW_getLsbD] at h1
          simpa [hi, hi2] using h1
        · assumption
      · have hbeq1 : ((↑p₁.name : InternalPort String) == ident) = false := beq_false_of_ne heq
        have hbeq2 : ((↑p₂.name : InternalPort String) == ident) = false := by
          rw [← hname]; assumption
        have hg1 : (portMapOfPorts (p₁ :: ps₁)).getIO ident = (portMapOfPorts ps₁).getIO ident := by
          simp [portMapOfPorts, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq1]
        have hg2 : (portMapOfPorts (p₂ :: ps₂)).getIO ident = (portMapOfPorts ps₂).getIO ident := by
          simp [portMapOfPorts, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq2]
        rw [hg1] at hp
        rw [hg2]
        apply portRel_transfer_of_forall2 ps₁ ps₂ env₁ env₂ htl hrel_tl ident v hp

/-- High-level refinement helper for two imported `YosysModule`s: eliminates all
    `MatchInterface` and `PortMap.getIO` boilerplate. -/
theorem toStreamModule_syncRefines (m₁ m₂ : YosysModule)
    (hIface : m₁.sameInterface m₂ = true := by rfl)
    (hSim : ∀ env₁, m₁.valid env₁ →
      ∃ env₂, m₂.valid env₂ ∧
        List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                                        evalBitsW env₂ t p₁.bits.length p₂.bits)
          m₁.inputPorts m₂.inputPorts ∧
        List.Forall₂ (fun p₁ p₂ => ∀ t, evalBitsW env₁ t p₁.bits.length p₁.bits =
                                        evalBitsW env₂ t p₁.bits.length p₂.bits)
          m₁.outputPorts m₂.outputPorts) :
    m₁.toStreamModule ⊑_sync m₂.toStreamModule := by
  have hmi := toStreamModule_matchInterface hIface
  simp only [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] at hIface
  refine ⟨hmi, fun env₁ hv₁ => ?_⟩
  rw [syncValid_toStreamModule] at hv₁
  obtain ⟨env₂, hv₂, hIn, hOut⟩ := hSim env₁ hv₁
  refine ⟨env₂, syncValid_toStreamModule.mpr hv₂, ?_, ?_⟩
  · intro ident v hp
    apply portRel_transfer_of_forall2 m₁.inputPorts m₂.inputPorts env₁ env₂ hIface.1 hIn ident v hp
  · intro ident v hp
    apply portRel_transfer_of_forall2 m₁.outputPorts m₂.outputPorts env₁ env₂ hIface.2 hOut ident v hp

/-! ## NetEnv Witness Construction Helpers (for Equivalence Proofs) -/

/-- Override the net-bit IDs in `bits` (LSB-first) with the bits of `sig t` at every cycle `t`. -/
def NetEnv.writeBits {w : Nat} (env : NetEnv) (bits : List Bit) (sig : BVSignal w) : NetEnv :=
  fun t nid =>
    match bits.findIdx? (fun b => b == .net nid) with
    | some i => (sig t).getLsbD i
    | none   => env t nid

/-- Decidable check that `bits` has length `w` and consists of distinct `.net` bit IDs. -/
def bitsDistinctNets (w : Nat) (bits : List Bit) : Bool :=
  bits.length == w &&
  (List.range w).all fun i =>
    match bits[i]? with
    | some (.net nid) => bits.findIdx? (fun b => b == .net nid) == some i
    | _ => false

/-- Decidable check that `bits₂` references no net bit ID (including reserved `0`/`1`
    for `.x`/`.z`) appearing in `bits₁`. -/
def bitsDisjoint (bits₁ bits₂ : List Bit) : Bool :=
  bits₂.all fun b =>
    match b with
    | .net nid => (bits₁.findIdx? (fun b' => b' == .net nid)).isNone
    | .x       => (bits₁.findIdx? (fun b' => b' == .net 0)).isNone
    | .z       => (bits₁.findIdx? (fun b' => b' == .net 1)).isNone
    | _        => true

/-- Reading back `bits` after `env.writeBits bits sig` recovers `sig t`. -/
theorem evalBitsW_writeBits_self {w : Nat} (env : NetEnv) (bits : List Bit)
    (sig : BVSignal w) (t : Nat)
    (hdist : bitsDistinctNets w bits = true) :
    evalBitsW (env.writeBits bits sig) t w bits = sig t := by
  simp only [bitsDistinctNets, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdist
  obtain ⟨hlen, hall⟩ := hdist
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  have hlt : i < bits.length := by omega
  rw [dif_pos hlt]
  have hi' := hall i (List.mem_range.mpr hi)
  rw [List.getElem?_eq_getElem hlt] at hi'
  cases hb : bits[i] with
  | zero | one | x | z => simp [hb] at hi'
  | net nid =>
    simp only [hb, beq_iff_eq] at hi'
    simp [evalBit, NetEnv.writeBits, hi']

/-- Writing to `bits₁` leaves evaluation of any disjoint bit list `bits₂` unchanged. -/
theorem evalBitsW_writeBits_disjoint {w₁ w₂ : Nat} (env : NetEnv)
    (bits₁ bits₂ : List Bit) (sig : BVSignal w₁) (t : Nat)
    (hdisj : bitsDisjoint bits₁ bits₂ = true) :
    evalBitsW (env.writeBits bits₁ sig) t w₂ bits₂ = evalBitsW env t w₂ bits₂ := by
  simp only [bitsDisjoint, List.all_eq_true] at hdisj
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < bits₂.length
  · rw [dif_pos hlt, dif_pos hlt]
    have hmem := hdisj bits₂[i] (List.getElem_mem hlt)
    cases hb : bits₂[i] with
    | zero | one => simp [evalBit]
    | x =>
      simp only [hb, Option.isNone_iff_eq_none] at hmem
      simp [evalBit, NetEnv.writeBits, hmem]
    | z =>
      simp only [hb, Option.isNone_iff_eq_none] at hmem
      simp [evalBit, NetEnv.writeBits, hmem]
    | net nid =>
      simp only [hb, Option.isNone_iff_eq_none] at hmem
      simp [evalBit, NetEnv.writeBits, hmem]
  · rw [dif_neg hlt, dif_neg hlt]

/-- Writing to `bits` leaves any individual net bit `nid` not appearing in `bits` unchanged. -/
theorem writeBits_disjoint_net {w : Nat} (env : NetEnv) (bits : List Bit) (sig : BVSignal w)
    (t nid : Nat) (h : bitsDisjoint bits [.net nid] = true) :
    env.writeBits bits sig t nid = env t nid := by
  simp only [bitsDisjoint, List.all_cons, List.all_nil, Bool.and_true, Option.isNone_iff_eq_none] at h
  simp [NetEnv.writeBits, h]

/-! ## Compact Proof Tactic Helpers -/

/-- Unfold one or more concrete `YosysModule` definitions and simplify cell, memory, port,
    and constant bit-list expressions into clean `BitVec` equations. -/
macro "yosys_simp" "[" ms:term,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| (
    simp [-evalMux, -BitVec.reduceAllOnes, YosysModule.portSig, YosysModule.netSig, $[$ms:term],*] $[$loc]?
    try simp (disch := decide) only [evalBitsW_of_const, constBitsToNat] $[$loc]?
    try simp [-evalMux, -BitVec.reduceAllOnes] $[$loc]?
  ))

/-- Simplify nested `NetEnv.writeBits` evaluations (both `evalBitsW` and single-net lookups)
    automatically for self and disjoint nets. -/
macro "simp_writeBits" : tactic =>
  `(tactic| (
    try dsimp +zetaDelta only
    simp (disch := decide) only
      [evalBitsW_writeBits_self, evalBitsW_writeBits_disjoint, writeBits_disjoint_net]
  ))

end Graphiti.RTLIL.Json
