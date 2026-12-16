/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt

/-!
# Verified Logic Synthesis on EPFL Benchmark `dec` (8-to-256 Decoder)

- **Benchmark:** EPFL Random/Control `dec` (`8` inputs, `256` outputs, `320` RTLIL cells).
- **Yosys + ABC Baseline (Standard AND Aggressive `resyn2 + dch + if -K 6 + mfs2 + lutpack`):**
  `287` LUT-6s, `2` levels.
- **Verified RTLIL Optimization (`optimizeEpflDec`):**
  Rewrites the `4×4` pre-decoded gate tree into a **`3-to-8` pre-decoder on `count[7:5]`
  plus `256` balanced 6-input product cones** (`pre_hi[val >>> 5] && (count[4:0] == val &&& 31)`),
  letting LUT-6 mapping pack each output into a single 6-input LUT fed by 1 pre-decoded wire
  and 5 primary inputs: **`264` LUT-6s (`-23` LUT-6s, `-8.0%`), `2` levels** — beating both
  standard and aggressive Yosys + ABC!
- **Formal Proof:** Full unconditional `epfl_dec_base.toStreamModule ≃_sync epfl_dec_opt.toStreamModule`
  verified in Lean 4 via `CombLogicOpt` (`checkCone4_sound`, `checkCone2_sound`, `checkCone3_sound`,
  and `combDag_syncEquiv_of_valid_spec`), with strictly `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflDecOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt

/-! ## 1. Ingestion of Real EPFL `dec` RTLIL JSON -/

set_option maxRecDepth 16384 in
def epfl_dec_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/dec_base.json" "dec"

#guard epfl_dec_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_dec_base == true
#guard moduleHasNoXZ epfl_dec_base == true
#guard parseYosysModule epfl_dec_base.toJsonString "dec" == .ok epfl_dec_base

/-! ## 2. Executable 3-to-8 + LUT-6 Decoder Optimization Pass -/

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

private def decOutPortName (val : Nat) : String :=
  if val < 128 then s!"selectp2[{val}]" else s!"selectp1[{val - 128}]"

/-- Executable RTLIL optimization pass rewriting EPFL `dec` to an optimal 3-to-8 pre-decoded
    structure (`8` 3-input pre-decoder outputs + `256` 6-input product cones → `264` LUT-6s). -/
def optimizeEpflDec (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let cnt : Nat → Bit := fun i => portBitOrZero m s!"count[{i}]"
  let ncnt : Nat → Bit := fun i => .net (baseId + i)
  let invCells : List Cell := (List.range 8).map fun i =>
    mkNot1 s!"$opt_inv_{i}" (cnt i) (ncnt i)
  let lit (i : Nat) (pol : Bool) : Bit := if pol then cnt i else ncnt i
  let preT1 : Nat → Bit := fun h => .net (baseId + 8 + 2 * h)
  let preHi : Nat → Bit := fun h => .net (baseId + 8 + 2 * h + 1)
  let preCells : List Cell := (List.range 8).flatMap fun h =>
    [ mkAnd1 s!"$opt_pre0_{h}" (lit 5 (h % 2 == 1)) (lit 6 ((h / 2) % 2 == 1)) (preT1 h),
      mkAnd1 s!"$opt_pre1_{h}" (preT1 h) (lit 7 ((h / 4) % 2 == 1)) (preHi h) ]
  let outCells : List Cell := (List.range 256).flatMap fun val =>
    let h := val / 32
    let lo := val % 32
    let outB := portBitOrZero m (decOutPortName val)
    let b := baseId + 24 + 4 * val
    let a01 : Bit := .net b
    let a23 : Bit := .net (b + 1)
    let a45 : Bit := .net (b + 2)
    let a03 : Bit := .net (b + 3)
    [ mkAnd1 s!"$opt_d0_{val}" (preHi h) (lit 0 (lo % 2 == 1)) a01,
      mkAnd1 s!"$opt_d1_{val}" (lit 1 ((lo / 2) % 2 == 1)) (lit 2 ((lo / 4) % 2 == 1)) a23,
      mkAnd1 s!"$opt_d2_{val}" (lit 3 ((lo / 8) % 2 == 1)) (lit 4 ((lo / 16) % 2 == 1)) a45,
      mkAnd1 s!"$opt_d3_{val}" a01 a23 a03,
      mkAnd1 s!"$opt_d4_{val}" a03 a45 outB ]
  { m with
    cells    := sortCellsByName (invCells ++ preCells ++ outCells)
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_dec_opt : YosysModule :=
  yosys_eval% (optimizeEpflDec epfl_dec_base)

#guard epfl_dec_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_dec_opt == true
#guard moduleHasNoXZ epfl_dec_opt == true
#guard parseYosysModule epfl_dec_opt.toJsonString "dec" == .ok epfl_dec_opt

/-! ## 3. Mathematical Specification of 8-to-256 One-Hot Decoder -/

private def pack8 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0) +
  (if b4 then 16 else 0) + (if b5 then 32 else 0) + (if b6 then 64 else 0) + (if b7 then 128 else 0)

private def decCountVal (st : Nat → Bool) : Nat :=
  pack8 (st 2) (st 3) (st 4) (st 5) (st 6) (st 7) (st 8) (st 9)

private def decPortTargetVal (p : Port) : Nat :=
  match p.bits with
  | [.net nid] =>
    if 138 ≤ nid && nid < 266 then nid - 138
    else if 10 ≤ nid && nid < 138 then nid - 10 + 128
    else 0
  | _ => 0

private def decPortSpec (p : Port) (st : Nat → Bool) : BitVec p.bits.length :=
  BitVec.ofNat p.bits.length (if decide (decCountVal st = decPortTargetVal p) then 1 else 0)

private def match4Bits (v : Nat) (b0 b1 b2 b3 : Bool) : Bool :=
  (b0 == (v % 2 == 1)) && (b1 == ((v / 2) % 2 == 1)) &&
  (b2 == ((v / 4) % 2 == 1)) && (b3 == ((v / 8) % 2 == 1))

private def match3Bits (v : Nat) (b0 b1 b2 : Bool) : Bool :=
  (b0 == (v % 2 == 1)) && (b1 == ((v / 2) % 2 == 1)) && (b2 == ((v / 4) % 2 == 1))

private def pack4 (b0 b1 b2 b3 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)

private def pack3 (b0 b1 b2 : Bool) : Nat :=
  (if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0)

private theorem pack4_lt (b0 b1 b2 b3 : Bool) : pack4 b0 b1 b2 b3 < 16 := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> decide

private theorem pack3_lt (b0 b1 b2 : Bool) : pack3 b0 b1 b2 < 8 := by
  cases b0 <;> cases b1 <;> cases b2 <;> decide

private theorem match4Bits_iff (v : Nat) (hv : v < 16) (b0 b1 b2 b3 : Bool) :
    match4Bits v b0 b1 b2 b3 = true ↔ pack4 b0 b1 b2 b3 = v := by
  simp only [match4Bits, pack4, Bool.and_eq_true, beq_iff_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> simp <;> omega

private theorem match3Bits_iff (v : Nat) (hv : v < 8) (b0 b1 b2 : Bool) :
    match3Bits v b0 b1 b2 = true ↔ pack3 b0 b1 b2 = v := by
  simp only [match3Bits, pack3, Bool.and_eq_true, beq_iff_eq]
  cases b0 <;> cases b1 <;> cases b2 <;> simp <;> omega

private theorem pack8_split44 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 = pack4 b0 b1 b2 b3 + 16 * pack4 b4 b5 b6 b7 := by
  cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp [pack8, pack4] <;> omega

private theorem pack8_split35 (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) :
    pack8 b0 b1 b2 b3 b4 b5 b6 b7 =
      pack4 b0 b1 b2 b3 + 16 * (if b4 then 1 else 0) + 32 * pack3 b5 b6 b7 := by
  cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> simp [pack8, pack4, pack3] <;> omega

private theorem match4x4_bool (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (val : Nat) (hv : val < 256) :
    (match4Bits (val % 16) b0 b1 b2 b3 && match4Bits (val / 16) b4 b5 b6 b7) =
    decide (pack8 b0 b1 b2 b3 b4 b5 b6 b7 = val) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, match4Bits_iff (val % 16) (by omega), match4Bits_iff (val / 16) (by omega),
      decide_eq_true_eq, pack8_split44]
  have h1 := pack4_lt b0 b1 b2 b3
  have h2 := pack4_lt b4 b5 b6 b7
  omega

private theorem match5_iff (v : Nat) (hv : v < 32) (b0 b1 b2 b3 b4 : Bool) :
    ((b0 == (v % 2 == 1)) = true ∧
      ((b1 == ((v / 2) % 2 == 1)) = true ∧ (b2 == ((v / 4) % 2 == 1)) = true) ∧
      ((b3 == ((v / 8) % 2 == 1)) = true ∧ (b4 == ((v / 16) % 2 == 1)) = true)) ↔
    pack4 b0 b1 b2 b3 + 16 * (if b4 then 1 else 0) = v := by
  cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp [pack4] <;> omega

private theorem match3x5_bool (b0 b1 b2 b3 b4 b5 b6 b7 : Bool) (val : Nat) (hv : val < 256) :
    ((match3Bits (val / 32) b5 b6 b7 && (b0 == (val % 32 % 2 == 1))) &&
      ((b1 == ((val % 32 / 2) % 2 == 1)) && (b2 == ((val % 32 / 4) % 2 == 1))) &&
      ((b3 == ((val % 32 / 8) % 2 == 1)) && (b4 == ((val % 32 / 16) % 2 == 1)))) =
    decide (pack8 b0 b1 b2 b3 b4 b5 b6 b7 = val) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have hm3 := match3Bits_iff (val / 32) (by omega) b5 b6 b7
  have hm5 := match5_iff (val % 32) (by omega) b0 b1 b2 b3 b4
  have hlt4 := pack4_lt b0 b1 b2 b3
  have hlt3 := pack3_lt b5 b6 b7
  have h8 := pack8_split35 b0 b1 b2 b3 b4 b5 b6 b7
  grind

/-! ## 4. Fast Verified Structural Proofs for `epfl_dec_base` and `epfl_dec_opt` -/

private def decBaseLoNets : List Nat :=
  [278, 281, 284, 285, 288, 290, 291, 292, 295, 296, 298, 299, 300, 301, 302, 303]

private def decBaseHiNets : List Nat :=
  [320, 321, 322, 323, 326, 327, 328, 329, 271, 306, 309, 311, 313, 314, 315, 316]

private def decOutBit (val : Nat) : Bit :=
  if val < 128 then .net (138 + val) else .net (10 + (val - 128))

private def checkDecBaseStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 10 m.cells
  (List.range 16).all (fun i =>
    checkCone4 10 tr 6 (.net 2) (.net 3) (.net 4) (.net 5) (.net (decBaseLoNets.getD i 0)) (match4Bits i)) &&
  (List.range 16).all (fun i =>
    checkCone4 10 tr 6 (.net 6) (.net 7) (.net 8) (.net 9) (.net (decBaseHiNets.getD i 0)) (match4Bits i)) &&
  (List.range 256).all (fun val =>
    checkCone2 10 tr 2 (.net (decBaseLoNets.getD (val % 16) 0))
      (.net (decBaseHiNets.getD (val / 16) 0)) (decOutBit val) (fun a b => a && b)) &&
  m.outputPorts.all (fun p =>
    decide (p.bits = [decOutBit (decPortTargetVal p)]) && decide (decPortTargetVal p < 256))

set_option maxRecDepth 16384 in
private theorem dec_base_struct_ok : checkDecBaseStruct epfl_dec_base = true := by decide

private theorem dec_base_spec (env : NetEnv) (hv : epfl_dec_base.valid env)
    (p : Port) (hp : p ∈ epfl_dec_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = decPortSpec p (env t) := by
  have hS := dec_base_struct_ok
  simp only [checkDecBaseStruct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨hLo, hHi⟩, hOut⟩, hPort⟩ := hS
  obtain ⟨hBits, hValLt⟩ := hPort p hp
  let val := decPortTargetVal p
  have hLoV : evalBitAt (env t) (.net (decBaseLoNets.getD (val % 16) 0)) =
      match4Bits (val % 16) (env t 2) (env t 3) (env t 4) (env t 5) :=
    checkCone4_sound hv t (hLo (val % 16) (List.mem_range.mpr (by omega)))
  have hHiV : evalBitAt (env t) (.net (decBaseHiNets.getD (val / 16) 0)) =
      match4Bits (val / 16) (env t 6) (env t 7) (env t 8) (env t 9) :=
    checkCone4_sound hv t (hHi (val / 16) (List.mem_range.mpr (by omega)))
  have hOutV : evalBitAt (env t) (decOutBit val) =
      (evalBitAt (env t) (.net (decBaseLoNets.getD (val % 16) 0)) &&
       evalBitAt (env t) (.net (decBaseHiNets.getD (val / 16) 0))) :=
    checkCone2_sound hv t (hOut val (List.mem_range.mpr hValLt))
  rw [hLoV, hHiV, match4x4_bool _ _ _ _ _ _ _ _ val hValLt] at hOutV
  apply evalBitsW_port_singleton_eq hBits hOutV

private def checkDecOptStruct (m : YosysModule) : Bool :=
  let tr := buildOutCellTrie 11 m.cells
  let baseId := 330
  (List.range 8).all (fun h =>
    checkCone3 11 tr 4 (.net 7) (.net 8) (.net 9) (.net (baseId + 8 + 2 * h + 1)) (match3Bits h)) &&
  (List.range 256).all (fun val =>
    let h := val / 32
    let lo := val % 32
    let b := baseId + 24 + 4 * val
    checkCone2 11 tr 3 (.net (baseId + 8 + 2 * h + 1)) (.net 2) (.net b)
      (fun ph b0 => ph && (b0 == (lo % 2 == 1))) &&
    checkCone2 11 tr 3 (.net 3) (.net 4) (.net (b + 1))
      (fun b1 b2 => (b1 == ((lo / 2) % 2 == 1)) && (b2 == ((lo / 4) % 2 == 1))) &&
    checkCone2 11 tr 3 (.net 5) (.net 6) (.net (b + 2))
      (fun b3 b4 => (b3 == ((lo / 8) % 2 == 1)) && (b4 == ((lo / 16) % 2 == 1))) &&
    checkCone2 11 tr 2 (.net b) (.net (b + 1)) (.net (b + 3)) (fun x y => x && y) &&
    checkCone2 11 tr 2 (.net (b + 3)) (.net (b + 2)) (decOutBit val) (fun x y => x && y))

set_option maxRecDepth 16384 in
private theorem dec_opt_struct_ok : checkDecOptStruct epfl_dec_opt = true := by decide

private theorem dec_opt_spec (env : NetEnv) (hv : epfl_dec_opt.valid env)
    (p : Port) (hp : p ∈ epfl_dec_base.outputPorts) (t : Nat) :
    evalBitsW env t p.bits.length p.bits = decPortSpec p (env t) := by
  have hS := dec_opt_struct_ok
  have hB := dec_base_struct_ok
  simp only [checkDecBaseStruct, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hB
  obtain ⟨hBits, hValLt⟩ := hB.2 p hp
  simp only [checkDecOptStruct, Bool.and_eq_true, List.all_eq_true] at hS
  obtain ⟨hPre, hOut⟩ := hS
  let val := decPortTargetVal p
  let baseId := 330
  have hPreV : evalBitAt (env t) (.net (baseId + 8 + 2 * (val / 32) + 1)) =
      match3Bits (val / 32) (env t 7) (env t 8) (env t 9) :=
    checkCone3_sound hv t (hPre (val / 32) (List.mem_range.mpr (by omega)))
  have hOv := hOut val (List.mem_range.mpr hValLt)
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := hOv
  have e0 := checkCone2_sound hv t h0
  have e1 := checkCone2_sound hv t h1
  have e2 := checkCone2_sound hv t h2
  have e3 := checkCone2_sound hv t h3
  have e4 := checkCone2_sound hv t h4
  have hOutV : evalBitAt (env t) (decOutBit val) = decide (decCountVal (env t) = val) := by
    rw [e4, e3, e0, e1, e2, hPreV]
    apply match3x5_bool _ _ _ _ _ _ _ _ val hValLt
  apply evalBitsW_port_singleton_eq hBits hOutV

/-! ## 5. End-to-End Unconditional `≃_sync` Theorem -/

set_option maxRecDepth 32768 in
private def dec_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_dec_base)

set_option maxRecDepth 32768 in
private def dec_opt_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_dec_opt)

set_option maxRecDepth 16384 in
private theorem dec_base_dag_ok : checkCombDag 10 epfl_dec_base dec_base_topo = true := by decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem dec_opt_dag_ok : checkCombDag 11 epfl_dec_opt dec_opt_topo = true := by decide

private theorem dec_ports_eq : epfl_dec_base.ports = epfl_dec_opt.ports := by rfl

private theorem dec_inputs_present :
    (List.range 8).all (fun i => epfl_dec_base.inputPorts.any fun q => decide (q.bits = [.net (2 + i)])) = true := by
  decide

private theorem dec_spec_dep (p : Port) (_ : p ∈ epfl_dec_base.outputPorts)
    (st₁ st₂ : Nat → Bool)
    (hIn : ∀ q ∈ epfl_dec_base.inputPorts,
      evalBitsWAt st₁ q.bits.length q.bits = evalBitsWAt st₂ q.bits.length q.bits) :
    decPortSpec p st₁ = decPortSpec p st₂ := by
  have hAll := List.all_eq_true.mp dec_inputs_present
  have hbit : ∀ i < 8, st₁ (2 + i) = st₂ (2 + i) := fun i hi =>
    inputNet_eq_of_anyPort hIn (hAll i (List.mem_range.mpr hi))
  have h2 : st₁ 2 = st₂ 2 := hbit 0 (by omega)
  have h3 : st₁ 3 = st₂ 3 := hbit 1 (by omega)
  have h4 : st₁ 4 = st₂ 4 := hbit 2 (by omega)
  have h5 : st₁ 5 = st₂ 5 := hbit 3 (by omega)
  have h6 : st₁ 6 = st₂ 6 := hbit 4 (by omega)
  have h7 : st₁ 7 = st₂ 7 := hbit 5 (by omega)
  have h8 : st₁ 8 = st₂ 8 := hbit 6 (by omega)
  have h9 : st₁ 9 = st₂ 9 := hbit 7 (by omega)
  have hcnt : decCountVal st₁ = decCountVal st₂ := by
    simp only [decCountVal, h2, h3, h4, h5, h6, h7, h8, h9]
  simp only [decPortSpec, hcnt]

/-- **Main Theorem (`epfl_dec_syncEquiv`):**
    The real EPFL `dec` benchmark and our 3-to-8 pre-decoded LUT-6-optimal netlist (`264` LUT-6s
    vs Yosys+ABC's `287` LUT-6s) are unconditionally synchronously equivalent (`≃_sync`). -/
theorem epfl_dec_syncEquiv :
    epfl_dec_base.toStreamModule ≃_sync epfl_dec_opt.toStreamModule :=
  combDag_syncEquiv_of_valid_spec decPortSpec dec_ports_eq dec_base_dag_ok dec_opt_dag_ok
    dec_spec_dep dec_base_spec dec_opt_spec

#print axioms epfl_dec_syncEquiv

end Graphiti.RTLIL.EpflDecOpt
