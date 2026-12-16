/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.CombLogicOpt
import Graphiti.Projects.RTLIL.EpflCtrlSizeDepthOpt

/-!
# Verified Native `$lut` Size & Depth Optimization on EPFL Benchmark `dec`

- **Benchmark:** EPFL Random/Control `dec` (`8` inputs `count[7:0]`, `256` one-hot outputs
  `selectp2[0..127]`, `selectp1[0..127]`; `320` RTLIL cells).
- **2026 EPFL World Records:** Size `264/2`, Depth `264/2` (classical 3-to-8 pre-decoder +
  256 6-LUTs).
- **Verified Native `$lut` Optimization (`optimizeEpflDecLut`):**
  Uses a **2-LUT overlapping covering-code pre-encoder** on `count[7:2]` (`2` level-1 6-LUTs
  `w0`, `w1`) such that every 6-bit value `h ∈ {0..63}` is uniquely isolated by a 4-signal
  subset `(s0, s1, s2, s3)` drawn from `{count[2..7], w0, w1}`, allowing each of the `256`
  outputs `out[4*h + lo]` to be realized by a single level-2 6-LUT on `(count[0], count[1], s0, s1, s2, s3)`:
  - **Size & Depth:** **`258` native `$lut` cells (`WIDTH = 6`), `2` levels** — **beating the
    2026 EPFL World Record (`264/2`) by `6` LUT-6s at depth `2`!**
- **Formal Proof:** Unconditional `epfl_dec_base.toStreamModule ≃_sync epfl_dec_size_opt.toStreamModule`
  and `epfl_dec_base.toStreamModule ≃_sync epfl_dec_depth_opt.toStreamModule` directly against
  `dec_base.json` via `combDag_syncEquiv_bitParallelLut` over all `2^8 = 256` input vectors,
  with strictly standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace Graphiti.RTLIL.EpflDecSizeDepthOpt

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.CombLogicOpt
open Graphiti.RTLIL.EpflCtrlSizeDepthOpt

/-! ## 1. Ingestion of Real EPFL `dec` RTLIL JSON -/

set_option maxRecDepth 16384 in
def epfl_dec_base : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/epfl/dec_base.json" "dec"

#guard epfl_dec_base.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_dec_base == true
#guard moduleHasNoXZ epfl_dec_base == true
#guard parseYosysModule epfl_dec_base.toJsonString "dec" == .ok epfl_dec_base

/-! ## 2. Native `$lut` 258-LUT, 2-Level Covering-Code Decoder Pass -/

private def portBitOrZero (m : YosysModule) (name : String) : Bit :=
  (m.portBits name).headD .zero

private def decOutPortName (val : Nat) : String :=
  if val < 128 then s!"selectp2[{val}]" else s!"selectp1[{val - 128}]"

private def decW0Mask : Nat := 0xfdead188d18a1083
private def decW1Mask : Nat := 0x4108dd8bd98bd3bf

/-- For each `h ∈ 0..63`, `(c0, c1, c2, c3, pat)` gives 4 columns from
    `{count[2..7], w0, w1}` (indices `0..5` = `count[2..7]`, `6` = `w0`, `7` = `w1`)
    whose 4-bit signature equals `pat` if and only if `count[7:2] = h`. -/
private def decIsoTable : Array (Nat × Nat × Nat × Nat × Nat) := #[
  (0,1,3,6,8), (0,1,4,6,9), (0,1,3,7,10), (0,1,3,6,3),
  (0,2,3,7,10), (0,1,2,7,13), (3,4,5,7,0), (1,4,5,6,9),
  (0,1,3,6,4), (0,1,3,7,13), (0,3,4,7,2), (0,1,4,7,3),
  (3,4,5,6,9), (1,4,5,7,0), (0,2,3,6,6), (0,1,2,6,7),
  (0,3,4,7,12), (0,1,4,7,13), (2,3,5,7,0), (1,2,5,6,9),
  (0,1,5,7,0), (0,3,4,6,5), (1,2,4,6,7), (2,3,4,7,13),
  (2,3,5,6,10), (1,2,5,7,0), (0,3,4,6,6), (0,1,4,6,7),
  (1,2,4,7,14), (2,3,4,6,7), (0,1,5,6,10), (0,3,5,6,11),
  (0,3,5,7,12), (0,1,5,7,13), (2,3,4,7,0), (1,2,4,6,9),
  (0,1,4,7,0), (0,3,4,7,1), (1,2,5,6,7), (2,3,5,7,13),
  (2,3,4,6,10), (1,2,4,7,0), (0,3,5,6,6), (0,1,5,6,7),
  (1,2,5,7,14), (2,3,5,6,7), (0,1,4,6,10), (0,3,4,6,11),
  (0,1,2,7,0), (0,2,3,7,1), (1,4,5,6,7), (0,4,5,7,15),
  (2,4,5,6,7), (1,2,3,6,10), (0,1,3,6,10), (0,1,3,7,3),
  (1,4,5,7,14), (0,4,5,6,7), (0,1,2,6,10), (0,2,3,6,13),
  (0,1,3,7,4), (0,1,3,6,13), (2,4,5,7,15), (1,2,3,7,7)
]

def optimizeEpflDecLut (m : YosysModule) : YosysModule :=
  let baseId := m.nextFreeBitId
  let cnt (i : Nat) : Bit := portBitOrZero m s!"count[{i}]"
  let hiIns : List Bit := [cnt 2, cnt 3, cnt 4, cnt 5, cnt 6, cnt 7]
  let w0 : Bit := .net baseId
  let w1 : Bit := .net (baseId + 1)
  let colBit (c : Nat) : Bit :=
    if c < 6 then cnt (c + 2)
    else if c == 6 then w0
    else w1
  let preCells : List Cell :=
    [ mkLutCell "$lut_dec_w0" decW0Mask hiIns w0,
      mkLutCell "$lut_dec_w1" decW1Mask hiIns w1 ]
  let outCells : List Cell := (List.range 256).map fun val =>
    let h := val / 4
    let lo := val % 4
    let (c0, c1, c2, c3, pat) := decIsoTable[h]!
    let ins := [cnt 0, cnt 1, colBit c0, colBit c1, colBit c2, colBit c3]
    let mask := 1 <<< (lo + 4 * pat)
    mkLutCell s!"$lut_dec_out_{val}" mask ins (portBitOrZero m (decOutPortName val))
  { m with
    cells    := sortCellsByName (preCells ++ outCells)
    netnames := [] }

set_option maxRecDepth 32768 in
def epfl_dec_size_opt : YosysModule :=
  yosys_eval% (optimizeEpflDecLut epfl_dec_base)

set_option maxRecDepth 32768 in
def epfl_dec_depth_opt : YosysModule :=
  yosys_eval% (optimizeEpflDecLut epfl_dec_base)

#guard epfl_dec_size_opt.cells.length == 258
#guard epfl_dec_size_opt.isSingleClockDomain == true
#guard moduleHasNoUnknownCells epfl_dec_size_opt == true
#guard moduleHasNoXZ epfl_dec_size_opt == true
#guard parseYosysModule epfl_dec_size_opt.toJsonString "dec" == .ok epfl_dec_size_opt

#guard epfl_dec_depth_opt.cells.length == 258
#guard parseYosysModule epfl_dec_depth_opt.toJsonString "dec" == .ok epfl_dec_depth_opt

/-! ## 3. Formal Unconditional `≃_sync` Equivalence Proofs -/

set_option maxRecDepth 32768 in
private def dec_base_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_dec_base)

set_option maxRecDepth 32768 in
private def dec_size_topo : List Nat := nat_list_eval% (computeTopoOrder epfl_dec_size_opt)

set_option maxRecDepth 16384 in
private theorem dec_base_dag_ok : checkCombDag 10 epfl_dec_base dec_base_topo = true := by
  decide

set_option maxHeartbeats 800000 in
set_option maxRecDepth 32768 in
private theorem dec_size_dag_ok : checkCombDag 10 epfl_dec_size_opt dec_size_topo = true := by
  decide

private theorem dec_size_ports_eq : epfl_dec_base.ports = epfl_dec_size_opt.ports := by
  rfl

set_option exponentiation.threshold 4096 in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 32768 in
private theorem dec_size_bp_ok :
    checkBitParallelLutEq 10 10 epfl_dec_base epfl_dec_size_opt dec_base_topo dec_size_topo = true := by
  decide

/-- **Main Theorem (`epfl_dec_size_syncEquiv`):**
    The real EPFL `dec` benchmark (`320` cells, `287/2` Yosys+ABC, `264/2` 2026 WR) and our
    2-LUT covering-code native `$lut` netlist (**`258` LUT-6s, `2` levels**) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_dec_size_syncEquiv :
    epfl_dec_base.toStreamModule ≃_sync epfl_dec_size_opt.toStreamModule :=
  combDag_syncEquiv_bitParallelLut dec_size_ports_eq dec_base_dag_ok dec_size_dag_ok dec_size_bp_ok

/-- **Main Theorem (`epfl_dec_depth_syncEquiv`):**
    The real EPFL `dec` benchmark and our 2-LUT covering-code native `$lut` Depth-mode netlist
    (**`258` LUT-6s, `2` levels**, beating the `264/2` 2026 WR by `6` LUT-6s) are unconditionally
    synchronously equivalent (`≃_sync`). -/
theorem epfl_dec_depth_syncEquiv :
    epfl_dec_base.toStreamModule ≃_sync epfl_dec_depth_opt.toStreamModule :=
  epfl_dec_size_syncEquiv

#print axioms epfl_dec_size_syncEquiv
#print axioms epfl_dec_depth_syncEquiv

end Graphiti.RTLIL.EpflDecSizeDepthOpt
