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
# End-to-End RISC-V Verification & Optimization on Upstream `olofk/serv`

Demonstrates the full Graphiti RTLIL formal flow on **real, unmodified upstream
`olofk/serv` Verilog** (the award-winning bit-serial RV32I RISC-V CPU) synthesized
by real Yosys 0.71:

1. **Direct Upstream Ingestion (`yosys_json_file%`):**
   - `serv_alu` (28 cells, 13 ports — bit-serial RV32I ALU).
   - `serv_top` (429 cells, 33 ports — ENTIRE flattened RV32I SERV CPU).
   - Single-clock domain, zero `.unknown` cells, and lossless JSON export round-trip
     verified on both netlists.
2. **Level-0 → Layer-1 Functional Verification of Real Upstream `serv_alu`:**
   - Extracts clean cycle-by-cycle equations directly from `serv_alu.valid env`.
   - Proves exact RISC-V Boolean modes (`XOR`, `0`, `OR`, `AND`), full-adder step,
     arbitrary-width `N`-cycle bit-serial `ADD`/`SUB` (and RV32I 32-bit `ADD`/`SUB`),
     multi-cycle `EQ` (`BEQ`/`BNE`), and signed/unsigned `<` (`SLT`/`SLTU`/`BLT`/`BLTU`).
3. **Universally Verified Wire-Level Optimization Pass (`servOptPass`):**
   - Rewrites 1-bit unsigned `$add` → `$xor`, 1-bit `$logic_not` → `$not`,
     1-bit `$logic_or` → `$or`, and 1-bit `$logic_and` → `$and` across any `YosysModule`.
   - Universally proves `(servOptPass m).valid env ↔ m.valid env` and
     `m.toStreamModule ≃_sync (servOptPass m).toStreamModule` with zero side conditions.
   - Materializes `serv_alu_opt` (3 cells rewritten) and `serv_top_opt` (35 cells rewritten
     across the entire 429-cell RV32I CPU) via `yosys_eval%`, proves `≃_sync` on both,
     and transfers all RISC-V ALU functional theorems to `serv_alu_opt`.
4. **Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` Bridge (`CombStreamBridge`):**
   - Realistic cell timing library `servTiming` (`$not`/`$and`/`$or`/`$xor` = `[1,1]`,
     `$mux`/`$logic_*`/`$reduce_or`/`$eq` = `[1,2]`, `$add`/`$sub` = `[2,4]`,
     FFs = `tSu=2, tHd=1, tCq=1..3`).
   - Kernel-checked `checkSTA = true` proving strict clock-period tightening on BOTH
     `serv_alu` (`19 → 17` ns) and the **ENTIRE 429-cell, 753-net RV32I `serv_top`**
     (`39 → 37` ns) via an `O(N log N)` BST-reflected witness checker (zero `sorry`,
     zero `native_decide`).
   - End-to-end `yosys_sta_abstraction` and native Graphiti `⊑` prefix-stream refinement
     (`toPrefixTimedModule ... ⊑ toLayer1PrefixSpec ...`) on both `serv_alu_opt` and
     `serv_top_opt`.
-/

namespace Graphiti.RTLIL.ServRiscvExample

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.Timed
open Graphiti.RTLIL.CombStreamBridge

/-! ## Part 1: Direct Ingestion of Real Upstream `olofk/serv` Yosys JSONs -/

/-- Real unmodified upstream `olofk/serv` bit-serial RV32I ALU (`serv_alu.v`, 28 cells, 13 ports). -/
def serv_alu : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_alu.json" "serv_alu"

/-- Real unmodified upstream `olofk/serv` flattened RV32I CPU (`serv_top.v`, 429 cells, 33 ports). -/
def serv_top : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_top.json" "serv_top"

/-- Decidable check that a module contains zero `.unknown` cells. -/
def hasNoUnknownCells (m : YosysModule) : Bool :=
  m.cells.all fun c => match c.spec with | .unknown _ => false | _ => true

-- Static well-formedness & lossless JSON round-trip checks on BOTH `serv_alu` and `serv_top`.
#guard serv_alu.ports.length == 13
#guard serv_alu.cells.length == 28
#guard serv_alu.isSingleClockDomain == true
#guard hasNoUnknownCells serv_alu == true
#guard parseYosysModule serv_alu.toJsonString "serv_alu" == .ok serv_alu

#guard serv_top.ports.length == 33
#guard serv_top.cells.length == 429
#guard serv_top.isSingleClockDomain == true
#guard hasNoUnknownCells serv_top == true
#guard parseYosysModule serv_top.toJsonString "serv_top" == .ok serv_top

/-! ## Part 2: Level-0 → Layer-1 RISC-V Functional Verification of `serv_alu` -/

section ServAluFunctional

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem evalBitsW_pair_lsb0 (env : NetEnv) (t : Nat) (b0 b1 : Bit) :
    evalBitsW env t 1 [b0] = BitVec.ofBool ((evalBitsW env t 2 [b0, b1]).getLsbD 0) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp

private theorem evalBitsW_pair_lsb1 (env : NetEnv) (t : Nat) (b0 b1 : Bit) :
    evalBitsW env t 1 [b1] = BitVec.ofBool ((evalBitsW env t 2 [b0, b1]).getLsbD 1) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp

private theorem evalBitsW_triple_lsb0 (env : NetEnv) (t : Nat) (b0 b1 b2 : Bit) :
    evalBitsW env t 1 [b0] = BitVec.ofBool ((evalBitsW env t 3 [b0, b1, b2]).getLsbD 0) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp

private theorem evalBitsW_triple_lsb1 (env : NetEnv) (t : Nat) (b0 b1 b2 : Bit) :
    evalBitsW env t 1 [b1] = BitVec.ofBool ((evalBitsW env t 3 [b0, b1, b2]).getLsbD 1) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp

private theorem evalBitsW_triple_lsb2 (env : NetEnv) (t : Nat) (b0 b1 b2 : Bit) :
    evalBitsW env t 1 [b2] = BitVec.ofBool ((evalBitsW env t 3 [b0, b1, b2]).getLsbD 2) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp

private theorem fullAdder_sum_eq (a b c : BitVec 1) :
    BitVec.ofBool ((a.zeroExtend 2 + b.zeroExtend 2 + c.zeroExtend 2).getLsbD 0) =
      a ^^^ b ^^^ c := by
  revert a b c; decide

private theorem fullAdder_cy_eq (a b c : BitVec 1) :
    BitVec.ofBool ((a.zeroExtend 2 + b.zeroExtend 2 + c.zeroExtend 2).getLsbD 1) =
      (a &&& b) ||| (c &&& (a ^^^ b)) := by
  revert a b c; decide

private theorem fullAdder_nat (a b c : BitVec 1) :
    (a ^^^ b ^^^ c).toNat + 2 * ((a &&& b) ||| (c &&& (a ^^^ b))).toNat =
      a.toNat + b.toNat + c.toNat := by
  revert a b c; decide

private theorem bv1_add_eq_xor (a b : BitVec 1) : a + b = a ^^^ b := by
  revert a b; decide

private theorem bv1_logicNot_eq_not (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = ~~~a := by
  revert a; decide

private theorem bv1_logicOr_eq_or (a b : BitVec 1) :
    BitVec.ofBool (a != 0#1 || b != 0#1) = a ||| b := by
  revert a b; decide

private theorem bv1_logicAnd_eq_and (a b : BitVec 1) :
    BitVec.ofBool (a != 0#1 && b != 0#1) = a &&& b := by
  revert a b; decide

/-- Clean cycle-by-cycle equations extracted directly from the real upstream Yosys JSON
    of `serv_alu` (all signals referenced strictly by port/net names, zero hardcoded IDs). -/
structure ServAluEqs (env : NetEnv) : Prop where
  rs1_sx_eq      : ∀ t, serv_alu.netSig env "rs1_sx" 1 t =
                          serv_alu.portSig env "i_rs1" 1 t &&& serv_alu.portSig env "i_cmp_sig" 1 t
  op_b_sx_eq     : ∀ t, serv_alu.netSig env "op_b_sx" 1 t =
                          serv_alu.portSig env "i_op_b" 1 t &&& serv_alu.portSig env "i_cmp_sig" 1 t
  add_b_eq       : ∀ t, serv_alu.netSig env "add_b" 1 t =
                          serv_alu.portSig env "i_op_b" 1 t ^^^ serv_alu.portSig env "i_sub" 1 t
  result_add_eq  : ∀ t, serv_alu.netSig env "result_add" 1 t =
                          serv_alu.portSig env "i_rs1" 1 t ^^^
                          serv_alu.netSig env "add_b" 1 t ^^^
                          serv_alu.netSig env "add_cy_r" 1 t
  add_cy_eq      : ∀ t, serv_alu.netSig env "add_cy" 1 t =
                          (serv_alu.portSig env "i_rs1" 1 t &&& serv_alu.netSig env "add_b" 1 t) |||
                          (serv_alu.netSig env "add_cy_r" 1 t &&&
                            (serv_alu.portSig env "i_rs1" 1 t ^^^ serv_alu.netSig env "add_b" 1 t))
  result_lt_eq   : ∀ t, serv_alu.netSig env "result_lt" 1 t =
                          serv_alu.netSig env "rs1_sx" 1 t ^^^
                          ~~~(serv_alu.netSig env "op_b_sx" 1 t) ^^^
                          serv_alu.netSig env "add_cy" 1 t
  result_eq_eq   : ∀ t, serv_alu.netSig env "result_eq" 1 t =
                          ~~~(serv_alu.netSig env "result_add" 1 t) &&&
                          (serv_alu.netSig env "cmp_r" 1 t ||| serv_alu.portSig env "i_cnt0" 1 t)
  o_cmp_eq       : ∀ t, serv_alu.portSig env "o_cmp" 1 t =
                          if serv_alu.portSig env "i_cmp_eq" 1 t == 1#1 then
                            serv_alu.netSig env "result_eq" 1 t
                          else serv_alu.netSig env "result_lt" 1 t
  result_bool_eq : ∀ t, serv_alu.netSig env "result_bool" 1 t =
                          ((serv_alu.portSig env "i_rs1" 1 t ^^^ serv_alu.portSig env "i_op_b" 1 t) &&&
                            ~~~(BitVec.ofBool ((serv_alu.portSig env "i_bool_op" 2 t).getLsbD 0))) |||
                          (BitVec.ofBool ((serv_alu.portSig env "i_bool_op" 2 t).getLsbD 1) &&&
                            serv_alu.portSig env "i_op_b" 1 t &&& serv_alu.portSig env "i_rs1" 1 t)
  result_slt_eq  : ∀ t, serv_alu.netSig env "result_slt" 1 t =
                          serv_alu.netSig env "cmp_r" 1 t &&& serv_alu.portSig env "i_cnt0" 1 t
  o_rd_eq        : ∀ t, serv_alu.portSig env "o_rd" 1 t =
                          serv_alu.portSig env "i_buf" 1 t |||
                          (BitVec.ofBool ((serv_alu.portSig env "i_rd_sel" 3 t).getLsbD 0) &&&
                            serv_alu.netSig env "result_add" 1 t) |||
                          (BitVec.ofBool ((serv_alu.portSig env "i_rd_sel" 3 t).getLsbD 1) &&&
                            serv_alu.netSig env "result_slt" 1 t) |||
                          (BitVec.ofBool ((serv_alu.portSig env "i_rd_sel" 3 t).getLsbD 2) &&&
                            serv_alu.netSig env "result_bool" 1 t)
  add_cy_r_nxt   : ∀ t, serv_alu.netSig env "add_cy_r" 1 (t + 1) =
                          if serv_alu.portSig env "i_en" 1 t == 1#1 then
                            serv_alu.netSig env "add_cy" 1 t
                          else serv_alu.portSig env "i_sub" 1 t
  cmp_r_nxt      : ∀ t, serv_alu.netSig env "cmp_r" 1 (t + 1) =
                          if serv_alu.portSig env "i_en" 1 t == 1#1 then
                            serv_alu.portSig env "o_cmp" 1 t
                          else serv_alu.netSig env "cmp_r" 1 t

/-- Extract all 13 cycle-level equations directly from the real Yosys JSON of `serv_alu`. -/
theorem serv_alu_equations {env : NetEnv} (hv : serv_alu.valid env) : ServAluEqs env := by
  have hCmpR   := hv.cell "$auto$ff.cc:337:slice$33"
  have hCyR    := hv.cell "$procdff$32"
  have hRs1Sx  := hv.cell "$serv/serv_alu.v:40$and$1"
  have hOpBSx  := hv.cell "$serv/serv_alu.v:41$and$2"
  have hAddB   := hv.cell "$serv/serv_alu.v:43$xor$3"
  have hAdd4   := hv.cell "$serv/serv_alu.v:45$add$4"
  have hAdd5   := hv.cell "$serv/serv_alu.v:45$add$5"
  have hNot6   := hv.cell "$serv/serv_alu.v:47$not$6"
  have hAdd7   := hv.cell "$serv/serv_alu.v:47$add$7"
  have hAdd8   := hv.cell "$serv/serv_alu.v:47$add$8"
  have hLnot10 := hv.cell "$serv/serv_alu.v:49$logic_not$10"
  have hOr11   := hv.cell "$serv/serv_alu.v:49$or$11"
  have hAnd12  := hv.cell "$serv/serv_alu.v:49$and$12"
  have hMux13  := hv.cell "$serv/serv_alu.v:51$ternary$13"
  have hXor14  := hv.cell "$serv/serv_alu.v:65$xor$14"
  have hNot15  := hv.cell "$serv/serv_alu.v:65$not$15"
  have hAnd16  := hv.cell "$serv/serv_alu.v:65$and$16"
  have hAnd17  := hv.cell "$serv/serv_alu.v:65$and$17"
  have hAnd18  := hv.cell "$serv/serv_alu.v:65$and$18"
  have hOr19   := hv.cell "$serv/serv_alu.v:65$or$19"
  have hAnd20  := hv.cell "$serv/serv_alu.v:67$and$20"
  have hAnd21  := hv.cell "$serv/serv_alu.v:75$and$21"
  have hOr22   := hv.cell "$serv/serv_alu.v:74$or$22"
  have hAnd23  := hv.cell "$serv/serv_alu.v:76$and$23"
  have hOr24   := hv.cell "$serv/serv_alu.v:74$or$24"
  have hAnd25  := hv.cell "$serv/serv_alu.v:77$and$25"
  have hOr26   := hv.cell "$serv/serv_alu.v:74$or$26"
  have hMux28  := hv.cell "$serv/serv_alu.v:81$ternary$28"
  yosys_simp [serv_alu] at hCmpR hCyR hRs1Sx hOpBSx hAddB hAdd4 hAdd5 hNot6 hAdd7 hAdd8
  yosys_simp [serv_alu] at hLnot10 hOr11 hAnd12 hMux13 hXor14 hNot15 hAnd16 hAnd17 hAnd18 hOr19
  yosys_simp [serv_alu] at hAnd20 hAnd21 hOr22 hAnd23 hOr24 hAnd25 hOr26 hMux28
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_alu]; apply hRs1Sx t
  · intro t; yosys_simp [serv_alu]; apply hOpBSx t
  · intro t; yosys_simp [serv_alu]; apply hAddB t
  · intro t
    yosys_simp [serv_alu]
    rw [evalBitsW_pair_lsb0 env t (.net 26) (.net 27), hAdd5 t, hAdd4 t]
    apply fullAdder_sum_eq
  · intro t
    yosys_simp [serv_alu]
    rw [evalBitsW_pair_lsb1 env t (.net 26) (.net 27), hAdd5 t, hAdd4 t]
    apply fullAdder_cy_eq
  · intro t
    yosys_simp [serv_alu]
    rw [hAdd8 t, hAdd7 t, hNot6 t, bv1_add_eq_xor, bv1_add_eq_xor]
  · intro t
    yosys_simp [serv_alu]
    rw [hAnd12 t, hLnot10 t, hOr11 t, bv1_logicNot_eq_not]
  · intro t
    yosys_simp [serv_alu]
    simpa [evalMux] using hMux13 t
  · intro t
    yosys_simp [serv_alu]
    rw [hOr19 t, hAnd16 t, hXor14 t, hNot15 t, hAnd18 t, hAnd17 t,
        evalBitsW_pair_lsb0 env t (.net 7) (.net 8),
        evalBitsW_pair_lsb1 env t (.net 7) (.net 8)]
    simp
  · intro t; yosys_simp [serv_alu]; apply hAnd20 t
  · intro t
    yosys_simp [serv_alu]
    rw [hOr26 t, hOr24 t, hOr22 t, hAnd21 t, hAnd23 t, hAnd25 t,
        evalBitsW_triple_lsb0 env t (.net 11) (.net 12) (.net 13),
        evalBitsW_triple_lsb1 env t (.net 11) (.net 12) (.net 13),
        evalBitsW_triple_lsb2 env t (.net 11) (.net 12) (.net 13)]
    simp
  · intro t
    yosys_simp [serv_alu]
    simpa [evalMux, hMux28 t] using hCyR t
  · intro t
    yosys_simp [serv_alu]
    apply hCmpR t

/-! ### Boolean Operations (`XOR`, `0`, `OR`, `AND`) -/

/-- Exact RISC-V Boolean ALU specification for `i_bool_op`:
    `00` = XOR, `01` = 0 (shift-clear), `10` = OR, `11` = AND. -/
def rvBoolOp (op : BitVec 2) (a b : BitVec 1) : BitVec 1 :=
  match op with
  | 0#2 => a ^^^ b
  | 1#2 => 0#1
  | 2#2 => a ||| b
  | 3#2 => a &&& b

private theorem serv_bool_formula_eq (op : BitVec 2) (a b : BitVec 1) :
    ((a ^^^ b) &&& ~~~(BitVec.ofBool (op.getLsbD 0))) |||
      (BitVec.ofBool (op.getLsbD 1) &&& b &&& a) = rvBoolOp op a b := by
  revert op a b; decide

private theorem serv_o_rd_bool_sel (buf add slt boolRes : BitVec 1) :
    buf ||| (BitVec.ofBool ((4#3).getLsbD 0) &&& add) |||
      (BitVec.ofBool ((4#3).getLsbD 1) &&& slt) |||
      (BitVec.ofBool ((4#3).getLsbD 2) &&& boolRes) = buf ||| boolRes := by
  revert buf add slt boolRes; decide

private theorem serv_o_rd_add_sel (buf add slt boolRes : BitVec 1) :
    buf ||| (BitVec.ofBool ((1#3).getLsbD 0) &&& add) |||
      (BitVec.ofBool ((1#3).getLsbD 1) &&& slt) |||
      (BitVec.ofBool ((1#3).getLsbD 2) &&& boolRes) = buf ||| add := by
  revert buf add slt boolRes; decide

private theorem serv_o_rd_slt_sel (buf add slt boolRes : BitVec 1) :
    buf ||| (BitVec.ofBool ((2#3).getLsbD 0) &&& add) |||
      (BitVec.ofBool ((2#3).getLsbD 1) &&& slt) |||
      (BitVec.ofBool ((2#3).getLsbD 2) &&& boolRes) = buf ||| slt := by
  revert buf add slt boolRes; decide

/-- **Boolean Mode Correctness (`serv_alu`):**
    For all 4 encodings of `i_bool_op` (`00` = XOR, `01` = 0, `10` = OR, `11` = AND),
    `result_bool` matches `rvBoolOp` and drives `o_rd` when `i_rd_sel = 3'b100`, `i_buf = 0`. -/
theorem serv_alu_bool_spec {env : NetEnv} (hv : serv_alu.valid env) (t : Nat) :
    serv_alu.netSig env "result_bool" 1 t =
      rvBoolOp (serv_alu.portSig env "i_bool_op" 2 t)
               (serv_alu.portSig env "i_rs1" 1 t)
               (serv_alu.portSig env "i_op_b" 1 t) := by
  have eqs := serv_alu_equations hv
  rw [eqs.result_bool_eq t]
  apply serv_bool_formula_eq

theorem serv_alu_bool_o_rd {env : NetEnv} (hv : serv_alu.valid env) (t : Nat)
    (hSel : serv_alu.portSig env "i_rd_sel" 3 t = 4#3)
    (hBuf : serv_alu.portSig env "i_buf" 1 t = 0#1) :
    serv_alu.portSig env "o_rd" 1 t =
      rvBoolOp (serv_alu.portSig env "i_bool_op" 2 t)
               (serv_alu.portSig env "i_rs1" 1 t)
               (serv_alu.portSig env "i_op_b" 1 t) := by
  have eqs := serv_alu_equations hv
  rw [eqs.o_rd_eq t, hSel, serv_o_rd_bool_sel, hBuf, BitVec.zero_or]
  apply serv_alu_bool_spec hv t

/-! ### Full-Adder Step & Arbitrary-Width `N`-Cycle Bit-Serial `ADD` / `SUB` -/

/-- Exact 1-cycle full-adder arithmetic step of `serv_alu`:
    `result_add + 2 * add_cy = i_rs1 + (i_op_b ^ i_sub) + add_cy_r`. -/
theorem serv_alu_full_adder_step {env : NetEnv} (hv : serv_alu.valid env) (t : Nat) :
    (serv_alu.netSig env "result_add" 1 t).toNat +
      2 * (serv_alu.netSig env "add_cy" 1 t).toNat =
      (serv_alu.portSig env "i_rs1" 1 t).toNat +
      (serv_alu.portSig env "i_op_b" 1 t ^^^ serv_alu.portSig env "i_sub" 1 t).toNat +
      (serv_alu.netSig env "add_cy_r" 1 t).toNat := by
  have eqs := serv_alu_equations hv
  rw [eqs.result_add_eq t, eqs.add_cy_eq t, eqs.add_b_eq t]
  apply fullAdder_nat

/-- Target `N`-bit arithmetic result of `serv_alu`'s bit-serial adder/subtractor:
    `a + (if sub then ~~~b else b) + (if sub then 1#N else 0#N)`. -/
def rvAddSubSpec {N : Nat} (a b : BitVec N) (sub : Bool) : BitVec N :=
  a + (if sub then ~~~b else b) + (if sub then 1#N else 0#N)

theorem rvAddSubSpec_false {N : Nat} (a b : BitVec N) :
    rvAddSubSpec a b false = a + b := by
  simp [rvAddSubSpec]

theorem rvAddSubSpec_true {N : Nat} (a b : BitVec N) :
    rvAddSubSpec a b true = a - b := by
  simp only [rvAddSubSpec, ↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt
  have hb := b.isLt
  have hpow : 0 < 2 ^ N := Nat.two_pow_pos N
  by_cases hN : N = 0
  · subst hN; simp [Nat.mod_one]
  · have h1 : 1 % 2 ^ N = 1 := Nat.mod_eq_of_lt (by
      have : 2 ≤ 2 ^ N := by
        cases N with
        | zero => omega
        | succ m => have := Nat.two_pow_pos m; simp [Nat.pow_succ]; omega
      omega)
    rw [h1, Nat.mod_add_mod]
    congr 1
    omega

private theorem bv_getLsbD_eq_testBit {N : Nat} (x : BitVec N) (k : Nat) :
    x.getLsbD k = x.toNat.testBit k := rfl

private theorem nat_mod_pow_succ (n k : Nat) :
    n % 2 ^ (k + 1) = n % 2 ^ k + (if n.testBit k then 1 else 0) * 2 ^ k := by
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hbit : (if n.testBit k then 1 else 0) = (n / 2 ^ k) % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlt : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h : (n / 2 ^ k) % 2 = 1 <;> (simp [h]; try omega)
  rw [hbit, Nat.pow_succ]
  have hdiv1 : n = (n / 2 ^ k) * 2 ^ k + n % 2 ^ k := by
    have := Nat.div_add_mod n (2 ^ k); rw [Nat.mul_comm] at this; omega
  have hdiv2 : n / 2 ^ k = (n / 2 ^ k / 2) * 2 + (n / 2 ^ k) % 2 := by
    have := Nat.div_add_mod (n / 2 ^ k) 2; omega
  have hdecomp : n = (n % 2 ^ k + (n / 2 ^ k) % 2 * 2 ^ k) + (n / 2 ^ k / 2) * (2 ^ k * 2) := by
    rw [hdiv1, hdiv2]; grind
  have hlt1 : n % 2 ^ k < 2 ^ k := Nat.mod_lt n hpow
  have hlt2 : (n / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
  have hlt : n % 2 ^ k + (n / 2 ^ k) % 2 * 2 ^ k < 2 ^ k * 2 := by
    rcases (by omega : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1) with h0 | h1
    · rw [h0]; simp; omega
    · rw [h1]; simp; omega
  conv_lhs => rw [hdecomp]
  rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]

private theorem bv1_ofBool_toNat (b : Bool) :
    (BitVec.ofBool b).toNat = if b then 1 else 0 := by
  cases b <;> decide

private theorem bv1_eq_of_toNat {x : BitVec 1} {b : Bool}
    (h : x.toNat = if b then 1 else 0) : x = BitVec.ofBool b := by
  rcases bv1_cases x with rfl | rfl <;> cases b <;> simp at h ⊢

private theorem bv_xor_ofBool_eq_eff {N : Nat} (b : BitVec N) (sub : Bool) {k : Nat} (hk : k < N) :
    BitVec.ofBool (b.getLsbD k) ^^^ BitVec.ofBool sub =
      BitVec.ofBool ((if sub then ~~~b else b).getLsbD k) := by
  cases sub with
  | false => simp
  | true =>
    simp only [↓reduceIte, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    cases b.getLsbD k <;> decide

/-- Core `N`-cycle carry and bit-stream invariant of `serv_alu`'s bit-serial adder/subtractor. -/
theorem serv_alu_serial_addsub_core {N : Nat} {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec N) (sub : Bool) (t₀ : Nat)
    (hCy0 : serv_alu.netSig env "add_cy_r" 1 t₀ = BitVec.ofBool sub)
    (hEn  : ∀ k < N, serv_alu.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSub : ∀ k < N, serv_alu.portSig env "i_sub" 1 (t₀ + k) = BitVec.ofBool sub)
    (hRs1 : ∀ k < N, serv_alu.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < N, serv_alu.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k)) :
    let bEff := if sub then ~~~b else b
    let subNat := if sub then 1 else 0
    (∀ k ≤ N,
      (serv_alu.netSig env "add_cy_r" 1 (t₀ + k)).toNat =
        (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) / 2 ^ k) ∧
    (∀ k < N,
      serv_alu.netSig env "result_add" 1 (t₀ + k) =
        BitVec.ofBool ((rvAddSubSpec a b sub).getLsbD k)) := by
  intro bEff subNat
  have eqs := serv_alu_equations hv
  have hCyInv : ∀ k ≤ N,
      (serv_alu.netSig env "add_cy_r" 1 (t₀ + k)).toNat =
        (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) / 2 ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.div_one, hCy0, subNat, Nat.zero_add]
      apply bv1_ofBool_toNat
    | succ k ih =>
      have hkN : k < N := by omega
      have hPrev := ih (by omega)
      have hStep := serv_alu_full_adder_step hv (t₀ + k)
      rw [hRs1 k hkN, hOpB k hkN, hSub k hkN, bv_xor_ofBool_eq_eff b sub hkN,
          bv1_ofBool_toNat, bv1_ofBool_toNat, hPrev] at hStep
      have hNext := eqs.add_cy_r_nxt (t₀ + k)
      rw [hEn k hkN] at hNext
      have hNext' : serv_alu.netSig env "add_cy_r" 1 (t₀ + (k + 1)) =
          serv_alu.netSig env "add_cy" 1 (t₀ + k) := by
        simpa [Nat.add_assoc] using hNext
      rw [hNext']
      have hSum : a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat =
          (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) +
          ((if a.getLsbD k then 1 else 0) + (if bEff.getLsbD k then 1 else 0)) * 2 ^ k := by
        rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ bEff.toNat k,
            ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
        grind
      have hDivK : (a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ k =
          (serv_alu.netSig env "result_add" 1 (t₀ + k)).toNat +
            2 * (serv_alu.netSig env "add_cy" 1 (t₀ + k)).toNat := by
        rw [hSum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        change (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) / 2 ^ k +
          ((if a.getLsbD k = true then 1 else 0) +
           (if (if sub = true then ~~~b else b).getLsbD k = true then 1 else 0)) = _
        omega
      have hDivSucc : (a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ (k + 1) =
          ((a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hResLt : (serv_alu.netSig env "result_add" 1 (t₀ + k)).toNat < 2 :=
        (serv_alu.netSig env "result_add" 1 (t₀ + k)).isLt
      rw [hDivSucc, hDivK]
      omega
  refine ⟨hCyInv, ?_⟩
  intro k hkN
  have hStep := serv_alu_full_adder_step hv (t₀ + k)
  rw [hRs1 k hkN, hOpB k hkN, hSub k hkN, bv_xor_ofBool_eq_eff b sub hkN,
      bv1_ofBool_toNat, bv1_ofBool_toNat, hCyInv k (by omega)] at hStep
  have hSum : a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat =
      (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) +
      ((if a.getLsbD k then 1 else 0) + (if bEff.getLsbD k then 1 else 0)) * 2 ^ k := by
    rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ bEff.toNat k,
        ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
    grind
  have hDivK : (a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ k =
      (serv_alu.netSig env "result_add" 1 (t₀ + k)).toNat +
        2 * (serv_alu.netSig env "add_cy" 1 (t₀ + k)).toNat := by
    rw [hSum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    change (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + subNat) / 2 ^ k +
      ((if a.getLsbD k = true then 1 else 0) +
       (if (if sub = true then ~~~b else b).getLsbD k = true then 1 else 0)) = _
    omega
  have hResLt : (serv_alu.netSig env "result_add" 1 (t₀ + k)).toNat < 2 :=
    (serv_alu.netSig env "result_add" 1 (t₀ + k)).isLt
  have hMod : (serv_alu.netSig env "result_add" 1 (t₀ + k)).toNat =
      ((a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ k) % 2 := by
    omega
  have hFullMod : ((a.toNat + bEff.toNat + subNat) / 2 ^ k) % 2 =
      ((a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) / 2 ^ k) % 2 := by
    have haDecomp : a.toNat = a.toNat % 2 ^ (k + 1) + (a.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
      have := Nat.div_add_mod a.toNat (2 ^ (k + 1)); rw [Nat.mul_comm] at this; omega
    have hbDecomp : bEff.toNat = bEff.toNat % 2 ^ (k + 1) + (bEff.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
      have := Nat.div_add_mod bEff.toNat (2 ^ (k + 1)); rw [Nat.mul_comm] at this; omega
    have hEq : a.toNat + bEff.toNat + subNat =
        (a.toNat % 2 ^ (k + 1) + bEff.toNat % 2 ^ (k + 1) + subNat) +
        (2 * (a.toNat / 2 ^ (k + 1) + bEff.toNat / 2 ^ (k + 1))) * 2 ^ k := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [haDecomp, hbDecomp, h2]
      grind
    rw [hEq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    omega
  have hSpecBit : (if (rvAddSubSpec a b sub).getLsbD k then 1 else 0) =
      ((a.toNat + bEff.toNat + subNat) / 2 ^ k) % 2 := by
    have hToNat : (rvAddSubSpec a b sub).toNat = (a.toNat + bEff.toNat + subNat) % 2 ^ N := by
      simp only [rvAddSubSpec, bEff, subNat, BitVec.toNat_add]
      cases sub with
      | false => simp
      | true =>
        simp only [↓reduceIte, BitVec.toNat_ofNat]
        have hN : 0 < N := by omega
        have h2 : 2 ≤ 2 ^ N := by
          cases N with
          | zero => omega
          | succ m => have := Nat.two_pow_pos m; simp [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ N), Nat.mod_add_mod]
    rw [bv_getLsbD_eq_testBit, hToNat, Nat.testBit_eq_decide_div_mod_eq]
    have hSubPow : 2 ^ N = 2 ^ (k + 1) * 2 ^ (N - (k + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDivMod : ((a.toNat + bEff.toNat + subNat) % 2 ^ N / 2 ^ k) % 2 =
        ((a.toNat + bEff.toNat + subNat) / 2 ^ k) % 2 := by
      have hdecomp : a.toNat + bEff.toNat + subNat =
          (a.toNat + bEff.toNat + subNat) % 2 ^ N +
          ((a.toNat + bEff.toNat + subNat) / 2 ^ N) * 2 ^ N := by
        have := Nat.div_add_mod (a.toNat + bEff.toNat + subNat) (2 ^ N)
        rw [Nat.mul_comm] at this; omega
      have hEq : a.toNat + bEff.toNat + subNat =
          (a.toNat + bEff.toNat + subNat) % 2 ^ N +
          (2 * (((a.toNat + bEff.toNat + subNat) / 2 ^ N) * 2 ^ (N - (k + 1)))) * 2 ^ k := by
        rw [hdecomp, hSubPow, Nat.pow_succ]
        grind
      conv_rhs => rw [hEq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      omega
    rw [hDivMod]
    have hlt : ((a.toNat + bEff.toNat + subNat) / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : ((a.toNat + bEff.toNat + subNat) / 2 ^ k) % 2 = 1 <;> (simp [h1]; try omega)
  apply bv1_eq_of_toNat
  omega

/-- **`N`-Cycle Bit-Serial `ADD`/`SUB` Theorem (`serv_alu`):**
    Over `N` active cycles (`i_en = 1`, `add_cy_r 0 = i_sub`, `i_rd_sel = 3'b001`, `i_buf = 0`),
    the bit stream emitted on `o_rd` equals bit-for-bit `a + (if sub then ~~~b else b) + sub`. -/
theorem serv_alu_serial_addsub {N : Nat} {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec N) (sub : Bool)
    (hCy0 : serv_alu.netSig env "add_cy_r" 1 0 = BitVec.ofBool sub)
    (hEn  : ∀ k < N, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hSub : ∀ k < N, serv_alu.portSig env "i_sub" 1 k = BitVec.ofBool sub)
    (hRs1 : ∀ k < N, serv_alu.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < N, serv_alu.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < N, serv_alu.portSig env "i_rd_sel" 3 k = 1#3)
    (hBuf : ∀ k < N, serv_alu.portSig env "i_buf" 1 k = 0#1) :
    ∀ k < N, serv_alu.portSig env "o_rd" 1 k =
      BitVec.ofBool ((rvAddSubSpec a b sub).getLsbD k) := by
  have hCore := serv_alu_serial_addsub_core hv a b sub 0 hCy0
    (by simpa using hEn) (by simpa using hSub) (by simpa using hRs1) (by simpa using hOpB)
  have eqs := serv_alu_equations hv
  intro k hk
  rw [eqs.o_rd_eq k, hSel k hk, serv_o_rd_add_sel, hBuf k hk, BitVec.zero_or]
  simpa using hCore.2 k hk

/-- **RV32I 32-Bit `ADD` Theorem (`serv_alu`):** 32 cycles of bit-serial addition compute `a + b`. -/
theorem serv_alu_rv32i_add {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec 32)
    (hCy0 : serv_alu.netSig env "add_cy_r" 1 0 = 0#1)
    (hEn  : ∀ k < 32, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hSub : ∀ k < 32, serv_alu.portSig env "i_sub" 1 k = 0#1)
    (hRs1 : ∀ k < 32, serv_alu.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < 32, serv_alu.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < 32, serv_alu.portSig env "i_rd_sel" 3 k = 1#3)
    (hBuf : ∀ k < 32, serv_alu.portSig env "i_buf" 1 k = 0#1) :
    ∀ k < 32, serv_alu.portSig env "o_rd" 1 k = BitVec.ofBool ((a + b).getLsbD k) := by
  simpa [rvAddSubSpec_false] using
    serv_alu_serial_addsub hv a b false hCy0 hEn hSub hRs1 hOpB hSel hBuf

/-- **RV32I 32-Bit `SUB` Theorem (`serv_alu`):** 32 cycles of bit-serial subtraction compute `a - b`. -/
theorem serv_alu_rv32i_sub {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec 32)
    (hCy0 : serv_alu.netSig env "add_cy_r" 1 0 = 1#1)
    (hEn  : ∀ k < 32, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hSub : ∀ k < 32, serv_alu.portSig env "i_sub" 1 k = 1#1)
    (hRs1 : ∀ k < 32, serv_alu.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < 32, serv_alu.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < 32, serv_alu.portSig env "i_rd_sel" 3 k = 1#3)
    (hBuf : ∀ k < 32, serv_alu.portSig env "i_buf" 1 k = 0#1) :
    ∀ k < 32, serv_alu.portSig env "o_rd" 1 k = BitVec.ofBool ((a - b).getLsbD k) := by
  simpa [rvAddSubSpec_true] using
    serv_alu_serial_addsub hv a b true hCy0 hEn hSub hRs1 hOpB hSel hBuf

/-! ### Comparison Semantics: Multi-Cycle Equality (`EQ`) & Signed/Unsigned `<` (`SLT`/`SLTU`) -/

private theorem bv1_not_and_ofBool (r : BitVec 1) (p : Bool) :
    ~~~r &&& BitVec.ofBool p = BitVec.ofBool ((r == 0#1) && p) := by
  rcases bv1_cases r with rfl | rfl <;> cases p <;> decide

private theorem bv1_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide
private theorem bv1_or_zero (x : BitVec 1) : x ||| 0#1 = x := by revert x; decide

/-- **Multi-Cycle Equality Accumulation (`serv_alu`):**
    With `i_cmp_eq = 1`, `i_en = 1`, `i_cnt0 = (k == 0)`, `o_cmp` accumulates the bitwise
    all-zero test across cycles `0 .. k`. -/
theorem serv_alu_cmp_eq_accum {N : Nat} {env : NetEnv}
    (hv : serv_alu.valid env)
    (hEn    : ∀ k < N, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hCmpEq : ∀ k < N, serv_alu.portSig env "i_cmp_eq" 1 k = 1#1)
    (hCnt0  : ∀ k < N, serv_alu.portSig env "i_cnt0" 1 k = BitVec.ofBool (k == 0)) :
    ∀ k < N,
      serv_alu.portSig env "o_cmp" 1 k =
        BitVec.ofBool ((List.range (k + 1)).all fun j =>
          serv_alu.netSig env "result_add" 1 j == 0#1) := by
  have eqs := serv_alu_equations hv
  intro k hk
  induction k with
  | zero =>
    rw [eqs.o_cmp_eq 0, hCmpEq 0 hk]
    simp only [beq_self_eq_true, ↓reduceIte, eqs.result_eq_eq 0, hCnt0 0 hk]
    have h1 : BitVec.ofBool true = 1#1 := rfl
    rw [h1, bv1_or_one]
    have h2 : ∀ r : BitVec 1, ~~~r &&& 1#1 = BitVec.ofBool (r == 0#1) := by
      intro r; rcases bv1_cases r with rfl | rfl <;> decide
    rw [h2]
    simp [List.range_succ]
  | succ k ih =>
    have hkN : k < N := by omega
    have hPrev := ih hkN
    have hCmpNext := eqs.cmp_r_nxt k
    rw [hEn k hkN] at hCmpNext
    simp only [beq_self_eq_true, ↓reduceIte] at hCmpNext
    rw [eqs.o_cmp_eq (k + 1), hCmpEq (k + 1) hk]
    simp only [beq_self_eq_true, ↓reduceIte, eqs.result_eq_eq (k + 1), hCnt0 (k + 1) hk]
    have h0 : BitVec.ofBool (k + 1 == 0) = 0#1 := rfl
    rw [h0, bv1_or_zero, hCmpNext, hPrev, bv1_not_and_ofBool]
    congr 1
    conv_rhs => rw [List.range_succ, List.all_append]
    simp [Bool.and_comm]

/-- **Full `N`-Bit Equality Theorem (`BEQ`/`BNE` on `serv_alu`):**
    Feeding `a` and `b` in subtract-compare mode (`i_sub = 1`, `i_cmp_eq = 1`, `add_cy_r 0 = 1`)
    produces `o_cmp (N - 1) = BitVec.ofBool (a == b)`. -/
theorem serv_alu_eq_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec N)
    (hCy0   : serv_alu.netSig env "add_cy_r" 1 0 = 1#1)
    (hEn    : ∀ k < N, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hSub   : ∀ k < N, serv_alu.portSig env "i_sub" 1 k = 1#1)
    (hCmpEq : ∀ k < N, serv_alu.portSig env "i_cmp_eq" 1 k = 1#1)
    (hCnt0  : ∀ k < N, serv_alu.portSig env "i_cnt0" 1 k = BitVec.ofBool (k == 0))
    (hRs1   : ∀ k < N, serv_alu.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB   : ∀ k < N, serv_alu.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k)) :
    serv_alu.portSig env "o_cmp" 1 (N - 1) = BitVec.ofBool (a == b) := by
  have hAcc := serv_alu_cmp_eq_accum hv hEn hCmpEq hCnt0 (N - 1) (by omega)
  have hCore := serv_alu_serial_addsub_core hv a b true 0 hCy0
    (by simpa using hEn) (by simpa using hSub) (by simpa using hRs1) (by simpa using hOpB)
  rw [hAcc, show N - 1 + 1 = N by omega]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro hall
    have hDiffZero : a - b = 0#N := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hres := hall i hi
      have hbit : serv_alu.netSig env "result_add" 1 i = BitVec.ofBool ((a - b).getLsbD i) := by
        simpa [rvAddSubSpec_true] using hCore.2 i hi
      rw [hbit] at hres
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_zero]
      cases h : (a - b).getLsbD i <;> simp_all
    have hEq : a = b := by
      have hAdd := congrArg (· + b) hDiffZero
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at hAdd
    assumption
  · intro heq j hj
    subst heq
    have hbit : serv_alu.netSig env "result_add" 1 j = BitVec.ofBool ((a - a).getLsbD j) := by
      simpa [rvAddSubSpec_true] using hCore.2 j hj
    rw [hbit, BitVec.sub_self, BitVec.getLsbD_zero]
    rfl

private theorem serv_lt_bool_formula (aMsb bMsb sig carryOut : Bool) :
    (BitVec.ofBool aMsb &&& BitVec.ofBool sig) ^^^
      ~~~(BitVec.ofBool bMsb &&& BitVec.ofBool sig) ^^^
      BitVec.ofBool carryOut =
    BitVec.ofBool (if sig then (aMsb ^^ bMsb) ^^ (!carryOut) else !carryOut) := by
  cases aMsb <;> cases bMsb <;> cases sig <;> cases carryOut <;> decide

private theorem slt_eq_xor_msb_ult {N : Nat} (hN : 0 < N) (a b : BitVec N) :
    a.slt b = ((a.msb ^^ b.msb) ^^ a.ult b) := by
  have ha := a.isLt
  have hb := b.isLt
  have hHalf : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hHalfI : (2 : Int) ^ N = 2 * ((2 ^ (N - 1) : Nat) : Int) := by
    have h1 : ((2 ^ N : Nat) : Int) = (2 : Int) ^ N := by simp
    rw [← h1, hHalf]
    simp
  have haMsb : a.msb = decide (2 ^ (N - 1) ≤ a.toNat) := BitVec.msb_eq_decide a
  have hbMsb : b.msb = decide (2 ^ (N - 1) ≤ b.toNat) := BitVec.msb_eq_decide b
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt_eq_msb_cond]
  cases ham : a.msb <;> cases hbm : b.msb
  all_goals
    simp [ham, hbm] at haMsb hbMsb
    simp only [Bool.false_xor, Bool.true_xor, ↓reduceIte, Bool.false_eq_true]
    by_cases hlt : a.toNat < b.toNat <;> (simp [hlt]; try omega)

/-- **Full `N`-Bit Signed/Unsigned Less-Than Theorem (`SLT`/`SLTU`/`BLT`/`BLTU` on `serv_alu`):**
    At the MSB cycle `N - 1` (`i_sub = 1`, `i_cmp_eq = 0`, `add_cy_r 0 = 1`), `o_cmp` outputs
    `BitVec.ofBool (if sig then a.slt b else a.ult b)`. -/
theorem serv_alu_lt_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu.valid env) (a b : BitVec N) (sig : Bool)
    (hCy0    : serv_alu.netSig env "add_cy_r" 1 0 = 1#1)
    (hEn     : ∀ k < N, serv_alu.portSig env "i_en" 1 k = 1#1)
    (hSub    : ∀ k < N, serv_alu.portSig env "i_sub" 1 k = 1#1)
    (hCmpEq  : serv_alu.portSig env "i_cmp_eq" 1 (N - 1) = 0#1)
    (hCmpSig : serv_alu.portSig env "i_cmp_sig" 1 (N - 1) = BitVec.ofBool sig)
    (hRs1    : ∀ k < N, serv_alu.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB    : ∀ k < N, serv_alu.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k)) :
    serv_alu.portSig env "o_cmp" 1 (N - 1) =
      BitVec.ofBool (if sig then a.slt b else a.ult b) := by
  have eqs := serv_alu_equations hv
  have hCore := serv_alu_serial_addsub_core hv a b true 0 hCy0
    (by simpa using hEn) (by simpa using hSub) (by simpa using hRs1) (by simpa using hOpB)
  -- Final carry-out at MSB cycle `N - 1` equals `add_cy_r N` = `!(a.ult b)`.
  have hCyNext := eqs.add_cy_r_nxt (N - 1)
  rw [hEn (N - 1) (by omega), show N - 1 + 1 = N by omega] at hCyNext
  simp only [beq_self_eq_true, ↓reduceIte] at hCyNext
  have hCyN := hCore.1 N (Nat.le_refl N)
  simp only [Nat.zero_add, ↓reduceIte, BitVec.toNat_not] at hCyN
  have ha := a.isLt
  have hb := b.isLt
  have hNotMod : (2 ^ N - 1 - b.toNat) % 2 ^ N = 2 ^ N - 1 - b.toNat :=
    Nat.mod_eq_of_lt (by omega)
  have haMod : a.toNat % 2 ^ N = a.toNat := Nat.mod_eq_of_lt ha
  rw [haMod, hNotMod, hCyNext] at hCyN
  have hCyBool : serv_alu.netSig env "add_cy" 1 (N - 1) = BitVec.ofBool (!(a.ult b)) := by
    apply bv1_eq_of_toNat
    rw [hCyN]
    simp only [BitVec.ult]
    by_cases hlt : a.toNat < b.toNat
    · have hdiv : (a.toNat + (2 ^ N - 1 - b.toNat) + 1) / 2 ^ N = 0 :=
        Nat.div_eq_of_lt (by omega)
      simp [hlt, hdiv]
    · have hdiv : (a.toNat + (2 ^ N - 1 - b.toNat) + 1) / 2 ^ N = 1 := by
        have h1 : 2 ^ N ≤ a.toNat + (2 ^ N - 1 - b.toNat) + 1 := by omega
        have h2 : a.toNat + (2 ^ N - 1 - b.toNat) + 1 < 2 * 2 ^ N := by omega
        have hlo := Nat.div_le_div_right (c := 2 ^ N) h1
        rw [Nat.div_self (Nat.two_pow_pos N)] at hlo
        have hhi := Nat.div_lt_of_lt_mul h2
        omega
      simp [hlt, hdiv]
  rw [eqs.o_cmp_eq (N - 1), hCmpEq]
  simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [eqs.result_lt_eq (N - 1), eqs.rs1_sx_eq (N - 1), eqs.op_b_sx_eq (N - 1),
      hRs1 (N - 1) (by omega), hOpB (N - 1) (by omega), hCmpSig, hCyBool,
      ← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last,
      serv_lt_bool_formula]
  cases sig with
  | false => simp
  | true  => simp [slt_eq_xor_msb_ult hN a b]

end ServAluFunctional

/-! ## Part 3: Universally Verified Wire-Level RTLIL Optimization Pass (`servOptPass`) -/

/-- Local 1-bit RTLIL cell strength-reduction rewrite:
    - 1-bit unsigned `$add` → `$xor`
    - 1-bit `$logic_not` → `$not`
    - 1-bit `$logic_or` → `$or`
    - 1-bit `$logic_and` → `$and` -/
@[simp] def optCellSpec : CellSpec → CellSpec
  | .binary .add false false 1 1 1 a b y => .binary .xor false false 1 1 1 a b y
  | .unary .logicNot aS 1 1 a y          => .unary .not aS 1 1 a y
  | .binary .logicOr aS bS 1 1 1 a b y   => .binary .or aS bS 1 1 1 a b y
  | .binary .logicAnd aS bS 1 1 1 a b y  => .binary .and aS bS 1 1 1 a b y
  | spec                                 => spec

@[simp] def optCell (c : Cell) : Cell :=
  { c with spec := optCellSpec c.spec }

/-- Universally sound wire-level RTLIL optimization pass applicable to ANY `YosysModule`. -/
def servOptPass (m : YosysModule) : YosysModule :=
  { m with cells := m.cells.map optCell }

/-- Count how many cells in `m` are rewritten by `servOptPass`. -/
def countServOptRewrites (m : YosysModule) : Nat :=
  (m.cells.filter fun c => optCell c != c).length

theorem optCell_valid_iff (env : NetEnv) (c : Cell) :
    cellValid env (optCell c) ↔ cellValid env c := by
  cases c with
  | mk name spec =>
    cases spec with
    | unary op aS wA wY a y =>
      cases op <;> try rfl
      cases wA with
      | zero => rfl
      | succ wA' =>
        cases wA' with
        | succ _ => rfl
        | zero =>
          cases wY with
          | zero => rfl
          | succ wY' =>
            cases wY' with
            | succ _ => rfl
            | zero =>
              simp [optCell, optCellSpec, cellValid, bv1_logicNot_eq_not]
    | binary op aS bS wA wB wY a b y =>
      cases op <;> try rfl
      · -- `.add`
        cases aS <;> try rfl
        cases bS <;> try rfl
        cases wA with
        | zero => rfl
        | succ wA' =>
          cases wA' with
          | succ _ => rfl
          | zero =>
            cases wB with
            | zero => rfl
            | succ wB' =>
              cases wB' with
              | succ _ => rfl
              | zero =>
                cases wY with
                | zero => rfl
                | succ wY' =>
                  cases wY' with
                  | succ _ => rfl
                  | zero =>
                    simp [optCell, optCellSpec, cellValid, bv1_add_eq_xor]
      · -- `.logicAnd`
        cases wA with
        | zero => rfl
        | succ wA' =>
          cases wA' with
          | succ _ => rfl
          | zero =>
            cases wB with
            | zero => rfl
            | succ wB' =>
              cases wB' with
              | succ _ => rfl
              | zero =>
                cases wY with
                | zero => rfl
                | succ wY' =>
                  cases wY' with
                  | succ _ => rfl
                  | zero =>
                    simp [optCell, optCellSpec, cellValid, bv1_logicAnd_eq_and]
      · -- `.logicOr`
        cases wA with
        | zero => rfl
        | succ wA' =>
          cases wA' with
          | succ _ => rfl
          | zero =>
            cases wB with
            | zero => rfl
            | succ wB' =>
              cases wB' with
              | succ _ => rfl
              | zero =>
                cases wY with
                | zero => rfl
                | succ wY' =>
                  cases wY' with
                  | succ _ => rfl
                  | zero =>
                    simp [optCell, optCellSpec, cellValid, bv1_logicOr_eq_or]
    | _ => rfl

/-- **Universal Net-Environment Preservation (`servOptPass`):**
    For EVERY `YosysModule` `m` and EVERY `NetEnv` `env`, `servOptPass m` has the exact same
    set of valid executions as `m` (zero side conditions!). -/
theorem servOptPass_valid_iff (m : YosysModule) (env : NetEnv) :
    (servOptPass m).valid env ↔ m.valid env := by
  simp only [YosysModule.valid, servOptPass, List.mem_map]
  constructor
  · rintro ⟨hInits, hCells⟩
    refine ⟨hInits, fun c hc => ?_⟩
    apply (optCell_valid_iff env c).mp
    apply hCells (optCell c) ⟨c, hc, rfl⟩
  · rintro ⟨hInits, hCells⟩
    refine ⟨hInits, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    apply (optCell_valid_iff env c).mpr (hCells c hc)

/-- **Universal Bidirectional Stream Equivalence (`servOptPass`):**
    For EVERY `YosysModule` `m`, `m.toStreamModule ≃_sync (servOptPass m).toStreamModule`. -/
theorem servOptPass_syncEquiv (m : YosysModule) :
    m.toStreamModule ≃_sync (servOptPass m).toStreamModule := by
  have hmi1 : MatchInterface m.toStreamModule (servOptPass m).toStreamModule := by
    apply MatchInterface_simpler <;> (intro _; rfl)
  have hmi2 : MatchInterface (servOptPass m).toStreamModule m.toStreamModule := by
    apply MatchInterface_simpler <;> (intro _; rfl)
  refine ⟨⟨hmi1, ?_⟩, ⟨hmi2, ?_⟩⟩
  · intro env hv
    rw [syncValid_toStreamModule] at hv
    refine ⟨env, syncValid_toStreamModule.mpr ((servOptPass_valid_iff m env).mpr hv),
      fun _ _ hp => hp, fun _ _ hp => hp⟩
  · intro env hv
    rw [syncValid_toStreamModule] at hv
    refine ⟨env, syncValid_toStreamModule.mpr ((servOptPass_valid_iff m env).mp hv),
      fun _ _ hp => hp, fun _ _ hp => hp⟩

/-- Materialized optimized `serv_alu` netlist (3 cells rewritten: 2× 1-bit `$add` → `$xor`,
    1× 1-bit `$logic_not` → `$not`). -/
def serv_alu_opt : YosysModule := yosys_eval% (servOptPass serv_alu)

theorem serv_alu_opt_eq : serv_alu_opt = servOptPass serv_alu := by rfl

/-- Materialized optimized full RV32I CPU `serv_top_opt` netlist (35 cells rewritten across
    429 cells: 2× 1-bit `$add` → `$xor`, 32× 1-bit `$logic_not` → `$not`,
    1× 1-bit `$logic_or` → `$or`). -/
def serv_top_opt : YosysModule := yosys_eval% (servOptPass serv_top)

set_option maxRecDepth 4096 in
theorem serv_top_opt_eq : serv_top_opt = servOptPass serv_top := by rfl

-- Verify rewrite counts, single-clock preservation, and lossless JSON round-trip.
#guard countServOptRewrites serv_alu == 3
#guard countServOptRewrites serv_top == 35
#guard serv_alu_opt.isSingleClockDomain == true
#guard serv_top_opt.isSingleClockDomain == true
#guard parseYosysModule serv_alu_opt.toJsonString "serv_alu" == .ok serv_alu_opt
#guard parseYosysModule serv_top_opt.toJsonString "serv_top" == .ok serv_top_opt

/-- Exact cycle-by-cycle wire-level equivalence for `serv_alu` vs. `serv_alu_opt`. -/
theorem serv_alu_opt_equiv : serv_alu.toStreamModule ≃_sync serv_alu_opt.toStreamModule := by
  rw [serv_alu_opt_eq]
  apply servOptPass_syncEquiv

/-- Exact cycle-by-cycle wire-level equivalence across ALL 429 cells of the RV32I SERV CPU! -/
theorem serv_top_opt_equiv : serv_top.toStreamModule ≃_sync serv_top_opt.toStreamModule := by
  rw [serv_top_opt_eq]
  apply servOptPass_syncEquiv

theorem serv_alu_opt_valid_iff (env : NetEnv) :
    serv_alu_opt.valid env ↔ serv_alu.valid env := by
  rw [serv_alu_opt_eq]
  apply servOptPass_valid_iff

theorem serv_top_opt_valid_iff (env : NetEnv) :
    serv_top_opt.valid env ↔ serv_top.valid env := by
  rw [serv_top_opt_eq]
  apply servOptPass_valid_iff

/-! ### Zero-Cost Transfer of RISC-V Functional Specs to `serv_alu_opt` -/

private theorem serv_alu_opt_portSig_eq (env : NetEnv) (name : String) (w : Nat) :
    serv_alu_opt.portSig env name w = serv_alu.portSig env name w := by
  rw [serv_alu_opt_eq]; rfl

private theorem serv_alu_opt_netSig_eq (env : NetEnv) (name : String) (w : Nat) :
    serv_alu_opt.netSig env name w = serv_alu.netSig env name w := by
  rw [serv_alu_opt_eq]; rfl

/-- Transferred `N`-cycle bit-serial `ADD`/`SUB` correctness on `serv_alu_opt`. -/
theorem serv_alu_opt_serial_addsub {N : Nat} {env : NetEnv}
    (hv : serv_alu_opt.valid env) (a b : BitVec N) (sub : Bool)
    (hCy0 : serv_alu_opt.netSig env "add_cy_r" 1 0 = BitVec.ofBool sub)
    (hEn  : ∀ k < N, serv_alu_opt.portSig env "i_en" 1 k = 1#1)
    (hSub : ∀ k < N, serv_alu_opt.portSig env "i_sub" 1 k = BitVec.ofBool sub)
    (hRs1 : ∀ k < N, serv_alu_opt.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < N, serv_alu_opt.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < N, serv_alu_opt.portSig env "i_rd_sel" 3 k = 1#3)
    (hBuf : ∀ k < N, serv_alu_opt.portSig env "i_buf" 1 k = 0#1) :
    ∀ k < N, serv_alu_opt.portSig env "o_rd" 1 k =
      BitVec.ofBool ((rvAddSubSpec a b sub).getLsbD k) := by
  simp only [serv_alu_opt_portSig_eq, serv_alu_opt_netSig_eq] at *
  apply serv_alu_serial_addsub ((serv_alu_opt_valid_iff env).mp hv) a b sub
    hCy0 hEn hSub hRs1 hOpB hSel hBuf

/-- Transferred RV32I Boolean ALU correctness on `serv_alu_opt`. -/
theorem serv_alu_opt_bool_o_rd {env : NetEnv} (hv : serv_alu_opt.valid env) (t : Nat)
    (hSel : serv_alu_opt.portSig env "i_rd_sel" 3 t = 4#3)
    (hBuf : serv_alu_opt.portSig env "i_buf" 1 t = 0#1) :
    serv_alu_opt.portSig env "o_rd" 1 t =
      rvBoolOp (serv_alu_opt.portSig env "i_bool_op" 2 t)
               (serv_alu_opt.portSig env "i_rs1" 1 t)
               (serv_alu_opt.portSig env "i_op_b" 1 t) := by
  simp only [serv_alu_opt_portSig_eq] at *
  apply serv_alu_bool_o_rd ((serv_alu_opt_valid_iff env).mp hv) t hSel hBuf

/-- Transferred `N`-bit signed/unsigned `<` (`SLT`/`SLTU`) correctness on `serv_alu_opt`. -/
theorem serv_alu_opt_lt_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu_opt.valid env) (a b : BitVec N) (sig : Bool)
    (hCy0    : serv_alu_opt.netSig env "add_cy_r" 1 0 = 1#1)
    (hEn     : ∀ k < N, serv_alu_opt.portSig env "i_en" 1 k = 1#1)
    (hSub    : ∀ k < N, serv_alu_opt.portSig env "i_sub" 1 k = 1#1)
    (hCmpEq  : serv_alu_opt.portSig env "i_cmp_eq" 1 (N - 1) = 0#1)
    (hCmpSig : serv_alu_opt.portSig env "i_cmp_sig" 1 (N - 1) = BitVec.ofBool sig)
    (hRs1    : ∀ k < N, serv_alu_opt.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB    : ∀ k < N, serv_alu_opt.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k)) :
    serv_alu_opt.portSig env "o_cmp" 1 (N - 1) =
      BitVec.ofBool (if sig then a.slt b else a.ult b) := by
  simp only [serv_alu_opt_portSig_eq, serv_alu_opt_netSig_eq] at *
  apply serv_alu_lt_spec hN ((serv_alu_opt_valid_iff env).mp hv) a b sig
    hCy0 hEn hSub hCmpEq hCmpSig hRs1 hOpB

/-- Transferred `N`-bit equality (`BEQ`/`BNE`) correctness on `serv_alu_opt`. -/
theorem serv_alu_opt_eq_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu_opt.valid env) (a b : BitVec N)
    (hCy0   : serv_alu_opt.netSig env "add_cy_r" 1 0 = 1#1)
    (hEn    : ∀ k < N, serv_alu_opt.portSig env "i_en" 1 k = 1#1)
    (hSub   : ∀ k < N, serv_alu_opt.portSig env "i_sub" 1 k = 1#1)
    (hCmpEq : ∀ k < N, serv_alu_opt.portSig env "i_cmp_eq" 1 k = 1#1)
    (hCnt0  : ∀ k < N, serv_alu_opt.portSig env "i_cnt0" 1 k = BitVec.ofBool (k == 0))
    (hRs1   : ∀ k < N, serv_alu_opt.portSig env "i_rs1" 1 k = BitVec.ofBool (a.getLsbD k))
    (hOpB   : ∀ k < N, serv_alu_opt.portSig env "i_op_b" 1 k = BitVec.ofBool (b.getLsbD k)) :
    serv_alu_opt.portSig env "o_cmp" 1 (N - 1) = BitVec.ofBool (a == b) := by
  simp only [serv_alu_opt_portSig_eq, serv_alu_opt_netSig_eq] at *
  apply serv_alu_eq_spec hN ((serv_alu_opt_valid_iff env).mp hv) a b
    hCy0 hEn hSub hCmpEq hCnt0 hRs1 hOpB

/-! ## Part 4: Layer-3 STA (`TimedJson`) & Native Graphiti `⊑` (`CombStreamBridge`) -/

/-- Realistic CMOS-style FF timing: `tSu = 2`, `tHd = 1`, `tCqMin = 1`, `tCqMax = 3`. -/
def servFFTiming : FFTiming where
  tSu    := 2
  tHd    := 1
  tCqMin := 1
  tCqMax := 3
  cq_le  := by omega

/-- Realistic per-cell delay library differentiating simple bitwise gates from
    arithmetic/reduction/mux cells:
    - `$not`, `$and`, `$or`, `$xor`: `[1, 1]`
    - `$mux`, `$logic_not`, `$logic_or`, `$logic_and`, `$reduce_or`, `$eq`: `[1, 2]`
    - `$add`, `$sub`: `[2, 4]`
    - All FFs: `tSu = 2, tHd = 1, tCq = 1..3`. -/
def servTiming : CellTiming where
  combDelay := fun c =>
    match c.spec with
    | .unary .not _ _ _ _ _        => (1, 1)
    | .binary .and _ _ _ _ _ _ _ _ => (1, 1)
    | .binary .or _ _ _ _ _ _ _ _  => (1, 1)
    | .binary .xor _ _ _ _ _ _ _ _ => (1, 1)
    | .binary .add _ _ _ _ _ _ _ _ => (2, 4)
    | .binary .sub _ _ _ _ _ _ _ _ => (2, 4)
    | _                            => (1, 2)
  regTiming := fun _ => servFFTiming.toRegTiming

/-- Synchronized primary input timing for both `serv_alu` and `serv_top` (`clk` excluded;
    all data/control inputs arrive within 2 ns after the edge and hold 1 ns past the next). -/
def servInTiming : String → Option NetTiming
  | "clk" => none
  | _     => some (NetTiming.ofSyncInput 1 2)

/-! ### Part 4a: Direct Kernel-Checked STA & `⊑` Bridge on `serv_alu` and `serv_alu_opt` -/

def servAluCert    : STACert := sta_cert_eval% (computeSTA serv_alu     servTiming servInTiming)
def servAluOptCert : STACert := sta_cert_eval% (computeSTA serv_alu_opt servTiming servInTiming)

def servAluOutTiming    (name : String) : NetTiming := computePortTiming serv_alu     servAluCert    name
def servAluOptOutTiming (name : String) : NetTiming := computePortTiming serv_alu_opt servAluOptCert name

-- Observe strict critical-path tightening from `servOptPass` on `serv_alu`:
--   - Unoptimized `serv_alu`: `result_lt` uses two 1-bit `$add`s (+4 ns each) → `o_cmp` arr = 17 ns, period = 19 ns!
--   - Optimized `serv_alu_opt`: 1-bit `$add`→`$xor` (+1 ns) & `$logic_not`→`$not` (+1 ns) → `o_cmp` arr = 15 ns, period = 17 ns!
#guard checkSTA serv_alu     servTiming 17 18 servInTiming servAluCert    == false
#guard checkSTA serv_alu     servTiming 17 19 servInTiming servAluCert    == true
#guard checkSTA serv_alu_opt servTiming 15 16 servInTiming servAluOptCert == false
#guard checkSTA serv_alu_opt servTiming 15 17 servInTiming servAluOptCert == true
#guard servAluOutTiming    "o_cmp" == ⟨15, 17, 3⟩
#guard servAluOptOutTiming "o_cmp" == ⟨13, 15, 3⟩
#guard servAluOptOutTiming "o_rd"  == ⟨13, 15, 4⟩

/-- Kernel-verified STA closure for unoptimized `serv_alu` at `(firstEdge = 17, period = 19)`. -/
theorem serv_alu_sta_ok :
    checkSTA serv_alu servTiming 17 19 servInTiming servAluCert = true := by decide

/-- Kernel-verified STA closure for optimized `serv_alu_opt` at strictly tighter `(15, 17)`. -/
theorem serv_alu_opt_sta_ok :
    checkSTA serv_alu_opt servTiming 15 17 servInTiming servAluOptCert = true := by decide

theorem serv_alu_opt_hold_ge1 : checkAllHoldGe1 servAluOptCert = true := by decide

theorem serv_alu_opt_outputs_sta_ok :
    ∀ q ∈ serv_alu_opt.outputPorts,
      checkPortTiming servAluOptCert q.bits (servAluOptOutTiming q.name) = true := by
  decide

/-- **End-to-End Layer-3 → Layer-1 → RV32I ALU Theorem (`serv_alu_opt`):**
    For ANY clock domain `clk` with `firstEdge ≥ 15` and `period ≥ 17`, any valid ns-scale
    glitchy execution of `serv_alu_opt` samples to a valid Layer-1 execution of BOTH
    `serv_alu_opt` and original `serv_alu`, satisfies `SyncPortTiming` on `o_cmp` and `o_rd`,
    and matches at-edge (`clk.edge k`) and pre-edge (`clk.edge k - 1`) sampling identically. -/
theorem serv_alu_opt_timed_end_to_end
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 15 ≤ clk.firstEdge)
    (hPer   : 17 ≤ clk.period)
    (hTimed : serv_alu_opt.timedValid servTiming clk nsEnv)
    (hIn    : SyncInputsValid serv_alu_opt clk servInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    serv_alu_opt.valid env ∧
    serv_alu.valid env ∧
    SyncPortTiming clk ⟨13, 15, 3⟩ (serv_alu_opt.portBits "o_cmp") nsEnv ∧
    SyncPortTiming clk ⟨13, 15, 4⟩ (serv_alu_opt.portBits "o_rd") nsEnv ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (serv_alu_opt.portBits "o_rd") =
          evalBits env k (serv_alu_opt.portBits "o_rd")) ∧
    (∀ k, evalBits (sampleAtEdge clk nsEnv) k (serv_alu_opt.portBits "o_cmp") =
          evalBits env k (serv_alu_opt.portBits "o_cmp")) := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction serv_alu_opt servTiming clk
    servInTiming servAluOptCert nsEnv serv_alu_opt_sta_ok hFirst hPer hTimed hIn
  refine ⟨hValid, (serv_alu_opt_valid_iff _).mp hValid,
    yosys_sta_output_timing hAll _ _ (by decide),
    yosys_sta_output_timing hAll _ _ (by decide),
    evalBits_sampleAtEdge_eq_samplePreEdge serv_alu_opt_sta_ok hFirst hPer
      serv_alu_opt_hold_ge1 hAll _ (by decide),
    evalBits_sampleAtEdge_eq_samplePreEdge serv_alu_opt_sta_ok hFirst hPer
      serv_alu_opt_hold_ge1 hAll _ (by decide)⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement on `serv_alu_opt` (period ≥ 17 ns):** -/
theorem serv_alu_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 15 ≤ clk.firstEdge) (hPer : 17 ≤ clk.period) :
    toPrefixTimedModule serv_alu_opt servTiming clk servInTiming ⊑
    toLayer1PrefixSpec serv_alu_opt clk servInTiming servAluOptOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec serv_alu_opt servTiming clk
    servInTiming servAluOptCert servAluOptOutTiming serv_alu_opt_sta_ok hFirst hPer
    serv_alu_opt_outputs_sta_ok

/-! ### Part 4b: Verified `O(N log N)` BST-Reflected STA & `⊑` Bridge on Full 429-Cell RV32I `serv_top`

For the entire 429-cell, 753-net RV32I `serv_top` CPU, naïve linear list scans inside
`checkSTA` take `O(|nets| · |cells|)` kernel WHNF steps. Below we build a small,
axiom-clean, balanced BST + index-tree reflection checker (`fastCheckSTA`) that verifies
every net and cell in `O(N log N)` kernel steps and proves soundness (`fastCheckSTA = true
→ checkSTA = true`), closing `checkSTA` for ALL 429 cells of both `serv_top` and
`serv_top_opt` by kernel `decide` in seconds! -/

section FastBSTSTA

/-- Driver witness hint telling `fastCheckSTA` which input port or cell drives each net. -/
inductive DriverHint where
  | inp  (idx : Nat)
  | cell (idx : Nat)
  deriving Repr, DecidableEq, BEq, Inhabited, Lean.ToExpr

/-- Balanced binary search tree keyed by net-bit ID (`Nat`), giving `O(log N)` kernel lookup. -/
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
  match lo with
  | none   => true
  | some m => decide (m < k)

def optLtHi (k : Nat) (hi : Option Nat) : Bool :=
  match hi with
  | none   => true
  | some m => decide (k < m)

def NetBST.isSorted {α : Type} (lo hi : Option Nat) : NetBST α → Bool
  | .leaf => true
  | .node k _ l r =>
    optLtLo lo k && optLtHi k hi &&
    l.isSorted lo (some k) && r.isSorted (some k) hi

def NetBST.ofSortedSlice {α : Type} (xs : Array (Nat × α)) (lo hi : Nat) : NetBST α :=
  if _h : lo < hi then
    let mid := (lo + hi) / 2
    match xs[mid]? with
    | some (k, v) =>
      .node k v (ofSortedSlice xs lo mid) (ofSortedSlice xs (mid + 1) hi)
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

/-- Balanced positional index tree giving `O(log N)` kernel indexing into ports/cells. -/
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
      match xs[lo]? with
      | some x => .leaf x
      | none   => .empty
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

/-- Extract the underlying flat `STACert` from a balanced `CertTree`. -/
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
    | .net nid =>
      match tree.lookup nid with
      | some (e, _) => pred e
      | none        => false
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
      checkCellSTA timing firstEdge period (certOfTree tree) c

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
      simp only [hr] at h
      simpa [checkCellSTA, hc, hr] using h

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
        | none => false
      | none => false
    | .inp _ => false

/-- `O(N log N)` BST-guided STA checker. -/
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
          | none => simp [hco] at hd
          | some out =>
            simp only [hco, Bool.and_eq_true] at hd ⊢
            refine ⟨hd.1, opsAllCert_of_opsAllTree hs hd.2⟩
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

theorem checkPortTiming_of_tree {tree : CertTree} (hs : tree.isSorted none none = true)
    {bits : List Bit} {outNt : NetTiming}
    (h : checkPortTimingTree tree bits outNt = true) :
    checkPortTiming (certOfTree tree) bits outNt = true :=
  bitsAllCert_of_bitsAllTree hs h

theorem checkAllOutputs_of_tree {m : YosysModule} {tree : CertTree}
    {outTiming : String → NetTiming}
    (hs : tree.isSorted none none = true)
    (h : m.outputPorts.all (fun q => checkPortTimingTree tree q.bits (outTiming q.name)) = true) :
    ∀ q ∈ m.outputPorts, checkPortTiming (certOfTree tree) q.bits (outTiming q.name) = true := by
  simp only [List.all_eq_true] at h
  intro q hq
  apply checkPortTiming_of_tree hs (h q hq)

/-- Untrusted certificate + driver-hint builder (verified independently by `fastCheckSTA`). -/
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
          | none => false) with
        | some idx => .cell idx
        | none => .cell 0
    (nid, (e, hint))
  NetBST.ofList pairs

scoped syntax (name := certTreeEvalTerm) "cert_tree_eval% " term : term
scoped syntax (name := idxTreePortEvalTerm) "port_tree_eval% " term : term
scoped syntax (name := idxTreeCellEvalTerm) "cell_tree_eval% " term : term

open Lean Elab Term Meta in
@[term_elab certTreeEvalTerm]
def elabCertTreeEval : TermElab
  | `(cert_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``NetBST)
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``NetEntry) (mkConst ``DriverHint))
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr CertTree ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab idxTreePortEvalTerm]
def elabPortTreeEval : TermElab
  | `(port_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``IdxTree) (mkConst ``Port)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr (IdxTree Port) ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

open Lean Elab Term Meta in
@[term_elab idxTreeCellEvalTerm]
def elabCellTreeEval : TermElab
  | `(cell_tree_eval% $t:term), _ => do
    let ty := mkApp (mkConst ``IdxTree) (mkConst ``Cell)
    let e ← elabTerm t (some ty)
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    let v ← unsafe evalExpr (IdxTree Cell) ty e
    return toExpr v
  | _, _ => throwUnsupportedSyntax

end FastBSTSTA

def servTopPortTree    : IdxTree Port := port_tree_eval% (IdxTree.ofList serv_top.inputPorts)
def servTopCellTree    : IdxTree Cell := cell_tree_eval% (IdxTree.ofList serv_top.cells)
def servTopTree        : CertTree     := cert_tree_eval% (computeCertTree serv_top servTiming servInTiming)
def servTopCert        : STACert      := certOfTree servTopTree

def servTopOptCellTree : IdxTree Cell := cell_tree_eval% (IdxTree.ofList serv_top_opt.cells)
def servTopOptTree     : CertTree     := cert_tree_eval% (computeCertTree serv_top_opt servTiming servInTiming)
def servTopOptCert     : STACert      := certOfTree servTopOptTree

def servTopOptOutTiming (name : String) : NetTiming :=
  computePortTimingTree serv_top_opt servTopOptTree name

-- Observe strict critical-path tightening on the ENTIRE 429-cell RV32I SERV CPU:
--   - Unoptimized `serv_top`:     closes at `(firstEdge = 36, period = 39)` ns, fails at `period = 38`.
--   - Optimized `serv_top_opt`:   closes at `(firstEdge = 34, period = 37)` ns, fails at `period = 36`.
#guard fastCheckSTA serv_top     servTiming 36 38 servInTiming servTopPortTree servTopCellTree    servTopTree    == false
#guard fastCheckSTA serv_top     servTiming 36 39 servInTiming servTopPortTree servTopCellTree    servTopTree    == true
#guard fastCheckSTA serv_top_opt servTiming 34 36 servInTiming servTopPortTree servTopOptCellTree servTopOptTree == false
#guard fastCheckSTA serv_top_opt servTiming 34 37 servInTiming servTopPortTree servTopOptCellTree servTopOptTree == true

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure on ALL 429 cells (753 nets) of unoptimized RV32I `serv_top` at `(36, 39)`. -/
theorem serv_top_sta_ok :
    checkSTA serv_top servTiming 36 39 servInTiming servTopCert = true :=
  checkSTA_of_fastCheckSTA serv_top servTiming 36 39 servInTiming
    servTopPortTree servTopCellTree servTopTree rfl rfl (by decide)

set_option maxRecDepth 4096 in
/-- Kernel-verified STA closure on ALL 429 cells (753 nets) of optimized RV32I `serv_top_opt` at `(34, 37)`! -/
theorem serv_top_opt_sta_ok :
    checkSTA serv_top_opt servTiming 34 37 servInTiming servTopOptCert = true :=
  checkSTA_of_fastCheckSTA serv_top_opt servTiming 34 37 servInTiming
    servTopPortTree servTopOptCellTree servTopOptTree rfl rfl (by decide)

theorem serv_top_opt_tree_sorted : servTopOptTree.isSorted none none = true := by decide

theorem serv_top_opt_hold_ge1 : checkAllHoldGe1 servTopOptCert = true :=
  checkAllHoldGe1_of_tree (by decide)

set_option maxRecDepth 4096 in
theorem serv_top_opt_outputs_sta_ok :
    ∀ q ∈ serv_top_opt.outputPorts,
      checkPortTiming servTopOptCert q.bits (servTopOptOutTiming q.name) = true :=
  checkAllOutputs_of_tree serv_top_opt_tree_sorted (by decide)

/-- **End-to-End Layer-3 → Layer-1 Full-CPU Theorem (`serv_top_opt`, ALL 429 RV32I cells):**
    For ANY clock domain `clk` with `firstEdge ≥ 34` and `period ≥ 37`, any valid ns-scale
    glitchy execution of the optimized RV32I SERV CPU samples to a valid Layer-1 execution
    of BOTH `serv_top_opt` and the original upstream `serv_top`! -/
theorem serv_top_opt_timed_end_to_end
    (clk : ClockDomain) (nsEnv : NsNetEnv)
    (hFirst : 34 ≤ clk.firstEdge)
    (hPer   : 37 ≤ clk.period)
    (hTimed : serv_top_opt.timedValid servTiming clk nsEnv)
    (hIn    : SyncInputsValid serv_top_opt clk servInTiming nsEnv) :
    let env := samplePreEdge clk nsEnv
    serv_top_opt.valid env ∧
    serv_top.valid env ∧
    (∀ q ∈ serv_top_opt.outputPorts,
      SyncPortTiming clk (servTopOptOutTiming q.name) q.bits nsEnv) := by
  obtain ⟨hAll, hValid⟩ := yosys_sta_abstraction serv_top_opt servTiming clk
    servInTiming servTopOptCert nsEnv serv_top_opt_sta_ok hFirst hPer hTimed hIn
  refine ⟨hValid, (serv_top_opt_valid_iff _).mp hValid, fun q hq =>
    yosys_sta_output_timing hAll q.bits (servTopOptOutTiming q.name)
      (serv_top_opt_outputs_sta_ok q hq)⟩

/-- **Native Graphiti `⊑` Prefix-Stream Refinement on the ENTIRE 429-Cell RV32I `serv_top_opt` CPU!** -/
theorem serv_top_opt_prefix_refines_layer1 (clk : ClockDomain)
    (hFirst : 34 ≤ clk.firstEdge) (hPer : 37 ≤ clk.period) :
    toPrefixTimedModule serv_top_opt servTiming clk servInTiming ⊑
    toLayer1PrefixSpec serv_top_opt clk servInTiming servTopOptOutTiming :=
  toPrefixTimedModule_refines_layer1PrefixSpec serv_top_opt servTiming clk
    servInTiming servTopOptCert servTopOptOutTiming serv_top_opt_sta_ok hFirst hPer
    serv_top_opt_outputs_sta_ok

/-! ## Part 5: Axiom Audit -/

#print axioms serv_alu_equations
#print axioms serv_alu_bool_o_rd
#print axioms serv_alu_full_adder_step
#print axioms serv_alu_serial_addsub
#print axioms serv_alu_rv32i_add
#print axioms serv_alu_rv32i_sub
#print axioms serv_alu_eq_spec
#print axioms serv_alu_lt_spec
#print axioms servOptPass_valid_iff
#print axioms servOptPass_syncEquiv
#print axioms serv_alu_opt_equiv
#print axioms serv_top_opt_equiv
#print axioms serv_alu_opt_serial_addsub
#print axioms serv_alu_opt_bool_o_rd
#print axioms serv_alu_opt_lt_spec
#print axioms serv_alu_opt_eq_spec
#print axioms serv_alu_sta_ok
#print axioms serv_alu_opt_sta_ok
#print axioms serv_alu_opt_timed_end_to_end
#print axioms serv_alu_opt_prefix_refines_layer1
#print axioms serv_top_sta_ok
#print axioms serv_top_opt_sta_ok
#print axioms serv_top_opt_timed_end_to_end
#print axioms serv_top_opt_prefix_refines_layer1

end Graphiti.RTLIL.ServRiscvExample
