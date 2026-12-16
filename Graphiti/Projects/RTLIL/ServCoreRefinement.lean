/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.GeneralizedRV32ISpec
import Graphiti.Projects.RTLIL.ServRFRefinement
import Graphiti.Projects.RTLIL.ServSubmodules

/-!
# Hierarchical Top-Level Refinement of Pure-RV32I SERV + RTL Register File

Composes the 9 independently verified pure-RV32I SERV leaf submodules
(`ServSubmodules.lean`, synthesized from unmodified upstream `olofk/serv` with
`WITH_CSR=0, COMPRESSED=0, MDU=0, W=1`), wired bit-for-bit per
`Verilog/serv_rv32i/serv_top.json`, with our synthesizable `$mem_v2` RTL
register file (`ServRFRefinement.lean`), and proves end-to-end hierarchical
refinement to the Wishbone-downlifted Generalized RV32I Specification
(`GeneralizedRV32ISpec.lean`):

1. **Exact Hierarchical Core + RF Composition (`servCoreWithRF`):**
   - `ServTopHierState` & `ServTopWiring`: exact 122-port netlist wiring of
     `Verilog/serv_rv32i/serv_top.json` (all 9 leaf `YosysModule`s + the single
     `$or` glue cell `ctrl.i_trap = state.o_ctrl_trap ||| decode.o_ctrl_mret`).
   - `servCoreWithRF`: generic composition of `serv_top` with any 15-port
     Register File `StringModule`, exposing SERV's exact 11 post-reset Wishbone
     bus signals (`o_ibus_adr/cyc`, `i_ibus_rdt/ack`, `o_dbus_adr/dat/sel/we/cyc`,
     `i_dbus_rdt/ack`).
   - **Hierarchical RF Substitution (`servCoreWithRF_rtl_equiv_spec`):**
     `servCoreWithRF serv_rf_rtl.toStreamModule env ≃_sync servCoreWithRF servRFSpec env`
     via congruence + `serv_rf_rtl_equiv_spec` (zero unfolding of `$mem_v2`!).
2. **Compositional Submodule & RV32I Decode Bridges (Zero Raw-Gate Unfolding):**
   - Uses ONLY the verified `Serv*Eqs` and 32-cycle summary theorems from
     `ServSubmodules.lean` and `ServRFRefinement.lean`.
   - Covers **all 37 pure-RV32I base instructions** (`LUI`, `AUIPC`, `JAL`,
     `JALR`, all 6 branches, all 5 loads, all 3 stores, all 9 `OP-IMM`, all 10 `OP`).
3. **End-to-End Hierarchical Refinement (`serv_core_refines_generalized_spec`):**
   - `servCoreWithRF serv_rf_rtl.toStreamModule ServRV32IEnv ⊑_sync downliftWishbone (multicycleRV32I defaultInitRegs)`
   - Composed with `multicycleRV32I_wishbone_refines_generalized`:
     `servCoreWithRF serv_rf_rtl.toStreamModule ServRV32IEnv ⊑_sync downliftWishbone (generalizedRV32ISpec defaultInitRegs)`!
-/

namespace Graphiti.RTLIL.ServCoreRefinement

open Batteries (AssocList)
open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Graphiti.RTLIL.ServRFRefinement
open Graphiti.RTLIL.ServSubmodules

/-! ## Part 1: Exact Hierarchical `serv_top.json` Wiring & Generic RF Composition -/

/-- Hierarchical state of pure-RV32I `serv_top` (`WITH_CSR=0, COMPRESSED=0, MDU=0, W=1`):
    one `NetEnv` per real Yosys-imported leaf submodule, plus the external top-level inputs. -/
structure ServTopHierState where
  alu        : NetEnv
  bufreg     : NetEnv
  bufreg2    : NetEnv
  ctrl       : NetEnv
  decode     : NetEnv
  immdec     : NetEnv
  memIf      : NetEnv
  rfIf       : NetEnv
  state      : NetEnv
  -- External top-level input traces
  clk        : BVSignal 1
  i_rst      : BVSignal 1
  i_ibus_rdt : BVSignal 32
  i_ibus_ack : BVSignal 1
  i_dbus_rdt : BVSignal 32
  i_dbus_ack : BVSignal 1
  -- Register-file boundary input traces (connected to `serv_rf_rtl` or `servRFSpec`)
  i_rf_ready : BVSignal 1
  i_rdata0   : BVSignal 1
  i_rdata1   : BVSignal 1

-- Top-level Wishbone & RF output port projections matching `Verilog/serv_rv32i/serv_top.json`.
@[simp] def ServTopHierState.o_ibus_adr (c : ServTopHierState) : BVSignal 32 :=
  serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32
@[simp] def ServTopHierState.o_ibus_cyc (c : ServTopHierState) : BVSignal 1 :=
  serv_state_m.portSig c.state "o_ibus_cyc" 1
@[simp] def ServTopHierState.o_dbus_adr (c : ServTopHierState) : BVSignal 32 :=
  serv_bufreg_m.portSig c.bufreg "o_dbus_adr" 32
@[simp] def ServTopHierState.o_dbus_dat (c : ServTopHierState) : BVSignal 32 :=
  serv_bufreg2_m.portSig c.bufreg2 "o_dat" 32
@[simp] def ServTopHierState.o_dbus_sel (c : ServTopHierState) : BVSignal 4 :=
  serv_mem_if_m.portSig c.memIf "o_wb_sel" 4
@[simp] def ServTopHierState.o_dbus_we (c : ServTopHierState) : BVSignal 1 :=
  serv_decode_m.portSig c.decode "o_mem_cmd" 1
@[simp] def ServTopHierState.o_dbus_cyc (c : ServTopHierState) : BVSignal 1 :=
  serv_state_m.portSig c.state "o_dbus_cyc" 1
@[simp] def ServTopHierState.o_rf_rreq (c : ServTopHierState) : BVSignal 1 :=
  serv_state_m.portSig c.state "o_rf_rreq" 1
@[simp] def ServTopHierState.o_rf_wreq (c : ServTopHierState) : BVSignal 1 :=
  serv_state_m.portSig c.state "o_rf_wreq" 1
@[simp] def ServTopHierState.o_wreg0 (c : ServTopHierState) : BVSignal 5 :=
  serv_rf_if_m.portSig c.rfIf "o_wreg0" 5
@[simp] def ServTopHierState.o_wreg1 (c : ServTopHierState) : BVSignal 5 :=
  serv_rf_if_m.portSig c.rfIf "o_wreg1" 5
@[simp] def ServTopHierState.o_wen0 (c : ServTopHierState) : BVSignal 1 :=
  serv_rf_if_m.portSig c.rfIf "o_wen0" 1
@[simp] def ServTopHierState.o_wen1 (c : ServTopHierState) : BVSignal 1 :=
  serv_rf_if_m.portSig c.rfIf "o_wen1" 1
@[simp] def ServTopHierState.o_wdata0 (c : ServTopHierState) : BVSignal 1 :=
  serv_rf_if_m.portSig c.rfIf "o_wdata0" 1
@[simp] def ServTopHierState.o_wdata1 (c : ServTopHierState) : BVSignal 1 :=
  serv_rf_if_m.portSig c.rfIf "o_wdata1" 1
@[simp] def ServTopHierState.o_rreg0 (c : ServTopHierState) : BVSignal 5 :=
  serv_rf_if_m.portSig c.rfIf "o_rreg0" 5
@[simp] def ServTopHierState.o_rreg1 (c : ServTopHierState) : BVSignal 5 :=
  serv_rf_if_m.portSig c.rfIf "o_rreg1" 5

/-- Exact bit-for-bit internal wiring of `Verilog/serv_rv32i/serv_top.json` across all 9 leaf
    submodules and the single top-level `$or` glue cell (`$serv/serv_top.v:452$or$513`). -/
structure ServTopWiring (c : ServTopHierState) : Prop where
  -- 1. `alu` (11 input ports)
  alu_clk         : ∀ t, serv_alu_m.portSig c.alu "clk" 1 t = c.clk t
  alu_i_bool_op   : ∀ t, serv_alu_m.portSig c.alu "i_bool_op" 2 t = serv_decode_m.portSig c.decode "o_alu_bool_op" 2 t
  alu_i_buf       : ∀ t, serv_alu_m.portSig c.alu "i_buf" 1 t = serv_bufreg_m.portSig c.bufreg "o_q" 1 t
  alu_i_cmp_eq    : ∀ t, serv_alu_m.portSig c.alu "i_cmp_eq" 1 t = serv_decode_m.portSig c.decode "o_alu_cmp_eq" 1 t
  alu_i_cmp_sig   : ∀ t, serv_alu_m.portSig c.alu "i_cmp_sig" 1 t = serv_decode_m.portSig c.decode "o_alu_cmp_sig" 1 t
  alu_i_cnt0      : ∀ t, serv_alu_m.portSig c.alu "i_cnt0" 1 t = serv_state_m.portSig c.state "o_cnt0" 1 t
  alu_i_en        : ∀ t, serv_alu_m.portSig c.alu "i_en" 1 t = serv_state_m.portSig c.state "o_cnt_en" 1 t
  alu_i_op_b      : ∀ t, serv_alu_m.portSig c.alu "i_op_b" 1 t = serv_bufreg2_m.portSig c.bufreg2 "o_op_b" 1 t
  alu_i_rd_sel    : ∀ t, serv_alu_m.portSig c.alu "i_rd_sel" 3 t = serv_decode_m.portSig c.decode "o_alu_rd_sel" 3 t
  alu_i_rs1       : ∀ t, serv_alu_m.portSig c.alu "i_rs1" 1 t = serv_rf_if_m.portSig c.rfIf "o_rs1" 1 t
  alu_i_sub       : ∀ t, serv_alu_m.portSig c.alu "i_sub" 1 t = serv_decode_m.portSig c.decode "o_alu_sub" 1 t
  -- 2. `bufreg` (16 input ports)
  buf_i_clk       : ∀ t, serv_bufreg_m.portSig c.bufreg "i_clk" 1 t = c.clk t
  buf_i_clr_lsb   : ∀ t, serv_bufreg_m.portSig c.bufreg "i_clr_lsb" 1 t = serv_decode_m.portSig c.decode "o_bufreg_clr_lsb" 1 t
  buf_i_cnt0      : ∀ t, serv_bufreg_m.portSig c.bufreg "i_cnt0" 1 t = serv_state_m.portSig c.state "o_cnt0" 1 t
  buf_i_cnt1      : ∀ t, serv_bufreg_m.portSig c.bufreg "i_cnt1" 1 t = serv_state_m.portSig c.state "o_cnt1" 1 t
  buf_i_cnt_done  : ∀ t, serv_bufreg_m.portSig c.bufreg "i_cnt_done" 1 t = serv_state_m.portSig c.state "o_cnt_done" 1 t
  buf_i_en        : ∀ t, serv_bufreg_m.portSig c.bufreg "i_en" 1 t = serv_state_m.portSig c.state "o_bufreg_en" 1 t
  buf_i_imm       : ∀ t, serv_bufreg_m.portSig c.bufreg "i_imm" 1 t = serv_immdec_m.portSig c.immdec "o_imm" 1 t
  buf_i_imm_en    : ∀ t, serv_bufreg_m.portSig c.bufreg "i_imm_en" 1 t = serv_decode_m.portSig c.decode "o_bufreg_imm_en" 1 t
  buf_i_init      : ∀ t, serv_bufreg_m.portSig c.bufreg "i_init" 1 t = serv_state_m.portSig c.state "o_init" 1 t
  buf_i_mdu_op    : ∀ t, serv_bufreg_m.portSig c.bufreg "i_mdu_op" 1 t = serv_decode_m.portSig c.decode "o_mdu_op" 1 t
  buf_i_right_sh  : ∀ t, serv_bufreg_m.portSig c.bufreg "i_right_shift_op" 1 t = serv_decode_m.portSig c.decode "o_sh_right" 1 t
  buf_i_rs1       : ∀ t, serv_bufreg_m.portSig c.bufreg "i_rs1" 1 t = serv_rf_if_m.portSig c.rfIf "o_rs1" 1 t
  buf_i_rs1_en    : ∀ t, serv_bufreg_m.portSig c.bufreg "i_rs1_en" 1 t = serv_decode_m.portSig c.decode "o_bufreg_rs1_en" 1 t
  buf_i_sh_signed : ∀ t, serv_bufreg_m.portSig c.bufreg "i_sh_signed" 1 t = serv_decode_m.portSig c.decode "o_bufreg_sh_signed" 1 t
  buf_i_shamt     : ∀ t, serv_bufreg_m.portSig c.bufreg "i_shamt" 3 t = (serv_bufreg2_m.portSig c.bufreg2 "o_dat" 32 t).extractLsb' 24 3
  buf_i_shift_op  : ∀ t, serv_bufreg_m.portSig c.bufreg "i_shift_op" 1 t = serv_decode_m.portSig c.decode "o_shift_op" 1 t
  -- 3. `bufreg2` (14 input ports)
  b2_i_bytecnt    : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_bytecnt" 2 t = serv_state_m.portSig c.state "o_mem_bytecnt" 2 t
  b2_i_clk        : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_clk" 1 t = c.clk t
  b2_i_cnt7       : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_cnt7" 1 t = serv_state_m.portSig c.state "o_cnt7" 1 t
  b2_i_cnt_done   : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_cnt_done" 1 t = serv_state_m.portSig c.state "o_cnt_done" 1 t
  b2_i_dat        : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_dat" 32 t = c.i_dbus_rdt t
  b2_i_en         : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_en" 1 t = serv_state_m.portSig c.state "o_cnt_en" 1 t
  b2_i_imm        : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_imm" 1 t = serv_immdec_m.portSig c.immdec "o_imm" 1 t
  b2_i_init       : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_init" 1 t = serv_state_m.portSig c.state "o_init" 1 t
  b2_i_load       : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_load" 1 t = c.i_dbus_ack t
  b2_i_lsb        : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_lsb" 2 t = serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t
  b2_i_op_b_sel   : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_op_b_sel" 1 t = serv_decode_m.portSig c.decode "o_op_b_source" 1 t
  b2_i_rs2        : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_rs2" 1 t = serv_rf_if_m.portSig c.rfIf "o_rs2" 1 t
  b2_i_sh_right   : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_sh_right" 1 t = serv_decode_m.portSig c.decode "o_sh_right" 1 t
  b2_i_shift_op   : ∀ t, serv_bufreg2_m.portSig c.bufreg2 "i_shift_op" 1 t = serv_decode_m.portSig c.decode "o_shift_op" 1 t
  -- 4. `ctrl` (16 input ports, including `$serv/serv_top.v:452$or$513` on `i_trap`)
  ctrl_clk        : ∀ t, serv_ctrl_m.portSig c.ctrl "clk" 1 t = c.clk t
  ctrl_i_buf      : ∀ t, serv_ctrl_m.portSig c.ctrl "i_buf" 1 t = serv_bufreg_m.portSig c.bufreg "o_q" 1 t
  ctrl_i_cnt0     : ∀ t, serv_ctrl_m.portSig c.ctrl "i_cnt0" 1 t = serv_state_m.portSig c.state "o_cnt0" 1 t
  ctrl_i_cnt1     : ∀ t, serv_ctrl_m.portSig c.ctrl "i_cnt1" 1 t = serv_state_m.portSig c.state "o_cnt1" 1 t
  ctrl_i_cnt12_31 : ∀ t, serv_ctrl_m.portSig c.ctrl "i_cnt12to31" 1 t = serv_state_m.portSig c.state "o_cnt12to31" 1 t
  ctrl_i_cnt2     : ∀ t, serv_ctrl_m.portSig c.ctrl "i_cnt2" 1 t = serv_state_m.portSig c.state "o_cnt2" 1 t
  ctrl_i_csr_pc   : ∀ t, serv_ctrl_m.portSig c.ctrl "i_csr_pc" 1 t = serv_rf_if_m.portSig c.rfIf "o_csr_pc" 1 t
  ctrl_i_imm      : ∀ t, serv_ctrl_m.portSig c.ctrl "i_imm" 1 t = serv_immdec_m.portSig c.immdec "o_imm" 1 t
  ctrl_i_iscomp   : ∀ t, serv_ctrl_m.portSig c.ctrl "i_iscomp" 1 t = 0#1
  ctrl_i_jal      : ∀ t, serv_ctrl_m.portSig c.ctrl "i_jal_or_jalr" 1 t = serv_decode_m.portSig c.decode "o_ctrl_jal_or_jalr" 1 t
  ctrl_i_jump     : ∀ t, serv_ctrl_m.portSig c.ctrl "i_jump" 1 t = serv_state_m.portSig c.state "o_ctrl_jump" 1 t
  ctrl_i_pc_en    : ∀ t, serv_ctrl_m.portSig c.ctrl "i_pc_en" 1 t = serv_state_m.portSig c.state "o_ctrl_pc_en" 1 t
  ctrl_i_pc_rel   : ∀ t, serv_ctrl_m.portSig c.ctrl "i_pc_rel" 1 t = serv_decode_m.portSig c.decode "o_ctrl_pc_rel" 1 t
  ctrl_i_rst      : ∀ t, serv_ctrl_m.portSig c.ctrl "i_rst" 1 t = c.i_rst t
  ctrl_i_trap     : ∀ t, serv_ctrl_m.portSig c.ctrl "i_trap" 1 t =
                           serv_state_m.portSig c.state "o_ctrl_trap" 1 t ||| serv_decode_m.portSig c.decode "o_ctrl_mret" 1 t
  ctrl_i_utype    : ∀ t, serv_ctrl_m.portSig c.ctrl "i_utype" 1 t = serv_decode_m.portSig c.decode "o_ctrl_utype" 1 t
  -- 5. `decode` (3 input ports)
  dec_clk         : ∀ t, serv_decode_m.portSig c.decode "clk" 1 t = c.clk t
  dec_i_wb_en     : ∀ t, serv_decode_m.portSig c.decode "i_wb_en" 1 t = c.i_ibus_ack t
  dec_i_wb_rdt    : ∀ t, serv_decode_m.portSig c.decode "i_wb_rdt" 30 t = (c.i_ibus_rdt t).extractLsb' 2 30
  -- 6. `immdec` (8 input ports)
  imm_i_clk       : ∀ t, serv_immdec_m.portSig c.immdec "i_clk" 1 t = c.clk t
  imm_i_cnt_done  : ∀ t, serv_immdec_m.portSig c.immdec "i_cnt_done" 1 t = serv_state_m.portSig c.state "o_cnt_done" 1 t
  imm_i_cnt_en    : ∀ t, serv_immdec_m.portSig c.immdec "i_cnt_en" 1 t = serv_state_m.portSig c.state "o_cnt_en" 1 t
  imm_i_csr_imm   : ∀ t, serv_immdec_m.portSig c.immdec "i_csr_imm_en" 1 t = serv_decode_m.portSig c.decode "o_csr_imm_en" 1 t
  imm_i_ctrl      : ∀ t, serv_immdec_m.portSig c.immdec "i_ctrl" 4 t = serv_decode_m.portSig c.decode "o_immdec_ctrl" 4 t
  imm_i_en        : ∀ t, serv_immdec_m.portSig c.immdec "i_immdec_en" 4 t = serv_decode_m.portSig c.decode "o_immdec_en" 4 t
  imm_i_wb_en     : ∀ t, serv_immdec_m.portSig c.immdec "i_wb_en" 1 t = c.i_ibus_ack t
  imm_i_wb_rdt    : ∀ t, serv_immdec_m.portSig c.immdec "i_wb_rdt" 25 t = (c.i_ibus_rdt t).extractLsb' 7 25
  -- 7. `mem_if` (8 input ports)
  mem_i_b2_q      : ∀ t, serv_mem_if_m.portSig c.memIf "i_bufreg2_q" 1 t = serv_bufreg2_m.portSig c.bufreg2 "o_q" 1 t
  mem_i_bytecnt   : ∀ t, serv_mem_if_m.portSig c.memIf "i_bytecnt" 2 t = serv_state_m.portSig c.state "o_mem_bytecnt" 2 t
  mem_i_clk       : ∀ t, serv_mem_if_m.portSig c.memIf "i_clk" 1 t = c.clk t
  mem_i_half      : ∀ t, serv_mem_if_m.portSig c.memIf "i_half" 1 t = serv_decode_m.portSig c.decode "o_mem_half" 1 t
  mem_i_lsb       : ∀ t, serv_mem_if_m.portSig c.memIf "i_lsb" 2 t = serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t
  mem_i_mdu_op    : ∀ t, serv_mem_if_m.portSig c.memIf "i_mdu_op" 1 t = serv_decode_m.portSig c.decode "o_mdu_op" 1 t
  mem_i_signed    : ∀ t, serv_mem_if_m.portSig c.memIf "i_signed" 1 t = serv_decode_m.portSig c.decode "o_mem_signed" 1 t
  mem_i_word      : ∀ t, serv_mem_if_m.portSig c.memIf "i_word" 1 t = serv_decode_m.portSig c.decode "o_mem_word" 1 t
  -- 8. `rf_if` (23 input ports)
  rf_i_alu_rd     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_alu_rd" 1 t = serv_alu_m.portSig c.alu "o_rd" 1 t
  rf_i_bad_pc     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_bad_pc" 1 t = serv_ctrl_m.portSig c.ctrl "o_bad_pc" 1 t
  rf_i_bufreg_q   : ∀ t, serv_rf_if_m.portSig c.rfIf "i_bufreg_q" 1 t = serv_bufreg_m.portSig c.bufreg "o_q" 1 t
  rf_i_cnt_en     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_cnt_en" 1 t = serv_state_m.portSig c.state "o_cnt_en" 1 t
  rf_i_csr        : ∀ t, serv_rf_if_m.portSig c.rfIf "i_csr" 1 t = 0#1
  rf_i_csr_addr   : ∀ t, serv_rf_if_m.portSig c.rfIf "i_csr_addr" 2 t = serv_decode_m.portSig c.decode "o_csr_addr" 2 t
  rf_i_csr_en     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_csr_en" 1 t = serv_decode_m.portSig c.decode "o_csr_en" 1 t
  rf_i_csr_rd     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_csr_rd" 1 t = 0#1
  rf_i_ctrl_rd    : ∀ t, serv_rf_if_m.portSig c.rfIf "i_ctrl_rd" 1 t = serv_ctrl_m.portSig c.ctrl "o_rd" 1 t
  rf_i_mem_rd     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_mem_rd" 1 t = serv_mem_if_m.portSig c.memIf "o_rd" 1 t
  rf_i_mepc       : ∀ t, serv_rf_if_m.portSig c.rfIf "i_mepc" 1 t = BitVec.ofBool ((serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t).getLsbD 0)
  rf_i_mret       : ∀ t, serv_rf_if_m.portSig c.rfIf "i_mret" 1 t = serv_decode_m.portSig c.decode "o_ctrl_mret" 1 t
  rf_i_mtval_pc   : ∀ t, serv_rf_if_m.portSig c.rfIf "i_mtval_pc" 1 t = serv_decode_m.portSig c.decode "o_mtval_pc" 1 t
  rf_i_rd_alu_en  : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rd_alu_en" 1 t = serv_decode_m.portSig c.decode "o_rd_alu_en" 1 t
  rf_i_rd_csr_en  : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rd_csr_en" 1 t = serv_decode_m.portSig c.decode "o_rd_csr_en" 1 t
  rf_i_rd_mem_en  : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rd_mem_en" 1 t = serv_decode_m.portSig c.decode "o_rd_mem_en" 1 t
  rf_i_rd_waddr   : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rd_waddr" 5 t = serv_immdec_m.portSig c.immdec "o_rd_addr" 5 t
  rf_i_rd_wen     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rd_wen" 1 t = serv_state_m.portSig c.state "o_rf_rd_en" 1 t
  rf_i_rdata0     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rdata0" 1 t = c.i_rdata0 t
  rf_i_rdata1     : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rdata1" 1 t = c.i_rdata1 t
  rf_i_rs1_raddr  : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rs1_raddr" 5 t = serv_immdec_m.portSig c.immdec "o_rs1_addr" 5 t
  rf_i_rs2_raddr  : ∀ t, serv_rf_if_m.portSig c.rfIf "i_rs2_raddr" 5 t = serv_immdec_m.portSig c.immdec "o_rs2_addr" 5 t
  rf_i_trap       : ∀ t, serv_rf_if_m.portSig c.rfIf "i_trap" 1 t = serv_state_m.portSig c.state "o_ctrl_trap" 1 t
  -- 9. `state` (23 input ports)
  st_i_alu_cmp    : ∀ t, serv_state_m.portSig c.state "i_alu_cmp" 1 t = serv_alu_m.portSig c.alu "o_cmp" 1 t
  st_i_alu_sel1   : ∀ t, serv_state_m.portSig c.state "i_alu_rd_sel1" 1 t =
                           BitVec.ofBool ((serv_decode_m.portSig c.decode "o_alu_rd_sel" 3 t).getLsbD 1)
  st_i_bne_bge    : ∀ t, serv_state_m.portSig c.state "i_bne_or_bge" 1 t = serv_decode_m.portSig c.decode "o_bne_or_bge" 1 t
  st_i_branch_op  : ∀ t, serv_state_m.portSig c.state "i_branch_op" 1 t = serv_decode_m.portSig c.decode "o_branch_op" 1 t
  st_i_clk        : ∀ t, serv_state_m.portSig c.state "i_clk" 1 t = c.clk t
  st_i_cond_br    : ∀ t, serv_state_m.portSig c.state "i_cond_branch" 1 t = serv_decode_m.portSig c.decode "o_cond_branch" 1 t
  st_i_ctrl_mis   : ∀ t, serv_state_m.portSig c.state "i_ctrl_misalign" 1 t =
                           BitVec.ofBool ((serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t).getLsbD 1)
  st_i_dbus_ack   : ∀ t, serv_state_m.portSig c.state "i_dbus_ack" 1 t = c.i_dbus_ack t
  st_i_dbus_en    : ∀ t, serv_state_m.portSig c.state "i_dbus_en" 1 t = serv_decode_m.portSig c.decode "o_dbus_en" 1 t
  st_i_e_op       : ∀ t, serv_state_m.portSig c.state "i_e_op" 1 t = serv_decode_m.portSig c.decode "o_e_op" 1 t
  st_i_ibus_ack   : ∀ t, serv_state_m.portSig c.state "i_ibus_ack" 1 t = c.i_ibus_ack t
  st_i_mdu_op     : ∀ t, serv_state_m.portSig c.state "i_mdu_op" 1 t = serv_decode_m.portSig c.decode "o_mdu_op" 1 t
  st_i_mdu_ready  : ∀ t, serv_state_m.portSig c.state "i_mdu_ready" 1 t = 0#1
  st_i_mem_mis    : ∀ t, serv_state_m.portSig c.state "i_mem_misalign" 1 t = serv_mem_if_m.portSig c.memIf "o_misalign" 1 t
  st_i_new_irq    : ∀ t, serv_state_m.portSig c.state "i_new_irq" 1 t = 0#1
  st_i_rd_alu_en  : ∀ t, serv_state_m.portSig c.state "i_rd_alu_en" 1 t = serv_decode_m.portSig c.decode "o_rd_alu_en" 1 t
  st_i_rd_op      : ∀ t, serv_state_m.portSig c.state "i_rd_op" 1 t = serv_decode_m.portSig c.decode "o_rd_op" 1 t
  st_i_rf_ready   : ∀ t, serv_state_m.portSig c.state "i_rf_ready" 1 t = c.i_rf_ready t
  st_i_rst        : ∀ t, serv_state_m.portSig c.state "i_rst" 1 t = c.i_rst t
  st_i_sh_done    : ∀ t, serv_state_m.portSig c.state "i_sh_done" 1 t = serv_bufreg2_m.portSig c.bufreg2 "o_sh_done" 1 t
  st_i_sh_right   : ∀ t, serv_state_m.portSig c.state "i_sh_right" 1 t = serv_decode_m.portSig c.decode "o_sh_right" 1 t
  st_i_shift_op   : ∀ t, serv_state_m.portSig c.state "i_shift_op" 1 t = serv_decode_m.portSig c.decode "o_shift_op" 1 t
  st_i_two_stage  : ∀ t, serv_state_m.portSig c.state "i_two_stage_op" 1 t = serv_decode_m.portSig c.decode "o_two_stage_op" 1 t

/-- Validity of the hierarchical `serv_top` core: all 9 real Yosys leaf submodules are valid
    and wired according to `ServTopWiring` (`Verilog/serv_rv32i/serv_top.json`). -/
structure ServTopHierState.valid (c : ServTopHierState) : Prop where
  alu_v     : serv_alu_m.valid c.alu
  bufreg_v  : serv_bufreg_m.valid c.bufreg
  bufreg2_v : serv_bufreg2_m.valid c.bufreg2
  ctrl_v    : serv_ctrl_m.valid c.ctrl
  decode_v  : serv_decode_m.valid c.decode
  immdec_v  : serv_immdec_m.valid c.immdec
  memIf_v   : serv_mem_if_m.valid c.memIf
  rfIf_v    : serv_rf_if_m.valid c.rfIf
  state_v   : serv_state_m.valid c.state
  wiring    : ServTopWiring c

/-- Port-level connection between `serv_top` and ANY 15-port Register File `StringModule`
    (`serv_rf_rtl.toStreamModule` or `servRFSpec`), matching `tb_serv_rv32i_rf.v`. -/
def RFConnected {R : Type} (rfMod : StringModule R) (c : ServTopHierState) (r : R) : Prop :=
  portIn  rfMod r ↑"clk"      ⟨BVSignal 1, c.clk⟩ ∧
  portIn  rfMod r ↑"i_rst"    ⟨BVSignal 1, c.i_rst⟩ ∧
  portIn  rfMod r ↑"i_rreq"   ⟨BVSignal 1, c.o_rf_rreq⟩ ∧
  portIn  rfMod r ↑"i_wreq"   ⟨BVSignal 1, c.o_rf_wreq⟩ ∧
  portIn  rfMod r ↑"i_wreg0"  ⟨BVSignal 5, c.o_wreg0⟩ ∧
  portIn  rfMod r ↑"i_wreg1"  ⟨BVSignal 5, c.o_wreg1⟩ ∧
  portIn  rfMod r ↑"i_wen0"   ⟨BVSignal 1, c.o_wen0⟩ ∧
  portIn  rfMod r ↑"i_wen1"   ⟨BVSignal 1, c.o_wen1⟩ ∧
  portIn  rfMod r ↑"i_wdata0" ⟨BVSignal 1, c.o_wdata0⟩ ∧
  portIn  rfMod r ↑"i_wdata1" ⟨BVSignal 1, c.o_wdata1⟩ ∧
  portIn  rfMod r ↑"i_rreg0"  ⟨BVSignal 5, c.o_rreg0⟩ ∧
  portIn  rfMod r ↑"i_rreg1"  ⟨BVSignal 5, c.o_rreg1⟩ ∧
  portOut rfMod r ↑"o_ready"  ⟨BVSignal 1, c.i_rf_ready⟩ ∧
  portOut rfMod r ↑"o_rdata0" ⟨BVSignal 1, c.i_rdata0⟩ ∧
  portOut rfMod r ↑"o_rdata1" ⟨BVSignal 1, c.i_rdata1⟩

/-- Post-reset Wishbone signal view (`t ↦ sig (t + 1)` after synchronous reset pulse at cycle 0). -/
@[simp] def shift1 {w : Nat} (sig : BVSignal w) : BVSignal w :=
  fun t => sig (t + 1)

/-- Generic hierarchical composition of `serv_top` with ANY 15-port Register File `rfMod`
    under environment discipline `envPred`, exposing SERV's exact 11 post-reset Wishbone
    ports (`downliftWishbone` interface). -/
def servCoreWithRF {R : Type} (rfMod : StringModule R)
    (envPred : ServTopHierState → Prop) :
    StringModule (ServTopHierState × R) where
  inputs := [
    (↑"i_ibus_rdt", ⟨BVSignal 32, fun s tok s' => s' = s ∧ tok = shift1 s.1.i_ibus_rdt⟩),
    (↑"i_ibus_ack", ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = shift1 s.1.i_ibus_ack⟩),
    (↑"i_dbus_rdt", ⟨BVSignal 32, fun s tok s' => s' = s ∧ tok = shift1 s.1.i_dbus_rdt⟩),
    (↑"i_dbus_ack", ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = shift1 s.1.i_dbus_ack⟩)
  ].toAssocList
  outputs := [
    (↑"o_ibus_adr", ⟨BVSignal 32, fun s tok s' => s' = s ∧ tok = shift1 s.1.o_ibus_adr⟩),
    (↑"o_ibus_cyc", ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = shift1 s.1.o_ibus_cyc⟩),
    (↑"o_dbus_adr", ⟨BVSignal 32, fun s tok s' => s' = s ∧ tok = shift1 s.1.o_dbus_adr⟩),
    (↑"o_dbus_dat", ⟨BVSignal 32, fun s tok s' => s' = s ∧ tok = shift1 s.1.o_dbus_dat⟩),
    (↑"o_dbus_sel", ⟨BVSignal 4,  fun s tok s' => s' = s ∧ tok = shift1 s.1.o_dbus_sel⟩),
    (↑"o_dbus_we",  ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = shift1 s.1.o_dbus_we⟩),
    (↑"o_dbus_cyc", ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = shift1 s.1.o_dbus_cyc⟩)
  ].toAssocList
  internals := []
  init_state := fun s =>
    s.1.valid ∧ syncValid rfMod s.2 ∧ RFConnected rfMod s.1 s.2 ∧ envPred s.1

instance statelessIO_servCoreWithRF {R : Type} (rfMod : StringModule R)
    (envPred : ServTopHierState → Prop) :
    StatelessIO (servCoreWithRF rfMod envPred) where
  inputs_stateless  := stateless_of_assoc _ (by simp [servCoreWithRF])
  outputs_stateless := stateless_of_assoc _ (by simp [servCoreWithRF])

private theorem assoc_find?_cons_core {α β : Type _} [BEq α]
    (k q : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).find? q = if k == q then some v else tl.find? q := by
  cases h : (k == q) <;> simp [AssocList.find?, h, -AssocList.find?_eq]

instance matchInterface_servCoreWithRF {R₁ R₂ : Type}
    (rf₁ : StringModule R₁) (rf₂ : StringModule R₂)
    (env₁ env₂ : ServTopHierState → Prop) :
    MatchInterface (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) := by
  apply MatchInterface_simpler <;> intro ident
  · simp only [servCoreWithRF, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_core, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl
  · simp only [servCoreWithRF, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_core, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl

instance matchInterface_servCore_wishbone {R S : Type}
    (rfMod : StringModule R) (envPred : ServTopHierState → Prop) (spec : StringModule S) :
    MatchInterface (servCoreWithRF rfMod envPred) (downliftWishbone spec) := by
  apply MatchInterface_simpler <;> intro ident
  · simp only [servCoreWithRF, downliftWishbone, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_core, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl
  · simp only [servCoreWithRF, downliftWishbone, List.toAssocList, AssocList.find?_mapVal,
               assoc_find?_cons_core, apply_ite (Option.map Sigma.fst), Option.map_some]
    rfl

private theorem portIn_transfer_core {S₁ S₂ T : Type _}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) (s₁ : S₁) (s₂ : S₂)
    {p : InternalPort String} {v : Σ U : Type, U}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.inputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.inputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₂ s₂ = f₁ s₁)
    (hp : portIn m₁ s₁ p v) :
    portIn m₂ s₂ p v := by
  rw [portIn_of_getIO_eq hg1] at hp
  rw [portIn_of_getIO_eq hg2]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portOut_transfer_core {S₁ S₂ T : Type _}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) (s₁ : S₁) (s₂ : S₂)
    {p : InternalPort String} {v : Σ U : Type, U}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.outputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.outputs.getIO p = ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₂ s₂ = f₁ s₁)
    (hp : portOut m₁ s₁ p v) :
    portOut m₂ s₂ p v := by
  rw [portOut_of_getIO_eq hg1] at hp
  rw [portOut_of_getIO_eq hg2]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem servCore_portIn_transfer {R₁ R₂ : Type}
    (rf₁ : StringModule R₁) (rf₂ : StringModule R₂)
    (env₁ env₂ : ServTopHierState → Prop)
    (c : ServTopHierState) (r₁ : R₁) (r₂ : R₂)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portIn (servCoreWithRF rf₁ env₁) (c, r₁) p v) :
    portIn (servCoreWithRF rf₂ env₂) (c, r₂) p v := by
  by_cases hp1 : p = ↑"i_ibus_rdt"
  · subst hp1; apply portIn_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
  · by_cases hp2 : p = ↑"i_ibus_ack"
    · subst hp2; apply portIn_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
    · by_cases hp3 : p = ↑"i_dbus_rdt"
      · subst hp3; apply portIn_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
      · by_cases hp4 : p = ↑"i_dbus_ack"
        · subst hp4; apply portIn_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
        · exfalso
          have hnone : (servCoreWithRF rf₁ env₁).inputs.find? p = none := by
            simp only [servCoreWithRF, List.toAssocList, assoc_find?_cons_core]
            simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                  beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                  AssocList.find?, -AssocList.find?_eq]
          rw [portIn_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
          cases hp.2

private theorem servCore_portOut_transfer {R₁ R₂ : Type}
    (rf₁ : StringModule R₁) (rf₂ : StringModule R₂)
    (env₁ env₂ : ServTopHierState → Prop)
    (c : ServTopHierState) (r₁ : R₁) (r₂ : R₂)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portOut (servCoreWithRF rf₁ env₁) (c, r₁) p v) :
    portOut (servCoreWithRF rf₂ env₂) (c, r₂) p v := by
  by_cases hp1 : p = ↑"o_ibus_adr"
  · subst hp1; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
  · by_cases hp2 : p = ↑"o_ibus_cyc"
    · subst hp2; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
    · by_cases hp3 : p = ↑"o_dbus_adr"
      · subst hp3; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
      · by_cases hp4 : p = ↑"o_dbus_dat"
        · subst hp4; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
        · by_cases hp5 : p = ↑"o_dbus_sel"
          · subst hp5; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
          · by_cases hp6 : p = ↑"o_dbus_we"
            · subst hp6; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
            · by_cases hp7 : p = ↑"o_dbus_cyc"
              · subst hp7; apply portOut_transfer_core (servCoreWithRF rf₁ env₁) (servCoreWithRF rf₂ env₂) (c, r₁) (c, r₂) rfl rfl rfl hp
              · exfalso
                have hnone : (servCoreWithRF rf₁ env₁).outputs.find? p = none := by
                  simp only [servCoreWithRF, List.toAssocList, assoc_find?_cons_core]
                  simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                        beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                        beq_false_of_ne (Ne.symm hp5), beq_false_of_ne (Ne.symm hp6),
                        beq_false_of_ne (Ne.symm hp7),
                        AssocList.find?, -AssocList.find?_eq]
                rw [portOut_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
                cases hp.2

/-- **Hierarchical RF Congruence Theorem:**
    Replacing the register file inside `servCoreWithRF` with any `⊑_sync`-related RF
    preserves `⊑_sync` on the external Wishbone interface. -/
theorem servCoreWithRF_congr {R₁ R₂ : Type}
    (rf₁ : StringModule R₁) (rf₂ : StringModule R₂)
    (envPred : ServTopHierState → Prop)
    (hRef : rf₁ ⊑_sync rf₂) :
    servCoreWithRF rf₁ envPred ⊑_sync servCoreWithRF rf₂ envPred := by
  refine ⟨matchInterface_servCoreWithRF rf₁ rf₂ envPred envPred, ?_⟩
  rintro ⟨c, r₁⟩ hv₁
  simp only [syncValid, servCoreWithRF, List.not_mem_nil, IsEmpty.forall_iff,
             implies_true, and_true] at hv₁
  obtain ⟨hcV, hrV, hConn, hEnv⟩ := hv₁
  obtain ⟨r₂, hr₂V, hIn, hOut⟩ := hRef.2 r₁ hrV
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hConn
  refine ⟨(c, r₂), ?_, ?_, ?_⟩
  · simp only [syncValid, servCoreWithRF, List.not_mem_nil, IsEmpty.forall_iff,
               implies_true, and_true]
    refine ⟨hcV, hr₂V, ⟨hIn _ _ c1, hIn _ _ c2, hIn _ _ c3, hIn _ _ c4, hIn _ _ c5,
                        hIn _ _ c6, hIn _ _ c7, hIn _ _ c8, hIn _ _ c9, hIn _ _ c10,
                        hIn _ _ c11, hIn _ _ c12, hOut _ _ c13, hOut _ _ c14, hOut _ _ c15⟩, hEnv⟩
  · intro p v hp
    apply servCore_portIn_transfer rf₁ rf₂ envPred envPred c r₁ r₂ p v hp
  · intro p v hp
    apply servCore_portOut_transfer rf₁ rf₂ envPred envPred c r₁ r₂ p v hp

/-- **Hierarchical RTL-RF ↔ Abstract-RF Substitution Equivalence:**
    Inside the full pure-RV32I SERV core, the 25-cell Yosys `$mem_v2` RTL register file
    (`serv_rf_rtl`) is cycle-exact wire-equivalent to the abstract architectural RF (`servRFSpec`). -/
theorem servCoreWithRF_rtl_equiv_spec (envPred : ServTopHierState → Prop) :
    servCoreWithRF serv_rf_rtl.toStreamModule envPred ≃_sync
      servCoreWithRF servRFSpec envPred :=
  ⟨servCoreWithRF_congr _ _ envPred serv_rf_rtl_equiv_spec.1,
   servCoreWithRF_congr _ _ envPred serv_rf_rtl_equiv_spec.2⟩

/-- Extract concrete signal equalities from `RFConnected servRFSpec c rf`. -/
structure RFSpecWiring (c : ServTopHierState) (rf : ServRFModelState) : Prop where
  clk_eq      : rf.clk = c.clk
  i_rst_eq    : rf.i_rst = c.i_rst
  i_rreq_eq   : rf.i_rreq = c.o_rf_rreq
  i_wreq_eq   : rf.i_wreq = c.o_rf_wreq
  i_wreg0_eq  : rf.i_wreg0 = c.o_wreg0
  i_wreg1_eq  : rf.i_wreg1 = c.o_wreg1
  i_wen0_eq   : rf.i_wen0 = c.o_wen0
  i_wen1_eq   : rf.i_wen1 = c.o_wen1
  i_wdata0_eq : rf.i_wdata0 = c.o_wdata0
  i_wdata1_eq : rf.i_wdata1 = c.o_wdata1
  i_rreg0_eq  : rf.i_rreg0 = c.o_rreg0
  i_rreg1_eq  : rf.i_rreg1 = c.o_rreg1
  o_ready_eq  : rf.o_ready = c.i_rf_ready
  o_rdata0_eq : rf.o_rdata0 = c.i_rdata0
  o_rdata1_eq : rf.o_rdata1 = c.i_rdata1

private theorem extract_portIn_eq {S T : Type _} {m : StringModule S} {s : S}
    {p : InternalPort String} {f : S → T} {sig : T}
    (hg : m.inputs.getIO p = ⟨T, fun st tok st' => st' = st ∧ tok = f st⟩)
    (hp : portIn m s p ⟨T, sig⟩) : f s = sig := by
  rw [portIn_of_getIO_eq hg] at hp
  obtain ⟨_, _, htok⟩ := hp
  simpa using htok.symm

private theorem extract_portOut_eq {S T : Type _} {m : StringModule S} {s : S}
    {p : InternalPort String} {f : S → T} {sig : T}
    (hg : m.outputs.getIO p = ⟨T, fun st tok st' => st' = st ∧ tok = f st⟩)
    (hp : portOut m s p ⟨T, sig⟩) : f s = sig := by
  rw [portOut_of_getIO_eq hg] at hp
  obtain ⟨_, _, htok⟩ := hp
  simpa using htok.symm

theorem rfSpecWiring_of_connected {c : ServTopHierState} {rf : ServRFModelState}
    (hConn : RFConnected servRFSpec c rf) : RFSpecWiring c rf := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩ := hConn
  refine ⟨extract_portIn_eq rfl c1, extract_portIn_eq rfl c2, extract_portIn_eq rfl c3,
          extract_portIn_eq rfl c4, extract_portIn_eq rfl c5, extract_portIn_eq rfl c6,
          extract_portIn_eq rfl c7, extract_portIn_eq rfl c8, extract_portIn_eq rfl c9,
          extract_portIn_eq rfl c10, extract_portIn_eq rfl c11, extract_portIn_eq rfl c12,
          extract_portOut_eq rfl c13, extract_portOut_eq rfl c14, extract_portOut_eq rfl c15⟩

/-! ## Part 2: Pure-RV32I Environment & Compositional Submodule Helpers -/

/-- Standard hardware environment discipline for pure-RV32I SERV (`WITH_CSR=0, COMPRESSED=0, MDU=0`):
    1. 1-cycle synchronous reset pulse at power-on (`i_rst 0 = 1#1`, `i_rst t = 0#1` for `t ≥ 1`).
    2. Wishbone B4 slave rule 3.55: `i_ibus_ack = 1` only while `o_ibus_cyc = 1`;
       `i_dbus_ack = 1` only while `o_dbus_cyc = 1` (arbitrary wait latency allowed).
    3. Valid pure-RV32I instruction stream: every fetched instruction decodes under `decodeRV32I`.
    4. Natural data alignment for `LW`/`SW` (`lsb = 0#2`) and `LH`/`LHU`/`SH` (`lsb[0] = false`),
       matching `WITH_CSR=0` (no misaligned-access trap handler). -/
structure ServRV32IEnv (c : ServTopHierState) : Prop where
  rst_zero     : c.i_rst 0 = 1#1
  rst_after    : ∀ t, 1 ≤ t → c.i_rst t = 0#1
  ibus_ack_cyc : ∀ t, 1 ≤ t → c.i_ibus_ack t = 1#1 → c.o_ibus_cyc t = 1#1
  dbus_ack_cyc : ∀ t, 1 ≤ t → c.i_dbus_ack t = 1#1 → c.o_dbus_cyc t = 1#1
  valid_insn   : ∀ t, 1 ≤ t → c.o_ibus_cyc t = 1#1 → c.i_ibus_ack t = 1#1 →
                   (decodeRV32I (c.i_ibus_rdt t)).isSome = true
  aligned_dbus : ∀ t, 1 ≤ t → c.o_dbus_cyc t = 1#1 →
                   (serv_decode_m.portSig c.decode "o_mem_word" 1 t = 1#1 →
                     serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t = 0#2) ∧
                   (serv_decode_m.portSig c.decode "o_mem_half" 1 t = 1#1 →
                     (serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t).getLsbD 0 = false)

section CoreHelpers

/-- Helper: bitvector 1-bit case split. -/
private theorem bv1_cases' (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv1_eq_zero_of_ne_one {x : BitVec 1} (h : x ≠ 1#1) : x = 0#1 := by
  rcases bv1_cases' x with rfl | rfl
  · rfl
  · exfalso; apply h rfl

private theorem bv1_and_one' (x : BitVec 1) : x &&& 1#1 = x := by
  revert x; decide

private theorem bv1_one_and' (x : BitVec 1) : 1#1 &&& x = x := by
  revert x; decide

private theorem bv1_and_zero' (x : BitVec 1) : x &&& 0#1 = 0#1 := by
  revert x; decide

private theorem bv1_or_zero' (x : BitVec 1) : x ||| 0#1 = x := by
  revert x; decide

private theorem bv1_zero_or' (x : BitVec 1) : 0#1 ||| x = x := by
  revert x; decide

private theorem bv1_or_one' (x : BitVec 1) : x ||| 1#1 = 1#1 := by
  revert x; decide

private theorem bv1_one_or' (x : BitVec 1) : 1#1 ||| x = 1#1 := by
  revert x; decide

private theorem bv1_ofBool_getLsbD0' (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> decide

private theorem bv1_ofBool_and' (a b : Bool) :
    BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> decide

private theorem bv1_ofBool_or' (a b : Bool) :
    BitVec.ofBool a ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> decide

private theorem bv1_ofBool_xor' (a b : Bool) :
    BitVec.ofBool a ^^^ BitVec.ofBool b = BitVec.ofBool (a ^^ b) := by
  cases a <;> cases b <;> decide

private theorem bv1_ofBool_not' (a : Bool) :
    ~~~(BitVec.ofBool a) = BitVec.ofBool (!a) := by
  cases a <;> decide

private theorem bv1_ofBool_beq1' (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> decide

private theorem bv1_eq_ofBool_getLsbD' (x : BitVec 1) : x = BitVec.ofBool (x.getLsbD 0) := by
  revert x; decide

/-- Architectural register view of `ServRFModelState.regs` at cycle `t` as `Fin 32 → BitVec 32`. -/
def rfRegsFin (rf : ServRFModelState) (t : Nat) : Fin 32 → BitVec 32 :=
  fun i => rf.regs t (BitVec.ofNat 5 i.val)

theorem readReg_rfRegsFin {rf : ServRFModelState} (hv : rf.valid) (t : Nat) (r : BitVec 5) :
    readReg (rfRegsFin rf t) r = rf.regs t r := by
  have hOf : BitVec.ofNat 5 r.toNat = r := by simp
  simp only [readReg, rfRegsFin, hOf]
  by_cases h0 : r = 0#5
  · subst h0; simp [servRFModel_x0_zero hv t]
  · simp [beq_false_of_ne h0]

/-- Single-port 32-cycle RF read lemma for port 0 (`i_rreg0` constant, `i_rreg1` arbitrary). -/
theorem servRFSpec_32cycle_read0 {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (r0 : BitVec 5)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1)
    (hR0 : ∀ k, k < 32 → s.i_rreg0 (T + 1 + k) = r0) :
    ∀ k, k < 32 →
      s.o_rdata0 (T + 1 + k) = BitVec.ofBool ((s.regs (T + 1) r0).getLsbD k) := by
  have hIdx := servRFSpec_bitIdx_window hs T hReady hActive
  rw [syncValid_servRFSpec] at hs
  obtain ⟨_, _, _, _, _, hregsNext⟩ := hs
  have hUpperPres : ∀ m, m < 32 → ∀ r k, m ≤ k → k < 32 →
      (s.regs (T + 1 + m) r).getLsbD k = (s.regs (T + 1) r).getLsbD k := by
    intro m
    induction m with
    | zero => intro _ r k _ _; simp
    | succ m ih =>
      intro hm r k hmk hk
      have hidx : T + 1 + (m + 1) = (T + 1 + m) + 1 := by omega
      have hbm : (s.bitIdx (T + 1 + m)).toNat = m := by
        rw [hIdx m (by omega)]; simp [Nat.mod_eq_of_lt (show m < 32 by omega)]
      have hne : k ≠ (s.bitIdx (T + 1 + m)).toNat := by omega
      rw [hidx, hregsNext (T + 1 + m)]
      simp only [rfStep, rfWritePort]
      split_ifs <;> (try simp only [setBit32_getLsbD, hk, hne, ↓reduceIte]) <;>
        apply ih (by omega) r k (by omega) hk
  intro k hk
  have hbk : (s.bitIdx (T + 1 + k)).toNat = k := by
    rw [hIdx k hk]; simp [Nat.mod_eq_of_lt hk]
  simp only [ServRFModelState.o_rdata0, hR0 k hk, hbk, hUpperPres k hk r0 k (Nat.le_refl k) hk]

/-- Single-port 32-cycle RF read lemma for port 1 (`i_rreg1` constant, `i_rreg0` arbitrary). -/
theorem servRFSpec_32cycle_read1 {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (r1 : BitVec 5)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1)
    (hR1 : ∀ k, k < 32 → s.i_rreg1 (T + 1 + k) = r1) :
    ∀ k, k < 32 →
      s.o_rdata1 (T + 1 + k) = BitVec.ofBool ((s.regs (T + 1) r1).getLsbD k) := by
  have hIdx := servRFSpec_bitIdx_window hs T hReady hActive
  rw [syncValid_servRFSpec] at hs
  obtain ⟨_, _, _, _, _, hregsNext⟩ := hs
  have hUpperPres : ∀ m, m < 32 → ∀ r k, m ≤ k → k < 32 →
      (s.regs (T + 1 + m) r).getLsbD k = (s.regs (T + 1) r).getLsbD k := by
    intro m
    induction m with
    | zero => intro _ r k _ _; simp
    | succ m ih =>
      intro hm r k hmk hk
      have hidx : T + 1 + (m + 1) = (T + 1 + m) + 1 := by omega
      have hbm : (s.bitIdx (T + 1 + m)).toNat = m := by
        rw [hIdx m (by omega)]; simp [Nat.mod_eq_of_lt (show m < 32 by omega)]
      have hne : k ≠ (s.bitIdx (T + 1 + m)).toNat := by omega
      rw [hidx, hregsNext (T + 1 + m)]
      simp only [rfStep, rfWritePort]
      split_ifs <;> (try simp only [setBit32_getLsbD, hk, hne, ↓reduceIte]) <;>
        apply ih (by omega) r k (by omega) hk
  intro k hk
  have hbk : (s.bitIdx (T + 1 + k)).toNat = k := by
    rw [hIdx k hk]; simp [Nat.mod_eq_of_lt hk]
  simp only [ServRFModelState.o_rdata1, hR1 k hk, hbk, hUpperPres k hk r1 k (Nat.le_refl k) hk]

/-- Unified 32-cycle RF write lemma handling both `rd = 0#5` (when `serv_rf_if` suppresses `o_wen0`)
    and `rd ≠ 0#5`, producing `rfRegsFin s (T + 33) = writeReg (rfRegsFin s (T + 1)) rd wval`. -/
theorem servRFSpec_32cycle_write_rd {s : ServRFModelState} (hs : syncValid servRFSpec s) (T : Nat)
    (rd : BitVec 5) (wval : BitVec 32)
    (hReady : s.o_ready T = 1#1)
    (hActive : ∀ j, j < 31 → s.i_rst (T + 1 + j) = 0#1 ∧ s.o_ready (T + 1 + j) = 0#1)
    (hWen0 : ∀ k, k < 32 → s.i_wen0 (T + 1 + k) = BitVec.ofBool (rd != 0#5))
    (hWreg0 : ∀ k, k < 32 → s.i_wreg0 (T + 1 + k) = rd)
    (hWdat0 : ∀ k, k < 32 → s.i_wdata0 (T + 1 + k) = BitVec.ofBool (wval.getLsbD k))
    (hWen1 : ∀ k, k < 32 → s.i_wen1 (T + 1 + k) = 0#1) :
    rfRegsFin s (T + 33) = writeReg (rfRegsFin s (T + 1)) rd wval := by
  by_cases hrd : rd = 0#5
  · subst hrd
    have hPres := servRFSpec_preserve_no_write hs (T + 1) 32
      (fun k hk => by simpa using hWen0 k hk) hWen1
    funext i
    simp only [rfRegsFin, writeReg_zero, show T + 33 = T + 1 + 32 by omega, hPres]
  · have hW1 : ∀ k, k < 32 → s.i_wen0 (T + 1 + k) = 1#1 := by
      intro k hk
      have hne : (rd != 0#5) = true := by simp [bne_iff_ne, hrd]
      simpa [hne] using hWen0 k hk
    have ⟨hRd, hOther⟩ := servRFSpec_32cycle_write hs T rd wval hReady hActive hW1 hWreg0 hWdat0 hWen1
    funext i
    simp only [rfRegsFin, writeReg, beq_false_of_ne hrd, Bool.false_eq_true, ↓reduceIte]
    by_cases hi : i.val = rd.toNat
    · have hBv : BitVec.ofNat 5 rd.toNat = rd := by simp
      simp only [hi, beq_self_eq_true, ↓reduceIte, hBv, hRd, beq_false_of_ne hrd, Bool.false_eq_true]
    · have hBvNe : BitVec.ofNat 5 i.val ≠ rd := by
        intro hEq
        have hTo := congrArg BitVec.toNat hEq
        simp [Nat.mod_eq_of_lt i.isLt] at hTo
        omega
      simp only [beq_false_of_ne hi, Bool.false_eq_true, ↓reduceIte, hOther _ hBvNe]

/-- Generalized 32-cycle counter theorem for `serv_state_m` allowing arbitrary `i_rf_ready (t₀ + 31)`
    (needed for 2-stage instructions that assert `o_rf_wreq = 1` on `last_init` to enter Stage 2
    with zero idle gap). Derived purely from `serv_state_equations`. -/
theorem serv_state_counter_run_gen {env : NetEnv} (hv : serv_state_m.valid env) (t₀ : Nat)
    (hCntR0 : serv_state_m.netSig env "cnt_r" 4 t₀ = 1#4)
    (hCnt0  : serv_state_m.netSig env "o_cnt" 3 t₀ = 0#3)
    (hRst   : ∀ k < 32, serv_state_m.portSig env "i_rst" 1 (t₀ + k) = 0#1)
    (hRdy   : ∀ k < 31, serv_state_m.portSig env "i_rf_ready" 1 (t₀ + k) = 0#1) :
    (∀ k < 32,
      serv_state_m.netSig env "o_cnt" 3 (t₀ + k) = BitVec.ofNat 3 (k / 4) ∧
      serv_state_m.netSig env "cnt_r" 4 (t₀ + k) = 1#4 <<< (k % 4) ∧
      serv_state_m.portSig env "o_cnt_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig env "o_mem_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8) ∧
      serv_state_m.portSig env "o_cnt0to3" 1 (t₀ + k) = BitVec.ofBool (k < 4) ∧
      serv_state_m.portSig env "o_cnt12to31" 1 (t₀ + k) = BitVec.ofBool (12 ≤ k) ∧
      serv_state_m.portSig env "o_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig env "o_cnt1" 1 (t₀ + k) = BitVec.ofBool (k == 1) ∧
      serv_state_m.portSig env "o_cnt2" 1 (t₀ + k) = BitVec.ofBool (k == 2) ∧
      serv_state_m.portSig env "o_cnt3" 1 (t₀ + k) = BitVec.ofBool (k == 3) ∧
      serv_state_m.portSig env "o_cnt7" 1 (t₀ + k) = BitVec.ofBool (k == 7) ∧
      serv_state_m.portSig env "o_cnt11" 1 (t₀ + k) = BitVec.ofBool (k == 11) ∧
      serv_state_m.portSig env "o_cnt12" 1 (t₀ + k) = BitVec.ofBool (k == 12) ∧
      serv_state_m.portSig env "o_cnt_done" 1 (t₀ + k) = BitVec.ofBool (k == 31)) ∧
    (serv_state_m.netSig env "o_cnt" 3 (t₀ + 32) = 0#3 ∧
     serv_state_m.netSig env "cnt_r" 4 (t₀ + 32) =
       (serv_state_m.portSig env "i_rf_ready" 1 (t₀ + 31)).zeroExtend 4) := by
  have eqs := serv_state_equations hv
  have hStepF : ∀ k < 31,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      let done := BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)
      cnt + (BitVec.ofBool (cntR.getLsbD 3)).zeroExtend 3 = BitVec.ofNat 3 ((k + 1) / 4) ∧
      shiftInLsb cntR ((BitVec.ofBool (cntR.getLsbD 3) &&& ~~~done) ||| 0#1) =
        (1#4 : BitVec 4) <<< ((k + 1) % 4) := by
    decide
  have hInv : ∀ k < 32,
      serv_state_m.netSig env "o_cnt" 3 (t₀ + k) = BitVec.ofNat 3 (k / 4) ∧
      serv_state_m.netSig env "cnt_r" 4 (t₀ + k) = 1#4 <<< (k % 4) := by
    intro k hk
    induction k with
    | zero => simpa using And.intro hCnt0 hCntR0
    | succ k ih =>
      have hk31 : k < 31 := by omega
      have hPrev := ih (by omega)
      have hNxtCnt  := eqs.o_cnt_nxt (t₀ + k)
      have hNxtCntR := eqs.cnt_r_nxt (t₀ + k)
      rw [hRst k (by omega), hPrev.1, hPrev.2] at hNxtCnt
      rw [hRst k (by omega), eqs.o_cnt_done_eq (t₀ + k), hPrev.1, hPrev.2, hRdy k hk31] at hNxtCntR
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hNxtCnt hNxtCntR
      rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, hNxtCnt, hNxtCntR]
      apply hStepF k hk31
  have hDecF : ∀ k < 32,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      BitVec.ofBool (cntR != 0#4) = 1#1 ∧
      cnt.extractLsb' 1 2 = BitVec.ofNat 2 (k / 8) ∧
      BitVec.ofBool (cnt == 0#3) = BitVec.ofBool (k < 4) ∧
      (BitVec.ofBool (cnt.getLsbD 2) ||| BitVec.ofBool (cnt.extractLsb' 0 2 == 3#2)) = BitVec.ofBool (12 ≤ k) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 0)) = BitVec.ofBool (k == 0) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 1)) = BitVec.ofBool (k == 1) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 2)) = BitVec.ofBool (k == 2) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 3) ∧
      (BitVec.ofBool (cnt == 1#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 7) ∧
      (BitVec.ofBool (cnt == 2#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 11) ∧
      (BitVec.ofBool (cnt == 3#3) &&& BitVec.ofBool (cntR.getLsbD 0)) = BitVec.ofBool (k == 12) ∧
      (BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 31) := by
    decide
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    have hI := hInv k hk
    have hD := hDecF k hk
    refine ⟨hI.1, hI.2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [eqs.o_cnt_en_eq (t₀ + k), hI.2]; apply hD.1
    · rw [eqs.o_mem_bytecnt_eq (t₀ + k), hI.1]; apply hD.2.1
    · rw [eqs.o_cnt0to3_eq (t₀ + k), hI.1]; apply hD.2.2.1
    · rw [eqs.o_cnt12to31_eq (t₀ + k), hI.1]; apply hD.2.2.2.1
    · rw [eqs.o_cnt0_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.1
    · rw [eqs.o_cnt1_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.1
    · rw [eqs.o_cnt2_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.1
    · rw [eqs.o_cnt3_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.2.1
    · rw [eqs.o_cnt7_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.2.2.1
    · rw [eqs.o_cnt11_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.2.2.2.1
    · rw [eqs.o_cnt12_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.2.2.2.2.1
    · rw [eqs.o_cnt_done_eq (t₀ + k), hI.1, hI.2]; apply hD.2.2.2.2.2.2.2.2.2.2.2
  · have h31 := hInv 31 (by omega)
    have hCnt32 := eqs.o_cnt_nxt (t₀ + 31)
    rw [hRst 31 (by omega), h31.1, h31.2] at hCnt32
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hCnt32]; decide
  · have h31 := hInv 31 (by omega)
    have hCntR32 := eqs.cnt_r_nxt (t₀ + 31)
    rw [hRst 31 (by omega), eqs.o_cnt_done_eq (t₀ + 31), h31.1, h31.2] at hCntR32
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hCntR32]
    rcases bv1_cases' (serv_state_m.portSig env "i_rf_ready" 1 (t₀ + 31)) with h | h <;>
      rw [h] <;> decide

/-- Generalized Stage-1 transition theorem for `serv_state_m` allowing arbitrary `i_rf_ready (t₀ + 31)`.
    Derived purely from `serv_state_equations` and `serv_state_counter_run_gen`. -/
theorem serv_state_stage1_gen {env : NetEnv} (hv : serv_state_m.valid env) (t₀ : Nat)
    (hCntR0 : serv_state_m.netSig env "cnt_r" 4 t₀ = 1#4)
    (hCnt0  : serv_state_m.netSig env "o_cnt" 3 t₀ = 0#3)
    (hId0   : serv_state_m.netSig env "init_done" 1 t₀ = 0#1)
    (hIbus0 : serv_state_m.netSig env "ibus_cyc" 1 t₀ = 0#1)
    (hRst   : ∀ k ≤ 32, serv_state_m.portSig env "i_rst" 1 (t₀ + k) = 0#1)
    (hRdy   : ∀ k < 31, serv_state_m.portSig env "i_rf_ready" 1 (t₀ + k) = 0#1)
    (hTwo1  : ∀ k < 32, serv_state_m.portSig env "i_two_stage_op" 1 (t₀ + k) = 1#1)
    (hIrq0  : ∀ k < 32, serv_state_m.portSig env "i_new_irq" 1 (t₀ + k) = 0#1)
    (hIack0 : ∀ k < 32, serv_state_m.portSig env "i_ibus_ack" 1 (t₀ + k) = 0#1) :
    (∀ k < 32,
      serv_state_m.netSig env "init_done" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.netSig env "ibus_cyc" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig env "o_ibus_cyc" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig env "o_dbus_cyc" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig env "o_init" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig env "o_bufreg_en" 1 (t₀ + k) = 1#1) ∧
    serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 1#1 ∧
    serv_state_m.netSig env "ibus_cyc" 1 (t₀ + 32) = 0#1 ∧
    serv_state_m.portSig env "o_ibus_cyc" 1 (t₀ + 32) = 0#1 ∧
    serv_state_m.portSig env "o_init" 1 (t₀ + 32) = 0#1 ∧
    serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) =
      serv_state_m.netSig env "take_branch" 1 (t₀ + 31) ∧
    serv_state_m.netSig env "o_cnt" 3 (t₀ + 32) = 0#3 ∧
    serv_state_m.netSig env "cnt_r" 4 (t₀ + 32) =
      (serv_state_m.portSig env "i_rf_ready" 1 (t₀ + 31)).zeroExtend 4 := by
  have eqs := serv_state_equations hv
  have hCnt := serv_state_counter_run_gen hv t₀ hCntR0 hCnt0 (fun k hk => hRst k (by omega)) hRdy
  have hIdHold : ∀ k < 32, serv_state_m.netSig env "init_done" 1 (t₀ + k) = 0#1 := by
    intro k hk
    induction k with
    | zero => simpa using hId0
    | succ k ih =>
      have hDone0 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + k) = 0#1 := by
        have hd := (hCnt.1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [beq_false_of_ne (by omega : k ≠ 31)] at hd; simpa using hd
      have h := eqs.init_done_nxt (t₀ + k)
      rw [hRst k (by omega), hDone0] at h
      rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
      simpa [ih (by omega)] using h
  have hIbusHold : ∀ k < 32, serv_state_m.netSig env "ibus_cyc" 1 (t₀ + k) = 0#1 := by
    intro k hk
    induction k with
    | zero => simpa using hIbus0
    | succ k ih =>
      have hDone0 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + k) = 0#1 := by
        have hd := (hCnt.1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
        rw [beq_false_of_ne (by omega : k ≠ 31)] at hd; simpa using hd
      have h := eqs.ibus_cyc_nxt (t₀ + k)
      rw [hIack0 k (by omega), hDone0, hRst k (by omega)] at h
      rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
      simpa [ih (by omega)] using h
  have hOInit : ∀ k < 32, serv_state_m.portSig env "o_init" 1 (t₀ + k) = 1#1 := by
    intro k hk
    rw [eqs.o_init_eq (t₀ + k), hTwo1 k hk, hIrq0 k hk, hIdHold k hk]; decide
  have hPcEn : ∀ k < 32, serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 := by
    intro k hk
    rw [eqs.o_ctrl_pc_en_eq (t₀ + k), hOInit k hk, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
  have hRdEn : ∀ k < 32, serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) = 0#1 := by
    intro k hk
    rw [eqs.o_rf_rd_en_eq (t₀ + k), hOInit k hk, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
  have hBufEn : ∀ k < 32, serv_state_m.portSig env "o_bufreg_en" 1 (t₀ + k) = 1#1 := by
    intro k hk
    rw [eqs.o_bufreg_en_eq (t₀ + k), (hCnt.1 k hk).2.2.1, hOInit k hk, bv1_one_or', bv1_one_and', bv1_one_or']
  have hDone31 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
    simpa using (hCnt.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hId32 : serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 1#1 := by
    have h := eqs.init_done_nxt (t₀ + 31)
    rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), hIdHold 31 (by omega)] at h
    simpa [Nat.add_assoc] using h
  have hIbus32 : serv_state_m.netSig env "ibus_cyc" 1 (t₀ + 32) = 0#1 := by
    have h := eqs.ibus_cyc_nxt (t₀ + 31)
    rw [hDone31, hRst 31 (by omega), hPcEn 31 (by omega), bv1_or_one', bv1_or_zero'] at h
    simpa [Nat.add_assoc] using h
  have hJmp32 : serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) =
      serv_state_m.netSig env "take_branch" 1 (t₀ + 31) := by
    have h := eqs.o_ctrl_jump_nxt (t₀ + 31)
    rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), bv1_one_and'] at h
    simpa [Nat.add_assoc] using h
  refine ⟨fun k hk => ⟨hIdHold k hk, hIbusHold k hk, ?_, ?_, hOInit k hk, hPcEn k hk, hRdEn k hk, hBufEn k hk⟩,
          hId32, hIbus32, ?_, ?_, hJmp32, hCnt.2.1, hCnt.2.2⟩
  · rw [eqs.o_ibus_cyc_eq (t₀ + k), hIbusHold k hk, BitVec.zero_and]
  · rw [eqs.o_dbus_cyc_eq (t₀ + k), hIdHold k hk, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
  · rw [eqs.o_ibus_cyc_eq (t₀ + 32), hIbus32, BitVec.zero_and]
  · rw [eqs.o_init_eq (t₀ + 32), hId32, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']

/- `serv_immdec` holds its latched shift-register state across an idle cycle (`i_wb_en = 0, i_cnt_en = 0`)
   and streams the exact RV32I immediate over the following 32 active cycles (`t₀ + 2 .. t₀ + 33`),
   while holding `o_rd_addr`, `o_rs1_addr`, and `o_rs2_addr` constant whenever their respective
   `i_immdec_en` bits are `0`. Derived purely from `serv_immdec_equations`. -/
section ImmdecDelayed

private structure ImmRec (α : Type) where
  r31 : α
  r7  : α
  r19 : List α
  r30 : List α
  r24 : List α
  r11 : List α
  deriving DecidableEq, Repr

private def ImmRec.map {α β : Type} (f : α → β) (s : ImmRec α) : ImmRec β :=
  ⟨f s.r31, f s.r7, s.r19.map f, s.r30.map f, s.r24.map f, s.r11.map f⟩

private def headOr' {α : Type} (d : α) : List α → α
  | x :: _ => x
  | []     => d

private def shiftInList' {α : Type} (xs : List α) (b : α) : List α :=
  xs.tail ++ [b]

private def immStep' {α : Type} (ctrl en : BitVec 4) (s : ImmRec α) : ImmRec α :=
  let b19 := if ctrl.getLsbD 3 then s.r31 else headOr' s.r31 s.r24
  let b30 := if ctrl.getLsbD 2 then s.r7 else if ctrl.getLsbD 1 then s.r31 else headOr' s.r31 s.r19
  let b24 := headOr' s.r31 s.r30
  let b11 := headOr' s.r31 s.r30
  { r31 := s.r31
    r7  := s.r31
    r19 := if en.getLsbD 1 then shiftInList' s.r19 b19 else s.r19
    r30 := if en.getLsbD 3 then shiftInList' s.r30 b30 else s.r30
    r24 := if en.getLsbD 2 then shiftInList' s.r24 b24 else s.r24
    r11 := if en.getLsbD 0 then shiftInList' s.r11 b11 else s.r11 }

private def immRun' {α : Type} (ctrl en : BitVec 4) : Nat → ImmRec α → ImmRec α
  | 0, s     => s
  | k + 1, s => immStep' ctrl en (immRun' ctrl en k s)

private def immOut' {α : Type} (ctrl : BitVec 4) (cntDone : Bool) (s : ImmRec α) : α :=
  if cntDone then s.r31
  else if ctrl.getLsbD 0 then headOr' s.r31 s.r11
  else headOr' s.r31 s.r24

private theorem headOr'_map {α β : Type} (f : α → β) (d : α) (xs : List α) :
    headOr' (f d) (xs.map f) = f (headOr' d xs) := by
  cases xs <;> rfl

private theorem shiftInList'_map {α β : Type} (f : α → β) (xs : List α) (b : α) :
    shiftInList' (xs.map f) (f b) = (shiftInList' xs b).map f := by
  cases xs <;> simp [shiftInList']

private theorem immStep'_map {α β : Type} (f : α → β) (ctrl en : BitVec 4) (s : ImmRec α) :
    immStep' ctrl en (s.map f) = (immStep' ctrl en s).map f := by
  unfold immStep' ImmRec.map
  cases ctrl.getLsbD 3 <;> cases ctrl.getLsbD 2 <;> cases ctrl.getLsbD 1 <;>
    cases en.getLsbD 1 <;> cases en.getLsbD 3 <;> cases en.getLsbD 2 <;> cases en.getLsbD 0 <;>
    simp [headOr'_map, shiftInList'_map]

private theorem immRun'_map {α β : Type} (f : α → β) (ctrl en : BitVec 4) (k : Nat) (s : ImmRec α) :
    immRun' ctrl en k (s.map f) = (immRun' ctrl en k s).map f := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [immRun', ih, immStep'_map]

private theorem immOut'_map {α β : Type} (f : α → β) (ctrl : BitVec 4) (done : Bool) (s : ImmRec α) :
    immOut' ctrl done (s.map f) = f (immOut' ctrl done s) := by
  unfold immOut' ImmRec.map
  cases done <;> cases ctrl.getLsbD 0 <;> simp [headOr'_map]

private def immInitIdx' : ImmRec Nat :=
  { r31 := 31, r7 := 7
    r19 := [20, 12, 13, 14, 15, 16, 17, 18, 19]
    r30 := [25, 26, 27, 28, 29, 30]
    r24 := [20, 21, 22, 23, 24]
    r11 := [7, 8, 9, 10, 11] }

private def bvToBits' {w : Nat} (x : BitVec w) : List Bool :=
  (List.range w).map x.getLsbD

private theorem bvToBits'_headOr {w : Nat} (hw : 0 < w) (d : Bool) (x : BitVec w) :
    headOr' d (bvToBits' x) = x.getLsbD 0 := by
  cases w with
  | zero => omega
  | succ n => simp [bvToBits', List.range_succ_eq_map, headOr']

private theorem bv_getLsbD_oob' {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  have h : x.toNat < 2 ^ i := Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hi)
  simp [BitVec.getLsbD, Nat.testBit_lt_two_pow h]

private theorem shiftInMsb_getLsbD' {w : Nat} (hw : 0 < w) (x : BitVec w) (b : BitVec 1)
    {i : Nat} (hi : i < w) :
    (shiftInMsb x b).getLsbD i = if i < w - 1 then x.getLsbD (i + 1) else b.getLsbD 0 := by
  simp only [shiftInMsb, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth]
  by_cases hlt : i < w - 1
  · simp [hlt, show 1 + i = i + 1 by omega]
  · have hi' : i = w - 1 := by omega
    subst hi'
    have hoob : x.getLsbD (1 + (w - 1)) = false := bv_getLsbD_oob' x (by omega)
    simp [hlt, hoob, hw, hi]

private theorem bvToBits'_shiftInMsb {w : Nat} (hw : 0 < w) (x : BitVec w) (b : BitVec 1) :
    bvToBits' (shiftInMsb x b) = shiftInList' (bvToBits' x) (b.getLsbD 0) := by
  apply List.ext_getElem
  · simp [bvToBits', shiftInList']; omega
  · intro i h1 h2
    have hi : i < w := by simp [bvToBits'] at h1; omega
    simp only [bvToBits', List.getElem_map, List.getElem_range]
    rw [shiftInMsb_getLsbD' hw x b hi]
    cases w with
    | zero => omega
    | succ n =>
      simp only [shiftInList', List.range_succ_eq_map, List.map_cons, List.tail_cons, List.map_map]
      by_cases hlt : i < n
      · rw [List.getElem_append_left (by simp; omega)]
        simp [hlt]
      · have hin : i = n := by omega
        subst hin
        rw [List.getElem_append_right (by simp)]
        simp

private def immHwState' (env : NetEnv) (t : Nat) : ImmRec Bool :=
  { r31 := (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm31" 1 t).getLsbD 0
    r7  := (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 t).getLsbD 0
    r19 := bvToBits' (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t)
    r30 := bvToBits' (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t)
    r24 := bvToBits' (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t)
    r11 := bvToBits' (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t) }

/-- Delayed 32-cycle RV32I immediate theorem for `serv_immdec_m`:
    latches `insn` on `t₀` (`i_wb_en = 1`), holds through 1 settle cycle `t₀ + 1`
    (`i_wb_en = 0, i_cnt_en = 0`), then shifts for 32 cycles `t₀ + 2 .. t₀ + 33`! -/
theorem serv_immdec_rv32i_spec_idle1 {env : NetEnv} (hv : serv_immdec_m.valid env)
    (insn : BitVec 32) (ctrl en : BitVec 4) (t₀ : Nat)
    (hWb0    : serv_immdec_m.portSig env "i_wb_en" 1 t₀ = 1#1)
    (hRdt0   : serv_immdec_m.portSig env "i_wb_rdt" 25 t₀ = insn.extractLsb' 7 25)
    (hWb1    : serv_immdec_m.portSig env "i_wb_en" 1 (t₀ + 1) = 0#1)
    (hCnt1   : serv_immdec_m.portSig env "i_cnt_en" 1 (t₀ + 1) = 0#1)
    (hWbOff  : ∀ k < 32, serv_immdec_m.portSig env "i_wb_en" 1 (t₀ + 2 + k) = 0#1)
    (hCntEn  : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_en" 1 (t₀ + 2 + k) = 1#1)
    (hCsrOff : ∀ k < 32, serv_immdec_m.portSig env "i_csr_imm_en" 1 (t₀ + 2 + k) = 0#1)
    (hCtrl   : ∀ k < 32, serv_immdec_m.portSig env "i_ctrl" 4 (t₀ + 2 + k) = ctrl)
    (hEn     : ∀ k < 32, serv_immdec_m.portSig env "i_immdec_en" 4 (t₀ + 2 + k) = en)
    (hDone   : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_done" 1 (t₀ + 2 + k) = BitVec.ofBool (k == 31)) :
    ((ctrl = 2#4 ∨ ctrl = 10#4) ∧ en = 12#4 →
      ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) = BitVec.ofBool ((immI insn).getLsbD k)) ∧
    (ctrl = 3#4 ∧ en = 9#4 →
      ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) = BitVec.ofBool ((immS insn).getLsbD k)) ∧
    (ctrl = 15#4 ∧ en = 9#4 →
      ∀ k < 32, 1 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) = BitVec.ofBool ((immB insn).getLsbD k)) ∧
    (ctrl = 0#4 ∧ en = 14#4 →
      ∀ k < 32, 12 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) = BitVec.ofBool ((immU insn).getLsbD k)) ∧
    (ctrl = 8#4 ∧ en = 14#4 →
      ∀ k < 32, 1 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) = BitVec.ofBool ((immJ insn).getLsbD k)) := by
  have eqs := serv_immdec_equations hv
  -- Hold across settle cycle `t₀ + 1`: `immHwState' (t₀ + 2) = immHwState' (t₀ + 1) = immInitIdx'.map insn.getLsbD`.
  have hHold1 : immHwState' env (t₀ + 2) = immHwState' env (t₀ + 1) := by
    have h31 := eqs.imm31_nxt (t₀ + 1); rw [hWb1] at h31
    have h7  := eqs.imm7_nxt  (t₀ + 1); rw [hWb1, hCnt1] at h7
    have h19 := eqs.imm19_nxt (t₀ + 1); rw [hWb1, hCnt1] at h19
    have h30 := eqs.imm30_nxt (t₀ + 1); rw [hWb1, hCnt1] at h30
    have h24 := eqs.imm24_nxt (t₀ + 1); rw [hWb1, hCnt1] at h24
    have h11 := eqs.imm11_nxt (t₀ + 1); rw [hWb1, hCnt1] at h11
    simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, Bool.false_and, ↓reduceIte] at h31 h7 h19 h30 h24 h11
    simp [immHwState', show t₀ + 2 = t₀ + 1 + 1 by omega, h31, h7, h19, h30, h24, h11]
  have hBase : immHwState' env (t₀ + 2) = immInitIdx'.map (fun idx => insn.getLsbD idx) := by
    rw [hHold1]
    have h31 := eqs.imm31_nxt t₀; rw [hWb0, hRdt0] at h31
    have h7  := eqs.imm7_nxt  t₀; rw [hWb0, hRdt0] at h7
    have h19 := eqs.imm19_nxt t₀; rw [hWb0, hRdt0] at h19
    have h30 := eqs.imm30_nxt t₀; rw [hWb0, hRdt0] at h30
    have h24 := eqs.imm24_nxt t₀; rw [hWb0, hRdt0] at h24
    have h11 := eqs.imm11_nxt t₀; rw [hWb0, hRdt0] at h11
    simp only [beq_self_eq_true, ↓reduceIte] at h31 h7 h19 h30 h24 h11
    unfold immHwState' ImmRec.map immInitIdx' bvToBits'
    rw [h31, h7, h19, h30, h24, h11]
    simp only [List.range_succ_eq_map, List.range_zero, List.map_cons, List.map_nil,
               BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD0']
    simp
  have hState : ∀ k ≤ 32,
      immHwState' env (t₀ + 2 + k) = immRun' ctrl en k (immInitIdx'.map (fun idx => insn.getLsbD idx)) := by
    intro k hk
    induction k with
    | zero => simpa [immRun'] using hBase
    | succ k ih =>
      have hk32 : k < 32 := by omega
      have hPrev := ih (by omega)
      have hSgn : serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 (t₀ + 2 + k) =
          BitVec.ofBool (immHwState' env (t₀ + 2 + k)).r31 := by
        rw [eqs.signbit_eq (t₀ + 2 + k), hCsrOff k hk32]
        have hNot0 : ~~~(0#1) = 1#1 := rfl
        rw [hNot0, bv1_and_one']
        simpa [immHwState'] using bv1_eq_ofBool_getLsbD' _
      rw [immRun', ← hPrev, show t₀ + 2 + (k + 1) = (t₀ + 2 + k) + 1 by omega]
      have h31 := eqs.imm31_nxt (t₀ + 2 + k)
      have h7  := eqs.imm7_nxt  (t₀ + 2 + k)
      have h19 := eqs.imm19_nxt (t₀ + 2 + k)
      have h30 := eqs.imm30_nxt (t₀ + 2 + k)
      have h24 := eqs.imm24_nxt (t₀ + 2 + k)
      have h11 := eqs.imm11_nxt (t₀ + 2 + k)
      rw [hWbOff k hk32] at h31 h7 h19 h30 h24 h11
      rw [hCntEn k hk32] at h7 h19 h30 h24 h11
      rw [hSgn] at h7 h19 h30
      rw [hEn k hk32, hCtrl k hk32] at h19 h30
      rw [hEn k hk32] at h24 h11
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true, Bool.true_and] at h31 h7 h19 h30 h24 h11
      unfold immHwState' immStep'
      rw [h31, h7, h19, h30, h24, h11]
      congr 1
      · simp [immHwState', bv1_ofBool_getLsbD0']
      · cases he1 : en.getLsbD 1 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits'_headOr (by omega : 0 < 5)]
          cases hc3 : ctrl.getLsbD 3 <;>
            simp [bvToBits'_shiftInMsb (by omega : 0 < 9), immHwState', bv1_ofBool_getLsbD0']
      · cases he3 : en.getLsbD 3 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits'_headOr (by omega : 0 < 9)]
          cases hc2 : ctrl.getLsbD 2 with
          | true =>
            have h7eq : serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 (t₀ + 2 + k) =
                BitVec.ofBool (immHwState' env (t₀ + 2 + k)).r7 :=
              bv1_eq_ofBool_getLsbD' _
            rw [h7eq]
            simp [bvToBits'_shiftInMsb (by omega : 0 < 6), immHwState', bv1_ofBool_getLsbD0']
          | false =>
            cases hc1 : ctrl.getLsbD 1 <;>
              simp [bvToBits'_shiftInMsb (by omega : 0 < 6), immHwState', bv1_ofBool_getLsbD0']
      · cases he2 : en.getLsbD 2 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits'_headOr (by omega : 0 < 6)]
          simp [bvToBits'_shiftInMsb (by omega : 0 < 5), bv1_ofBool_getLsbD0']
      · cases he0 : en.getLsbD 0 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits'_headOr (by omega : 0 < 6)]
          simp [bvToBits'_shiftInMsb (by omega : 0 < 5), bv1_ofBool_getLsbD0']
  have hRun : ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) =
      BitVec.ofBool (insn.getLsbD (immOut' ctrl (k == 31) (immRun' ctrl en k immInitIdx'))) := by
    intro k hk
    have hSgn : serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 (t₀ + 2 + k) =
        BitVec.ofBool (immHwState' env (t₀ + 2 + k)).r31 := by
      rw [eqs.signbit_eq (t₀ + 2 + k), hCsrOff k hk]
      have hNot0 : ~~~(0#1) = 1#1 := rfl
      rw [hNot0, bv1_and_one']
      simpa [immHwState'] using bv1_eq_ofBool_getLsbD' _
    have hOutEq : serv_immdec_m.portSig env "o_imm" 1 (t₀ + 2 + k) =
        BitVec.ofBool (immOut' ctrl (k == 31) (immHwState' env (t₀ + 2 + k))) := by
      rw [eqs.o_imm_eq (t₀ + 2 + k), hDone k hk, hCtrl k hk, hSgn, bv1_ofBool_beq1']
      unfold immOut'
      cases (k == 31) with
      | true => simp
      | false =>
        cases ctrl.getLsbD 0 <;> simp [immHwState', bvToBits'_headOr (by omega : 0 < 5)]
    rw [hOutEq, hState k (by omega), immRun'_map, immOut'_map]
  have hIdxI2  : ∀ k < 32, immOut' 2#4  (k == 31) (immRun' 2#4  12#4 k immInitIdx') = if k < 12 then 20 + k else 31 := by decide
  have hIdxI10 : ∀ k < 32, immOut' 10#4 (k == 31) (immRun' 10#4 12#4 k immInitIdx') = if k < 12 then 20 + k else 31 := by decide
  have hIdxS   : ∀ k < 32, immOut' 3#4  (k == 31) (immRun' 3#4  9#4  k immInitIdx') =
      if k < 5 then 7 + k else if k < 12 then 20 + k else 31 := by decide
  have hIdxB   : ∀ k < 32, 1 ≤ k → immOut' 15#4 (k == 31) (immRun' 15#4 9#4 k immInitIdx') =
      if k < 5 then 7 + k else if k < 11 then 20 + k else if k = 11 then 7 else 31 := by decide
  have hIdxU   : ∀ k < 32, 12 ≤ k → immOut' 0#4 (k == 31) (immRun' 0#4 14#4 k immInitIdx') = k := by decide
  have hIdxJ   : ∀ k < 32, 1 ≤ k → immOut' 8#4 (k == 31) (immRun' 8#4 14#4 k immInitIdx') =
      if k < 11 then 20 + k else if k = 11 then 20 else if k < 20 then k else 31 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl | rfl, rfl⟩ k hk
    all_goals
      rw [hRun k hk]
      try rw [hIdxI2 k hk]
      try rw [hIdxI10 k hk]
      congr 1
      by_cases h12 : k < 12
      · simp only [immI, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
                   hk, decide_true, Bool.true_and]
      · simp only [immI, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
                   BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
                   show (12 - 1 : Nat) = 11 by rfl, show 11 < 12 by omega]
  · rintro ⟨rfl, rfl⟩ k hk
    rw [hRun k hk, hIdxS k hk]; congr 1
    by_cases h5 : k < 5
    · simp only [immS, h5, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show k < 12 by omega, decide_true, Bool.true_and]
    · by_cases h12 : k < 12
      · simp only [immS, h5, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                   BitVec.getLsbD_extractLsb', hk, show k - 5 < 7 by omega,
                   show 25 + (k - 5) = 20 + k by omega, decide_true, Bool.true_and]
      · simp only [immS, h5, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
                   BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
                   show (12 - 1 : Nat) = 11 by rfl, show ¬ (11 < 5) by omega,
                   show (11 - 5 : Nat) = 6 by rfl, show 6 < 7 by omega]
  · rintro ⟨rfl, rfl⟩ k hk hk1
    rw [hRun k hk, hIdxB k hk hk1]; congr 1
    by_cases h5 : k < 5
    · simp only [immB, h5, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                 show k < 13 by omega, show k - 1 < 4 by omega,
                 show 8 + (k - 1) = 7 + k by omega, decide_true, Bool.true_and]
    · by_cases h11 : k < 11
      · simp only [immB, h5, h11, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                   BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                   show k < 13 by omega, show ¬ (k - 1 < 4) by omega,
                   show k - 1 - 4 < 6 by omega, show 25 + (k - 1 - 4) = 20 + k by omega,
                   decide_true, Bool.true_and]
      · by_cases heq11 : k = 11
        · subst heq11
          simp only [immB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
          simp
        · by_cases heq12 : k = 12
          · subst heq12
            simp only [immB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
            simp
          · simp only [immB, h5, h11, heq11, ↓reduceIte, BitVec.getLsbD_signExtend,
                       BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
                       BitVec.getLsbD_extractLsb', hk, show ¬ (k < 13) by omega,
                       decide_true, Bool.true_and]
            simp
  · rintro ⟨rfl, rfl⟩ k hk hk12
    rw [hRun k hk, hIdxU k hk hk12]; congr 1
    simp only [immU, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
               show ¬ (k < 12) by omega, ↓reduceIte, show k - 12 < 20 by omega,
               show 12 + (k - 12) = k by omega, decide_true, Bool.true_and]
  · rintro ⟨rfl, rfl⟩ k hk hk1
    rw [hRun k hk, hIdxJ k hk hk1]; congr 1
    by_cases h11 : k < 11
    · simp only [immJ, h11, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                 show k < 21 by omega, show k - 1 < 10 by omega,
                 show 21 + (k - 1) = 20 + k by omega, decide_true, Bool.true_and]
    · by_cases heq11 : k = 11
      · subst heq11
        simp only [immJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        simp
      · by_cases h20 : k < 20
        · simp only [immJ, h11, heq11, h20, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk,
                     show ¬ (k < 1) by omega, show k < 21 by omega,
                     show ¬ (k - 1 < 10) by omega, show ¬ (k - 1 - 10 < 1) by omega,
                     show k - 1 - 10 - 1 < 8 by omega, show 12 + (k - 1 - 10 - 1) = k by omega,
                     decide_true, Bool.true_and]
        · by_cases heq20 : k = 20
          · subst heq20
            simp only [immJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
            simp
          · simp only [immJ, h11, heq11, h20, ↓reduceIte, BitVec.getLsbD_signExtend,
                       BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
                       BitVec.getLsbD_extractLsb', hk, show ¬ (k < 21) by omega,
                       decide_true, Bool.true_and]
            simp

/-- Register-address persistence for `serv_immdec_m`: while `i_wb_en = 0`, any of `o_rd_addr`,
    `o_rs1_addr`, or `o_rs2_addr` whose corresponding `i_immdec_en` bit (`0`, `1`, `2`) is `0`
    holds its latched value across arbitrarily many cycles. -/
theorem serv_immdec_addr_hold {env : NetEnv} (hv : serv_immdec_m.valid env)
    (t₁ n : Nat) (hWb : ∀ k < n, serv_immdec_m.portSig env "i_wb_en" 1 (t₁ + k) = 0#1) :
    ((∀ k < n, (serv_immdec_m.portSig env "i_immdec_en" 4 (t₁ + k)).getLsbD 0 = false) →
      ∀ k ≤ n, serv_immdec_m.portSig env "o_rd_addr" 5 (t₁ + k) =
        serv_immdec_m.portSig env "o_rd_addr" 5 t₁) ∧
    ((∀ k < n, (serv_immdec_m.portSig env "i_immdec_en" 4 (t₁ + k)).getLsbD 1 = false) →
      ∀ k ≤ n, serv_immdec_m.portSig env "o_rs1_addr" 5 (t₁ + k) =
        serv_immdec_m.portSig env "o_rs1_addr" 5 t₁) ∧
    ((∀ k < n, (serv_immdec_m.portSig env "i_immdec_en" 4 (t₁ + k)).getLsbD 2 = false) →
      ∀ k ≤ n, serv_immdec_m.portSig env "o_rs2_addr" 5 (t₁ + k) =
        serv_immdec_m.portSig env "o_rs2_addr" 5 t₁) := by
  have eqs := serv_immdec_equations hv
  refine ⟨?_, ?_, ?_⟩
  · intro hEn0 k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [eqs.o_rd_addr_eq (t₁ + (k + 1)), show t₁ + (k + 1) = t₁ + k + 1 by omega, eqs.imm11_nxt,
          hWb k (by omega), hEn0 k (by omega)]
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      rw [← eqs.o_rd_addr_eq (t₁ + k)]
      apply ih (by omega)
  · intro hEn1 k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [eqs.o_rs1_addr_eq (t₁ + (k + 1)), show t₁ + (k + 1) = t₁ + k + 1 by omega, eqs.imm19_nxt,
          hWb k (by omega), hEn1 k (by omega)]
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      rw [← eqs.o_rs1_addr_eq (t₁ + k)]
      apply ih (by omega)
  · intro hEn2 k hk
    induction k with
    | zero => simp
    | succ k ih =>
      rw [eqs.o_rs2_addr_eq (t₁ + (k + 1)), show t₁ + (k + 1) = t₁ + k + 1 by omega, eqs.imm24_nxt,
          hWb k (by omega), hEn2 k (by omega)]
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
      rw [← eqs.o_rs2_addr_eq (t₁ + k)]
      apply ih (by omega)

end ImmdecDelayed

/-- `serv_bufreg` Stage-1 LSB capture: `o_lsb (t₀ + k) = target[1:0]` ALREADY holds for all
    `2 ≤ k ≤ 32` (needed for `serv_bufreg2` store shifting on cycles `k = 8..31`). -/
theorem serv_bufreg_stage1_lsb_from2 {env : NetEnv} (hv : serv_bufreg_m.valid env)
    (rs1 imm : BitVec 32) (rs1En immEn clrLsb : Bool) (t₀ : Nat)
    (hCy0    : serv_bufreg_m.netSig env "c_r" 1 t₀ = 0#1)
    (hEn     : ∀ k < 32, serv_bufreg_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hInit   : ∀ k < 32, serv_bufreg_m.portSig env "i_init" 1 (t₀ + k) = 1#1)
    (hCnt0   : ∀ k < 32, serv_bufreg_m.portSig env "i_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0))
    (hCnt1   : ∀ k < 32, serv_bufreg_m.portSig env "i_cnt1" 1 (t₀ + k) = BitVec.ofBool (k == 1))
    (hRs1En  : ∀ k < 32, serv_bufreg_m.portSig env "i_rs1_en" 1 (t₀ + k) = BitVec.ofBool rs1En)
    (hImmEn  : ∀ k < 32, serv_bufreg_m.portSig env "i_imm_en" 1 (t₀ + k) = BitVec.ofBool immEn)
    (hClrLsb : ∀ k < 32, serv_bufreg_m.portSig env "i_clr_lsb" 1 (t₀ + k) = BitVec.ofBool clrLsb)
    (hRs1    : ∀ k < 32, serv_bufreg_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (rs1.getLsbD k))
    (hImm    : ∀ k < 32, serv_bufreg_m.portSig env "i_imm" 1 (t₀ + k) = BitVec.ofBool (imm.getLsbD k)) :
    let target := (if rs1En then rs1 else 0#32) +
                  (if immEn then (if clrLsb then imm &&& ~~~1#32 else imm) else 0#32)
    ∀ k, 2 ≤ k → k ≤ 32 → serv_bufreg_m.portSig env "o_lsb" 2 (t₀ + k) = target.extractLsb' 0 2 := by
  intro target
  have eqs := serv_bufreg_equations hv
  have hStage := serv_bufreg_stage1_addr hv rs1 imm rs1En immEn clrLsb t₀
    hCy0 hEn hInit hCnt0 hCnt1 hRs1En hImmEn hClrLsb hRs1 hImm
  -- `data[1:0]` holds constant for `2 ≤ k ≤ 32` since `i_init = 1, i_cnt0 = 0, i_cnt1 = 0`,
  -- and at `k = 32` equals `target[1:0]` by `serv_bufreg_stage1_addr`!
  have hHold : ∀ n ≤ 30,
      serv_bufreg_m.portSig env "o_lsb" 2 (t₀ + 2 + n) =
        serv_bufreg_m.portSig env "o_lsb" 2 (t₀ + 2) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : 2 + n < 32 := by omega
      have hs := eqs.data_lo_nxt (t₀ + 2 + n)
      rw [show t₀ + 2 + n = t₀ + (2 + n) by omega, hInit (2 + n) hk, hCnt0 (2 + n) hk, hCnt1 (2 + n) hk] at hs
      have h00 : BitVec.ofBool (2 + n == 0) = 0#1 := by rw [beq_false_of_ne (by omega)]; rfl
      have h01 : BitVec.ofBool (2 + n == 1) = 0#1 := by rw [beq_false_of_ne (by omega)]; rfl
      rw [h00, h01] at hs
      simp only [beq_self_eq_true, ↓reduceIte, bv1_or_zero',
                 show (0#1 == 1#1) = false from rfl, Bool.false_eq_true] at hs
      rw [eqs.o_lsb_eq (t₀ + 2 + (n + 1)), show t₀ + 2 + (n + 1) = t₀ + (2 + n) + 1 by omega, hs,
          ← eqs.o_lsb_eq (t₀ + (2 + n)), show t₀ + (2 + n) = t₀ + 2 + n by omega]
      apply ih (by omega)
  have hAt2 : serv_bufreg_m.portSig env "o_lsb" 2 (t₀ + 2) = target.extractLsb' 0 2 := by
    have h30 := hHold 30 (Nat.le_refl 30)
    rw [show t₀ + 2 + 30 = t₀ + 32 by omega, hStage.2.1] at h30
    symm; assumption
  intro k hk2 hk32
  have h := hHold (k - 2) (by omega)
  rwa [show t₀ + 2 + (k - 2) = t₀ + k by omega, hAt2] at h

/-- Stage-1 store formatting for `serv_bufreg2_m` where `i_lsb` only needs to equal `lsb` for
    `8 ≤ k < 32` (during `k < 8`, `i_bytecnt = 0#2` so `byte_valid = 1#1` unconditionally!). -/
theorem serv_bufreg2_store_spec_stage1 {env : NetEnv} (hv : serv_bufreg2_m.valid env)
    (t₀ : Nat) (lsb : BitVec 2) (rs2 : BitVec 32)
    (hSh   : ∀ k < 32, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₀ + k) = 0#1)
    (hLd   : ∀ k < 32, serv_bufreg2_m.portSig env "i_load" 1 (t₀ + k) = 0#1)
    (hEn   : ∀ k < 32, serv_bufreg2_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSel  : ∀ k < 32, serv_bufreg2_m.portSig env "i_op_b_sel" 1 (t₀ + k) = 1#1)
    (hLsb  : ∀ k, 8 ≤ k → k < 32 → serv_bufreg2_m.portSig env "i_lsb" 2 (t₀ + k) = lsb)
    (hBc   : ∀ k < 32, serv_bufreg2_m.portSig env "i_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8))
    (hRs2  : ∀ k < 32, serv_bufreg2_m.portSig env "i_rs2" 1 (t₀ + k) = BitVec.ofBool (rs2.getLsbD k)) :
    ∀ j < 8 * (4 - lsb.toNat),
      (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32)).getLsbD (8 * lsb.toNat + j) = rs2.getLsbD j := by
  have eqs := serv_bufreg2_equations hv
  have hBv : ∀ k < 32,
      serv_bufreg2_m.netSig env "byte_valid" 1 (t₀ + k) =
        BitVec.ofBool (lsb.toNat + k / 8 < 4) := by
    intro k hk
    rw [eqs.byte_valid_eq (t₀ + k), hBc k hk]
    have hbc : (BitVec.ofNat 2 (k / 8)).toNat = k / 8 := by
      simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    rw [hbc]
    by_cases h8 : k < 8
    · have hk0 : k / 8 = 0 := Nat.div_eq_of_lt h8
      have h1 : (serv_bufreg2_m.portSig env "i_lsb" 2 (t₀ + k)).toNat < 4 :=
        (serv_bufreg2_m.portSig env "i_lsb" 2 (t₀ + k)).isLt
      have h2 : lsb.toNat < 4 := lsb.isLt
      simp [hk0, h1, h2]
    · rw [hLsb k (by omega) hk]
  have hStep : ∀ k < 32,
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + k + 1) =
        if lsb.toNat + k / 8 < 4 then
          shiftInMsb (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + k))
            (serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + k))
        else serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + k) := by
    intro k hk
    have hCnt : serv_bufreg2_m.netSig env "cnt_en" 1 (t₀ + k) = 0#1 := by
      rw [eqs.cnt_en_eq (t₀ + k), hSh k hk, BitVec.zero_and]
    have hShEn : serv_bufreg2_m.netSig env "shift_en" 1 (t₀ + k) =
        BitVec.ofBool (lsb.toNat + k / 8 < 4) := by
      rw [eqs.shift_en_eq (t₀ + k), hSh k hk]
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                 hEn k hk, hBv k hk, bv1_one_and']
    have hDhi := eqs.dhi_nxt (t₀ + k)
    have hDlo := eqs.dlo_nxt (t₀ + k)
    rw [hShEn, hCnt, hLd k hk, hSh k hk] at hDhi
    rw [hShEn, hLd k hk] at hDlo
    simp only [bv1_or_zero', bv1_ofBool_beq1', BitVec.zero_and,
               show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hDhi hDlo
    have h8ff : ∀ x : BitVec 8, x &&& 0xFF#8 = x := by
      intro x; apply BitVec.eq_of_getElem_eq; intro j hj
      have hff : (0xFF#8).getLsbD j = true := by revert j hj; decide
      simp [← BitVec.getLsbD_eq_getElem hj, hff]
    rw [eqs.dat_shamt_eq (t₀ + k), hCnt] at hDhi
    simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte, h8ff] at hDhi
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    split_ifs with hlt
    · simp only [hlt, decide_true, ↓reduceIte] at hDhi hDlo
      rw [shiftInMsb_getLsbD' (by omega) _ _ hi]
      by_cases h24 : i < 24
      · have h := congrArg (fun v => v.getLsbD i) hDlo
        rw [← eqs.o_dat_dlo_eq (t₀ + k + 1), BitVec.getLsbD_extractLsb'] at h
        simp only [h24, decide_true, Bool.true_and, Nat.zero_add] at h
        rw [h, shiftInMsb_getLsbD' (by omega) _ _ h24]
        simp only [show i < 31 by omega, ↓reduceIte]
        by_cases h23 : i < 23
        · have hlo := congrArg (fun v => v.getLsbD (i + 1)) (eqs.o_dat_dlo_eq (t₀ + k))
          simp only [BitVec.getLsbD_extractLsb', show i + 1 < 24 by omega, decide_true,
                     Bool.true_and, Nat.zero_add] at hlo
          simp [h23, hlo]
        · have hi23 : i = 23 := by omega
          subst hi23
          have hhi := congrArg (fun v => v.getLsbD 0) (eqs.o_dat_dhi_eq (t₀ + k))
          simp only [BitVec.getLsbD_extractLsb', show (0 : Nat) < 8 by omega, decide_true,
                     Bool.true_and, Nat.add_zero] at hhi
          simp only [show ¬ (23 < 24 - 1) by omega, ↓reduceIte, bv1_ofBool_getLsbD0']
          rw [hhi]
      · have h := congrArg (fun v => v.getLsbD (i - 24)) hDhi
        rw [← eqs.o_dat_dhi_eq (t₀ + k + 1), BitVec.getLsbD_extractLsb'] at h
        simp only [show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega,
                   decide_true, Bool.true_and] at h
        rw [h, shiftInMsb_getLsbD' (by omega) _ _ (show i - 24 < 8 by omega)]
        by_cases h31 : i < 31
        · have hhi := congrArg (fun v => v.getLsbD (i - 24 + 1)) (eqs.o_dat_dhi_eq (t₀ + k))
          simp only [BitVec.getLsbD_extractLsb', show i - 24 + 1 < 8 by omega,
                     show 24 + (i - 24 + 1) = i + 1 by omega, decide_true, Bool.true_and] at hhi
          simp [show i - 24 < 7 by omega, h31, hhi]
        · have hi31 : i = 31 := by omega
          subst hi31; simp
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hDhi hDlo
      by_cases h24 : i < 24
      · have h := congrArg (fun v => v.getLsbD i) hDlo
        rw [← eqs.o_dat_dlo_eq (t₀ + k + 1), ← eqs.o_dat_dlo_eq (t₀ + k)] at h
        simpa [BitVec.getLsbD_extractLsb', h24] using h
      · have h := congrArg (fun v => v.getLsbD (i - 24)) hDhi
        rw [← eqs.o_dat_dhi_eq (t₀ + k + 1), ← eqs.o_dat_dhi_eq (t₀ + k)] at h
        simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega] using h
  let M := 8 * (4 - lsb.toNat)
  have hMle : M ≤ 32 := by have := lsb.isLt; omega
  have hShiftM : ∀ j < M,
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j + 1) =
        shiftInMsb (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j))
          (serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + j)) := by
    intro j hj
    have hs := hStep j (by omega)
    have hlt : lsb.toNat + j / 8 < 4 := by omega
    simpa [hlt] using hs
  have hHoldAfter : ∀ n, M + n ≤ 32 →
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + (M + n)) =
        serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + M) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hStep (M + n) (by omega)
      have hge : ¬ (lsb.toNat + (M + n) / 8 < 4) := by omega
      rw [show t₀ + (M + (n + 1)) = t₀ + (M + n) + 1 by omega, hs]
      simp only [hge, ↓reduceIte]
      apply ih (by omega)
  have hAt32 : serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32) =
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + M) := by
    have h := hHoldAfter (32 - M) (by omega)
    rwa [show M + (32 - M) = 32 by omega] at h
  intro j hj
  rw [hAt32]
  have hRun := shiftInMsb_run (by omega)
    (serv_bufreg2_m.portSig env "o_dat" 32) (serv_bufreg2_m.portSig env "o_op_b" 1)
    t₀ M hMle hShiftM (8 * lsb.toNat + j) (by have := lsb.isLt; omega)
  have hge : ¬ (8 * lsb.toNat + j + M < 32) := by have := lsb.isLt; omega
  have hidx : 8 * lsb.toNat + j + M - 32 = j := by have := lsb.isLt; omega
  rw [hRun]
  simp only [hge, ↓reduceIte, hidx]
  have hopb : serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + j) = BitVec.ofBool (rs2.getLsbD j) := by
    rw [eqs.o_op_b_eq (t₀ + j), hSel j (by omega), hRs2 j (by omega)]; simp
  rw [hopb, bv1_ofBool_getLsbD0']

/-- Downcounter full 32-cycle `o_sh_done` theorem for left shifts (`SLL`/`SLLI`):
    starting from `dhi[5:0] t₁ = shamt.zeroExtend 6` in downcounter mode (`i_shift_op = 1, i_init = 0, i_load = 0`),
    for ALL `k < 32`, `o_sh_done (t₁ + k) = BitVec.ofBool (shamt.toNat ≤ k)`! -/
theorem serv_bufreg2_left_shift_done {env : NetEnv} (hv : serv_bufreg2_m.valid env)
    (t₁ : Nat) (shamt : BitVec 5)
    (hInitC : (serv_bufreg2_m.netSig env "dhi" 8 t₁).extractLsb' 0 6 = shamt.zeroExtend 6)
    (hSh    : ∀ k < 32, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₁ + k) = 1#1)
    (hInit  : ∀ k < 32, serv_bufreg2_m.portSig env "i_init" 1 (t₁ + k) = 0#1)
    (hLd    : ∀ k < 32, serv_bufreg2_m.portSig env "i_load" 1 (t₁ + k) = 0#1) :
    ∀ k < 32, serv_bufreg2_m.portSig env "o_sh_done" 1 (t₁ + k) = BitVec.ofBool (shamt.toNat ≤ k) := by
  have eqs := serv_bufreg2_equations hv
  have hCnt : ∀ k < 32, serv_bufreg2_m.netSig env "cnt_en" 1 (t₁ + k) = 1#1 := by
    intro k hk
    rw [eqs.cnt_en_eq (t₁ + k), hSh k hk, hInit k hk, show ~~~(0#1) = 1#1 from rfl,
        bv1_one_or', bv1_and_one']
  have h8ff : ∀ x : BitVec 8, x &&& 0xFF#8 = x := by
    intro x; apply BitVec.eq_of_getElem_eq; intro j hj
    have hff : (0xFF#8).getLsbD j = true := by revert j hj; decide
    simp [← BitVec.getLsbD_eq_getElem hj, hff]
  have hDhi : ∀ k < 32,
      (serv_bufreg2_m.netSig env "dhi" 8 (t₁ + k)).extractLsb' 0 6 =
        shamt.zeroExtend 6 - BitVec.ofNat 6 k := by
    intro k hk
    induction k with
    | zero => simpa using hInitC
    | succ k ih =>
      have hPrev := ih (by omega)
      have hd := eqs.dhi_nxt (t₁ + k)
      rw [hCnt k (by omega), hLd k (by omega), eqs.dat_shamt_eq (t₁ + k), hCnt k (by omega)] at hd
      simp only [bv1_or_one', bv1_or_zero', beq_self_eq_true, ↓reduceIte,
                 show (0#1 == 1#1) = false from rfl, Bool.false_eq_true,
                 show ~~~(1#1) = 0#1 from rfl, bv1_and_zero', h8ff] at hd
      rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, hd]
      have hSub : ((serv_bufreg2_m.portSig env "o_op_b" 1 (t₁ + k) ++
                    BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 (t₁ + k)).getLsbD 7) ++
                    ((serv_bufreg2_m.netSig env "dhi" 8 (t₁ + k)).extractLsb' 0 6 - 1#6))).extractLsb' 0 6 =
          (serv_bufreg2_m.netSig env "dhi" 8 (t₁ + k)).extractLsb' 0 6 - 1#6 := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
        simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
                   Bool.true_and, Nat.zero_add, ↓reduceIte]
      rw [hSub, hPrev, BitVec.ofNat_add]
      have hSubAssoc : ∀ a b : BitVec 6, a - b - 1#6 = a - (b + 1#6) := by
        intro a b; apply BitVec.eq_of_toNat_eq
        have ha := a.isLt; have hb := b.isLt
        simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
      apply hSubAssoc
  intro k hk
  rw [eqs.o_sh_done_eq (t₁ + k), eqs.dat_shamt_eq (t₁ + k), hCnt k hk]
  simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_append, show (5 : Nat) < 6 by omega]
  rw [hDhi k hk]
  congr 1
  have hCheck : ∀ (s : BitVec 5) (k : Nat), k < 32 →
      ((s.zeroExtend 6 - BitVec.ofNat 6 k - 1#6).getLsbD 5) = decide (s.toNat ≤ k) := by
    decide
  apply hCheck shamt k hk

/-- Stage-2 left-shift output theorem for `serv_bufreg_m`:
    when `i_init = 0` and `i_en (t₁ + k) = BitVec.ofBool (shamt.toNat ≤ k)` for `k < 32`,
    `o_q (t₁ + k)` streams bit `k` of `(data t₁) <<< shamt.toNat`! -/
theorem serv_bufreg_left_shift_out {env : NetEnv} (hv : serv_bufreg_m.valid env)
    (t₁ : Nat) (shamt : BitVec 5)
    (hInit : ∀ k < 32, serv_bufreg_m.portSig env "i_init" 1 (t₁ + k) = 0#1)
    (hEn   : ∀ k < 32, serv_bufreg_m.portSig env "i_en" 1 (t₁ + k) = BitVec.ofBool (shamt.toNat ≤ k)) :
    ∀ k < 32, serv_bufreg_m.portSig env "o_q" 1 (t₁ + k) =
      BitVec.ofBool (((serv_bufreg_m.netSig env "data" 32 t₁) <<< shamt.toNat).getLsbD k) := by
  have eqs := serv_bufreg_equations hv
  have hHold : ∀ k ≤ shamt.toNat,
      serv_bufreg_m.netSig env "data" 32 (t₁ + k) = serv_bufreg_m.netSig env "data" 32 t₁ := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk32 : k < 32 := by have := shamt.isLt; omega
      have hEn0 : serv_bufreg_m.portSig env "i_en" 1 (t₁ + k) = 0#1 := by
        rw [hEn k hk32]; simp [show ¬ (shamt.toNat ≤ k) by omega]
      have hHi := eqs.data_hi_nxt (t₁ + k)
      have hLo := eqs.data_lo_nxt (t₁ + k)
      rw [hEn0] at hHi
      rw [hInit k hk32, hEn0] at hLo
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hHi hLo
      rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, ← ih (by omega)]
      by_cases h2 : i < 2
      · have h := congrArg (fun v => v.getLsbD i) hLo
        simpa [BitVec.getLsbD_extractLsb', h2] using h
      · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi
        simpa [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega] using h
  -- For `k ≥ shamt`, `data` shifts right by 1 each cycle from `t₁ + shamt.toNat`.
  let inp := fun t =>
    BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 31) &&&
      serv_bufreg_m.portSig env "i_sh_signed" 1 t
  have hStep : ∀ j < 32 - shamt.toNat,
      serv_bufreg_m.netSig env "data" 32 ((t₁ + shamt.toNat) + j + 1) =
        shiftInMsb (serv_bufreg_m.netSig env "data" 32 ((t₁ + shamt.toNat) + j))
          (inp ((t₁ + shamt.toNat) + j)) := by
    intro j hj
    have hkj : shamt.toNat + j < 32 := by omega
    have hEn1 : serv_bufreg_m.portSig env "i_en" 1 (t₁ + (shamt.toNat + j)) = 1#1 := by
      rw [hEn (shamt.toNat + j) hkj]; simp [show shamt.toNat ≤ shamt.toNat + j by omega]
    have hHi := eqs.data_hi_nxt (t₁ + shamt.toNat + j)
    have hLo := eqs.data_lo_nxt (t₁ + shamt.toNat + j)
    rw [show t₁ + shamt.toNat + j = t₁ + (shamt.toNat + j) by omega] at hHi hLo ⊢
    rw [hEn1, hInit (shamt.toNat + j) hkj] at hHi hLo
    simp only [beq_self_eq_true, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hHi hLo
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
        shiftInMsb_getLsbD' (by omega) _ _ hi]
    by_cases h2 : i < 2
    · have h := congrArg (fun v => v.getLsbD i) hLo
      simp only [BitVec.getLsbD_extractLsb', h2, decide_true, Bool.true_and, Nat.zero_add] at h
      rw [h, shiftInMsb_getLsbD' (by omega) _ _ h2]
      simp only [show i < 31 by omega, ↓reduceIte]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD0']
    · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi
      simp only [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega,
                 decide_true, Bool.true_and] at h
      rw [h, shiftInMsb_getLsbD' (by omega) _ _ (show i - 2 < 30 by omega)]
      by_cases h31 : i < 31
      · simp [BitVec.getLsbD_extractLsb', show i - 2 < 29 by omega, show i - 2 + 1 < 30 by omega,
              h31, show 2 + (i - 2 + 1) = i + 1 by omega]
      · have hi31 : i = 31 := by omega
        subst hi31; simp [inp]
  intro k hk
  rw [eqs.o_q_eq (t₁ + k), hEn k hk, BitVec.getLsbD_shiftLeft]
  by_cases hlt : k < shamt.toNat
  · have hge : ¬ (shamt.toNat ≤ k) := by omega
    simp [hge, hlt]
  · have hge : shamt.toNat ≤ k := by omega
    have h1 : BitVec.ofBool (shamt.toNat ≤ k) = 1#1 := by simp [hge]
    rw [h1, bv1_and_one']
    have hj : k - shamt.toNat < 32 - shamt.toNat := by omega
    have hRun := shiftInMsb_run_lsb0 (by omega)
      (serv_bufreg_m.netSig env "data" 32) inp (t₁ + shamt.toNat) (k - shamt.toNat) (by omega)
      (fun j hj' => hStep j (by omega))
    rw [show t₁ + shamt.toNat + (k - shamt.toNat) = t₁ + k by omega,
        hHold shamt.toNat (Nat.le_refl _)] at hRun
    rw [hRun]
    simp [hlt, hk]

/-- Short right-shift helper for `serv_bufreg_m`: shifting `s` cycles (`s < 32`) with `i_en = 1, i_init = 0`
    updates `data (t₁ + s)` to `sshiftRight` / `ushiftRight` by `s`! -/
theorem serv_bufreg_right_shift_n {env : NetEnv} (hv : serv_bufreg_m.valid env)
    (t₁ s : Nat) (hs : s ≤ 32) (shSigned : Bool)
    (hEn   : ∀ j < s, serv_bufreg_m.portSig env "i_en" 1 (t₁ + j) = 1#1)
    (hInit : ∀ j < s, serv_bufreg_m.portSig env "i_init" 1 (t₁ + j) = 0#1)
    (hSgn  : ∀ j < s, serv_bufreg_m.portSig env "i_sh_signed" 1 (t₁ + j) = BitVec.ofBool shSigned) :
    serv_bufreg_m.netSig env "data" 32 (t₁ + s) =
      if shSigned then (serv_bufreg_m.netSig env "data" 32 t₁).sshiftRight s
      else (serv_bufreg_m.netSig env "data" 32 t₁) >>> s := by
  have eqs := serv_bufreg_equations hv
  induction s with
  | zero => cases shSigned <;> simp
  | succ s ih =>
    have hPrev := ih (by omega) (fun j hj => hEn j (by omega)) (fun j hj => hInit j (by omega))
      (fun j hj => hSgn j (by omega))
    have hHi := eqs.data_hi_nxt (t₁ + s)
    have hLo := eqs.data_lo_nxt (t₁ + s)
    rw [hEn s (by omega), hInit s (by omega), hSgn s (by omega)] at hHi
    rw [hEn s (by omega), hInit s (by omega)] at hLo
    simp only [beq_self_eq_true, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hHi hLo
    rw [show t₁ + (s + 1) = t₁ + s + 1 by omega]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    have hBit : (serv_bufreg_m.netSig env "data" 32 (t₁ + s + 1)).getLsbD i =
        if i < 31 then (serv_bufreg_m.netSig env "data" 32 (t₁ + s)).getLsbD (i + 1)
        else (serv_bufreg_m.netSig env "data" 32 (t₁ + s)).getLsbD 31 && shSigned := by
      by_cases h2 : i < 2
      · have h := congrArg (fun v => v.getLsbD i) hLo
        simp only [BitVec.getLsbD_extractLsb', h2, decide_true, Bool.true_and, Nat.zero_add] at h
        rw [h, shiftInMsb_getLsbD' (by omega) _ _ h2]
        simp only [show i < 31 by omega, ↓reduceIte]
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD0']
      · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi
        simp only [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega,
                   decide_true, Bool.true_and] at h
        rw [h, shiftInMsb_getLsbD' (by omega) _ _ (show i - 2 < 30 by omega)]
        by_cases h31 : i < 31
        · simp [BitVec.getLsbD_extractLsb', show i - 2 < 29 by omega, show i - 2 + 1 < 30 by omega,
                h31, show 2 + (i - 2 + 1) = i + 1 by omega]
        · have hi31 : i = 31 := by omega
          subst hi31; simp [bv1_ofBool_and', bv1_ofBool_getLsbD0']
    rw [hBit, hPrev]
    cases shSigned with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, BitVec.getLsbD_ushiftRight]
      by_cases h31 : i < 31
      · simp [h31, show s + (i + 1) = s + 1 + i by omega]
      · have hi31 : i = 31 := by omega
        subst hi31
        simp only [show ¬ (31 < 31) by omega, ↓reduceIte]
        symm; apply bv_getLsbD_oob' _ (by omega)
    | true =>
      simp only [↓reduceIte, Bool.and_true, BitVec.getLsbD_sshiftRight]
      by_cases h31 : i < 31
      · have h31n : ¬ (31 ≤ i) := by omega
        have h32n : ¬ (32 ≤ i) := by omega
        simp only [h31, ↓reduceIte, BitVec.getLsbD_sshiftRight, h31n, h32n]
        by_cases hlt : i + (s + 1) < 32
        · simp [h31, show s + (i + 1) < 32 by omega, show s + 1 + i < 32 by omega,
                show s + (i + 1) = s + 1 + i by omega]
        · simp [h31, show ¬ (s + (i + 1) < 32) by omega, show ¬ (s + 1 + i < 32) by omega]
      · have hi31 : i = 31 := by omega
        subst hi31
        simp only [show ¬ (31 < 31) by omega, ↓reduceIte, BitVec.getLsbD_sshiftRight]
        cases s with
        | zero => simp [BitVec.msb_eq_getLsbD_last]
        | succ s' =>
          simp [show ¬ (s' + 1 + 31 < 32) by omega, show ¬ (s' + 1 + 1 + 31 < 32) by omega]

/-! ### Pure Semantic Bridge Lemmas (`ServSubmodules` ↔ `GeneralizedRV32ISpec`) -/

theorem loadSel_eq_rvByteSel (op : LoadOp) (addr : BitVec 32) :
    let lsb := addr.extractLsb' 0 2
    let word := match op with | .lw => true | _ => false
    let half := match op with | .lh | .lhu => true | _ => false
    loadSel op addr = rvByteSel word half lsb := by
  cases op <;> simp [loadSel, rvByteSel]

theorem storeSel_eq_rvByteSel (op : StoreOp) (addr : BitVec 32) :
    let lsb := addr.extractLsb' 0 2
    let word := match op with | .sw => true | _ => false
    let half := match op with | .sh => true | _ => false
    (storeFormat op addr 0#32).2 = rvByteSel word half lsb := by
  cases op <;> simp [storeFormat, rvByteSel]

theorem loadExtract_eq_rvLoadExt (op : LoadOp) (addr word : BitVec 32)
    (hAln : (op = .lw → addr.extractLsb' 0 2 = 0#2)) :
    let lsb := addr.extractLsb' 0 2
    let isW := match op with | .lw => true | _ => false
    let isH := match op with | .lh | .lhu => true | _ => false
    let isS := match op with | .lb | .lh | .lw => true | _ => false
    loadExtract op addr word = rvLoadExt isW isH isS lsb word := by
  cases op with
  | lw =>
    have h0 := hAln rfl
    simp [loadExtract, rvLoadExt, h0]
  | lb | lbu | lh | lhu =>
    simp only [loadExtract, rvLoadExt, Bool.false_eq_true, ↓reduceIte]
    rfl

private theorem maskBytes_getLsbD (w : BitVec 32) (sel : BitVec 4) {i : Nat} (hi : i < 32) :
    (maskBytes w sel).getLsbD i = (w.getLsbD i && sel.getLsbD (i / 8)) := by
  unfold maskBytes
  by_cases h0 : i < 8
  · simp only [BitVec.getLsbD_append, h0, ↓reduceIte, show i / 8 = 0 by omega]
    cases sel.getLsbD 0 <;> simp [BitVec.getLsbD_extractLsb', h0]
  · by_cases h1 : i < 16
    · simp only [BitVec.getLsbD_append, h0, show i - 8 < 8 by omega, ↓reduceIte, show i / 8 = 1 by omega]
      cases sel.getLsbD 1 <;> simp [BitVec.getLsbD_extractLsb', show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega]
    · by_cases h2 : i < 24
      · simp only [BitVec.getLsbD_append, h0, show ¬ (i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
                   ↓reduceIte, show i / 8 = 2 by omega]
        cases sel.getLsbD 2 <;> simp [BitVec.getLsbD_extractLsb', show i - 8 - 8 < 8 by omega, show 16 + (i - 8 - 8) = i by omega]
      · simp only [BitVec.getLsbD_append, h0, show ¬ (i - 8 < 8) by omega, show ¬ (i - 8 - 8 < 8) by omega,
                   ↓reduceIte, show i / 8 = 3 by omega]
        cases sel.getLsbD 3 <;> simp [BitVec.getLsbD_extractLsb', show i - 8 - 8 - 8 < 8 by omega, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem maskBytes_eq_and (w : BitVec 32) (sel : BitVec 4) (mask : BitVec 32)
    (h : ∀ i < 32, sel.getLsbD (i / 8) = mask.getLsbD i) :
    maskBytes w sel = w &&& mask := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      maskBytes_getLsbD w sel hi, BitVec.getLsbD_and, h i hi]

private theorem maskBytes_0xF (w : BitVec 32) : maskBytes w 0xF#4 = w := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  have h1 : (0xF#4).getLsbD (i / 8) = true := by revert i hi; decide
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, maskBytes_getLsbD w 0xF#4 hi, h1, Bool.and_true]
private theorem maskBytes_0x3 (w : BitVec 32) : maskBytes w (0x3#4 <<< 0) = w &&& 0xFFFF#32 :=
  maskBytes_eq_and w _ _ (by decide)
private theorem maskBytes_0xC (w : BitVec 32) : maskBytes w (0x3#4 <<< 2) = w &&& 0xFFFF0000#32 :=
  maskBytes_eq_and w _ _ (by decide)
private theorem maskBytes_0x1 (w : BitVec 32) : maskBytes w (0x1#4 <<< 0) = w &&& 0xFF#32 :=
  maskBytes_eq_and w _ _ (by decide)
private theorem maskBytes_0x2 (w : BitVec 32) : maskBytes w (0x1#4 <<< 1) = w &&& 0xFF00#32 :=
  maskBytes_eq_and w _ _ (by decide)
private theorem maskBytes_0x4 (w : BitVec 32) : maskBytes w (0x1#4 <<< 2) = w &&& 0xFF0000#32 :=
  maskBytes_eq_and w _ _ (by decide)
private theorem maskBytes_0x8 (w : BitVec 32) : maskBytes w (0x1#4 <<< 3) = w &&& 0xFF000000#32 :=
  maskBytes_eq_and w _ _ (by decide)

theorem maskBytes_store_eq (op : StoreOp) (addr rs2 dat : BitVec 32)
    (hAln : (op = .sw → addr.extractLsb' 0 2 = 0#2) ∧
            (op = .sh → (addr.extractLsb' 0 2).getLsbD 0 = false))
    (hDat : ∀ j < 8 * (4 - (addr.extractLsb' 0 2).toNat),
              dat.getLsbD (8 * (addr.extractLsb' 0 2).toNat + j) = rs2.getLsbD j) :
    maskBytes dat (storeFormat op addr rs2).2 = (storeFormat op addr rs2).1 := by
  let lsb := addr.extractLsb' 0 2
  have hLsbLt : lsb.toNat < 4 := lsb.isLt
  have hDat' : ∀ j < 8 * (4 - lsb.toNat), dat.getLsbD (8 * lsb.toNat + j) = rs2.getLsbD j := hDat
  cases op with
  | sw =>
    have h0 : lsb = 0#2 := hAln.1 rfl
    simp only [storeFormat, maskBytes_0xF]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    have hd := hDat' i (by simp [h0]; omega)
    simp only [h0, BitVec.toNat_ofNat, Nat.zero_mod, Nat.mul_zero, Nat.zero_add] at hd
    assumption
  | sh =>
    have hEven : lsb.getLsbD 0 = false := hAln.2 rfl
    have hCases : lsb.toNat = 0 ∨ lsb.toNat = 2 := by
      have : ∀ x : BitVec 2, x.getLsbD 0 = false → x.toNat = 0 ∨ x.toNat = 2 := by decide
      apply this lsb hEven
    simp only [storeFormat]
    change maskBytes dat (0x3#4 <<< lsb.toNat) = (rs2 &&& 0xFFFF#32) <<< (8 * lsb.toNat)
    rcases hCases with h0 | h2
    · rw [h0, maskBytes_0x3]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.getLsbD_and]
      by_cases h16 : i < 16
      · have hd := hDat' i (by omega)
        simp only [h0, Nat.mul_zero, Nat.zero_add] at hd
        rw [hd]
      · have h0b : (0xFFFF#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 32, 16 ≤ k → (0xFFFF#32 : BitVec 32).getLsbD k = false := by decide
          apply this i hi (by omega)
        simp [h0b]
    · rw [h2, maskBytes_0xC]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h16 : i < 16
      · have h0b : (0xFFFF0000#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 16, (0xFFFF0000#32 : BitVec 32).getLsbD k = false := by decide
          apply this i h16
        simp [h0b, show ¬ (16 ≤ i) by omega]
      · have h1b : (0xFFFF0000#32 : BitVec 32).getLsbD i = true := by
          have : ∀ k < 32, 16 ≤ k → (0xFFFF0000#32 : BitVec 32).getLsbD k = true := by decide
          apply this i hi (by omega)
        have h1b' : (0xFFFF#32 : BitVec 32).getLsbD (i - 16) = true := by
          have : ∀ k < 16, (0xFFFF#32 : BitVec 32).getLsbD k = true := by decide
          apply this (i - 16) (by omega)
        have hd := hDat' (i - 16) (by omega)
        simp only [h2, show 8 * 2 + (i - 16) = i by omega] at hd
        simp [h1b, h1b', show 16 ≤ i by omega, hd]
  | sb =>
    simp only [storeFormat]
    change maskBytes dat (0x1#4 <<< lsb.toNat) = (rs2 &&& 0xFF#32) <<< (8 * lsb.toNat)
    rcases (by omega : lsb.toNat = 0 ∨ lsb.toNat = 1 ∨ lsb.toNat = 2 ∨ lsb.toNat = 3) with
      h0 | h1 | h2 | h3
    · rw [h0, maskBytes_0x1]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [Nat.mul_zero, BitVec.shiftLeft_zero, BitVec.getLsbD_and]
      by_cases h8 : i < 8
      · have hd := hDat' i (by omega)
        simp only [h0, Nat.mul_zero, Nat.zero_add] at hd; rw [hd]
      · have h0b : (0xFF#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 32, 8 ≤ k → (0xFF#32 : BitVec 32).getLsbD k = false := by decide
          apply this i hi (by omega)
        simp [h0b]
    · rw [h1, maskBytes_0x2]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hRng : 8 ≤ i ∧ i < 16
      · have h1b : (0xFF00#32 : BitVec 32).getLsbD i = true := by
          have : ∀ k < 16, 8 ≤ k → (0xFF00#32 : BitVec 32).getLsbD k = true := by decide
          apply this i hRng.2 hRng.1
        have h1b' : (0xFF#32 : BitVec 32).getLsbD (i - 8) = true := by
          have : ∀ k < 8, (0xFF#32 : BitVec 32).getLsbD k = true := by decide
          apply this (i - 8) (by omega)
        have hd := hDat' (i - 8) (by omega)
        simp only [h1, show 8 * 1 + (i - 8) = i by omega] at hd
        simp [h1b, h1b', hRng.1, hd]
      · have h0b : (0xFF00#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 32, ¬(8 ≤ k ∧ k < 16) → (0xFF00#32 : BitVec 32).getLsbD k = false := by decide
          apply this i hi hRng
        by_cases h8 : 8 ≤ i
        · have h0b' : (0xFF#32 : BitVec 32).getLsbD (i - 8) = false := by
            have : ∀ k < 32, 8 ≤ k → (0xFF#32 : BitVec 32).getLsbD k = false := by decide
            apply this (i - 8) (by omega) (by omega)
          simp [h0b, h8, h0b']
        · simp [h0b, h8]
    · rw [h2, maskBytes_0x4]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hRng : 16 ≤ i ∧ i < 24
      · have h1b : (0xFF0000#32 : BitVec 32).getLsbD i = true := by
          have : ∀ k < 24, 16 ≤ k → (0xFF0000#32 : BitVec 32).getLsbD k = true := by decide
          apply this i hRng.2 hRng.1
        have h1b' : (0xFF#32 : BitVec 32).getLsbD (i - 16) = true := by
          have : ∀ k < 8, (0xFF#32 : BitVec 32).getLsbD k = true := by decide
          apply this (i - 16) (by omega)
        have hd := hDat' (i - 16) (by omega)
        simp only [h2, show 8 * 2 + (i - 16) = i by omega] at hd
        simp [h1b, h1b', hRng.1, hd]
      · have h0b : (0xFF0000#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 32, ¬(16 ≤ k ∧ k < 24) → (0xFF0000#32 : BitVec 32).getLsbD k = false := by decide
          apply this i hi hRng
        by_cases h16 : 16 ≤ i
        · have h0b' : (0xFF#32 : BitVec 32).getLsbD (i - 16) = false := by
            have : ∀ k < 32, 8 ≤ k → (0xFF#32 : BitVec 32).getLsbD k = false := by decide
            apply this (i - 16) (by omega) (by omega)
          simp [h0b, h16, h0b']
        · simp [h0b, h16]
    · rw [h3, maskBytes_0x8]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases h24 : 24 ≤ i
      · have h1b : (0xFF000000#32 : BitVec 32).getLsbD i = true := by
          have : ∀ k < 32, 24 ≤ k → (0xFF000000#32 : BitVec 32).getLsbD k = true := by decide
          apply this i hi h24
        have h1b' : (0xFF#32 : BitVec 32).getLsbD (i - 24) = true := by
          have : ∀ k < 8, (0xFF#32 : BitVec 32).getLsbD k = true := by decide
          apply this (i - 24) (by omega)
        have hd := hDat' (i - 24) (by omega)
        simp only [h3, show 8 * 3 + (i - 24) = i by omega] at hd
        simp [h1b, h1b', h24, hd]
      · have h0b : (0xFF000000#32 : BitVec 32).getLsbD i = false := by
          have : ∀ k < 24, (0xFF000000#32 : BitVec 32).getLsbD k = false := by decide
          apply this i (by omega)
        simp [h0b, h24]

end CoreHelpers

/-! ## Part 3: Compositional Instruction-Step Verification (All 37 Pure-RV32I Instructions) -/

section CoreExecution

/-- Architectural fetch-boundary invariant for the coupled `(serv_top, servRFSpec)` core
    at hardware cycle `t ≥ 1`. -/
structure AtFetch (c : ServTopHierState) (rf : ServRFModelState) (t : Nat)
    (arch : RV32IState) : Prop where
  t_ge1     : 1 ≤ t
  pc_even   : arch.pc.getLsbD 0 = false
  x0_zero   : arch.regs ⟨0, by omega⟩ = 0#32
  ibus_adr  : c.o_ibus_adr t = arch.pc
  ibus_cyc  : serv_state_m.netSig c.state "ibus_cyc" 1 t = 1#1
  init_done : serv_state_m.netSig c.state "init_done" 1 t = 0#1
  ctrl_jump : serv_state_m.portSig c.state "o_ctrl_jump" 1 t = 0#1
  cnt_r     : serv_state_m.netSig c.state "cnt_r" 4 t = 0#4
  o_cnt     : serv_state_m.netSig c.state "o_cnt" 3 t = 0#3
  rreq_r    : rf.rreqR t = 0#1
  regs_eq   : rfRegsFin rf t = arch.regs

/-- Immediate bus & idle-state consequences of `AtFetch`. -/
theorem atFetch_outputs {c : ServTopHierState} {rf : ServRFModelState} {t : Nat}
    {arch : RV32IState} (hc : c.valid) (hEnv : ServRV32IEnv c)
    (hf : AtFetch c rf t arch) :
    c.o_ibus_cyc t = 1#1 ∧
    c.o_dbus_cyc t = 0#1 ∧
    serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 ∧
    c.o_wen0 t = 0#1 ∧
    c.o_wen1 t = 0#1 ∧
    c.i_dbus_ack t = 0#1 := by
  have stEqs := serv_state_equations hc.state_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hRst0 : c.i_rst t = 0#1 := hEnv.rst_after t hf.t_ge1
  have hIbus : c.o_ibus_cyc t = 1#1 := by
    simp only [ServTopHierState.o_ibus_cyc]
    rw [stEqs.o_ibus_cyc_eq t, hf.ibus_cyc, hc.wiring.st_i_rst t, hRst0]; decide
  have hDbus : c.o_dbus_cyc t = 0#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq t, hf.init_done, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
  have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 := by
    rw [stEqs.o_cnt_en_eq t, hf.cnt_r]; rfl
  have hWen0 : c.o_wen0 t = 0#1 := by
    simp only [ServTopHierState.o_wen0]
    rw [rfIfEqs.o_wen0_eq t, hc.wiring.rf_i_cnt_en t, hCntEn, BitVec.zero_and]
  have hWen1 : c.o_wen1 t = 0#1 := by
    simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq t
  have hDack : c.i_dbus_ack t = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.dbus_ack_cyc t hf.t_ge1 h1
    rw [hDbus] at hc1; cases hc1
  refine ⟨hIbus, hDbus, hCntEn, hWen0, hWen1, hDack⟩

/-- **Reset-to-Fetch Theorem (`serv_reset_atFetch`):**
    After the 1-cycle synchronous reset pulse at cycle `0` (`i_rst 0 = 1#1`), hardware cycle `1`
    cleanly satisfies `AtFetch` at `pc = 0#32` and `regs = rfRegsFin rf 1` (with `x0 = 0#32`),
    with ZERO assumptions on unresetted power-on register values at cycle `0`! -/
theorem serv_reset_atFetch {c : ServTopHierState} {rf : ServRFModelState}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf) (hEnv : ServRV32IEnv c) :
    AtFetch c rf 1 { pc := 0#32, regs := rfRegsFin rf 1 } := by
  have hCtrl := serv_ctrl_reset hc.ctrl_v 0 (by rw [hc.wiring.ctrl_i_rst 0, hEnv.rst_zero])
  have hSt := (serv_state_reset_fetch_spec hc.state_v).1 0 (by rw [hc.wiring.st_i_rst 0, hEnv.rst_zero])
  have hrNext := hrf.2.2.2.1
  have hRreq1 : rf.rreqR 1 = 0#1 := by
    simpa [hConn.i_rst_eq, hEnv.rst_zero] using hrNext 0
  refine ⟨by omega, by simp, by simpa [rfRegsFin] using servRFModel_x0_zero hrf 1,
          hCtrl, hSt.1, hSt.2.1, hSt.2.2.1,
          hSt.2.2.2.1, hSt.2.2.2.2.1, hRreq1, rfl⟩

/-- **Fetch Wait-Cycle Step (`serv_fetch_wait_step`):**
    While `i_ibus_ack t = 0#1`, `AtFetch c rf t arch` advances unchanged to `t + 1`. -/
theorem serv_fetch_wait_step {c : ServTopHierState} {rf : ServRFModelState} {t : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf t arch) (hNoAck : c.i_ibus_ack t = 0#1) :
    AtFetch c rf (t + 1) arch := by
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have ⟨_, _, hCntEn, hWen0, hWen1, hDack⟩ := atFetch_outputs hc hEnv hf
  have hRst0 : c.i_rst t = 0#1 := hEnv.rst_after t hf.t_ge1
  have hDone0 : serv_state_m.portSig c.state "o_cnt_done" 1 t = 0#1 := by
    rw [stEqs.o_cnt_done_eq t, hf.cnt_r]; simp [bv1_and_zero']
  have hPcEn0 : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 t = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq t, hCntEn, BitVec.zero_and]
  have hWreq0 : c.o_rf_wreq t = 0#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq t, stEqs.last_init_eq t, hDone0, BitVec.zero_and, hf.init_done,
        hc.wiring.st_i_dbus_ack t, hDack]
    rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 t) with h | h <;>
      simp [h, bv1_and_zero', bv1_or_zero']
  have hRdy0 : c.i_rf_ready t = 0#1 := by
    rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
    rw [hf.rreq_r, hConn.i_wreq_eq, hWreq0]; rfl
  have hRreq0 : c.o_rf_rreq t = 0#1 := by
    simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq t, hc.wiring.st_i_ibus_ack t, hNoAck]
  have hAdr : c.o_ibus_adr (t + 1) = arch.pc := by
    simp only [ServTopHierState.o_ibus_adr]
    rw [ctrlEqs.o_ibus_adr_nxt t, hc.wiring.ctrl_i_rst t, hRst0, hc.wiring.ctrl_i_pc_en t, hPcEn0]
    simpa using hf.ibus_adr
  have hIbus : serv_state_m.netSig c.state "ibus_cyc" 1 (t + 1) = 1#1 := by
    rw [stEqs.ibus_cyc_nxt t, hc.wiring.st_i_ibus_ack t, hNoAck, hDone0, hc.wiring.st_i_rst t, hRst0]
    simpa using hf.ibus_cyc
  have hId : serv_state_m.netSig c.state "init_done" 1 (t + 1) = 0#1 := by
    rw [stEqs.init_done_nxt t, hc.wiring.st_i_rst t, hRst0, hDone0]
    simpa using hf.init_done
  have hJmp : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t + 1) = 0#1 := by
    rw [stEqs.o_ctrl_jump_nxt t, hc.wiring.st_i_rst t, hRst0, hDone0]
    simpa using hf.ctrl_jump
  have hCntR : serv_state_m.netSig c.state "cnt_r" 4 (t + 1) = 0#4 := by
    rw [stEqs.cnt_r_nxt t, hc.wiring.st_i_rst t, hRst0, hf.cnt_r, hc.wiring.st_i_rf_ready t, hRdy0]
    simp [shiftInLsb, bv1_and_zero', bv1_or_zero']
  have hCnt : serv_state_m.netSig c.state "o_cnt" 3 (t + 1) = 0#3 := by
    rw [stEqs.o_cnt_nxt t, hc.wiring.st_i_rst t, hRst0, hf.cnt_r, hf.o_cnt]
    decide
  obtain ⟨_, _, _, hrNext, _, hregsNext⟩ := hrf
  have hRreq1 : rf.rreqR (t + 1) = 0#1 := by
    rw [hrNext t, hConn.i_rst_eq, hRst0, hConn.i_rreq_eq, hRreq0]; rfl
  have hRegs1 : rfRegsFin rf (t + 1) = arch.regs := by
    rw [← hf.regs_eq]; funext i
    simp only [rfRegsFin, hregsNext t, hConn.i_wen0_eq, hWen0, hConn.i_wen1_eq, hWen1,
               rfStep, rfWritePort]
    simp
  refine ⟨by omega, hf.pc_even, hf.x0_zero, hAdr, hIbus, hId, hJmp, hCntR, hCnt, hRreq1, hRegs1⟩

/-- Post-`i_ibus_ack` settle bundle at `T + 1` (RF-ready settle cycle) and `T + 2` (Stage-1 start). -/
structure PostSettle (c : ServTopHierState) (rf : ServRFModelState) (T : Nat)
    (arch : RV32IState) (insn : BitVec 32) : Prop where
  ibus_cyc1   : c.o_ibus_cyc (T + 1) = 0#1
  dbus_cyc1   : c.o_dbus_cyc (T + 1) = 0#1
  iack1       : c.i_ibus_ack (T + 1) = 0#1
  dack1       : c.i_dbus_ack (T + 1) = 0#1
  cnt_en1     : serv_state_m.portSig c.state "o_cnt_en" 1 (T + 1) = 0#1
  rf_ready1   : rf.o_ready (T + 1) = 1#1
  dec1        : servDecodeOutputs c.decode (T + 1) = rv32iDecodeInsn insn
  rd_addr1    : serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (T + 1) = insn.extractLsb' 7 5
  rs1_addr1   : serv_immdec_m.portSig c.immdec "o_rs1_addr" 5 (T + 1) = insn.extractLsb' 15 5
  rs2_addr1   : serv_immdec_m.portSig c.immdec "o_rs2_addr" 5 (T + 1) = insn.extractLsb' 20 5
  -- Start of Stage 1 (or sole stage) at `T + 2`:
  ibus_adr2   : c.o_ibus_adr (T + 2) = arch.pc
  ibus_cyc2   : serv_state_m.netSig c.state "ibus_cyc" 1 (T + 2) = 0#1
  init_done2  : serv_state_m.netSig c.state "init_done" 1 (T + 2) = 0#1
  ctrl_jump2  : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 2) = 0#1
  cnt_r2      : serv_state_m.netSig c.state "cnt_r" 4 (T + 2) = 1#4
  o_cnt2      : serv_state_m.netSig c.state "o_cnt" 3 (T + 2) = 0#3
  rreq_r2     : rf.rreqR (T + 2) = 0#1
  regs2       : rfRegsFin rf (T + 2) = arch.regs
  alu_cy2     : serv_alu_m.netSig c.alu "add_cy_r" 1 (T + 2) = (rv32iDecodeInsn insn).alu_sub
  buf_cr2     : serv_bufreg_m.netSig c.bufreg "c_r" 1 (T + 2) = 0#1
  ctrl_cy4_2  : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (T + 2) = 0#1
  ctrl_cyoff2 : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (T + 2) = 0#1

/-- **Common Fetch-Ack Settle Lemma (`serv_settle_after_iack`):**
    Executed identically for ALL 37 RV32I instructions after `i_ibus_ack T = 1#1`. -/
theorem serv_settle_after_iack {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1) :
    PostSettle c rf T arch (c.i_ibus_rdt T) := by
  let insn := c.i_ibus_rdt T
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have aluEqs := serv_alu_equations hc.alu_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have ⟨_, _, hCntEn0, hWen0_0, hWen1_0, hDack0⟩ := atFetch_outputs hc hEnv hf
  have hRst0 : c.i_rst T = 0#1 := hEnv.rst_after T hf.t_ge1
  have hRst1 : c.i_rst (T + 1) = 0#1 := hEnv.rst_after (T + 1) (by omega)
  have hDone0 : serv_state_m.portSig c.state "o_cnt_done" 1 T = 0#1 := by
    rw [stEqs.o_cnt_done_eq T, hf.cnt_r]; simp [bv1_and_zero']
  have hPcEn0 : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 T = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq T, hCntEn0, BitVec.zero_and]
  have hWreq0 : c.o_rf_wreq T = 0#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq T, stEqs.last_init_eq T, hDone0, BitVec.zero_and, hf.init_done,
        hc.wiring.st_i_dbus_ack T, hDack0]
    rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 T) with h | h <;>
      simp [h, bv1_and_zero', bv1_or_zero']
  have hRdy0 : c.i_rf_ready T = 0#1 := by
    rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
    rw [hf.rreq_r, hConn.i_wreq_eq, hWreq0]; rfl
  -- State at `T + 1`
  have hStAck := (serv_state_reset_fetch_spec hc.state_v).2.1 T
    (by rw [hc.wiring.st_i_rst T, hRst0]) hf.cnt_r (by rw [hc.wiring.st_i_ibus_ack T, hAck])
  have hIbus1 : c.o_ibus_cyc (T + 1) = 0#1 := hStAck.2.2 (by rw [hc.wiring.st_i_rst (T + 1), hRst1])
  have hId1 : serv_state_m.netSig c.state "init_done" 1 (T + 1) = 0#1 := by
    rw [stEqs.init_done_nxt T, hc.wiring.st_i_rst T, hRst0, hDone0]; simpa using hf.init_done
  have hJmp1 : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 1) = 0#1 := by
    rw [stEqs.o_ctrl_jump_nxt T, hc.wiring.st_i_rst T, hRst0, hDone0]; simpa using hf.ctrl_jump
  have hCntR1 : serv_state_m.netSig c.state "cnt_r" 4 (T + 1) = 0#4 := by
    rw [stEqs.cnt_r_nxt T, hc.wiring.st_i_rst T, hRst0, hf.cnt_r, hc.wiring.st_i_rf_ready T, hRdy0]
    simp [shiftInLsb, bv1_and_zero', bv1_or_zero']
  have hCnt1 : serv_state_m.netSig c.state "o_cnt" 3 (T + 1) = 0#3 := by
    rw [stEqs.o_cnt_nxt T, hc.wiring.st_i_rst T, hRst0, hf.cnt_r, hf.o_cnt]; decide
  have hCntEn1 : serv_state_m.portSig c.state "o_cnt_en" 1 (T + 1) = 0#1 := by
    rw [stEqs.o_cnt_en_eq (T + 1), hCntR1]; rfl
  have hDbus1 : c.o_dbus_cyc (T + 1) = 0#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq (T + 1), hId1, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
  have hIack1 : c.i_ibus_ack (T + 1) = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.ibus_ack_cyc (T + 1) (by omega) h1; rw [hIbus1] at hc1; cases hc1
  have hDack1 : c.i_dbus_ack (T + 1) = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.dbus_ack_cyc (T + 1) (by omega) h1; rw [hDbus1] at hc1; cases hc1
  have hDone1 : serv_state_m.portSig c.state "o_cnt_done" 1 (T + 1) = 0#1 := by
    rw [stEqs.o_cnt_done_eq (T + 1), hCntR1]; simp [bv1_and_zero']
  have hPcEn1 : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (T + 1) = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq (T + 1), hCntEn1, BitVec.zero_and]
  have hBufEn1 : serv_state_m.portSig c.state "o_bufreg_en" 1 (T + 1) = 0#1 := by
    rw [stEqs.o_bufreg_en_eq (T + 1), hCntEn1, BitVec.zero_and, hId1, bv1_and_zero', BitVec.zero_and, bv1_or_zero']
  have hWen0_1 : c.o_wen0 (T + 1) = 0#1 := by
    simp only [ServTopHierState.o_wen0]
    rw [rfIfEqs.o_wen0_eq (T + 1), hc.wiring.rf_i_cnt_en (T + 1), hCntEn1, BitVec.zero_and]
  have hWen1_1 : c.o_wen1 (T + 1) = 0#1 := by
    simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq (T + 1)
  have hAdr1 : c.o_ibus_adr (T + 1) = arch.pc := by
    simp only [ServTopHierState.o_ibus_adr]
    rw [ctrlEqs.o_ibus_adr_nxt T, hc.wiring.ctrl_i_rst T, hRst0, hc.wiring.ctrl_i_pc_en T, hPcEn0]
    simpa using hf.ibus_adr
  have hDec1 : servDecodeOutputs c.decode (T + 1) = rv32iDecodeInsn insn := by
    have hd := serv_decode_rv32i_spec hc.decode_v insn T 0
      (by rw [hc.wiring.dec_i_wb_en T, hAck])
      (by rw [hc.wiring.dec_i_wb_rdt T]) (fun k hk => by omega) 0 (Nat.le_refl 0)
    simpa using hd
  have hAddr1 := serv_immdec_addr_latch hc.immdec_v insn T
    (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
  have hRdy1 : rf.o_ready (T + 1) = 1#1 :=
    servRFSpec_o_ready_of_rreq (syncValid_servRFSpec.mpr hrf) T
      (by rw [hConn.i_rreq_eq]; apply hStAck.1) (by rw [hConn.i_rst_eq, hRst0])
  have hRdy1C : c.i_rf_ready (T + 1) = 1#1 := by rw [← hConn.o_ready_eq, hRdy1]
  -- State at `T + 2`
  have hStStart := (serv_state_reset_fetch_spec hc.state_v).2.2 (T + 1)
    (by rw [hc.wiring.st_i_rst (T + 1), hRst1]) hCntR1 hCnt1
    (by rw [hc.wiring.st_i_rf_ready (T + 1), hRdy1C])
  have hAdr2 : c.o_ibus_adr (T + 2) = arch.pc := by
    simp only [ServTopHierState.o_ibus_adr, show T + 2 = T + 1 + 1 by omega]
    rw [ctrlEqs.o_ibus_adr_nxt (T + 1), hc.wiring.ctrl_i_rst (T + 1), hRst1,
        hc.wiring.ctrl_i_pc_en (T + 1), hPcEn1]
    simpa using hAdr1
  have hIbus2 : serv_state_m.netSig c.state "ibus_cyc" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, stEqs.ibus_cyc_nxt (T + 1),
        hc.wiring.st_i_ibus_ack (T + 1), hIack1, hDone1, hc.wiring.st_i_rst (T + 1), hRst1]
    simpa using hStAck.2.1
  have hId2 : serv_state_m.netSig c.state "init_done" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, stEqs.init_done_nxt (T + 1),
        hc.wiring.st_i_rst (T + 1), hRst1, hDone1]
    simpa using hId1
  have hJmp2 : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, stEqs.o_ctrl_jump_nxt (T + 1),
        hc.wiring.st_i_rst (T + 1), hRst1, hDone1]
    simpa using hJmp1
  have hrNext := hrf.2.2.2.1
  have hRreq2 : rf.rreqR (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, hrNext (T + 1), hConn.i_rst_eq, hRst1, hConn.i_rreq_eq]
    simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq (T + 1), hc.wiring.st_i_ibus_ack (T + 1), hIack1]; rfl
  have hRegs2 : rfRegsFin rf (T + 2) = arch.regs := by
    have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) T 2
      (by intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [hConn.i_wen0_eq]; simpa using hWen0_0
          · rw [hConn.i_wen0_eq]; simpa using hWen0_1)
      (by intro k hk; rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
          · rw [hConn.i_wen1_eq]; simpa using hWen1_0
          · rw [hConn.i_wen1_eq]; simpa using hWen1_1)
    rw [← hf.regs_eq]; funext i; simp only [rfRegsFin, hPres]
  have hAluCy2 : serv_alu_m.netSig c.alu "add_cy_r" 1 (T + 2) = (rv32iDecodeInsn insn).alu_sub := by
    rw [show T + 2 = T + 1 + 1 by omega, aluEqs.add_cy_r_nxt (T + 1),
        hc.wiring.alu_i_en (T + 1), hCntEn1, hc.wiring.alu_i_sub (T + 1)]
    have hSub : serv_decode_m.portSig c.decode "o_alu_sub" 1 (T + 1) = (rv32iDecodeInsn insn).alu_sub :=
      congrArg ServDecoded.alu_sub hDec1
    simpa using hSub
  have hBufCr2 : serv_bufreg_m.netSig c.bufreg "c_r" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, bufEqs.c_r_nxt (T + 1),
        hc.wiring.buf_i_en (T + 1), hBufEn1, bv1_and_zero']
  have hCy4_2 : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, ctrlEqs.cy4_r_nxt (T + 1),
        hc.wiring.ctrl_i_pc_en (T + 1), hPcEn1, BitVec.zero_and]
  have hCyOff2 : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (T + 2) = 0#1 := by
    rw [show T + 2 = T + 1 + 1 by omega, ctrlEqs.cyoff_r_nxt (T + 1),
        hc.wiring.ctrl_i_pc_en (T + 1), hPcEn1, BitVec.zero_and]
  refine ⟨hIbus1, hDbus1, hIack1, hDack1, hCntEn1, hRdy1, hDec1,
          hAddr1.1, hAddr1.2.1, hAddr1.2.2.1,
          hAdr2, hIbus2, hId2, hJmp2, hStStart.1, hStStart.2, hRreq2, hRegs2,
          hAluCy2, hBufCr2, hCy4_2, hCyOff2⟩

/-- **Lockstep 32-Cycle 1-Stage Runner (`serv_lockstep_1stage`):**
    Simultaneously establishes quiet buses, zero RF-ready during `k < 32`, constant decode outputs,
    all counter flags, and post-stage `AtFetch` control flags for ANY 1-stage RV32I instruction! -/
theorem serv_lockstep_1stage {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hTwo0 : (rv32iDecodeInsn (c.i_ibus_rdt T)).two_stage_op = 0#1) :
    let insn := c.i_ibus_rdt T
    let t₀ := T + 2
    (∀ k < 32,
      c.o_ibus_cyc (t₀ + k) = 0#1 ∧
      c.o_dbus_cyc (t₀ + k) = 0#1 ∧
      c.i_ibus_ack (t₀ + k) = 0#1 ∧
      c.i_dbus_ack (t₀ + k) = 0#1 ∧
      rf.o_ready (t₀ + k) = 0#1 ∧
      c.i_rf_ready (t₀ + k) = 0#1 ∧
      rf.rreqR (t₀ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = (rv32iDecodeInsn insn).rd_op ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt2" 1 (t₀ + k) = BitVec.ofBool (k == 2) ∧
      serv_state_m.portSig c.state "o_cnt12to31" 1 (t₀ + k) = BitVec.ofBool (12 ≤ k) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = BitVec.ofBool (k == 31)) ∧
    (serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + 32) = 1#1 ∧
     serv_state_m.netSig c.state "init_done" 1 (t₀ + 32) = 0#1 ∧
     serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + 32) = 0#1 ∧
     serv_state_m.netSig c.state "cnt_r" 4 (t₀ + 32) = 0#4 ∧
     serv_state_m.netSig c.state "o_cnt" 3 (t₀ + 32) = 0#3 ∧
     rf.rreqR (t₀ + 32) = 0#1) := by
  intro insn t₀
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have hrNext := hrf.2.2.2.1
  have hStepF : ∀ k < 31,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      let done := BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)
      cnt + (BitVec.ofBool (cntR.getLsbD 3)).zeroExtend 3 = BitVec.ofNat 3 ((k + 1) / 4) ∧
      shiftInLsb cntR ((BitVec.ofBool (cntR.getLsbD 3) &&& ~~~done) ||| 0#1) =
        (1#4 : BitVec 4) <<< ((k + 1) % 4) := by decide
  have hDecF : ∀ k < 32,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      BitVec.ofBool (cntR != 0#4) = 1#1 ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 0)) = BitVec.ofBool (k == 0) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 2)) = BitVec.ofBool (k == 2) ∧
      (BitVec.ofBool (cnt.getLsbD 2) ||| BitVec.ofBool (cnt.extractLsb' 0 2 == 3#2)) = BitVec.ofBool (12 ≤ k) ∧
      (BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 31) := by decide
  -- Strong induction over `k < 32` establishing all lockstep invariants simultaneously!
  have hInd : ∀ k < 32,
      serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.netSig c.state "init_done" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.netSig c.state "cnt_r" 4 (t₀ + k) = 1#4 <<< (k % 4) ∧
      serv_state_m.netSig c.state "o_cnt" 3 (t₀ + k) = BitVec.ofNat 3 (k / 4) ∧
      rf.rreqR (t₀ + k) = 0#1 ∧
      (∀ j ≤ k, c.i_ibus_ack (t₀ + j) = 0#1) := by
    intro k hk
    induction k with
    | zero =>
      have hIbus0 : c.o_ibus_cyc t₀ = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq t₀, ps.ibus_cyc2, BitVec.zero_and]
      have hAck0 : c.i_ibus_ack t₀ = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc t₀ (by omega) h1; rw [hIbus0] at hc1; cases hc1
      refine ⟨ps.ibus_cyc2, ps.init_done2, ps.ctrl_jump2, ps.cnt_r2, ps.o_cnt2, ps.rreq_r2,
              fun j hj => (by have hj0 : j = 0 := by omega
                              subst hj0; simpa using hAck0)⟩
    | succ k ih =>
      have hk31 : k < 31 := by omega
      obtain ⟨hIb, hId, hJmp, hCR, hC, hRr, hAcks⟩ := ih (by omega)
      have hRst : c.i_rst (t₀ + k) = 0#1 := hEnv.rst_after (t₀ + k) (by omega)
      have hD := hDecF k (by omega)
      have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = 0#1 := by
        rw [stEqs.o_cnt_done_eq (t₀ + k), hC, hCR, hD.2.2.2.2, beq_false_of_ne (by omega : k ≠ 31)]; rfl
      have hDec : servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn := by
        have hd := serv_decode_rv32i_spec hc.decode_v insn T (k + 1)
          (by rw [hc.wiring.dec_i_wb_en T, hAck]) (by rw [hc.wiring.dec_i_wb_rdt T])
          (by intro j hj; rw [hc.wiring.dec_i_wb_en (T + 1 + j)]
              cases j with
              | zero => simpa using ps.iack1
              | succ j' => simpa [t₀, show T + 1 + (j' + 1) = T + 2 + j' by omega] using hAcks j' (by omega))
          (k + 1) (Nat.le_refl _)
        simpa [t₀, show T + 1 + (k + 1) = T + 2 + k by omega] using hd
      have hDbus : c.o_dbus_cyc (t₀ + k) = 0#1 := by
        simp only [ServTopHierState.o_dbus_cyc]
        rw [stEqs.o_dbus_cyc_eq (t₀ + k), hId, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
      have hDack : c.i_dbus_ack (t₀ + k) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.dbus_ack_cyc (t₀ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
      have hWreq : c.o_rf_wreq (t₀ + k) = 0#1 := by
        simp only [ServTopHierState.o_rf_wreq]
        rw [stEqs.o_rf_wreq_eq (t₀ + k), stEqs.last_init_eq (t₀ + k), hDone, BitVec.zero_and, hId,
            hc.wiring.st_i_dbus_ack (t₀ + k), hDack]
        rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₀ + k)) with h | h <;>
          simp [h, bv1_and_zero', bv1_or_zero']
      have hRdy : c.i_rf_ready (t₀ + k) = 0#1 := by
        rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
        rw [hRr, hConn.i_wreq_eq, hWreq]; rfl
      have hIb' : serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.ibus_cyc_nxt (t₀ + k),
            hc.wiring.st_i_ibus_ack (t₀ + k), hAcks k (Nat.le_refl k), hDone,
            hc.wiring.st_i_rst (t₀ + k), hRst]
        simpa using hIb
      have hId' : serv_state_m.netSig c.state "init_done" 1 (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.init_done_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, hDone]
        simpa using hId
      have hJmp' : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.o_ctrl_jump_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, hDone]
        simpa using hJmp
      have hCR' : serv_state_m.netSig c.state "cnt_r" 4 (t₀ + (k + 1)) = 1#4 <<< ((k + 1) % 4) := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.cnt_r_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, stEqs.o_cnt_done_eq (t₀ + k), hC, hCR,
            hc.wiring.st_i_rf_ready (t₀ + k), hRdy]
        simpa using (hStepF k hk31).2
      have hC' : serv_state_m.netSig c.state "o_cnt" 3 (t₀ + (k + 1)) = BitVec.ofNat 3 ((k + 1) / 4) := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.o_cnt_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, hC, hCR]
        simpa using (hStepF k hk31).1
      have hRr' : rf.rreqR (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, hrNext (t₀ + k), hConn.i_rst_eq, hRst, hConn.i_rreq_eq]
        simp only [ServTopHierState.o_rf_rreq]
        rw [stEqs.o_rf_rreq_eq (t₀ + k), hc.wiring.st_i_ibus_ack (t₀ + k), hAcks k (Nat.le_refl k)]; rfl
      have hIbus' : c.o_ibus_cyc (t₀ + (k + 1)) = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq (t₀ + (k + 1)), hIb', BitVec.zero_and]
      have hAck' : c.i_ibus_ack (t₀ + (k + 1)) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc (t₀ + (k + 1)) (by omega) h1; rw [hIbus'] at hc1; cases hc1
      refine ⟨hIb', hId', hJmp', hCR', hC', hRr', fun j hj => ?_⟩
      by_cases hje : j = k + 1
      · subst hje; assumption
      · apply hAcks j (by omega)
  have hBody : ∀ k < 32,
      c.o_ibus_cyc (t₀ + k) = 0#1 ∧ c.o_dbus_cyc (t₀ + k) = 0#1 ∧
      c.i_ibus_ack (t₀ + k) = 0#1 ∧ c.i_dbus_ack (t₀ + k) = 0#1 ∧
      rf.o_ready (t₀ + k) = 0#1 ∧ c.i_rf_ready (t₀ + k) = 0#1 ∧ rf.rreqR (t₀ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = (rv32iDecodeInsn insn).rd_op ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt2" 1 (t₀ + k) = BitVec.ofBool (k == 2) ∧
      serv_state_m.portSig c.state "o_cnt12to31" 1 (t₀ + k) = BitVec.ofBool (12 ≤ k) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = BitVec.ofBool (k == 31) := by
    intro k hk
    obtain ⟨hIb, hId, hJmp, hCR, hC, hRr, hAcks⟩ := hInd k hk
    have hD := hDecF k hk
    have hIbus : c.o_ibus_cyc (t₀ + k) = 0#1 := by
      simp only [ServTopHierState.o_ibus_cyc]; rw [stEqs.o_ibus_cyc_eq (t₀ + k), hIb, BitVec.zero_and]
    have hDbus : c.o_dbus_cyc (t₀ + k) = 0#1 := by
      simp only [ServTopHierState.o_dbus_cyc]
      rw [stEqs.o_dbus_cyc_eq (t₀ + k), hId, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
    have hDack : c.i_dbus_ack (t₀ + k) = 0#1 := by
      apply bv1_eq_zero_of_ne_one; intro h1
      have hc1 := hEnv.dbus_ack_cyc (t₀ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
    have hDec : servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn := by
      have hd := serv_decode_rv32i_spec hc.decode_v insn T (k + 1)
        (by rw [hc.wiring.dec_i_wb_en T, hAck]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (by intro j hj; rw [hc.wiring.dec_i_wb_en (T + 1 + j)]
            cases j with
            | zero => simpa using ps.iack1
            | succ j' => simpa [t₀, show T + 1 + (j' + 1) = T + 2 + j' by omega] using hAcks j' (by omega))
        (k + 1) (Nat.le_refl _)
      simpa [t₀, show T + 1 + (k + 1) = T + 2 + k by omega] using hd
    have hTwoK : serv_state_m.portSig c.state "i_two_stage_op" 1 (t₀ + k) = 0#1 := by
      rw [hc.wiring.st_i_two_stage (t₀ + k)]
      simpa [servDecodeOutputs, insn, hTwo0] using congrArg ServDecoded.two_stage_op hDec
    have hOInit : serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 0#1 := by
      rw [stEqs.o_init_eq (t₀ + k), hTwoK, BitVec.zero_and, BitVec.zero_and]
    have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 := by
      rw [stEqs.o_cnt_en_eq (t₀ + k), hCR]; apply hD.1
    have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 1#1 := by
      rw [stEqs.o_ctrl_pc_en_eq (t₀ + k), hCntEn, hOInit]; decide
    have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 0#1 := by
      rw [stEqs.o_bufreg_en_eq (t₀ + k), hOInit, hTwoK, hId]
      simp [bv1_and_zero', bv1_or_zero']
    have hRdEn : serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = (rv32iDecodeInsn insn).rd_op := by
      rw [stEqs.o_rf_rd_en_eq (t₀ + k), hOInit, show ~~~(0#1) = 1#1 from rfl, bv1_and_one',
          hc.wiring.st_i_rd_op (t₀ + k)]
      apply congrArg ServDecoded.rd_op hDec
    have hWreq : c.o_rf_wreq (t₀ + k) = 0#1 := by
      simp only [ServTopHierState.o_rf_wreq]
      rw [stEqs.o_rf_wreq_eq (t₀ + k), stEqs.last_init_eq (t₀ + k), hOInit, bv1_and_zero', hId,
          hc.wiring.st_i_dbus_ack (t₀ + k), hDack]
      rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₀ + k)) with h | h <;>
        simp [h, bv1_and_zero', bv1_or_zero']
    have hRdyRf : rf.o_ready (t₀ + k) = 0#1 := by
      simp only [ServRFModelState.o_ready]; rw [hRr, hConn.i_wreq_eq, hWreq]; rfl
    have hRdyC : c.i_rf_ready (t₀ + k) = 0#1 := by rw [← hConn.o_ready_eq, hRdyRf]
    refine ⟨hIbus, hDbus, hAcks k (Nat.le_refl k), hDack, hRdyRf, hRdyC, hRr, hDec,
            hOInit, hPcEn, hJmp, hBufEn, hRdEn, hCntEn, ?_, ?_, ?_, ?_⟩
    · rw [stEqs.o_cnt0_eq (t₀ + k), hC, hCR]; apply hD.2.1
    · rw [stEqs.o_cnt2_eq (t₀ + k), hC, hCR]; apply hD.2.2.1
    · rw [stEqs.o_cnt12to31_eq (t₀ + k), hC]; apply hD.2.2.2.1
    · rw [stEqs.o_cnt_done_eq (t₀ + k), hC, hCR]; apply hD.2.2.2.2
  -- Post-stage state at `t₀ + 32`
  have h31 := hBody 31 (by omega)
  have hInd31 := hInd 31 (by omega)
  have hRst31 : c.i_rst (t₀ + 31) = 0#1 := hEnv.rst_after (t₀ + 31) (by omega)
  have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
    simpa using h31.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hIbus32 : serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + 32) = 1#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, stEqs.ibus_cyc_nxt (t₀ + 31),
        hDone31, hc.wiring.st_i_rst (t₀ + 31), hRst31, h31.2.2.2.2.2.2.2.2.2.1]
    simp [bv1_or_one', bv1_or_zero']
  have hId32 : serv_state_m.netSig c.state "init_done" 1 (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, stEqs.init_done_nxt (t₀ + 31),
        hc.wiring.st_i_rst (t₀ + 31), hRst31, hDone31, h31.2.2.2.2.2.2.2.2.1, BitVec.zero_and]
    simp
  have hJmp32 : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, stEqs.o_ctrl_jump_nxt (t₀ + 31),
        hc.wiring.st_i_rst (t₀ + 31), hRst31, hDone31, h31.2.2.2.2.2.2.2.2.1, BitVec.zero_and]
    simp
  have hCR32 : serv_state_m.netSig c.state "cnt_r" 4 (t₀ + 32) = 0#4 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, stEqs.cnt_r_nxt (t₀ + 31),
        hc.wiring.st_i_rst (t₀ + 31), hRst31, hDone31, hInd31.2.2.2.1,
        hc.wiring.st_i_rf_ready (t₀ + 31), h31.2.2.2.2.2.1]
    decide
  have hC32 : serv_state_m.netSig c.state "o_cnt" 3 (t₀ + 32) = 0#3 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, stEqs.o_cnt_nxt (t₀ + 31),
        hc.wiring.st_i_rst (t₀ + 31), hRst31, hInd31.2.2.2.2.1, hInd31.2.2.2.1]
    decide
  have hRr32 : rf.rreqR (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hrNext (t₀ + 31), hConn.i_rst_eq, hRst31, hConn.i_rreq_eq]
    simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq (t₀ + 31), hc.wiring.st_i_ibus_ack (t₀ + 31), h31.2.2.1]; rfl
  refine ⟨hBody, hIbus32, hId32, hJmp32, hCR32, hC32, hRr32⟩

/-- **Lockstep 32-Cycle Stage-1 Runner (`serv_lockstep_stage1`):**
    Simultaneously establishes quiet buses, zero RF-ready for `k < 31`, constant decode outputs,
    all counter flags, `o_init = 1`, `o_ctrl_pc_en = 0`, `o_rf_rd_en = 0`, `o_bufreg_en = 1`,
    unchanged `pc` and `regs`, and exact post-Stage-1 state at `T + 34` for ALL 26 2-stage RV32I ops! -/
theorem serv_lockstep_stage1 {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hTwo1 : (rv32iDecodeInsn (c.i_ibus_rdt T)).two_stage_op = 1#1) :
    let insn := c.i_ibus_rdt T
    let t₀ := T + 2
    (∀ k < 32,
      c.o_ibus_cyc (t₀ + k) = 0#1 ∧
      c.o_dbus_cyc (t₀ + k) = 0#1 ∧
      c.i_ibus_ack (t₀ + k) = 0#1 ∧
      c.i_dbus_ack (t₀ + k) = 0#1 ∧
      rf.rreqR (t₀ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_mem_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8) ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt1" 1 (t₀ + k) = BitVec.ofBool (k == 1) ∧
      serv_state_m.portSig c.state "o_cnt7" 1 (t₀ + k) = BitVec.ofBool (k == 7) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = BitVec.ofBool (k == 31)) ∧
    (∀ j < 31, rf.o_ready (t₀ + j) = 0#1 ∧ c.i_rf_ready (t₀ + j) = 0#1) ∧
    (c.o_ibus_adr (t₀ + 32) = arch.pc ∧
     rfRegsFin rf (t₀ + 32) = arch.regs ∧
     serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + 32) = 0#1 ∧
     c.o_ibus_cyc (t₀ + 32) = 0#1 ∧
     serv_state_m.netSig c.state "init_done" 1 (t₀ + 32) = 1#1 ∧
     serv_state_m.portSig c.state "o_init" 1 (t₀ + 32) = 0#1 ∧
     serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₀ + 32) =
       serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) ∧
     serv_state_m.netSig c.state "o_cnt" 3 (t₀ + 32) = 0#3 ∧
     serv_state_m.netSig c.state "cnt_r" 4 (t₀ + 32) = (c.o_rf_wreq (t₀ + 31)).zeroExtend 4 ∧
     rf.o_ready (t₀ + 31) = c.o_rf_wreq (t₀ + 31) ∧
     rf.rreqR (t₀ + 32) = 0#1 ∧
     servDecodeOutputs c.decode (t₀ + 32) = rv32iDecodeInsn insn ∧
     serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (t₀ + 32) = 0#1 ∧
     serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (t₀ + 32) = 0#1) := by
  intro insn t₀
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hrNext := hrf.2.2.2.1
  have hStepF : ∀ k < 31,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      let done := BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)
      cnt + (BitVec.ofBool (cntR.getLsbD 3)).zeroExtend 3 = BitVec.ofNat 3 ((k + 1) / 4) ∧
      shiftInLsb cntR ((BitVec.ofBool (cntR.getLsbD 3) &&& ~~~done) ||| 0#1) =
        (1#4 : BitVec 4) <<< ((k + 1) % 4) := by decide
  have hDecF : ∀ k < 32,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      BitVec.ofBool (cntR != 0#4) = 1#1 ∧
      cnt.extractLsb' 1 2 = BitVec.ofNat 2 (k / 8) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 0)) = BitVec.ofBool (k == 0) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 1)) = BitVec.ofBool (k == 1) ∧
      (BitVec.ofBool (cnt == 1#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 7) ∧
      (BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 31) := by decide
  have hInd : ∀ k < 32,
      serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.netSig c.state "init_done" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.netSig c.state "cnt_r" 4 (t₀ + k) = 1#4 <<< (k % 4) ∧
      serv_state_m.netSig c.state "o_cnt" 3 (t₀ + k) = BitVec.ofNat 3 (k / 4) ∧
      rf.rreqR (t₀ + k) = 0#1 ∧
      (∀ j ≤ k, c.i_ibus_ack (t₀ + j) = 0#1) := by
    intro k hk
    induction k with
    | zero =>
      have hIbus0 : c.o_ibus_cyc t₀ = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq t₀, ps.ibus_cyc2, BitVec.zero_and]
      have hAck0 : c.i_ibus_ack t₀ = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc t₀ (by omega) h1; rw [hIbus0] at hc1; cases hc1
      refine ⟨ps.ibus_cyc2, ps.init_done2, ps.cnt_r2, ps.o_cnt2, ps.rreq_r2,
              fun j hj => (by have hj0 : j = 0 := by omega
                              subst hj0; simpa using hAck0)⟩
    | succ k ih =>
      have hk31 : k < 31 := by omega
      obtain ⟨hIb, hId, hCR, hC, hRr, hAcks⟩ := ih (by omega)
      have hRst : c.i_rst (t₀ + k) = 0#1 := hEnv.rst_after (t₀ + k) (by omega)
      have hD := hDecF k (by omega)
      have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = 0#1 := by
        rw [stEqs.o_cnt_done_eq (t₀ + k), hC, hCR, hD.2.2.2.2.2, beq_false_of_ne (by omega : k ≠ 31)]; rfl
      have hDbus : c.o_dbus_cyc (t₀ + k) = 0#1 := by
        simp only [ServTopHierState.o_dbus_cyc]
        rw [stEqs.o_dbus_cyc_eq (t₀ + k), hId, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
      have hDack : c.i_dbus_ack (t₀ + k) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.dbus_ack_cyc (t₀ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
      have hWreq : c.o_rf_wreq (t₀ + k) = 0#1 := by
        simp only [ServTopHierState.o_rf_wreq]
        rw [stEqs.o_rf_wreq_eq (t₀ + k), stEqs.last_init_eq (t₀ + k), hDone, BitVec.zero_and, hId,
            hc.wiring.st_i_dbus_ack (t₀ + k), hDack]
        rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₀ + k)) with h | h <;>
          simp [h, bv1_and_zero', bv1_or_zero']
      have hRdy : c.i_rf_ready (t₀ + k) = 0#1 := by
        rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
        rw [hRr, hConn.i_wreq_eq, hWreq]; rfl
      have hIb' : serv_state_m.netSig c.state "ibus_cyc" 1 (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.ibus_cyc_nxt (t₀ + k),
            hc.wiring.st_i_ibus_ack (t₀ + k), hAcks k (Nat.le_refl k), hDone,
            hc.wiring.st_i_rst (t₀ + k), hRst]
        simpa using hIb
      have hId' : serv_state_m.netSig c.state "init_done" 1 (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.init_done_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, hDone]
        simpa using hId
      have hCR' : serv_state_m.netSig c.state "cnt_r" 4 (t₀ + (k + 1)) = 1#4 <<< ((k + 1) % 4) := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.cnt_r_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, stEqs.o_cnt_done_eq (t₀ + k), hC, hCR,
            hc.wiring.st_i_rf_ready (t₀ + k), hRdy]
        simpa using (hStepF k hk31).2
      have hC' : serv_state_m.netSig c.state "o_cnt" 3 (t₀ + (k + 1)) = BitVec.ofNat 3 ((k + 1) / 4) := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, stEqs.o_cnt_nxt (t₀ + k),
            hc.wiring.st_i_rst (t₀ + k), hRst, hC, hCR]
        simpa using (hStepF k hk31).1
      have hRr' : rf.rreqR (t₀ + (k + 1)) = 0#1 := by
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, hrNext (t₀ + k), hConn.i_rst_eq, hRst, hConn.i_rreq_eq]
        simp only [ServTopHierState.o_rf_rreq]
        rw [stEqs.o_rf_rreq_eq (t₀ + k), hc.wiring.st_i_ibus_ack (t₀ + k), hAcks k (Nat.le_refl k)]; rfl
      have hIbus' : c.o_ibus_cyc (t₀ + (k + 1)) = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq (t₀ + (k + 1)), hIb', BitVec.zero_and]
      have hAck' : c.i_ibus_ack (t₀ + (k + 1)) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc (t₀ + (k + 1)) (by omega) h1; rw [hIbus'] at hc1; cases hc1
      refine ⟨hIb', hId', hCR', hC', hRr', fun j hj => ?_⟩
      by_cases hje : j = k + 1
      · subst hje; assumption
      · apply hAcks j (by omega)
  have hBody : ∀ k < 32,
      c.o_ibus_cyc (t₀ + k) = 0#1 ∧ c.o_dbus_cyc (t₀ + k) = 0#1 ∧
      c.i_ibus_ack (t₀ + k) = 0#1 ∧ c.i_dbus_ack (t₀ + k) = 0#1 ∧
      rf.rreqR (t₀ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_mem_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8) ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt1" 1 (t₀ + k) = BitVec.ofBool (k == 1) ∧
      serv_state_m.portSig c.state "o_cnt7" 1 (t₀ + k) = BitVec.ofBool (k == 7) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + k) = BitVec.ofBool (k == 31) := by
    intro k hk
    obtain ⟨hIb, hId, hCR, hC, hRr, hAcks⟩ := hInd k hk
    have hD := hDecF k hk
    have hIbus : c.o_ibus_cyc (t₀ + k) = 0#1 := by
      simp only [ServTopHierState.o_ibus_cyc]; rw [stEqs.o_ibus_cyc_eq (t₀ + k), hIb, BitVec.zero_and]
    have hDbus : c.o_dbus_cyc (t₀ + k) = 0#1 := by
      simp only [ServTopHierState.o_dbus_cyc]
      rw [stEqs.o_dbus_cyc_eq (t₀ + k), hId, bv1_and_zero', BitVec.zero_and, BitVec.zero_and]
    have hDack : c.i_dbus_ack (t₀ + k) = 0#1 := by
      apply bv1_eq_zero_of_ne_one; intro h1
      have hc1 := hEnv.dbus_ack_cyc (t₀ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
    have hDec : servDecodeOutputs c.decode (t₀ + k) = rv32iDecodeInsn insn := by
      have hd := serv_decode_rv32i_spec hc.decode_v insn T (k + 1)
        (by rw [hc.wiring.dec_i_wb_en T, hAck]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (by intro j hj; rw [hc.wiring.dec_i_wb_en (T + 1 + j)]
            cases j with
            | zero => simpa using ps.iack1
            | succ j' => simpa [t₀, show T + 1 + (j' + 1) = T + 2 + j' by omega] using hAcks j' (by omega))
        (k + 1) (Nat.le_refl _)
      simpa [t₀, show T + 1 + (k + 1) = T + 2 + k by omega] using hd
    have hTwoK : serv_state_m.portSig c.state "i_two_stage_op" 1 (t₀ + k) = 1#1 := by
      rw [hc.wiring.st_i_two_stage (t₀ + k)]
      simpa [servDecodeOutputs, insn, hTwo1] using congrArg ServDecoded.two_stage_op hDec
    have hOInit : serv_state_m.portSig c.state "o_init" 1 (t₀ + k) = 1#1 := by
      rw [stEqs.o_init_eq (t₀ + k), hTwoK, hc.wiring.st_i_new_irq (t₀ + k), hId]; decide
    have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 (t₀ + k) = 1#1 := by
      rw [stEqs.o_cnt_en_eq (t₀ + k), hCR]; apply hD.1
    have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 := by
      rw [stEqs.o_ctrl_pc_en_eq (t₀ + k), hOInit, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
    have hRdEn : serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₀ + k) = 0#1 := by
      rw [stEqs.o_rf_rd_en_eq (t₀ + k), hOInit, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
    have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 (t₀ + k) = 1#1 := by
      rw [stEqs.o_bufreg_en_eq (t₀ + k), hCntEn, hOInit, bv1_one_or', bv1_one_and', bv1_one_or']
    refine ⟨hIbus, hDbus, hAcks k (Nat.le_refl k), hDack, hRr, hDec,
            hOInit, hPcEn, hRdEn, hBufEn, hCntEn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stEqs.o_mem_bytecnt_eq (t₀ + k), hC]; apply hD.2.1
    · rw [stEqs.o_cnt0_eq (t₀ + k), hC, hCR]; apply hD.2.2.1
    · rw [stEqs.o_cnt1_eq (t₀ + k), hC, hCR]; apply hD.2.2.2.1
    · rw [stEqs.o_cnt7_eq (t₀ + k), hC, hCR]; apply hD.2.2.2.2.1
    · rw [stEqs.o_cnt_done_eq (t₀ + k), hC, hCR]; apply hD.2.2.2.2.2
  have hRdy31 : ∀ j < 31, rf.o_ready (t₀ + j) = 0#1 ∧ c.i_rf_ready (t₀ + j) = 0#1 := by
    intro j hj
    have hb := hBody j (by omega)
    have hIndJ := hInd j (by omega)
    have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + j) = 0#1 := by
      rw [hb.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, beq_false_of_ne (by omega : j ≠ 31)]; rfl
    have hWreq : c.o_rf_wreq (t₀ + j) = 0#1 := by
      simp only [ServTopHierState.o_rf_wreq]
      rw [stEqs.o_rf_wreq_eq (t₀ + j), stEqs.last_init_eq (t₀ + j), hDone, BitVec.zero_and,
          hIndJ.2.1, hc.wiring.st_i_dbus_ack (t₀ + j), hb.2.2.2.1]
      rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₀ + j)) with h | h <;>
        simp [h, bv1_and_zero', bv1_or_zero']
    have hRr : rf.o_ready (t₀ + j) = 0#1 := by
      simp only [ServRFModelState.o_ready]; rw [hb.2.2.2.2.1, hConn.i_wreq_eq, hWreq]; rfl
    refine ⟨hRr, by rw [← hConn.o_ready_eq, hRr]⟩
  have h31 := hBody 31 (by omega)
  have hInd31 := hInd 31 (by omega)
  have hRst31 : c.i_rst (t₀ + 31) = 0#1 := hEnv.rst_after (t₀ + 31) (by omega)
  have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
    simpa using h31.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hRdy31Eq : rf.o_ready (t₀ + 31) = c.o_rf_wreq (t₀ + 31) := by
    simp only [ServRFModelState.o_ready]; rw [h31.2.2.2.2.1, hConn.i_wreq_eq, bv1_zero_or']
  have hRdy31C : c.i_rf_ready (t₀ + 31) = c.o_rf_wreq (t₀ + 31) := by
    rw [← hConn.o_ready_eq, hRdy31Eq]
  have hAdr32 : c.o_ibus_adr (t₀ + 32) = arch.pc := by
    have hHold : ∀ n ≤ 32, c.o_ibus_adr (t₀ + n) = arch.pc := by
      intro n hn
      induction n with
      | zero => simpa using ps.ibus_adr2
      | succ n ih =>
        have hb := hBody n (by omega)
        simp only [ServTopHierState.o_ibus_adr]
        rw [show t₀ + (n + 1) = t₀ + n + 1 by omega, ctrlEqs.o_ibus_adr_nxt (t₀ + n),
            hc.wiring.ctrl_i_rst (t₀ + n), hEnv.rst_after (t₀ + n) (by omega),
            hc.wiring.ctrl_i_pc_en (t₀ + n), hb.2.2.2.2.2.2.2.1]
        simpa using ih (by omega)
    apply hHold 32 (Nat.le_refl 32)
  have hRegs32 : rfRegsFin rf (t₀ + 32) = arch.regs := by
    have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) t₀ 32
      (by intro k hk; rw [hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
          rw [rfIfEqs.o_wen0_eq (t₀ + k), hc.wiring.rf_i_rd_wen (t₀ + k),
              (hBody k hk).2.2.2.2.2.2.2.2.1, BitVec.zero_and, bv1_and_zero'])
      (by intro k hk; rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
    rw [← ps.regs2]; funext i; simp only [rfRegsFin, hPres, t₀]
  have hSt1 := serv_state_stage1_gen hc.state_v t₀ ps.cnt_r2 ps.o_cnt2 ps.init_done2 ps.ibus_cyc2
    (fun k _ => by rw [hc.wiring.st_i_rst (t₀ + k), hEnv.rst_after (t₀ + k) (by omega)])
    (fun k hk => by rw [hc.wiring.st_i_rf_ready (t₀ + k), (hRdy31 k hk).2])
    (fun k hk => by rw [hc.wiring.st_i_two_stage (t₀ + k)]
                    simpa [servDecodeOutputs, insn, hTwo1] using congrArg ServDecoded.two_stage_op (hBody k hk).2.2.2.2.2.1)
    (fun k _ => hc.wiring.st_i_new_irq (t₀ + k))
    (fun k hk => by rw [hc.wiring.st_i_ibus_ack (t₀ + k), (hBody k hk).2.2.1])
  have hRr32 : rf.rreqR (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hrNext (t₀ + 31), hConn.i_rst_eq, hRst31, hConn.i_rreq_eq]
    simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq (t₀ + 31), hc.wiring.st_i_ibus_ack (t₀ + 31), h31.2.2.1]; rfl
  have hDec32 : servDecodeOutputs c.decode (t₀ + 32) = rv32iDecodeInsn insn := by
    have hd := serv_decode_rv32i_spec hc.decode_v insn T 33
      (by rw [hc.wiring.dec_i_wb_en T, hAck]) (by rw [hc.wiring.dec_i_wb_rdt T])
      (by intro j hj; rw [hc.wiring.dec_i_wb_en (T + 1 + j)]
          cases j with
          | zero => simpa using ps.iack1
          | succ j' => simpa [t₀, show T + 1 + (j' + 1) = T + 2 + j' by omega] using (hBody j' (by omega)).2.2.1)
      33 (Nat.le_refl _)
    simpa [t₀, show T + 1 + 33 = T + 2 + 32 by omega] using hd
  have hCy4_32 : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, ctrlEqs.cy4_r_nxt (t₀ + 31),
        hc.wiring.ctrl_i_pc_en (t₀ + 31), h31.2.2.2.2.2.2.2.1, BitVec.zero_and]
  have hCyOff32 : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (t₀ + 32) = 0#1 := by
    rw [show t₀ + 32 = t₀ + 31 + 1 by omega, ctrlEqs.cyoff_r_nxt (t₀ + 31),
        hc.wiring.ctrl_i_pc_en (t₀ + 31), h31.2.2.2.2.2.2.2.1, BitVec.zero_and]
  refine ⟨hBody, hRdy31, hAdr32, hRegs32, hSt1.2.2.1, hSt1.2.2.2.1, hSt1.2.1, hSt1.2.2.2.2.1,
          hSt1.2.2.2.2.2.1, hSt1.2.2.2.2.2.2.1, ?_, hRdy31Eq, hRr32, hDec32, hCy4_32, hCyOff32⟩
  rw [hSt1.2.2.2.2.2.2.2, hc.wiring.st_i_rf_ready (t₀ + 31), hRdy31C]

/-- **Lockstep 32-Cycle Stage-2 Runner (`serv_lockstep_stage2`):**
    Runs Stage 2 from ANY Stage-2 start cycle `t₁ ≥ 2` (`cnt_r = 1#4, o_cnt = 0#3, init_done = 1#1,
    ibus_cyc = 0#1, rreqR = 0#1, dec = d`), proving quiet buses, zero RF-ready, constant decode &
    `o_ctrl_jump`, and clean return to `AtFetch` control state at `t₁ + 32`! -/
theorem serv_lockstep_stage2 {c : ServTopHierState} {rf : ServRFModelState} {T t₁ : Nat}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf) (hEnv : ServRV32IEnv c)
    (ht1 : T + 2 ≤ t₁) (hAckT : c.i_ibus_ack T = 1#1)
    (hNoIack : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1)
    (hIbus0 : serv_state_m.netSig c.state "ibus_cyc" 1 t₁ = 0#1)
    (hId0   : serv_state_m.netSig c.state "init_done" 1 t₁ = 1#1)
    (hCR0   : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4)
    (hC0    : serv_state_m.netSig c.state "o_cnt" 3 t₁ = 0#3)
    (hRr0   : rf.rreqR t₁ = 0#1) :
    let insn := c.i_ibus_rdt T
    (∀ k < 32,
      c.o_ibus_cyc (t₁ + k) = 0#1 ∧
      c.o_dbus_cyc (t₁ + k) = 0#1 ∧
      c.i_ibus_ack (t₁ + k) = 0#1 ∧
      c.i_dbus_ack (t₁ + k) = 0#1 ∧
      rf.o_ready (t₁ + k) = 0#1 ∧
      c.i_rf_ready (t₁ + k) = 0#1 ∧
      rf.rreqR (t₁ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₁ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.netSig c.state "init_done" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_init" 1 (t₁ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + k) = serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₁ + k) = (rv32iDecodeInsn insn).rd_op ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_mem_bytecnt" 2 (t₁ + k) = BitVec.ofNat 2 (k / 8) ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₁ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt2" 1 (t₁ + k) = BitVec.ofBool (k == 2) ∧
      serv_state_m.portSig c.state "o_cnt12to31" 1 (t₁ + k) = BitVec.ofBool (12 ≤ k) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₁ + k) = BitVec.ofBool (k == 31)) ∧
    (serv_state_m.netSig c.state "ibus_cyc" 1 (t₁ + 32) = 1#1 ∧
     serv_state_m.netSig c.state "init_done" 1 (t₁ + 32) = 0#1 ∧
     serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + 32) = 0#1 ∧
     serv_state_m.netSig c.state "cnt_r" 4 (t₁ + 32) = 0#4 ∧
     serv_state_m.netSig c.state "o_cnt" 3 (t₁ + 32) = 0#3 ∧
     rf.rreqR (t₁ + 32) = 0#1) := by
  intro insn
  have stEqs := serv_state_equations hc.state_v
  have hrNext := hrf.2.2.2.1
  have hStepF : ∀ k < 31,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      let done := BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)
      cnt + (BitVec.ofBool (cntR.getLsbD 3)).zeroExtend 3 = BitVec.ofNat 3 ((k + 1) / 4) ∧
      shiftInLsb cntR ((BitVec.ofBool (cntR.getLsbD 3) &&& ~~~done) ||| 0#1) =
        (1#4 : BitVec 4) <<< ((k + 1) % 4) := by decide
  have hDecF : ∀ k < 32,
      let cnt := BitVec.ofNat 3 (k / 4)
      let cntR := (1#4 : BitVec 4) <<< (k % 4)
      BitVec.ofBool (cntR != 0#4) = 1#1 ∧
      cnt.extractLsb' 1 2 = BitVec.ofNat 2 (k / 8) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 0)) = BitVec.ofBool (k == 0) ∧
      (BitVec.ofBool (cnt == 0#3) &&& BitVec.ofBool (cntR.getLsbD 2)) = BitVec.ofBool (k == 2) ∧
      (BitVec.ofBool (cnt.getLsbD 2) ||| BitVec.ofBool (cnt.extractLsb' 0 2 == 3#2)) = BitVec.ofBool (12 ≤ k) ∧
      (BitVec.ofBool (cnt == 7#3) &&& BitVec.ofBool (cntR.getLsbD 3)) = BitVec.ofBool (k == 31) := by decide
  have hInd : ∀ k < 32,
      serv_state_m.netSig c.state "ibus_cyc" 1 (t₁ + k) = 0#1 ∧
      serv_state_m.netSig c.state "init_done" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + k) = serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ ∧
      serv_state_m.netSig c.state "cnt_r" 4 (t₁ + k) = 1#4 <<< (k % 4) ∧
      serv_state_m.netSig c.state "o_cnt" 3 (t₁ + k) = BitVec.ofNat 3 (k / 4) ∧
      rf.rreqR (t₁ + k) = 0#1 ∧
      (∀ j ≤ k, c.i_ibus_ack (t₁ + j) = 0#1) := by
    intro k hk
    induction k with
    | zero =>
      have hIbus0' : c.o_ibus_cyc t₁ = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq t₁, hIbus0, BitVec.zero_and]
      have hAck0 : c.i_ibus_ack t₁ = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc t₁ (by omega) h1; rw [hIbus0'] at hc1; cases hc1
      refine ⟨hIbus0, hId0, rfl, hCR0, hC0, hRr0,
              fun j hj => (by have hj0 : j = 0 := by omega
                              subst hj0; simpa using hAck0)⟩
    | succ k ih =>
      have hk31 : k < 31 := by omega
      obtain ⟨hIb, hId, hJmp, hCR, hC, hRr, hAcks⟩ := ih (by omega)
      have hRst : c.i_rst (t₁ + k) = 0#1 := hEnv.rst_after (t₁ + k) (by omega)
      have hD := hDecF k (by omega)
      have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 (t₁ + k) = 1#1 := by
        rw [stEqs.o_cnt_en_eq (t₁ + k), hCR]; apply hD.1
      have hOInit : serv_state_m.portSig c.state "o_init" 1 (t₁ + k) = 0#1 := by
        rw [stEqs.o_init_eq (t₁ + k), hId, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
      have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 (t₁ + k) = 0#1 := by
        rw [stEqs.o_cnt_done_eq (t₁ + k), hC, hCR, hD.2.2.2.2.2, beq_false_of_ne (by omega : k ≠ 31)]; rfl
      have hDbus : c.o_dbus_cyc (t₁ + k) = 0#1 := by
        simp only [ServTopHierState.o_dbus_cyc]
        rw [stEqs.o_dbus_cyc_eq (t₁ + k), hCntEn, show ~~~(1#1) = 0#1 from rfl,
            BitVec.zero_and, BitVec.zero_and, BitVec.zero_and]
      have hDack : c.i_dbus_ack (t₁ + k) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.dbus_ack_cyc (t₁ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
      have hWreq : c.o_rf_wreq (t₁ + k) = 0#1 := by
        simp only [ServTopHierState.o_rf_wreq]
        rw [stEqs.o_rf_wreq_eq (t₁ + k), stEqs.last_init_eq (t₁ + k), hDone, BitVec.zero_and,
            hCntEn, show ~~~(1#1) = 0#1 from rfl, BitVec.zero_and,
            hc.wiring.st_i_dbus_ack (t₁ + k), hDack]
        rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₁ + k)) with h | h <;>
          simp [h, bv1_and_zero', bv1_or_zero']
      have hRdy : c.i_rf_ready (t₁ + k) = 0#1 := by
        rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
        rw [hRr, hConn.i_wreq_eq, hWreq]; rfl
      have hIb' : serv_state_m.netSig c.state "ibus_cyc" 1 (t₁ + (k + 1)) = 0#1 := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, stEqs.ibus_cyc_nxt (t₁ + k),
            hc.wiring.st_i_ibus_ack (t₁ + k), hAcks k (Nat.le_refl k), hDone,
            hc.wiring.st_i_rst (t₁ + k), hRst]
        simpa using hIb
      have hId' : serv_state_m.netSig c.state "init_done" 1 (t₁ + (k + 1)) = 1#1 := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, stEqs.init_done_nxt (t₁ + k),
            hc.wiring.st_i_rst (t₁ + k), hRst, hDone]
        simpa using hId
      have hJmp' : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + (k + 1)) =
          serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, stEqs.o_ctrl_jump_nxt (t₁ + k),
            hc.wiring.st_i_rst (t₁ + k), hRst, hDone]
        simpa using hJmp
      have hCR' : serv_state_m.netSig c.state "cnt_r" 4 (t₁ + (k + 1)) = 1#4 <<< ((k + 1) % 4) := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, stEqs.cnt_r_nxt (t₁ + k),
            hc.wiring.st_i_rst (t₁ + k), hRst, stEqs.o_cnt_done_eq (t₁ + k), hC, hCR,
            hc.wiring.st_i_rf_ready (t₁ + k), hRdy]
        simpa using (hStepF k hk31).2
      have hC' : serv_state_m.netSig c.state "o_cnt" 3 (t₁ + (k + 1)) = BitVec.ofNat 3 ((k + 1) / 4) := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, stEqs.o_cnt_nxt (t₁ + k),
            hc.wiring.st_i_rst (t₁ + k), hRst, hC, hCR]
        simpa using (hStepF k hk31).1
      have hRr' : rf.rreqR (t₁ + (k + 1)) = 0#1 := by
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, hrNext (t₁ + k), hConn.i_rst_eq, hRst, hConn.i_rreq_eq]
        simp only [ServTopHierState.o_rf_rreq]
        rw [stEqs.o_rf_rreq_eq (t₁ + k), hc.wiring.st_i_ibus_ack (t₁ + k), hAcks k (Nat.le_refl k)]; rfl
      have hIbus' : c.o_ibus_cyc (t₁ + (k + 1)) = 0#1 := by
        simp only [ServTopHierState.o_ibus_cyc]
        rw [stEqs.o_ibus_cyc_eq (t₁ + (k + 1)), hIb', BitVec.zero_and]
      have hAck' : c.i_ibus_ack (t₁ + (k + 1)) = 0#1 := by
        apply bv1_eq_zero_of_ne_one; intro h1
        have hc1 := hEnv.ibus_ack_cyc (t₁ + (k + 1)) (by omega) h1; rw [hIbus'] at hc1; cases hc1
      refine ⟨hIb', hId', hJmp', hCR', hC', hRr', fun j hj => ?_⟩
      by_cases hje : j = k + 1
      · subst hje; assumption
      · apply hAcks j (by omega)
  have hBody : ∀ k < 32,
      c.o_ibus_cyc (t₁ + k) = 0#1 ∧ c.o_dbus_cyc (t₁ + k) = 0#1 ∧
      c.i_ibus_ack (t₁ + k) = 0#1 ∧ c.i_dbus_ack (t₁ + k) = 0#1 ∧
      rf.o_ready (t₁ + k) = 0#1 ∧ c.i_rf_ready (t₁ + k) = 0#1 ∧ rf.rreqR (t₁ + k) = 0#1 ∧
      servDecodeOutputs c.decode (t₁ + k) = rv32iDecodeInsn insn ∧
      serv_state_m.netSig c.state "init_done" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_init" 1 (t₁ + k) = 0#1 ∧
      serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + k) = serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ ∧
      serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₁ + k) = (rv32iDecodeInsn insn).rd_op ∧
      serv_state_m.portSig c.state "o_cnt_en" 1 (t₁ + k) = 1#1 ∧
      serv_state_m.portSig c.state "o_mem_bytecnt" 2 (t₁ + k) = BitVec.ofNat 2 (k / 8) ∧
      serv_state_m.portSig c.state "o_cnt0" 1 (t₁ + k) = BitVec.ofBool (k == 0) ∧
      serv_state_m.portSig c.state "o_cnt2" 1 (t₁ + k) = BitVec.ofBool (k == 2) ∧
      serv_state_m.portSig c.state "o_cnt12to31" 1 (t₁ + k) = BitVec.ofBool (12 ≤ k) ∧
      serv_state_m.portSig c.state "o_cnt_done" 1 (t₁ + k) = BitVec.ofBool (k == 31) := by
    intro k hk
    obtain ⟨hIb, hId, hJmp, hCR, hC, hRr, hAcks⟩ := hInd k hk
    have hD := hDecF k hk
    have hIbus : c.o_ibus_cyc (t₁ + k) = 0#1 := by
      simp only [ServTopHierState.o_ibus_cyc]; rw [stEqs.o_ibus_cyc_eq (t₁ + k), hIb, BitVec.zero_and]
    have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 (t₁ + k) = 1#1 := by
      rw [stEqs.o_cnt_en_eq (t₁ + k), hCR]; apply hD.1
    have hDbus : c.o_dbus_cyc (t₁ + k) = 0#1 := by
      simp only [ServTopHierState.o_dbus_cyc]
      rw [stEqs.o_dbus_cyc_eq (t₁ + k), hCntEn, show ~~~(1#1) = 0#1 from rfl,
          BitVec.zero_and, BitVec.zero_and, BitVec.zero_and]
    have hDack : c.i_dbus_ack (t₁ + k) = 0#1 := by
      apply bv1_eq_zero_of_ne_one; intro h1
      have hc1 := hEnv.dbus_ack_cyc (t₁ + k) (by omega) h1; rw [hDbus] at hc1; cases hc1
    have hDec : servDecodeOutputs c.decode (t₁ + k) = rv32iDecodeInsn insn := by
      let n := (t₁ + k) - (T + 1)
      have hd := serv_decode_rv32i_spec hc.decode_v insn T n
        (by rw [hc.wiring.dec_i_wb_en T, hAckT]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (by intro j hj; rw [hc.wiring.dec_i_wb_en (T + 1 + j)]
            by_cases hlt : T + 1 + j < t₁
            · apply hNoIack (T + 1 + j) (by omega) hlt
            · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using hAcks (T + 1 + j - t₁) (by omega))
        n (Nat.le_refl _)
      simpa [n, show T + 1 + ((t₁ + k) - (T + 1)) = t₁ + k by omega] using hd
    have hOInit : serv_state_m.portSig c.state "o_init" 1 (t₁ + k) = 0#1 := by
      rw [stEqs.o_init_eq (t₁ + k), hId, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
    have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 (t₁ + k) = 1#1 := by
      rw [stEqs.o_ctrl_pc_en_eq (t₁ + k), hCntEn, hOInit]; decide
    have hRdEn : serv_state_m.portSig c.state "o_rf_rd_en" 1 (t₁ + k) = (rv32iDecodeInsn insn).rd_op := by
      rw [stEqs.o_rf_rd_en_eq (t₁ + k), hOInit, show ~~~(0#1) = 1#1 from rfl, bv1_and_one',
          hc.wiring.st_i_rd_op (t₁ + k)]
      apply congrArg ServDecoded.rd_op hDec
    have hWreq : c.o_rf_wreq (t₁ + k) = 0#1 := by
      simp only [ServTopHierState.o_rf_wreq]
      rw [stEqs.o_rf_wreq_eq (t₁ + k), stEqs.last_init_eq (t₁ + k), hOInit, bv1_and_zero',
          hCntEn, show ~~~(1#1) = 0#1 from rfl, BitVec.zero_and,
          hc.wiring.st_i_dbus_ack (t₁ + k), hDack]
      rcases bv1_cases' (serv_state_m.portSig c.state "i_sh_right" 1 (t₁ + k)) with h | h <;>
        simp [h, bv1_and_zero', bv1_or_zero']
    have hRdyRf : rf.o_ready (t₁ + k) = 0#1 := by
      simp only [ServRFModelState.o_ready]; rw [hRr, hConn.i_wreq_eq, hWreq]; rfl
    have hRdyC : c.i_rf_ready (t₁ + k) = 0#1 := by rw [← hConn.o_ready_eq, hRdyRf]
    refine ⟨hIbus, hDbus, hAcks k (Nat.le_refl k), hDack, hRdyRf, hRdyC, hRr, hDec,
            hId, hOInit, hPcEn, hJmp, hRdEn, hCntEn, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stEqs.o_mem_bytecnt_eq (t₁ + k), hC]; apply hD.2.1
    · rw [stEqs.o_cnt0_eq (t₁ + k), hC, hCR]; apply hD.2.2.1
    · rw [stEqs.o_cnt2_eq (t₁ + k), hC, hCR]; apply hD.2.2.2.1
    · rw [stEqs.o_cnt12to31_eq (t₁ + k), hC]; apply hD.2.2.2.2.1
    · rw [stEqs.o_cnt_done_eq (t₁ + k), hC, hCR]; apply hD.2.2.2.2.2
  have h31 := hBody 31 (by omega)
  have hInd31 := hInd 31 (by omega)
  have hRst31 : c.i_rst (t₁ + 31) = 0#1 := hEnv.rst_after (t₁ + 31) (by omega)
  have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₁ + 31) = 1#1 := by
    simpa using h31.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hIbus32 : serv_state_m.netSig c.state "ibus_cyc" 1 (t₁ + 32) = 1#1 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, stEqs.ibus_cyc_nxt (t₁ + 31),
        hDone31, hc.wiring.st_i_rst (t₁ + 31), hRst31, h31.2.2.2.2.2.2.2.2.2.2.1]
    simp [bv1_or_one', bv1_or_zero']
  have hId32 : serv_state_m.netSig c.state "init_done" 1 (t₁ + 32) = 0#1 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, stEqs.init_done_nxt (t₁ + 31),
        hc.wiring.st_i_rst (t₁ + 31), hRst31, hDone31, h31.2.2.2.2.2.2.2.2.2.1, BitVec.zero_and]
    simp
  have hJmp32 : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t₁ + 32) = 0#1 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, stEqs.o_ctrl_jump_nxt (t₁ + 31),
        hc.wiring.st_i_rst (t₁ + 31), hRst31, hDone31, h31.2.2.2.2.2.2.2.2.2.1, BitVec.zero_and]
    simp
  have hCR32 : serv_state_m.netSig c.state "cnt_r" 4 (t₁ + 32) = 0#4 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, stEqs.cnt_r_nxt (t₁ + 31),
        hc.wiring.st_i_rst (t₁ + 31), hRst31, hDone31, hInd31.2.2.2.1,
        hc.wiring.st_i_rf_ready (t₁ + 31), h31.2.2.2.2.2.1]
    decide
  have hC32 : serv_state_m.netSig c.state "o_cnt" 3 (t₁ + 32) = 0#3 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, stEqs.o_cnt_nxt (t₁ + 31),
        hc.wiring.st_i_rst (t₁ + 31), hRst31, hInd31.2.2.2.2.1, hInd31.2.2.2.1]
    decide
  have hRr32 : rf.rreqR (t₁ + 32) = 0#1 := by
    rw [show t₁ + 32 = t₁ + 31 + 1 by omega, hrNext (t₁ + 31), hConn.i_rst_eq, hRst31, hConn.i_rreq_eq]
    simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq (t₁ + 31), hc.wiring.st_i_ibus_ack (t₁ + 31), h31.2.2.1]; rfl
  refine ⟨hBody, hIbus32, hId32, hJmp32, hCR32, hC32, hRr32⟩

/-! ### Decode-Field Bridge Lemmas for All 37 Pure-RV32I Instructions -/

private theorem opcode5_of_opcode7 {insn : BitVec 32} {op7 : BitVec 7}
    (h : insn.extractLsb' 0 7 = op7) :
    insn.extractLsb' 2 5 = op7.extractLsb' 2 5 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  have h2 := congrArg (fun v => v.getLsbD (2 + i)) h
  simpa [BitVec.getLsbD_extractLsb', hi, show 2 + i < 7 by omega] using h2

private theorem bit30_of_funct7 {insn : BitVec 32} {f7 : BitVec 7}
    (h : insn.extractLsb' 25 7 = f7) :
    insn.getLsbD 30 = f7.getLsbD 5 := by
  have h5 := congrArg (fun v => v.getLsbD 5) h
  simpa [BitVec.getLsbD_extractLsb'] using h5

private theorem add_even_even {a b : BitVec 32} (ha : a.getLsbD 0 = false) (hb : b.getLsbD 0 = false) :
    (a + b).getLsbD 0 = false := by
  simp only [BitVec.getLsbD, BitVec.toNat_add, Nat.testBit_zero, decide_eq_false_iff_not] at ha hb ⊢
  omega

private theorem pc_add4_even {pc : BitVec 32} (h : pc.getLsbD 0 = false) :
    (pc + 4#32).getLsbD 0 = false :=
  add_even_even h rfl

private def bvOfBitsAux (f : Nat → Bool) : (n : Nat) → BitVec n
  | 0     => 0#0
  | n + 1 => (BitVec.ofBool (f n) ++ bvOfBitsAux f n).cast (by omega)

private theorem bvOfBitsAux_getLsbD (f : Nat → Bool) (n k : Nat) :
    (bvOfBitsAux f n).getLsbD k = if k < n then f k else false := by
  induction n with
  | zero => simp [bvOfBitsAux]
  | succ n ih =>
    rw [bvOfBitsAux, BitVec.getLsbD_cast, BitVec.getLsbD_append, ih]
    by_cases hkn : k < n
    · simp [hkn, show k < n + 1 by omega]
    · by_cases hke : k = n
      · subst hke; simp [bv1_ofBool_getLsbD0']
      · simp [hkn, show ¬ (k < n + 1) by omega, show k - n ≠ 0 by omega]

private def bv32OfBits (f : Nat → Bool) : BitVec 32 :=
  bvOfBitsAux f 32

private theorem bv32OfBits_getLsbD (f : Nat → Bool) {k : Nat} (hk : k < 32) :
    (bv32OfBits f).getLsbD k = f k := by
  rw [bv32OfBits, bvOfBitsAux_getLsbD]; simp [hk]

private theorem immU_even (insn : BitVec 32) : (immU insn).getLsbD 0 = false := by
  simp only [immU, BitVec.getLsbD_append]; rfl

private theorem immB_even (insn : BitVec 32) : (immB insn).getLsbD 0 = false := by
  simp only [immB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append]; rfl

private theorem immJ_even (insn : BitVec 32) : (immJ insn).getLsbD 0 = false := by
  simp only [immJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append]; rfl

private theorem mask_not1_of_even {x : BitVec 32} (hx : x.getLsbD 0 = false) :
    x &&& ~~~(1#32) = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_and]
  by_cases h0 : i = 0
  · subst h0; rw [hx, Bool.false_and]
  · have h1 : (~~~(1#32)).getLsbD i = true := by revert i hi h0; decide
    rw [h1, Bool.and_true]

private theorem mask_not1_eq_FFFE (x : BitVec 32) :
    x &&& ~~~(1#32) = x &&& 0xFFFFFFFE#32 := by
  rw [show ~~~(1#32) = 0xFFFFFFFE#32 from rfl]

private theorem mask_FFFE_even (x : BitVec 32) : (x &&& 0xFFFFFFFE#32).getLsbD 0 = false := by
  simp [BitVec.getLsbD_and]

private theorem writeReg_x0_zero (regs : Fin 32 → BitVec 32) (rd : BitVec 5) (v : BitVec 32)
    (hx0 : regs ⟨0, by omega⟩ = 0#32) :
    writeReg regs rd v ⟨0, by omega⟩ = 0#32 := by
  by_cases h0 : rd = 0#5
  · subst h0; simpa using hx0
  · have hne : (0 : Nat) ≠ rd.toNat := by
      intro heq; apply h0; apply BitVec.eq_of_toNat_eq; simp [← heq]
    simpa [writeReg, beq_false_of_ne h0, beq_false_of_ne hne] using hx0

private theorem rv32iDecode_lui (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b01101#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧ d.ctrl_utype = 1#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.ctrl_pc_rel = 0#1 ∧ d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 0#4 ∧ d.immdec_en = 14#4 := by decide +revert

private theorem rv32iDecode_auipc (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b00101#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧ d.ctrl_utype = 1#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.ctrl_pc_rel = 1#1 ∧ d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 0#4 ∧ d.immdec_en = 14#4 := by decide +revert

private theorem rv32iDecode_jal (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b11011#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧ d.branch_op = 1#1 ∧ d.cond_branch = 0#1 ∧
    d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧ d.bufreg_rs1_en = 0#1 ∧ d.bufreg_imm_en = 1#1 ∧
    d.bufreg_clr_lsb = 1#1 ∧ d.ctrl_jal_or_jalr = 1#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_pc_rel = 1#1 ∧
    d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 8#4 ∧ d.immdec_en = 14#4 := by decide +revert

private theorem rv32iDecode_jalr (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b11001#5 0#3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧ d.branch_op = 1#1 ∧ d.cond_branch = 0#1 ∧
    d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧ d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧
    d.bufreg_clr_lsb = 0#1 ∧ d.ctrl_jal_or_jalr = 1#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_pc_rel = 0#1 ∧
    d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 10#4 ∧ d.immdec_en = 12#4 := by decide +revert

private theorem rv32iDecode_branch (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1)
    (hf : f3 = 0#3 ∨ f3 = 1#3 ∨ f3 = 4#3 ∨ f3 = 5#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let d := rv32iDecode 0b11000#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 0#1 ∧ d.branch_op = 1#1 ∧ d.cond_branch = 1#1 ∧
    d.bne_or_bge = BitVec.ofBool (f3.getLsbD 0) ∧
    d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧ d.bufreg_rs1_en = 0#1 ∧ d.bufreg_imm_en = 1#1 ∧
    d.bufreg_clr_lsb = 1#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_pc_rel = 1#1 ∧
    d.alu_sub = 1#1 ∧ d.alu_cmp_eq = BitVec.ofBool (f3.extractLsb' 1 2 == 0#2) ∧
    d.alu_cmp_sig = BitVec.ofBool (!(f3.getLsbD 1)) ∧ d.op_b_source = 1#1 ∧
    d.csr_imm_en = 0#1 ∧ d.immdec_ctrl = 15#4 ∧ d.immdec_en = 9#4 := by decide +revert

private theorem rv32iDecode_load (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b00000#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧ d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧
    d.dbus_en = 1#1 ∧ d.mem_cmd = 0#1 ∧ d.mdu_op = 0#1 ∧
    d.mem_word = BitVec.ofBool (f3.getLsbD 1) ∧
    d.mem_half = BitVec.ofBool (f3.getLsbD 0) ∧
    d.mem_signed = BitVec.ofBool (!(f3.getLsbD 2)) ∧
    d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
    d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧
    d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 1#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 2#4 ∧ d.immdec_en = 12#4 := by decide +revert

private theorem rv32iDecode_store (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1) :
    let d := rv32iDecode 0b01000#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 0#1 ∧ d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧
    d.dbus_en = 1#1 ∧ d.mem_cmd = 1#1 ∧ d.mdu_op = 0#1 ∧
    d.mem_word = BitVec.ofBool (f3.getLsbD 1) ∧
    d.mem_half = BitVec.ofBool (f3.getLsbD 0) ∧
    d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
    d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧ d.op_b_source = 1#1 ∧
    d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 1#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 3#4 ∧ d.immdec_en = 9#4 := by decide +revert

private theorem rv32iDecode_opImm_1st (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1)
    (hf : f3 = 0#3 ∨ f3 = 4#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let d := rv32iDecode 0b00100#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧ d.op_b_source = 0#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 2#4 ∧ d.immdec_en = 12#4 ∧
    (f3 = 0#3 → d.alu_sub = 0#1 ∧ d.alu_rd_sel = 1#3) ∧
    (f3 ≠ 0#3 → d.alu_rd_sel = 4#3 ∧ d.alu_bool_op = f3.extractLsb' 0 2) := by
  revert f3 i30 o20 o21 o22 o26; decide

private theorem rv32iDecode_opReg_1st (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1)
    (hf : f3 = 0#3 ∨ f3 = 4#3 ∨ f3 = 6#3 ∨ f3 = 7#3) :
    let d := rv32iDecode 0b01100#5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧ d.op_b_source = 1#1 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_en = 8#4 ∧
    (f3 = 0#3 → d.alu_sub = i30 ∧ d.alu_rd_sel = 1#3) ∧
    (f3 ≠ 0#3 → d.alu_rd_sel = 4#3 ∧ d.alu_bool_op = f3.extractLsb' 0 2) := by
  revert f3 i30 o20 o21 o22 o26; decide

private theorem rv32iDecode_slt (isReg : Bool) (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1)
    (hf : f3 = 2#3 ∨ f3 = 3#3) :
    let op5 := if isReg then 0b01100#5 else 0b00100#5
    let d := rv32iDecode op5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧ d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧
    d.dbus_en = 0#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧ d.op_b_source = BitVec.ofBool isReg ∧
    d.alu_sub = 1#1 ∧ d.alu_cmp_eq = 0#1 ∧ d.alu_cmp_sig = BitVec.ofBool (f3 == 2#3) ∧
    d.alu_rd_sel = 2#3 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 2#4 ∧ d.immdec_en = (if isReg then 8#4 else 12#4) := by
  revert isReg f3 i30 o20 o21 o22 o26; decide

private theorem rv32iDecode_shift (isReg : Bool) (f3 : BitVec 3) (i30 o20 o21 o22 o26 : BitVec 1)
    (hf : f3 = 1#3 ∨ f3 = 5#3) :
    let op5 := if isReg then 0b01100#5 else 0b00100#5
    let d := rv32iDecode op5 f3 i30 o20 o21 o22 o26
    d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧ d.branch_op = 0#1 ∧ d.shift_op = 1#1 ∧
    d.sh_right = BitVec.ofBool (f3 == 5#3) ∧ d.bufreg_sh_signed = i30 ∧
    d.dbus_en = 0#1 ∧ d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 0#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
    d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧
    d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧ d.op_b_source = BitVec.ofBool isReg ∧
    d.alu_rd_sel = (if f3 == 5#3 then 4#3 else 0#3) ∧
    d.alu_bool_op = 1#2 ∧ d.csr_imm_en = 0#1 ∧
    d.immdec_ctrl = 2#4 ∧ d.immdec_en = (if isReg then 8#4 else 12#4) := by
  revert isReg f3 i30 o20 o21 o22 o26; decide

private theorem serv_alu_shift_o_rd {env : NetEnv} (hv : serv_alu_m.valid env) (t : Nat)
    (hSel : serv_alu_m.portSig env "i_rd_sel" 3 t = 0#3 ∨
            (serv_alu_m.portSig env "i_rd_sel" 3 t = 4#3 ∧
             serv_alu_m.portSig env "i_bool_op" 2 t = 1#2)) :
    serv_alu_m.portSig env "o_rd" 1 t = serv_alu_m.portSig env "i_buf" 1 t := by
  have eqs := serv_alu_equations hv
  rw [eqs.o_rd_eq t]
  rcases hSel with h0 | ⟨h4, h1⟩
  · rw [h0]; simp [bv1_and_zero', bv1_or_zero']
  · rw [h4, eqs.result_bool_eq t, h1]
    have h0b : (1#2 : BitVec 2).getLsbD 0 = true := rfl
    have h1b : (1#2 : BitVec 2).getLsbD 1 = false := rfl
    rw [h0b, h1b]
    simp [show ~~~(1#1) = 0#1 from rfl, bv1_and_zero', BitVec.zero_and, bv1_or_zero']

/-- Reusable `pc + 4` control-unit step for all non-jump, non-U instructions (`o_rd = 0#1`). -/
private theorem serv_ctrl_step_plus4 {env : NetEnv} (hv : serv_ctrl_m.valid env) (t₁ : Nat)
    (pcRel : Bool)
    (hCy4   : serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1 t₁ = 0#1)
    (hCyOff : serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1 t₁ = 0#1)
    (hRst   : ∀ k < 32, serv_ctrl_m.portSig env "i_rst" 1 (t₁ + k) = 0#1)
    (hPcEn  : ∀ k < 32, serv_ctrl_m.portSig env "i_pc_en" 1 (t₁ + k) = 1#1)
    (hComp  : ∀ k < 32, serv_ctrl_m.portSig env "i_iscomp" 1 (t₁ + k) = 0#1)
    (hCnt0  : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt0" 1 (t₁ + k) = BitVec.ofBool (k == 0))
    (hCnt2  : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt2" 1 (t₁ + k) = BitVec.ofBool (k == 2))
    (hCnt12 : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt12to31" 1 (t₁ + k) = BitVec.ofBool (12 ≤ k))
    (hJump  : ∀ k < 32, serv_ctrl_m.portSig env "i_jump" 1 (t₁ + k) = 0#1)
    (hJal   : ∀ k < 32, serv_ctrl_m.portSig env "i_jal_or_jalr" 1 (t₁ + k) = 0#1)
    (hUtype : ∀ k < 32, serv_ctrl_m.portSig env "i_utype" 1 (t₁ + k) = 0#1)
    (hPcRel : ∀ k < 32, serv_ctrl_m.portSig env "i_pc_rel" 1 (t₁ + k) = BitVec.ofBool pcRel) :
    serv_ctrl_m.portSig env "o_ibus_adr" 32 (t₁ + 32) =
      serv_ctrl_m.portSig env "o_ibus_adr" 32 t₁ + 4#32 ∧
    (∀ k < 32, serv_ctrl_m.portSig env "o_rd" 1 (t₁ + k) = 0#1) := by
  let bufW : BitVec 32 := bv32OfBits fun i => (serv_ctrl_m.portSig env "i_buf" 1 (t₁ + i)).getLsbD 0
  let immW : BitVec 32 := bv32OfBits fun i => (serv_ctrl_m.portSig env "i_imm" 1 (t₁ + i)).getLsbD 0
  have hCtrl := serv_ctrl_pc_update hv t₁ bufW immW false false false pcRel
    hCy4 hCyOff hRst hPcEn hComp hCnt0 hCnt2 hCnt12 hJump hJal hUtype hPcRel
    (fun k hk => by rw [bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
    (fun k hk => by rw [bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  refine ⟨by simpa using hCtrl.1, fun k hk => by simpa using hCtrl.2 k hk⟩

/-! ### Generic 1-Stage & Stage-2 Finalizers & Register-Address/RF Helpers -/

private theorem serv_finish_1stage {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (res : BitVec 32)
    (hTwo0 : (rv32iDecodeInsn (c.i_ibus_rdt T)).two_stage_op = 0#1)
    (hRd1  : (rv32iDecodeInsn (c.i_ibus_rdt T)).rd_op = 1#1)
    (hEn0  : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 0 = false)
    (hAdr  : c.o_ibus_adr (T + 34) = arch.pc + 4#32)
    (hWdat : ∀ k < 32, c.o_wdata0 (T + 2 + k) = BitVec.ofBool (res.getLsbD k)) :
    (∀ u, T < u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 34)
      { pc := arch.pc + 4#32, regs := writeReg arch.regs ((c.i_ibus_rdt T).extractLsb' 7 5) res } := by
  let insn := c.i_ibus_rdt T
  let rd := insn.extractLsb' 7 5
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have ls := serv_lockstep_1stage hc hrf hConn hEnv hf hAck hTwo0
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hRdAddr : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (T + 2 + k) = rd := by
    have hHold := (serv_immdec_addr_hold hc.immdec_v (T + 1) 32
      (by intro j hj; rw [hc.wiring.imm_i_wb_en (T + 1 + j)]
          cases j with
          | zero => simpa using ps.iack1
          | succ j' => simpa [show T + 1 + (j' + 1) = T + 2 + j' by omega] using (ls.1 j' (by omega)).2.2.1)).1
      (by intro j hj; rw [hc.wiring.imm_i_en (T + 1 + j)]
          cases j with
          | zero =>
            have hd := congrArg (fun d => d.immdec_en.getLsbD 0) ps.dec1
            rw [hEn0] at hd; simpa [servDecodeOutputs] using hd
          | succ j' =>
            have hd := congrArg (fun d => d.immdec_en.getLsbD 0) (ls.1 j' (by omega)).2.2.2.2.2.2.2.1
            rw [hEn0] at hd
            simpa [servDecodeOutputs, show T + 1 + (j' + 1) = T + 2 + j' by omega] using hd)
    intro k hk
    have h := hHold (k + 1) (by omega)
    rw [show T + 1 + (k + 1) = T + 2 + k by omega, ps.rd_addr1] at h
    assumption
  have hRegs34 : rfRegsFin rf (T + 34) = writeReg arch.regs rd res := by
    rw [← ps.regs2]
    have hw := servRFSpec_32cycle_write_rd (syncValid_servRFSpec.mpr hrf) (T + 1) rd res
      ps.rf_ready1
      (fun j hj => ⟨by rw [hConn.i_rst_eq]; apply hEnv.rst_after _ (by omega),
                    by simpa [show T + 1 + 1 + j = T + 2 + j by omega] using (ls.1 j (by omega)).2.2.2.2.1⟩)
      (fun k hk => by
        rw [hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
        rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hc.wiring.rf_i_rd_wen, hc.wiring.rf_i_rd_waddr,
            show T + 1 + 1 + k = T + 2 + k by omega,
            (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
            (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1, hRd1, hRdAddr k hk, bv1_one_and', bv1_one_and'])
      (fun k hk => by
        rw [hConn.i_wreg0_eq]; simp only [ServTopHierState.o_wreg0]
        rw [rfIfEqs.o_wreg0_eq, hc.wiring.rf_i_rd_waddr, show T + 1 + 1 + k = T + 2 + k by omega]
        apply hRdAddr k hk)
      (fun k hk => by
        rw [hConn.i_wdata0_eq, show T + 1 + 1 + k = T + 2 + k by omega]
        apply hWdat k hk)
      (fun k hk => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
    simpa [show T + 1 + 33 = T + 34 by omega, show T + 1 + 1 = T + 2 by omega] using hw
  refine ⟨?_, ⟨by omega, pc_add4_even hf.pc_even, writeReg_x0_zero arch.regs rd res hf.x0_zero,
               hAdr, ls.2.1, ls.2.2.1, ls.2.2.2.1, ls.2.2.2.2.1, ls.2.2.2.2.2.1,
               ls.2.2.2.2.2.2, hRegs34⟩⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · have hk : u - (T + 2) < 32 := by omega
    have huEq : T + 2 + (u - (T + 2)) = u := by omega
    have hb := ls.1 (u - (T + 2)) hk
    rw [huEq] at hb
    refine ⟨hb.1, hb.2.1⟩

private theorem serv_finish_stage2 {c : ServTopHierState} {rf : ServRFModelState} {T t₁ : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (ht1 : T + 2 ≤ t₁)
    (hAckT : c.i_ibus_ack T = 1#1) (hNoIack : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1)
    (hIbus0 : serv_state_m.netSig c.state "ibus_cyc" 1 t₁ = 0#1)
    (hId0   : serv_state_m.netSig c.state "init_done" 1 t₁ = 1#1)
    (hCR0   : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4)
    (hC0    : serv_state_m.netSig c.state "o_cnt" 3 t₁ = 0#3)
    (hRr0   : rf.rreqR t₁ = 0#1)
    (hRdyPrev : rf.o_ready (t₁ - 1) = 1#1)
    (hRegs1 : rfRegsFin rf t₁ = arch.regs)
    (hx0    : arch.regs ⟨0, by omega⟩ = 0#32)
    (pc' res : BitVec 32)
    (hpcEven : pc'.getLsbD 0 = false)
    (hAdr   : c.o_ibus_adr (t₁ + 32) = pc')
    (hWb    : ((rv32iDecodeInsn (c.i_ibus_rdt T)).rd_op = 0#1) ∨
              ((rv32iDecodeInsn (c.i_ibus_rdt T)).rd_op = 1#1 ∧
               (∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = (c.i_ibus_rdt T).extractLsb' 7 5) ∧
               (∀ k < 32, c.o_wdata0 (t₁ + k) = BitVec.ofBool (res.getLsbD k)))) :
    let insn := c.i_ibus_rdt T
    let rd := insn.extractLsb' 7 5
    let regs' := if (rv32iDecodeInsn insn).rd_op == 1#1 then writeReg arch.regs rd res else arch.regs
    (∀ k < 32, c.o_ibus_cyc (t₁ + k) = 0#1 ∧ c.o_dbus_cyc (t₁ + k) = 0#1) ∧
    AtFetch c rf (t₁ + 32) { pc := pc', regs := regs' } := by
  intro insn rd regs'
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv ht1 hAckT hNoIack hIbus0 hId0 hCR0 hC0 hRr0
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have ht1Pos : 1 ≤ t₁ := by omega
  have hRegsOut : rfRegsFin rf (t₁ + 32) = regs' ∧ regs' ⟨0, by omega⟩ = 0#32 := by
    rcases hWb with hRd0 | ⟨hRd1, hRdAddr, hWdat⟩
    · have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) t₁ 32
        (fun k hk => by
          rw [hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
          rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_rd_wen, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1,
              hRd0, BitVec.zero_and, bv1_and_zero'])
        (fun k hk => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
      have hReq : regs' = arch.regs := by simp [regs', insn, hRd0]
      refine ⟨?_, by rw [hReq]; apply hx0⟩
      rw [hReq, ← hRegs1]; funext i; simp only [rfRegsFin, hPres]
    · have hReq : regs' = writeReg arch.regs rd res := by simp [regs', insn, hRd1]
      have hw := servRFSpec_32cycle_write_rd (syncValid_servRFSpec.mpr hrf) (t₁ - 1) rd res
        hRdyPrev
        (fun j hj => ⟨by rw [hConn.i_rst_eq]; apply hEnv.rst_after _ (by omega),
                      by simpa [show t₁ - 1 + 1 + j = t₁ + j by omega] using (ls2.1 j (by omega)).2.2.2.2.1⟩)
        (fun k hk => by
          rw [hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
          rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hc.wiring.rf_i_rd_wen, hc.wiring.rf_i_rd_waddr,
              show t₁ - 1 + 1 + k = t₁ + k by omega,
              (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
              (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1, hRd1, hRdAddr k hk, bv1_one_and', bv1_one_and'])
        (fun k hk => by
          rw [hConn.i_wreg0_eq]; simp only [ServTopHierState.o_wreg0]
          rw [rfIfEqs.o_wreg0_eq, hc.wiring.rf_i_rd_waddr, show t₁ - 1 + 1 + k = t₁ + k by omega]
          apply hRdAddr k hk)
        (fun k hk => by
          rw [hConn.i_wdata0_eq, show t₁ - 1 + 1 + k = t₁ + k by omega]
          apply hWdat k hk)
        (fun k hk => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
      refine ⟨?_, by rw [hReq]; apply writeReg_x0_zero arch.regs rd res hx0⟩
      rw [hReq, ← hRegs1]
      simpa [show t₁ - 1 + 33 = t₁ + 32 by omega, show t₁ - 1 + 1 = t₁ by omega] using hw
  refine ⟨fun k hk => ⟨(ls2.1 k hk).1, (ls2.1 k hk).2.1⟩,
          ⟨by omega, hpcEven, hRegsOut.2, hAdr, ls2.2.1, ls2.2.2.1, ls2.2.2.2.1,
           ls2.2.2.2.2.1, ls2.2.2.2.2.2.1, ls2.2.2.2.2.2.2, hRegsOut.1⟩⟩

/-! ### Helper: Unified Stage-1/2 Register-Address Hold & RF Read Helpers -/

/-- Hold `o_rd_addr` across `n` cycles from `T + 1` whenever `i_wb_en = 0` and `immdec_en[0] = false`. -/
private theorem serv_hold_rd_addr {c : ServTopHierState} {T n : Nat}
    (hc : c.valid) (hAckT : c.i_ibus_ack T = 1#1)
    (hNoIack : ∀ k < n, c.i_ibus_ack (T + 1 + k) = 0#1)
    (hEn0 : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 0 = false) :
    ∀ k ≤ n, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (T + 1 + k) =
      (c.i_ibus_rdt T).extractLsb' 7 5 := by
  have hLatch := (serv_immdec_addr_latch hc.immdec_v (c.i_ibus_rdt T) T
    (by rw [hc.wiring.imm_i_wb_en T, hAckT]) (by rw [hc.wiring.imm_i_wb_rdt T])).1
  have hHold := (serv_immdec_addr_hold hc.immdec_v (T + 1) n
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, hNoIack k hk])).1
    (fun k hk => by
      rw [hc.wiring.imm_i_en]
      have hd := serv_decode_rv32i_spec hc.decode_v (c.i_ibus_rdt T) T n
        (by rw [hc.wiring.dec_i_wb_en T, hAckT]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (fun j hj => by rw [hc.wiring.dec_i_wb_en, hNoIack j hj]) k (by omega)
      have h0 := congrArg (fun d => d.immdec_en.getLsbD 0) hd
      rw [hEn0] at h0; simpa [servDecodeOutputs] using h0)
  intro k hk; rw [hHold k hk, hLatch]

/-- Hold `o_rs1_addr` across `n` cycles from `T + 1` whenever `i_wb_en = 0` and `immdec_en[1] = false`. -/
private theorem serv_hold_rs1_addr {c : ServTopHierState} {T n : Nat}
    (hc : c.valid) (hAckT : c.i_ibus_ack T = 1#1)
    (hNoIack : ∀ k < n, c.i_ibus_ack (T + 1 + k) = 0#1)
    (hEn1 : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 1 = false) :
    ∀ k ≤ n, serv_immdec_m.portSig c.immdec "o_rs1_addr" 5 (T + 1 + k) =
      (c.i_ibus_rdt T).extractLsb' 15 5 := by
  have hLatch := (serv_immdec_addr_latch hc.immdec_v (c.i_ibus_rdt T) T
    (by rw [hc.wiring.imm_i_wb_en T, hAckT]) (by rw [hc.wiring.imm_i_wb_rdt T])).2.1
  have hHold := (serv_immdec_addr_hold hc.immdec_v (T + 1) n
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, hNoIack k hk])).2.1
    (fun k hk => by
      rw [hc.wiring.imm_i_en]
      have hd := serv_decode_rv32i_spec hc.decode_v (c.i_ibus_rdt T) T n
        (by rw [hc.wiring.dec_i_wb_en T, hAckT]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (fun j hj => by rw [hc.wiring.dec_i_wb_en, hNoIack j hj]) k (by omega)
      have h1 := congrArg (fun d => d.immdec_en.getLsbD 1) hd
      rw [hEn1] at h1; simpa [servDecodeOutputs] using h1)
  intro k hk; rw [hHold k hk, hLatch]

/-- Hold `o_rs2_addr` across `n` cycles from `T + 1` whenever `i_wb_en = 0` and `immdec_en[2] = false`. -/
private theorem serv_hold_rs2_addr {c : ServTopHierState} {T n : Nat}
    (hc : c.valid) (hAckT : c.i_ibus_ack T = 1#1)
    (hNoIack : ∀ k < n, c.i_ibus_ack (T + 1 + k) = 0#1)
    (hEn2 : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 2 = false) :
    ∀ k ≤ n, serv_immdec_m.portSig c.immdec "o_rs2_addr" 5 (T + 1 + k) =
      (c.i_ibus_rdt T).extractLsb' 20 5 := by
  have hLatch := (serv_immdec_addr_latch hc.immdec_v (c.i_ibus_rdt T) T
    (by rw [hc.wiring.imm_i_wb_en T, hAckT]) (by rw [hc.wiring.imm_i_wb_rdt T])).2.2.1
  have hHold := (serv_immdec_addr_hold hc.immdec_v (T + 1) n
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, hNoIack k hk])).2.2
    (fun k hk => by
      rw [hc.wiring.imm_i_en]
      have hd := serv_decode_rv32i_spec hc.decode_v (c.i_ibus_rdt T) T n
        (by rw [hc.wiring.dec_i_wb_en T, hAckT]) (by rw [hc.wiring.dec_i_wb_rdt T])
        (fun j hj => by rw [hc.wiring.dec_i_wb_en, hNoIack j hj]) k (by omega)
      have h2 := congrArg (fun d => d.immdec_en.getLsbD 2) hd
      rw [hEn2] at h2; simpa [servDecodeOutputs] using h2)
  intro k hk; rw [hHold k hk, hLatch]

/-- Read `rs1` over Stage 1 / 1-stage (`T + 2 .. T + 33`) into `rf_if.o_rs1`. -/
private theorem serv_stage1_read_rs1 {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hIack : ∀ k < 32, c.i_ibus_ack (T + 2 + k) = 0#1)
    (hRdy  : ∀ j < 31, rf.o_ready (T + 2 + j) = 0#1)
    (hEn1  : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 1 = false) :
    ∀ k < 32, serv_rf_if_m.portSig c.rfIf "o_rs1" 1 (T + 2 + k) =
      BitVec.ofBool ((readReg arch.regs ((c.i_ibus_rdt T).extractLsb' 15 5)).getLsbD k) := by
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hAddr := serv_hold_rs1_addr hc hAck (n := 32)
    (fun j hj => by cases j with
      | zero => simpa using ps.iack1
      | succ j' => simpa [show T + 1 + (j' + 1) = T + 2 + j' by omega] using hIack j' (by omega)) hEn1
  have hRd := servRFSpec_32cycle_read0 (syncValid_servRFSpec.mpr hrf) (T + 1)
    ((c.i_ibus_rdt T).extractLsb' 15 5) ps.rf_ready1
    (fun j hj => ⟨by rw [hConn.i_rst_eq]; apply hEnv.rst_after _ (by omega),
                  by simpa [show T + 1 + 1 + j = T + 2 + j by omega] using hRdy j hj⟩)
    (fun k hk => by
      rw [hConn.i_rreg0_eq]; simp only [ServTopHierState.o_rreg0]
      rw [rfIfEqs.o_rreg0_eq, hc.wiring.rf_i_rs1_raddr]
      simpa [show T + 1 + 1 + k = T + 1 + (k + 1) by omega] using hAddr (k + 1) (by omega))
  intro k hk
  rw [rfIfEqs.o_rs1_eq, hc.wiring.rf_i_rdata0, ← hConn.o_rdata0_eq]
  have hrk := hRd k hk
  rw [show T + 1 + 1 + k = T + 2 + k by omega, show T + 1 + 1 = T + 2 by omega] at hrk
  rw [hrk, ← readReg_rfRegsFin hrf (T + 2), ps.regs2]

/-- Read `rs2` over Stage 1 / 1-stage (`T + 2 .. T + 33`) into `rf_if.o_rs2`. -/
private theorem serv_stage1_read_rs2 {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hIack : ∀ k < 32, c.i_ibus_ack (T + 2 + k) = 0#1)
    (hRdy  : ∀ j < 31, rf.o_ready (T + 2 + j) = 0#1)
    (hEn2  : ((rv32iDecodeInsn (c.i_ibus_rdt T)).immdec_en).getLsbD 2 = false) :
    ∀ k < 32, serv_rf_if_m.portSig c.rfIf "o_rs2" 1 (T + 2 + k) =
      BitVec.ofBool ((readReg arch.regs ((c.i_ibus_rdt T).extractLsb' 20 5)).getLsbD k) := by
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hAddr := serv_hold_rs2_addr hc hAck (n := 32)
    (fun j hj => by cases j with
      | zero => simpa using ps.iack1
      | succ j' => simpa [show T + 1 + (j' + 1) = T + 2 + j' by omega] using hIack j' (by omega)) hEn2
  have hRd := servRFSpec_32cycle_read1 (syncValid_servRFSpec.mpr hrf) (T + 1)
    ((c.i_ibus_rdt T).extractLsb' 20 5) ps.rf_ready1
    (fun j hj => ⟨by rw [hConn.i_rst_eq]; apply hEnv.rst_after _ (by omega),
                  by simpa [show T + 1 + 1 + j = T + 2 + j by omega] using hRdy j hj⟩)
    (fun k hk => by
      rw [hConn.i_rreg1_eq]; simp only [ServTopHierState.o_rreg1]
      rw [rfIfEqs.o_rreg1_eq, hc.wiring.rf_i_rs2_raddr]
      simpa [show T + 1 + 1 + k = T + 1 + (k + 1) by omega] using hAddr (k + 1) (by omega))
  intro k hk
  rw [rfIfEqs.o_rs2_eq, hc.wiring.rf_i_rdata1, ← hConn.o_rdata1_eq]
  have hrk := hRd k hk
  rw [show T + 1 + 1 + k = T + 2 + k by omega, show T + 1 + 1 = T + 2 by omega] at hrk
  rw [hrk, ← readReg_rfRegsFin hrf (T + 2), ps.regs2]

/-! ### Family 1: `LUI` and `AUIPC` (2 instructions) -/

private theorem serv_exec_utype {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (pcRel : Bool)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = if pcRel then 0b00101#5 else 0b01101#5) :
    let insn := c.i_ibus_rdt T
    let res := if pcRel then arch.pc + immU insn else immU insn
    (∀ u, T < u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 34) { pc := arch.pc + 4#32, regs := writeReg arch.regs (insn.extractLsb' 7 5) res } := by
  intro insn res
  let t₀ := T + 2
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧
      d.ctrl_utype = 1#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_pc_rel = BitVec.ofBool pcRel ∧
      d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = 0#4 ∧ d.immdec_en = 14#4 := by
    cases pcRel
    · simpa [rv32iDecodeInsn, insn, hOp5] using rv32iDecode_lui (insn.extractLsb' 12 3)
        (BitVec.ofBool (insn.getLsbD 30)) (BitVec.ofBool (insn.getLsbD 20))
        (BitVec.ofBool (insn.getLsbD 21)) (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
    · simpa [rv32iDecodeInsn, insn, hOp5] using rv32iDecode_auipc (insn.extractLsb' 12 3)
        (BitVec.ofBool (insn.getLsbD 30)) (BitVec.ofBool (insn.getLsbD 20))
        (BitVec.ofBool (insn.getLsbD 21)) (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  have ls := serv_lockstep_1stage hc hrf hConn hEnv hf hAck hD'.1
  have hImmSpec := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 0#4 14#4 T
    (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
    (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, (ls.1 k hk).2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_cnt_done, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])).2.2.2.1 ⟨rfl, rfl⟩
  let immW : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₀ + i)).getLsbD 0
  let bufW : BitVec 32 := bv32OfBits fun i => (serv_bufreg_m.portSig c.bufreg "o_q" 1 (t₀ + i)).getLsbD 0
  have hImmMask : immW &&& 0xFFFFF000#32 = immU insn := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
        BitVec.getLsbD_and, bv32OfBits_getLsbD _ hi]
    by_cases h12 : 12 ≤ i
    · have hm : (0xFFFFF000#32 : BitVec 32).getLsbD i = true := by
        have : ∀ k < 32, 12 ≤ k → (0xFFFFF000#32 : BitVec 32).getLsbD k = true := by decide
        apply this i hi h12
      rw [hm, Bool.and_true, hImmSpec i hi h12, bv1_ofBool_getLsbD0']
    · have hm : (0xFFFFF000#32 : BitVec 32).getLsbD i = false := by
        have : ∀ k < 12, (0xFFFFF000#32 : BitVec 32).getLsbD k = false := by decide
        apply this i (by omega)
      rw [hm, Bool.and_false]
      unfold immU; rw [BitVec.getLsbD_append]; simp [show i < 12 by omega]
  have hCtrl := serv_ctrl_pc_update hc.ctrl_v t₀ bufW immW false false true pcRel
    ps.ctrl_cy4_2 ps.ctrl_cyoff2
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.1]; rfl)
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.ctrl_utype (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.ctrl_pc_rel (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_buf, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
    (fun k hk => by rw [hc.wiring.ctrl_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hPc2 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₀ = arch.pc := ps.ibus_adr2
  have hResEq : ((if pcRel then arch.pc else 0#32) + (immW &&& 0xFFFFF000#32)) &&& ~~~(1#32) = res := by
    rw [hImmMask]; cases pcRel
    · simp only [res, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
      apply mask_not1_of_even (immU_even insn)
    · simp only [res, ↓reduceIte]
      apply mask_not1_of_even (add_even_even hf.pc_even (immU_even insn))
  apply serv_finish_1stage hc hrf hConn hEnv hf hAck res
    hD'.1 hD'.2.1 (by rw [hD'.2.2.2.2.2.2.2.2.2]; rfl)
    (by have h1 := hCtrl.1; simp only [ServTopHierState.o_ibus_adr]
        rw [show T + 34 = t₀ + 32 by omega, h1]; simp [hPc2])
    (fun k hk => by
      simp only [ServTopHierState.o_wdata0]
      rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en]
      have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls.1 k hk).2.2.2.2.2.2.2.1
      have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls.1 k hk).2.2.2.2.2.2.2.1
      rw [show T + 2 + k = t₀ + k from rfl, hRa, hRm, bv1_and_zero', bv1_and_zero', bv1_or_zero', bv1_or_zero']
      have h2 := hCtrl.2 k hk
      rw [hPc2] at h2
      simp only [Bool.false_eq_true, ↓reduceIte, BitVec.or_zero] at h2
      rwa [hResEq] at h2)

/-! ### Family 2: 1-Stage ALU Ops (`ADDI`/`XORI`/`ORI`/`ANDI`/`ADD`/`SUB`/`XOR`/`OR`/`AND`, 9 instructions) -/

private theorem serv_exec_alu1stage {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (isReg : Bool) (op : AluOp)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = if isReg then 0b01100#5 else 0b00100#5)
    (hOp  : (op = .add ∧ (c.i_ibus_rdt T).extractLsb' 12 3 = 0#3 ∧ (isReg → (c.i_ibus_rdt T).getLsbD 30 = false)) ∨
            (op = .sub ∧ isReg = true ∧ (c.i_ibus_rdt T).extractLsb' 12 3 = 0#3 ∧ (c.i_ibus_rdt T).getLsbD 30 = true) ∨
            (op = .xor ∧ (c.i_ibus_rdt T).extractLsb' 12 3 = 4#3) ∨
            (op = .or  ∧ (c.i_ibus_rdt T).extractLsb' 12 3 = 6#3) ∨
            (op = .and ∧ (c.i_ibus_rdt T).extractLsb' 12 3 = 7#3)) :
    let insn := c.i_ibus_rdt T
    let a := readReg arch.regs (insn.extractLsb' 15 5)
    let b := if isReg then readReg arch.regs (insn.extractLsb' 20 5) else immI insn
    let res := execAluOp op a b
    (∀ u, T < u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 34) { pc := arch.pc + 4#32, regs := writeReg arch.regs (insn.extractLsb' 7 5) res } := by
  intro insn a b res
  let t₀ := T + 2
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have hf3 : insn.extractLsb' 12 3 = 0#3 ∨ insn.extractLsb' 12 3 = 4#3 ∨
             insn.extractLsb' 12 3 = 6#3 ∨ insn.extractLsb' 12 3 = 7#3 := by
    rcases hOp with ⟨_, h, _⟩ | ⟨_, _, h, _⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> simp [insn, h]
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 0#1 ∧ d.rd_op = 1#1 ∧
      d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧
      d.op_b_source = BitVec.ofBool isReg ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_en.getLsbD 0 = false ∧ d.immdec_en.getLsbD 1 = false ∧
      (isReg = true → d.immdec_en.getLsbD 2 = false) ∧
      (isReg = false → d.immdec_ctrl = 2#4 ∧ d.immdec_en = 12#4) ∧
      (insn.extractLsb' 12 3 = 0#3 →
        d.alu_sub = (if isReg then BitVec.ofBool (insn.getLsbD 30) else 0#1) ∧ d.alu_rd_sel = 1#3) ∧
      (insn.extractLsb' 12 3 ≠ 0#3 →
        d.alu_rd_sel = 4#3 ∧ d.alu_bool_op = (insn.extractLsb' 12 3).extractLsb' 0 2) := by
    cases isReg
    · have hd := rv32iDecode_opImm_1st (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
        (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
        (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26)) hf3
      simp only [rv32iDecodeInsn, insn, hOp5, Bool.false_eq_true, ↓reduceIte] at hd ⊢
      refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
              hd.2.2.2.2.2.2.2.1, by rw [hd.2.2.2.2.2.2.2.2.2.1]; rfl,
              by rw [hd.2.2.2.2.2.2.2.2.2.1]; rfl, fun h => False.elim h,
              fun _ => ⟨hd.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.1⟩,
              hd.2.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2.2⟩
    · have hd := rv32iDecode_opReg_1st (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
        (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
        (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26)) hf3
      simp only [rv32iDecodeInsn, insn, hOp5, ↓reduceIte] at hd ⊢
      refine ⟨hd.1, hd.2.1, hd.2.2.1, hd.2.2.2.1, hd.2.2.2.2.1, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
              hd.2.2.2.2.2.2.2.1, by rw [hd.2.2.2.2.2.2.2.2.1]; rfl,
              by rw [hd.2.2.2.2.2.2.2.2.1]; rfl, fun _ => by rw [hd.2.2.2.2.2.2.2.2.1]; rfl,
              (by intro h; cases h), hd.2.2.2.2.2.2.2.2.2.1, hd.2.2.2.2.2.2.2.2.2.2⟩
  have ls := serv_lockstep_1stage hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (ls.1 k hk).2.2.1) (fun j hj => (ls.1 j (by omega)).2.2.2.2.1) hD'.2.2.2.2.2.2.2.2.2.1
  have hOpB : ∀ k < 32, serv_bufreg2_m.portSig c.bufreg2 "o_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k) := by
    cases isReg with
    | true =>
      have hRs2 := serv_stage1_read_rs2 hc hrf hConn hEnv hf hAck
        (fun k hk => (ls.1 k hk).2.2.1) (fun j hj => (ls.1 j (by omega)).2.2.2.2.1) (hD'.2.2.2.2.2.2.2.2.2.2.1 rfl)
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_rs2]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.op_b_source (ls.1 k hk).2.2.2.2.2.2.2.1
      rw [hSel]; simpa [b, t₀] using hRs2 k hk
    | false =>
      have ⟨hIC, hIE⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.1 rfl
      have hImm := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 2#4 12#4 T
        (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
        (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
        (fun k hk => by rw [hc.wiring.imm_i_wb_en, (ls.1 k hk).2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hIC] using congrArg ServDecoded.immdec_ctrl (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hIE] using congrArg ServDecoded.immdec_en (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_cnt_done, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])).1 ⟨Or.inl rfl, rfl⟩
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_imm]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.op_b_source (ls.1 k hk).2.2.2.2.2.2.2.1
      rw [hSel]; simpa [b, t₀] using hImm k hk
  have hBuf0 : ∀ k < 32, serv_bufreg_m.portSig c.bufreg "o_q" 1 (t₀ + k) = 0#1 := by
    intro k hk; rw [bufEqs.o_q_eq, hc.wiring.buf_i_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, bv1_and_zero']
  have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₀ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
    ps.ctrl_cy4_2 ps.ctrl_cyoff2
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.ctrl_utype (ls.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn, t₀] using congrArg ServDecoded.ctrl_pc_rel (ls.1 k hk).2.2.2.2.2.2.2.1)
  have hAluOut : ∀ k < 32, serv_alu_m.portSig c.alu "o_rd" 1 (t₀ + k) = BitVec.ofBool (res.getLsbD k) := by
    rcases hOp with ⟨rfl, hf30, hi30⟩ | ⟨rfl, rfl, hf30, hi30⟩ | ⟨rfl, hf34⟩ | ⟨rfl, hf36⟩ | ⟨rfl, hf37⟩
    · -- ADD / ADDI
      have ⟨hSub0, hSel1⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.2.1 hf30
      have hSubEq : (rv32iDecodeInsn insn).alu_sub = 0#1 := by
        cases isReg
        · simpa using hSub0
        · rw [show insn = c.i_ibus_rdt T from rfl] at hSub0 ⊢
          rw [hi30 rfl] at hSub0; simpa using hSub0
      have hAdd := serv_alu_rv32i_addsub hc.alu_v a b false t₀
        (by rw [ps.alu_cy2, hSubEq]; rfl)
        (fun k hk => by rw [hc.wiring.alu_i_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.alu_i_sub]; simpa [servDecodeOutputs, insn, t₀, hSubEq] using congrArg ServDecoded.alu_sub (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
        (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, t₀, hSel1] using congrArg ServDecoded.alu_rd_sel (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_buf]; apply hBuf0 k hk)
      intro k hk; simpa [res, execAluOp] using hAdd k hk
    · -- SUB
      have ⟨hSub1, hSel1⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.2.1 hf30
      have hSubEq : (rv32iDecodeInsn insn).alu_sub = 1#1 := by
        rw [show insn = c.i_ibus_rdt T from rfl] at hSub1 ⊢
        rw [hi30] at hSub1; simpa using hSub1
      have hSub := serv_alu_rv32i_addsub hc.alu_v a b true t₀
        (by rw [ps.alu_cy2, hSubEq]; rfl)
        (fun k hk => by rw [hc.wiring.alu_i_en, (ls.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.alu_i_sub]; simpa [servDecodeOutputs, insn, t₀, hSubEq] using congrArg ServDecoded.alu_sub (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
        (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, t₀, hSel1] using congrArg ServDecoded.alu_rd_sel (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_buf]; apply hBuf0 k hk)
      intro k hk; simpa [res, execAluOp] using hSub k hk
    · -- XOR / XORI
      have ⟨hSel4, hBool⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [show insn = c.i_ibus_rdt T from rfl, hf34]; decide)
      have hBoolEq : (rv32iDecodeInsn insn).alu_bool_op = 0#2 := by rw [hBool, show insn = c.i_ibus_rdt T from rfl, hf34]; rfl
      have hB := serv_alu_rv32i_bool hc.alu_v 0#2 a b t₀
        (fun k hk => by rw [hc.wiring.alu_i_bool_op]; simpa [servDecodeOutputs, insn, t₀, hBoolEq] using congrArg ServDecoded.alu_bool_op (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
        (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, t₀, hSel4] using congrArg ServDecoded.alu_rd_sel (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_buf]; apply hBuf0 k hk)
      intro k hk; simpa [res, execAluOp, rvBoolOp32] using hB k hk
    · -- OR / ORI
      have ⟨hSel4, hBool⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [show insn = c.i_ibus_rdt T from rfl, hf36]; decide)
      have hBoolEq : (rv32iDecodeInsn insn).alu_bool_op = 2#2 := by rw [hBool, show insn = c.i_ibus_rdt T from rfl, hf36]; rfl
      have hB := serv_alu_rv32i_bool hc.alu_v 2#2 a b t₀
        (fun k hk => by rw [hc.wiring.alu_i_bool_op]; simpa [servDecodeOutputs, insn, t₀, hBoolEq] using congrArg ServDecoded.alu_bool_op (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
        (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, t₀, hSel4] using congrArg ServDecoded.alu_rd_sel (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_buf]; apply hBuf0 k hk)
      intro k hk; simpa [res, execAluOp, rvBoolOp32] using hB k hk
    · -- AND / ANDI
      have ⟨hSel4, hBool⟩ := hD'.2.2.2.2.2.2.2.2.2.2.2.2.2 (by rw [show insn = c.i_ibus_rdt T from rfl, hf37]; decide)
      have hBoolEq : (rv32iDecodeInsn insn).alu_bool_op = 3#2 := by rw [hBool, show insn = c.i_ibus_rdt T from rfl, hf37]; rfl
      have hB := serv_alu_rv32i_bool hc.alu_v 3#2 a b t₀
        (fun k hk => by rw [hc.wiring.alu_i_bool_op]; simpa [servDecodeOutputs, insn, t₀, hBoolEq] using congrArg ServDecoded.alu_bool_op (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
        (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, t₀, hSel4] using congrArg ServDecoded.alu_rd_sel (ls.1 k hk).2.2.2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_buf]; apply hBuf0 k hk)
      intro k hk; simpa [res, execAluOp, rvBoolOp32] using hB k hk
  have hPc2 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₀ = arch.pc := ps.ibus_adr2
  apply serv_finish_1stage hc hrf hConn hEnv hf hAck res
    hD'.1 hD'.2.1 hD'.2.2.2.2.2.2.2.2.1
    (by have h1 := hCtrl.1; simp only [ServTopHierState.o_ibus_adr]
        rw [show T + 34 = t₀ + 32 by omega, h1, hPc2])
    (fun k hk => by
      simp only [ServTopHierState.o_wdata0]
      rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_alu_rd,
          hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en, show T + 2 + k = t₀ + k from rfl, hCtrl.2 k hk]
      have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₀ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls.1 k hk).2.2.2.2.2.2.2.1
      have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls.1 k hk).2.2.2.2.2.2.2.1
      rw [hRa, hRm, bv1_and_one', bv1_and_zero', bv1_zero_or', bv1_or_zero']
      apply hAluOut k hk)

/-! ### Family 3: `JAL` and `JALR` (2 instructions) -/

private theorem serv_exec_jump {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (isJalr : Bool)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = if isJalr then 0b11001#5 else 0b11011#5)
    (hF3  : isJalr = true → (c.i_ibus_rdt T).extractLsb' 12 3 = 0#3) :
    let insn := c.i_ibus_rdt T
    let target := if isJalr then (readReg arch.regs (insn.extractLsb' 15 5) + immI insn) &&& 0xFFFFFFFE#32
                  else arch.pc + immJ insn
    (∀ u, T < u → u < T + 66 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 66) { pc := target, regs := writeReg arch.regs (insn.extractLsb' 7 5) (arch.pc + 4#32) } := by
  intro insn target
  let t₀ := T + 2
  let t₁ := T + 34
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧
      d.branch_op = 1#1 ∧ d.cond_branch = 0#1 ∧ d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧
      d.bufreg_rs1_en = BitVec.ofBool isJalr ∧ d.bufreg_imm_en = 1#1 ∧
      d.bufreg_clr_lsb = BitVec.ofBool (!isJalr) ∧ d.ctrl_jal_or_jalr = 1#1 ∧
      d.ctrl_utype = 0#1 ∧ d.ctrl_pc_rel = BitVec.ofBool (!isJalr) ∧
      d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 0#1 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = (if isJalr then 10#4 else 8#4) ∧
      d.immdec_en = (if isJalr then 12#4 else 14#4) := by
    cases isJalr
    · simpa [rv32iDecodeInsn, insn, hOp5] using rv32iDecode_jal (insn.extractLsb' 12 3)
        (BitVec.ofBool (insn.getLsbD 30)) (BitVec.ofBool (insn.getLsbD 20))
        (BitVec.ofBool (insn.getLsbD 21)) (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
    · simpa [rv32iDecodeInsn, insn, hOp5, hF3 rfl] using rv32iDecode_jalr
        (BitVec.ofBool (insn.getLsbD 30)) (BitVec.ofBool (insn.getLsbD 20))
        (BitVec.ofBool (insn.getLsbD 21)) (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  have ls1 := serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  -- `take_branch (t₀ + 31) = 1#1` and `o_rf_wreq (t₀ + 31) = 1#1`
  have hTake : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = 1#1 := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op, hc.wiring.st_i_cond_br]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hCb : serv_decode_m.portSig c.decode "o_cond_branch" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.cond_branch (ls1.1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, hCb, show ~~~(0#1) = 1#1 from rfl, bv1_one_or', bv1_and_one']
  have hWreq31 : c.o_rf_wreq (t₀ + 31) = 1#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
      simpa [t₀] using (ls1.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hBr, hDone31, (ls1.1 31 (by omega)).2.2.2.2.2.2.1, bv1_and_one', bv1_and_one', bv1_or_one', bv1_one_or']
  -- Stage 1 `bufreg` captures `bufVal` (`rs1 + immI` for JALR, `immJ` for JAL)
  let immW : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₀ + i)).getLsbD 0
  let rs1W : BitVec 32 := bv32OfBits fun i => (serv_rf_if_m.portSig c.rfIf "o_rs1" 1 (t₀ + i)).getLsbD 0
  have hBuf1 := serv_bufreg_stage1_addr hc.bufreg_v rs1W immW isJalr true (!isJalr) t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (ls1.1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
    (fun k hk => by rw [hc.wiring.buf_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hBufData : serv_bufreg_m.netSig c.bufreg "data" 32 t₁ =
      if isJalr then readReg arch.regs (insn.extractLsb' 15 5) + immI insn else immJ insn := by
    have hDataEq : serv_bufreg_m.netSig c.bufreg "data" 32 t₁ =
        (if isJalr then rs1W else 0#32) + (if !isJalr then immW &&& ~~~(1#32) else immW) := by
      have heq := hBuf1.1
      rw [(serv_bufreg_equations hc.bufreg_v).o_ext_rs1_eq] at heq
      simpa [t₀, t₁] using heq
    rw [hDataEq]
    have hImmS := serv_immdec_rv32i_spec_idle1 hc.immdec_v insn (if isJalr then 10#4 else 8#4)
      (if isJalr then 12#4 else 14#4) T
      (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
      (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
      (fun k hk => by rw [hc.wiring.imm_i_wb_en, (ls1.1 k hk).2.2.1])
      (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (ls1.1 k hk).2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (ls1.1 k hk).2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (ls1.1 k hk).2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    cases isJalr with
    | true =>
      have hImmI := hImmS.1 ⟨Or.inr rfl, rfl⟩
      have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
        (fun k hk => (ls1.1 k hk).2.2.1) (fun j hj => (ls1.2.1 j hj).1)
        (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
      have hRs1Eq : rs1W = readReg arch.regs (insn.extractLsb' 15 5) := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
            bv32OfBits_getLsbD _ hi, show t₀ + i = T + 2 + i from rfl, hRs1 i hi, bv1_ofBool_getLsbD0']
      have hImmEq : immW = immI insn := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
            bv32OfBits_getLsbD _ hi, show t₀ + i = T + 2 + i from rfl, hImmI i hi, bv1_ofBool_getLsbD0']
      simp [hRs1Eq, hImmEq]
    | false =>
      have hImmJ := hImmS.2.2.2.2 ⟨rfl, rfl⟩
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, BitVec.zero_add]
      apply BitVec.eq_of_getElem_eq; intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
          BitVec.getLsbD_and, bv32OfBits_getLsbD _ hi]
      cases i with
      | zero => rw [immJ_even insn]; simp
      | succ j =>
        have hNot1 : (~~~(1#32) : BitVec 32).getLsbD (j + 1) = true := by
          have : ∀ k < 32, 1 ≤ k → (~~~(1#32) : BitVec 32).getLsbD k = true := by decide
          apply this (j + 1) hi (by omega)
        rw [hNot1, Bool.and_true, show t₀ + (j + 1) = T + 2 + (j + 1) from rfl,
            hImmJ (j + 1) hi (by omega), bv1_ofBool_getLsbD0']
  -- Stage 2 starts immediately at `t₁ = T + 34`
  have hNoIack1 : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1 := by
    intro u hlo hhi
    by_cases hu1 : u = T + 1
    · subst hu1; apply ps.iack1
    · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (ls1.1 (u - (T + 2)) (by omega)).2.2.1
  have hCR1 : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 := by
    rw [show t₁ = t₀ + 32 by omega, ls1.2.2.2.2.2.2.2.2.2.2.1, hWreq31]; rfl
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    ls1.2.2.2.2.1 ls1.2.2.2.2.2.2.1 hCR1 ls1.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hShOut := (serv_bufreg_shift_out hc.bufreg_v t₁
    ((rv32iDecodeInsn insn).bufreg_sh_signed.getLsbD 0)
    (fun k hk => by
      rw [hc.wiring.buf_i_en, stEqs.o_bufreg_en_eq, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.wiring.st_i_branch_op, hc.wiring.st_i_two_stage]
      have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hTwo : serv_decode_m.portSig c.decode "o_two_stage_op" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.1] using congrArg ServDecoded.two_stage_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hBr, hTwo]; simp [bv1_and_one', bv1_or_one', bv1_one_or'])
    (fun k hk => by rw [hc.wiring.buf_i_init, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_sh_signed, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.bufreg_sh_signed (ls2.1 k hk).2.2.2.2.2.2.2.1)).1
  let immW2 : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₁ + i)).getLsbD 0
  have hJmp1 : serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 1#1 := by
    rw [show t₁ = t₀ + 32 by omega, ls1.2.2.2.2.2.2.2.2.1, hTake]
  have hCtrl := serv_ctrl_pc_update hc.ctrl_v t₁ (serv_bufreg_m.netSig c.bufreg "data" 32 t₁) immW2
    true true false (!isJalr)
    ls1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1]; rfl)
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_buf]; apply hShOut k hk)
    (fun k hk => by rw [hc.wiring.ctrl_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hPc34 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := ls1.2.2.1
  have hTargetEq : ((if !isJalr then arch.pc else 0#32) + serv_bufreg_m.netSig c.bufreg "data" 32 t₁) &&& ~~~(1#32) = target := by
    rw [hBufData]; cases isJalr
    · simp only [target, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      apply mask_not1_of_even (add_even_even hf.pc_even (immJ_even insn))
    · simp only [target, ↓reduceIte, Bool.not_true, Bool.false_eq_true, BitVec.zero_add]
      apply mask_not1_eq_FFFE
  have hTargetEven : target.getLsbD 0 = false := by
    cases isJalr
    · simp only [target, Bool.false_eq_true, ↓reduceIte]
      apply add_even_even hf.pc_even (immJ_even insn)
    · simp only [target, ↓reduceIte]; apply mask_FFFE_even
  have hRdAddr2 : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = insn.extractLsb' 7 5 := by
    have hHold := serv_hold_rd_addr hc hAck (n := 64)
      (fun j hj => by
        by_cases hlt : T + 1 + j < t₁
        · apply hNoIack1 (T + 1 + j) (by omega) hlt
        · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using (ls2.1 (T + 1 + j - t₁) (by omega)).2.2.1)
      (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isJalr <;> rfl)
    intro k hk; simpa [t₁, show T + 1 + (33 + k) = T + 34 + k by omega] using hHold (33 + k) (by omega)
  have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    ls1.2.2.2.2.1 ls1.2.2.2.2.2.2.1 hCR1 ls1.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [show t₁ - 1 = t₀ + 31 by omega, ls1.2.2.2.2.2.2.2.2.2.2.2.1, hWreq31])
    ls1.2.2.2.1 hf.x0_zero target (arch.pc + 4#32) hTargetEven
    (by have h1 := hCtrl.1; simp only [ServTopHierState.o_ibus_adr]
        rw [hPc34] at h1
        simp only [Bool.false_eq_true, ↓reduceIte] at h1
        rwa [hTargetEq] at h1)
    (Or.inr ⟨hD'.2.1, hRdAddr2, fun k hk => by
      simp only [ServTopHierState.o_wdata0]
      rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en]
      have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hRa, hRm, bv1_and_zero', bv1_and_zero', bv1_or_zero', bv1_or_zero']
      have h2 := hCtrl.2 k hk
      simpa [hPc34] using h2⟩)
  refine ⟨?_, by simpa [t₁, insn, hD'.2.1] using hFin.2⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · by_cases hu34 : u < t₁
    · have hb := ls1.1 (u - t₀) (by omega)
      rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩
    · simpa [show t₁ + (u - t₁) = u by omega] using hFin.1 (u - t₁) (by omega)

/-! ### Family 4: Conditional Branches (`BEQ`/`BNE`/`BLT`/`BGE`/`BLTU`/`BGEU`, 6 instructions) -/

private theorem serv_exec_branch {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (op : BranchOp)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = 0b11000#5)
    (hF3  : (c.i_ibus_rdt T).extractLsb' 12 3 =
              match op with | .beq => 0#3 | .bne => 1#3 | .blt => 4#3 | .bge => 5#3 | .bltu => 6#3 | .bgeu => 7#3) :
    let insn := c.i_ibus_rdt T
    let taken := execBranch op (readReg arch.regs (insn.extractLsb' 15 5)) (readReg arch.regs (insn.extractLsb' 20 5))
    let pc' := if taken then arch.pc + immB insn else arch.pc + 4#32
    (∀ u, T < u → u < T + 66 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 66) { arch with pc := pc' } := by
  intro insn taken pc'
  let t₀ := T + 2
  let t₁ := T + 34
  let a := readReg arch.regs (insn.extractLsb' 15 5)
  let b := readReg arch.regs (insn.extractLsb' 20 5)
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have hf3b : insn.extractLsb' 12 3 = 0#3 ∨ insn.extractLsb' 12 3 = 1#3 ∨
              insn.extractLsb' 12 3 = 4#3 ∨ insn.extractLsb' 12 3 = 5#3 ∨
              insn.extractLsb' 12 3 = 6#3 ∨ insn.extractLsb' 12 3 = 7#3 := by
    cases op <;> simp [insn, hF3]
  have hD := rv32iDecode_branch (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26)) hf3b
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 0#1 ∧
      d.branch_op = 1#1 ∧ d.cond_branch = 1#1 ∧
      d.bne_or_bge = BitVec.ofBool ((insn.extractLsb' 12 3).getLsbD 0) ∧
      d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧ d.bufreg_rs1_en = 0#1 ∧ d.bufreg_imm_en = 1#1 ∧
      d.bufreg_clr_lsb = 1#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧ d.ctrl_pc_rel = 1#1 ∧
      d.alu_sub = 1#1 ∧ d.alu_cmp_eq = BitVec.ofBool ((insn.extractLsb' 12 3).extractLsb' 1 2 == 0#2) ∧
      d.alu_cmp_sig = BitVec.ofBool (!((insn.extractLsb' 12 3).getLsbD 1)) ∧ d.op_b_source = 1#1 ∧
      d.csr_imm_en = 0#1 ∧ d.immdec_ctrl = 15#4 ∧ d.immdec_en = 9#4 := by
    simpa [rv32iDecodeInsn, insn, hOp5] using hD
  have ls1 := serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (ls1.1 k hk).2.2.1) (fun j hj => (ls1.2.1 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hRs2 := serv_stage1_read_rs2 hc hrf hConn hEnv hf hAck
    (fun k hk => (ls1.1 k hk).2.2.1) (fun j hj => (ls1.2.1 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hOpB : ∀ k < 32, serv_bufreg2_m.portSig c.bufreg2 "o_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k) := by
    intro k hk
    rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_rs2]
    have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using
        congrArg ServDecoded.op_b_source (ls1.1 k hk).2.2.2.2.2.1
    rw [hSel]; simpa [b, t₀] using hRs2 k hk
  -- Evaluate `take_branch (t₀ + 31) = BitVec.ofBool taken` via `serv_alu_eq_spec` / `serv_alu_lt_spec`!
  have hTake : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = BitVec.ofBool taken := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op, hc.wiring.st_i_cond_br,
        hc.wiring.st_i_alu_cmp, hc.wiring.st_i_bne_bge]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hCb : serv_decode_m.portSig c.decode "o_cond_branch" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.cond_branch (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hInv : serv_decode_m.portSig c.decode "o_bne_or_bge" 1 (t₀ + 31) =
        BitVec.ofBool ((insn.extractLsb' 12 3).getLsbD 0) := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.bne_or_bge (ls1.1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, hCb, hInv, show ~~~(1#1) = 0#1 from rfl, bv1_zero_or', bv1_one_and']
    have hCy1 : serv_alu_m.netSig c.alu "add_cy_r" 1 t₀ = 1#1 := by rw [ps.alu_cy2, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
    have hEn1 : ∀ k < 32, serv_alu_m.portSig c.alu "i_en" 1 (t₀ + k) = 1#1 :=
      fun k hk => by rw [hc.wiring.alu_i_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.1]
    have hSub1 : ∀ k < 32, serv_alu_m.portSig c.alu "i_sub" 1 (t₀ + k) = 1#1 :=
      fun k hk => by rw [hc.wiring.alu_i_sub]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_sub (ls1.1 k hk).2.2.2.2.2.1
    cases op with
    | beq | bne =>
      have hCmp := serv_alu_eq_spec (N := 32) (by omega) hc.alu_v a b t₀ hCy1 hEn1 hSub1
        (fun k hk => by rw [hc.wiring.alu_i_cmp_eq]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF3] using congrArg ServDecoded.alu_cmp_eq (ls1.1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_cnt0, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
      rw [show t₀ + (32 - 1) = t₀ + 31 by omega] at hCmp
      rw [hCmp, show insn = c.i_ibus_rdt T from rfl, hF3, bv1_ofBool_xor']
      simp only [taken, execBranch, a, b, bne]
      cases (readReg arch.regs (insn.extractLsb' 15 5) == readReg arch.regs (insn.extractLsb' 20 5)) <;> decide
    | blt | bge =>
      have hCmp := serv_alu_lt_spec (N := 32) (by omega) hc.alu_v a b true t₀ hCy1 hEn1 hSub1
        (by rw [hc.wiring.alu_i_cmp_eq]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF3] using congrArg ServDecoded.alu_cmp_eq (ls1.1 31 (by omega)).2.2.2.2.2.1)
        (by rw [hc.wiring.alu_i_cmp_sig]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF3] using congrArg ServDecoded.alu_cmp_sig (ls1.1 31 (by omega)).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
      rw [show t₀ + (32 - 1) = t₀ + 31 by omega] at hCmp
      rw [hCmp, show insn = c.i_ibus_rdt T from rfl, hF3, bv1_ofBool_xor']
      simp only [taken, execBranch, a, b, ↓reduceIte]
      cases (readReg arch.regs (insn.extractLsb' 15 5)).slt (readReg arch.regs (insn.extractLsb' 20 5)) <;> decide
    | bltu | bgeu =>
      have hCmp := serv_alu_lt_spec (N := 32) (by omega) hc.alu_v a b false t₀ hCy1 hEn1 hSub1
        (by rw [hc.wiring.alu_i_cmp_eq]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF3] using congrArg ServDecoded.alu_cmp_eq (ls1.1 31 (by omega)).2.2.2.2.2.1)
        (by rw [hc.wiring.alu_i_cmp_sig]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hF3] using congrArg ServDecoded.alu_cmp_sig (ls1.1 31 (by omega)).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
        (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
      rw [show t₀ + (32 - 1) = t₀ + 31 by omega] at hCmp
      rw [hCmp, show insn = c.i_ibus_rdt T from rfl, hF3, bv1_ofBool_xor']
      simp only [taken, execBranch, a, b, Bool.false_eq_true, ↓reduceIte]
      cases (readReg arch.regs (insn.extractLsb' 15 5)).ult (readReg arch.regs (insn.extractLsb' 20 5)) <;> decide
  have hWreq31 : c.o_rf_wreq (t₀ + 31) = 1#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
      simpa [t₀] using (ls1.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hBr, hDone31, (ls1.1 31 (by omega)).2.2.2.2.2.2.1, bv1_and_one', bv1_and_one', bv1_or_one', bv1_one_or']
  -- Stage 1 `bufreg` captures `immB insn`
  let immW : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₀ + i)).getLsbD 0
  have hBuf1 := serv_bufreg_stage1_addr hc.bufreg_v a immW false true true t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (ls1.1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.buf_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hImmB := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 15#4 9#4 T
    (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
    (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, (ls1.1 k hk).2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (ls1.1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).2.2.1 ⟨rfl, rfl⟩
  have hBufData : serv_bufreg_m.netSig c.bufreg "data" 32 t₁ = immB insn := by
    have heq := hBuf1.1
    rw [(serv_bufreg_equations hc.bufreg_v).o_ext_rs1_eq] at heq
    simp only [t₀, t₁, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add] at heq
    rw [heq]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
        BitVec.getLsbD_and, bv32OfBits_getLsbD _ hi]
    cases i with
    | zero => rw [immB_even insn]; simp
    | succ j =>
      have hNot1 : (~~~(1#32) : BitVec 32).getLsbD (j + 1) = true := by
        have : ∀ k < 32, 1 ≤ k → (~~~(1#32) : BitVec 32).getLsbD k = true := by decide
        apply this (j + 1) hi (by omega)
      rw [hNot1, Bool.and_true, show t₀ + (j + 1) = T + 2 + (j + 1) from rfl,
          hImmB (j + 1) hi (by omega), bv1_ofBool_getLsbD0']
  -- Stage 2 at `t₁ = T + 34`
  have hNoIack1 : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1 := by
    intro u hlo hhi
    by_cases hu1 : u = T + 1
    · subst hu1; apply ps.iack1
    · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (ls1.1 (u - (T + 2)) (by omega)).2.2.1
  have hCR1 : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 := by
    rw [show t₁ = t₀ + 32 by omega, ls1.2.2.2.2.2.2.2.2.2.2.1, hWreq31]; rfl
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    ls1.2.2.2.2.1 ls1.2.2.2.2.2.2.1 hCR1 ls1.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hShOut := (serv_bufreg_shift_out hc.bufreg_v t₁
    ((rv32iDecodeInsn insn).bufreg_sh_signed.getLsbD 0)
    (fun k hk => by
      rw [hc.wiring.buf_i_en, stEqs.o_bufreg_en_eq, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.wiring.st_i_branch_op, hc.wiring.st_i_two_stage]
      have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hTwo : serv_decode_m.portSig c.decode "o_two_stage_op" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.1] using congrArg ServDecoded.two_stage_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hBr, hTwo]; simp [bv1_and_one', bv1_or_one', bv1_one_or'])
    (fun k hk => by rw [hc.wiring.buf_i_init, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_sh_signed, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.bufreg_sh_signed (ls2.1 k hk).2.2.2.2.2.2.2.1)).1
  let immW2 : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₁ + i)).getLsbD 0
  have hJmp1 : serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = BitVec.ofBool taken := by
    rw [show t₁ = t₀ + 32 by omega, ls1.2.2.2.2.2.2.2.2.1, hTake]
  have hCtrl := serv_ctrl_pc_update hc.ctrl_v t₁ (immB insn) immW2 taken false false true
    ls1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_buf, hShOut k hk, hBufData])
    (fun k hk => by rw [hc.wiring.ctrl_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hPc34 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := ls1.2.2.1
  have hAdrEq : c.o_ibus_adr (t₁ + 32) = pc' := by
    have h1 := hCtrl.1
    simp only [ServTopHierState.o_ibus_adr]
    rw [hPc34] at h1
    simp only [Bool.false_eq_true, ↓reduceIte] at h1
    rw [mask_not1_of_even (add_even_even hf.pc_even (immB_even insn))] at h1
    apply h1
  have hPcEven : pc'.getLsbD 0 = false := by
    by_cases ht : taken = true
    · simp only [pc', ht, ↓reduceIte]; apply add_even_even hf.pc_even (immB_even insn)
    · simp only [pc', ht, ↓reduceIte]; apply pc_add4_even hf.pc_even
  have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    ls1.2.2.2.2.1 ls1.2.2.2.2.2.2.1 hCR1 ls1.2.2.2.2.2.2.2.2.2.1 ls1.2.2.2.2.2.2.2.2.2.2.2.2.1
    (by rw [show t₁ - 1 = t₀ + 31 by omega, ls1.2.2.2.2.2.2.2.2.2.2.2.1, hWreq31])
    ls1.2.2.2.1 hf.x0_zero pc' 0#32 hPcEven hAdrEq (Or.inl hD'.2.1)
  refine ⟨?_, by simpa [t₁, insn, hD'.2.1] using hFin.2⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · by_cases hu34 : u < t₁
    · have hb := ls1.1 (u - t₀) (by omega)
      rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩
    · simpa [show t₁ + (u - t₁) = u by omega] using hFin.1 (u - t₁) (by omega)

/-! ### Family 5: Set-Less-Than (`SLT`/`SLTU`/`SLTI`/`SLTIU`, 4 instructions) -/

private theorem serv_exec_slt {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (isReg isSigned : Bool)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = if isReg then 0b01100#5 else 0b00100#5)
    (hF3  : (c.i_ibus_rdt T).extractLsb' 12 3 = if isSigned then 2#3 else 3#3) :
    let insn := c.i_ibus_rdt T
    let a := readReg arch.regs (insn.extractLsb' 15 5)
    let b := if isReg then readReg arch.regs (insn.extractLsb' 20 5) else immI insn
    let res := if (if isSigned then a.slt b else a.ult b) then 1#32 else 0#32
    (∀ u, T < u → u < T + 66 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (T + 66) { pc := arch.pc + 4#32, regs := writeReg arch.regs (insn.extractLsb' 7 5) res } := by
  intro insn a b res
  let t₀ := T + 2
  let t₁ := T + 34
  let ltRes := if isSigned then a.slt b else a.ult b
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have aluEqs := serv_alu_equations hc.alu_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hf3s : insn.extractLsb' 12 3 = 2#3 ∨ insn.extractLsb' 12 3 = 3#3 := by
    cases isSigned <;> simp [insn, hF3]
  have hD := rv32iDecode_slt isReg (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26)) hf3s
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧
      d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧ d.dbus_en = 0#1 ∧
      d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧
      d.op_b_source = BitVec.ofBool isReg ∧ d.alu_sub = 1#1 ∧ d.alu_cmp_eq = 0#1 ∧
      d.alu_cmp_sig = BitVec.ofBool isSigned ∧ d.alu_rd_sel = 2#3 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = 2#4 ∧ d.immdec_en = (if isReg then 8#4 else 12#4) := by
    have hSigEq : (insn.extractLsb' 12 3 == 2#3) = isSigned := by cases isSigned <;> simp [insn, hF3]
    simpa [rv32iDecodeInsn, insn, hOp5, hSigEq] using hD
  have ls1 := serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (ls1.1 k hk).2.2.1) (fun j hj => (ls1.2.1 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isReg <;> rfl)
  have hOpB : ∀ k < 32, serv_bufreg2_m.portSig c.bufreg2 "o_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k) := by
    cases isReg with
    | true =>
      have hRs2 := serv_stage1_read_rs2 hc hrf hConn hEnv hf hAck
        (fun k hk => (ls1.1 k hk).2.2.1) (fun j hj => (ls1.2.1 j hj).1)
        (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_rs2]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using
          congrArg ServDecoded.op_b_source (ls1.1 k hk).2.2.2.2.2.1
      rw [hSel]; simpa [b, t₀] using hRs2 k hk
    | false =>
      have hImm := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 2#4 12#4 T
        (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
        (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
        (fun k hk => by rw [hc.wiring.imm_i_wb_en, (ls1.1 k hk).2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (ls1.1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (ls1.1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (ls1.1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).1 ⟨Or.inl rfl, rfl⟩
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_imm]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using
          congrArg ServDecoded.op_b_source (ls1.1 k hk).2.2.2.2.2.1
      rw [hSel]; simpa [b, t₀] using hImm k hk
  -- Stage 1 ALU LT comparison latches into `cmp_r` at `t₁ = t₀ + 32`.
  have hCmp31 := serv_alu_lt_spec (N := 32) (by omega) hc.alu_v a b isSigned t₀
    (by rw [ps.alu_cy2, hD'.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.alu_i_en, (ls1.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.alu_i_sub]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_sub (ls1.1 k hk).2.2.2.2.2.1)
    (by rw [hc.wiring.alu_i_cmp_eq]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_cmp_eq (ls1.1 31 (by omega)).2.2.2.2.2.1)
    (by rw [hc.wiring.alu_i_cmp_sig]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_cmp_sig (ls1.1 31 (by omega)).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.alu_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.alu_i_op_b]; apply hOpB k hk)
  have hCmpR : serv_alu_m.netSig c.alu "cmp_r" 1 t₁ = BitVec.ofBool ltRes := by
    rw [show t₁ = t₀ + 31 + 1 by omega, aluEqs.cmp_r_nxt (t₀ + 31),
        hc.wiring.alu_i_en (t₀ + 31), (ls1.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.1]
    simpa [ltRes, show t₀ + (32 - 1) = t₀ + 31 by omega] using hCmp31
  have hWreq31 : c.o_rf_wreq (t₀ + 31) = 1#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_rd_alu_en, hc.wiring.st_i_alu_sel1]
    have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₀ + 31) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hSel : serv_decode_m.portSig c.decode "o_alu_rd_sel" 3 (t₀ + 31) = 2#3 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_rd_sel (ls1.1 31 (by omega)).2.2.2.2.2.1
    have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
      simpa [t₀] using (ls1.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hRa, hSel, hDone31, (ls1.1 31 (by omega)).2.2.2.2.2.2.1]
    simp [bv1_and_one', bv1_or_one']
  have hTake0 : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = 0#1 := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls1.1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, BitVec.zero_and]
  have hNoIack1 : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1 := by
    intro u hlo hhi
    by_cases hu1 : u = T + 1
    · subst hu1; apply ps.iack1
    · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (ls1.1 (u - (T + 2)) (by omega)).2.2.1
  obtain ⟨hBody1, hRdy31, hAdr34, hRegs34, hIb34, _, hId34, _, hJmp34, hCnt34, hCR34,
          hRdy31Eq, hRr34, _, hCy4_34, hCyOff34⟩ := ls1
  have hCR1 : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 := by
    rw [show t₁ = t₀ + 32 by omega, hCR34, hWreq31]; rfl
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    hIb34 hId34 hCR1 hCnt34 hRr34
  have hJmp1 : serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 0#1 := by
    rw [show t₁ = t₀ + 32 by omega, hJmp34, hTake0]
  have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₁ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
    hCy4_34 hCyOff34
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
  have hAluOut := serv_alu_rv32i_slt_o_rd hc.alu_v ltRes t₁ hCmpR
    (fun k hk => by rw [hc.wiring.alu_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_rd_sel (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by
      rw [hc.wiring.alu_i_buf, bufEqs.o_q_eq, hc.wiring.buf_i_en, stEqs.o_bufreg_en_eq,
          (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1, hc.wiring.st_i_branch_op, hc.wiring.st_i_shift_op]
      have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hSh : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hBr, hSh]; simp [bv1_and_zero', BitVec.zero_and, bv1_or_zero'])
  have hRdAddr2 : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = insn.extractLsb' 7 5 := by
    have hHold := serv_hold_rd_addr hc hAck (n := 64)
      (fun j hj => by
        by_cases hlt : T + 1 + j < t₁
        · apply hNoIack1 (T + 1 + j) (by omega) hlt
        · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using (ls2.1 (T + 1 + j - t₁) (by omega)).2.2.1)
      (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isReg <;> rfl)
    intro k hk; simpa [t₁, show T + 1 + (33 + k) = T + 34 + k by omega] using hHold (33 + k) (by omega)
  have hPc34 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := hAdr34
  have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
    hIb34 hId34 hCR1 hCnt34 hRr34
    (by rw [show t₁ - 1 = t₀ + 31 by omega, hRdy31Eq, hWreq31])
    hRegs34 hf.x0_zero (arch.pc + 4#32) res (pc_add4_even hf.pc_even)
    (by simp only [ServTopHierState.o_ibus_adr]; rw [hCtrl.1, hPc34])
    (Or.inr ⟨hD'.2.1, hRdAddr2, fun k hk => by
      simp only [ServTopHierState.o_wdata0]
      rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en,
          hc.wiring.rf_i_alu_rd]
      have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hRa, hRm, hCtrl.2 k hk, hAluOut k hk]
      simp [res, ltRes, bv1_one_and', bv1_and_one', bv1_and_zero', bv1_zero_or', bv1_or_zero']⟩)
  refine ⟨?_, by simpa [t₁, insn, hD'.2.1] using hFin.2⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · by_cases hu34 : u < t₁
    · have hb := hBody1 (u - t₀) (by omega)
      rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩
    · simpa [show t₁ + (u - t₁) = u by omega] using hFin.1 (u - t₁) (by omega)

/-! ### Family 6: Shifts (`SLL`/`SLLI`/`SRL`/`SRLI`/`SRA`/`SRAI`, 6 instructions) -/

private theorem bv8_and_ff' (x : BitVec 8) : x &&& 0xFF#8 = x := by
  apply BitVec.eq_of_getElem_eq; intro j hj
  have hff : (0xFF#8).getLsbD j = true := by revert j hj; decide
  simp [← BitVec.getLsbD_eq_getElem hj, hff]

private theorem immI_low5 (insn : BitVec 32) {k : Nat} (hk : k < 5) :
    (immI insn).getLsbD k = (insn.extractLsb' 20 5).getLsbD k := by
  simp only [immI, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
             show k < 32 by omega, show k < 12 by omega, hk, decide_true, Bool.true_and, ↓reduceIte]

private theorem dhi_sub1_extract6 (opb : BitVec 1) (dhi : BitVec 8) :
    (opb ++ BitVec.ofBool (dhi.getLsbD 7) ++ (dhi.extractLsb' 0 6 - 1#6)).extractLsb' 0 6 =
      dhi.extractLsb' 0 6 - 1#6 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
             Bool.true_and, Nat.zero_add, ↓reduceIte]

private theorem bv6_sub1_msb_eq0 (m : Nat) (hm : m < 32) :
    (BitVec.ofNat 6 m - 1#6).getLsbD 5 = (m == 0) := by
  have hCheck : ∀ k < 32, (BitVec.ofNat 6 k - 1#6).getLsbD 5 = (k == 0) := by decide
  apply hCheck m hm

private theorem bv6_sub1_ofNat (m : Nat) (hm : m < 32) (hpos : 1 ≤ m) :
    BitVec.ofNat 6 m - 1#6 = BitVec.ofNat 6 (m - 1) := by
  have hCheck : ∀ k < 32, 1 ≤ k → BitVec.ofNat 6 k - 1#6 = BitVec.ofNat 6 (k - 1) := by decide
  apply hCheck m hm hpos

/-- Per-cycle invariant during nonzero right-shift wait cycles (`SRL`/`SRLI`/`SRA`/`SRAI`). -/
private structure ShiftWaitInv (c : ServTopHierState) (rf : ServRFModelState) (T : Nat)
    (arch : RV32IState) (shamt : BitVec 5) (j : Nat) : Prop where
  ibus_cyc   : serv_state_m.netSig c.state "ibus_cyc" 1 (T + 34 + j) = 0#1
  init_done  : serv_state_m.netSig c.state "init_done" 1 (T + 34 + j) = 1#1
  ctrl_jump  : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 34 + j) = 0#1
  cnt_r      : serv_state_m.netSig c.state "cnt_r" 4 (T + 34 + j) = 0#4
  o_cnt      : serv_state_m.netSig c.state "o_cnt" 3 (T + 34 + j) = 0#3
  rreq_r     : rf.rreqR (T + 34 + j) = 0#1
  ibus_adr   : c.o_ibus_adr (T + 34 + j) = arch.pc
  regs_eq    : rfRegsFin rf (T + 34 + j) = arch.regs
  cy4_zero   : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (T + 34 + j) = 0#1
  cyoff_zero : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (T + 34 + j) = 0#1
  dhi_eq     : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (T + 34 + j)).extractLsb' 0 6 =
                 BitVec.ofNat 6 (shamt.toNat - 1 - j)
  no_iack    : ∀ u, T < u → u ≤ T + 34 + j → c.i_ibus_ack u = 0#1
  o_ibus0    : c.o_ibus_cyc (T + 34 + j) = 0#1
  o_dbus0    : c.o_dbus_cyc (T + 34 + j) = 0#1
  i_dack0    : c.i_dbus_ack (T + 34 + j) = 0#1
  dec_eq     : servDecodeOutputs c.decode (T + 34 + j) = rv32iDecodeInsn (c.i_ibus_rdt T)
  o_init0    : serv_state_m.portSig c.state "o_init" 1 (T + 34 + j) = 0#1
  buf_en1    : serv_state_m.portSig c.state "o_bufreg_en" 1 (T + 34 + j) = 1#1
  wreq_eq    : c.o_rf_wreq (T + 34 + j) = BitVec.ofBool (j == shamt.toNat - 1)

/-- Derive the combinational cycle-`t` wait-cycle outputs from the sequential registers. -/
private theorem shiftWaitInv_mk {c : ServTopHierState} {rf : ServRFModelState} {T j : Nat}
    {arch : RV32IState} {shamt : BitVec 5}
    (hc : c.valid) (hEnv : ServRV32IEnv c) (hj : j < shamt.toNat)
    (hShOp : (rv32iDecodeInsn (c.i_ibus_rdt T)).shift_op = 1#1)
    (hShR  : (rv32iDecodeInsn (c.i_ibus_rdt T)).sh_right = 1#1)
    (hBr0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).branch_op = 0#1)
    (hDb0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).dbus_en = 0#1)
    (hIb : serv_state_m.netSig c.state "ibus_cyc" 1 (T + 34 + j) = 0#1)
    (hId : serv_state_m.netSig c.state "init_done" 1 (T + 34 + j) = 1#1)
    (hJmp : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 34 + j) = 0#1)
    (hCR : serv_state_m.netSig c.state "cnt_r" 4 (T + 34 + j) = 0#4)
    (hC  : serv_state_m.netSig c.state "o_cnt" 3 (T + 34 + j) = 0#3)
    (hRr : rf.rreqR (T + 34 + j) = 0#1)
    (hAdr : c.o_ibus_adr (T + 34 + j) = arch.pc)
    (hRegs : rfRegsFin rf (T + 34 + j) = arch.regs)
    (hCy4 : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (T + 34 + j) = 0#1)
    (hCyOff : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (T + 34 + j) = 0#1)
    (hDhi : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (T + 34 + j)).extractLsb' 0 6 =
              BitVec.ofNat 6 (shamt.toNat - 1 - j))
    (hNoIackPrev : ∀ u, T < u → u < T + 34 + j → c.i_ibus_ack u = 0#1)
    (hDec : servDecodeOutputs c.decode (T + 34 + j) = rv32iDecodeInsn (c.i_ibus_rdt T)) :
    ShiftWaitInv c rf T arch shamt j := by
  have hShLt : shamt.toNat < 32 := shamt.isLt
  have stEqs := serv_state_equations hc.state_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  let t := T + 34 + j
  have hOIb : c.o_ibus_cyc t = 0#1 := by
    simp only [ServTopHierState.o_ibus_cyc]; rw [stEqs.o_ibus_cyc_eq, hIb, BitVec.zero_and]
  have hIA : c.i_ibus_ack t = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.ibus_ack_cyc t (by omega) h1; rw [hOIb] at hc1; cases hc1
  have hDbEn : serv_decode_m.portSig c.decode "o_dbus_en" 1 t = 0#1 := by
    simpa [servDecodeOutputs, hDb0] using congrArg ServDecoded.dbus_en hDec
  have hODb : c.o_dbus_cyc t = 0#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq, hc.wiring.st_i_dbus_en, hDbEn, bv1_and_zero', BitVec.zero_and]
  have hDA : c.i_dbus_ack t = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.dbus_ack_cyc t (by omega) h1; rw [hODb] at hc1; cases hc1
  have hInit : serv_state_m.portSig c.state "o_init" 1 t = 0#1 := by
    rw [stEqs.o_init_eq, hId, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
  have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 := by
    rw [stEqs.o_cnt_en_eq, hCR]; rfl
  have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 t = 0#1 := by
    rw [stEqs.o_cnt_done_eq, hCR]; simp [bv1_and_zero']
  have hShOpT : serv_decode_m.portSig c.decode "o_shift_op" 1 t = 1#1 := by
    simpa [servDecodeOutputs, hShOp] using congrArg ServDecoded.shift_op hDec
  have hShRT : serv_decode_m.portSig c.decode "o_sh_right" 1 t = 1#1 := by
    simpa [servDecodeOutputs, hShR] using congrArg ServDecoded.sh_right hDec
  have hBrT : serv_decode_m.portSig c.decode "o_branch_op" 1 t = 0#1 := by
    simpa [servDecodeOutputs, hBr0] using congrArg ServDecoded.branch_op hDec
  have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 t = 1#1 := by
    rw [stEqs.o_bufreg_en_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_sh_right, hShOpT, hId, hShRT]
    simp [bv1_one_or', bv1_and_one', bv1_or_one']
  have hB2Cnt : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 t = 1#1 := by
    rw [b2Eqs.cnt_en_eq, hc.wiring.b2_i_shift_op, hShOpT, hc.wiring.b2_i_init, hInit]
    simp [show ~~~(0#1) = 1#1 from rfl, bv1_one_or', bv1_and_one']
  have hShDone : serv_bufreg2_m.portSig c.bufreg2 "o_sh_done" 1 t = BitVec.ofBool (j == shamt.toNat - 1) := by
    rw [b2Eqs.o_sh_done_eq, b2Eqs.dat_shamt_eq, hB2Cnt]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_append, show (5 : Nat) < 6 by omega]
    rw [show (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 t).extractLsb' 0 6 =
          BitVec.ofNat 6 (shamt.toNat - 1 - j) from hDhi,
        bv6_sub1_msb_eq0 (shamt.toNat - 1 - j) (by omega)]
    congr 1
    by_cases he : j = shamt.toNat - 1
    · simp [he]
    · simp [beq_false_of_ne he, beq_false_of_ne (by omega : shamt.toNat - 1 - j ≠ 0)]
  have hWreq : c.o_rf_wreq t = BitVec.ofBool (j == shamt.toNat - 1) := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_sh_right,
        hc.wiring.st_i_sh_done, hc.wiring.st_i_dbus_ack, hc.wiring.st_i_branch_op,
        hShOpT, hShRT, hShDone, hDone, hCntEn, hId, hDA, hBrT]
    simp [BitVec.zero_and, bv1_and_zero', bv1_one_and', bv1_and_one', bv1_or_zero', bv1_or_one',
          show ~~~(0#1) = 1#1 from rfl]
  refine ⟨hIb, hId, hJmp, hCR, hC, hRr, hAdr, hRegs, hCy4, hCyOff, hDhi,
          fun u hlo hhi => by
            by_cases hu : u = t
            · subst hu; apply hIA
            · apply hNoIackPrev u hlo (by omega),
          hOIb, hODb, hDA, hDec, hInit, hBufEn, hWreq⟩

/-- Single wait-cycle step for nonzero right shifts: `j → j + 1` while `j + 1 < shamt.toNat`. -/
private theorem serv_shift_right_wait_step {c : ServTopHierState} {rf : ServRFModelState} {T j : Nat}
    {arch : RV32IState} {shamt : BitVec 5}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hAck : c.i_ibus_ack T = 1#1) (hj : j + 1 < shamt.toNat)
    (hShOp : (rv32iDecodeInsn (c.i_ibus_rdt T)).shift_op = 1#1)
    (hShR  : (rv32iDecodeInsn (c.i_ibus_rdt T)).sh_right = 1#1)
    (hBr0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).branch_op = 0#1)
    (hDb0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).dbus_en = 0#1)
    (hw : ShiftWaitInv c rf T arch shamt j) :
    ShiftWaitInv c rf T arch shamt (j + 1) := by
  have hShLt : shamt.toNat < 32 := shamt.isLt
  have stEqs := serv_state_equations hc.state_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hrNext := hrf.2.2.2.1
  let t := T + 34 + j
  have ht1 : T + 34 + (j + 1) = t + 1 := by omega
  have hRst : c.i_rst t = 0#1 := hEnv.rst_after t (by omega)
  have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 := by
    rw [stEqs.o_cnt_en_eq, hw.cnt_r]; rfl
  have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 t = 0#1 := by
    rw [stEqs.o_cnt_done_eq, hw.cnt_r]; simp [bv1_and_zero']
  have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 t = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq, hCntEn, BitVec.zero_and]
  have hWreq0 : c.o_rf_wreq t = 0#1 := by
    rw [hw.wreq_eq, beq_false_of_ne (by omega : j ≠ shamt.toNat - 1)]; rfl
  have hRdy : c.i_rf_ready t = 0#1 := by
    rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
    rw [hw.rreq_r, hConn.i_wreq_eq, hWreq0]; rfl
  have hShOpT : serv_decode_m.portSig c.decode "o_shift_op" 1 t = 1#1 := by
    simpa [servDecodeOutputs, hShOp] using congrArg ServDecoded.shift_op hw.dec_eq
  have hB2Cnt : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 t = 1#1 := by
    rw [b2Eqs.cnt_en_eq, hc.wiring.b2_i_shift_op, hShOpT, hc.wiring.b2_i_init, hw.o_init0]
    simp [show ~~~(0#1) = 1#1 from rfl, bv1_one_or', bv1_and_one']
  apply shiftWaitInv_mk hc hEnv hj hShOp hShR hBr0 hDb0
  · rw [ht1, stEqs.ibus_cyc_nxt, hc.wiring.st_i_ibus_ack, hw.no_iack t (by omega) (Nat.le_refl _),
        hDone, hc.wiring.st_i_rst, hRst]; simpa using hw.ibus_cyc
  · rw [ht1, stEqs.init_done_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.init_done
  · rw [ht1, stEqs.o_ctrl_jump_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.ctrl_jump
  · rw [ht1, stEqs.cnt_r_nxt, hc.wiring.st_i_rst, hRst, hw.cnt_r, hDone, hc.wiring.st_i_rf_ready, hRdy]; decide
  · rw [ht1, stEqs.o_cnt_nxt, hc.wiring.st_i_rst, hRst, hw.o_cnt, hw.cnt_r]; decide
  · rw [ht1, hrNext, hConn.i_rst_eq, hRst, hConn.i_rreq_eq]; simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq, hc.wiring.st_i_ibus_ack, hw.no_iack t (by omega) (Nat.le_refl _)]; rfl
  · simp only [ServTopHierState.o_ibus_adr]
    rw [ht1, ctrlEqs.o_ibus_adr_nxt, hc.wiring.ctrl_i_rst, hRst, hc.wiring.ctrl_i_pc_en, hPcEn]
    simpa using hw.ibus_adr
  · have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) t 1
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero, hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
        rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hCntEn, BitVec.zero_and])
      (fun k _ => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
    rw [← hw.regs_eq]; funext i; simp only [rfRegsFin, ht1, hPres, t]
  · rw [ht1, ctrlEqs.cy4_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and]
  · rw [ht1, ctrlEqs.cyoff_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and]
  · rw [ht1, b2Eqs.dhi_nxt, hB2Cnt, hc.wiring.b2_i_load, hw.i_dack0, b2Eqs.dat_shamt_eq, hB2Cnt]
    simp only [bv1_or_one', bv1_or_zero', beq_self_eq_true, ↓reduceIte,
               show (0#1 == 1#1) = false from rfl, Bool.false_eq_true,
               show ~~~(1#1) = 0#1 from rfl, bv1_and_zero', bv8_and_ff']
    rw [dhi_sub1_extract6, hw.dhi_eq, show shamt.toNat - 1 - (j + 1) = (shamt.toNat - 1 - j) - 1 by omega]
    apply bv6_sub1_ofNat (shamt.toNat - 1 - j) (by omega) (by omega)
  · intro u hlo hhi; apply hw.no_iack u hlo (by omega)
  · let n := (t + 1) - (T + 1)
    have hd := serv_decode_rv32i_spec hc.decode_v (c.i_ibus_rdt T) T n
      (by rw [hc.wiring.dec_i_wb_en T, hAck]) (by rw [hc.wiring.dec_i_wb_rdt T])
      (fun k hk => by rw [hc.wiring.dec_i_wb_en]; apply hw.no_iack (T + 1 + k) (by omega) (by omega))
      n (Nat.le_refl _)
    rw [show T + 1 + n = t + 1 by omega] at hd
    rw [ht1]; apply hd

/-- Wait-loop helper for nonzero right shifts (`SRL`/`SRLI`/`SRA`/`SRAI`, `1 ≤ shamt < 32`):
    runs `shamt.toNat` idle/shift wait cycles from `tW = T + 34` to `t₁ = tW + shamt.toNat`,
    leaving `bufreg.data` right-shifted by `shamt.toNat` and Stage-2 entry ready at `t₁`. -/
private theorem serv_shift_right_wait {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hAck : c.i_ibus_ack T = 1#1)
    (a : BitVec 32) (shamt : BitVec 5) (isArith : Bool) (hShNz : shamt ≠ 0#5)
    (hShOp : (rv32iDecodeInsn (c.i_ibus_rdt T)).shift_op = 1#1)
    (hShR  : (rv32iDecodeInsn (c.i_ibus_rdt T)).sh_right = 1#1)
    (hShS  : (rv32iDecodeInsn (c.i_ibus_rdt T)).bufreg_sh_signed = BitVec.ofBool isArith)
    (hBr0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).branch_op = 0#1)
    (hDb0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).dbus_en = 0#1)
    (hNoIack34 : ∀ u, T < u → u < T + 34 → c.i_ibus_ack u = 0#1)
    (hIb34 : serv_state_m.netSig c.state "ibus_cyc" 1 (T + 34) = 0#1)
    (hId34 : serv_state_m.netSig c.state "init_done" 1 (T + 34) = 1#1)
    (hJmp34 : serv_state_m.portSig c.state "o_ctrl_jump" 1 (T + 34) = 0#1)
    (hCR34 : serv_state_m.netSig c.state "cnt_r" 4 (T + 34) = 0#4)
    (hCnt34 : serv_state_m.netSig c.state "o_cnt" 3 (T + 34) = 0#3)
    (hRr34 : rf.rreqR (T + 34) = 0#1)
    (hAdr34 : c.o_ibus_adr (T + 34) = arch.pc)
    (hRegs34 : rfRegsFin rf (T + 34) = arch.regs)
    (hDec34 : servDecodeOutputs c.decode (T + 34) = rv32iDecodeInsn (c.i_ibus_rdt T))
    (hCy4_34 : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (T + 34) = 0#1)
    (hCyOff34 : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (T + 34) = 0#1)
    (hBuf34 : serv_bufreg_m.netSig c.bufreg "data" 32 (T + 34) = a)
    (hDhi34 : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (T + 34)).extractLsb' 0 6 =
                BitVec.ofNat 6 (shamt.toNat - 1)) :
    let tW := T + 34
    let t₁ := tW + shamt.toNat
    (∀ j < shamt.toNat, c.o_ibus_cyc (tW + j) = 0#1 ∧ c.o_dbus_cyc (tW + j) = 0#1 ∧ c.i_ibus_ack (tW + j) = 0#1) ∧
    serv_state_m.netSig c.state "ibus_cyc" 1 t₁ = 0#1 ∧
    serv_state_m.netSig c.state "init_done" 1 t₁ = 1#1 ∧
    serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 0#1 ∧
    serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 ∧
    serv_state_m.netSig c.state "o_cnt" 3 t₁ = 0#3 ∧
    rf.rreqR t₁ = 0#1 ∧
    rf.o_ready (t₁ - 1) = 1#1 ∧
    c.o_ibus_adr t₁ = arch.pc ∧
    rfRegsFin rf t₁ = arch.regs ∧
    serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 t₁ = 0#1 ∧
    serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 t₁ = 0#1 ∧
    serv_bufreg_m.netSig c.bufreg "data" 32 t₁ =
      (if isArith then a.sshiftRight shamt.toNat else a >>> shamt.toNat) := by
  intro tW t₁
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hrNext := hrf.2.2.2.1
  have hShPos : 0 < shamt.toNat := by
    have := shamt.isLt; by_contra h0
    apply hShNz; apply BitVec.eq_of_toNat_eq; simp; omega
  have hShLt : shamt.toNat < 32 := shamt.isLt
  have hWait : ∀ j < shamt.toNat, ShiftWaitInv c rf T arch shamt j := by
    intro j hj
    induction j with
    | zero =>
      apply shiftWaitInv_mk hc hEnv hj hShOp hShR hBr0 hDb0
        hIb34 hId34 hJmp34 hCR34 hCnt34 hRr34 hAdr34 hRegs34 hCy4_34 hCyOff34
        (by simpa using hDhi34) hNoIack34 hDec34
    | succ j ih =>
      apply serv_shift_right_wait_step hc hrf hConn hEnv hAck hj hShOp hShR hBr0 hDb0 (ih (by omega))
  have hwL := hWait (shamt.toNat - 1) (by omega)
  let tL := tW + (shamt.toNat - 1)
  have hStepEq : t₁ = tL + 1 := by omega
  have hRstL : c.i_rst tL = 0#1 := hEnv.rst_after tL (by omega)
  have hCntEnL : serv_state_m.portSig c.state "o_cnt_en" 1 tL = 0#1 := by
    rw [stEqs.o_cnt_en_eq, hwL.cnt_r]; rfl
  have hDoneL : serv_state_m.portSig c.state "o_cnt_done" 1 tL = 0#1 := by
    rw [stEqs.o_cnt_done_eq, hwL.cnt_r]; simp [bv1_and_zero']
  have hPcEnL : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 tL = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq, hCntEnL, BitVec.zero_and]
  have hWreqL1 : c.o_rf_wreq tL = 1#1 := by simpa [tL] using hwL.wreq_eq
  have hRdyRfL : rf.o_ready tL = 1#1 := by
    simp only [ServRFModelState.o_ready]; rw [hwL.rreq_r, hConn.i_wreq_eq, hWreqL1]; rfl
  have hRdyCL : c.i_rf_ready tL = 1#1 := by rw [← hConn.o_ready_eq, hRdyRfL]
  have hBufSh := serv_bufreg_right_shift_n hc.bufreg_v tW shamt.toNat (by omega) isArith
    (fun j hj => by rw [hc.wiring.buf_i_en]; apply (hWait j hj).buf_en1)
    (fun j hj => by rw [hc.wiring.buf_i_init]; apply (hWait j hj).o_init0)
    (fun j hj => by rw [hc.wiring.buf_i_sh_signed]; simpa [servDecodeOutputs, hShS] using congrArg ServDecoded.bufreg_sh_signed (hWait j hj).dec_eq)
  refine ⟨fun j hj => ⟨(hWait j hj).o_ibus0, (hWait j hj).o_dbus0,
                      (hWait j hj).no_iack (tW + j) (by omega) (Nat.le_refl _)⟩,
          ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hStepEq, stEqs.ibus_cyc_nxt, hc.wiring.st_i_ibus_ack,
        hwL.no_iack tL (by omega) (Nat.le_refl _), hDoneL, hc.wiring.st_i_rst, hRstL]; simpa using hwL.ibus_cyc
  · rw [hStepEq, stEqs.init_done_nxt, hc.wiring.st_i_rst, hRstL, hDoneL]; simpa using hwL.init_done
  · rw [hStepEq, stEqs.o_ctrl_jump_nxt, hc.wiring.st_i_rst, hRstL, hDoneL]; simpa using hwL.ctrl_jump
  · rw [hStepEq, stEqs.cnt_r_nxt, hc.wiring.st_i_rst, hRstL, hwL.cnt_r, hDoneL,
        hc.wiring.st_i_rf_ready, hRdyCL]; decide
  · rw [hStepEq, stEqs.o_cnt_nxt, hc.wiring.st_i_rst, hRstL, hwL.o_cnt, hwL.cnt_r]; decide
  · rw [hStepEq, hrNext, hConn.i_rst_eq, hRstL, hConn.i_rreq_eq]; simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq, hc.wiring.st_i_ibus_ack, hwL.no_iack tL (by omega) (Nat.le_refl _)]; rfl
  · rw [show t₁ - 1 = tL by omega]; apply hRdyRfL
  · simp only [ServTopHierState.o_ibus_adr]
    rw [hStepEq, ctrlEqs.o_ibus_adr_nxt, hc.wiring.ctrl_i_rst, hRstL, hc.wiring.ctrl_i_pc_en, hPcEnL]
    simpa using hwL.ibus_adr
  · have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) tL 1
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero, hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
        rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hCntEnL, BitVec.zero_and])
      (fun k _ => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
    rw [← hwL.regs_eq]; funext i; simp only [rfRegsFin, hStepEq, hPres, tL, tW]
  · rw [hStepEq, ctrlEqs.cy4_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEnL, BitVec.zero_and]
  · rw [hStepEq, ctrlEqs.cyoff_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEnL, BitVec.zero_and]
  · simpa [t₁, tW, hBuf34] using hBufSh

private theorem serv_exec_shift {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (isReg isRight isArith : Bool)
    (hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = if isReg then 0b01100#5 else 0b00100#5)
    (hF3  : (c.i_ibus_rdt T).extractLsb' 12 3 = if isRight then 5#3 else 1#3)
    (hB30 : (c.i_ibus_rdt T).getLsbD 30 = isArith) :
    let insn := c.i_ibus_rdt T
    let a := readReg arch.regs (insn.extractLsb' 15 5)
    let shamt : BitVec 5 := if isReg then (readReg arch.regs (insn.extractLsb' 20 5)).extractLsb' 0 5
                            else insn.extractLsb' 20 5
    let res := if isRight then (if isArith then a.sshiftRight shamt.toNat else a >>> shamt.toNat)
               else a <<< shamt.toNat
    ∃ T', T < T' ∧
      (∀ u, T < u → u < T' → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
      AtFetch c rf T' { pc := arch.pc + 4#32, regs := writeReg arch.regs (insn.extractLsb' 7 5) res } := by
  intro insn a shamt res
  let t₀ := T + 2
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hf3sh : insn.extractLsb' 12 3 = 1#3 ∨ insn.extractLsb' 12 3 = 5#3 := by
    cases isRight <;> simp [insn, hF3]
  have hD := rv32iDecode_shift isReg (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26)) hf3sh
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧
      d.branch_op = 0#1 ∧ d.shift_op = 1#1 ∧ d.sh_right = BitVec.ofBool isRight ∧
      d.bufreg_sh_signed = BitVec.ofBool isArith ∧ d.dbus_en = 0#1 ∧
      d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 0#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
      d.ctrl_utype = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.rd_alu_en = 1#1 ∧ d.rd_mem_en = 0#1 ∧
      d.op_b_source = BitVec.ofBool isReg ∧
      d.alu_rd_sel = (if isRight then 4#3 else 0#3) ∧ d.alu_bool_op = 1#2 ∧
      d.csr_imm_en = 0#1 ∧ d.immdec_ctrl = 2#4 ∧ d.immdec_en = (if isReg then 8#4 else 12#4) := by
    have hR : (insn.extractLsb' 12 3 == 5#3) = isRight := by cases isRight <;> simp [insn, hF3]
    simp only [rv32iDecodeInsn, insn, hOp5, hR, hB30] at hD ⊢
    apply hD
  obtain ⟨hBody1, hRdy31, hAdr34, hRegs34, hIb34, _, hId34, _, hJmp34, hCnt34, hCR34,
          hRdy31Eq, hRr34, hDec34, hCy4_34, hCyOff34⟩ :=
    serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (hBody1 k hk).2.2.1) (fun j hj => (hRdy31 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isReg <;> rfl)
  have hOpB5 : ∀ k < 5, serv_bufreg2_m.portSig c.bufreg2 "o_op_b" 1 (t₀ + k) = BitVec.ofBool (shamt.getLsbD k) := by
    cases isReg with
    | true =>
      have hRs2 := serv_stage1_read_rs2 hc hrf hConn hEnv hf hAck
        (fun k hk => (hBody1 k hk).2.2.1) (fun j hj => (hRdy31 j hj).1)
        (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_rs2]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using
          congrArg ServDecoded.op_b_source (hBody1 k (by omega)).2.2.2.2.2.1
      rw [hSel]; simpa [shamt, t₀, BitVec.getLsbD_extractLsb', hk] using hRs2 k (by omega)
    | false =>
      have hImm := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 2#4 12#4 T
        (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
        (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
        (fun k hk => by rw [hc.wiring.imm_i_wb_en, (hBody1 k hk).2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.1])
        (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (hBody1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (hBody1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (hBody1 k hk).2.2.2.2.2.1)
        (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).1 ⟨Or.inl rfl, rfl⟩
      intro k hk
      rw [b2Eqs.o_op_b_eq, hc.wiring.b2_i_op_b_sel, hc.wiring.b2_i_imm]
      have hSel : serv_decode_m.portSig c.decode "o_op_b_source" 1 (t₀ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using
          congrArg ServDecoded.op_b_source (hBody1 k (by omega)).2.2.2.2.2.1
      rw [hSel]; simpa [shamt, t₀, immI_low5 insn hk] using hImm k (by omega)
  let immW : BitVec 32 := bv32OfBits fun i => (serv_immdec_m.portSig c.immdec "o_imm" 1 (t₀ + i)).getLsbD 0
  have hBuf1 := serv_bufreg_stage1_addr hc.bufreg_v a immW true false false t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (hBody1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.buf_i_imm, bv32OfBits_getLsbD _ hk, ← bv1_eq_ofBool_getLsbD'])
  have hBufData34 : serv_bufreg_m.netSig c.bufreg "data" 32 (t₀ + 32) = a := by
    have h1 := hBuf1.1; rw [(serv_bufreg_equations hc.bufreg_v).o_ext_rs1_eq] at h1
    simpa [BitVec.add_zero] using h1
  have hDhi8 : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (t₀ + 8)).extractLsb' 0 6 = shamt.zeroExtend 6 := by
    apply (serv_bufreg2_shamt_spec hc.bufreg2_v).1 t₀ shamt
      (fun k hk => by rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 k (by omega)).2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.b2_i_init, (hBody1 k (by omega)).2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.b2_i_en, (hBody1 k (by omega)).2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.b2_i_load, (hBody1 k (by omega)).2.2.2.1])
      (fun k hk => by rw [hc.wiring.b2_i_cnt_done, (hBody1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2, beq_false_of_ne (by omega : k ≠ 31)]; rfl)
      (fun k hk => by rw [hc.wiring.b2_i_bytecnt, (hBody1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.1, Nat.div_eq_of_lt hk])
      (fun k hk => by rw [hc.wiring.b2_i_cnt7, (hBody1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      hOpB5
  have hDhi31 : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (t₀ + 31)).extractLsb' 0 6 = shamt.zeroExtend 6 := by
    have hHold : ∀ n ≤ 23, serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (t₀ + 8 + n) =
        serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (t₀ + 8) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        have hk : 8 + n < 31 := by omega
        have hSh : serv_bufreg2_m.portSig c.bufreg2 "i_shift_op" 1 (t₀ + (8 + n)) = 1#1 := by
          rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 (8 + n) (by omega)).2.2.2.2.2.1
        have hShEn : serv_bufreg2_m.netSig c.bufreg2 "shift_en" 1 (t₀ + (8 + n)) = 0#1 := by
          rw [b2Eqs.shift_en_eq, hSh, hc.wiring.b2_i_bytecnt, (hBody1 (8 + n) (by omega)).2.2.2.2.2.2.2.2.2.2.2.1]
          have hnz : (BitVec.ofNat 2 ((8 + n) / 8) == 0#2) = false := by
            have : ∀ m, 8 ≤ m → m < 31 → (BitVec.ofNat 2 (m / 8) == 0#2) = false := by decide
            apply this (8 + n) (by omega) hk
          rw [hnz]; simp [bv1_and_zero']
        have hCntEn : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 (t₀ + (8 + n)) = 0#1 := by
          rw [b2Eqs.cnt_en_eq, hc.wiring.b2_i_init, (hBody1 (8 + n) (by omega)).2.2.2.2.2.2.1,
              hc.wiring.b2_i_cnt_done, (hBody1 (8 + n) (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
              beq_false_of_ne (by omega : 8 + n ≠ 31)]
          simp [show ~~~(1#1) = 0#1 from rfl, BitVec.zero_and, bv1_and_zero']
        have hLd : serv_bufreg2_m.portSig c.bufreg2 "i_load" 1 (t₀ + (8 + n)) = 0#1 := by
          rw [hc.wiring.b2_i_load, (hBody1 (8 + n) (by omega)).2.2.2.1]
        rw [show t₀ + 8 + (n + 1) = t₀ + (8 + n) + 1 by omega, b2Eqs.dhi_nxt, hShEn, hCntEn, hLd]
        simp only [bv1_or_zero', show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        rw [show t₀ + (8 + n) = t₀ + 8 + n by omega]; apply ih (by omega)
    rw [show t₀ + 31 = t₀ + 8 + 23 by omega, hHold 23 (Nat.le_refl 23), hDhi8]
  have hTake0 : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = 0#1 := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, BitVec.zero_and]
  have hSh31 : serv_bufreg2_m.portSig c.bufreg2 "i_shift_op" 1 (t₀ + 31) = 1#1 := by
    rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 31 (by omega)).2.2.2.2.2.1
  have hShEn31 : serv_bufreg2_m.netSig c.bufreg2 "shift_en" 1 (t₀ + 31) = 0#1 := by
    rw [b2Eqs.shift_en_eq, hSh31, hc.wiring.b2_i_bytecnt, (hBody1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.1]
    simp [bv1_and_zero']
  have hLd31 : serv_bufreg2_m.portSig c.bufreg2 "i_load" 1 (t₀ + 31) = 0#1 := by
    rw [hc.wiring.b2_i_load, (hBody1 31 (by omega)).2.2.2.1]
  have hDone31 : serv_state_m.portSig c.state "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
    simpa [t₀] using (hBody1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hNoIack34 : ∀ u, T < u → u < t₀ + 32 → c.i_ibus_ack u = 0#1 := by
    intro u hlo hhi
    by_cases hu1 : u = T + 1
    · subst hu1; apply ps.iack1
    · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (hBody1 (u - (T + 2)) (by omega)).2.2.1
  cases isRight with
  | false =>
    let t₁ := t₀ + 32
    have hCntEn31 : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 (t₀ + 31) = 0#1 := by
      rw [b2Eqs.cnt_en_eq, hc.wiring.b2_i_init, (hBody1 31 (by omega)).2.2.2.2.2.2.1,
          hc.wiring.b2_i_sh_right]
      have hSr : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₀ + 31) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (hBody1 31 (by omega)).2.2.2.2.2.1
      rw [hSr]; simp [show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
    have hDhi32 : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 t₁).extractLsb' 0 6 = shamt.zeroExtend 6 := by
      rw [show t₁ = t₀ + 31 + 1 by omega, b2Eqs.dhi_nxt, hShEn31, hCntEn31, hLd31]
      simp only [bv1_or_zero', show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
      apply hDhi31
    have hWreq31 : c.o_rf_wreq (t₀ + 31) = 1#1 := by
      simp only [ServTopHierState.o_rf_wreq]
      rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_sh_right]
      have hShS : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₀ + 31) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 31 (by omega)).2.2.2.2.2.1
      have hSrS : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₀ + 31) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (hBody1 31 (by omega)).2.2.2.2.2.1
      rw [hShS, hSrS, hDone31, (hBody1 31 (by omega)).2.2.2.2.2.2.1]
      simp [bv1_and_one', bv1_one_or']
    have hCR1 : serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 := by
      rw [show t₁ = t₀ + 32 from rfl, hCR34, hWreq31]; rfl
    have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack34
      hIb34 hId34 hCR1 hCnt34 hRr34
    have hJmp1 : serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 0#1 := by
      rw [show t₁ = t₀ + 32 from rfl, hJmp34, hTake0]
    have hShDone := serv_bufreg2_left_shift_done hc.bufreg2_v t₁ shamt hDhi32
      (fun k hk => by rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k hk).2.2.2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.b2_i_init, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.b2_i_load, (ls2.1 k hk).2.2.2.1])
    have hBufOut := serv_bufreg_left_shift_out hc.bufreg_v t₁ shamt
      (fun k hk => by rw [hc.wiring.buf_i_init, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by
        rw [hc.wiring.buf_i_en, stEqs.o_bufreg_en_eq, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1,
            (ls2.1 k hk).2.2.2.2.2.2.2.2.1, hc.wiring.st_i_branch_op, hc.wiring.st_i_shift_op,
            hc.wiring.st_i_sh_right, hc.wiring.st_i_sh_done]
        have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hShS : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₁ + k) = 1#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hSrS : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (ls2.1 k hk).2.2.2.2.2.2.2.1
        rw [hBr, hShS, hSrS, hShDone k hk]
        simp [BitVec.zero_and, bv1_and_zero', bv1_one_and', bv1_zero_or'])
    have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₁ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
      hCy4_34 hCyOff34
      (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
      (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
      (fun k _ => hc.wiring.ctrl_i_iscomp _)
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
      (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
    have hRdAddr2 : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = insn.extractLsb' 7 5 := by
      have hHold := serv_hold_rd_addr hc hAck (n := 64)
        (fun j hj => by
          by_cases hlt : T + 1 + j < t₁
          · apply hNoIack34 (T + 1 + j) (by omega) hlt
          · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using (ls2.1 (T + 1 + j - t₁) (by omega)).2.2.1)
        (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isReg <;> rfl)
      intro k hk; simpa [t₁, t₀, show T + 1 + (33 + k) = T + 34 + k by omega] using hHold (33 + k) (by omega)
    have hPc34 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := hAdr34
    have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack34
      hIb34 hId34 hCR1 hCnt34 hRr34
      (by rw [show t₁ - 1 = t₀ + 31 by omega, hRdy31Eq, hWreq31])
      hRegs34 hf.x0_zero (arch.pc + 4#32) res (pc_add4_even hf.pc_even)
      (by simp only [ServTopHierState.o_ibus_adr]; rw [hCtrl.1, hPc34])
      (Or.inr ⟨hD'.2.1, hRdAddr2, fun k hk => by
        simp only [ServTopHierState.o_wdata0]
        rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en,
            hc.wiring.rf_i_alu_rd]
        have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₁ + k) = 1#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hAluSel : serv_alu_m.portSig c.alu "i_rd_sel" 3 (t₁ + k) = 0#3 := by
          rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_rd_sel (ls2.1 k hk).2.2.2.2.2.2.2.1
        rw [hRa, hRm, hCtrl.2 k hk, serv_alu_shift_o_rd hc.alu_v (t₁ + k) (Or.inl hAluSel),
            hc.wiring.alu_i_buf, hBufOut k hk, hBufData34]
        simp [bv1_one_and', bv1_and_one', bv1_and_zero', bv1_zero_or', bv1_or_zero', res]⟩)
    refine ⟨t₁ + 32, by omega, ?_, by simpa [insn, hD'.2.1] using hFin.2⟩
    intro u hlo hhi
    by_cases hu1 : u = T + 1
    · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
    · by_cases hu34 : u < t₁
      · have hb := hBody1 (u - t₀) (by omega)
        rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩
      · simpa [show t₁ + (u - t₁) = u by omega] using hFin.1 (u - t₁) (by omega)
  | true =>
    let t₁ := t₀ + 32 + shamt.toNat
    have hCntEn31 : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 (t₀ + 31) = 1#1 := by
      rw [b2Eqs.cnt_en_eq, hSh31, hc.wiring.b2_i_cnt_done, hDone31, hc.wiring.b2_i_sh_right]
      have hSr : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₀ + 31) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (hBody1 31 (by omega)).2.2.2.2.2.1
      rw [hSr]; simp [bv1_and_one', bv1_or_one']
    have hShDone31 : serv_bufreg2_m.portSig c.bufreg2 "o_sh_done" 1 (t₀ + 31) = BitVec.ofBool (shamt == 0#5) := by
      rw [b2Eqs.o_sh_done_eq, b2Eqs.dat_shamt_eq, hCntEn31]
      simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_append, show (5 : Nat) < 6 by omega, hDhi31]
      congr 1
      have hCheck : ∀ s : BitVec 5, (s.zeroExtend 6 - 1#6).getLsbD 5 = (s == 0#5) := by decide
      apply hCheck shamt
    have hWreq31 : c.o_rf_wreq (t₀ + 31) = BitVec.ofBool (shamt == 0#5) := by
      simp only [ServTopHierState.o_rf_wreq]
      rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_sh_right,
          hc.wiring.st_i_sh_done, hc.wiring.st_i_dbus_ack, hc.wiring.st_i_branch_op, hc.wiring.st_i_alu_sel1]
      have hShS : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₀ + 31) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 31 (by omega)).2.2.2.2.2.1
      have hSrS : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₀ + 31) = 1#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (hBody1 31 (by omega)).2.2.2.2.2.1
      have hBrS : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
      have hSelS : serv_decode_m.portSig c.decode "o_alu_rd_sel" 3 (t₀ + 31) = 4#3 := by
        simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_rd_sel (hBody1 31 (by omega)).2.2.2.2.2.1
      rw [hShS, hSrS, hShDone31, hDone31, (hBody1 31 (by omega)).2.2.2.2.2.2.1,
          (hBody1 31 (by omega)).2.2.2.1, hBrS, hSelS]
      simp [bv1_and_one', bv1_one_and', bv1_one_or', bv1_or_zero', bv1_and_zero', BitVec.zero_and]
    have hEntry :
        (∀ u, T < u → u < t₁ → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1 ∧ c.i_ibus_ack u = 0#1) ∧
        serv_state_m.netSig c.state "ibus_cyc" 1 t₁ = 0#1 ∧
        serv_state_m.netSig c.state "init_done" 1 t₁ = 1#1 ∧
        serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 0#1 ∧
        serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 ∧
        serv_state_m.netSig c.state "o_cnt" 3 t₁ = 0#3 ∧
        rf.rreqR t₁ = 0#1 ∧
        rf.o_ready (t₁ - 1) = 1#1 ∧
        c.o_ibus_adr t₁ = arch.pc ∧
        rfRegsFin rf t₁ = arch.regs ∧
        serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 t₁ = 0#1 ∧
        serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 t₁ = 0#1 ∧
        serv_bufreg_m.netSig c.bufreg "data" 32 t₁ = res := by
      by_cases hSh0 : shamt = 0#5
      · have ht1Eq : t₁ = t₀ + 32 := by simp [t₁, hSh0]
        rw [ht1Eq]
        have hW1 : c.o_rf_wreq (t₀ + 31) = 1#1 := by rw [hWreq31, hSh0]; rfl
        refine ⟨?_, hIb34, hId34, by rw [hJmp34, hTake0],
                by rw [hCR34, hW1]; rfl, hCnt34, hRr34,
                by rw [show t₀ + 32 - 1 = t₀ + 31 by omega, hRdy31Eq, hW1],
                hAdr34, hRegs34, hCy4_34, hCyOff34,
                by rw [hBufData34]; cases isArith <;> simp [res, hSh0]⟩
        intro u hlo hhi
        by_cases hu1 : u = T + 1
        · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1, ps.iack1⟩
        · have hb := hBody1 (u - t₀) (by omega)
          rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1, hb.2.2.1⟩
      · have hW0 : c.o_rf_wreq (t₀ + 31) = 0#1 := by rw [hWreq31, beq_false_of_ne hSh0]; rfl
        have hDhi34 : (serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (T + 34)).extractLsb' 0 6 =
            BitVec.ofNat 6 (shamt.toNat - 1) := by
          rw [show T + 34 = t₀ + 31 + 1 by omega, b2Eqs.dhi_nxt, hCntEn31, hLd31,
              b2Eqs.dat_shamt_eq, hCntEn31]
          simp only [bv1_or_one', bv1_or_zero', beq_self_eq_true, ↓reduceIte,
                     show (0#1 == 1#1) = false from rfl, Bool.false_eq_true,
                     show ~~~(1#1) = 0#1 from rfl, bv1_and_zero', bv8_and_ff']
          rw [dhi_sub1_extract6, hDhi31]
          have hCheck : ∀ s : BitVec 5, s ≠ 0#5 → s.zeroExtend 6 - 1#6 = BitVec.ofNat 6 (s.toNat - 1) := by decide
          apply hCheck shamt hSh0
        have hw := serv_shift_right_wait hc hrf hConn hEnv hAck a shamt isArith hSh0
          hD'.2.2.2.1 hD'.2.2.2.2.1 hD'.2.2.2.2.2.1 hD'.2.2.1 hD'.2.2.2.2.2.2.1
          hNoIack34 hIb34 hId34 (by rw [hJmp34, hTake0]) (by rw [hCR34, hW0]; rfl)
          hCnt34 hRr34 hAdr34 hRegs34 hDec34 hCy4_34 hCyOff34 hBufData34 hDhi34
        refine ⟨?_, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
                hw.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.1,
                hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2.2.1,
                hw.2.2.2.2.2.2.2.2.2.2.2.2⟩
        intro u hlo hhi
        by_cases hu1 : u = T + 1
        · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1, ps.iack1⟩
        · by_cases hu34 : u < t₀ + 32
          · have hb := hBody1 (u - t₀) (by omega)
            rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1, hb.2.2.1⟩
          · simpa [t₀, show T + 34 + (u - (T + 34)) = u by omega] using hw.1 (u - (T + 34)) (by omega)
    obtain ⟨hPre, hIb1, hId1, hJmp1, hCR1, hC1, hRr1, hRdy1, hAdr1, hRegs1, hCy4_1, hCyOff1, hBufData1⟩ := hEntry
    have hNoIack1 : ∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1 := fun u hlo hhi => (hPre u hlo hhi).2.2
    have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
      hIb1 hId1 hCR1 hC1 hRr1
    have hShOut := (serv_bufreg_shift_out hc.bufreg_v t₁ isArith
      (fun k hk => by
        rw [hc.wiring.buf_i_en, stEqs.o_bufreg_en_eq, (ls2.1 k hk).2.2.2.2.2.2.2.2.1,
            hc.wiring.st_i_shift_op, hc.wiring.st_i_sh_right]
        have hShS : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₁ + k) = 1#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hSrS : serv_decode_m.portSig c.decode "o_sh_right" 1 (t₁ + k) = 1#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.1] using congrArg ServDecoded.sh_right (ls2.1 k hk).2.2.2.2.2.2.2.1
        rw [hShS, hSrS]; simp [bv1_one_or', bv1_and_one', bv1_or_one'])
      (fun k hk => by rw [hc.wiring.buf_i_init, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.buf_i_sh_signed]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_sh_signed (ls2.1 k hk).2.2.2.2.2.2.2.1)).1
    have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₁ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
      hCy4_1 hCyOff1
      (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
      (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
      (fun k _ => hc.wiring.ctrl_i_iscomp _)
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
      (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
      (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
      (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
    have hRdAddr2 : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = insn.extractLsb' 7 5 := by
      have hHold := serv_hold_rd_addr hc hAck (n := (t₁ - (T + 1)) + 32)
        (fun j hj => by
          by_cases hlt : T + 1 + j < t₁
          · apply hNoIack1 (T + 1 + j) (by omega) hlt
          · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using (ls2.1 (T + 1 + j - t₁) (by omega)).2.2.1)
        (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; cases isReg <;> rfl)
      intro k hk; simpa [show T + 1 + ((t₁ - (T + 1)) + k) = t₁ + k by omega] using hHold ((t₁ - (T + 1)) + k) (by omega)
    have hPc1 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := hAdr1
    have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hAck hNoIack1
      hIb1 hId1 hCR1 hC1 hRr1 hRdy1 hRegs1 hf.x0_zero (arch.pc + 4#32) res (pc_add4_even hf.pc_even)
      (by simp only [ServTopHierState.o_ibus_adr]; rw [hCtrl.1, hPc1])
      (Or.inr ⟨hD'.2.1, hRdAddr2, fun k hk => by
        simp only [ServTopHierState.o_wdata0]
        rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en,
            hc.wiring.rf_i_alu_rd]
        have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₁ + k) = 1#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hAluSel : serv_alu_m.portSig c.alu "i_rd_sel" 3 (t₁ + k) = 4#3 := by
          rw [hc.wiring.alu_i_rd_sel]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_rd_sel (ls2.1 k hk).2.2.2.2.2.2.2.1
        have hAluBool : serv_alu_m.portSig c.alu "i_bool_op" 2 (t₁ + k) = 1#2 := by
          rw [hc.wiring.alu_i_bool_op]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.alu_bool_op (ls2.1 k hk).2.2.2.2.2.2.2.1
        rw [hRa, hRm, hCtrl.2 k hk, serv_alu_shift_o_rd hc.alu_v (t₁ + k) (Or.inr ⟨hAluSel, hAluBool⟩),
            hc.wiring.alu_i_buf, hShOut k hk, hBufData1]
        simp [bv1_one_and', bv1_and_one', bv1_and_zero', bv1_zero_or', bv1_or_zero']⟩)
    refine ⟨t₁ + 32, by omega, ?_, by simpa [insn, hD'.2.1] using hFin.2⟩
    intro u hlo hhi
    by_cases hu1 : u < t₁
    · have hp := hPre u hlo hu1; refine ⟨hp.1, hp.2.1⟩
    · simpa [show t₁ + (u - t₁) = u by omega] using hFin.1 (u - t₁) (by omega)

/-! ### Unified Non-Memory Dispatcher (All 29 Pure-RV32I Non-Memory Instructions) -/

private theorem zeroExtend32_extract5 (x : BitVec 5) :
    (x.zeroExtend 32).extractLsb' 0 5 = x := by
  revert x; decide

/-- **All-29 Non-Memory RV32I Execution Theorem (`serv_exec_nonmem`):**
    For every non-memory pure-RV32I instruction (`LUI`, `AUIPC`, `JAL`, `JALR`, all 6 branches,
    all 9 `OP-IMM`, all 10 `OP`), accepting `i_ibus_ack T = 1#1` at `AtFetch c rf T arch`
    advances with quiet buses to `AtFetch c rf T' arch'` matching `execNonMem arch dec = some arch'`. -/
theorem serv_exec_nonmem {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch arch' : RV32IState} {dec : RV32IInsn}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some dec)
    (hExec : execNonMem arch dec = some arch') :
    ∃ T', T < T' ∧
      (∀ u, T < u → u < T' → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
      AtFetch c rf T' arch' := by
  unfold decodeRV32I at hDec
  dsimp only at hDec
  split at hDec
  · -- LUI (`0b0110111`)
    rename_i hOp7
    cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
    have h := serv_exec_utype hc hrf hConn hEnv hf hAck false (by rw [opcode5_of_opcode7 hOp7]; rfl)
    refine ⟨T + 34, by omega, h.1, h.2⟩
  · -- AUIPC (`0b0010111`)
    rename_i hOp7
    cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
    have h := serv_exec_utype hc hrf hConn hEnv hf hAck true (by rw [opcode5_of_opcode7 hOp7]; rfl)
    refine ⟨T + 34, by omega, h.1, h.2⟩
  · -- JAL (`0b1101111`)
    rename_i hOp7
    cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
    have h := serv_exec_jump hc hrf hConn hEnv hf hAck false (by rw [opcode5_of_opcode7 hOp7]; rfl)
      (by intro h; cases h)
    refine ⟨T + 66, by omega, h.1, h.2⟩
  · -- JALR (`0b1100111`)
    rename_i hOp7
    split at hDec
    · rename_i hF3b
      have hF3 : (c.i_ibus_rdt T).extractLsb' 12 3 = 0#3 := beq_iff_eq.mp hF3b
      cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_jump hc hrf hConn hEnv hf hAck true (by rw [opcode5_of_opcode7 hOp7]; rfl)
        (fun _ => hF3)
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · cases hDec
  · -- BRANCH (`0b1100011`)
    rename_i hOp7
    have hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = 0b11000#5 := by rw [opcode5_of_opcode7 hOp7]; rfl
    split at hDec
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .beq hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .bne hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .blt hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .bge hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .bltu hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_branch hc hrf hConn hEnv hf hAck .bgeu hOp5 hF3
      refine ⟨T + 66, by omega, h.1, h.2⟩
    · cases hDec
  · -- LOAD (`0b0000011`): contradiction with `execNonMem`
    split at hDec <;> cases hDec <;> simp [execNonMem] at hExec
  · -- STORE (`0b0100011`): contradiction with `execNonMem`
    split at hDec <;> cases hDec <;> simp [execNonMem] at hExec
  · -- OP-IMM (`0b0010011`)
    rename_i hOp7
    have hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = 0b00100#5 := by rw [opcode5_of_opcode7 hOp7]; rfl
    split at hDec
    · -- ADDI
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck false .add hOp5
        (Or.inl ⟨rfl, hF3, fun h => by cases h⟩)
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- SLTI
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_slt hc hrf hConn hEnv hf hAck false true hOp5 hF3
      refine ⟨T + 66, by omega, h.1, by simpa [execAluOp] using h.2⟩
    · -- SLTIU
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_slt hc hrf hConn hEnv hf hAck false false hOp5 hF3
      refine ⟨T + 66, by omega, h.1, by simpa [execAluOp] using h.2⟩
    · -- XORI
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck false .xor hOp5
        (Or.inr (Or.inr (Or.inl ⟨rfl, hF3⟩)))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- ORI
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck false .or hOp5
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF3⟩))))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- ANDI
      rename_i hF3; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck false .and hOp5
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hF3⟩))))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- SLLI
      rename_i hF3
      split at hDec
      · rename_i hF7b
        have hF7 : (c.i_ibus_rdt T).extractLsb' 25 7 = 0b0000000#7 := beq_iff_eq.mp hF7b
        cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
        have h := serv_exec_shift hc hrf hConn hEnv hf hAck false false false hOp5 hF3 (bit30_of_funct7 hF7)
        simpa [execAluOp, zeroExtend32_extract5] using h
      · cases hDec
    · -- SRLI / SRAI
      rename_i hF3
      split at hDec
      · rename_i hF7b
        have hF7 : (c.i_ibus_rdt T).extractLsb' 25 7 = 0b0000000#7 := beq_iff_eq.mp hF7b
        cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
        have h := serv_exec_shift hc hrf hConn hEnv hf hAck false true false hOp5 hF3 (bit30_of_funct7 hF7)
        simpa [execAluOp, zeroExtend32_extract5] using h
      · split at hDec
        · rename_i hF7b
          have hF7 : (c.i_ibus_rdt T).extractLsb' 25 7 = 0b0100000#7 := beq_iff_eq.mp hF7b
          cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
          have h := serv_exec_shift hc hrf hConn hEnv hf hAck false true true hOp5 hF3 (bit30_of_funct7 hF7)
          simpa [execAluOp, zeroExtend32_extract5] using h
        · cases hDec
    · cases hDec
  · -- OP (`0b0110011`)
    rename_i hOp7
    have hOp5 : (c.i_ibus_rdt T).extractLsb' 2 5 = 0b01100#5 := by rw [opcode5_of_opcode7 hOp7]; rfl
    split at hDec
    · -- ADD
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck true .add hOp5
        (Or.inl ⟨rfl, hF3, fun _ => bit30_of_funct7 hF7⟩)
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- SUB
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck true .sub hOp5
        (Or.inr (Or.inl ⟨rfl, rfl, hF3, bit30_of_funct7 hF7⟩))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- SLL
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_shift hc hrf hConn hEnv hf hAck true false false hOp5 hF3 (bit30_of_funct7 hF7)
      simpa [execAluOp] using h
    · -- SLT
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_slt hc hrf hConn hEnv hf hAck true true hOp5 hF3
      refine ⟨T + 66, by omega, h.1, by simpa [execAluOp] using h.2⟩
    · -- SLTU
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_slt hc hrf hConn hEnv hf hAck true false hOp5 hF3
      refine ⟨T + 66, by omega, h.1, by simpa [execAluOp] using h.2⟩
    · -- XOR
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck true .xor hOp5
        (Or.inr (Or.inr (Or.inl ⟨rfl, hF3⟩)))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- SRL
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_shift hc hrf hConn hEnv hf hAck true true false hOp5 hF3 (bit30_of_funct7 hF7)
      simpa [execAluOp] using h
    · -- SRA
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_shift hc hrf hConn hEnv hf hAck true true true hOp5 hF3 (bit30_of_funct7 hF7)
      simpa [execAluOp] using h
    · -- OR
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck true .or hOp5
        (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hF3⟩))))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · -- AND
      rename_i hF3 hF7; cases hDec; simp only [execNonMem, Option.some.injEq] at hExec; subst hExec
      have h := serv_exec_alu1stage hc hrf hConn hEnv hf hAck true .and hOp5
        (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hF3⟩))))
      refine ⟨T + 34, by omega, h.1, h.2⟩
    · cases hDec
  · cases hDec

/-! ### Family 7: Memory Loads & Stores (`LB`/`LH`/`LW`/`LBU`/`LHU`/`SB`/`SH`/`SW`, 8 instructions) -/

/-- Hardware invariant while waiting for Wishbone `i_dbus_ack` on a pure-RV32I `LOAD` or `STORE`
    fetched at cycle `T` (valid at hardware cycle `t ≥ T + 34`). -/
structure AtDbusWait (c : ServTopHierState) (rf : ServRFModelState) (T t : Nat)
    (arch : RV32IState) (effAddr : BitVec 32) : Prop where
  t_ge        : T + 34 ≤ t
  ack_T       : c.i_ibus_ack T = 1#1
  no_iack     : ∀ u, T < u → u < t → c.i_ibus_ack u = 0#1
  pc_even     : arch.pc.getLsbD 0 = false
  x0_zero     : arch.regs ⟨0, by omega⟩ = 0#32
  ibus_adr    : c.o_ibus_adr t = arch.pc
  regs_eq     : rfRegsFin rf t = arch.regs
  ibus_cyc    : serv_state_m.netSig c.state "ibus_cyc" 1 t = 0#1
  init_done   : serv_state_m.netSig c.state "init_done" 1 t = 1#1
  ctrl_jump   : serv_state_m.portSig c.state "o_ctrl_jump" 1 t = 0#1
  cnt_r       : serv_state_m.netSig c.state "cnt_r" 4 t = 0#4
  o_cnt       : serv_state_m.netSig c.state "o_cnt" 3 t = 0#3
  rreq_r      : rf.rreqR t = 0#1
  cy4_zero    : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 t = 0#1
  cyoff_zero  : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 t = 0#1
  dec_eq      : servDecodeOutputs c.decode t = rv32iDecodeInsn (c.i_ibus_rdt T)
  dbus_en     : (rv32iDecodeInsn (c.i_ibus_rdt T)).dbus_en = 1#1
  shift_op0   : (rv32iDecodeInsn (c.i_ibus_rdt T)).shift_op = 0#1
  branch_op0  : (rv32iDecodeInsn (c.i_ibus_rdt T)).branch_op = 0#1
  buf_lsb     : serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t = effAddr.extractLsb' 0 2
  dbus_adr    : c.o_dbus_adr t = wordAlign effAddr
  dbus_cyc    : c.o_dbus_cyc t = 1#1
  ibus_cyc_o  : c.o_ibus_cyc t = 0#1

private theorem decodeRV32I_load_fields {insn : BitVec 32} {op : LoadOp} {rd rs1 : BitVec 5} {imm : BitVec 32}
    (h : decodeRV32I insn = some (.load op rd rs1 imm)) :
    insn.extractLsb' 2 5 = 0b00000#5 ∧
    rd = insn.extractLsb' 7 5 ∧
    rs1 = insn.extractLsb' 15 5 ∧
    imm = immI insn ∧
    insn.extractLsb' 12 3 = match op with | .lb => 0#3 | .lh => 1#3 | .lw => 2#3 | .lbu => 4#3 | .lhu => 5#3 := by
  unfold decodeRV32I at h; dsimp only at h
  split at h
  · cases h
  · cases h
  · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i hOp7
    have hOp5 : insn.extractLsb' 2 5 = 0b00000#5 := by rw [opcode5_of_opcode7 hOp7]; rfl
    split at h
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.load.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.load.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.load.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.load.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.load.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · cases h
  · split at h <;> cases h
  · split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
  · split at h <;> cases h
  · cases h

private theorem decodeRV32I_store_fields {insn : BitVec 32} {op : StoreOp} {rs1 rs2 : BitVec 5} {imm : BitVec 32}
    (h : decodeRV32I insn = some (.store op rs1 rs2 imm)) :
    insn.extractLsb' 2 5 = 0b01000#5 ∧
    rs1 = insn.extractLsb' 15 5 ∧
    rs2 = insn.extractLsb' 20 5 ∧
    imm = immS insn ∧
    insn.extractLsb' 12 3 = match op with | .sb => 0#3 | .sh => 1#3 | .sw => 2#3 := by
  unfold decodeRV32I at h; dsimp only at h
  split at h
  · cases h
  · cases h
  · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · rename_i hOp7
    have hOp5 : insn.extractLsb' 2 5 = 0b01000#5 := by rw [opcode5_of_opcode7 hOp7]; rfl
    split at h
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.store.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.store.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · rename_i hF3; simp only [Option.some.injEq, RV32IInsn.store.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩; refine ⟨hOp5, rfl, rfl, rfl, hF3⟩
    · cases h
  · split at h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · cases h
    · split at h <;> cases h
    · split at h
      · cases h
      · split at h <;> cases h
    · cases h
  · split at h <;> cases h
  · cases h

/-- Helper: when `o_bufreg_en = 0#1` and `o_init = 0#1`, `serv_bufreg` preserves its 32-bit `data`. -/
private theorem serv_bufreg_hold_data {c : ServTopHierState} (hc : c.valid) (t : Nat)
    (hEn : serv_state_m.portSig c.state "o_bufreg_en" 1 t = 0#1)
    (hInit : serv_state_m.portSig c.state "o_init" 1 t = 0#1) :
    serv_bufreg_m.netSig c.bufreg "data" 32 (t + 1) =
      serv_bufreg_m.netSig c.bufreg "data" 32 t := by
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have hHi := bufEqs.data_hi_nxt t
  have hLo := bufEqs.data_lo_nxt t
  rw [hc.wiring.buf_i_en, hEn] at hHi hLo
  rw [hc.wiring.buf_i_init, hInit] at hLo
  simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hHi hLo
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  by_cases h2 : i < 2
  · have h := congrArg (fun v => v.getLsbD i) hLo
    simpa [BitVec.getLsbD_extractLsb', h2] using h
  · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi
    simpa [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, show 2 + (i - 2) = i by omega] using h

/-- **Load Stage-1 Theorem (`serv_exec_load_stage1`):**
    Executes Stage 1 of any pure-RV32I load (`LB`/`LH`/`LW`/`LBU`/`LHU`), keeping buses quiet on
    `(T, T + 34)` and asserting the exact Wishbone read request at `T + 34` (`AtDbusWait`). -/
theorem serv_exec_load_stage1 {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} {op : LoadOp} {rd rs1 : BitVec 5} {imm : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some (.load op rd rs1 imm)) :
    let effAddr := readReg arch.regs rs1 + imm
    (∀ u, T < u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtDbusWait c rf T (T + 34) arch effAddr ∧
    c.o_dbus_adr (T + 34) = wordAlign effAddr ∧
    c.o_dbus_sel (T + 34) = loadSel op effAddr ∧
    c.o_dbus_we (T + 34) = 0#1 := by
  intro effAddr
  let insn := c.i_ibus_rdt T
  let t₀ := T + 2
  obtain ⟨hOp5, hRd, hRs1Eq, hImmEq, hF3⟩ := decodeRV32I_load_fields hDec
  subst hRd; subst hRs1Eq; subst hImmEq
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have memIfEqs := serv_mem_if_equations hc.memIf_v
  have hD := rv32iDecode_load (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  let isW := match op with | .lw => true | _ => false
  let isH := match op with | .lh | .lhu => true | _ => false
  let isS := match op with | .lb | .lh | .lw => true | _ => false
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧
      d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧ d.dbus_en = 1#1 ∧ d.mem_cmd = 0#1 ∧ d.mdu_op = 0#1 ∧
      d.mem_word = BitVec.ofBool isW ∧ d.mem_half = BitVec.ofBool isH ∧ d.mem_signed = BitVec.ofBool isS ∧
      d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
      d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧
      d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 1#1 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = 2#4 ∧ d.immdec_en = 12#4 := by
    have hW : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 1 = isW := by cases op <;> simp [hF3, isW]
    have hH : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 0 = isH := by cases op <;> simp [hF3, isH]
    have hS : (!(((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 2)) = isS := by cases op <;> simp [hF3, isS]
    simp only [rv32iDecodeInsn, insn, hOp5] at hD ⊢
    rw [hW, hH, hS] at hD; apply hD
  obtain ⟨hBody1, hRdy31, hAdr34, hRegs34, hIb34, hOIb34, hId34, _, hJmp34, hCnt34, hCR34,
          _, hRr34, hDec34, hCy4_34, hCyOff34⟩ :=
    serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (hBody1 k hk).2.2.1) (fun j hj => (hRdy31 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hImm := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 2#4 12#4 T
    (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
    (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, (hBody1 k hk).2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).1 ⟨Or.inl rfl, rfl⟩
  have hBuf1 := serv_bufreg_stage1_addr hc.bufreg_v
    (readReg arch.regs (insn.extractLsb' 15 5)) (immI insn) true true false t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (hBody1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.buf_i_imm]; apply hImm k hk)
  have hTake0 : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = 0#1 := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, BitVec.zero_and]
  have hWreq0 : c.o_rf_wreq (t₀ + 31) = 0#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_dbus_ack,
        hc.wiring.st_i_branch_op, hc.wiring.st_i_rd_alu_en]
    have hSh : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 31 (by omega)).2.2.2.2.2.1
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
    have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (hBody1 31 (by omega)).2.2.2.2.2.1
    rw [hSh, (hBody1 31 (by omega)).2.2.2.1, hBr, hRa]
    simp [BitVec.zero_and, bv1_or_zero']
  have hCR0 : serv_state_m.netSig c.state "cnt_r" 4 (T + 34) = 0#4 := by
    rw [show T + 34 = t₀ + 32 by omega, hCR34, hWreq0]; rfl
  have hDbusCyc : c.o_dbus_cyc (T + 34) = 1#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq, stEqs.o_cnt_en_eq, hCR0, hId34, hc.wiring.st_i_dbus_en,
        hc.wiring.st_i_mem_mis, memIfEqs.o_misalign_eq]
    have hDbEn : serv_decode_m.portSig c.decode "o_dbus_en" 1 (T + 34) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.dbus_en hDec34
    rw [hDbEn]; decide
  have hLsb34 : serv_bufreg_m.portSig c.bufreg "o_lsb" 2 (T + 34) = effAddr.extractLsb' 0 2 := by
    simpa [t₀, effAddr] using hBuf1.2.1
  have hDAdr34 : c.o_dbus_adr (T + 34) = wordAlign effAddr := by
    simp only [ServTopHierState.o_dbus_adr, wordAlign]; simpa [t₀, effAddr] using hBuf1.2.2
  have hWord34 : serv_decode_m.portSig c.decode "o_mem_word" 1 (T + 34) = BitVec.ofBool isW := by
    have h := congrArg ServDecoded.mem_word hDec34
    rw [hD'.2.2.2.2.2.2.2.1] at h; simpa [servDecodeOutputs, t₀] using h
  have hHalf34 : serv_decode_m.portSig c.decode "o_mem_half" 1 (T + 34) = BitVec.ofBool isH := by
    have h := congrArg ServDecoded.mem_half hDec34
    rw [hD'.2.2.2.2.2.2.2.2.1] at h; simpa [servDecodeOutputs, t₀] using h
  have hAln34 := hEnv.aligned_dbus (T + 34) (by omega) hDbusCyc
  have hSel34 : c.o_dbus_sel (T + 34) = loadSel op effAddr := by
    simp only [ServTopHierState.o_dbus_sel]
    rw [loadSel_eq_rvByteSel op effAddr]
    have hW34' : serv_mem_if_m.portSig c.memIf "i_word" 1 (T + 34) = BitVec.ofBool isW := by
      rw [hc.wiring.mem_i_word, hWord34]
    have hH34' : serv_mem_if_m.portSig c.memIf "i_half" 1 (T + 34) = BitVec.ofBool isH := by
      rw [hc.wiring.mem_i_half, hHalf34]
    have hL34' : serv_mem_if_m.portSig c.memIf "i_lsb" 2 (T + 34) = effAddr.extractLsb' 0 2 := by
      rw [hc.wiring.mem_i_lsb, hLsb34]
    have hSpec := serv_mem_if_wb_sel_spec hc.memIf_v (T + 34) isW isH (effAddr.extractLsb' 0 2)
      hW34' hH34' hL34'
      ⟨fun hw => by rw [← hLsb34]; apply hAln34.1; rw [hWord34, hw]; rfl,
       fun hh => by rw [← hLsb34]; apply hAln34.2; rw [hHalf34, hh]; rfl⟩
    apply hSpec
  have hWe34 : c.o_dbus_we (T + 34) = 0#1 := by
    simp only [ServTopHierState.o_dbus_we]
    simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.1] using congrArg ServDecoded.mem_cmd hDec34
  have hWait34 : AtDbusWait c rf T (T + 34) arch effAddr :=
    ⟨Nat.le_refl _, hAck,
     fun u hlo hhi => by
       by_cases hu1 : u = T + 1
       · subst hu1; apply ps.iack1
       · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (hBody1 (u - (T + 2)) (by omega)).2.2.1,
     hf.pc_even, hf.x0_zero, hAdr34, hRegs34, hIb34, hId34, by rw [hJmp34, hTake0],
     hCR0, hCnt34, hRr34, hCy4_34, hCyOff34, hDec34,
     hD'.2.2.2.2.1, hD'.2.2.2.1, hD'.2.2.1, hLsb34, hDAdr34, hDbusCyc, hOIb34⟩
  refine ⟨?_, hWait34, hDAdr34, hSel34, hWe34⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · have hb := hBody1 (u - t₀) (by omega)
    rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩

/-- **Store Stage-1 Theorem (`serv_exec_store_stage1`):**
    Executes Stage 1 of any pure-RV32I store (`SB`/`SH`/`SW`), keeping buses quiet on `(T, T + 34)`
    and asserting the exact Wishbone write request `(addr, masked wdata, sel, we = 1)` at `T + 34`. -/
theorem serv_exec_store_stage1 {c : ServTopHierState} {rf : ServRFModelState} {T : Nat}
    {arch : RV32IState} {op : StoreOp} {rs1 rs2 : BitVec 5} {imm : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hf : AtFetch c rf T arch) (hAck : c.i_ibus_ack T = 1#1)
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some (.store op rs1 rs2 imm)) :
    let effAddr := readReg arch.regs rs1 + imm
    let fmt := storeFormat op effAddr (readReg arch.regs rs2)
    (∀ u, T < u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtDbusWait c rf T (T + 34) arch effAddr ∧
    c.o_dbus_adr (T + 34) = wordAlign effAddr ∧
    maskBytes (c.o_dbus_dat (T + 34)) (c.o_dbus_sel (T + 34)) = fmt.1 ∧
    c.o_dbus_sel (T + 34) = fmt.2 ∧
    c.o_dbus_we (T + 34) = 1#1 := by
  intro effAddr fmt
  let insn := c.i_ibus_rdt T
  let t₀ := T + 2
  obtain ⟨hOp5, hRs1Eq, hRs2Eq, hImmEq, hF3⟩ := decodeRV32I_store_fields hDec
  subst hRs1Eq; subst hRs2Eq; subst hImmEq
  have ps := serv_settle_after_iack hc hrf hConn hEnv hf hAck
  have stEqs := serv_state_equations hc.state_v
  have memIfEqs := serv_mem_if_equations hc.memIf_v
  have hD := rv32iDecode_store (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  let isW := match op with | .sw => true | _ => false
  let isH := match op with | .sh => true | _ => false
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 0#1 ∧
      d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧ d.dbus_en = 1#1 ∧ d.mem_cmd = 1#1 ∧ d.mdu_op = 0#1 ∧
      d.mem_word = BitVec.ofBool isW ∧ d.mem_half = BitVec.ofBool isH ∧
      d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
      d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧ d.op_b_source = 1#1 ∧
      d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 1#1 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = 3#4 ∧ d.immdec_en = 9#4 := by
    have hW : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 1 = isW := by cases op <;> simp [hF3, isW]
    have hH : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 0 = isH := by cases op <;> simp [hF3, isH]
    simp only [rv32iDecodeInsn, insn, hOp5] at hD ⊢
    rw [hW, hH] at hD; apply hD
  obtain ⟨hBody1, hRdy31, hAdr34, hRegs34, hIb34, hOIb34, hId34, _, hJmp34, hCnt34, hCR34,
          _, hRr34, hDec34, hCy4_34, hCyOff34⟩ :=
    serv_lockstep_stage1 hc hrf hConn hEnv hf hAck hD'.1
  have hRs1 := serv_stage1_read_rs1 hc hrf hConn hEnv hf hAck
    (fun k hk => (hBody1 k hk).2.2.1) (fun j hj => (hRdy31 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hRs2 := serv_stage1_read_rs2 hc hrf hConn hEnv hf hAck
    (fun k hk => (hBody1 k hk).2.2.1) (fun j hj => (hRdy31 j hj).1)
    (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
  have hImm := (serv_immdec_rv32i_spec_idle1 hc.immdec_v insn 3#4 9#4 T
    (by rw [hc.wiring.imm_i_wb_en T, hAck]) (by rw [hc.wiring.imm_i_wb_rdt T])
    (by rw [hc.wiring.imm_i_wb_en (T + 1), ps.iack1]) (by rw [hc.wiring.imm_i_cnt_en (T + 1), ps.cnt_en1])
    (fun k hk => by rw [hc.wiring.imm_i_wb_en, (hBody1 k hk).2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_cnt_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.imm_i_csr_imm]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.csr_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_ctrl]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.immdec_ctrl (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_en]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2] using congrArg ServDecoded.immdec_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.imm_i_cnt_done]; apply (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)).2.1 ⟨rfl, rfl⟩
  have hBuf1 := serv_bufreg_stage1_addr hc.bufreg_v
    (readReg arch.regs (insn.extractLsb' 15 5)) (immS insn) true true false t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (hBody1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.buf_i_imm]; apply hImm k hk)
  have hLsbFrom2 := serv_bufreg_stage1_lsb_from2 hc.bufreg_v
    (readReg arch.regs (insn.extractLsb' 15 5)) (immS insn) true true false t₀ ps.buf_cr2
    (fun k hk => by rw [hc.wiring.buf_i_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_init, (hBody1 k hk).2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt0, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_cnt1, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.buf_i_rs1_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_rs1_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_imm_en]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_imm_en (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_clr_lsb]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.bufreg_clr_lsb (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.buf_i_rs1]; apply hRs1 k hk)
    (fun k hk => by rw [hc.wiring.buf_i_imm]; apply hImm k hk)
  have hB2Store := serv_bufreg2_store_spec_stage1 hc.bufreg2_v t₀ (effAddr.extractLsb' 0 2)
    (readReg arch.regs (insn.extractLsb' 20 5))
    (fun k hk => by rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.b2_i_load, (hBody1 k hk).2.2.2.1])
    (fun k hk => by rw [hc.wiring.b2_i_en, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.b2_i_op_b_sel]; simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.op_b_source (hBody1 k hk).2.2.2.2.2.1)
    (fun k hk8 hk32 => by rw [hc.wiring.b2_i_lsb]; simpa [t₀, effAddr] using hLsbFrom2 k (by omega) (by omega))
    (fun k hk => by rw [hc.wiring.b2_i_bytecnt, (hBody1 k hk).2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.b2_i_rs2]; apply hRs2 k hk)
  have hTake0 : serv_state_m.netSig c.state "take_branch" 1 (t₀ + 31) = 0#1 := by
    rw [stEqs.take_branch_eq, hc.wiring.st_i_branch_op]
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
    rw [hBr, BitVec.zero_and]
  have hWreq0 : c.o_rf_wreq (t₀ + 31) = 0#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, hc.wiring.st_i_shift_op, hc.wiring.st_i_dbus_ack,
        hc.wiring.st_i_branch_op, hc.wiring.st_i_rd_alu_en]
    have hSh : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (hBody1 31 (by omega)).2.2.2.2.2.1
    have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.1] using congrArg ServDecoded.branch_op (hBody1 31 (by omega)).2.2.2.2.2.1
    have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₀ + 31) = 0#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (hBody1 31 (by omega)).2.2.2.2.2.1
    rw [hSh, (hBody1 31 (by omega)).2.2.2.1, hBr, hRa]
    simp [BitVec.zero_and, bv1_or_zero']
  have hCR0 : serv_state_m.netSig c.state "cnt_r" 4 (T + 34) = 0#4 := by
    rw [show T + 34 = t₀ + 32 by omega, hCR34, hWreq0]; rfl
  have hDbusCyc : c.o_dbus_cyc (T + 34) = 1#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq, stEqs.o_cnt_en_eq, hCR0, hId34, hc.wiring.st_i_dbus_en,
        hc.wiring.st_i_mem_mis, memIfEqs.o_misalign_eq]
    have hDbEn : serv_decode_m.portSig c.decode "o_dbus_en" 1 (T + 34) = 1#1 := by
      simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.1] using congrArg ServDecoded.dbus_en hDec34
    rw [hDbEn]; decide
  have hLsb34 : serv_bufreg_m.portSig c.bufreg "o_lsb" 2 (T + 34) = effAddr.extractLsb' 0 2 := by
    simpa [t₀, effAddr] using hBuf1.2.1
  have hDAdr34 : c.o_dbus_adr (T + 34) = wordAlign effAddr := by
    simp only [ServTopHierState.o_dbus_adr, wordAlign]; simpa [t₀, effAddr] using hBuf1.2.2
  have hWord34 : serv_decode_m.portSig c.decode "o_mem_word" 1 (T + 34) = BitVec.ofBool isW := by
    have h := congrArg ServDecoded.mem_word hDec34
    rw [hD'.2.2.2.2.2.2.2.1] at h; simpa [servDecodeOutputs, t₀] using h
  have hHalf34 : serv_decode_m.portSig c.decode "o_mem_half" 1 (T + 34) = BitVec.ofBool isH := by
    have h := congrArg ServDecoded.mem_half hDec34
    rw [hD'.2.2.2.2.2.2.2.2.1] at h; simpa [servDecodeOutputs, t₀] using h
  have hAln34 := hEnv.aligned_dbus (T + 34) (by omega) hDbusCyc
  have hAlnStore : (op = .sw → effAddr.extractLsb' 0 2 = 0#2) ∧
                   (op = .sh → (effAddr.extractLsb' 0 2).getLsbD 0 = false) :=
    ⟨fun hw => by rw [← hLsb34]; apply hAln34.1; rw [hWord34]; simp [isW, hw],
     fun hh => by rw [← hLsb34]; apply hAln34.2; rw [hHalf34]; simp [isH, hh]⟩
  have hSel34 : c.o_dbus_sel (T + 34) = fmt.2 := by
    have hFmt2 : fmt.2 = (storeFormat op effAddr 0#32).2 := by cases op <;> rfl
    simp only [ServTopHierState.o_dbus_sel]
    rw [hFmt2, storeSel_eq_rvByteSel op effAddr]
    have hW34' : serv_mem_if_m.portSig c.memIf "i_word" 1 (T + 34) = BitVec.ofBool isW := by
      rw [hc.wiring.mem_i_word, hWord34]
    have hH34' : serv_mem_if_m.portSig c.memIf "i_half" 1 (T + 34) = BitVec.ofBool isH := by
      rw [hc.wiring.mem_i_half, hHalf34]
    have hL34' : serv_mem_if_m.portSig c.memIf "i_lsb" 2 (T + 34) = effAddr.extractLsb' 0 2 := by
      rw [hc.wiring.mem_i_lsb, hLsb34]
    have hSpec := serv_mem_if_wb_sel_spec hc.memIf_v (T + 34) isW isH (effAddr.extractLsb' 0 2)
      hW34' hH34' hL34'
      ⟨fun hw => by rw [← hLsb34]; apply hAln34.1; rw [hWord34, hw]; rfl,
       fun hh => by rw [← hLsb34]; apply hAln34.2; rw [hHalf34, hh]; rfl⟩
    apply hSpec
  have hDat34 : maskBytes (c.o_dbus_dat (T + 34)) (c.o_dbus_sel (T + 34)) = fmt.1 := by
    rw [hSel34]
    apply maskBytes_store_eq op effAddr (readReg arch.regs (insn.extractLsb' 20 5))
      (c.o_dbus_dat (T + 34)) hAlnStore
      (fun j hj => by simpa [t₀] using hB2Store j hj)
  have hWe34 : c.o_dbus_we (T + 34) = 1#1 := by
    simp only [ServTopHierState.o_dbus_we]
    simpa [servDecodeOutputs, insn, t₀, hD'.2.2.2.2.2.1] using congrArg ServDecoded.mem_cmd hDec34
  have hWait34 : AtDbusWait c rf T (T + 34) arch effAddr :=
    ⟨Nat.le_refl _, hAck,
     fun u hlo hhi => by
       by_cases hu1 : u = T + 1
       · subst hu1; apply ps.iack1
       · simpa [t₀, show T + 2 + (u - (T + 2)) = u by omega] using (hBody1 (u - (T + 2)) (by omega)).2.2.1,
     hf.pc_even, hf.x0_zero, hAdr34, hRegs34, hIb34, hId34, by rw [hJmp34, hTake0],
     hCR0, hCnt34, hRr34, hCy4_34, hCyOff34, hDec34,
     hD'.2.2.2.2.1, hD'.2.2.2.1, hD'.2.2.1, hLsb34, hDAdr34, hDbusCyc, hOIb34⟩
  refine ⟨?_, hWait34, hDAdr34, hDat34, hSel34, hWe34⟩
  intro u hlo hhi
  by_cases hu1 : u = T + 1
  · subst hu1; refine ⟨ps.ibus_cyc1, ps.dbus_cyc1⟩
  · have hb := hBody1 (u - t₀) (by omega)
    rw [show t₀ + (u - t₀) = u by omega] at hb; refine ⟨hb.1, hb.2.1⟩

/-- **Wishbone `dbus` Wait-Cycle Step (`serv_dbus_wait_step`):**
    While `i_dbus_ack t = 0#1`, `AtDbusWait c rf T t arch effAddr` advances to `t + 1` with ALL
    5 Wishbone data-bus wires (`cyc`, `adr`, `dat`, `sel`, `we`) held completely unchanged. -/
theorem serv_dbus_wait_step {c : ServTopHierState} {rf : ServRFModelState} {T t : Nat}
    {arch : RV32IState} {effAddr : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hw : AtDbusWait c rf T t arch effAddr)
    (hNoDack : c.i_dbus_ack t = 0#1) :
    AtDbusWait c rf T (t + 1) arch effAddr ∧
    c.o_dbus_cyc (t + 1) = 1#1 ∧
    c.o_dbus_adr (t + 1) = c.o_dbus_adr t ∧
    c.o_dbus_dat (t + 1) = c.o_dbus_dat t ∧
    c.o_dbus_sel (t + 1) = c.o_dbus_sel t ∧
    c.o_dbus_we  (t + 1) = c.o_dbus_we  t := by
  have htge := hw.t_ge
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have b2Eqs := serv_bufreg2_equations hc.bufreg2_v
  have memIfEqs := serv_mem_if_equations hc.memIf_v
  have hrNext := hrf.2.2.2.1
  have hRst : c.i_rst t = 0#1 := hEnv.rst_after t (by omega)
  have hIA : c.i_ibus_ack t = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.ibus_ack_cyc t (by omega) h1; rw [hw.ibus_cyc_o] at hc1; cases hc1
  have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 := by
    rw [stEqs.o_cnt_en_eq, hw.cnt_r]; rfl
  have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 t = 0#1 := by
    rw [stEqs.o_cnt_done_eq, hw.cnt_r]; simp [bv1_and_zero']
  have hInit : serv_state_m.portSig c.state "o_init" 1 t = 0#1 := by
    rw [stEqs.o_init_eq, hw.init_done, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
  have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 t = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq, hCntEn, BitVec.zero_and]
  have hSh0 : serv_decode_m.portSig c.decode "o_shift_op" 1 t = 0#1 := by
    simpa [servDecodeOutputs, hw.shift_op0] using congrArg ServDecoded.shift_op hw.dec_eq
  have hBr0 : serv_decode_m.portSig c.decode "o_branch_op" 1 t = 0#1 := by
    simpa [servDecodeOutputs, hw.branch_op0] using congrArg ServDecoded.branch_op hw.dec_eq
  have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 t = 0#1 := by
    rw [stEqs.o_bufreg_en_eq, hCntEn, hc.wiring.st_i_shift_op, hSh0]
    simp [BitVec.zero_and, bv1_or_zero']
  have hWreq : c.o_rf_wreq t = 0#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, stEqs.last_init_eq, hDone, BitVec.zero_and, hc.wiring.st_i_shift_op, hSh0,
        hc.wiring.st_i_dbus_ack, hNoDack, hc.wiring.st_i_branch_op, hBr0]
    simp [BitVec.zero_and, bv1_and_zero', bv1_or_zero']
  have hRdy : c.i_rf_ready t = 0#1 := by
    rw [← hConn.o_ready_eq]; simp only [ServRFModelState.o_ready]
    rw [hw.rreq_r, hConn.i_wreq_eq, hWreq]; rfl
  have hNoIack' : ∀ u, T < u → u < t + 1 → c.i_ibus_ack u = 0#1 := by
    intro u hlo hhi
    by_cases hu : u = t
    · subst hu; apply hIA
    · apply hw.no_iack u hlo (by omega)
  have hIb' : serv_state_m.netSig c.state "ibus_cyc" 1 (t + 1) = 0#1 := by
    rw [stEqs.ibus_cyc_nxt, hc.wiring.st_i_ibus_ack, hIA, hDone, hc.wiring.st_i_rst, hRst]
    simpa using hw.ibus_cyc
  have hId' : serv_state_m.netSig c.state "init_done" 1 (t + 1) = 1#1 := by
    rw [stEqs.init_done_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.init_done
  have hJmp' : serv_state_m.portSig c.state "o_ctrl_jump" 1 (t + 1) = 0#1 := by
    rw [stEqs.o_ctrl_jump_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.ctrl_jump
  have hCR' : serv_state_m.netSig c.state "cnt_r" 4 (t + 1) = 0#4 := by
    rw [stEqs.cnt_r_nxt, hc.wiring.st_i_rst, hRst, hw.cnt_r, hDone, hc.wiring.st_i_rf_ready, hRdy]; decide
  have hC' : serv_state_m.netSig c.state "o_cnt" 3 (t + 1) = 0#3 := by
    rw [stEqs.o_cnt_nxt, hc.wiring.st_i_rst, hRst, hw.o_cnt, hw.cnt_r]; decide
  have hRr' : rf.rreqR (t + 1) = 0#1 := by
    rw [hrNext, hConn.i_rst_eq, hRst, hConn.i_rreq_eq]; simp only [ServTopHierState.o_rf_rreq]
    rw [stEqs.o_rf_rreq_eq, hc.wiring.st_i_ibus_ack, hIA]; rfl
  have hAdr' : c.o_ibus_adr (t + 1) = arch.pc := by
    simp only [ServTopHierState.o_ibus_adr]
    rw [ctrlEqs.o_ibus_adr_nxt, hc.wiring.ctrl_i_rst, hRst, hc.wiring.ctrl_i_pc_en, hPcEn]
    simpa using hw.ibus_adr
  have hRegs' : rfRegsFin rf (t + 1) = arch.regs := by
    have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) t 1
      (fun k hk => by
        have hk0 : k = 0 := by omega
        subst hk0; rw [Nat.add_zero, hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
        rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hCntEn, BitVec.zero_and])
      (fun k _ => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
    rw [← hw.regs_eq]; funext i; simp only [rfRegsFin, hPres]
  have hCy4' : serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 (t + 1) = 0#1 := by
    rw [ctrlEqs.cy4_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and]
  have hCyOff' : serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 (t + 1) = 0#1 := by
    rw [ctrlEqs.cyoff_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and]
  have hDec' : servDecodeOutputs c.decode (t + 1) = rv32iDecodeInsn (c.i_ibus_rdt T) := by
    let n := (t + 1) - (T + 1)
    have hd := serv_decode_rv32i_spec hc.decode_v (c.i_ibus_rdt T) T n
      (by rw [hc.wiring.dec_i_wb_en T, hw.ack_T]) (by rw [hc.wiring.dec_i_wb_rdt T])
      (fun k hk => by rw [hc.wiring.dec_i_wb_en]; apply hNoIack' (T + 1 + k) (by omega) (by omega))
      n (Nat.le_refl _)
    rw [show T + 1 + n = t + 1 by omega] at hd; apply hd
  have hBufData' := serv_bufreg_hold_data hc t hBufEn hInit
  have hLsb' : serv_bufreg_m.portSig c.bufreg "o_lsb" 2 (t + 1) = effAddr.extractLsb' 0 2 := by
    rw [bufEqs.o_lsb_eq, hBufData', ← bufEqs.o_lsb_eq, hw.buf_lsb]
  have hDAdr' : c.o_dbus_adr (t + 1) = wordAlign effAddr := by
    simp only [ServTopHierState.o_dbus_adr]
    rw [bufEqs.o_dbus_adr_eq, hBufData', ← bufEqs.o_dbus_adr_eq]; apply hw.dbus_adr
  have hDbusCyc' : c.o_dbus_cyc (t + 1) = 1#1 := by
    simp only [ServTopHierState.o_dbus_cyc]
    rw [stEqs.o_dbus_cyc_eq, stEqs.o_cnt_en_eq, hCR', hId', hc.wiring.st_i_dbus_en,
        hc.wiring.st_i_mem_mis, memIfEqs.o_misalign_eq]
    have hDbEn' : serv_decode_m.portSig c.decode "o_dbus_en" 1 (t + 1) = 1#1 := by
      simpa [servDecodeOutputs, hw.dbus_en] using congrArg ServDecoded.dbus_en hDec'
    rw [hDbEn']; decide
  have hIbusO' : c.o_ibus_cyc (t + 1) = 0#1 := by
    simp only [ServTopHierState.o_ibus_cyc]; rw [stEqs.o_ibus_cyc_eq, hIb', BitVec.zero_and]
  have hDDat' : c.o_dbus_dat (t + 1) = c.o_dbus_dat t := by
    have hShEn0 : serv_bufreg2_m.netSig c.bufreg2 "shift_en" 1 t = 0#1 := by
      rw [b2Eqs.shift_en_eq, hc.wiring.b2_i_shift_op, hSh0, hc.wiring.b2_i_en, hCntEn]
      simp [BitVec.zero_and]
    have hB2Cnt0 : serv_bufreg2_m.netSig c.bufreg2 "cnt_en" 1 t = 0#1 := by
      rw [b2Eqs.cnt_en_eq, hc.wiring.b2_i_shift_op, hSh0, BitVec.zero_and]
    have hDhiEq : serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 (t + 1) =
        serv_bufreg2_m.netSig c.bufreg2 "dhi" 8 t := by
      rw [b2Eqs.dhi_nxt, hShEn0, hB2Cnt0, hc.wiring.b2_i_load, hNoDack]
      simp [bv1_or_zero']
    have hDloEq : serv_bufreg2_m.netSig c.bufreg2 "dlo" 24 (t + 1) =
        serv_bufreg2_m.netSig c.bufreg2 "dlo" 24 t := by
      rw [b2Eqs.dlo_nxt, hShEn0, hc.wiring.b2_i_load, hNoDack]
      simp [bv1_or_zero']
    simp only [ServTopHierState.o_dbus_dat]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    by_cases h24 : i < 24
    · have h := congrArg (fun v => v.getLsbD i) hDloEq
      rw [← b2Eqs.o_dat_dlo_eq (t + 1), ← b2Eqs.o_dat_dlo_eq t] at h
      simpa [BitVec.getLsbD_extractLsb', h24] using h
    · have h := congrArg (fun v => v.getLsbD (i - 24)) hDhiEq
      rw [← b2Eqs.o_dat_dhi_eq (t + 1), ← b2Eqs.o_dat_dhi_eq t] at h
      simpa [BitVec.getLsbD_extractLsb', show i - 24 < 8 by omega, show 24 + (i - 24) = i by omega] using h
  have hWe' : c.o_dbus_we (t + 1) = c.o_dbus_we t := by
    simp only [ServTopHierState.o_dbus_we]
    have h1 := congrArg ServDecoded.mem_cmd hDec'
    have h2 := congrArg ServDecoded.mem_cmd hw.dec_eq
    simpa [servDecodeOutputs] using h1.trans h2.symm
  have hSel' : c.o_dbus_sel (t + 1) = c.o_dbus_sel t := by
    simp only [ServTopHierState.o_dbus_sel]
    have hWordEq : serv_mem_if_m.portSig c.memIf "i_word" 1 (t + 1) =
        serv_mem_if_m.portSig c.memIf "i_word" 1 t := by
      rw [hc.wiring.mem_i_word, hc.wiring.mem_i_word]
      have h1 := congrArg ServDecoded.mem_word hDec'
      have h2 := congrArg ServDecoded.mem_word hw.dec_eq
      simpa [servDecodeOutputs] using h1.trans h2.symm
    have hHalfEq : serv_mem_if_m.portSig c.memIf "i_half" 1 (t + 1) =
        serv_mem_if_m.portSig c.memIf "i_half" 1 t := by
      rw [hc.wiring.mem_i_half, hc.wiring.mem_i_half]
      have h1 := congrArg ServDecoded.mem_half hDec'
      have h2 := congrArg ServDecoded.mem_half hw.dec_eq
      simpa [servDecodeOutputs] using h1.trans h2.symm
    have hLsbEq : serv_mem_if_m.portSig c.memIf "i_lsb" 2 (t + 1) =
        serv_mem_if_m.portSig c.memIf "i_lsb" 2 t := by
      rw [hc.wiring.mem_i_lsb, hc.wiring.mem_i_lsb, hLsb', hw.buf_lsb]
    have hofBoolInj : ∀ a b : Bool, BitVec.ofBool a = BitVec.ofBool b → a = b := by
      intro a b; cases a <;> cases b <;> decide
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    apply hofBoolInj
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · rw [memIfEqs.o_wb_sel_0 (t + 1), memIfEqs.o_wb_sel_0 t, hLsbEq]
    · rw [memIfEqs.o_wb_sel_1 (t + 1), memIfEqs.o_wb_sel_1 t, hLsbEq, hWordEq, hHalfEq]
    · rw [memIfEqs.o_wb_sel_2 (t + 1), memIfEqs.o_wb_sel_2 t, hLsbEq, hWordEq]
    · rw [memIfEqs.o_wb_sel_3 (t + 1), memIfEqs.o_wb_sel_3 t, hLsbEq, hWordEq, hHalfEq]
  refine ⟨⟨by omega, hw.ack_T, hNoIack', hw.pc_even, hw.x0_zero, hAdr', hRegs',
           hIb', hId', hJmp', hCR', hC', hRr', hCy4', hCyOff', hDec',
           hw.dbus_en, hw.shift_op0, hw.branch_op0, hLsb', hDAdr', hDbusCyc', hIbusO'⟩,
          hDbusCyc', by rw [hDAdr', hw.dbus_adr], hDDat', hSel', hWe'⟩

/-- Shared step from a Wishbone `i_dbus_ack t = 1#1` cycle `t` (`AtDbusWait`) into Stage-2
    entry at cycle `t₁ = t + 1`. -/
private theorem serv_dbus_ack_enter_stage2 {c : ServTopHierState} {rf : ServRFModelState} {T t : Nat}
    {arch : RV32IState} {effAddr : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hw : AtDbusWait c rf T t arch effAddr)
    (hDack : c.i_dbus_ack t = 1#1) :
    let t₁ := t + 1
    (∀ u, T < u → u < t₁ → c.i_ibus_ack u = 0#1) ∧
    serv_state_m.netSig c.state "ibus_cyc" 1 t₁ = 0#1 ∧
    serv_state_m.netSig c.state "init_done" 1 t₁ = 1#1 ∧
    serv_state_m.portSig c.state "o_ctrl_jump" 1 t₁ = 0#1 ∧
    serv_state_m.netSig c.state "cnt_r" 4 t₁ = 1#4 ∧
    serv_state_m.netSig c.state "o_cnt" 3 t₁ = 0#3 ∧
    rf.rreqR t₁ = 0#1 ∧
    rf.o_ready (t₁ - 1) = 1#1 ∧
    c.o_ibus_adr t₁ = arch.pc ∧
    rfRegsFin rf t₁ = arch.regs ∧
    serv_ctrl_m.netSig c.ctrl "pc_plus_4_cy_r" 1 t₁ = 0#1 ∧
    serv_ctrl_m.netSig c.ctrl "pc_plus_offset_cy_r" 1 t₁ = 0#1 ∧
    serv_bufreg_m.portSig c.bufreg "o_lsb" 2 t₁ = effAddr.extractLsb' 0 2 ∧
    serv_bufreg2_m.portSig c.bufreg2 "o_dat" 32 t₁ = c.i_dbus_rdt t := by
  intro t₁
  have htge := hw.t_ge
  have stEqs := serv_state_equations hc.state_v
  have ctrlEqs := serv_ctrl_equations hc.ctrl_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have hrNext := hrf.2.2.2.1
  have hRst : c.i_rst t = 0#1 := hEnv.rst_after t (by omega)
  have hIA : c.i_ibus_ack t = 0#1 := by
    apply bv1_eq_zero_of_ne_one; intro h1
    have hc1 := hEnv.ibus_ack_cyc t (by omega) h1; rw [hw.ibus_cyc_o] at hc1; cases hc1
  have hCntEn : serv_state_m.portSig c.state "o_cnt_en" 1 t = 0#1 := by
    rw [stEqs.o_cnt_en_eq, hw.cnt_r]; rfl
  have hDone : serv_state_m.portSig c.state "o_cnt_done" 1 t = 0#1 := by
    rw [stEqs.o_cnt_done_eq, hw.cnt_r]; simp [bv1_and_zero']
  have hInit : serv_state_m.portSig c.state "o_init" 1 t = 0#1 := by
    rw [stEqs.o_init_eq, hw.init_done, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero']
  have hPcEn : serv_state_m.portSig c.state "o_ctrl_pc_en" 1 t = 0#1 := by
    rw [stEqs.o_ctrl_pc_en_eq, hCntEn, BitVec.zero_and]
  have hSh0 : serv_decode_m.portSig c.decode "o_shift_op" 1 t = 0#1 := by
    simpa [servDecodeOutputs, hw.shift_op0] using congrArg ServDecoded.shift_op hw.dec_eq
  have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 t = 0#1 := by
    rw [stEqs.o_bufreg_en_eq, hCntEn, hc.wiring.st_i_shift_op, hSh0]
    simp [BitVec.zero_and, bv1_or_zero']
  have hWreq : c.o_rf_wreq t = 1#1 := by
    simp only [ServTopHierState.o_rf_wreq]
    rw [stEqs.o_rf_wreq_eq, hc.wiring.st_i_dbus_ack, hDack]; simp [bv1_or_one', bv1_one_or']
  have hRdyRf : rf.o_ready t = 1#1 := by
    simp only [ServRFModelState.o_ready]; rw [hw.rreq_r, hConn.i_wreq_eq, hWreq]; rfl
  have hRdyC : c.i_rf_ready t = 1#1 := by rw [← hConn.o_ready_eq, hRdyRf]
  have hBufData' := serv_bufreg_hold_data hc t hBufEn hInit
  have hLoadLatch := (serv_bufreg2_load_spec hc.bufreg2_v).1 t (by rw [hc.wiring.b2_i_load, hDack])
  refine ⟨fun u hlo hhi => by
            by_cases hu : u = t
            · subst hu; apply hIA
            · apply hw.no_iack u hlo (by omega),
          by rw [stEqs.ibus_cyc_nxt, hc.wiring.st_i_ibus_ack, hIA, hDone, hc.wiring.st_i_rst, hRst]; simpa using hw.ibus_cyc,
          by rw [stEqs.init_done_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.init_done,
          by rw [stEqs.o_ctrl_jump_nxt, hc.wiring.st_i_rst, hRst, hDone]; simpa using hw.ctrl_jump,
          by rw [stEqs.cnt_r_nxt, hc.wiring.st_i_rst, hRst, hw.cnt_r, hDone, hc.wiring.st_i_rf_ready, hRdyC]; decide,
          by rw [stEqs.o_cnt_nxt, hc.wiring.st_i_rst, hRst, hw.o_cnt, hw.cnt_r]; decide,
          by rw [hrNext, hConn.i_rst_eq, hRst, hConn.i_rreq_eq]; simp only [ServTopHierState.o_rf_rreq]
             rw [stEqs.o_rf_rreq_eq, hc.wiring.st_i_ibus_ack, hIA]; rfl,
          by simpa [t₁] using hRdyRf,
          by simp only [ServTopHierState.o_ibus_adr]
             rw [ctrlEqs.o_ibus_adr_nxt, hc.wiring.ctrl_i_rst, hRst, hc.wiring.ctrl_i_pc_en, hPcEn]
             simpa using hw.ibus_adr,
          by have hPres := servRFSpec_preserve_no_write (syncValid_servRFSpec.mpr hrf) t 1
               (fun k hk => by
                 have hk0 : k = 0 := by omega
                 subst hk0; rw [Nat.add_zero, hConn.i_wen0_eq]; simp only [ServTopHierState.o_wen0]
                 rw [rfIfEqs.o_wen0_eq, hc.wiring.rf_i_cnt_en, hCntEn, BitVec.zero_and])
               (fun k _ => by rw [hConn.i_wen1_eq]; simp only [ServTopHierState.o_wen1]; apply rfIfEqs.o_wen1_eq)
             rw [← hw.regs_eq]; funext i; simp only [rfRegsFin, t₁, hPres],
          by rw [ctrlEqs.cy4_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and],
          by rw [ctrlEqs.cyoff_r_nxt, hc.wiring.ctrl_i_pc_en, hPcEn, BitVec.zero_and],
          by rw [bufEqs.o_lsb_eq, hBufData', ← bufEqs.o_lsb_eq, hw.buf_lsb],
          by rw [hLoadLatch, hc.wiring.b2_i_dat]⟩

/-- **Load Stage-2 Theorem (`serv_exec_load_stage2`):**
    Upon `i_dbus_ack t = 1#1` for any pure-RV32I load (`LB`/`LH`/`LW`/`LBU`/`LHU`), executes
    32-cycle Stage-2 byte/half/word extraction and sign/zero-extension into `rd`, returning to
    `AtFetch` at cycle `t + 33` with `pc := arch.pc + 4` and `regs := writeReg arch.regs rd (loadExtract op effAddr (c.i_dbus_rdt t))`. -/
theorem serv_exec_load_stage2 {c : ServTopHierState} {rf : ServRFModelState} {T t : Nat}
    {arch : RV32IState} {op : LoadOp} {rd rs1 : BitVec 5} {imm effAddr : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hw : AtDbusWait c rf T t arch effAddr)
    (hDack : c.i_dbus_ack t = 1#1)
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some (.load op rd rs1 imm)) :
    (∀ u, t < u → u < t + 33 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (t + 33)
      { pc   := arch.pc + 4#32
        regs := writeReg arch.regs rd (loadExtract op effAddr (c.i_dbus_rdt t)) } := by
  let insn := c.i_ibus_rdt T
  let t₁ := t + 1
  have htge := hw.t_ge
  obtain ⟨hOp5, hRd, hRs1Eq, hImmEq, hF3⟩ := decodeRV32I_load_fields hDec
  subst hRd; subst hRs1Eq; subst hImmEq
  have stEqs := serv_state_equations hc.state_v
  have bufEqs := serv_bufreg_equations hc.bufreg_v
  have rfIfEqs := serv_rf_if_equations hc.rfIf_v
  have hD := rv32iDecode_load (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  let isW := match op with | .lw => true | _ => false
  let isH := match op with | .lh | .lhu => true | _ => false
  let isS := match op with | .lb | .lh | .lw => true | _ => false
  have hD' : let d := rv32iDecodeInsn insn; d.two_stage_op = 1#1 ∧ d.rd_op = 1#1 ∧
      d.branch_op = 0#1 ∧ d.shift_op = 0#1 ∧ d.dbus_en = 1#1 ∧ d.mem_cmd = 0#1 ∧ d.mdu_op = 0#1 ∧
      d.mem_word = BitVec.ofBool isW ∧ d.mem_half = BitVec.ofBool isH ∧ d.mem_signed = BitVec.ofBool isS ∧
      d.bufreg_rs1_en = 1#1 ∧ d.bufreg_imm_en = 1#1 ∧ d.bufreg_clr_lsb = 0#1 ∧
      d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 ∧
      d.rd_alu_en = 0#1 ∧ d.rd_mem_en = 1#1 ∧ d.csr_imm_en = 0#1 ∧
      d.immdec_ctrl = 2#4 ∧ d.immdec_en = 12#4 := by
    have hW : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 1 = isW := by cases op <;> simp [hF3, isW]
    have hH : ((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 0 = isH := by cases op <;> simp [hF3, isH]
    have hS : (!(((c.i_ibus_rdt T).extractLsb' 12 3).getLsbD 2)) = isS := by cases op <;> simp [hF3, isS]
    simp only [rv32iDecodeInsn, insn, hOp5] at hD ⊢
    rw [hW, hH, hS] at hD; apply hD
  obtain ⟨hNoIack1, hIb1, hId1, hJmp1, hCR1, hC1, hRr1, hRdy1, hAdr1, hRegs1, hCy4_1, hCyOff1, hLsb1, hDat1⟩ :=
    serv_dbus_ack_enter_stage2 hc hrf hConn hEnv hw hDack
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hw.ack_T hNoIack1
    hIb1 hId1 hCR1 hC1 hRr1
  have hLsbStage2 : ∀ k < 32, serv_bufreg_m.portSig c.bufreg "o_lsb" 2 (t₁ + k) = effAddr.extractLsb' 0 2 := by
    intro k hk
    induction k with
    | zero => simpa using hLsb1
    | succ k ih =>
      have hBufEn : serv_state_m.portSig c.state "o_bufreg_en" 1 (t₁ + k) = 0#1 := by
        rw [stEqs.o_bufreg_en_eq, (ls2.1 k (by omega)).2.2.2.2.2.2.2.2.2.1,
            hc.wiring.st_i_branch_op, hc.wiring.st_i_shift_op]
        have hBr : serv_decode_m.portSig c.decode "o_branch_op" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.1] using congrArg ServDecoded.branch_op (ls2.1 k (by omega)).2.2.2.2.2.2.2.1
        have hSh : serv_decode_m.portSig c.decode "o_shift_op" 1 (t₁ + k) = 0#1 := by
          simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k (by omega)).2.2.2.2.2.2.2.1
        rw [hBr, hSh]; simp [BitVec.zero_and, bv1_and_zero', bv1_or_zero']
      have hHold := serv_bufreg_hold_data hc (t₁ + k) hBufEn (ls2.1 k (by omega)).2.2.2.2.2.2.2.2.2.1
      rw [show t₁ + (k + 1) = t₁ + k + 1 by omega, bufEqs.o_lsb_eq, hHold, ← bufEqs.o_lsb_eq]
      apply ih (by omega)
  have hAlnT := hEnv.aligned_dbus t (by omega) hw.dbus_cyc
  have hAlnW : op = .lw → effAddr.extractLsb' 0 2 = 0#2 := by
    intro hlw; rw [← hw.buf_lsb]; apply hAlnT.1
    have hWt : serv_decode_m.portSig c.decode "o_mem_word" 1 t = BitVec.ofBool isW := by
      simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.mem_word hw.dec_eq
    rw [hWt]; simp [isW, hlw]
  have hAlnH : (op = .lh ∨ op = .lhu) → (effAddr.extractLsb' 0 2).getLsbD 0 = false := by
    intro hlh; rw [← hw.buf_lsb]; apply hAlnT.2
    have hHt : serv_decode_m.portSig c.decode "o_mem_half" 1 t = BitVec.ofBool isH := by
      simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.mem_half hw.dec_eq
    rw [hHt]; rcases hlh with rfl | rfl <;> rfl
  have hB2Out := (serv_bufreg2_load_spec hc.bufreg2_v).2 t₁ (effAddr.extractLsb' 0 2)
    (fun k hk => by rw [hc.wiring.b2_i_shift_op]; simpa [servDecodeOutputs, insn, hD'.2.2.2.1] using congrArg ServDecoded.shift_op (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.b2_i_load, (ls2.1 k hk).2.2.2.1])
    (fun k hk => by rw [hc.wiring.b2_i_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.b2_i_lsb, hLsbStage2 k hk])
    (fun k hk => by rw [hc.wiring.b2_i_bytecnt, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
  have hWidthBound : (if isW then 32 else if isH then 16 else 8) ≤ 8 * (4 - (effAddr.extractLsb' 0 2).toNat) := by
    have hlt4 : (effAddr.extractLsb' 0 2).toNat < 4 := (effAddr.extractLsb' 0 2).isLt
    cases op with
    | lw => have h0 := hAlnW rfl; simp [isW, h0]
    | lh | lhu =>
      have hev := hAlnH (by simp)
      have hle2 : (effAddr.extractLsb' 0 2).toNat ≤ 2 := by
        have : ∀ x : BitVec 2, x.getLsbD 0 = false → x.toNat ≤ 2 := by decide
        apply this _ hev
      simp only [isW, isH, Bool.false_eq_true, ↓reduceIte]; omega
    | lb | lbu => simp only [isW, isH, Bool.false_eq_true, ↓reduceIte]; omega
  have hMemOut := serv_mem_if_load_spec hc.memIf_v t₁ isW isH isS (effAddr.extractLsb' 0 2) (c.i_dbus_rdt t)
    (fun k hk => by rw [hc.wiring.mem_i_mdu_op]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.1] using congrArg ServDecoded.mdu_op (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.mem_i_word]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.1] using congrArg ServDecoded.mem_word (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.mem_i_half]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.mem_half (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.mem_i_signed]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.mem_signed (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.mem_i_bytecnt, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.mem_i_b2_q, hB2Out k (by omega), hDat1])
  have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₁ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
    hCy4_1 hCyOff1
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
  have hRdAddr2 : ∀ k < 32, serv_immdec_m.portSig c.immdec "o_rd_addr" 5 (t₁ + k) = insn.extractLsb' 7 5 := by
    have hHold := serv_hold_rd_addr hc hw.ack_T (n := (t₁ - (T + 1)) + 32)
      (fun j hj => by
        by_cases hlt : T + 1 + j < t₁
        · apply hNoIack1 (T + 1 + j) (by omega) hlt
        · simpa [show t₁ + (T + 1 + j - t₁) = T + 1 + j by omega] using (ls2.1 (T + 1 + j - t₁) (by omega)).2.2.1)
      (by rw [hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; rfl)
    intro k hk; simpa [show T + 1 + ((t₁ - (T + 1)) + k) = t₁ + k by omega] using hHold ((t₁ - (T + 1)) + k) (by omega)
  have hPc1 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := hAdr1
  have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hw.ack_T hNoIack1
    hIb1 hId1 hCR1 hC1 hRr1 hRdy1 hRegs1 hw.x0_zero
    (arch.pc + 4#32) (loadExtract op effAddr (c.i_dbus_rdt t)) (pc_add4_even hw.pc_even)
    (by simp only [ServTopHierState.o_ibus_adr]; rw [hCtrl.1, hPc1])
    (Or.inr ⟨hD'.2.1, hRdAddr2, fun k hk => by
      simp only [ServTopHierState.o_wdata0]
      rw [rfIfEqs.o_wdata0_eq, hc.wiring.rf_i_ctrl_rd, hc.wiring.rf_i_rd_alu_en, hc.wiring.rf_i_rd_mem_en,
          hc.wiring.rf_i_mem_rd]
      have hRa : serv_decode_m.portSig c.decode "o_rd_alu_en" 1 (t₁ + k) = 0#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_alu_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      have hRm : serv_decode_m.portSig c.decode "o_rd_mem_en" 1 (t₁ + k) = 1#1 := by
        simpa [servDecodeOutputs, insn, hD'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] using congrArg ServDecoded.rd_mem_en (ls2.1 k hk).2.2.2.2.2.2.2.1
      rw [hRa, hRm, hCtrl.2 k hk, hMemOut k hk, loadExtract_eq_rvLoadExt op effAddr (c.i_dbus_rdt t) hAlnW]
      simp only [bv1_one_and', bv1_and_one', bv1_and_zero', bv1_zero_or', bv1_or_zero', isW, isH, isS]
      cases op <;> rfl⟩)
  refine ⟨fun u hlo hhi => by simpa [t₁, show t + 1 + (u - (t + 1)) = u by omega] using hFin.1 (u - (t + 1)) (by omega),
          by simpa [t₁, insn, hD'.2.1, show t + 1 + 32 = t + 33 by omega] using hFin.2⟩

/-- **Store Stage-2 Theorem (`serv_exec_store_stage2`):**
    Upon `i_dbus_ack t = 1#1` for any pure-RV32I store (`SB`/`SH`/`SW`), executes 32-cycle
    Stage-2 PC increment (`pc + 4`) with `rd_op = 0#1`, returning to `AtFetch` at cycle `t + 33`. -/
theorem serv_exec_store_stage2 {c : ServTopHierState} {rf : ServRFModelState} {T t : Nat}
    {arch : RV32IState} {op : StoreOp} {rs1 rs2 : BitVec 5} {imm effAddr : BitVec 32}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf)
    (hEnv : ServRV32IEnv c) (hw : AtDbusWait c rf T t arch effAddr)
    (hDack : c.i_dbus_ack t = 1#1)
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some (.store op rs1 rs2 imm)) :
    (∀ u, t < u → u < t + 33 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf (t + 33) { arch with pc := arch.pc + 4#32 } := by
  let insn := c.i_ibus_rdt T
  let t₁ := t + 1
  have htge := hw.t_ge
  obtain ⟨hOp5, _, _, _, _⟩ := decodeRV32I_store_fields hDec
  have hD := rv32iDecode_store (insn.extractLsb' 12 3) (BitVec.ofBool (insn.getLsbD 30))
    (BitVec.ofBool (insn.getLsbD 20)) (BitVec.ofBool (insn.getLsbD 21))
    (BitVec.ofBool (insn.getLsbD 22)) (BitVec.ofBool (insn.getLsbD 26))
  have hD' : let d := rv32iDecodeInsn insn; d.rd_op = 0#1 ∧ d.ctrl_jal_or_jalr = 0#1 ∧ d.ctrl_utype = 0#1 := by
    simp only [rv32iDecodeInsn, insn, hOp5] at hD ⊢
    refine ⟨hD.2.1, hD.2.2.2.2.2.2.2.2.2.2.2.2.1, hD.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨hNoIack1, hIb1, hId1, hJmp1, hCR1, hC1, hRr1, hRdy1, hAdr1, hRegs1, hCy4_1, hCyOff1, _, _⟩ :=
    serv_dbus_ack_enter_stage2 hc hrf hConn hEnv hw hDack
  have ls2 := serv_lockstep_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hw.ack_T hNoIack1
    hIb1 hId1 hCR1 hC1 hRr1
  have hCtrl := serv_ctrl_step_plus4 hc.ctrl_v t₁ ((rv32iDecodeInsn insn).ctrl_pc_rel.getLsbD 0)
    hCy4_1 hCyOff1
    (fun k hk => by rw [hc.wiring.ctrl_i_rst, hEnv.rst_after _ (by omega)])
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_en, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.1])
    (fun k _ => hc.wiring.ctrl_i_iscomp _)
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt0, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt2, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_cnt12_31, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jump, (ls2.1 k hk).2.2.2.2.2.2.2.2.2.2.2.1, hJmp1])
    (fun k hk => by rw [hc.wiring.ctrl_i_jal]; simpa [servDecodeOutputs, insn, hD'.2.1] using congrArg ServDecoded.ctrl_jal_or_jalr (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_utype]; simpa [servDecodeOutputs, insn, hD'.2.2] using congrArg ServDecoded.ctrl_utype (ls2.1 k hk).2.2.2.2.2.2.2.1)
    (fun k hk => by rw [hc.wiring.ctrl_i_pc_rel, ← bv1_eq_ofBool_getLsbD']; simpa [servDecodeOutputs, insn] using congrArg ServDecoded.ctrl_pc_rel (ls2.1 k hk).2.2.2.2.2.2.2.1)
  have hPc1 : serv_ctrl_m.portSig c.ctrl "o_ibus_adr" 32 t₁ = arch.pc := hAdr1
  have hFin := serv_finish_stage2 hc hrf hConn hEnv (by omega : T + 2 ≤ t₁) hw.ack_T hNoIack1
    hIb1 hId1 hCR1 hC1 hRr1 hRdy1 hRegs1 hw.x0_zero
    (arch.pc + 4#32) 0#32 (pc_add4_even hw.pc_even)
    (by simp only [ServTopHierState.o_ibus_adr]; rw [hCtrl.1, hPc1])
    (Or.inl hD'.1)
  refine ⟨fun u hlo hhi => by simpa [t₁, show t + 1 + (u - (t + 1)) = u by omega] using hFin.1 (u - (t + 1)) (by omega),
          by simpa [t₁, insn, hD'.1, show t + 1 + 32 = t + 33 by omega] using hFin.2⟩

end CoreExecution

/-! ## Part 4: End-to-End Wishbone Cursor Simulation & Generalized-Spec Refinement -/

section EndToEndRefinement

private abbrev mcMod : StringModule MulticycleState := multicycleRV32I defaultInitRegs

/-- Post-reset Wishbone wire view of `ServTopHierState` paired with any state sequence. -/
private def mkWbState {S : Type _} (c : ServTopHierState) (seq : Nat → S) :
    WishboneDownliftState S :=
  { stateSeq   := seq
    o_ibus_adr := shift1 c.o_ibus_adr
    o_ibus_cyc := shift1 c.o_ibus_cyc
    i_ibus_rdt := shift1 c.i_ibus_rdt
    i_ibus_ack := shift1 c.i_ibus_ack
    o_dbus_adr := shift1 c.o_dbus_adr
    o_dbus_dat := shift1 c.o_dbus_dat
    o_dbus_sel := shift1 c.o_dbus_sel
    o_dbus_we  := shift1 c.o_dbus_we
    o_dbus_cyc := shift1 c.o_dbus_cyc
    i_dbus_rdt := shift1 c.i_dbus_rdt
    i_dbus_ack := shift1 c.i_dbus_ack }

private def wbWires (c : ServTopHierState) : WishboneDownliftState Unit :=
  mkWbState c (fun _ => ())

private theorem wbWires_o_ibus_adr (c : ServTopHierState) (t : Nat) : (wbWires c).o_ibus_adr t = c.o_ibus_adr (t + 1) := rfl
private theorem wbWires_o_ibus_cyc (c : ServTopHierState) (t : Nat) : (wbWires c).o_ibus_cyc t = c.o_ibus_cyc (t + 1) := rfl
private theorem wbWires_i_ibus_rdt (c : ServTopHierState) (t : Nat) : (wbWires c).i_ibus_rdt t = c.i_ibus_rdt (t + 1) := rfl
private theorem wbWires_i_ibus_ack (c : ServTopHierState) (t : Nat) : (wbWires c).i_ibus_ack t = c.i_ibus_ack (t + 1) := rfl
private theorem wbWires_o_dbus_adr (c : ServTopHierState) (t : Nat) : (wbWires c).o_dbus_adr t = c.o_dbus_adr (t + 1) := rfl
private theorem wbWires_o_dbus_dat (c : ServTopHierState) (t : Nat) : (wbWires c).o_dbus_dat t = c.o_dbus_dat (t + 1) := rfl
private theorem wbWires_o_dbus_sel (c : ServTopHierState) (t : Nat) : (wbWires c).o_dbus_sel t = c.o_dbus_sel (t + 1) := rfl
private theorem wbWires_o_dbus_we  (c : ServTopHierState) (t : Nat) : (wbWires c).o_dbus_we  t = c.o_dbus_we  (t + 1) := rfl
private theorem wbWires_o_dbus_cyc (c : ServTopHierState) (t : Nat) : (wbWires c).o_dbus_cyc t = c.o_dbus_cyc (t + 1) := rfl
private theorem wbWires_i_dbus_rdt (c : ServTopHierState) (t : Nat) : (wbWires c).i_dbus_rdt t = c.i_dbus_rdt (t + 1) := rfl
private theorem wbWires_i_dbus_ack (c : ServTopHierState) (t : Nat) : (wbWires c).i_dbus_ack t = c.i_dbus_ack (t + 1) := rfl

private theorem wishboneHold_wbWires (c : ServTopHierState) (t : Nat)
    (hIb : c.o_ibus_cyc (t + 1) = 1#1 → c.i_ibus_ack (t + 1) ≠ 1#1 →
           c.o_ibus_cyc (t + 2) = 1#1 ∧ c.o_ibus_adr (t + 2) = c.o_ibus_adr (t + 1))
    (hDb : c.o_dbus_cyc (t + 1) = 1#1 → c.i_dbus_ack (t + 1) ≠ 1#1 →
           c.o_dbus_cyc (t + 2) = 1#1 ∧ c.o_dbus_adr (t + 2) = c.o_dbus_adr (t + 1) ∧
           c.o_dbus_dat (t + 2) = c.o_dbus_dat (t + 1) ∧ c.o_dbus_sel (t + 2) = c.o_dbus_sel (t + 1) ∧
           c.o_dbus_we (t + 2) = c.o_dbus_we (t + 1)) :
    WishboneHold (wbWires c) t :=
  ⟨hIb, hDb⟩

private theorem ibusPendingPrev_mkWb {S : Type _} (c : ServTopHierState) (seq : Nat → S) (t : Nat) :
    ibusPendingPrev (mkWbState c seq) t = ibusPendingPrev (wbWires c) t := by
  cases t <;> rfl

private theorem dbusPendingPrev_mkWb {S : Type _} (c : ServTopHierState) (seq : Nat → S) (t : Nat) :
    dbusPendingPrev (mkWbState c seq) t = dbusPendingPrev (wbWires c) t := by
  cases t <;> rfl

/-- Compact representation of a decoded load or store instruction for the Wishbone cursor. -/
private inductive MemOpKind where
  | load  (op : LoadOp) (rd rs1 : BitVec 5) (imm : BitVec 32)
  | store (op : StoreOp) (rs1 rs2 : BitVec 5) (imm : BitVec 32)

private def MemOpKind.toInsn : MemOpKind → RV32IInsn
  | .load op rd rs1 imm   => .load op rd rs1 imm
  | .store op rs1 rs2 imm => .store op rs1 rs2 imm

private def MemOpKind.effAddr (arch : RV32IState) : MemOpKind → BitVec 32
  | .load _ _ rs1 imm   => readReg arch.regs rs1 + imm
  | .store _ rs1 _ imm  => readReg arch.regs rs1 + imm

private def MemOpKind.waitPhase (arch : RV32IState) : MemOpKind → MulticyclePhase
  | .load op rd rs1 imm => .waitLoad rd op (readReg arch.regs rs1 + imm)
  | .store _ _ _ _      => .waitStore

/-- Wire-level data-bus request matching `multicycleDbusReq` at hardware cycle `t`. -/
private def DbusReqMatches (c : ServTopHierState) (t : Nat) (arch : RV32IState) : MemOpKind → Prop
  | .load op _ rs1 imm =>
    let effAddr := readReg arch.regs rs1 + imm
    c.o_dbus_adr t = wordAlign effAddr ∧
    c.o_dbus_sel t = loadSel op effAddr ∧
    c.o_dbus_we  t = 0#1
  | .store op rs1 rs2 imm =>
    let effAddr := readReg arch.regs rs1 + imm
    let fmt := storeFormat op effAddr (readReg arch.regs rs2)
    c.o_dbus_adr t = wordAlign effAddr ∧
    maskBytes (c.o_dbus_dat t) (c.o_dbus_sel t) = fmt.1 ∧
    c.o_dbus_sel t = fmt.2 ∧
    c.o_dbus_we  t = 1#1

/-- 4-constructor simulation cursor aligning post-reset Wishbone cycle `t` (hardware cycle `t + 1`)
    with the phase of `multicycleRV32I defaultInitRegs`. -/
private inductive ExecCursor where
  | atFetch        (arch : RV32IState) (ibusStarted : Bool)
  | inQuietToFetch (target : Nat) (arch' : RV32IState)
  | inMemStage1    (T : Nat) (arch : RV32IState) (kind : MemOpKind)
  | inDbusWait     (T : Nat) (arch : RV32IState) (kind : MemOpKind) (dbusStarted : Bool)

private def ExecCursor.mcState (c : ServTopHierState) : ExecCursor → MulticycleState
  | .atFetch arch false          => { arch, phase := .fetch }
  | .atFetch arch true           => { arch, phase := .waitInsn }
  | .inQuietToFetch _ arch'      => { arch := arch', phase := .fetch }
  | .inMemStage1 T arch _        => { arch, phase := .exec (c.i_ibus_rdt T) }
  | .inDbusWait T arch _ false   => { arch, phase := .exec (c.i_ibus_rdt T) }
  | .inDbusWait _ arch kind true => { arch, phase := kind.waitPhase arch }

/-- Invariant linking `ExecCursor` at Wishbone cycle `t` to `(c, rf)` at hardware cycle `t + 1`. -/
private def CursorInv (c : ServTopHierState) (rf : ServRFModelState) (t : Nat) : ExecCursor → Prop
  | .atFetch arch ibusStarted =>
    AtFetch c rf (t + 1) arch ∧
    ibusPendingPrev (wbWires c) t = ibusStarted ∧
    dbusPendingPrev (wbWires c) t = false
  | .inQuietToFetch target arch' =>
    t + 1 < target ∧
    (∀ u, t + 1 ≤ u → u < target → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    AtFetch c rf target arch' ∧
    ibusPendingPrev (wbWires c) t = false ∧
    dbusPendingPrev (wbWires c) t = false
  | .inMemStage1 T arch kind =>
    t + 1 < T + 34 ∧
    (∀ u, t + 1 ≤ u → u < T + 34 → c.o_ibus_cyc u = 0#1 ∧ c.o_dbus_cyc u = 0#1) ∧
    decodeRV32I (c.i_ibus_rdt T) = some kind.toInsn ∧
    AtDbusWait c rf T (T + 34) arch (kind.effAddr arch) ∧
    DbusReqMatches c (T + 34) arch kind ∧
    ibusPendingPrev (wbWires c) t = false ∧
    dbusPendingPrev (wbWires c) t = false
  | .inDbusWait T arch kind dbusStarted =>
    decodeRV32I (c.i_ibus_rdt T) = some kind.toInsn ∧
    AtDbusWait c rf T (t + 1) arch (kind.effAddr arch) ∧
    (dbusStarted = false → DbusReqMatches c (t + 1) arch kind) ∧
    ibusPendingPrev (wbWires c) t = false ∧
    dbusPendingPrev (wbWires c) t = dbusStarted

/-! ### `multicycleRV32I` Single-Step & `MatchesWishboneCycle` Helpers -/

private theorem step_output_of_getIO {S : Type _} {T : Type} {m : StringModule S}
    {p : InternalPort String} {R : S → T → S → Prop}
    (hget : m.outputs.getIO p = ⟨T, R⟩) {s s' : S} {v : T} (hR : R s v s') :
    (Module.state_transition m).step ⟨s, m⟩ [.output p ⟨T, v⟩] ⟨s', m⟩ := by
  have hty : T = (m.outputs.getIO p).fst := congrArg Sigma.fst hget.symm
  have h1 : (m.outputs.getIO p).snd s (cast hty v) s' := by
    rw [PortMap.rw_rule_execution hget]; simpa using hR
  have h2 : (⟨T, v⟩ : Sigma id) = ⟨(m.outputs.getIO p).fst, cast hty v⟩ :=
    Sigma.ext hty (by simp)
  apply Module.step.output h1 h2

private theorem step_input_of_getIO {S : Type _} {T : Type} {m : StringModule S}
    {p : InternalPort String} {R : S → T → S → Prop}
    (hget : m.inputs.getIO p = ⟨T, R⟩) {s s' : S} {v : T} (hR : R s v s') :
    (Module.state_transition m).step ⟨s, m⟩ [.input p ⟨T, v⟩] ⟨s', m⟩ := by
  have hty : T = (m.inputs.getIO p).fst := congrArg Sigma.fst hget.symm
  have h1 : (m.inputs.getIO p).snd s (cast hty v) s' := by
    rw [PortMap.rw_rule_execution hget]; simpa using hR
  have h2 : (⟨T, v⟩ : Sigma id) = ⟨(m.inputs.getIO p).fst, cast hty v⟩ :=
    Sigma.ext hty (by simp)
  apply Module.step.input h1 h2

private theorem mc_step_ibusReq (arch : RV32IState) :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .fetch }, mcMod⟩
      [.output ↑"ibus_req" ⟨BitVec 32, arch.pc⟩]
      ⟨{ arch, phase := .waitInsn }, mcMod⟩ :=
  step_output_of_getIO (show mcMod.outputs.getIO ↑"ibus_req" = ⟨BitVec 32, multicycleIbusReq⟩ from rfl)
    ⟨rfl, rfl, rfl⟩

private theorem mc_step_ibusResp (arch : RV32IState) (insn : BitVec 32) :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .waitInsn }, mcMod⟩
      [.input ↑"ibus_resp" ⟨BitVec 32, insn⟩]
      ⟨{ arch, phase := .exec insn }, mcMod⟩ :=
  step_input_of_getIO (show mcMod.inputs.getIO ↑"ibus_resp" = ⟨BitVec 32, multicycleIbusResp⟩ from rfl)
    ⟨rfl, rfl⟩

private theorem mc_step_nonMem {arch arch' : RV32IState} {insn : BitVec 32} {dec : RV32IInsn}
    (hDec : decodeRV32I insn = some dec) (hExec : execNonMem arch dec = some arch') :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .exec insn }, mcMod⟩ []
      ⟨{ arch := arch', phase := .fetch }, mcMod⟩ := by
  apply Module.step.internal (r := multicycleExecNonMem) (List.mem_singleton_self _)
  refine ⟨insn, dec, arch', rfl, hDec, hExec, rfl⟩

private theorem mc_step_dbusReq {c : ServTopHierState} {T t : Nat} {arch : RV32IState} {kind : MemOpKind}
    (hDec : decodeRV32I (c.i_ibus_rdt T) = some kind.toInsn)
    (hReq : DbusReqMatches c (t + 1) arch kind) :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .exec (c.i_ibus_rdt T) }, mcMod⟩
      [.output ↑"dbus_req" ⟨DMemReq, dbusReqAt (wbWires c) t⟩]
      ⟨{ arch, phase := kind.waitPhase arch }, mcMod⟩ := by
  apply step_output_of_getIO (show mcMod.outputs.getIO ↑"dbus_req" = ⟨DMemReq, multicycleDbusReq⟩ from rfl)
  simp only [multicycleDbusReq, dbusReqAt, wbWires_o_dbus_adr, wbWires_o_dbus_dat,
             wbWires_o_dbus_sel, wbWires_o_dbus_we]
  cases kind with
  | load op rd rs1 imm =>
    obtain ⟨hA, hS, hW⟩ := hReq
    refine ⟨c.i_ibus_rdt T, rfl, Or.inl ⟨op, rd, rs1, imm, hDec, hA, hS, ?_, rfl⟩⟩
    rw [hW]; rfl
  | store op rs1 rs2 imm =>
    obtain ⟨hA, hD, hS, hW⟩ := hReq
    refine ⟨c.i_ibus_rdt T, rfl, Or.inr ⟨op, rs1, rs2, imm, hDec, hA, hD, hS, ?_, rfl⟩⟩
    rw [hW]; rfl

private theorem mc_step_dbusResp_load {arch : RV32IState} {op : LoadOp} {rd : BitVec 5} {effAddr word : BitVec 32} :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .waitLoad rd op effAddr }, mcMod⟩
      [.input ↑"dbus_resp" ⟨BitVec 32, word⟩]
      ⟨{ arch := { pc := arch.pc + 4#32, regs := writeReg arch.regs rd (loadExtract op effAddr word) }
         phase := .fetch }, mcMod⟩ :=
  step_input_of_getIO (show mcMod.inputs.getIO ↑"dbus_resp" = ⟨BitVec 32, multicycleDbusResp⟩ from rfl)
    (Or.inl ⟨rd, op, effAddr, rfl, rfl⟩)

private theorem mc_step_dbusResp_store {arch : RV32IState} {word : BitVec 32} :
    (Module.state_transition mcMod).step
      ⟨{ arch, phase := .waitStore }, mcMod⟩
      [.input ↑"dbus_resp" ⟨BitVec 32, word⟩]
      ⟨{ arch := { arch with pc := arch.pc + 4#32 }, phase := .fetch }, mcMod⟩ :=
  step_input_of_getIO (show mcMod.inputs.getIO ↑"dbus_resp" = ⟨BitVec 32, multicycleDbusResp⟩ from rfl)
    (Or.inr ⟨rfl, rfl⟩)

private theorem matches_nil {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = false) (h2 : ibusAck st t = false)
    (h3 : dbusStart st t = false) (h4 : dbusAck st t = false) :
    MatchesWishboneCycle st t [] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_ibusReq {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = true) (h2 : ibusAck st t = false)
    (h3 : dbusStart st t = false) (h4 : dbusAck st t = false) :
    MatchesWishboneCycle st t [.output ↑"ibus_req" ⟨BitVec 32, st.o_ibus_adr t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_ibusResp {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = false) (h2 : ibusAck st t = true)
    (h3 : dbusStart st t = false) (h4 : dbusAck st t = false) :
    MatchesWishboneCycle st t [.input ↑"ibus_resp" ⟨BitVec 32, st.i_ibus_rdt t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_ibusReqResp {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = true) (h2 : ibusAck st t = true)
    (h3 : dbusStart st t = false) (h4 : dbusAck st t = false) :
    MatchesWishboneCycle st t
      [.output ↑"ibus_req" ⟨BitVec 32, st.o_ibus_adr t⟩,
       .input  ↑"ibus_resp" ⟨BitVec 32, st.i_ibus_rdt t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_dbusReq {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = false) (h2 : ibusAck st t = false)
    (h3 : dbusStart st t = true) (h4 : dbusAck st t = false) :
    MatchesWishboneCycle st t [.output ↑"dbus_req" ⟨DMemReq, dbusReqAt st t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_dbusResp {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = false) (h2 : ibusAck st t = false)
    (h3 : dbusStart st t = false) (h4 : dbusAck st t = true) :
    MatchesWishboneCycle st t [.input ↑"dbus_resp" ⟨BitVec 32, st.i_dbus_rdt t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

private theorem matches_dbusReqResp {S : Type _} (st : WishboneDownliftState S) (t : Nat)
    (h1 : ibusStart st t = false) (h2 : ibusAck st t = false)
    (h3 : dbusStart st t = true) (h4 : dbusAck st t = true) :
    MatchesWishboneCycle st t
      [.output ↑"dbus_req" ⟨DMemReq, dbusReqAt st t⟩,
       .input  ↑"dbus_resp" ⟨BitVec 32, st.i_dbus_rdt t⟩] := by
  simp [MatchesWishboneCycle, h1, h2, h3, h4]

/-- Single-cycle Wishbone simulation step for `ExecCursor` (`t → t + 1`). -/
private theorem cursor_step {c : ServTopHierState} {rf : ServRFModelState}
    (hc : c.valid) (hrf : rf.valid) (hConn : RFSpecWiring c rf) (hEnv : ServRV32IEnv c)
    (t : Nat) (cur : ExecCursor) (hInv : CursorInv c rf t cur) :
    ∃ cur' : ExecCursor,
      CursorInv c rf (t + 1) cur' ∧
      WishboneHold (wbWires c) t ∧
      ∃ tr : Trace String,
        MatchesWishboneCycle (wbWires c) t tr ∧
        @star _ _ (Module.state_transition mcMod)
          ⟨cur.mcState c, mcMod⟩ tr ⟨cur'.mcState c, mcMod⟩ := by
  cases cur with
  | atFetch arch ibusStarted =>
    obtain ⟨hf, hIbPend, hDbPend⟩ := hInv
    obtain ⟨hIbCyc, hDbCyc, _, _, _, hDbAck⟩ := atFetch_outputs hc hEnv hf
    have hDbStart : dbusStart (wbWires c) t = false := by
      simp only [dbusStart, wbWires_o_dbus_cyc, hDbCyc]; simp
    have hDbAckB : dbusAck (wbWires c) t = false := by
      simp only [dbusAck, wbWires_o_dbus_cyc, hDbCyc]; rfl
    have hDbPendNext : dbusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [dbusPendingPrev, wbWires_o_dbus_cyc, hDbCyc]; rfl
    rcases bv1_cases' (c.i_ibus_ack (t + 1)) with hAck0 | hAck1
    · -- Wait cycle on `ibus`: `i_ibus_ack (t + 1) = 0#1`
      have hfNext := serv_fetch_wait_step hc hrf hConn hEnv hf hAck0
      have hIbCycNext := (atFetch_outputs hc hEnv hfNext).1
      have hHold : WishboneHold (wbWires c) t :=
        wishboneHold_wbWires c t
          (fun _ _ => ⟨hIbCycNext, by rw [hfNext.ibus_adr, hf.ibus_adr]⟩)
          (fun h1 _ => by rw [hDbCyc] at h1; cases h1)
      have hIbAckB : ibusAck (wbWires c) t = false := by
        simp only [ibusAck, wbWires_i_ibus_ack, hAck0]; simp
      have hIbPendNext : ibusPendingPrev (wbWires c) (t + 1) = true := by
        simp only [ibusPendingPrev, wbWires_o_ibus_cyc, wbWires_i_ibus_ack, hIbCyc, hAck0]; rfl
      refine ⟨.atFetch arch true, ⟨hfNext, hIbPendNext, hDbPendNext⟩, hHold, ?_⟩
      cases ibusStarted with
      | false =>
        have hIbStart : ibusStart (wbWires c) t = true := by
          simp only [ibusStart, hIbPend, wbWires_o_ibus_cyc, hIbCyc]; rfl
        refine ⟨[.output ↑"ibus_req" ⟨BitVec 32, (wbWires c).o_ibus_adr t⟩],
                matches_ibusReq (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
        rw [wbWires_o_ibus_adr, hf.ibus_adr]
        apply @star.plus_one _ _ (Module.state_transition mcMod) _ _ _ (mc_step_ibusReq arch)
      | true =>
        have hIbStart : ibusStart (wbWires c) t = false := by
          simp only [ibusStart, hIbPend]; rfl
        refine ⟨[], matches_nil (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, @star.refl _ _ (Module.state_transition mcMod) _⟩
    · -- Instruction accepted on `ibus`: `i_ibus_ack (t + 1) = 1#1`
      have hHold : WishboneHold (wbWires c) t :=
        wishboneHold_wbWires c t
          (fun _ hne => False.elim (hne hAck1))
          (fun h1 _ => by rw [hDbCyc] at h1; cases h1)
      have hIbAckB : ibusAck (wbWires c) t = true := by
        simp only [ibusAck, wbWires_o_ibus_cyc, wbWires_i_ibus_ack, hIbCyc, hAck1]; rfl
      have hIbPendNext : ibusPendingPrev (wbWires c) (t + 1) = false := by
        simp only [ibusPendingPrev, wbWires_i_ibus_ack, hAck1]; simp
      have hDecSome := hEnv.valid_insn (t + 1) (by omega) hIbCyc hAck1
      obtain ⟨dec, hDec⟩ := Option.isSome_iff_exists.mp hDecSome
      -- Build the common trace prefix `trBase` from `cur.mcState c` to `{ arch, phase := .exec insn }`.
      let insn := c.i_ibus_rdt (t + 1)
      have hBase : ∃ tr : Trace String,
          MatchesWishboneCycle (wbWires c) t tr ∧
          @star _ _ (Module.state_transition mcMod)
            ⟨(ExecCursor.atFetch arch ibusStarted).mcState c, mcMod⟩ tr
            ⟨{ arch, phase := .exec insn }, mcMod⟩ := by
        cases ibusStarted with
        | false =>
          have hIbStart : ibusStart (wbWires c) t = true := by
            simp only [ibusStart, hIbPend, wbWires_o_ibus_cyc, hIbCyc]; rfl
          refine ⟨[.output ↑"ibus_req" ⟨BitVec 32, (wbWires c).o_ibus_adr t⟩,
                   .input ↑"ibus_resp" ⟨BitVec 32, (wbWires c).i_ibus_rdt t⟩],
                  matches_ibusReqResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_o_ibus_adr, wbWires_i_ibus_rdt, hf.ibus_adr]
          have hS1 := mc_step_ibusReq arch
          have hS2 := @star.plus_one _ _ (Module.state_transition mcMod) _ _ _ (mc_step_ibusResp arch insn)
          apply @star.step _ _ (Module.state_transition mcMod) _ _ _ _ _ hS1 hS2
        | true =>
          have hIbStart : ibusStart (wbWires c) t = false := by simp only [ibusStart, hIbPend]; rfl
          refine ⟨[.input ↑"ibus_resp" ⟨BitVec 32, (wbWires c).i_ibus_rdt t⟩],
                  matches_ibusResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_i_ibus_rdt]
          apply @star.plus_one _ _ (Module.state_transition mcMod) _ _ _ (mc_step_ibusResp arch insn)
      obtain ⟨trBase, hMatchBase, hStarBase⟩ := hBase
      cases hMem : dec with
      | load op rd rs1 imm =>
        subst hMem
        obtain ⟨hQuiet, hWait34, hDA, hDS, hDW⟩ := serv_exec_load_stage1 hc hrf hConn hEnv hf hAck1 hDec
        refine ⟨.inMemStage1 (t + 1) arch (.load op rd rs1 imm),
                ⟨by omega, fun u hlo hhi => hQuiet u (by omega) hhi, hDec, hWait34,
                 ⟨hDA, hDS, hDW⟩, hIbPendNext, hDbPendNext⟩,
                hHold, trBase, hMatchBase, hStarBase⟩
      | store op rs1 rs2 imm =>
        subst hMem
        obtain ⟨hQuiet, hWait34, hDA, hDD, hDS, hDW⟩ := serv_exec_store_stage1 hc hrf hConn hEnv hf hAck1 hDec
        refine ⟨.inMemStage1 (t + 1) arch (.store op rs1 rs2 imm),
                ⟨by omega, fun u hlo hhi => hQuiet u (by omega) hhi, hDec, hWait34,
                 ⟨hDA, hDD, hDS, hDW⟩, hIbPendNext, hDbPendNext⟩,
                hHold, trBase, hMatchBase, hStarBase⟩
      | lui _ _ | auipc _ _ | jal _ _ | jalr _ _ _ | branch _ _ _ _ | opImm _ _ _ _ | opReg _ _ _ _ =>
        have hExSome : (execNonMem arch dec).isSome = true := by subst hMem; rfl
        obtain ⟨arch', hExec⟩ := Option.isSome_iff_exists.mp hExSome
        obtain ⟨T', hTgt, hQuiet, hf'⟩ := serv_exec_nonmem hc hrf hConn hEnv hf hAck1 hDec hExec
        have hStarFin : @star _ _ (Module.state_transition mcMod)
            ⟨(ExecCursor.atFetch arch ibusStarted).mcState c, mcMod⟩ trBase
            ⟨{ arch := arch', phase := .fetch }, mcMod⟩ := by
          have h := @star.trans_star _ _ (Module.state_transition mcMod) _ _ _ trBase []
            hStarBase (@star.plus_one _ _ (Module.state_transition mcMod) _ _ _ (mc_step_nonMem hDec hExec))
          rw [List.append_nil] at h; apply h
        by_cases hlt : t + 2 < T'
        · refine ⟨.inQuietToFetch T' arch',
                  ⟨hlt, fun u hlo hhi => hQuiet u (by omega) hhi, hf', hIbPendNext, hDbPendNext⟩,
                  hHold, trBase, hMatchBase, hStarFin⟩
        · have heq : t + 2 = T' := by omega
          refine ⟨.atFetch arch' false,
                  ⟨by simpa [heq] using hf', hIbPendNext, hDbPendNext⟩,
                  hHold, trBase, hMatchBase, hStarFin⟩
  | inQuietToFetch target arch' =>
    obtain ⟨hlt, hQuiet, hfTarget, hIbPend, hDbPend⟩ := hInv
    obtain ⟨hIb0, hDb0⟩ := hQuiet (t + 1) (Nat.le_refl _) hlt
    have hHold : WishboneHold (wbWires c) t :=
      wishboneHold_wbWires c t
        (fun h1 _ => by rw [hIb0] at h1; cases h1)
        (fun h1 _ => by rw [hDb0] at h1; cases h1)
    have hMatch : MatchesWishboneCycle (wbWires c) t [] :=
      matches_nil (wbWires c) t
        (by simp only [ibusStart, wbWires_o_ibus_cyc, hIb0]; simp)
        (by simp only [ibusAck, wbWires_o_ibus_cyc, hIb0]; rfl)
        (by simp only [dbusStart, wbWires_o_dbus_cyc, hDb0]; simp)
        (by simp only [dbusAck, wbWires_o_dbus_cyc, hDb0]; rfl)
    have hIbPendNext : ibusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [ibusPendingPrev, wbWires_o_ibus_cyc, hIb0]; rfl
    have hDbPendNext : dbusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [dbusPendingPrev, wbWires_o_dbus_cyc, hDb0]; rfl
    by_cases hlt2 : t + 2 < target
    · refine ⟨.inQuietToFetch target arch',
              ⟨hlt2, fun u hlo hhi => hQuiet u (by omega) hhi, hfTarget, hIbPendNext, hDbPendNext⟩,
              hHold, [], hMatch, @star.refl _ _ (Module.state_transition mcMod) _⟩
    · have heq : t + 2 = target := by omega
      refine ⟨.atFetch arch' false,
              ⟨by simpa [heq] using hfTarget, hIbPendNext, hDbPendNext⟩,
              hHold, [], hMatch, @star.refl _ _ (Module.state_transition mcMod) _⟩
  | inMemStage1 T arch kind =>
    obtain ⟨hlt, hQuiet, hDec, hWait34, hReq34, hIbPend, hDbPend⟩ := hInv
    obtain ⟨hIb0, hDb0⟩ := hQuiet (t + 1) (Nat.le_refl _) hlt
    have hHold : WishboneHold (wbWires c) t :=
      wishboneHold_wbWires c t
        (fun h1 _ => by rw [hIb0] at h1; cases h1)
        (fun h1 _ => by rw [hDb0] at h1; cases h1)
    have hMatch : MatchesWishboneCycle (wbWires c) t [] :=
      matches_nil (wbWires c) t
        (by simp only [ibusStart, wbWires_o_ibus_cyc, hIb0]; simp)
        (by simp only [ibusAck, wbWires_o_ibus_cyc, hIb0]; rfl)
        (by simp only [dbusStart, wbWires_o_dbus_cyc, hDb0]; simp)
        (by simp only [dbusAck, wbWires_o_dbus_cyc, hDb0]; rfl)
    have hIbPendNext : ibusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [ibusPendingPrev, wbWires_o_ibus_cyc, hIb0]; rfl
    have hDbPendNext : dbusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [dbusPendingPrev, wbWires_o_dbus_cyc, hDb0]; rfl
    by_cases hlt2 : t + 2 < T + 34
    · refine ⟨.inMemStage1 T arch kind,
              ⟨hlt2, fun u hlo hhi => hQuiet u (by omega) hhi, hDec, hWait34, hReq34,
               hIbPendNext, hDbPendNext⟩,
              hHold, [], hMatch, @star.refl _ _ (Module.state_transition mcMod) _⟩
    · have heq : t + 2 = T + 34 := by omega
      refine ⟨.inDbusWait T arch kind false,
              ⟨hDec, by simpa [heq] using hWait34, fun _ => by simpa [heq] using hReq34,
               hIbPendNext, hDbPendNext⟩,
              hHold, [], hMatch, @star.refl _ _ (Module.state_transition mcMod) _⟩
  | inDbusWait T arch kind dbusStarted =>
    obtain ⟨hDec, hw, hReq0, hIbPend, hDbPend⟩ := hInv
    have hIb0 := hw.ibus_cyc_o
    have hDb1 := hw.dbus_cyc
    have hIbStart : ibusStart (wbWires c) t = false := by
      simp only [ibusStart, wbWires_o_ibus_cyc, hIb0]; simp
    have hIbAckB : ibusAck (wbWires c) t = false := by
      simp only [ibusAck, wbWires_o_ibus_cyc, hIb0]; rfl
    have hIbPendNext : ibusPendingPrev (wbWires c) (t + 1) = false := by
      simp only [ibusPendingPrev, wbWires_o_ibus_cyc, hIb0]; rfl
    rcases bv1_cases' (c.i_dbus_ack (t + 1)) with hDack0 | hDack1
    · -- Wait cycle on `dbus`: `i_dbus_ack (t + 1) = 0#1`
      obtain ⟨hwNext, hDCycN, hDAdrN, hDDatN, hDSelN, hDWeN⟩ :=
        serv_dbus_wait_step hc hrf hConn hEnv hw hDack0
      have hHold : WishboneHold (wbWires c) t :=
        wishboneHold_wbWires c t
          (fun h1 _ => by rw [hIb0] at h1; cases h1)
          (fun _ _ => ⟨hDCycN, hDAdrN, hDDatN, hDSelN, hDWeN⟩)
      have hDbAckB : dbusAck (wbWires c) t = false := by
        simp only [dbusAck, wbWires_i_dbus_ack, hDack0]; simp
      have hDbPendNext : dbusPendingPrev (wbWires c) (t + 1) = true := by
        simp only [dbusPendingPrev, wbWires_o_dbus_cyc, wbWires_i_dbus_ack, hDb1, hDack0]; rfl
      refine ⟨.inDbusWait T arch kind true,
              ⟨hDec, hwNext, (fun h => by cases h), hIbPendNext, hDbPendNext⟩, hHold, ?_⟩
      cases dbusStarted with
      | false =>
        have hDbStart : dbusStart (wbWires c) t = true := by
          simp only [dbusStart, hDbPend, wbWires_o_dbus_cyc, hDb1]; rfl
        refine ⟨[.output ↑"dbus_req" ⟨DMemReq, dbusReqAt (wbWires c) t⟩],
                matches_dbusReq (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
        apply @star.plus_one _ _ (Module.state_transition mcMod)
        apply mc_step_dbusReq hDec (hReq0 rfl)
      | true =>
        have hDbStart : dbusStart (wbWires c) t = false := by simp only [dbusStart, hDbPend]; rfl
        refine ⟨[], matches_nil (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, @star.refl _ _ (Module.state_transition mcMod) _⟩
    · -- Data transaction acknowledged on `dbus`: `i_dbus_ack (t + 1) = 1#1`
      have hHold : WishboneHold (wbWires c) t :=
        wishboneHold_wbWires c t
          (fun h1 _ => by rw [hIb0] at h1; cases h1)
          (fun _ hne => False.elim (hne hDack1))
      have hDbAckB : dbusAck (wbWires c) t = true := by
        simp only [dbusAck, wbWires_o_dbus_cyc, wbWires_i_dbus_ack, hDb1, hDack1]; rfl
      have hDbPendNext : dbusPendingPrev (wbWires c) (t + 1) = false := by
        simp only [dbusPendingPrev, wbWires_i_dbus_ack, hDack1]; simp
      cases kind with
      | load op rd rs1 imm =>
        obtain ⟨hQuiet, hf'⟩ := serv_exec_load_stage2 hc hrf hConn hEnv hw hDack1 hDec
        let arch' : RV32IState :=
          { pc   := arch.pc + 4#32
            regs := writeReg arch.regs rd (loadExtract op (readReg arch.regs rs1 + imm) (c.i_dbus_rdt (t + 1))) }
        refine ⟨.inQuietToFetch (t + 1 + 33) arch',
                ⟨by omega, fun u hlo hhi => hQuiet u (by omega) hhi, hf', hIbPendNext, hDbPendNext⟩,
                hHold, ?_⟩
        cases dbusStarted with
        | false =>
          have hDbStart : dbusStart (wbWires c) t = true := by
            simp only [dbusStart, hDbPend, wbWires_o_dbus_cyc, hDb1]; rfl
          refine ⟨[.output ↑"dbus_req" ⟨DMemReq, dbusReqAt (wbWires c) t⟩,
                   .input  ↑"dbus_resp" ⟨BitVec 32, (wbWires c).i_dbus_rdt t⟩],
                  matches_dbusReqResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_i_dbus_rdt]
          have hS1 := mc_step_dbusReq (kind := .load op rd rs1 imm) hDec (hReq0 rfl)
          have hS2 := @star.plus_one _ _ (Module.state_transition mcMod) _ _ _
            (mc_step_dbusResp_load (arch := arch) (op := op) (rd := rd)
              (effAddr := readReg arch.regs rs1 + imm) (word := c.i_dbus_rdt (t + 1)))
          apply @star.step _ _ (Module.state_transition mcMod) _ _ _ _ _ hS1 hS2
        | true =>
          have hDbStart : dbusStart (wbWires c) t = false := by simp only [dbusStart, hDbPend]; rfl
          refine ⟨[.input ↑"dbus_resp" ⟨BitVec 32, (wbWires c).i_dbus_rdt t⟩],
                  matches_dbusResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_i_dbus_rdt]
          apply @star.plus_one _ _ (Module.state_transition mcMod) _ _ _
            (mc_step_dbusResp_load (arch := arch) (op := op) (rd := rd)
              (effAddr := readReg arch.regs rs1 + imm) (word := c.i_dbus_rdt (t + 1)))
      | store op rs1 rs2 imm =>
        obtain ⟨hQuiet, hf'⟩ := serv_exec_store_stage2 hc hrf hConn hEnv hw hDack1 hDec
        let arch' : RV32IState := { arch with pc := arch.pc + 4#32 }
        refine ⟨.inQuietToFetch (t + 1 + 33) arch',
                ⟨by omega, fun u hlo hhi => hQuiet u (by omega) hhi, hf', hIbPendNext, hDbPendNext⟩,
                hHold, ?_⟩
        cases dbusStarted with
        | false =>
          have hDbStart : dbusStart (wbWires c) t = true := by
            simp only [dbusStart, hDbPend, wbWires_o_dbus_cyc, hDb1]; rfl
          refine ⟨[.output ↑"dbus_req" ⟨DMemReq, dbusReqAt (wbWires c) t⟩,
                   .input  ↑"dbus_resp" ⟨BitVec 32, (wbWires c).i_dbus_rdt t⟩],
                  matches_dbusReqResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_i_dbus_rdt]
          have hS1 := mc_step_dbusReq (kind := .store op rs1 rs2 imm) hDec (hReq0 rfl)
          have hS2 := @star.plus_one _ _ (Module.state_transition mcMod) _ _ _
            (mc_step_dbusResp_store (arch := arch) (word := c.i_dbus_rdt (t + 1)))
          apply @star.step _ _ (Module.state_transition mcMod) _ _ _ _ _ hS1 hS2
        | true =>
          have hDbStart : dbusStart (wbWires c) t = false := by simp only [dbusStart, hDbPend]; rfl
          refine ⟨[.input ↑"dbus_resp" ⟨BitVec 32, (wbWires c).i_dbus_rdt t⟩],
                  matches_dbusResp (wbWires c) t hIbStart hIbAckB hDbStart hDbAckB, ?_⟩
          rw [wbWires_i_dbus_rdt]
          apply @star.plus_one _ _ (Module.state_transition mcMod) _ _ _
            (mc_step_dbusResp_store (arch := arch) (word := c.i_dbus_rdt (t + 1)))

private theorem servCore_to_wishbone_portIn {R S : Type}
    (rfMod : StringModule R) (envPred : ServTopHierState → Prop) (spec : StringModule S)
    (c : ServTopHierState) (r : R) (seq : Nat → S)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portIn (servCoreWithRF rfMod envPred) (c, r) p v) :
    portIn (downliftWishbone spec) (mkWbState c seq) p v := by
  by_cases hp1 : p = ↑"i_ibus_rdt"
  · subst hp1; apply portIn_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
  · by_cases hp2 : p = ↑"i_ibus_ack"
    · subst hp2; apply portIn_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
    · by_cases hp3 : p = ↑"i_dbus_rdt"
      · subst hp3; apply portIn_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
      · by_cases hp4 : p = ↑"i_dbus_ack"
        · subst hp4; apply portIn_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
        · exfalso
          have hnone : (servCoreWithRF rfMod envPred).inputs.find? p = none := by
            simp only [servCoreWithRF, List.toAssocList, assoc_find?_cons_core]
            simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                  beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                  AssocList.find?, -AssocList.find?_eq]
          rw [portIn_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
          cases hp.2

private theorem servCore_to_wishbone_portOut {R S : Type}
    (rfMod : StringModule R) (envPred : ServTopHierState → Prop) (spec : StringModule S)
    (c : ServTopHierState) (r : R) (seq : Nat → S)
    (p : InternalPort String) (v : Σ T : Type, T)
    (hp : portOut (servCoreWithRF rfMod envPred) (c, r) p v) :
    portOut (downliftWishbone spec) (mkWbState c seq) p v := by
  by_cases hp1 : p = ↑"o_ibus_adr"
  · subst hp1; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
  · by_cases hp2 : p = ↑"o_ibus_cyc"
    · subst hp2; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
    · by_cases hp3 : p = ↑"o_dbus_adr"
      · subst hp3; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
      · by_cases hp4 : p = ↑"o_dbus_dat"
        · subst hp4; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
        · by_cases hp5 : p = ↑"o_dbus_sel"
          · subst hp5; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
          · by_cases hp6 : p = ↑"o_dbus_we"
            · subst hp6; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
            · by_cases hp7 : p = ↑"o_dbus_cyc"
              · subst hp7; apply portOut_transfer_core (servCoreWithRF rfMod envPred) (downliftWishbone spec) (c, r) (mkWbState c seq) rfl rfl rfl hp
              · exfalso
                have hnone : (servCoreWithRF rfMod envPred).outputs.find? p = none := by
                  simp only [servCoreWithRF, List.toAssocList, assoc_find?_cons_core]
                  simp [beq_false_of_ne (Ne.symm hp1), beq_false_of_ne (Ne.symm hp2),
                        beq_false_of_ne (Ne.symm hp3), beq_false_of_ne (Ne.symm hp4),
                        beq_false_of_ne (Ne.symm hp5), beq_false_of_ne (Ne.symm hp6),
                        beq_false_of_ne (Ne.symm hp7),
                        AssocList.find?, -AssocList.find?_eq]
                rw [portOut_of_getIO_eq (PortMap.getIO_none _ _ hnone)] at hp
                cases hp.2

/-- **Core + Abstract-RF Refinement to Multicycle RV32I (`servCoreWithRF_spec_refines_multicycle`):**
    The hierarchical pure-RV32I SERV core (all 9 real Yosys leaf submodules wired per
    `Verilog/serv_rv32i/serv_top.json`) coupled with `servRFSpec` refines the Wishbone-downlifted
    multicycle RV32I specification across all 37 pure-RV32I base instructions. -/
theorem servCoreWithRF_spec_refines_multicycle :
    servCoreWithRF servRFSpec ServRV32IEnv ⊑_sync
      downliftWishbone (multicycleRV32I defaultInitRegs) := by
  refine ⟨matchInterface_servCore_wishbone servRFSpec ServRV32IEnv mcMod, ?_⟩
  rintro ⟨c, rf⟩ hv
  simp only [syncValid, servCoreWithRF, List.not_mem_nil, IsEmpty.forall_iff,
             implies_true, and_true] at hv
  obtain ⟨hc, hrfS, hConnS, hEnv⟩ := hv
  have hrf : rf.valid := syncValid_servRFSpec.mp hrfS
  have hConn : RFSpecWiring c rf := rfSpecWiring_of_connected hConnS
  have hRst0 := serv_reset_atFetch hc hrf hConn hEnv
  let cur0 : { cur : ExecCursor // CursorInv c rf 0 cur } :=
    ⟨.atFetch { pc := 0#32, regs := rfRegsFin rf 1 } false, ⟨hRst0, rfl, rfl⟩⟩
  let cursorSeq : ∀ t : Nat, { cur : ExecCursor // CursorInv c rf t cur } :=
    Nat.rec cur0 fun t ih =>
      ⟨Classical.choose (cursor_step hc hrf hConn hEnv t ih.1 ih.2),
       (Classical.choose_spec (cursor_step hc hrf hConn hEnv t ih.1 ih.2)).1⟩
  let seq : Nat → MulticycleState := fun t => (cursorSeq t).1.mcState c
  let wbSt : WishboneDownliftState MulticycleState := mkWbState c seq
  refine ⟨wbSt, ?_, ?_, ?_⟩
  · simp only [syncValid, downliftWishbone, List.not_mem_nil, IsEmpty.forall_iff,
               implies_true, and_true]
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨rfl, rfl, ?_⟩
      simpa [wbSt, mkWbState, seq, cursorSeq, cur0, ExecCursor.mcState, defaultInitRegs, rfRegsFin] using
        servRFModel_x0_zero hrf 1
    · intro t
      apply (Classical.choose_spec (cursor_step hc hrf hConn hEnv t (cursorSeq t).1 (cursorSeq t).2)).2.1
    · intro t
      obtain ⟨tr, hMatch, hStar⟩ :=
        (Classical.choose_spec (cursor_step hc hrf hConn hEnv t (cursorSeq t).1 (cursorSeq t).2)).2.2
      refine ⟨tr, ?_, hStar⟩
      obtain ⟨hC1, hC2, hC3, hC4, hOut, hIn⟩ := hMatch
      have hIS : ibusStart wbSt t = ibusStart (wbWires c) t := by
        simp only [ibusStart, wbSt, ibusPendingPrev_mkWb]; rfl
      have hDS : dbusStart wbSt t = dbusStart (wbWires c) t := by
        simp only [dbusStart, wbSt, dbusPendingPrev_mkWb]; rfl
      refine ⟨by rw [hIS]; apply hC1, hC2, by rw [hDS]; apply hC3, hC4, hOut, hIn⟩
  · intro p v hp
    apply servCore_to_wishbone_portIn servRFSpec ServRV32IEnv mcMod c rf seq p v hp
  · intro p v hp
    apply servCore_to_wishbone_portOut servRFSpec ServRV32IEnv mcMod c rf seq p v hp

/-- **Core + RTL-RF Refinement to Multicycle RV32I (`servCoreWithRF_rtl_refines_multicycle`):**
    Hierarchical substitution of our synthesizable `$mem_v2` RTL register file (`serv_rf_rtl`)
    into the 9-submodule pure-RV32I SERV core yields end-to-end Wishbone refinement to
    `downliftWishbone (multicycleRV32I defaultInitRegs)` with zero raw-gate unfolding of the RF. -/
theorem servCoreWithRF_rtl_refines_multicycle :
    servCoreWithRF serv_rf_rtl.toStreamModule ServRV32IEnv ⊑_sync
      downliftWishbone (multicycleRV32I defaultInitRegs) :=
  syncRefines_trans (servCoreWithRF_rtl_equiv_spec ServRV32IEnv).1
    servCoreWithRF_spec_refines_multicycle

/-- **Main End-to-End Hierarchical Generalized-Specification Refinement Theorem:**
    The full pure-RV32I `olofk/serv` core (`WITH_CSR=0, COMPRESSED=0, MDU=0, W=1`, composed
    hierarchically from all 9 Yosys-imported leaf submodules) connected to our synthesizable
    `$mem_v2` RTL register file (`serv_rf_rtl`) refines the Wishbone-downlifted Bourgeat-style
    Generalized RV32I Specification (`multicycleRV32I + LB_I + LB_D + SB + RandomLd`, with
    separate `ibus` and `dbus` channels) in Layer-1 cycle-accurate `⊑_sync`! -/
theorem serv_core_refines_generalized_spec :
    servCoreWithRF serv_rf_rtl.toStreamModule ServRV32IEnv ⊑_sync
      downliftWishbone (generalizedRV32ISpec defaultInitRegs) :=
  syncRefines_trans servCoreWithRF_rtl_refines_multicycle
    (multicycleRV32I_wishbone_refines_generalized defaultInitRegs)

end EndToEndRefinement

/-! ## Part 5: Axiom Audit -/

#print axioms servCoreWithRF_rtl_equiv_spec
#print axioms serv_exec_nonmem
#print axioms serv_exec_load_stage1
#print axioms serv_exec_store_stage1
#print axioms serv_dbus_wait_step
#print axioms serv_exec_load_stage2
#print axioms serv_exec_store_stage2
#print axioms servCoreWithRF_spec_refines_multicycle
#print axioms servCoreWithRF_rtl_refines_multicycle
#print axioms serv_core_refines_generalized_spec

end Graphiti.RTLIL.ServCoreRefinement
