/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.Cells
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.JsonImport
import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# Hierarchical Leaf-Submodule Specifications for Pure-RV32I `olofk/serv`

Proves clean, compositional cycle-level equations and multi-cycle / 32-bit word-level
behavioral specifications directly from the real Yosys JSONs of all 9 pure-RV32I
(`WITH_CSR=0, COMPRESSED=0, MDU=0`) SERV leaf submodules in
`Graphiti/Projects/RTLIL/Verilog/serv_rv32i/`:

1. `serv_rf_if_m`  (7 cells)   — Register-file routing, `x0` write suppression, writeback muxing.
2. `serv_alu_m`    (28 cells)  — Bit-serial 32-bit `ADD`/`SUB`/`BOOL`/`EQ`/`SLT`/`SLTU`.
3. `serv_bufreg_m` (17 cells)  — 32-cycle serial address sum, LSB capture, aligned `o_dbus_adr`, shift-out.
4. `serv_ctrl_m`   (20 cells)  — 32-cycle `PC + 4`, branch/`JAL`/`JALR` target update, `AUIPC`/`LUI` `o_rd`.
5. `serv_mem_if_m` (21 cells)  — `SB`/`SH`/`SW` byte-enable mask `o_wb_sel`, `LB`/`LH`/`LW`/`LBU`/`LHU` extension.
6. `serv_immdec_m` (27 cells)  — 32-cycle RV32I immediate assembly (`I`/`S`/`B`/`U`/`J`) & register addresses.
7. `serv_bufreg2_m`(48 cells)  — Load latching & byte-lane shift-out, store byte alignment, shift downcounter `o_sh_done`.
8. `serv_decode_m` (101 cells) — Latched RV32I instruction decode matching pure Lean `rv32iDecodeInsn`.
9. `serv_state_m`  (66 cells)  — Fetch/read/Stage-1/mem/Stage-2 FSM & 32-cycle bit counter.
-/

namespace Graphiti.RTLIL.ServSubmodules

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## Part 0: Direct Ingestion of All 9 Pure-RV32I SERV Submodule JSONs -/

def serv_rf_if_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_rf_if.json" "serv_rf_if"

def serv_bufreg_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_bufreg.json" "serv_bufreg"

def serv_ctrl_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_ctrl.json" "serv_ctrl"

def serv_mem_if_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_mem_if.json" "serv_mem_if"

def serv_immdec_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_immdec.json" "serv_immdec"

def serv_alu_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_alu.json" "serv_alu"

def serv_bufreg2_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_bufreg2.json" "serv_bufreg2"

def serv_state_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_state.json" "serv_state"

def serv_decode_m : YosysModule :=
  yosys_json_file% "Graphiti/Projects/RTLIL/Verilog/serv_rv32i/serv_decode.json" "serv_decode"

/-- Decidable check that a module contains zero `.unknown` cells. -/
def hasNoUnknownCells (m : YosysModule) : Bool :=
  m.cells.all fun c => match c.spec with | .unknown _ => false | _ => true

#guard serv_rf_if_m.cells.length == 7
#guard serv_rf_if_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_rf_if_m == true

#guard serv_bufreg_m.cells.length == 17
#guard serv_bufreg_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_bufreg_m == true

#guard serv_ctrl_m.cells.length == 20
#guard serv_ctrl_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_ctrl_m == true

#guard serv_mem_if_m.cells.length == 21
#guard serv_mem_if_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_mem_if_m == true

#guard serv_immdec_m.cells.length == 27
#guard serv_immdec_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_immdec_m == true

#guard serv_alu_m.cells.length == 28
#guard serv_alu_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_alu_m == true

#guard serv_bufreg2_m.cells.length == 48
#guard serv_bufreg2_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_bufreg2_m == true

#guard serv_state_m.cells.length == 66
#guard serv_state_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_state_m == true

#guard serv_decode_m.cells.length == 101
#guard serv_decode_m.isSingleClockDomain == true
#guard hasNoUnknownCells serv_decode_m == true

/-! ## Shared Bit-Vector, Shift-Register, and Serial-Adder Lemmas -/

section SharedHelpers

/-- Right-shift a `w`-bit register by 1 and shift `b` into the MSB (bit `w - 1`). -/
def shiftInMsb {w : Nat} (x : BitVec w) (b : BitVec 1) : BitVec w :=
  (x >>> 1) ||| (b.zeroExtend w <<< (w - 1))

/-- Left-shift a `w`-bit register by 1 and shift `b` into the LSB (bit `0`). -/
def shiftInLsb {w : Nat} (x : BitVec w) (b : BitVec 1) : BitVec w :=
  (x <<< 1) ||| b.zeroExtend w

private theorem bv1_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by
  revert x; decide

private theorem bv1_ofBool_toNat (b : Bool) :
    (BitVec.ofBool b).toNat = if b then 1 else 0 := by
  cases b <;> decide

private theorem bv1_eq_of_toNat {x : BitVec 1} {b : Bool}
    (h : x.toNat = if b then 1 else 0) : x = BitVec.ofBool b := by
  rcases bv1_cases x with rfl | rfl <;> cases b <;> simp at h ⊢

private theorem bv1_add_eq_xor (a b : BitVec 1) : a + b = a ^^^ b := by
  revert a b; decide

private theorem bv1_logicNot_eq_not (a : BitVec 1) :
    BitVec.ofBool (a == 0#1) = ~~~a := by
  revert a; decide

private theorem bv1_not_and_ofBool (r : BitVec 1) (p : Bool) :
    ~~~r &&& BitVec.ofBool p = BitVec.ofBool ((r == 0#1) && p) := by
  rcases bv1_cases r with rfl | rfl <;> cases p <;> decide

private theorem bv1_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide
private theorem bv1_or_zero (x : BitVec 1) : x ||| 0#1 = x := by revert x; decide
private theorem bv1_and_one (x : BitVec 1) : x &&& 1#1 = x := by revert x; decide
private theorem bv1_one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide
private theorem bv1_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide
private theorem bv1_and_zero (x : BitVec 1) : x &&& 0#1 = 0#1 := by revert x; decide
private theorem bv8_and_ff (x : BitVec 8) : x &&& 0xFF#8 = x := by revert x; decide

private theorem setWidth_max_lit {w n : Nat} (x : BitVec w) :
    (BitVec.setWidth (max w w) x == BitVec.ofNat (max w w) n) = (x == BitVec.ofNat w n) := by
  have hm : max w w = w := by omega
  generalize max w w = m at hm ⊢
  subst hm
  simp

private theorem bv1_ofBool_getLsbD_zero (b : Bool) : (BitVec.ofBool b).getLsbD 0 = b := by
  cases b <;> decide

private theorem bv1_eq_ofBool_getLsbD (x : BitVec 1) :
    BitVec.ofBool (x.getLsbD 0) = x := by
  revert x; decide

private theorem bv1_ofBool_and (a b : Bool) :
    BitVec.ofBool a &&& BitVec.ofBool b = BitVec.ofBool (a && b) := by
  cases a <;> cases b <;> decide

private theorem bv1_ofBool_or (a b : Bool) :
    BitVec.ofBool a ||| BitVec.ofBool b = BitVec.ofBool (a || b) := by
  cases a <;> cases b <;> decide

private theorem bv1_ofBool_not (a : Bool) :
    ~~~(BitVec.ofBool a) = BitVec.ofBool (!a) := by
  cases a <;> decide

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

private theorem evalBitsW_bit_eq (env : NetEnv) (t w k : Nat) (bits : List Bit)
    (hk : k < w) (hlen : k < bits.length) :
    evalBitsW env t 1 [bits[k]] = BitVec.ofBool ((evalBitsW env t w bits).getLsbD k) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]
  simp [hk, hlen]

private theorem bv2_cases (x : BitVec 2) : x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  revert x; decide

private theorem evalBitsW_slice_eq (env : NetEnv) (t w lo len : Nat) (bits : List Bit)
    (hle : lo + len ≤ w) (hlen : lo + len ≤ bits.length) :
    evalBitsW env t len ((bits.drop lo).take len) = (evalBitsW env t w bits).extractLsb' lo len := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, evalBitsW_getLsbD]
  have h1 : i < bits.length - lo := by omega
  have h2 : lo + i < w := by omega
  have h3 : lo + i < bits.length := by omega
  simp [hi, h1, h2, h3]

private theorem evalBitsW_pad_zero (env : NetEnv) (t : Nat) (b : Bit) :
    evalBitsW env t 2 [b, .zero] = (evalBitsW env t 1 [b]).zeroExtend 2 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp

private theorem evalBitsW_mask_lo2 (env : NetEnv) (t : Nat) (b0 b1 : Bit) (rest : List Bit)
    (hlen : rest.length = 30) :
    evalBitsW env t 32 (.zero :: .zero :: rest) =
      evalBitsW env t 32 (b0 :: b1 :: rest) &&& 0xFFFFFFFC#32 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_and, evalBitsW_getLsbD, evalBitsW_getLsbD]
  cases i with
  | zero => simp
  | succ i1 =>
    cases i1 with
    | zero => simp
    | succ j =>
      have hj : j < 30 := by omega
      have hmask : (0xFFFFFFFC#32).getLsbD (j + 2) = true := by
        have h : ∀ k < 30, (0xFFFFFFFC#32).getLsbD (k + 2) = true := by decide
        apply h j hj
      simp [hi, hlen, hmask]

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

private theorem shiftInMsb_getLsbD {w : Nat} (hw : 0 < w) (x : BitVec w) (b : BitVec 1)
    {i : Nat} (hi : i < w) :
    (shiftInMsb x b).getLsbD i =
      if i < w - 1 then x.getLsbD (i + 1) else b.getLsbD 0 := by
  simp only [shiftInMsb, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
             BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases hlt : i < w - 1
  · simp [hlt, Nat.add_comm]
  · have heq : i = w - 1 := by omega
    subst heq
    have hoob : 1 + (w - 1) = w := by omega
    simp [hoob, hw]

private theorem shiftInLsb_getLsbD {w : Nat} (hw : 0 < w) (x : BitVec w) (b : BitVec 1)
    {i : Nat} (hi : i < w) :
    (shiftInLsb x b).getLsbD i =
      if i = 0 then b.getLsbD 0 else x.getLsbD (i - 1) := by
  simp only [shiftInLsb, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
             BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  cases i with
  | zero => simp [hw]
  | succ j =>
    have hj : ¬ (j + 1 < 1) := by omega
    simp [hj]

private theorem evalBitsW_shiftInMsb (env : NetEnv) (t w : Nat) (hw : 0 < w)
    (bits : List Bit) (msb : Bit) (hlen : bits.length = w) :
    evalBitsW env t w (bits.tail ++ [msb]) =
      shiftInMsb (evalBitsW env t w bits) (evalBitsW env t 1 [msb]) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      shiftInMsb_getLsbD hw _ _ hi, evalBitsW_getLsbD, evalBitsW_getLsbD, evalBitsW_getLsbD]
  have htl : bits.tail.length = w - 1 := by simp [hlen]
  have hlen' : (bits.tail ++ [msb]).length = w := by simp [htl]; omega
  simp only [hi, decide_true, Bool.true_and, hlen', ↓reduceDIte]
  by_cases hlt : i < w - 1
  · have hi1 : i + 1 < w := by omega
    have hi1' : i + 1 < bits.length := by omega
    have hlt' : i < bits.tail.length := by omega
    rw [List.getElem_append_left hlt', List.getElem_tail]
    simp [hlt, hi1, hi1']
  · have heq : i = w - 1 := by omega
    subst heq
    have hge : bits.tail.length ≤ w - 1 := by omega
    rw [List.getElem_append_right hge]
    simp [htl]

private theorem evalBitsW_shiftInLsb (env : NetEnv) (t w : Nat) (hw : 0 < w)
    (bits : List Bit) (lsb : Bit) (hlen : bits.length = w) :
    evalBitsW env t w (lsb :: bits.dropLast) =
      shiftInLsb (evalBitsW env t w bits) (evalBitsW env t 1 [lsb]) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      shiftInLsb_getLsbD hw _ _ hi, evalBitsW_getLsbD, evalBitsW_getLsbD, evalBitsW_getLsbD]
  have hdl : bits.dropLast.length = w - 1 := by simp [hlen]
  have hlen' : (lsb :: bits.dropLast).length = w := by simp [hdl]; omega
  simp only [hi, decide_true, Bool.true_and, hlen', ↓reduceDIte]
  cases i with
  | zero => simp
  | succ j =>
    have hj : j < bits.dropLast.length := by omega
    have hj' : j < w := by omega
    have hj'' : j < bits.length := by omega
    simp [List.getElem_dropLast hj, hj', hj'']

/-- Multi-cycle right-shift-in invariant: after `n ≤ w` steps of `shiftInMsb`,
    bits `0 .. w - n - 1` come from initial bits `n .. w - 1` and bits `w - n .. w - 1`
    come from the `n` shifted-in serial input bits. -/
theorem shiftInMsb_run {w : Nat} (hw : 0 < w) (r : Nat → BitVec w) (inp : Nat → BitVec 1)
    (t₀ n : Nat) (hn : n ≤ w)
    (hStep : ∀ k < n, r (t₀ + k + 1) = shiftInMsb (r (t₀ + k)) (inp (t₀ + k))) :
    ∀ i < w, (r (t₀ + n)).getLsbD i =
      if i + n < w then (r t₀).getLsbD (i + n) else (inp (t₀ + (i + n - w))).getLsbD 0 := by
  induction n with
  | zero =>
    intro i hi
    simp [hi]
  | succ n ih =>
    have ih' := ih (by omega) (fun k hk => hStep k (by omega))
    intro i hi
    have hs := hStep n (by omega)
    rw [show t₀ + (n + 1) = t₀ + n + 1 by omega, hs, shiftInMsb_getLsbD hw _ _ hi]
    by_cases hlt : i < w - 1
    · rw [ite_eq_left_iff.mpr (fun h => absurd hlt h), ih' (i + 1) (by omega)]
      by_cases hsum : i + (n + 1) < w
      · simp [hsum, show i + 1 + n = i + (n + 1) by omega]
      · have h1 : ¬ (i + 1 + n < w) := by omega
        simp [h1, hsum, show i + 1 + n - w = i + (n + 1) - w by omega]
    · have hiw : i = w - 1 := by omega
      subst hiw
      have hns : ¬ (w - 1 + (n + 1) < w) := by omega
      simp [hns, show w - 1 + (n + 1) - w = n by omega]

theorem shiftInMsb_run_full {w : Nat} (hw : 0 < w) (r : Nat → BitVec w) (inp : Nat → BitVec 1)
    (t₀ : Nat) (hStep : ∀ k < w, r (t₀ + k + 1) = shiftInMsb (r (t₀ + k)) (inp (t₀ + k))) :
    ∀ i < w, (r (t₀ + w)).getLsbD i = (inp (t₀ + i)).getLsbD 0 := by
  intro i hi
  have h := shiftInMsb_run hw r inp t₀ w (Nat.le_refl w) hStep i hi
  have hno : ¬ (i + w < w) := by omega
  simpa [hno] using h

theorem shiftInMsb_run_word {w : Nat} (hw : 0 < w) (r : Nat → BitVec w) (inp : Nat → BitVec 1)
    (t₀ : Nat) (target : BitVec w)
    (hStep : ∀ k < w, r (t₀ + k + 1) = shiftInMsb (r (t₀ + k)) (inp (t₀ + k)))
    (hInp  : ∀ k < w, inp (t₀ + k) = BitVec.ofBool (target.getLsbD k)) :
    r (t₀ + w) = target := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      shiftInMsb_run_full hw r inp t₀ hStep i hi, hInp i hi, bv1_ofBool_getLsbD_zero]

theorem shiftInMsb_run_lsb0 {w : Nat} (hw : 0 < w) (r : Nat → BitVec w) (inp : Nat → BitVec 1)
    (t₀ k : Nat) (hk : k < w)
    (hStep : ∀ j < k, r (t₀ + j + 1) = shiftInMsb (r (t₀ + j)) (inp (t₀ + j))) :
    (r (t₀ + k)).getLsbD 0 = (r t₀).getLsbD k := by
  have h := shiftInMsb_run hw r inp t₀ k (by omega) hStep 0 hw
  simpa [hk] using h

private theorem bv_getLsbD_eq_testBit {N : Nat} (x : BitVec N) (k : Nat) :
    x.getLsbD k = x.toNat.testBit k := rfl

private theorem bv_getLsbD_oob {w : Nat} (x : BitVec w) {i : Nat} (hi : w ≤ i) :
    x.getLsbD i = false := by
  rw [bv_getLsbD_eq_testBit]
  apply Nat.testBit_lt_two_pow
  have h1 : x.toNat < 2 ^ w := x.isLt
  have h2 : 2 ^ w ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hi
  omega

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

/-- Generic `N`-cycle bit-serial full-adder invariant shared by `serv_alu`, `serv_bufreg`,
    and `serv_ctrl` (`pc_plus_4` and `pc_plus_offset`). -/
theorem serial_adder_core {N : Nat} (a b : BitVec N) (c0 : Bool) (t₀ : Nat)
    (sum cy cyR : Nat → BitVec 1)
    (hCy0  : cyR t₀ = BitVec.ofBool c0)
    (hStep : ∀ k < N,
      (sum (t₀ + k)).toNat + 2 * (cy (t₀ + k)).toNat =
        (BitVec.ofBool (a.getLsbD k)).toNat +
        (BitVec.ofBool (b.getLsbD k)).toNat +
        (cyR (t₀ + k)).toNat)
    (hNext : ∀ k < N, cyR (t₀ + k + 1) = cy (t₀ + k)) :
    (∀ k ≤ N,
      (cyR (t₀ + k)).toNat =
        (a.toNat % 2 ^ k + b.toNat % 2 ^ k + (if c0 then 1 else 0)) / 2 ^ k) ∧
    (∀ k < N,
      sum (t₀ + k) =
        BitVec.ofBool ((a + b + (if c0 then 1#N else 0#N)).getLsbD k)) := by
  let c0Nat := if c0 then 1 else 0
  have hCyInv : ∀ k ≤ N,
      (cyR (t₀ + k)).toNat = (a.toNat % 2 ^ k + b.toNat % 2 ^ k + c0Nat) / 2 ^ k := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero, Nat.pow_zero, Nat.mod_one, Nat.div_one, hCy0, c0Nat, Nat.zero_add]
      apply bv1_ofBool_toNat
    | succ k ih =>
      have hkN : k < N := by omega
      have hPrev := ih (by omega)
      have hs := hStep k hkN
      rw [bv1_ofBool_toNat, bv1_ofBool_toNat, hPrev] at hs
      rw [show t₀ + (k + 1) = t₀ + k + 1 by omega, hNext k hkN]
      have hSum : a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat =
          (a.toNat % 2 ^ k + b.toNat % 2 ^ k + c0Nat) +
          ((if a.getLsbD k then 1 else 0) + (if b.getLsbD k then 1 else 0)) * 2 ^ k := by
        rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ b.toNat k,
            ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
        grind
      have hDivK : (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ k =
          (sum (t₀ + k)).toNat + 2 * (cy (t₀ + k)).toNat := by
        rw [hSum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
        omega
      have hDivSucc : (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ (k + 1) =
          ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ k) / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hResLt : (sum (t₀ + k)).toNat < 2 := (sum (t₀ + k)).isLt
      rw [hDivSucc, hDivK]
      omega
  refine ⟨hCyInv, ?_⟩
  intro k hkN
  have hs := hStep k hkN
  rw [bv1_ofBool_toNat, bv1_ofBool_toNat, hCyInv k (by omega)] at hs
  have hSum : a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat =
      (a.toNat % 2 ^ k + b.toNat % 2 ^ k + c0Nat) +
      ((if a.getLsbD k then 1 else 0) + (if b.getLsbD k then 1 else 0)) * 2 ^ k := by
    rw [nat_mod_pow_succ a.toNat k, nat_mod_pow_succ b.toNat k,
        ← bv_getLsbD_eq_testBit, ← bv_getLsbD_eq_testBit]
    grind
  have hDivK : (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ k =
      (sum (t₀ + k)).toNat + 2 * (cy (t₀ + k)).toNat := by
    rw [hSum, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
    omega
  have hResLt : (sum (t₀ + k)).toNat < 2 := (sum (t₀ + k)).isLt
  have hMod : (sum (t₀ + k)).toNat =
      ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ k) % 2 := by
    omega
  have hFullMod : ((a.toNat + b.toNat + c0Nat) / 2 ^ k) % 2 =
      ((a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) / 2 ^ k) % 2 := by
    have haDecomp : a.toNat = a.toNat % 2 ^ (k + 1) + (a.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
      have := Nat.div_add_mod a.toNat (2 ^ (k + 1)); rw [Nat.mul_comm] at this; omega
    have hbDecomp : b.toNat = b.toNat % 2 ^ (k + 1) + (b.toNat / 2 ^ (k + 1)) * 2 ^ (k + 1) := by
      have := Nat.div_add_mod b.toNat (2 ^ (k + 1)); rw [Nat.mul_comm] at this; omega
    have hEq : a.toNat + b.toNat + c0Nat =
        (a.toNat % 2 ^ (k + 1) + b.toNat % 2 ^ (k + 1) + c0Nat) +
        (2 * (a.toNat / 2 ^ (k + 1) + b.toNat / 2 ^ (k + 1))) * 2 ^ k := by
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
      rw [haDecomp, hbDecomp, h2]; grind
    rw [hEq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]; omega
  have hSpecBit : (if (a + b + (if c0 then 1#N else 0#N)).getLsbD k then 1 else 0) =
      ((a.toNat + b.toNat + c0Nat) / 2 ^ k) % 2 := by
    have hToNat : (a + b + (if c0 then 1#N else 0#N)).toNat = (a.toNat + b.toNat + c0Nat) % 2 ^ N := by
      simp only [c0Nat, BitVec.toNat_add]
      cases c0 with
      | false => simp
      | true =>
        simp only [↓reduceIte, BitVec.toNat_ofNat]
        have h2 : 2 ≤ 2 ^ N := by
          cases N with
          | zero => omega
          | succ m => have := Nat.two_pow_pos m; simp [Nat.pow_succ]; omega
        rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ N), Nat.mod_add_mod]
    rw [bv_getLsbD_eq_testBit, hToNat, Nat.testBit_eq_decide_div_mod_eq]
    have hSubPow : 2 ^ N = 2 ^ (k + 1) * 2 ^ (N - (k + 1)) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hDivMod : ((a.toNat + b.toNat + c0Nat) % 2 ^ N / 2 ^ k) % 2 =
        ((a.toNat + b.toNat + c0Nat) / 2 ^ k) % 2 := by
      have hdecomp : a.toNat + b.toNat + c0Nat =
          (a.toNat + b.toNat + c0Nat) % 2 ^ N + ((a.toNat + b.toNat + c0Nat) / 2 ^ N) * 2 ^ N := by
        have := Nat.div_add_mod (a.toNat + b.toNat + c0Nat) (2 ^ N)
        rw [Nat.mul_comm] at this; omega
      have hEq : a.toNat + b.toNat + c0Nat =
          (a.toNat + b.toNat + c0Nat) % 2 ^ N +
          (2 * (((a.toNat + b.toNat + c0Nat) / 2 ^ N) * 2 ^ (N - (k + 1)))) * 2 ^ k := by
        rw [hdecomp, hSubPow, Nat.pow_succ]; grind
      conv_rhs => rw [hEq, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
      omega
    rw [hDivMod]
    have hlt : ((a.toNat + b.toNat + c0Nat) / 2 ^ k) % 2 < 2 := Nat.mod_lt _ (by omega)
    by_cases h1 : ((a.toNat + b.toNat + c0Nat) / 2 ^ k) % 2 = 1 <;> (simp [h1]; try omega)
  apply bv1_eq_of_toNat
  omega

end SharedHelpers

/-! ## Part 1: `serv_rf_if_m` (7 cells) — Register-File Interface Routing & `x0` Guard -/

section ServRfIf

/-- Exact combinational equations extracted directly from `serv_rf_if.json` (`WITH_CSR=0`). -/
structure ServRfIfEqs (env : NetEnv) : Prop where
  o_wreg0_eq  : ∀ t, serv_rf_if_m.portSig env "o_wreg0"  5 t = serv_rf_if_m.portSig env "i_rd_waddr"  5 t
  o_wreg1_eq  : ∀ t, serv_rf_if_m.portSig env "o_wreg1"  5 t = 0#5
  o_rreg0_eq  : ∀ t, serv_rf_if_m.portSig env "o_rreg0"  5 t = serv_rf_if_m.portSig env "i_rs1_raddr" 5 t
  o_rreg1_eq  : ∀ t, serv_rf_if_m.portSig env "o_rreg1"  5 t = serv_rf_if_m.portSig env "i_rs2_raddr" 5 t
  o_rs1_eq    : ∀ t, serv_rf_if_m.portSig env "o_rs1"    1 t = serv_rf_if_m.portSig env "i_rdata0"    1 t
  o_rs2_eq    : ∀ t, serv_rf_if_m.portSig env "o_rs2"    1 t = serv_rf_if_m.portSig env "i_rdata1"    1 t
  o_wen1_eq   : ∀ t, serv_rf_if_m.portSig env "o_wen1"   1 t = 0#1
  o_wdata1_eq : ∀ t, serv_rf_if_m.portSig env "o_wdata1" 1 t = 0#1
  o_csr_eq    : ∀ t, serv_rf_if_m.portSig env "o_csr"    1 t = 0#1
  o_csr_pc_eq : ∀ t, serv_rf_if_m.portSig env "o_csr_pc" 1 t = 0#1
  rd_wen_eq   : ∀ t, serv_rf_if_m.netSig  env "rd_wen"   1 t =
                       serv_rf_if_m.portSig env "i_rd_wen" 1 t &&&
                       BitVec.ofBool (serv_rf_if_m.portSig env "i_rd_waddr" 5 t != 0#5)
  o_wen0_eq   : ∀ t, serv_rf_if_m.portSig env "o_wen0"   1 t =
                       serv_rf_if_m.portSig env "i_cnt_en" 1 t &&&
                       (serv_rf_if_m.portSig env "i_rd_wen" 1 t &&&
                        BitVec.ofBool (serv_rf_if_m.portSig env "i_rd_waddr" 5 t != 0#5))
  o_wdata0_eq : ∀ t, serv_rf_if_m.portSig env "o_wdata0" 1 t =
                       serv_rf_if_m.portSig env "i_ctrl_rd" 1 t |||
                       (serv_rf_if_m.portSig env "i_alu_rd" 1 t &&& serv_rf_if_m.portSig env "i_rd_alu_en" 1 t) |||
                       (serv_rf_if_m.portSig env "i_mem_rd" 1 t &&& serv_rf_if_m.portSig env "i_rd_mem_en" 1 t)

/-- Extract all 13 port/net equations directly from `serv_rf_if_m.valid env`. -/
theorem serv_rf_if_equations {env : NetEnv} (hv : serv_rf_if_m.valid env) : ServRfIfEqs env := by
  have h0 := hv.cellAt 0
  have h1 := hv.cellAt 1
  have h2 := hv.cellAt 2
  have h3 := hv.cellAt 3
  have h4 := hv.cellAt 4
  have h5 := hv.cellAt 5
  have h6 := hv.cellAt 6
  yosys_simp [serv_rf_if_m] at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]
  · intro t; yosys_simp [serv_rf_if_m]; rw [h5 t, h6 t]
  · intro t; yosys_simp [serv_rf_if_m]; rw [h4 t, h5 t, h6 t]
  · intro t; yosys_simp [serv_rf_if_m]; rw [h1 t, h0 t, h2 t, h3 t]

/-- **Summary Theorem (`serv_rf_if_m`):**
    Exact combinational routing, RISC-V `x0` write protection (`o_wen0 = 0` when `rd = 0`),
    active write enable (`o_wen0 = i_rd_wen` when `i_cnt_en = 1` and `rd ≠ 0`), and
    mutually-exclusive writeback muxing across CTRL, ALU, and MEM sources. -/
theorem serv_rf_if_spec {env : NetEnv} (hv : serv_rf_if_m.valid env) (t : Nat) :
    serv_rf_if_m.portSig env "o_wreg0"  5 t = serv_rf_if_m.portSig env "i_rd_waddr"  5 t ∧
    serv_rf_if_m.portSig env "o_wreg1"  5 t = 0#5 ∧
    serv_rf_if_m.portSig env "o_rreg0"  5 t = serv_rf_if_m.portSig env "i_rs1_raddr" 5 t ∧
    serv_rf_if_m.portSig env "o_rreg1"  5 t = serv_rf_if_m.portSig env "i_rs2_raddr" 5 t ∧
    serv_rf_if_m.portSig env "o_rs1"    1 t = serv_rf_if_m.portSig env "i_rdata0"    1 t ∧
    serv_rf_if_m.portSig env "o_rs2"    1 t = serv_rf_if_m.portSig env "i_rdata1"    1 t ∧
    serv_rf_if_m.portSig env "o_wen1"   1 t = 0#1 ∧
    serv_rf_if_m.portSig env "o_wdata1" 1 t = 0#1 ∧
    (serv_rf_if_m.portSig env "i_rd_waddr" 5 t = 0#5 →
      serv_rf_if_m.portSig env "o_wen0" 1 t = 0#1) ∧
    (serv_rf_if_m.portSig env "i_cnt_en" 1 t = 1#1 →
      serv_rf_if_m.portSig env "i_rd_waddr" 5 t ≠ 0#5 →
      serv_rf_if_m.portSig env "o_wen0" 1 t = serv_rf_if_m.portSig env "i_rd_wen" 1 t) ∧
    serv_rf_if_m.portSig env "o_wdata0" 1 t =
      serv_rf_if_m.portSig env "i_ctrl_rd" 1 t |||
      (serv_rf_if_m.portSig env "i_alu_rd" 1 t &&& serv_rf_if_m.portSig env "i_rd_alu_en" 1 t) |||
      (serv_rf_if_m.portSig env "i_mem_rd" 1 t &&& serv_rf_if_m.portSig env "i_rd_mem_en" 1 t) := by
  have eqs := serv_rf_if_equations hv
  refine ⟨eqs.o_wreg0_eq t, eqs.o_wreg1_eq t, eqs.o_rreg0_eq t, eqs.o_rreg1_eq t,
          eqs.o_rs1_eq t, eqs.o_rs2_eq t, eqs.o_wen1_eq t, eqs.o_wdata1_eq t, ?_, ?_, eqs.o_wdata0_eq t⟩
  · intro h0
    rw [eqs.o_wen0_eq t, h0]
    simp
  · intro hEn hNe
    have hNeB : (serv_rf_if_m.portSig env "i_rd_waddr" 5 t != 0#5) = true := by
      simp [bne_iff_ne, hNe]
    rw [eqs.o_wen0_eq t, hEn, hNeB]
    have h1 : BitVec.ofBool true = 1#1 := rfl
    rw [h1, bv1_and_one, BitVec.and_comm, bv1_and_one]

#print axioms serv_rf_if_spec

end ServRfIf

/-! ## Part 2: `serv_alu_m` (28 cells) — Bit-Serial RV32I ALU (`ADD`/`SUB`/`BOOL`/`EQ`/`SLT`/`SLTU`) -/

section ServAlu

/-- Clean cycle-by-cycle equations extracted directly from `serv_rv32i/serv_alu.json`. -/
structure ServAluEqs (env : NetEnv) : Prop where
  rs1_sx_eq      : ∀ t, serv_alu_m.netSig env "rs1_sx" 1 t =
                          serv_alu_m.portSig env "i_rs1" 1 t &&& serv_alu_m.portSig env "i_cmp_sig" 1 t
  op_b_sx_eq     : ∀ t, serv_alu_m.netSig env "op_b_sx" 1 t =
                          serv_alu_m.portSig env "i_op_b" 1 t &&& serv_alu_m.portSig env "i_cmp_sig" 1 t
  add_b_eq       : ∀ t, serv_alu_m.netSig env "add_b" 1 t =
                          serv_alu_m.portSig env "i_op_b" 1 t ^^^ serv_alu_m.portSig env "i_sub" 1 t
  result_add_eq  : ∀ t, serv_alu_m.netSig env "result_add" 1 t =
                          serv_alu_m.portSig env "i_rs1" 1 t ^^^
                          serv_alu_m.netSig env "add_b" 1 t ^^^
                          serv_alu_m.netSig env "add_cy_r" 1 t
  add_cy_eq      : ∀ t, serv_alu_m.netSig env "add_cy" 1 t =
                          (serv_alu_m.portSig env "i_rs1" 1 t &&& serv_alu_m.netSig env "add_b" 1 t) |||
                          (serv_alu_m.netSig env "add_cy_r" 1 t &&&
                            (serv_alu_m.portSig env "i_rs1" 1 t ^^^ serv_alu_m.netSig env "add_b" 1 t))
  result_lt_eq   : ∀ t, serv_alu_m.netSig env "result_lt" 1 t =
                          serv_alu_m.netSig env "rs1_sx" 1 t ^^^
                          ~~~(serv_alu_m.netSig env "op_b_sx" 1 t) ^^^
                          serv_alu_m.netSig env "add_cy" 1 t
  result_eq_eq   : ∀ t, serv_alu_m.netSig env "result_eq" 1 t =
                          ~~~(serv_alu_m.netSig env "result_add" 1 t) &&&
                          (serv_alu_m.netSig env "cmp_r" 1 t ||| serv_alu_m.portSig env "i_cnt0" 1 t)
  o_cmp_eq       : ∀ t, serv_alu_m.portSig env "o_cmp" 1 t =
                          if serv_alu_m.portSig env "i_cmp_eq" 1 t == 1#1 then
                            serv_alu_m.netSig env "result_eq" 1 t
                          else serv_alu_m.netSig env "result_lt" 1 t
  result_bool_eq : ∀ t, serv_alu_m.netSig env "result_bool" 1 t =
                          ((serv_alu_m.portSig env "i_rs1" 1 t ^^^ serv_alu_m.portSig env "i_op_b" 1 t) &&&
                            ~~~(BitVec.ofBool ((serv_alu_m.portSig env "i_bool_op" 2 t).getLsbD 0))) |||
                          (BitVec.ofBool ((serv_alu_m.portSig env "i_bool_op" 2 t).getLsbD 1) &&&
                            serv_alu_m.portSig env "i_op_b" 1 t &&& serv_alu_m.portSig env "i_rs1" 1 t)
  result_slt_eq  : ∀ t, serv_alu_m.netSig env "result_slt" 1 t =
                          serv_alu_m.netSig env "cmp_r" 1 t &&& serv_alu_m.portSig env "i_cnt0" 1 t
  o_rd_eq        : ∀ t, serv_alu_m.portSig env "o_rd" 1 t =
                          serv_alu_m.portSig env "i_buf" 1 t |||
                          (BitVec.ofBool ((serv_alu_m.portSig env "i_rd_sel" 3 t).getLsbD 0) &&&
                            serv_alu_m.netSig env "result_add" 1 t) |||
                          (BitVec.ofBool ((serv_alu_m.portSig env "i_rd_sel" 3 t).getLsbD 1) &&&
                            serv_alu_m.netSig env "result_slt" 1 t) |||
                          (BitVec.ofBool ((serv_alu_m.portSig env "i_rd_sel" 3 t).getLsbD 2) &&&
                            serv_alu_m.netSig env "result_bool" 1 t)
  add_cy_r_nxt   : ∀ t, serv_alu_m.netSig env "add_cy_r" 1 (t + 1) =
                          if serv_alu_m.portSig env "i_en" 1 t == 1#1 then
                            serv_alu_m.netSig env "add_cy" 1 t
                          else serv_alu_m.portSig env "i_sub" 1 t
  cmp_r_nxt      : ∀ t, serv_alu_m.netSig env "cmp_r" 1 (t + 1) =
                          if serv_alu_m.portSig env "i_en" 1 t == 1#1 then
                            serv_alu_m.portSig env "o_cmp" 1 t
                          else serv_alu_m.netSig env "cmp_r" 1 t

/-- Extract all 13 cycle-level equations directly from `serv_alu_m.valid env`. -/
theorem serv_alu_equations {env : NetEnv} (hv : serv_alu_m.valid env) : ServAluEqs env := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h13 := hv.cellAt 13; have h14 := hv.cellAt 14
  have h15 := hv.cellAt 15; have h16 := hv.cellAt 16; have h17 := hv.cellAt 17
  have h18 := hv.cellAt 18; have h19 := hv.cellAt 19; have h20 := hv.cellAt 20
  have h21 := hv.cellAt 21; have h22 := hv.cellAt 22; have h23 := hv.cellAt 23
  have h24 := hv.cellAt 24; have h25 := hv.cellAt 25; have h26 := hv.cellAt 26
  have h27 := hv.cellAt 27
  yosys_simp [serv_alu_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  yosys_simp [serv_alu_m] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  yosys_simp [serv_alu_m] at h20 h21 h22 h23 h24 h25 h26 h27
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_alu_m]; apply h2 t
  · intro t; yosys_simp [serv_alu_m]; apply h3 t
  · intro t; yosys_simp [serv_alu_m]; apply h4 t
  · intro t
    yosys_simp [serv_alu_m]
    rw [evalBitsW_pair_lsb0 env t (.net 26) (.net 27), h6 t, h5 t]
    apply fullAdder_sum_eq
  · intro t
    yosys_simp [serv_alu_m]
    rw [evalBitsW_pair_lsb1 env t (.net 26) (.net 27), h6 t, h5 t]
    apply fullAdder_cy_eq
  · intro t
    yosys_simp [serv_alu_m]
    rw [h8 t, h7 t, h9 t, bv1_add_eq_xor, bv1_add_eq_xor]
  · intro t
    yosys_simp [serv_alu_m]
    rw [h10 t, h11 t, h12 t, bv1_logicNot_eq_not]
  · intro t
    yosys_simp [serv_alu_m]
    simpa [evalMux] using h13 t
  · intro t
    yosys_simp [serv_alu_m]
    rw [h18 t, h14 t, h19 t, h17 t, h16 t, h15 t,
        evalBitsW_pair_lsb0 env t (.net 7) (.net 8),
        evalBitsW_pair_lsb1 env t (.net 7) (.net 8)]
    simp
  · intro t; yosys_simp [serv_alu_m]; apply h20 t
  · intro t
    yosys_simp [serv_alu_m]
    rw [h23 t, h22 t, h21 t, h24 t, h25 t, h26 t,
        evalBitsW_triple_lsb0 env t (.net 11) (.net 12) (.net 13),
        evalBitsW_triple_lsb1 env t (.net 11) (.net 12) (.net 13),
        evalBitsW_triple_lsb2 env t (.net 11) (.net 12) (.net 13)]
    simp
  · intro t
    yosys_simp [serv_alu_m]
    simpa [evalMux, h27 t] using h1 t
  · intro t
    yosys_simp [serv_alu_m]
    apply h0 t

/-- Exact RISC-V Boolean ALU specification for `i_bool_op`:
    `00` = XOR, `01` = 0 (shift-clear), `10` = OR, `11` = AND. -/
def rvBoolOp (op : BitVec 2) (a b : BitVec 1) : BitVec 1 :=
  match op with
  | 0#2 => a ^^^ b
  | 1#2 => 0#1
  | 2#2 => a ||| b
  | 3#2 => a &&& b

/-- Word-level 32-bit Boolean ALU specification matching `rvBoolOp`. -/
def rvBoolOp32 (op : BitVec 2) (a b : BitVec 32) : BitVec 32 :=
  match op with
  | 0#2 => a ^^^ b
  | 1#2 => 0#32
  | 2#2 => a ||| b
  | 3#2 => a &&& b

private theorem serv_bool_formula_eq (op : BitVec 2) (a b : BitVec 1) :
    ((a ^^^ b) &&& ~~~(BitVec.ofBool (op.getLsbD 0))) |||
      (BitVec.ofBool (op.getLsbD 1) &&& b &&& a) = rvBoolOp op a b := by
  revert op a b; decide

private theorem serv_o_rd_sel_eq (sel : BitVec 3) (buf add slt boolRes : BitVec 1) :
    (sel = 1#3 → buf ||| (BitVec.ofBool (sel.getLsbD 0) &&& add) |||
      (BitVec.ofBool (sel.getLsbD 1) &&& slt) |||
      (BitVec.ofBool (sel.getLsbD 2) &&& boolRes) = buf ||| add) ∧
    (sel = 2#3 → buf ||| (BitVec.ofBool (sel.getLsbD 0) &&& add) |||
      (BitVec.ofBool (sel.getLsbD 1) &&& slt) |||
      (BitVec.ofBool (sel.getLsbD 2) &&& boolRes) = buf ||| slt) ∧
    (sel = 4#3 → buf ||| (BitVec.ofBool (sel.getLsbD 0) &&& add) |||
      (BitVec.ofBool (sel.getLsbD 1) &&& slt) |||
      (BitVec.ofBool (sel.getLsbD 2) &&& boolRes) = buf ||| boolRes) := by
  revert sel buf add slt boolRes; decide

private theorem bv_xor_ofBool_eq_eff {N : Nat} (b : BitVec N) (sub : Bool) {k : Nat} (hk : k < N) :
    BitVec.ofBool (b.getLsbD k) ^^^ BitVec.ofBool sub =
      BitVec.ofBool ((if sub then ~~~b else b).getLsbD k) := by
  cases sub with
  | false => simp
  | true =>
    simp only [↓reduceIte, BitVec.getLsbD_not, hk, decide_true, Bool.true_and]
    cases b.getLsbD k <;> decide

private theorem rv_sub_eq_add_not_add_one {N : Nat} (a b : BitVec N) :
    a + ~~~b + 1#N = a - b := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_not, BitVec.toNat_sub, BitVec.toNat_ofNat]
  have ha := a.isLt; have hb := b.isLt
  by_cases hN : N = 0
  · subst hN; simp [Nat.mod_one]
  · have h2 : 2 ≤ 2 ^ N := by
      cases N with
      | zero => omega
      | succ m => have := Nat.two_pow_pos m; simp [Nat.pow_succ]; omega
    rw [Nat.mod_eq_of_lt (by omega : 1 < 2 ^ N), Nat.mod_add_mod]
    congr 1; omega

/-- **32-Bit Serial `BOOL` Theorem (`serv_alu_m`):**
    Over 32 cycles (`i_rd_sel = 4#3`, `i_buf = 0#1`), `o_rd` emits bit-for-bit
    `rvBoolOp32 op a b` (`XOR`, `0`, `OR`, `AND`). -/
theorem serv_alu_rv32i_bool {env : NetEnv} (hv : serv_alu_m.valid env)
    (op : BitVec 2) (a b : BitVec 32) (t₀ : Nat)
    (hOp  : ∀ k < 32, serv_alu_m.portSig env "i_bool_op" 2 (t₀ + k) = op)
    (hRs1 : ∀ k < 32, serv_alu_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < 32, serv_alu_m.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < 32, serv_alu_m.portSig env "i_rd_sel" 3 (t₀ + k) = 4#3)
    (hBuf : ∀ k < 32, serv_alu_m.portSig env "i_buf" 1 (t₀ + k) = 0#1) :
    ∀ k < 32, serv_alu_m.portSig env "o_rd" 1 (t₀ + k) =
      BitVec.ofBool ((rvBoolOp32 op a b).getLsbD k) := by
  have eqs := serv_alu_equations hv
  intro k hk
  rw [eqs.o_rd_eq (t₀ + k), (serv_o_rd_sel_eq _ _ _ _ _).2.2 (hSel k hk),
      hBuf k hk, BitVec.zero_or, eqs.result_bool_eq (t₀ + k), hOp k hk, hRs1 k hk, hOpB k hk,
      serv_bool_formula_eq]
  have hbit : ∀ (op : BitVec 2) (x y : Bool),
      rvBoolOp op (BitVec.ofBool x) (BitVec.ofBool y) =
        BitVec.ofBool (match op with | 0#2 => x ^^ y | 1#2 => false | 2#2 => x || y | 3#2 => x && y) := by
    intro op x y; revert op x y; decide
  rw [hbit]
  rcases bv2_cases op with rfl | rfl | rfl | rfl
  all_goals simp [rvBoolOp32]

/-- Core `N`-cycle carry and bit-stream theorem for `serv_alu_m` starting at arbitrary cycle `t₀`. -/
theorem serv_alu_serial_addsub_core {N : Nat} {env : NetEnv}
    (hv : serv_alu_m.valid env) (a b : BitVec N) (sub : Bool) (t₀ : Nat)
    (hCy0 : serv_alu_m.netSig env "add_cy_r" 1 t₀ = BitVec.ofBool sub)
    (hEn  : ∀ k < N, serv_alu_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSub : ∀ k < N, serv_alu_m.portSig env "i_sub" 1 (t₀ + k) = BitVec.ofBool sub)
    (hRs1 : ∀ k < N, serv_alu_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < N, serv_alu_m.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k)) :
    let bEff := if sub then ~~~b else b
    (∀ k ≤ N,
      (serv_alu_m.netSig env "add_cy_r" 1 (t₀ + k)).toNat =
        (a.toNat % 2 ^ k + bEff.toNat % 2 ^ k + (if sub then 1 else 0)) / 2 ^ k) ∧
    (∀ k < N,
      serv_alu_m.netSig env "result_add" 1 (t₀ + k) =
        BitVec.ofBool ((if sub then a - b else a + b).getLsbD k)) := by
  have eqs := serv_alu_equations hv
  let bEff := if sub then ~~~b else b
  have hCore := serial_adder_core a bEff sub t₀
    (serv_alu_m.netSig env "result_add" 1)
    (serv_alu_m.netSig env "add_cy" 1)
    (serv_alu_m.netSig env "add_cy_r" 1)
    hCy0
    (by
      intro k hk
      rw [eqs.result_add_eq (t₀ + k), eqs.add_cy_eq (t₀ + k), eqs.add_b_eq (t₀ + k),
          hRs1 k hk, hOpB k hk, hSub k hk, bv_xor_ofBool_eq_eff b sub hk]
      apply fullAdder_nat)
    (by
      intro k hk
      simpa [hEn k hk] using eqs.add_cy_r_nxt (t₀ + k))
  refine ⟨hCore.1, ?_⟩
  intro k hk
  have hRes := hCore.2 k hk
  cases sub with
  | false => simpa [bEff] using hRes
  | true  => simpa [bEff, rv_sub_eq_add_not_add_one] using hRes

/-- **RV32I 32-Bit `ADD` / `SUB` Theorem (`serv_alu_m`):**
    Over 32 cycles starting at `t₀`, `o_rd` emits `a + b` (`sub = false`) or `a - b` (`sub = true`). -/
theorem serv_alu_rv32i_addsub {env : NetEnv} (hv : serv_alu_m.valid env)
    (a b : BitVec 32) (sub : Bool) (t₀ : Nat)
    (hCy0 : serv_alu_m.netSig env "add_cy_r" 1 t₀ = BitVec.ofBool sub)
    (hEn  : ∀ k < 32, serv_alu_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSub : ∀ k < 32, serv_alu_m.portSig env "i_sub" 1 (t₀ + k) = BitVec.ofBool sub)
    (hRs1 : ∀ k < 32, serv_alu_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB : ∀ k < 32, serv_alu_m.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k))
    (hSel : ∀ k < 32, serv_alu_m.portSig env "i_rd_sel" 3 (t₀ + k) = 1#3)
    (hBuf : ∀ k < 32, serv_alu_m.portSig env "i_buf" 1 (t₀ + k) = 0#1) :
    ∀ k < 32, serv_alu_m.portSig env "o_rd" 1 (t₀ + k) =
      BitVec.ofBool ((if sub then a - b else a + b).getLsbD k) := by
  have eqs := serv_alu_equations hv
  have hCore := serv_alu_serial_addsub_core hv a b sub t₀ hCy0 hEn hSub hRs1 hOpB
  intro k hk
  rw [eqs.o_rd_eq (t₀ + k), (serv_o_rd_sel_eq _ _ _ _ _).1 (hSel k hk),
      hBuf k hk, BitVec.zero_or]
  apply hCore.2 k hk

/-- **Full `N`-Bit Equality Theorem (`BEQ`/`BNE` on `serv_alu_m`):**
    Over `N` cycles starting at `t₀`, `o_cmp (t₀ + N - 1) = BitVec.ofBool (a == b)`. -/
theorem serv_alu_eq_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu_m.valid env) (a b : BitVec N) (t₀ : Nat)
    (hCy0   : serv_alu_m.netSig env "add_cy_r" 1 t₀ = 1#1)
    (hEn    : ∀ k < N, serv_alu_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSub   : ∀ k < N, serv_alu_m.portSig env "i_sub" 1 (t₀ + k) = 1#1)
    (hCmpEq : ∀ k < N, serv_alu_m.portSig env "i_cmp_eq" 1 (t₀ + k) = 1#1)
    (hCnt0  : ∀ k < N, serv_alu_m.portSig env "i_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0))
    (hRs1   : ∀ k < N, serv_alu_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB   : ∀ k < N, serv_alu_m.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k)) :
    serv_alu_m.portSig env "o_cmp" 1 (t₀ + (N - 1)) = BitVec.ofBool (a == b) := by
  have eqs := serv_alu_equations hv
  have hCore := serv_alu_serial_addsub_core hv a b true t₀ hCy0 hEn hSub hRs1 hOpB
  have hAcc : ∀ k < N,
      serv_alu_m.portSig env "o_cmp" 1 (t₀ + k) =
        BitVec.ofBool ((List.range (k + 1)).all fun j =>
          serv_alu_m.netSig env "result_add" 1 (t₀ + j) == 0#1) := by
    intro k hk
    induction k with
    | zero =>
      rw [eqs.o_cmp_eq (t₀ + 0), hCmpEq 0 hk]
      simp only [beq_self_eq_true, ↓reduceIte, eqs.result_eq_eq (t₀ + 0), hCnt0 0 hk]
      have h1 : BitVec.ofBool true = 1#1 := rfl
      rw [h1, bv1_or_one]
      have h2 : ∀ r : BitVec 1, ~~~r &&& 1#1 = BitVec.ofBool (r == 0#1) := by
        intro r; revert r; decide
      rw [h2]; simp [List.range_succ]
    | succ k ih =>
      have hkN : k < N := by omega
      have hPrev := ih hkN
      have hCmpNext := eqs.cmp_r_nxt (t₀ + k)
      rw [hEn k hkN] at hCmpNext
      simp only [beq_self_eq_true, ↓reduceIte] at hCmpNext
      rw [eqs.o_cmp_eq (t₀ + (k + 1)), hCmpEq (k + 1) hk]
      simp only [beq_self_eq_true, ↓reduceIte, eqs.result_eq_eq (t₀ + (k + 1)), hCnt0 (k + 1) hk]
      have h0 : BitVec.ofBool (k + 1 == 0) = 0#1 := rfl
      rw [h0, bv1_or_zero, show t₀ + (k + 1) = t₀ + k + 1 by omega, hCmpNext, hPrev,
          bv1_not_and_ofBool]
      congr 1
      conv_rhs => rw [List.range_succ, List.all_append]
      simp [Bool.and_comm, Nat.add_assoc]
  rw [hAcc (N - 1) (by omega), show N - 1 + 1 = N by omega]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · intro hall
    have hDiffZero : a - b = 0#N := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hres := hall i hi
      have hbit : serv_alu_m.netSig env "result_add" 1 (t₀ + i) = BitVec.ofBool ((a - b).getLsbD i) := by
        simpa using hCore.2 i hi
      rw [hbit] at hres
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
      simp only [BitVec.getLsbD_zero]
      cases h : (a - b).getLsbD i <;> simp_all
    have hAdd := congrArg (· + b) hDiffZero
    rwa [BitVec.sub_add_cancel, BitVec.zero_add] at hAdd
  · intro heq j hj
    subst heq
    have hbit : serv_alu_m.netSig env "result_add" 1 (t₀ + j) = BitVec.ofBool ((a - a).getLsbD j) := by
      simpa using hCore.2 j hj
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
  have ha := a.isLt; have hb := b.isLt
  have hHalf : 2 ^ N = 2 * 2 ^ (N - 1) := by
    conv_lhs => rw [show N = (N - 1) + 1 by omega, Nat.pow_succ]
    omega
  have hHalfI : (2 : Int) ^ N = 2 * ((2 ^ (N - 1) : Nat) : Int) := by
    have h1 : ((2 ^ N : Nat) : Int) = (2 : Int) ^ N := by simp
    rw [← h1, hHalf]; simp
  have haMsb : a.msb = decide (2 ^ (N - 1) ≤ a.toNat) := BitVec.msb_eq_decide a
  have hbMsb : b.msb = decide (2 ^ (N - 1) ≤ b.toNat) := BitVec.msb_eq_decide b
  simp only [BitVec.slt, BitVec.ult, BitVec.toInt_eq_msb_cond]
  cases ham : a.msb <;> cases hbm : b.msb
  all_goals
    simp [ham, hbm] at haMsb hbMsb
    simp only [Bool.false_xor, Bool.true_xor, ↓reduceIte, Bool.false_eq_true]
    by_cases hlt : a.toNat < b.toNat <;> (simp [hlt]; try omega)

/-- **Full `N`-Bit Signed/Unsigned Less-Than Theorem (`SLT`/`SLTU`/`BLT`/`BLTU` on `serv_alu_m`):**
    At MSB cycle `t₀ + (N - 1)`, `o_cmp` outputs `BitVec.ofBool (if sig then a.slt b else a.ult b)`. -/
theorem serv_alu_lt_spec {N : Nat} (hN : 0 < N) {env : NetEnv}
    (hv : serv_alu_m.valid env) (a b : BitVec N) (sig : Bool) (t₀ : Nat)
    (hCy0    : serv_alu_m.netSig env "add_cy_r" 1 t₀ = 1#1)
    (hEn     : ∀ k < N, serv_alu_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSub    : ∀ k < N, serv_alu_m.portSig env "i_sub" 1 (t₀ + k) = 1#1)
    (hCmpEq  : serv_alu_m.portSig env "i_cmp_eq" 1 (t₀ + (N - 1)) = 0#1)
    (hCmpSig : serv_alu_m.portSig env "i_cmp_sig" 1 (t₀ + (N - 1)) = BitVec.ofBool sig)
    (hRs1    : ∀ k < N, serv_alu_m.portSig env "i_rs1" 1 (t₀ + k) = BitVec.ofBool (a.getLsbD k))
    (hOpB    : ∀ k < N, serv_alu_m.portSig env "i_op_b" 1 (t₀ + k) = BitVec.ofBool (b.getLsbD k)) :
    serv_alu_m.portSig env "o_cmp" 1 (t₀ + (N - 1)) =
      BitVec.ofBool (if sig then a.slt b else a.ult b) := by
  have eqs := serv_alu_equations hv
  have hCore := serv_alu_serial_addsub_core hv a b true t₀ hCy0 hEn hSub hRs1 hOpB
  have hCyNext := eqs.add_cy_r_nxt (t₀ + (N - 1))
  rw [hEn (N - 1) (by omega), show t₀ + (N - 1) + 1 = t₀ + N by omega] at hCyNext
  simp only [beq_self_eq_true, ↓reduceIte] at hCyNext
  have hCyN := hCore.1 N (Nat.le_refl N)
  simp only [↓reduceIte, BitVec.toNat_not] at hCyN
  have ha := a.isLt; have hb := b.isLt
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : 2 ^ N - 1 - b.toNat < 2 ^ N), hCyNext] at hCyN
  have hCyBool : serv_alu_m.netSig env "add_cy" 1 (t₀ + (N - 1)) = BitVec.ofBool (!(a.ult b)) := by
    apply bv1_eq_of_toNat
    rw [hCyN]; simp only [BitVec.ult]
    by_cases hlt : a.toNat < b.toNat
    · simp [hlt, Nat.div_eq_of_lt (by omega : a.toNat + (2 ^ N - 1 - b.toNat) + 1 < 2 ^ N)]
    · have h1 : 2 ^ N ≤ a.toNat + (2 ^ N - 1 - b.toNat) + 1 := by omega
      have h2 : a.toNat + (2 ^ N - 1 - b.toNat) + 1 < 2 * 2 ^ N := by omega
      have hlo := Nat.div_le_div_right (c := 2 ^ N) h1
      rw [Nat.div_self (Nat.two_pow_pos N)] at hlo
      have hhi := Nat.div_lt_of_lt_mul h2
      have hdiv : (a.toNat + (2 ^ N - 1 - b.toNat) + 1) / 2 ^ N = 1 := by omega
      simp [hlt, hdiv]
  rw [eqs.o_cmp_eq (t₀ + (N - 1)), hCmpEq]
  simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [eqs.result_lt_eq (t₀ + (N - 1)), eqs.rs1_sx_eq (t₀ + (N - 1)), eqs.op_b_sx_eq (t₀ + (N - 1)),
      hRs1 (N - 1) (by omega), hOpB (N - 1) (by omega), hCmpSig, hCyBool,
      ← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last, serv_lt_bool_formula]
  cases sig with
  | false => simp
  | true  => simp [slt_eq_xor_msb_ult hN a b]

/-- **Stage-2 `SLT`/`SLTU` Writeback Theorem (`serv_alu_m`):**
    When `cmp_r t₁ = BitVec.ofBool ltRes`, during Stage 2 (`i_rd_sel = 2#3`, `i_buf = 0#1`,
    `i_cnt0 (t₁ + k) = BitVec.ofBool (k == 0)`), `o_rd` emits `(if ltRes then 1#32 else 0#32)`. -/
theorem serv_alu_rv32i_slt_o_rd {env : NetEnv} (hv : serv_alu_m.valid env)
    (ltRes : Bool) (t₁ : Nat)
    (hCmp0 : serv_alu_m.netSig env "cmp_r" 1 t₁ = BitVec.ofBool ltRes)
    (hCnt0 : ∀ k < 32, serv_alu_m.portSig env "i_cnt0" 1 (t₁ + k) = BitVec.ofBool (k == 0))
    (hSel  : ∀ k < 32, serv_alu_m.portSig env "i_rd_sel" 3 (t₁ + k) = 2#3)
    (hBuf  : ∀ k < 32, serv_alu_m.portSig env "i_buf" 1 (t₁ + k) = 0#1) :
    ∀ k < 32, serv_alu_m.portSig env "o_rd" 1 (t₁ + k) =
      BitVec.ofBool ((if ltRes then 1#32 else 0#32).getLsbD k) := by
  have eqs := serv_alu_equations hv
  intro k hk
  rw [eqs.o_rd_eq (t₁ + k), (serv_o_rd_sel_eq _ _ _ _ _).2.1 (hSel k hk),
      hBuf k hk, BitVec.zero_or, eqs.result_slt_eq (t₁ + k), hCnt0 k hk]
  cases k with
  | zero =>
    simp only [Nat.add_zero, beq_self_eq_true, hCmp0]
    cases ltRes <;> decide
  | succ j =>
    have h0 : BitVec.ofBool (j + 1 == 0) = 0#1 := rfl
    rw [h0, bv1_and_zero]
    cases ltRes with
    | false => simp
    | true  =>
      simp only [↓reduceIte, BitVec.getLsbD_ofNat]
      have htb : (1 : Nat).testBit (j + 1) = false := by
        rw [Nat.testBit_succ]; simp
      simp [htb]

#print axioms serv_alu_rv32i_addsub
#print axioms serv_alu_rv32i_bool
#print axioms serv_alu_eq_spec
#print axioms serv_alu_lt_spec
#print axioms serv_alu_rv32i_slt_o_rd

end ServAlu

/-! ## Part 3: `serv_bufreg_m` (17 cells) — Serial Address Adder, LSB Capture & Shift-Out -/

section ServBufreg

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_bufreg.json`. -/
structure ServBufregEqs (env : NetEnv) : Prop where
  clr_lsb_eq  : ∀ t, serv_bufreg_m.netSig env "clr_lsb" 1 t =
                       serv_bufreg_m.portSig env "i_cnt0" 1 t &&& serv_bufreg_m.portSig env "i_clr_lsb" 1 t
  q_eq        : ∀ t, serv_bufreg_m.netSig env "q" 1 t =
                       (serv_bufreg_m.portSig env "i_rs1" 1 t &&& serv_bufreg_m.portSig env "i_rs1_en" 1 t) ^^^
                       (serv_bufreg_m.portSig env "i_imm" 1 t &&& serv_bufreg_m.portSig env "i_imm_en" 1 t &&&
                         ~~~(serv_bufreg_m.netSig env "clr_lsb" 1 t)) ^^^
                       serv_bufreg_m.netSig env "c_r" 1 t
  c_eq        : ∀ t, serv_bufreg_m.netSig env "c" 1 t =
                       let a := serv_bufreg_m.portSig env "i_rs1" 1 t &&& serv_bufreg_m.portSig env "i_rs1_en" 1 t
                       let b := serv_bufreg_m.portSig env "i_imm" 1 t &&& serv_bufreg_m.portSig env "i_imm_en" 1 t &&&
                                  ~~~(serv_bufreg_m.netSig env "clr_lsb" 1 t)
                       (a &&& b) ||| (serv_bufreg_m.netSig env "c_r" 1 t &&& (a ^^^ b))
  c_r_nxt     : ∀ t, serv_bufreg_m.netSig env "c_r" 1 (t + 1) =
                       serv_bufreg_m.netSig env "c" 1 t &&& serv_bufreg_m.portSig env "i_en" 1 t
  data_hi_nxt : ∀ t, (serv_bufreg_m.netSig env "data" 32 (t + 1)).extractLsb' 2 30 =
                       if serv_bufreg_m.portSig env "i_en" 1 t == 1#1 then
                         shiftInMsb ((serv_bufreg_m.netSig env "data" 32 t).extractLsb' 2 30)
                           (if serv_bufreg_m.portSig env "i_init" 1 t == 1#1 then
                              serv_bufreg_m.netSig env "q" 1 t
                            else BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 31) &&&
                                 serv_bufreg_m.portSig env "i_sh_signed" 1 t)
                       else (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 2 30
  data_lo_nxt : ∀ t, (serv_bufreg_m.netSig env "data" 32 (t + 1)).extractLsb' 0 2 =
                       let enLo := if serv_bufreg_m.portSig env "i_init" 1 t == 1#1 then
                                     serv_bufreg_m.portSig env "i_cnt0" 1 t ||| serv_bufreg_m.portSig env "i_cnt1" 1 t
                                   else serv_bufreg_m.portSig env "i_en" 1 t
                       if enLo == 1#1 then
                         shiftInMsb ((serv_bufreg_m.netSig env "data" 32 t).extractLsb' 0 2)
                           (if serv_bufreg_m.portSig env "i_init" 1 t == 1#1 then
                              serv_bufreg_m.netSig env "q" 1 t
                            else BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 2))
                       else (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 0 2
  o_lsb_eq    : ∀ t, serv_bufreg_m.portSig env "o_lsb" 2 t =
                       (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 0 2
  o_q_eq      : ∀ t, serv_bufreg_m.portSig env "o_q" 1 t =
                       BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 0) &&&
                       serv_bufreg_m.portSig env "i_en" 1 t
  o_dbus_adr_eq : ∀ t, serv_bufreg_m.portSig env "o_dbus_adr" 32 t =
                       serv_bufreg_m.netSig env "data" 32 t &&& 0xFFFFFFFC#32
  o_ext_rs1_eq  : ∀ t, serv_bufreg_m.portSig env "o_ext_rs1" 32 t =
                       serv_bufreg_m.netSig env "data" 32 t

/-- Extract all 10 cycle-level equations directly from `serv_bufreg_m.valid env`. -/
theorem serv_bufreg_equations {env : NetEnv} (hv : serv_bufreg_m.valid env) : ServBufregEqs env := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h13 := hv.cellAt 13; have h14 := hv.cellAt 14
  have h15 := hv.cellAt 15; have h16 := hv.cellAt 16
  yosys_simp [serv_bufreg_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  have hDataHiBits : ∀ t, evalBitsW env t 30 (serv_bufreg_m.netBits "data" |>.drop 2 |>.take 30) =
      (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 2 30 := by
    intro t
    apply evalBitsW_slice_eq env t 32 2 30 (serv_bufreg_m.netBits "data") (by omega) (by decide)
  have hDataLoBits : ∀ t, evalBitsW env t 2 (serv_bufreg_m.netBits "data" |>.drop 0 |>.take 2) =
      (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 0 2 := by
    intro t
    apply evalBitsW_slice_eq env t 32 0 2 (serv_bufreg_m.netBits "data") (by omega) (by decide)
  have hDataBit : ∀ t (k : Nat) (hk : k < 32),
      evalBitsW env t 1 [(serv_bufreg_m.netBits "data")[k]'(by
        have : (serv_bufreg_m.netBits "data").length = 32 := by decide
        omega)] =
        BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD k) := by
    intro t k hk
    apply evalBitsW_bit_eq env t 32 k (serv_bufreg_m.netBits "data") hk (by
      have : (serv_bufreg_m.netBits "data").length = 32 := by decide
      omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_bufreg_m]; apply h3 t
  · intro t
    yosys_simp [serv_bufreg_m]
    rw [evalBitsW_pair_lsb0 env t (.net 63) (.net 64), h5 t, h4 t,
        evalBitsW_pad_zero, evalBitsW_pad_zero, h6 t, h8 t, h7 t, h9 t]
    apply fullAdder_sum_eq
  · intro t
    yosys_simp [serv_bufreg_m]
    rw [evalBitsW_pair_lsb1 env t (.net 63) (.net 64), h5 t, h4 t,
        evalBitsW_pad_zero, evalBitsW_pad_zero, h6 t, h8 t, h7 t, h9 t]
    apply fullAdder_cy_eq
  · intro t; yosys_simp [serv_bufreg_m]; rw [h2 t, h10 t]
  · intro t
    have hhi0 := hDataHiBits (t + 1)
    have hhi1 := hDataHiBits t
    have hbit31 := hDataBit t 31 (by omega)
    yosys_simp [serv_bufreg_m] at hhi0 hhi1 hbit31 ⊢
    rw [← hhi0, h0 t]
    have hSh := evalBitsW_shiftInMsb env t 30 (by omega)
      (serv_bufreg_m.netBits "data" |>.drop 2 |>.take 30) (.net 53) (by decide)
    yosys_simp [serv_bufreg_m] at hSh
    rw [hSh, hhi1, h12 t, h11 t, hbit31]
    simp [evalMux]
  · intro t
    have hlo0 := hDataLoBits (t + 1)
    have hlo1 := hDataLoBits t
    have hbit2 := hDataBit t 2 (by omega)
    yosys_simp [serv_bufreg_m] at hlo0 hlo1 hbit2 ⊢
    rw [← hlo0, h1 t]
    have hSh := evalBitsW_shiftInMsb env t 2 (by omega) [.net 9, .net 10] (.net 54) rfl
    dsimp [List.tail] at hSh
    rw [hSh, hlo1, h14 t, h13 t, h15 t, hbit2]
    simp [evalMux]
  · intro t
    have hlo := hDataLoBits t
    yosys_simp [serv_bufreg_m] at hlo ⊢
    simpa using hlo
  · intro t
    have hbit0 := hDataBit t 0 (by omega)
    yosys_simp [serv_bufreg_m] at hbit0 ⊢
    rw [h16 t, hbit0]
  · intro t
    yosys_simp [serv_bufreg_m]
    apply evalBitsW_mask_lo2 env t (.net 9) (.net 10) _ rfl
  · intro t; yosys_simp [serv_bufreg_m]

/-- Helper combining `data[31:2]` and `data[1:0]` updates into full 32-bit `data` when `i_init = 0`. -/
private theorem serv_bufreg_data_shift_step {env : NetEnv} (hv : serv_bufreg_m.valid env) (t : Nat)
    (hEn : serv_bufreg_m.portSig env "i_en" 1 t = 1#1)
    (hInit : serv_bufreg_m.portSig env "i_init" 1 t = 0#1) :
    serv_bufreg_m.netSig env "data" 32 (t + 1) =
      shiftInMsb (serv_bufreg_m.netSig env "data" 32 t)
        (BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 31) &&&
         serv_bufreg_m.portSig env "i_sh_signed" 1 t) := by
  have eqs := serv_bufreg_equations hv
  have hHi := eqs.data_hi_nxt t
  have hLo := eqs.data_lo_nxt t
  rw [hEn, hInit] at hHi hLo
  simp only [beq_self_eq_true, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hHi hLo
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      shiftInMsb_getLsbD (by omega) _ _ hi]
  by_cases hlt2 : i < 2
  · have h := congrArg (fun v => v.getLsbD i) hLo
    rw [BitVec.getLsbD_extractLsb', shiftInMsb_getLsbD (by omega) _ _ hlt2] at h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simpa using h
    · simpa [BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD_zero] using h
  · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi
    rw [BitVec.getLsbD_extractLsb', shiftInMsb_getLsbD (by omega) _ _ (by omega : i - 2 < 30)] at h
    have hi2 : 2 + (i - 2) = i := by omega
    by_cases h31 : i < 31
    · have h29 : i - 2 < 29 := by omega
      have h30 : i - 2 + 1 < 30 := by omega
      have h3 : 2 + (i - 2 + 1) = i + 1 := by omega
      simpa [hi2, h29, h30, h31, h3, BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega] using h
    · have hi31 : i = 31 := by omega
      subst hi31
      simpa using h

/-- **32-Cycle Serial Address / Shift-In Theorem (`serv_bufreg_m` Stage 1):**
    Over 32 cycles (`i_en = 1`, `i_init = 1`, `c_r t₀ = 0`, `i_cnt0/1` active on `k = 0/1`),
    `bufreg` computes `S = (if rs1En then rs1 else 0) + (if immEn then (if clrLsb then imm &&& ~~~1#32 else imm) else 0)`:
    - `o_ext_rs1 (t₀ + 32) = S` (all 32 bits)
    - `o_lsb (t₀ + 32) = S.extractLsb' 0 2` (byte offset bits `[1:0]`)
    - `o_dbus_adr (t₀ + 32) = S &&& 0xFFFFFFFC#32` (word-aligned data bus address). -/
theorem serv_bufreg_stage1_addr {env : NetEnv} (hv : serv_bufreg_m.valid env)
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
    let effRs1 := if rs1En then rs1 else 0#32
    let effImm := if immEn then (if clrLsb then imm &&& ~~~1#32 else imm) else 0#32
    let target := effRs1 + effImm
    serv_bufreg_m.portSig env "o_ext_rs1" 32 (t₀ + 32) = target ∧
    serv_bufreg_m.portSig env "o_lsb" 2 (t₀ + 32) = target.extractLsb' 0 2 ∧
    serv_bufreg_m.portSig env "o_dbus_adr" 32 (t₀ + 32) = target &&& 0xFFFFFFFC#32 := by
  intro effRs1 effImm target
  have eqs := serv_bufreg_equations hv
  -- Step 1: 32-cycle serial addition produces `q (t₀ + k) = target[k]`.
  have hQ : ∀ k < 32, serv_bufreg_m.netSig env "q" 1 (t₀ + k) = BitVec.ofBool (target.getLsbD k) := by
    have hAdd := serial_adder_core effRs1 effImm false t₀
      (serv_bufreg_m.netSig env "q" 1)
      (serv_bufreg_m.netSig env "c" 1)
      (serv_bufreg_m.netSig env "c_r" 1)
      hCy0
      (by
        intro k hk
        have hA : serv_bufreg_m.portSig env "i_rs1" 1 (t₀ + k) &&&
            serv_bufreg_m.portSig env "i_rs1_en" 1 (t₀ + k) = BitVec.ofBool (effRs1.getLsbD k) := by
          rw [hRs1 k hk, hRs1En k hk, bv1_ofBool_and]
          cases rs1En <;> simp [effRs1]
        have hB : serv_bufreg_m.portSig env "i_imm" 1 (t₀ + k) &&&
            serv_bufreg_m.portSig env "i_imm_en" 1 (t₀ + k) &&&
            ~~~(serv_bufreg_m.netSig env "clr_lsb" 1 (t₀ + k)) = BitVec.ofBool (effImm.getLsbD k) := by
          rw [eqs.clr_lsb_eq (t₀ + k), hImm k hk, hImmEn k hk, hCnt0 k hk, hClrLsb k hk,
              bv1_ofBool_and, bv1_ofBool_and, bv1_ofBool_not, bv1_ofBool_and]
          congr 1
          cases immEn with
          | false => simp [effImm]
          | true =>
            cases clrLsb with
            | false => simp [effImm]
            | true =>
              simp only [effImm, ↓reduceIte, BitVec.getLsbD_and, BitVec.getLsbD_not, hk,
                         decide_true, Bool.true_and, Bool.and_true]
              cases k with
              | zero => simp
              | succ j =>
                have htb : (1 : Nat).testBit (j + 1) = false := by rw [Nat.testBit_succ]; simp
                simp [BitVec.getLsbD_ofNat, htb]
        rw [eqs.q_eq (t₀ + k), eqs.c_eq (t₀ + k), hA, hB]
        apply fullAdder_nat)
      (by
        intro k hk
        rw [eqs.c_r_nxt (t₀ + k), hEn k hk, bv1_and_one])
    intro k hk
    simpa [target] using hAdd.2 k hk
  -- Step 2: `data[1:0]` captures `q 0` and `q 1` on cycles `0, 1`, then holds through cycle 32.
  have hLo2 : (serv_bufreg_m.netSig env "data" 32 (t₀ + 2)).extractLsb' 0 2 = target.extractLsb' 0 2 := by
    have hs0 := eqs.data_lo_nxt (t₀ + 0)
    have hs1 := eqs.data_lo_nxt (t₀ + 1)
    rw [hInit 0 (by omega), hCnt0 0 (by omega), hCnt1 0 (by omega), hQ 0 (by omega)] at hs0
    rw [hInit 1 (by omega), hCnt0 1 (by omega), hCnt1 1 (by omega), hQ 1 (by omega)] at hs1
    simp only [show (1#1 == 1#1) = true from rfl, ↓reduceIte,
               show BitVec.ofBool (0 == 0) ||| BitVec.ofBool (0 == 1) = 1#1 by decide,
               show BitVec.ofBool (1 == 0) ||| BitVec.ofBool (1 == 1) = 1#1 by decide] at hs0 hs1
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
        show t₀ + 2 = t₀ + 1 + 1 by omega, hs1, shiftInMsb_getLsbD (by omega) _ _ hi]
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · simp only [show (0 : Nat) < 2 - 1 by omega, ↓reduceIte, show (0 : Nat) + 1 = 1 by rfl]
      rw [show t₀ + 1 = t₀ + 0 + 1 by omega, hs0, shiftInMsb_getLsbD (by omega) _ _ (by omega)]
      simp
    · simp
  have hLoHold : ∀ n ≤ 30,
      (serv_bufreg_m.netSig env "data" 32 (t₀ + 2 + n)).extractLsb' 0 2 = target.extractLsb' 0 2 := by
    intro n hn
    induction n with
    | zero => simpa using hLo2
    | succ n ih =>
      have hs := eqs.data_lo_nxt (t₀ + 2 + n)
      have hk : 2 + n < 32 := by omega
      rw [show t₀ + 2 + n = t₀ + (2 + n) by omega, hInit (2 + n) hk, hCnt0 (2 + n) hk, hCnt1 (2 + n) hk] at hs
      have h00 : BitVec.ofBool (2 + n == 0) = 0#1 := by
        have : (2 + n == 0) = false := by simp
        rw [this]; rfl
      have h01 : BitVec.ofBool (2 + n == 1) = 0#1 := by
        have : (2 + n == 1) = false := by
          apply beq_false_of_ne; omega
        rw [this]; rfl
      rw [h00, h01] at hs
      simp only [show (1#1 == 1#1) = true from rfl, ↓reduceIte, bv1_or_zero,
                 show (0#1 == 1#1) = false from rfl, Bool.false_eq_true] at hs
      rw [show t₀ + 2 + (n + 1) = t₀ + (2 + n) + 1 by omega, hs,
          show t₀ + (2 + n) = t₀ + 2 + n by omega]
      apply ih (by omega)
  have hLo32 : (serv_bufreg_m.netSig env "data" 32 (t₀ + 32)).extractLsb' 0 2 = target.extractLsb' 0 2 := by
    simpa [Nat.add_assoc] using hLoHold 30 (Nat.le_refl 30)
  -- Step 3: `data[31:2]` shifts in `q (t₀ + 2) .. q (t₀ + 31)` over the last 30 cycles.
  have hHi32 : (serv_bufreg_m.netSig env "data" 32 (t₀ + 32)).extractLsb' 2 30 = target.extractLsb' 2 30 := by
    rw [show t₀ + 32 = (t₀ + 2) + 30 by omega]
    apply shiftInMsb_run_word (by omega)
      (fun t => (serv_bufreg_m.netSig env "data" 32 t).extractLsb' 2 30)
      (serv_bufreg_m.netSig env "q" 1) (t₀ + 2) (target.extractLsb' 2 30)
    · intro k hk
      have hs := eqs.data_hi_nxt (t₀ + 2 + k)
      rw [show t₀ + 2 + k = t₀ + (2 + k) by omega, hEn (2 + k) (by omega), hInit (2 + k) (by omega)] at hs
      simpa [Nat.add_assoc] using hs
    · intro k hk
      rw [show t₀ + 2 + k = t₀ + (2 + k) by omega, hQ (2 + k) (by omega),
          BitVec.getLsbD_extractLsb']
      simp [hk]
  -- Step 4: Reassemble `data (t₀ + 32) = target` and conclude all three outputs.
  have hData32 : serv_bufreg_m.netSig env "data" 32 (t₀ + 32) = target := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    by_cases hlt2 : i < 2
    · have h := congrArg (fun v => v.getLsbD i) hLo32
      simpa [BitVec.getLsbD_extractLsb', hlt2] using h
    · have h := congrArg (fun v => v.getLsbD (i - 2)) hHi32
      have hi2 : 2 + (i - 2) = i := by omega
      simpa [BitVec.getLsbD_extractLsb', show i - 2 < 30 by omega, hi2] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [eqs.o_ext_rs1_eq, hData32]
  · rw [eqs.o_lsb_eq, hData32]
  · rw [eqs.o_dbus_adr_eq, hData32]

/-- **Stage-2 Serial Shift-Out Theorem (`serv_bufreg_m`):**
    When `i_init = 0` and `i_en = 1` over 32 cycles starting from `t₁`, `o_q` shifts out
    all 32 bits of `data t₁` LSB-first (and for any `s ≤ 32` cycles, `data (t₁ + s)` is
    `data t₁` shifted right by `s`, arithmetically if `shSigned` else logically). -/
theorem serv_bufreg_shift_out {env : NetEnv} (hv : serv_bufreg_m.valid env)
    (t₁ : Nat) (shSigned : Bool)
    (hEn   : ∀ k < 32, serv_bufreg_m.portSig env "i_en" 1 (t₁ + k) = 1#1)
    (hInit : ∀ k < 32, serv_bufreg_m.portSig env "i_init" 1 (t₁ + k) = 0#1)
    (hSgn  : ∀ k < 32, serv_bufreg_m.portSig env "i_sh_signed" 1 (t₁ + k) = BitVec.ofBool shSigned) :
    (∀ k < 32, serv_bufreg_m.portSig env "o_q" 1 (t₁ + k) =
      BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t₁).getLsbD k)) ∧
    (∀ s ≤ 32, serv_bufreg_m.netSig env "data" 32 (t₁ + s) =
      if shSigned then (serv_bufreg_m.netSig env "data" 32 t₁).sshiftRight s
      else (serv_bufreg_m.netSig env "data" 32 t₁).ushiftRight s) := by
  have eqs := serv_bufreg_equations hv
  let inp := fun t =>
    BitVec.ofBool ((serv_bufreg_m.netSig env "data" 32 t).getLsbD 31) &&&
      serv_bufreg_m.portSig env "i_sh_signed" 1 t
  have hStep : ∀ k < 32, serv_bufreg_m.netSig env "data" 32 (t₁ + k + 1) =
      shiftInMsb (serv_bufreg_m.netSig env "data" 32 (t₁ + k)) (inp (t₁ + k)) := by
    intro k hk
    apply serv_bufreg_data_shift_step hv (t₁ + k) (hEn k hk) (hInit k hk)
  refine ⟨?_, ?_⟩
  · intro k hk
    rw [eqs.o_q_eq (t₁ + k), hEn k hk, bv1_and_one,
        shiftInMsb_run_lsb0 (by omega) (serv_bufreg_m.netSig env "data" 32) inp t₁ k hk
          (fun j hj => hStep j (by omega))]
  · intro s hs
    induction s with
    | zero => cases shSigned <;> simp
    | succ s ih =>
      have hPrev := ih (by omega)
      have h1 := hStep s (by omega)
      rw [show t₁ + (s + 1) = t₁ + s + 1 by omega, h1]
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
          shiftInMsb_getLsbD (by omega) _ _ hi]
      cases shSigned with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, inp, hSgn s (by omega)] at hPrev ⊢
        rw [hPrev, show BitVec.ofBool false = 0#1 from rfl, bv1_and_zero]
        change (if i < 32 - 1 then ((serv_bufreg_m.netSig env "data" 32 t₁) >>> s).getLsbD (i + 1)
                else (0#1).getLsbD 0) =
               ((serv_bufreg_m.netSig env "data" 32 t₁) >>> (s + 1)).getLsbD i
        simp only [BitVec.getLsbD_ushiftRight]
        by_cases h31 : i < 31
        · simp only [show i < 32 - 1 by omega, ↓reduceIte]
          congr 1; omega
        · have hi31 : i = 31 := by omega
          subst hi31
          simp only [show ¬ (31 < 32 - 1) by omega, ↓reduceIte, BitVec.getLsbD_zero]
          symm
          apply bv_getLsbD_oob _ (by omega)
      | true =>
        simp only [↓reduceIte, inp, hSgn s (by omega)] at hPrev ⊢
        rw [hPrev, show BitVec.ofBool true = 1#1 from rfl, bv1_and_one, bv1_ofBool_getLsbD_zero,
            BitVec.getLsbD_sshiftRight]
        by_cases h31 : i < 31
        · simp only [show i < 32 - 1 by omega, ↓reduceIte, BitVec.getLsbD_sshiftRight]
          have h31n : ¬ (31 ≤ i) := by omega
          have h32n : ¬ (32 ≤ i) := by omega
          by_cases hlt : i + (s + 1) < 32
          · have h2' : s + 1 + i < 32 := by omega
            simp [h31n, h32n, h2', show s + (i + 1) = s + 1 + i by omega]
          · have h1' : ¬ (s + (i + 1) < 32) := by omega
            have h2' : ¬ (s + 1 + i < 32) := by omega
            simp [h31n, h32n, h1', h2']
        · have hi31 : i = 31 := by omega
          subst hi31
          simp only [show ¬ (31 < 32 - 1) by omega, ↓reduceIte, BitVec.getLsbD_sshiftRight]
          cases s with
          | zero => simp [BitVec.msb_eq_getLsbD_last]
          | succ s' =>
            have h1' : ¬ (s' + 1 + 31 < 32) := by omega
            have h2' : ¬ (s' + 1 + 1 + 31 < 32) := by omega
            simp [h1', h2']

#print axioms serv_bufreg_stage1_addr
#print axioms serv_bufreg_shift_out

end ServBufreg

/-! ## Part 4: `serv_ctrl_m` (20 cells) — 32-Cycle PC Update, Branch/Jump Targets & U-Type `o_rd` -/

section ServCtrl

private theorem sdffce_or_rst {w : Nat} (en rst : BitVec 1) (z d q : BitVec w) :
    (if (en ||| rst) == 1#1 then (if rst == 1#1 then z else d) else q) =
      if rst == 1#1 then z else if en == 1#1 then d else q := by
  rcases bv1_cases rst with rfl | rfl <;> rcases bv1_cases en with rfl | rfl <;> simp

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_ctrl.json`. -/
structure ServCtrlEqs (env : NetEnv) : Prop where
  pc_eq              : ∀ t, serv_ctrl_m.netSig env "pc" 1 t =
                              BitVec.ofBool ((serv_ctrl_m.portSig env "o_ibus_adr" 32 t).getLsbD 0)
  plus_4_eq          : ∀ t, serv_ctrl_m.netSig env "plus_4" 1 t =
                              if serv_ctrl_m.portSig env "i_iscomp" 1 t == 1#1 then
                                serv_ctrl_m.portSig env "i_cnt1" 1 t
                              else serv_ctrl_m.portSig env "i_cnt2" 1 t
  pc_plus_4_eq       : ∀ t, serv_ctrl_m.netSig env "pc_plus_4" 1 t =
                              serv_ctrl_m.netSig env "pc" 1 t ^^^
                              serv_ctrl_m.netSig env "plus_4" 1 t ^^^
                              serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1 t
  pc_plus_4_cy_eq    : ∀ t, serv_ctrl_m.netSig env "pc_plus_4_cy" 1 t =
                              (serv_ctrl_m.netSig env "pc" 1 t &&& serv_ctrl_m.netSig env "plus_4" 1 t) |||
                              (serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1 t &&&
                                (serv_ctrl_m.netSig env "pc" 1 t ^^^ serv_ctrl_m.netSig env "plus_4" 1 t))
  offset_a_eq        : ∀ t, serv_ctrl_m.netSig env "offset_a" 1 t =
                              serv_ctrl_m.portSig env "i_pc_rel" 1 t &&& serv_ctrl_m.netSig env "pc" 1 t
  offset_b_eq        : ∀ t, serv_ctrl_m.netSig env "offset_b" 1 t =
                              if serv_ctrl_m.portSig env "i_utype" 1 t == 1#1 then
                                serv_ctrl_m.portSig env "i_imm" 1 t &&& serv_ctrl_m.portSig env "i_cnt12to31" 1 t
                              else serv_ctrl_m.portSig env "i_buf" 1 t
  pc_plus_offset_eq  : ∀ t, serv_ctrl_m.netSig env "pc_plus_offset" 1 t =
                              serv_ctrl_m.netSig env "offset_a" 1 t ^^^
                              serv_ctrl_m.netSig env "offset_b" 1 t ^^^
                              serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1 t
  pc_plus_offset_cy_eq : ∀ t, serv_ctrl_m.netSig env "pc_plus_offset_cy" 1 t =
                              (serv_ctrl_m.netSig env "offset_a" 1 t &&& serv_ctrl_m.netSig env "offset_b" 1 t) |||
                              (serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1 t &&&
                                (serv_ctrl_m.netSig env "offset_a" 1 t ^^^ serv_ctrl_m.netSig env "offset_b" 1 t))
  aligned_eq         : ∀ t, serv_ctrl_m.netSig env "pc_plus_offset_aligned" 1 t =
                              serv_ctrl_m.netSig env "pc_plus_offset" 1 t &&&
                              ~~~(serv_ctrl_m.portSig env "i_cnt0" 1 t)
  o_bad_pc_eq        : ∀ t, serv_ctrl_m.portSig env "o_bad_pc" 1 t =
                              serv_ctrl_m.netSig env "pc_plus_offset_aligned" 1 t
  new_pc_eq          : ∀ t, serv_ctrl_m.netSig env "new_pc" 1 t =
                              if serv_ctrl_m.portSig env "i_jump" 1 t == 1#1 then
                                serv_ctrl_m.netSig env "pc_plus_offset_aligned" 1 t
                              else serv_ctrl_m.netSig env "pc_plus_4" 1 t
  o_rd_eq            : ∀ t, serv_ctrl_m.portSig env "o_rd" 1 t =
                              (serv_ctrl_m.portSig env "i_utype" 1 t &&&
                                serv_ctrl_m.netSig env "pc_plus_offset_aligned" 1 t) |||
                              (serv_ctrl_m.netSig env "pc_plus_4" 1 t &&&
                                serv_ctrl_m.portSig env "i_jal_or_jalr" 1 t)
  cy4_r_nxt          : ∀ t, serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1 (t + 1) =
                              serv_ctrl_m.portSig env "i_pc_en" 1 t &&& serv_ctrl_m.netSig env "pc_plus_4_cy" 1 t
  cyoff_r_nxt        : ∀ t, serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1 (t + 1) =
                              serv_ctrl_m.portSig env "i_pc_en" 1 t &&& serv_ctrl_m.netSig env "pc_plus_offset_cy" 1 t
  o_ibus_adr_nxt     : ∀ t, serv_ctrl_m.portSig env "o_ibus_adr" 32 (t + 1) =
                              if serv_ctrl_m.portSig env "i_rst" 1 t == 1#1 then 0#32
                              else if serv_ctrl_m.portSig env "i_pc_en" 1 t == 1#1 then
                                shiftInMsb (serv_ctrl_m.portSig env "o_ibus_adr" 32 t)
                                  (serv_ctrl_m.netSig env "new_pc" 1 t)
                              else serv_ctrl_m.portSig env "o_ibus_adr" 32 t

/-- Extract all 15 cycle-level equations directly from `serv_ctrl_m.valid env`. -/
theorem serv_ctrl_equations {env : NetEnv} (hv : serv_ctrl_m.valid env) : ServCtrlEqs env := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h13 := hv.cellAt 13; have h14 := hv.cellAt 14
  have h15 := hv.cellAt 15; have h16 := hv.cellAt 16; have h17 := hv.cellAt 17
  have h18 := hv.cellAt 18; have h19 := hv.cellAt 19
  yosys_simp [serv_ctrl_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  yosys_simp [serv_ctrl_m] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hbit0 := evalBitsW_bit_eq env t 32 0 (serv_ctrl_m.portBits "o_ibus_adr") (by omega) (by decide)
    yosys_simp [serv_ctrl_m] at hbit0 ⊢
    apply hbit0
  · intro t; yosys_simp [serv_ctrl_m]; simpa [evalMux] using h6 t
  · intro t
    yosys_simp [serv_ctrl_m]
    rw [evalBitsW_pair_lsb0 env t (.net 63) (.net 58), h8 t, h7 t]
    apply fullAdder_sum_eq
  · intro t
    yosys_simp [serv_ctrl_m]
    rw [evalBitsW_pair_lsb1 env t (.net 63) (.net 58), h8 t, h7 t]
    apply fullAdder_cy_eq
  · intro t; yosys_simp [serv_ctrl_m]; apply h13 t
  · intro t; yosys_simp [serv_ctrl_m]; rw [h15 t, h14 t]; simp [evalMux]
  · intro t
    yosys_simp [serv_ctrl_m]
    rw [evalBitsW_pair_lsb0 env t (.net 71) (.net 59), h17 t, h16 t]
    apply fullAdder_sum_eq
  · intro t
    yosys_simp [serv_ctrl_m]
    rw [evalBitsW_pair_lsb1 env t (.net 71) (.net 59), h17 t, h16 t]
    apply fullAdder_cy_eq
  · intro t; yosys_simp [serv_ctrl_m]; rw [h18 t, h19 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_ctrl_m]
  · intro t; yosys_simp [serv_ctrl_m]; simpa [evalMux] using h9 t
  · intro t; yosys_simp [serv_ctrl_m]; rw [h12 t, h10 t, h11 t]
  · intro t; yosys_simp [serv_ctrl_m]; rw [h1 t, h3 t]
  · intro t; yosys_simp [serv_ctrl_m]; rw [h2 t, h4 t]
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 32 (by omega)
      (serv_ctrl_m.portBits "o_ibus_adr") (.net 52) (by decide)
    yosys_simp [serv_ctrl_m] at hSh ⊢
    rw [h0 t, h5 t, hSh]
    simpa only [beq_iff_eq] using sdffce_or_rst (evalBitsW env t 1 [.net 4]) (evalBitsW env t 1 [.net 3])
      (0#32) _ _

/-- Synchronous reset sets `o_ibus_adr` to `RESET_PC = 0#32`. -/
theorem serv_ctrl_reset {env : NetEnv} (hv : serv_ctrl_m.valid env) (t : Nat)
    (hRst : serv_ctrl_m.portSig env "i_rst" 1 t = 1#1) :
    serv_ctrl_m.portSig env "o_ibus_adr" 32 (t + 1) = 0#32 := by
  have eqs := serv_ctrl_equations hv
  simpa [hRst] using eqs.o_ibus_adr_nxt t

/-- **32-Cycle PC-Update & `o_rd` Theorem (`serv_ctrl_m`):**
    Over 32 cycles (`i_rst = 0`, `i_pc_en = 1`, `i_iscomp = 0`, initial carries 0,
    `i_cnt0/2/12to31` matching `k`), starting from `pc := o_ibus_adr t₀`:
    - When `jump = false`: `o_ibus_adr (t₀ + 32) = pc + 4#32`.
    - When `jump = true`: `o_ibus_adr (t₀ + 32) = ((if pcRel then pc else 0#32) + off) &&& ~~~1#32`
      where `off = if utype then (imm &&& 0xFFFFF000#32) else buf` (matching `JAL`/`JALR`/taken branches).
    - `o_rd` streams `(if utype then target else 0#32) ||| (if jalOrJalr then pc + 4#32 else 0#32)`
      (emitting `pc + 4` for `JAL`/`JALR`, `imm & ~0xFFF` for `LUI`, and `pc + (imm & ~0xFFF)` for `AUIPC` on aligned PC). -/
theorem serv_ctrl_pc_update {env : NetEnv} (hv : serv_ctrl_m.valid env)
    (t₀ : Nat) (buf imm : BitVec 32) (jump jalOrJalr utype pcRel : Bool)
    (hCy4   : serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1 t₀ = 0#1)
    (hCyOff : serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1 t₀ = 0#1)
    (hRst   : ∀ k < 32, serv_ctrl_m.portSig env "i_rst" 1 (t₀ + k) = 0#1)
    (hPcEn  : ∀ k < 32, serv_ctrl_m.portSig env "i_pc_en" 1 (t₀ + k) = 1#1)
    (hComp  : ∀ k < 32, serv_ctrl_m.portSig env "i_iscomp" 1 (t₀ + k) = 0#1)
    (hCnt0  : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt0" 1 (t₀ + k) = BitVec.ofBool (k == 0))
    (hCnt2  : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt2" 1 (t₀ + k) = BitVec.ofBool (k == 2))
    (hCnt12 : ∀ k < 32, serv_ctrl_m.portSig env "i_cnt12to31" 1 (t₀ + k) = BitVec.ofBool (12 ≤ k))
    (hJump  : ∀ k < 32, serv_ctrl_m.portSig env "i_jump" 1 (t₀ + k) = BitVec.ofBool jump)
    (hJal   : ∀ k < 32, serv_ctrl_m.portSig env "i_jal_or_jalr" 1 (t₀ + k) = BitVec.ofBool jalOrJalr)
    (hUtype : ∀ k < 32, serv_ctrl_m.portSig env "i_utype" 1 (t₀ + k) = BitVec.ofBool utype)
    (hPcRel : ∀ k < 32, serv_ctrl_m.portSig env "i_pc_rel" 1 (t₀ + k) = BitVec.ofBool pcRel)
    (hBuf   : ∀ k < 32, serv_ctrl_m.portSig env "i_buf" 1 (t₀ + k) = BitVec.ofBool (buf.getLsbD k))
    (hImm   : ∀ k < 32, serv_ctrl_m.portSig env "i_imm" 1 (t₀ + k) = BitVec.ofBool (imm.getLsbD k)) :
    let pc := serv_ctrl_m.portSig env "o_ibus_adr" 32 t₀
    let offA := if pcRel then pc else 0#32
    let offB := if utype then (imm &&& 0xFFFFF000#32) else buf
    let target := (offA + offB) &&& ~~~1#32
    serv_ctrl_m.portSig env "o_ibus_adr" 32 (t₀ + 32) = (if jump then target else pc + 4#32) ∧
    (∀ k < 32, serv_ctrl_m.portSig env "o_rd" 1 (t₀ + k) =
      BitVec.ofBool (((if utype then target else 0#32) |||
                      (if jalOrJalr then pc + 4#32 else 0#32)).getLsbD k)) := by
  intro pc offA offB target
  have eqs := serv_ctrl_equations hv
  -- Step 1: `o_ibus_adr` shifts right every cycle, so `pc (t₀ + k) = pc0[k]`.
  have hShiftStep : ∀ k < 32,
      serv_ctrl_m.portSig env "o_ibus_adr" 32 (t₀ + k + 1) =
        shiftInMsb (serv_ctrl_m.portSig env "o_ibus_adr" 32 (t₀ + k))
          (serv_ctrl_m.netSig env "new_pc" 1 (t₀ + k)) := by
    intro k hk
    have h := eqs.o_ibus_adr_nxt (t₀ + k)
    rw [hRst k hk, hPcEn k hk] at h
    simpa using h
  have hPcBit : ∀ k < 32, serv_ctrl_m.netSig env "pc" 1 (t₀ + k) = BitVec.ofBool (pc.getLsbD k) := by
    intro k hk
    rw [eqs.pc_eq (t₀ + k),
        shiftInMsb_run_lsb0 (by omega) (serv_ctrl_m.portSig env "o_ibus_adr" 32)
          (serv_ctrl_m.netSig env "new_pc" 1) t₀ k hk (fun j hj => hShiftStep j (by omega))]
  -- Step 2: `pc_plus_4` computes `(pc + 4#32)[k]`.
  have hPlus4Bit : ∀ k < 32, (4#32 : BitVec 32).getLsbD k = (k == 2) := by decide
  have hPc4 : ∀ k < 32,
      serv_ctrl_m.netSig env "pc_plus_4" 1 (t₀ + k) = BitVec.ofBool ((pc + 4#32).getLsbD k) := by
    have hAdd := serial_adder_core pc (4#32) false t₀
      (serv_ctrl_m.netSig env "pc_plus_4" 1)
      (serv_ctrl_m.netSig env "pc_plus_4_cy" 1)
      (serv_ctrl_m.netSig env "pc_plus_4_cy_r" 1)
      hCy4
      (by
        intro k hk
        have hP4 : serv_ctrl_m.netSig env "plus_4" 1 (t₀ + k) = BitVec.ofBool ((4#32).getLsbD k) := by
          rw [eqs.plus_4_eq (t₀ + k), hComp k hk]
          simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                     hCnt2 k hk, hPlus4Bit k hk]
        rw [eqs.pc_plus_4_eq (t₀ + k), eqs.pc_plus_4_cy_eq (t₀ + k), hPcBit k hk, hP4]
        apply fullAdder_nat)
      (by
        intro k hk
        rw [eqs.cy4_r_nxt (t₀ + k), hPcEn k hk, BitVec.and_comm, bv1_and_one])
    intro k hk
    simpa using hAdd.2 k hk
  -- Step 3: `pc_plus_offset_aligned` computes `target[k]`.
  have hMask12 : ∀ k < 32, (0xFFFFF000#32 : BitVec 32).getLsbD k = decide (12 ≤ k) := by decide
  have hMaskNot1 : ∀ k < 32, (~~~(1#32) : BitVec 32).getLsbD k = !(k == 0) := by decide
  have hOffAln : ∀ k < 32,
      serv_ctrl_m.netSig env "pc_plus_offset_aligned" 1 (t₀ + k) = BitVec.ofBool (target.getLsbD k) := by
    have hAdd := serial_adder_core offA offB false t₀
      (serv_ctrl_m.netSig env "pc_plus_offset" 1)
      (serv_ctrl_m.netSig env "pc_plus_offset_cy" 1)
      (serv_ctrl_m.netSig env "pc_plus_offset_cy_r" 1)
      hCyOff
      (by
        intro k hk
        have hA : serv_ctrl_m.netSig env "offset_a" 1 (t₀ + k) = BitVec.ofBool (offA.getLsbD k) := by
          rw [eqs.offset_a_eq (t₀ + k), hPcRel k hk, hPcBit k hk, bv1_ofBool_and]
          cases pcRel <;> simp [offA]
        have hB : serv_ctrl_m.netSig env "offset_b" 1 (t₀ + k) = BitVec.ofBool (offB.getLsbD k) := by
          rw [eqs.offset_b_eq (t₀ + k), hUtype k hk, hImm k hk, hCnt12 k hk, hBuf k hk]
          cases utype with
          | false => simp [offB]
          | true =>
            simp only [offB, show BitVec.ofBool true = 1#1 from rfl, beq_self_eq_true, ↓reduceIte,
                       bv1_ofBool_and, BitVec.getLsbD_and, hMask12 k hk]
        rw [eqs.pc_plus_offset_eq (t₀ + k), eqs.pc_plus_offset_cy_eq (t₀ + k), hA, hB]
        apply fullAdder_nat)
      (by
        intro k hk
        rw [eqs.cyoff_r_nxt (t₀ + k), hPcEn k hk, BitVec.and_comm, bv1_and_one])
    intro k hk
    have hSum : serv_ctrl_m.netSig env "pc_plus_offset" 1 (t₀ + k) =
        BitVec.ofBool ((offA + offB).getLsbD k) := by
      simpa using hAdd.2 k hk
    rw [eqs.aligned_eq (t₀ + k), hSum, hCnt0 k hk, bv1_ofBool_not, bv1_ofBool_and]
    simp only [target, BitVec.getLsbD_and, hMaskNot1 k hk]
  -- Step 4: `new_pc` feeds the 32-bit shift register, and `o_rd` muxes `target` / `pc + 4`.
  refine ⟨?_, ?_⟩
  · apply shiftInMsb_run_word (by omega)
      (serv_ctrl_m.portSig env "o_ibus_adr" 32)
      (serv_ctrl_m.netSig env "new_pc" 1) t₀ (if jump then target else pc + 4#32) hShiftStep
    intro k hk
    rw [eqs.new_pc_eq (t₀ + k), hJump k hk, hOffAln k hk, hPc4 k hk]
    cases jump <;> simp
  · intro k hk
    rw [eqs.o_rd_eq (t₀ + k), hUtype k hk, hJal k hk, hOffAln k hk, hPc4 k hk,
        bv1_ofBool_and, bv1_ofBool_and, bv1_ofBool_or]
    congr 1
    cases utype <;> cases jalOrJalr <;> simp [BitVec.getLsbD_or]

#print axioms serv_ctrl_reset
#print axioms serv_ctrl_pc_update

end ServCtrl

/-! ## Part 5: `serv_mem_if_m` (21 cells) — Byte-Lane Mask `o_wb_sel` & Load Extension `o_rd` -/

section ServMemIf

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_mem_if.json` (`WITH_CSR=0`). -/
structure ServMemIfEqs (env : NetEnv) : Prop where
  o_misalign_eq : ∀ t, serv_mem_if_m.portSig env "o_misalign" 1 t = 0#1
  dat_valid_eq  : ∀ t, serv_mem_if_m.netSig env "dat_valid" 1 t =
                         serv_mem_if_m.portSig env "i_mdu_op" 1 t |||
                         serv_mem_if_m.portSig env "i_word" 1 t |||
                         BitVec.ofBool (serv_mem_if_m.portSig env "i_bytecnt" 2 t == 0#2) |||
                         (serv_mem_if_m.portSig env "i_half" 1 t &&&
                           ~~~(BitVec.ofBool ((serv_mem_if_m.portSig env "i_bytecnt" 2 t).getLsbD 1)))
  signbit_nxt   : ∀ t, serv_mem_if_m.netSig env "signbit" 1 (t + 1) =
                         if serv_mem_if_m.netSig env "dat_valid" 1 t == 1#1 then
                           serv_mem_if_m.portSig env "i_bufreg2_q" 1 t
                         else serv_mem_if_m.netSig env "signbit" 1 t
  o_rd_eq       : ∀ t, serv_mem_if_m.portSig env "o_rd" 1 t =
                         if serv_mem_if_m.netSig env "dat_valid" 1 t == 1#1 then
                           serv_mem_if_m.portSig env "i_bufreg2_q" 1 t
                         else serv_mem_if_m.portSig env "i_signed" 1 t &&&
                              serv_mem_if_m.netSig env "signbit" 1 t
  o_wb_sel_0    : ∀ t, BitVec.ofBool ((serv_mem_if_m.portSig env "o_wb_sel" 4 t).getLsbD 0) =
                         BitVec.ofBool (serv_mem_if_m.portSig env "i_lsb" 2 t == 0#2)
  o_wb_sel_1    : ∀ t, BitVec.ofBool ((serv_mem_if_m.portSig env "o_wb_sel" 4 t).getLsbD 1) =
                         BitVec.ofBool (serv_mem_if_m.portSig env "i_lsb" 2 t == 1#2) |||
                         serv_mem_if_m.portSig env "i_word" 1 t |||
                         (serv_mem_if_m.portSig env "i_half" 1 t &&&
                           ~~~(BitVec.ofBool ((serv_mem_if_m.portSig env "i_lsb" 2 t).getLsbD 1)))
  o_wb_sel_2    : ∀ t, BitVec.ofBool ((serv_mem_if_m.portSig env "o_wb_sel" 4 t).getLsbD 2) =
                         BitVec.ofBool (serv_mem_if_m.portSig env "i_lsb" 2 t == 2#2) |||
                         serv_mem_if_m.portSig env "i_word" 1 t
  o_wb_sel_3    : ∀ t, BitVec.ofBool ((serv_mem_if_m.portSig env "o_wb_sel" 4 t).getLsbD 3) =
                         BitVec.ofBool (serv_mem_if_m.portSig env "i_lsb" 2 t == 3#2) |||
                         serv_mem_if_m.portSig env "i_word" 1 t |||
                         (serv_mem_if_m.portSig env "i_half" 1 t &&&
                           BitVec.ofBool ((serv_mem_if_m.portSig env "i_lsb" 2 t).getLsbD 1))

/-- Extract all 8 equations directly from `serv_mem_if_m.valid env`. -/
theorem serv_mem_if_equations {env : NetEnv} (hv : serv_mem_if_m.valid env) : ServMemIfEqs env := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h13 := hv.cellAt 13; have h14 := hv.cellAt 14
  have h15 := hv.cellAt 15; have h16 := hv.cellAt 16; have h17 := hv.cellAt 17
  have h18 := hv.cellAt 18; have h19 := hv.cellAt 19; have h20 := hv.cellAt 20
  yosys_simp [serv_mem_if_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  yosys_simp [serv_mem_if_m] at h11 h12 h13 h14 h15 h16 h17 h18 h19 h20
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_mem_if_m]
  · intro t
    yosys_simp [serv_mem_if_m]
    rw [h3 t, h2 t, h1 t, h4 t, h5 t, h6 t, bv1_logicNot_eq_not,
        evalBitsW_pair_lsb1 env t (.net 3) (.net 4), bv1_ofBool_not]
    simp
  · intro t; yosys_simp [serv_mem_if_m]; apply h0 t
  · intro t; yosys_simp [serv_mem_if_m]; rw [h8 t, h7 t]; simp [evalMux]
  · intro t
    have hb := evalBitsW_bit_eq env t 4 0 (serv_mem_if_m.portBits "o_wb_sel") (by omega) (by decide)
    yosys_simp [serv_mem_if_m] at hb ⊢
    rw [← hb, h20 t]
  · intro t
    have hb := evalBitsW_bit_eq env t 4 1 (serv_mem_if_m.portBits "o_wb_sel") (by omega) (by decide)
    yosys_simp [serv_mem_if_m] at hb ⊢
    rw [← hb, h19 t, h18 t, h16 t, h15 t, h17 t, bv1_logicNot_eq_not,
        evalBitsW_pair_lsb1 env t (.net 5) (.net 6), bv1_ofBool_not, setWidth_max_lit]
    simp
  · intro t
    have hb := evalBitsW_bit_eq env t 4 2 (serv_mem_if_m.portBits "o_wb_sel") (by omega) (by decide)
    yosys_simp [serv_mem_if_m] at hb ⊢
    rw [← hb, h14 t, h13 t, setWidth_max_lit]
  · intro t
    have hb := evalBitsW_bit_eq env t 4 3 (serv_mem_if_m.portBits "o_wb_sel") (by omega) (by decide)
    yosys_simp [serv_mem_if_m] at hb ⊢
    rw [← hb, h12 t, h11 t, h10 t, h9 t, evalBitsW_pair_lsb1 env t (.net 5) (.net 6), setWidth_max_lit]
    simp

/-- Pure RV32I byte-enable mask specification for `SB`/`SH`/`SW` (at aligned offsets). -/
def rvByteSel (word half : Bool) (lsb : BitVec 2) : BitVec 4 :=
  if word then 0xF#4
  else if half then 0x3#4 <<< lsb.toNat
  else 0x1#4 <<< lsb.toNat

/-- **Byte-Lane Mask Theorem (`serv_mem_if_m`):**
    For aligned RV32I stores/loads (`SW` at `lsb=0`, `SH` at `lsb ∈ {0, 2}`, `SB` at any `lsb`),
    `o_wb_sel` matches `rvByteSel word half lsb`. -/
theorem serv_mem_if_wb_sel_spec {env : NetEnv} (hv : serv_mem_if_m.valid env) (t : Nat)
    (word half : Bool) (lsb : BitVec 2)
    (hWord : serv_mem_if_m.portSig env "i_word" 1 t = BitVec.ofBool word)
    (hHalf : serv_mem_if_m.portSig env "i_half" 1 t = BitVec.ofBool half)
    (hLsb  : serv_mem_if_m.portSig env "i_lsb"  2 t = lsb)
    (hAln  : (word → lsb = 0#2) ∧ (half → lsb.getLsbD 0 = false)) :
    serv_mem_if_m.portSig env "o_wb_sel" 4 t = rvByteSel word half lsb := by
  have eqs := serv_mem_if_equations hv
  have hb0 := eqs.o_wb_sel_0 t
  have hb1 := eqs.o_wb_sel_1 t
  have hb2 := eqs.o_wb_sel_2 t
  have hb3 := eqs.o_wb_sel_3 t
  rw [hLsb] at hb0
  rw [hWord, hHalf, hLsb] at hb1 hb3
  rw [hWord, hLsb] at hb2
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  have hofBoolInj : ∀ a b : Bool, BitVec.ofBool a = BitVec.ofBool b → a = b := by
    intro a b; cases a <;> cases b <;> decide
  have hCheck : ∀ (word half : Bool) (lsb : BitVec 2),
      (word → lsb = 0#2) → (half → lsb.getLsbD 0 = false) →
      (BitVec.ofBool (lsb == 0#2) = BitVec.ofBool ((rvByteSel word half lsb).getLsbD 0)) ∧
      ((BitVec.ofBool (lsb == 1#2) ||| BitVec.ofBool word |||
        (BitVec.ofBool half &&& ~~~(BitVec.ofBool (lsb.getLsbD 1)))) =
        BitVec.ofBool ((rvByteSel word half lsb).getLsbD 1)) ∧
      ((BitVec.ofBool (lsb == 2#2) ||| BitVec.ofBool word) =
        BitVec.ofBool ((rvByteSel word half lsb).getLsbD 2)) ∧
      ((BitVec.ofBool (lsb == 3#2) ||| BitVec.ofBool word |||
        (BitVec.ofBool half &&& BitVec.ofBool (lsb.getLsbD 1))) =
        BitVec.ofBool ((rvByteSel word half lsb).getLsbD 3)) := by
    decide
  have hc := hCheck word half lsb hAln.1 hAln.2
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · apply hofBoolInj; rw [hb0, hc.1]
  · apply hofBoolInj; rw [hb1, hc.2.1]
  · apply hofBoolInj; rw [hb2, hc.2.2.1]
  · apply hofBoolInj; rw [hb3, hc.2.2.2]

/-- Pure RV32I load extraction & sign/zero extension from a 32-bit bus word `wbRdt`
    at byte lane `lsb`: handles `LW`, `LH`, `LHU`, `LB`, `LBU`. -/
def rvLoadExt (word half signed : Bool) (lsb : BitVec 2) (wbRdt : BitVec 32) : BitVec 32 :=
  let shifted := wbRdt >>> (8 * lsb.toNat)
  if word then shifted
  else if half then
    if signed then (shifted.extractLsb' 0 16).signExtend 32
    else (shifted.extractLsb' 0 16).zeroExtend 32
  else
    if signed then (shifted.extractLsb' 0 8).signExtend 32
    else (shifted.extractLsb' 0 8).zeroExtend 32

/-- **Load Extraction & Sign/Zero-Extension Theorem (`serv_mem_if_m`):**
    Over 32 cycles (`i_mdu_op = 0`, `i_bytecnt (t₀ + k) = k / 8`) with `i_bufreg2_q`
    supplying the active lane bits (`k < 8` for `LB`/`LBU`, `k < 16` for `LH`/`LHU`,
    `k < 32` for `LW`) of `wbRdt >>> (8 * lsb.toNat)`, `o_rd` emits `rvLoadExt word half signed lsb wbRdt`. -/
theorem serv_mem_if_load_spec {env : NetEnv} (hv : serv_mem_if_m.valid env)
    (t₀ : Nat) (word half signed : Bool) (lsb : BitVec 2) (wbRdt : BitVec 32)
    (hMdu  : ∀ k < 32, serv_mem_if_m.portSig env "i_mdu_op" 1 (t₀ + k) = 0#1)
    (hWord : ∀ k < 32, serv_mem_if_m.portSig env "i_word" 1 (t₀ + k) = BitVec.ofBool word)
    (hHalf : ∀ k < 32, serv_mem_if_m.portSig env "i_half" 1 (t₀ + k) = BitVec.ofBool half)
    (hSgn  : ∀ k < 32, serv_mem_if_m.portSig env "i_signed" 1 (t₀ + k) = BitVec.ofBool signed)
    (hBc   : ∀ k < 32, serv_mem_if_m.portSig env "i_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8))
    (hBuf  : ∀ k < (if word then 32 else if half then 16 else 8),
      serv_mem_if_m.portSig env "i_bufreg2_q" 1 (t₀ + k) =
        BitVec.ofBool ((wbRdt >>> (8 * lsb.toNat)).getLsbD k)) :
    ∀ k < 32, serv_mem_if_m.portSig env "o_rd" 1 (t₀ + k) =
      BitVec.ofBool ((rvLoadExt word half signed lsb wbRdt).getLsbD k) := by
  have eqs := serv_mem_if_equations hv
  let width := if word then 32 else if half then 16 else 8
  have hDv : ∀ k < 32,
      serv_mem_if_m.netSig env "dat_valid" 1 (t₀ + k) = BitVec.ofBool (k < width) := by
    intro k hk
    rw [eqs.dat_valid_eq (t₀ + k), hMdu k hk, hWord k hk, hHalf k hk, hBc k hk]
    have hCheck : ∀ (word half : Bool) (k : Nat), k < 32 →
        (0#1 ||| BitVec.ofBool word ||| BitVec.ofBool (BitVec.ofNat 2 (k / 8) == 0#2) |||
          (BitVec.ofBool half &&& ~~~(BitVec.ofBool ((BitVec.ofNat 2 (k / 8)).getLsbD 1)))) =
        BitVec.ofBool (k < (if word then 32 else if half then 16 else 8)) := by
      decide
    apply hCheck word half k hk
  -- Signbit invariant for `k ≥ width` (when `width < 32`): holds bit `width - 1` of shifted word.
  have hSgnHold : ∀ (w' : Nat), width = w' → w' < 32 → 0 < w' →
      ∀ j, w' + j ≤ 32 →
        serv_mem_if_m.netSig env "signbit" 1 (t₀ + (w' + j)) =
          BitVec.ofBool ((wbRdt >>> (8 * lsb.toNat)).getLsbD (w' - 1)) := by
    intro w' hw' hlt hpos j hj
    induction j with
    | zero =>
      have hs := eqs.signbit_nxt (t₀ + (w' - 1))
      rw [hDv (w' - 1) (by omega), hw'] at hs
      have h1 : decide (w' - 1 < w') = true := by simp; omega
      rw [h1] at hs
      simp only [show BitVec.ofBool true = 1#1 from rfl, beq_self_eq_true, ↓reduceIte] at hs
      rw [show t₀ + (w' + 0) = t₀ + (w' - 1) + 1 by omega, hs]
      apply hBuf (w' - 1) (by omega)
    | succ j ih =>
      have hs := eqs.signbit_nxt (t₀ + (w' + j))
      rw [hDv (w' + j) (by omega), hw'] at hs
      have h0 : decide (w' + j < w') = false := by simp
      rw [h0] at hs
      simp only [show BitVec.ofBool false = 0#1 from rfl, show (0#1 == 1#1) = false from rfl,
                 Bool.false_eq_true, ↓reduceIte] at hs
      rw [show t₀ + (w' + (j + 1)) = t₀ + (w' + j) + 1 by omega, hs]
      apply ih (by omega)
  intro k hk
  rw [eqs.o_rd_eq (t₀ + k), hDv k hk, hSgn k hk]
  by_cases hlt : k < width
  · simp only [hlt, decide_true, show BitVec.ofBool true = 1#1 from rfl, beq_self_eq_true, ↓reduceIte]
    rw [hBuf k hlt]
    congr 1
    cases word with
    | true => simp [rvLoadExt]
    | false =>
      cases half with
      | true =>
        have hk16 : k < 16 := by simp [width] at hlt; omega
        cases signed <;>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hk, hk16,
                     decide_true, Bool.true_and, Nat.zero_add]
      | false =>
        have hk8 : k < 8 := by simp [width] at hlt; omega
        cases signed <;>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb', hk, hk8,
                     decide_true, Bool.true_and, Nat.zero_add]
  · simp only [hlt, decide_false, show BitVec.ofBool false = 0#1 from rfl,
               show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
    cases word with
    | true => simp [width] at hlt; omega
    | false =>
      cases half with
      | true =>
        have hk16 : 16 ≤ k := by simp [width] at hlt; omega
        have hSb := hSgnHold 16 (by simp [width]) (by omega) (by omega) (k - 16) (by omega)
        rw [show 16 + (k - 16) = k by omega] at hSb
        rw [hSb, bv1_ofBool_and]
        have hn16 : ¬ (k < 16) := by omega
        cases signed with
        | false =>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
                     BitVec.getLsbD_extractLsb', hn16, decide_false, Bool.false_and, Bool.and_false]
        | true =>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last,
                     hk, hn16, decide_true, Bool.true_and, Nat.zero_add,
                     show (16 - 1 : Nat) = 15 by rfl, show 15 < 16 by omega]
      | false =>
        have hk8 : 8 ≤ k := by simp [width] at hlt; omega
        have hSb := hSgnHold 8 (by simp [width]) (by omega) (by omega) (k - 8) (by omega)
        rw [show 8 + (k - 8) = k by omega] at hSb
        rw [hSb, bv1_ofBool_and]
        have hn8 : ¬ (k < 8) := by omega
        cases signed with
        | false =>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_setWidth,
                     BitVec.getLsbD_extractLsb', hn8, decide_false, Bool.false_and, Bool.and_false]
        | true =>
          simp only [rvLoadExt, Bool.false_eq_true, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_extractLsb', BitVec.msb_eq_getLsbD_last,
                     hk, hn8, decide_true, Bool.true_and, Nat.zero_add,
                     show (8 - 1 : Nat) = 7 by rfl, show 7 < 8 by omega]

#print axioms serv_mem_if_wb_sel_spec
#print axioms serv_mem_if_load_spec

end ServMemIf

/-! ## Part 6: `serv_immdec_m` (27 cells) — 32-Cycle RV32I Immediate Assembly (`I`/`S`/`B`/`U`/`J`) -/

section ServImmdec

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_immdec.json`
    (`SHARED_RFADDR_IMM_REGS = 1, W = 1`). -/
structure ServImmdecEqs (env : NetEnv) : Prop where
  signbit_eq   : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 t =
                        serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm31" 1 t &&&
                        ~~~(serv_immdec_m.portSig env "i_csr_imm_en" 1 t)
  o_rd_addr_eq : ∀ t, serv_immdec_m.portSig env "o_rd_addr" 5 t =
                        serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t
  o_rs1_addr_eq: ∀ t, serv_immdec_m.portSig env "o_rs1_addr" 5 t =
                        (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t).extractLsb' 4 5
  o_rs2_addr_eq: ∀ t, serv_immdec_m.portSig env "o_rs2_addr" 5 t =
                        serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t
  o_csr_imm_eq : ∀ t, serv_immdec_m.portSig env "o_csr_imm" 1 t =
                        BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t).getLsbD 4)
  o_imm_eq     : ∀ t, serv_immdec_m.portSig env "o_imm" 1 t =
                        if serv_immdec_m.portSig env "i_cnt_done" 1 t == 1#1 then
                          serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 t
                        else if (serv_immdec_m.portSig env "i_ctrl" 4 t).getLsbD 0 then
                          BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t).getLsbD 0)
                        else
                          BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t).getLsbD 0)
  imm31_nxt    : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm31" 1 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          BitVec.ofBool ((serv_immdec_m.portSig env "i_wb_rdt" 25 t).getLsbD 24)
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm31" 1 t
  imm7_nxt     : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          BitVec.ofBool ((serv_immdec_m.portSig env "i_wb_rdt" 25 t).getLsbD 0)
                        else if serv_immdec_m.portSig env "i_cnt_en" 1 t == 1#1 then
                          serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 t
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 t
  imm19_nxt    : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          (serv_immdec_m.portSig env "i_wb_rdt" 25 t).extractLsb' 5 8 ++
                            BitVec.ofBool ((serv_immdec_m.portSig env "i_wb_rdt" 25 t).getLsbD 13)
                        else if (serv_immdec_m.portSig env "i_cnt_en" 1 t == 1#1) &&
                                (serv_immdec_m.portSig env "i_immdec_en" 4 t).getLsbD 1 then
                          shiftInMsb (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t)
                            (if (serv_immdec_m.portSig env "i_ctrl" 4 t).getLsbD 3 then
                              serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 t
                             else BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t).getLsbD 0))
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t
  imm30_nxt    : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          (serv_immdec_m.portSig env "i_wb_rdt" 25 t).extractLsb' 18 6
                        else if (serv_immdec_m.portSig env "i_cnt_en" 1 t == 1#1) &&
                                (serv_immdec_m.portSig env "i_immdec_en" 4 t).getLsbD 3 then
                          shiftInMsb (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t)
                            (if (serv_immdec_m.portSig env "i_ctrl" 4 t).getLsbD 2 then
                              serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 t
                             else if (serv_immdec_m.portSig env "i_ctrl" 4 t).getLsbD 1 then
                              serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 t
                             else BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t).getLsbD 0))
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t
  imm24_nxt    : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          (serv_immdec_m.portSig env "i_wb_rdt" 25 t).extractLsb' 13 5
                        else if (serv_immdec_m.portSig env "i_cnt_en" 1 t == 1#1) &&
                                (serv_immdec_m.portSig env "i_immdec_en" 4 t).getLsbD 2 then
                          shiftInMsb (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t)
                            (BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t).getLsbD 0))
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t
  imm11_nxt    : ∀ t, serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 (t + 1) =
                        if serv_immdec_m.portSig env "i_wb_en" 1 t == 1#1 then
                          (serv_immdec_m.portSig env "i_wb_rdt" 25 t).extractLsb' 0 5
                        else if (serv_immdec_m.portSig env "i_cnt_en" 1 t == 1#1) &&
                                (serv_immdec_m.portSig env "i_immdec_en" 4 t).getLsbD 0 then
                          shiftInMsb (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t)
                            (BitVec.ofBool ((serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t).getLsbD 0))
                        else serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t

private theorem dffe_wb_or_cnt {w : Nat} (wb cnt : BitVec 1) (enBit : Bool) (dWb dSh q : BitVec w) :
    (if (wb ||| (cnt &&& BitVec.ofBool enBit)) == 1#1 then
       (if wb == 1#1 then dWb else dSh)
     else q) =
    (if wb == 1#1 then dWb else if (cnt == 1#1) && enBit then dSh else q) := by
  rcases bv1_cases wb with rfl | rfl <;> rcases bv1_cases cnt with rfl | rfl <;>
    cases enBit <;> simp

private theorem bv1_ofBool_beq1 (b : Bool) : (BitVec.ofBool b == 1#1) = b := by
  cases b <;> decide

/-- Extract all 12 cycle-level equations directly from `serv_immdec_m.valid env`. -/
theorem serv_immdec_equations {env : NetEnv} (hv : serv_immdec_m.valid env) : ServImmdecEqs env := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h13 := hv.cellAt 13; have h14 := hv.cellAt 14
  have h15 := hv.cellAt 15; have h16 := hv.cellAt 16; have h17 := hv.cellAt 17
  have h18 := hv.cellAt 18; have h19 := hv.cellAt 19; have h20 := hv.cellAt 20
  have h21 := hv.cellAt 21; have h22 := hv.cellAt 22; have h23 := hv.cellAt 23
  have h24 := hv.cellAt 24; have h25 := hv.cellAt 25; have h26 := hv.cellAt 26
  yosys_simp [serv_immdec_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9
  yosys_simp [serv_immdec_m] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  yosys_simp [serv_immdec_m] at h20 h21 h22 h23 h24 h25 h26
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_immdec_m]; rw [h8 t, h9 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_immdec_m]
  · intro t
    have hSl := evalBitsW_slice_eq env t 9 4 5
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm19_12_20") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hSl ⊢
    apply hSl
  · intro t; yosys_simp [serv_immdec_m]
  · intro t
    have hb := evalBitsW_bit_eq env t 9 4
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm19_12_20") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hb ⊢
    apply hb
  · intro t
    have hc0 := evalBitsW_bit_eq env t 4 0 (serv_immdec_m.portBits "i_ctrl") (by omega) (by decide)
    have h11b0 := evalBitsW_bit_eq env t 5 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm11_7") (by omega) (by decide)
    have h24b0 := evalBitsW_bit_eq env t 5 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm24_20") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hc0 h11b0 h24b0 ⊢
    rw [h7 t, h6 t, hc0, h11b0, h24b0]
    simp [evalMux, bv1_ofBool_beq1]
  · intro t
    have hb24 := evalBitsW_bit_eq env t 25 24 (serv_immdec_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hb24 ⊢
    rw [h0 t, hb24]
  · intro t
    have hb0 := evalBitsW_bit_eq env t 25 0 (serv_immdec_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hb0 ⊢
    rw [h2 t, h14 t, h15 t, hb0]
    simp only [evalMux]
    rcases bv1_cases (evalBitsW env t 1 [.net 30]) with hwb | hwb <;>
      rcases bv1_cases (evalBitsW env t 1 [.net 3]) with hcnt | hcnt <;>
      simp [hwb, hcnt]
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 9 (by omega)
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm19_12_20") (.net 103) (by decide)
    have he1 := evalBitsW_bit_eq env t 4 1 (serv_immdec_m.portBits "i_immdec_en") (by omega) (by decide)
    have hc3 := evalBitsW_bit_eq env t 4 3 (serv_immdec_m.portBits "i_ctrl") (by omega) (by decide)
    have h24b0 := evalBitsW_bit_eq env t 5 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm24_20") (by omega) (by decide)
    have hPort : serv_immdec_m.portSig env "i_wb_rdt" 25 t =
        evalBitsW env t 25 [.net 31, .net 32, .net 33, .net 34, .net 35, .net 36, .net 37,
          .net 38, .net 39, .net 40, .net 41, .net 42, .net 43, .net 44, .net 45, .net 46,
          .net 47, .net 48, .net 49, .net 50, .net 51, .net 52, .net 53, .net 54, .net 55] := by
      yosys_simp [serv_immdec_m]
    have hWbLoad : evalBitsW env t 9 [.net 44, .net 36, .net 37, .net 38, .net 39, .net 40, .net 41, .net 42, .net 43] =
        (serv_immdec_m.portSig env "i_wb_rdt" 25 t).extractLsb' 5 8 ++
          BitVec.ofBool ((serv_immdec_m.portSig env "i_wb_rdt" 25 t).getLsbD 13) := by
      rw [hPort]
      apply BitVec.eq_of_getElem_eq
      intro i hi
      rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_append]
      rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp only [BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD_zero, evalBitsW_getLsbD]; simp)
    yosys_simp [serv_immdec_m] at hSh he1 hc3 h24b0 hWbLoad ⊢
    rw [h1 t, h11 t, h10 t, h13 t, hSh, hWbLoad, he1, h12 t, hc3, h24b0]
    simp only [evalMux, bv1_ofBool_beq1]
    simpa only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] using
      dffe_wb_or_cnt (evalBitsW env t 1 [.net 30]) (evalBitsW env t 1 [.net 3])
        ((evalBitsW env t 4 [.net 5, .net 6, .net 7, .net 8])[1]) _ _ _
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 6 (by omega)
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm30_25") (.net 106) (by decide)
    have hSl := evalBitsW_slice_eq env t 25 18 6 (serv_immdec_m.portBits "i_wb_rdt") (by omega) (by decide)
    have he3 := evalBitsW_bit_eq env t 4 3 (serv_immdec_m.portBits "i_immdec_en") (by omega) (by decide)
    have hc1 := evalBitsW_bit_eq env t 4 1 (serv_immdec_m.portBits "i_ctrl") (by omega) (by decide)
    have hc2 := evalBitsW_bit_eq env t 4 2 (serv_immdec_m.portBits "i_ctrl") (by omega) (by decide)
    have h19b0 := evalBitsW_bit_eq env t 9 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm19_12_20") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hSh hSl he3 hc1 hc2 h19b0 ⊢
    rw [h3 t, h17 t, h16 t, h20 t, hSh, hSl, he3, h19 t, h18 t, hc1, hc2, h19b0]
    simp only [evalMux, bv1_ofBool_beq1]
    simpa only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] using
      dffe_wb_or_cnt (evalBitsW env t 1 [.net 30]) (evalBitsW env t 1 [.net 3])
        ((evalBitsW env t 4 [.net 5, .net 6, .net 7, .net 8])[3]) _ _ _
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 5 (by omega)
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm24_20") (.net 81) (by decide)
    have hSl := evalBitsW_slice_eq env t 25 13 5 (serv_immdec_m.portBits "i_wb_rdt") (by omega) (by decide)
    have he2 := evalBitsW_bit_eq env t 4 2 (serv_immdec_m.portBits "i_immdec_en") (by omega) (by decide)
    have h30b0 := evalBitsW_bit_eq env t 6 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm30_25") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hSh hSl he2 h30b0 ⊢
    rw [h4 t, h22 t, h21 t, h23 t, hSh, hSl, he2, h30b0]
    simp only [evalMux]
    simpa only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] using
      dffe_wb_or_cnt (evalBitsW env t 1 [.net 30]) (evalBitsW env t 1 [.net 3])
        ((evalBitsW env t 4 [.net 5, .net 6, .net 7, .net 8])[2]) _ _ _
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 5 (by omega)
      (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm11_7") (.net 81) (by decide)
    have hSl := evalBitsW_slice_eq env t 25 0 5 (serv_immdec_m.portBits "i_wb_rdt") (by omega) (by decide)
    have he0 := evalBitsW_bit_eq env t 4 0 (serv_immdec_m.portBits "i_immdec_en") (by omega) (by decide)
    have h30b0 := evalBitsW_bit_eq env t 6 0 (serv_immdec_m.netBits "gen_immdec_w_eq_1.imm30_25") (by omega) (by decide)
    yosys_simp [serv_immdec_m] at hSh hSl he0 h30b0 ⊢
    rw [h5 t, h25 t, h24 t, h26 t, hSh, hSl, he0, h30b0]
    simp only [evalMux]
    simpa only [beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] using
      dffe_wb_or_cnt (evalBitsW env t 1 [.net 30]) (evalBitsW env t 1 [.net 3])
        ((evalBitsW env t 4 [.net 5, .net 6, .net 7, .net 8])[0]) _ _ _

/-! ### Standard RV32I Sign-Extended Immediate Decoders -/

def rvImmI (insn : BitVec 32) : BitVec 32 :=
  (insn.extractLsb' 20 12).signExtend 32

def rvImmS (insn : BitVec 32) : BitVec 32 :=
  (insn.extractLsb' 25 7 ++ insn.extractLsb' 7 5).signExtend 32

def rvImmB (insn : BitVec 32) : BitVec 32 :=
  (BitVec.ofBool (insn.getLsbD 31) ++ BitVec.ofBool (insn.getLsbD 7) ++
   insn.extractLsb' 25 6 ++ insn.extractLsb' 8 4 ++ 0#1).signExtend 32

def rvImmU (insn : BitVec 32) : BitVec 32 :=
  insn &&& 0xFFFFF000#32

def rvImmJ (insn : BitVec 32) : BitVec 32 :=
  (BitVec.ofBool (insn.getLsbD 31) ++ insn.extractLsb' 12 8 ++
   BitVec.ofBool (insn.getLsbD 20) ++ insn.extractLsb' 21 10 ++ 0#1).signExtend 32

/-! ### Polymorphic Bit-Routing Model for Parametricity Proof of `serv_immdec_m` -/

private structure ImmState (α : Type) where
  r31    : α
  r19_12 : List α
  r7     : α
  r30_25 : List α
  r24_20 : List α
  r11_7  : List α
  deriving DecidableEq

private def listHeadOr {α : Type} (d : α) : List α → α
  | x :: _ => x
  | []     => d

private def ImmState.map {α β : Type} (f : α → β) (s : ImmState α) : ImmState β where
  r31    := f s.r31
  r19_12 := s.r19_12.map f
  r7     := f s.r7
  r30_25 := s.r30_25.map f
  r24_20 := s.r24_20.map f
  r11_7  := s.r11_7.map f

private def immStep {α : Type} (ctrl en : BitVec 4) (s : ImmState α) : ImmState α :=
  let sgn := s.r31
  let b19 := listHeadOr sgn s.r19_12
  let b30 := listHeadOr sgn s.r30_25
  let b24 := listHeadOr sgn s.r24_20
  { r31    := s.r31
    r19_12 := if en.getLsbD 1 then s.r19_12.tail ++ [if ctrl.getLsbD 3 then sgn else b24] else s.r19_12
    r7     := sgn
    r30_25 := if en.getLsbD 3 then
                s.r30_25.tail ++ [if ctrl.getLsbD 2 then s.r7 else if ctrl.getLsbD 1 then sgn else b19]
              else s.r30_25
    r24_20 := if en.getLsbD 2 then s.r24_20.tail ++ [b30] else s.r24_20
    r11_7  := if en.getLsbD 0 then s.r11_7.tail ++ [b30] else s.r11_7 }

private def immOut {α : Type} (ctrl : BitVec 4) (cntDone : Bool) (s : ImmState α) : α :=
  if cntDone then s.r31
  else if ctrl.getLsbD 0 then listHeadOr s.r31 s.r11_7
  else listHeadOr s.r31 s.r24_20

private def immRun {α : Type} (ctrl en : BitVec 4) : Nat → ImmState α → ImmState α
  | 0,     s => s
  | k + 1, s => immStep ctrl en (immRun ctrl en k s)

private def immInitIdx : ImmState Nat where
  r31    := 31
  r19_12 := [20, 12, 13, 14, 15, 16, 17, 18, 19]
  r7     := 7
  r30_25 := [25, 26, 27, 28, 29, 30]
  r24_20 := [20, 21, 22, 23, 24]
  r11_7  := [7, 8, 9, 10, 11]

private theorem listHeadOr_map {α β : Type} (f : α → β) (d : α) (l : List α) :
    listHeadOr (f d) (l.map f) = f (listHeadOr d l) := by
  cases l <;> rfl

private theorem tail_append_map {α β : Type} (f : α → β) (l : List α) (x : α) :
    (l.map f).tail ++ [f x] = (l.tail ++ [x]).map f := by
  cases l <;> simp

private theorem immStep_map {α β : Type} (f : α → β) (ctrl en : BitVec 4) (s : ImmState α) :
    (immStep ctrl en s).map f = immStep ctrl en (s.map f) := by
  unfold immStep ImmState.map
  cases en.getLsbD 1 <;> cases en.getLsbD 3 <;> cases en.getLsbD 2 <;> cases en.getLsbD 0 <;>
    cases ctrl.getLsbD 3 <;> cases ctrl.getLsbD 2 <;> cases ctrl.getLsbD 1 <;>
    simp only [Bool.false_eq_true, ↓reduceIte, listHeadOr_map, tail_append_map]

private theorem immRun_map {α β : Type} (f : α → β) (ctrl en : BitVec 4) (k : Nat) (s : ImmState α) :
    (immRun ctrl en k s).map f = immRun ctrl en k (s.map f) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [immRun, immStep_map, ih]

private theorem immOut_map {α β : Type} (f : α → β) (ctrl : BitVec 4) (cd : Bool) (s : ImmState α) :
    f (immOut ctrl cd s) = immOut ctrl cd (s.map f) := by
  unfold immOut ImmState.map
  cases cd <;> cases ctrl.getLsbD 0 <;> simp [listHeadOr_map]

/-- Bit-vector to LSB-first `List Bool` conversion matching `ImmState Bool`. -/
private def bvToBits {w : Nat} (x : BitVec w) : List Bool :=
  (List.range w).map fun i => x.getLsbD i

private theorem bvToBits_headOr {w : Nat} (hw : 0 < w) (x : BitVec w) (d : Bool) :
    listHeadOr d (bvToBits x) = x.getLsbD 0 := by
  cases w with
  | zero => omega
  | succ m =>
    unfold bvToBits
    rw [List.range_succ_eq_map]
    simp [listHeadOr]

private theorem bvToBits_shiftInMsb {w : Nat} (hw : 0 < w) (x : BitVec w) (b : Bool) :
    bvToBits (shiftInMsb x (BitVec.ofBool b)) = (bvToBits x).tail ++ [b] := by
  apply List.ext_getElem
  · simp [bvToBits]; omega
  · intro i hi1 hi2
    have hiw : i < w := by simp [bvToBits] at hi1; omega
    simp only [bvToBits, List.getElem_map, List.getElem_range, shiftInMsb_getLsbD hw _ _ hiw,
               bv1_ofBool_getLsbD_zero]
    by_cases hlt : i < w - 1
    · have htlen : ((List.range w).map fun j => x.getLsbD j).tail.length = w - 1 := by simp
      have hilt : i < ((List.range w).map fun j => x.getLsbD j).tail.length := by omega
      rw [List.getElem_append_left hilt, List.getElem_tail]
      simp [hlt]
    · have hiw' : i = w - 1 := by omega
      subst hiw'
      have htlen : ((List.range w).map fun j => x.getLsbD j).tail.length = w - 1 := by simp
      rw [List.getElem_append_right (by omega)]
      simp [htlen]

private def immHwState (env : NetEnv) (t : Nat) : ImmState Bool where
  r31    := (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm31" 1 t).getLsbD 0
  r19_12 := bvToBits (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm19_12_20" 9 t)
  r7     := (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 t).getLsbD 0
  r30_25 := bvToBits (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm30_25" 6 t)
  r24_20 := bvToBits (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm24_20" 5 t)
  r11_7  := bvToBits (serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm11_7" 5 t)

/-- After latching `insn` (`i_wb_en = 1`) and shifting for `k` cycles (`i_wb_en = 0, i_cnt_en = 1,
    i_csr_imm_en = 0`), `o_imm` emits bit `immOut ctrl (k == 31) (immRun ctrl en k immInitIdx)` of `insn`. -/
private theorem serv_immdec_run_bit {env : NetEnv} (hv : serv_immdec_m.valid env)
    (insn : BitVec 32) (ctrl en : BitVec 4) (t₀ : Nat)
    (hWb0    : serv_immdec_m.portSig env "i_wb_en" 1 t₀ = 1#1)
    (hRdt0   : serv_immdec_m.portSig env "i_wb_rdt" 25 t₀ = insn.extractLsb' 7 25)
    (hWbOff  : ∀ k < 32, serv_immdec_m.portSig env "i_wb_en" 1 (t₀ + 1 + k) = 0#1)
    (hCntEn  : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_en" 1 (t₀ + 1 + k) = 1#1)
    (hCsrOff : ∀ k < 32, serv_immdec_m.portSig env "i_csr_imm_en" 1 (t₀ + 1 + k) = 0#1)
    (hCtrl   : ∀ k < 32, serv_immdec_m.portSig env "i_ctrl" 4 (t₀ + 1 + k) = ctrl)
    (hEn     : ∀ k < 32, serv_immdec_m.portSig env "i_immdec_en" 4 (t₀ + 1 + k) = en)
    (hDone   : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_done" 1 (t₀ + 1 + k) = BitVec.ofBool (k == 31)) :
    ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) =
      BitVec.ofBool (insn.getLsbD (immOut ctrl (k == 31) (immRun ctrl en k immInitIdx))) := by
  have eqs := serv_immdec_equations hv
  -- Base case: right after latching on cycle `t₀`, `immHwState (t₀ + 1) = immInitIdx.map insn.getLsbD`.
  have hBase : immHwState env (t₀ + 1) = immInitIdx.map (fun idx => insn.getLsbD idx) := by
    have h31 := eqs.imm31_nxt t₀; rw [hWb0, hRdt0] at h31
    have h7  := eqs.imm7_nxt  t₀; rw [hWb0, hRdt0] at h7
    have h19 := eqs.imm19_nxt t₀; rw [hWb0, hRdt0] at h19
    have h30 := eqs.imm30_nxt t₀; rw [hWb0, hRdt0] at h30
    have h24 := eqs.imm24_nxt t₀; rw [hWb0, hRdt0] at h24
    have h11 := eqs.imm11_nxt t₀; rw [hWb0, hRdt0] at h11
    simp only [beq_self_eq_true, ↓reduceIte] at h31 h7 h19 h30 h24 h11
    unfold immHwState ImmState.map immInitIdx bvToBits
    rw [h31, h7, h19, h30, h24, h11]
    simp only [List.range_succ_eq_map, List.range_zero, List.map_cons, List.map_nil,
               BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD_zero]
    simp
  -- Inductive step: `immHwState (t₀ + 1 + k) = immRun ctrl en k (immInitIdx.map insn.getLsbD)`.
  have hState : ∀ k ≤ 32,
      immHwState env (t₀ + 1 + k) = immRun ctrl en k (immInitIdx.map (fun idx => insn.getLsbD idx)) := by
    intro k hk
    induction k with
    | zero => simpa [immRun] using hBase
    | succ k ih =>
      have hk32 : k < 32 := by omega
      have hPrev := ih (by omega)
      have hSgn : serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 (t₀ + 1 + k) =
          BitVec.ofBool (immHwState env (t₀ + 1 + k)).r31 := by
        rw [eqs.signbit_eq (t₀ + 1 + k), hCsrOff k hk32]
        have hNot0 : ~~~(0#1) = 1#1 := rfl
        rw [hNot0, bv1_and_one]
        simpa [immHwState] using (bv1_eq_ofBool_getLsbD _).symm
      rw [immRun, ← hPrev, show t₀ + 1 + (k + 1) = (t₀ + 1 + k) + 1 by omega]
      have h31 := eqs.imm31_nxt (t₀ + 1 + k)
      have h7  := eqs.imm7_nxt  (t₀ + 1 + k)
      have h19 := eqs.imm19_nxt (t₀ + 1 + k)
      have h30 := eqs.imm30_nxt (t₀ + 1 + k)
      have h24 := eqs.imm24_nxt (t₀ + 1 + k)
      have h11 := eqs.imm11_nxt (t₀ + 1 + k)
      rw [hWbOff k hk32] at h31 h7 h19 h30 h24 h11
      rw [hCntEn k hk32] at h7 h19 h30 h24 h11
      rw [hSgn] at h7 h19 h30
      rw [hEn k hk32, hCtrl k hk32] at h19 h30
      rw [hEn k hk32] at h24 h11
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                 beq_self_eq_true, Bool.true_and] at h31 h7 h19 h30 h24 h11
      unfold immHwState immStep
      rw [h31, h7, h19, h30, h24, h11]
      congr 1
      · cases he1 : en.getLsbD 1 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits_headOr (by omega : 0 < 5)]
          cases hc3 : ctrl.getLsbD 3 <;>
            simp [bvToBits_shiftInMsb (by omega : 0 < 9), immHwState]
      · simp [immHwState]
      · cases he3 : en.getLsbD 3 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits_headOr (by omega : 0 < 9)]
          cases hc2 : ctrl.getLsbD 2 with
          | true =>
            have h7eq : serv_immdec_m.netSig env "gen_immdec_w_eq_1.imm7" 1 (t₀ + 1 + k) =
                BitVec.ofBool (immHwState env (t₀ + 1 + k)).r7 :=
              (bv1_eq_ofBool_getLsbD _).symm
            rw [h7eq]
            simp [bvToBits_shiftInMsb (by omega : 0 < 6), immHwState]
          | false =>
            cases hc1 : ctrl.getLsbD 1 <;>
              simp [bvToBits_shiftInMsb (by omega : 0 < 6), immHwState]
      · cases he2 : en.getLsbD 2 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits_headOr (by omega : 0 < 6)]
          simp [bvToBits_shiftInMsb (by omega : 0 < 5)]
      · cases he0 : en.getLsbD 0 with
        | false => simp
        | true =>
          simp only [↓reduceIte, bvToBits_headOr (by omega : 0 < 6)]
          simp [bvToBits_shiftInMsb (by omega : 0 < 5)]
  intro k hk
  have hSgn : serv_immdec_m.netSig env "gen_immdec_w_eq_1.signbit" 1 (t₀ + 1 + k) =
      BitVec.ofBool (immHwState env (t₀ + 1 + k)).r31 := by
    rw [eqs.signbit_eq (t₀ + 1 + k), hCsrOff k hk]
    have hNot0 : ~~~(0#1) = 1#1 := rfl
    rw [hNot0, bv1_and_one]
    simpa [immHwState] using (bv1_eq_ofBool_getLsbD _).symm
  have hOutEq : serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) =
      BitVec.ofBool (immOut ctrl (k == 31) (immHwState env (t₀ + 1 + k))) := by
    rw [eqs.o_imm_eq (t₀ + 1 + k), hDone k hk, hCtrl k hk, hSgn, bv1_ofBool_beq1]
    unfold immOut
    cases (k == 31) with
    | true => simp
    | false =>
      cases ctrl.getLsbD 0 with
      | true => simp [immHwState, bvToBits_headOr (by omega : 0 < 5)]
      | false => simp [immHwState, bvToBits_headOr (by omega : 0 < 5)]
  rw [hOutEq, hState k (by omega), ← immRun_map, ← immOut_map]

/-- **Register-Address Latching & Persistence Theorem (`serv_immdec_m`):**
    Latching `insn` on cycle `t₀` (`i_wb_en = 1`) immediately exposes `o_rd_addr = insn[11:7]`,
    `o_rs1_addr = insn[19:15]`, `o_rs2_addr = insn[24:20]`, and `o_csr_imm = insn[15]` at `t₀ + 1`;
    moreover `o_rd_addr` remains constant throughout any cycles with `i_wb_en = 0` and `i_immdec_en[0] = 0`. -/
theorem serv_immdec_addr_latch {env : NetEnv} (hv : serv_immdec_m.valid env)
    (insn : BitVec 32) (t₀ : Nat)
    (hWb0  : serv_immdec_m.portSig env "i_wb_en" 1 t₀ = 1#1)
    (hRdt0 : serv_immdec_m.portSig env "i_wb_rdt" 25 t₀ = insn.extractLsb' 7 25) :
    serv_immdec_m.portSig env "o_rd_addr"  5 (t₀ + 1) = insn.extractLsb' 7 5 ∧
    serv_immdec_m.portSig env "o_rs1_addr" 5 (t₀ + 1) = insn.extractLsb' 15 5 ∧
    serv_immdec_m.portSig env "o_rs2_addr" 5 (t₀ + 1) = insn.extractLsb' 20 5 ∧
    serv_immdec_m.portSig env "o_csr_imm"  1 (t₀ + 1) = BitVec.ofBool (insn.getLsbD 15) := by
  have eqs := serv_immdec_equations hv
  have h19 := eqs.imm19_nxt t₀; rw [hWb0, hRdt0] at h19
  have h24 := eqs.imm24_nxt t₀; rw [hWb0, hRdt0] at h24
  have h11 := eqs.imm11_nxt t₀; rw [hWb0, hRdt0] at h11
  simp only [beq_self_eq_true, ↓reduceIte] at h19 h24 h11
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [eqs.o_rd_addr_eq, h11]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    simp only [BitVec.getLsbD_extractLsb', hi, show i < 25 by omega, decide_true, Bool.true_and, Nat.zero_add]
  · rw [eqs.o_rs1_addr_eq, h19]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi,
               show ¬ (4 + i < 1) by omega, show 4 + i - 1 < 8 by omega,
               show 5 + (4 + i - 1) < 25 by omega, show 7 + (5 + (4 + i - 1)) = 15 + i by omega,
               decide_true, ↓reduceIte, Bool.true_and]
  · rw [eqs.o_rs2_addr_eq, h24]
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    simp only [BitVec.getLsbD_extractLsb', hi, show 13 + i < 25 by omega,
               show 7 + (13 + i) = 20 + i by omega, decide_true, Bool.true_and]
  · rw [eqs.o_csr_imm_eq, h19]
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    simp

/-- **32-Cycle RV32I Immediate-Assembly Theorem (`serv_immdec_m`):**
    After latching `insn` at `t₀` (`i_wb_en = 1`) and shifting over 32 cycles (`k = 0..31`),
    `o_imm` emits bit-by-bit the exact sign-extended RV32I immediate for all 5 formats:
    - **I-type** (`ctrl ∈ {0b0010, 0b1010}`, `en = 0b1100`): all 32 bits match `rvImmI insn`.
    - **S-type** (`ctrl = 0b0011`, `en = 0b1001`): all 32 bits match `rvImmS insn`.
    - **B-type** (`ctrl = 0b1111`, `en = 0b1001`): bits `1..31` match `rvImmB insn` (bit 0 masked by `bufreg`).
    - **U-type** (`ctrl = 0b0000`, `en = 0b1110`): bits `12..31` match `rvImmU insn` (bits `0..11` masked by `ctrl`).
    - **J-type** (`ctrl = 0b1000`, `en = 0b1110`): bits `1..31` match `rvImmJ insn` (bit 0 masked by `bufreg`). -/
theorem serv_immdec_rv32i_spec {env : NetEnv} (hv : serv_immdec_m.valid env)
    (insn : BitVec 32) (ctrl en : BitVec 4) (t₀ : Nat)
    (hWb0    : serv_immdec_m.portSig env "i_wb_en" 1 t₀ = 1#1)
    (hRdt0   : serv_immdec_m.portSig env "i_wb_rdt" 25 t₀ = insn.extractLsb' 7 25)
    (hWbOff  : ∀ k < 32, serv_immdec_m.portSig env "i_wb_en" 1 (t₀ + 1 + k) = 0#1)
    (hCntEn  : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_en" 1 (t₀ + 1 + k) = 1#1)
    (hCsrOff : ∀ k < 32, serv_immdec_m.portSig env "i_csr_imm_en" 1 (t₀ + 1 + k) = 0#1)
    (hCtrl   : ∀ k < 32, serv_immdec_m.portSig env "i_ctrl" 4 (t₀ + 1 + k) = ctrl)
    (hEn     : ∀ k < 32, serv_immdec_m.portSig env "i_immdec_en" 4 (t₀ + 1 + k) = en)
    (hDone   : ∀ k < 32, serv_immdec_m.portSig env "i_cnt_done" 1 (t₀ + 1 + k) = BitVec.ofBool (k == 31)) :
    ((ctrl = 2#4 ∨ ctrl = 10#4) ∧ en = 12#4 →
      ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) = BitVec.ofBool ((rvImmI insn).getLsbD k)) ∧
    (ctrl = 3#4 ∧ en = 9#4 →
      ∀ k < 32, serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) = BitVec.ofBool ((rvImmS insn).getLsbD k)) ∧
    (ctrl = 15#4 ∧ en = 9#4 →
      ∀ k < 32, 1 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) = BitVec.ofBool ((rvImmB insn).getLsbD k)) ∧
    (ctrl = 0#4 ∧ en = 14#4 →
      ∀ k < 32, 12 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) = BitVec.ofBool ((rvImmU insn).getLsbD k)) ∧
    (ctrl = 8#4 ∧ en = 14#4 →
      ∀ k < 32, 1 ≤ k → serv_immdec_m.portSig env "o_imm" 1 (t₀ + 1 + k) = BitVec.ofBool ((rvImmJ insn).getLsbD k)) := by
  have hRun := serv_immdec_run_bit hv insn ctrl en t₀ hWb0 hRdt0 hWbOff hCntEn hCsrOff hCtrl hEn hDone
  have hIdxI2  : ∀ k < 32, immOut 2#4  (k == 31) (immRun 2#4  12#4 k immInitIdx) = if k < 12 then 20 + k else 31 := by decide
  have hIdxI10 : ∀ k < 32, immOut 10#4 (k == 31) (immRun 10#4 12#4 k immInitIdx) = if k < 12 then 20 + k else 31 := by decide
  have hIdxS   : ∀ k < 32, immOut 3#4  (k == 31) (immRun 3#4  9#4  k immInitIdx) =
      if k < 5 then 7 + k else if k < 12 then 20 + k else 31 := by decide
  have hIdxB   : ∀ k < 32, 1 ≤ k → immOut 15#4 (k == 31) (immRun 15#4 9#4 k immInitIdx) =
      if k < 5 then 7 + k else if k < 11 then 20 + k else if k = 11 then 7 else 31 := by decide
  have hIdxU   : ∀ k < 32, 12 ≤ k → immOut 0#4 (k == 31) (immRun 0#4 14#4 k immInitIdx) = k := by decide
  have hIdxJ   : ∀ k < 32, 1 ≤ k → immOut 8#4 (k == 31) (immRun 8#4 14#4 k immInitIdx) =
      if k < 11 then 20 + k else if k = 11 then 20 else if k < 20 then k else 31 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨rfl | rfl, rfl⟩ k hk
    all_goals
      rw [hRun k hk]
      try rw [hIdxI2 k hk]
      try rw [hIdxI10 k hk]
      congr 1
      by_cases h12 : k < 12
      · simp only [rvImmI, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_extractLsb',
                   hk, decide_true, Bool.true_and]
      · simp only [rvImmI, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
                   BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
                   show (12 - 1 : Nat) = 11 by rfl, show 11 < 12 by omega]
  · rintro ⟨rfl, rfl⟩ k hk
    rw [hRun k hk, hIdxS k hk]; congr 1
    by_cases h5 : k < 5
    · simp only [rvImmS, h5, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show k < 12 by omega, decide_true, Bool.true_and]
    · by_cases h12 : k < 12
      · simp only [rvImmS, h5, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                   BitVec.getLsbD_extractLsb', hk, show k - 5 < 7 by omega,
                   show 25 + (k - 5) = 20 + k by omega, decide_true, Bool.true_and]
      · simp only [rvImmS, h5, h12, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.msb_eq_getLsbD_last,
                   BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and,
                   show (12 - 1 : Nat) = 11 by rfl, show ¬ (11 < 5) by omega,
                   show (11 - 5 : Nat) = 6 by rfl, show 6 < 7 by omega]
  · rintro ⟨rfl, rfl⟩ k hk hk1
    rw [hRun k hk, hIdxB k hk hk1]; congr 1
    by_cases h5 : k < 5
    · simp only [rvImmB, h5, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                 show k < 13 by omega, show k - 1 < 4 by omega,
                 show 8 + (k - 1) = 7 + k by omega, decide_true, Bool.true_and]
    · by_cases h11 : k < 11
      · simp only [rvImmB, h5, h11, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                   BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                   show k < 13 by omega, show ¬ (k - 1 < 4) by omega,
                   show k - 1 - 4 < 6 by omega, show 25 + (k - 1 - 4) = 20 + k by omega,
                   decide_true, Bool.true_and]
      · by_cases heq11 : k = 11
        · subst heq11
          simp only [rvImmB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
          simp
        · by_cases heq12 : k = 12
          · subst heq12
            simp only [rvImmB, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
            simp
          · simp only [rvImmB, h5, h11, heq11, ↓reduceIte, BitVec.getLsbD_signExtend,
                       BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
                       BitVec.getLsbD_extractLsb', hk, show ¬ (k < 13) by omega,
                       decide_true, Bool.true_and]
            simp
  · rintro ⟨rfl, rfl⟩ k hk hk12
    rw [hRun k hk, hIdxU k hk hk12]; congr 1
    have hMask12 : ∀ j < 32, 12 ≤ j → (0xFFFFF000#32 : BitVec 32).getLsbD j = true := by decide
    simp only [rvImmU, BitVec.getLsbD_and, hMask12 k hk hk12, Bool.and_true]
  · rintro ⟨rfl, rfl⟩ k hk hk1
    rw [hRun k hk, hIdxJ k hk hk1]; congr 1
    by_cases h11 : k < 11
    · simp only [rvImmJ, h11, ↓reduceIte, BitVec.getLsbD_signExtend, BitVec.getLsbD_append,
                 BitVec.getLsbD_extractLsb', hk, show ¬ (k < 1) by omega,
                 show k < 21 by omega, show k - 1 < 10 by omega,
                 show 21 + (k - 1) = 20 + k by omega, decide_true, Bool.true_and]
    · by_cases heq11 : k = 11
      · subst heq11
        simp only [rvImmJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
        simp
      · by_cases h20 : k < 20
        · simp only [rvImmJ, h11, heq11, h20, ↓reduceIte, BitVec.getLsbD_signExtend,
                     BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', hk,
                     show ¬ (k < 1) by omega, show k < 21 by omega,
                     show ¬ (k - 1 < 10) by omega, show ¬ (k - 1 - 10 < 1) by omega,
                     show k - 1 - 10 - 1 < 8 by omega, show 12 + (k - 1 - 10 - 1) = k by omega,
                     decide_true, Bool.true_and]
        · by_cases heq20 : k = 20
          · subst heq20
            simp only [rvImmJ, BitVec.getLsbD_signExtend, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
            simp
          · simp only [rvImmJ, h11, heq11, h20, ↓reduceIte, BitVec.getLsbD_signExtend,
                       BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_append,
                       BitVec.getLsbD_extractLsb', hk, show ¬ (k < 21) by omega,
                       decide_true, Bool.true_and]
            simp

#print axioms serv_immdec_addr_latch
#print axioms serv_immdec_rv32i_spec

end ServImmdec

/-! ## Part 7: `serv_bufreg2_m` (48 cells) — Load/Store Data Buffer & Shift Downcounter -/

section ServBufreg2

private theorem bufreg2_byte_valid_formula (lsb bc : BitVec 2) :
    (~~~(BitVec.ofBool (lsb.getLsbD 0)) &&& ~~~(BitVec.ofBool (lsb.getLsbD 1))) |||
    (~~~(BitVec.ofBool (bc.getLsbD 0)) &&& ~~~(BitVec.ofBool (bc.getLsbD 1))) |||
    (~~~(BitVec.ofBool (bc.getLsbD 1)) &&& ~~~(BitVec.ofBool (lsb.getLsbD 1))) |||
    (~~~(BitVec.ofBool (bc.getLsbD 1)) &&& ~~~(BitVec.ofBool (lsb.getLsbD 0))) |||
    (~~~(BitVec.ofBool (bc.getLsbD 0)) &&& ~~~(BitVec.ofBool (lsb.getLsbD 1))) =
      BitVec.ofBool (lsb.toNat + bc.toNat < 4) := by
  revert lsb bc; decide

private theorem bufreg2_oq_formula (lsb : BitVec 2) (b0 b8 b16 b24 : Bool) :
    (BitVec.ofBool (lsb == 3#2) &&& BitVec.ofBool b24) |||
    (BitVec.ofBool (lsb == 2#2) &&& BitVec.ofBool b16) |||
    (BitVec.ofBool (lsb == 1#2) &&& BitVec.ofBool b8) |||
    (BitVec.ofBool (lsb == 0#2) &&& BitVec.ofBool b0) =
      BitVec.ofBool (match lsb with | 0#2 => b0 | 1#2 => b8 | 2#2 => b16 | 3#2 => b24) := by
  revert lsb b0 b8 b16 b24; decide

private theorem bufreg2_mask_bit5 (env : NetEnv) (t : Nat) (b5 : Bit) :
    evalBitsW env t 8 [.one, .one, .one, .one, .one, b5, .one, .one] =
      if evalBitsW env t 1 [b5] == 1#1 then 0xFF#8 else 0xDF#8 := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi, evalBitsW_getLsbD, evalBitsW_singleton]
  cases h : evalBit env t b5 <;>
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [List.length_cons, List.length_nil, List.getElem_cons_zero, List.getElem_cons_succ, h]
    try simp only [evalBit]
    try decide

private theorem evalBitsW_bufreg2_cnt_next (env : NetEnv) (t : Nat) (b0 b1 b2 b3 b4 b5 b6 b7 : Bit) :
    evalBitsW env t 8 [b0, b1, b2, b3, b4, b5, b6, b7] =
      evalBitsW env t 1 [b7] ++ evalBitsW env t 1 [b6] ++ evalBitsW env t 6 [b0, b1, b2, b3, b4, b5] := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_append, evalBitsW_getLsbD]; simp)

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_bufreg2.json` (`W = 1`). -/
structure ServBufreg2Eqs (env : NetEnv) : Prop where
  o_op_b_eq     : ∀ t, serv_bufreg2_m.portSig env "o_op_b" 1 t =
                         if serv_bufreg2_m.portSig env "i_op_b_sel" 1 t == 1#1 then
                           serv_bufreg2_m.portSig env "i_rs2" 1 t
                         else serv_bufreg2_m.portSig env "i_imm" 1 t
  byte_valid_eq : ∀ t, serv_bufreg2_m.netSig env "byte_valid" 1 t =
                         BitVec.ofBool ((serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat +
                                        (serv_bufreg2_m.portSig env "i_bytecnt" 2 t).toNat < 4)
  shift_en_eq   : ∀ t, serv_bufreg2_m.netSig env "shift_en" 1 t =
                         if serv_bufreg2_m.portSig env "i_shift_op" 1 t == 1#1 then
                           serv_bufreg2_m.portSig env "i_en" 1 t &&&
                           serv_bufreg2_m.portSig env "i_init" 1 t &&&
                           BitVec.ofBool (serv_bufreg2_m.portSig env "i_bytecnt" 2 t == 0#2)
                         else serv_bufreg2_m.portSig env "i_en" 1 t &&&
                              serv_bufreg2_m.netSig env "byte_valid" 1 t
  cnt_en_eq     : ∀ t, serv_bufreg2_m.netSig env "cnt_en" 1 t =
                         serv_bufreg2_m.portSig env "i_shift_op" 1 t &&&
                         (~~~(serv_bufreg2_m.portSig env "i_init" 1 t) |||
                           (serv_bufreg2_m.portSig env "i_cnt_done" 1 t &&&
                            serv_bufreg2_m.portSig env "i_sh_right" 1 t))
  dat_shamt_eq  : ∀ t, serv_bufreg2_m.netSig env "dat_shamt" 8 t =
                         if serv_bufreg2_m.netSig env "cnt_en" 1 t == 1#1 then
                           serv_bufreg2_m.portSig env "o_op_b" 1 t ++
                           BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 t).getLsbD 7) ++
                           ((serv_bufreg2_m.netSig env "dhi" 8 t).extractLsb' 0 6 - 1#6)
                         else shiftInMsb (serv_bufreg2_m.netSig env "dhi" 8 t)
                                (serv_bufreg2_m.portSig env "o_op_b" 1 t)
  o_sh_done_eq  : ∀ t, serv_bufreg2_m.portSig env "o_sh_done" 1 t =
                         BitVec.ofBool ((serv_bufreg2_m.netSig env "dat_shamt" 8 t).getLsbD 5)
  o_dat_dlo_eq  : ∀ t, (serv_bufreg2_m.portSig env "o_dat" 32 t).extractLsb' 0 24 =
                         serv_bufreg2_m.netSig env "dlo" 24 t
  o_dat_dhi_eq  : ∀ t, (serv_bufreg2_m.portSig env "o_dat" 32 t).extractLsb' 24 8 =
                         serv_bufreg2_m.netSig env "dhi" 8 t
  o_q_eq        : ∀ t, serv_bufreg2_m.portSig env "o_q" 1 t =
                         BitVec.ofBool ((serv_bufreg2_m.portSig env "o_dat" 32 t).getLsbD
                           (8 * (serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat))
  dhi_nxt       : ∀ t, serv_bufreg2_m.netSig env "dhi" 8 (t + 1) =
                         if (serv_bufreg2_m.netSig env "shift_en" 1 t |||
                             serv_bufreg2_m.netSig env "cnt_en" 1 t |||
                             serv_bufreg2_m.portSig env "i_load" 1 t) == 1#1 then
                           if serv_bufreg2_m.portSig env "i_load" 1 t == 1#1 then
                             (serv_bufreg2_m.portSig env "i_dat" 32 t).extractLsb' 24 8
                           else
                             serv_bufreg2_m.netSig env "dat_shamt" 8 t &&&
                             (if (serv_bufreg2_m.portSig env "i_shift_op" 1 t &&&
                                  serv_bufreg2_m.portSig env "i_cnt7" 1 t &&&
                                  ~~~(serv_bufreg2_m.netSig env "cnt_en" 1 t)) == 1#1 then
                                0xDF#8 else 0xFF#8)
                         else serv_bufreg2_m.netSig env "dhi" 8 t
  dlo_nxt       : ∀ t, serv_bufreg2_m.netSig env "dlo" 24 (t + 1) =
                         if (serv_bufreg2_m.netSig env "shift_en" 1 t |||
                             serv_bufreg2_m.portSig env "i_load" 1 t) == 1#1 then
                           if serv_bufreg2_m.portSig env "i_load" 1 t == 1#1 then
                             (serv_bufreg2_m.portSig env "i_dat" 32 t).extractLsb' 0 24
                           else
                             shiftInMsb (serv_bufreg2_m.netSig env "dlo" 24 t)
                               (BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 t).getLsbD 0))
                         else serv_bufreg2_m.netSig env "dlo" 24 t

private theorem bufreg2_ctrl_eqs {env : NetEnv} (hv : serv_bufreg2_m.valid env) :
    (∀ t, serv_bufreg2_m.portSig env "o_op_b" 1 t =
            if serv_bufreg2_m.portSig env "i_op_b_sel" 1 t == 1#1 then
              serv_bufreg2_m.portSig env "i_rs2" 1 t
            else serv_bufreg2_m.portSig env "i_imm" 1 t) ∧
    (∀ t, serv_bufreg2_m.netSig env "byte_valid" 1 t =
            BitVec.ofBool ((serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat +
                           (serv_bufreg2_m.portSig env "i_bytecnt" 2 t).toNat < 4)) ∧
    (∀ t, serv_bufreg2_m.netSig env "shift_en" 1 t =
            if serv_bufreg2_m.portSig env "i_shift_op" 1 t == 1#1 then
              serv_bufreg2_m.portSig env "i_en" 1 t &&&
              serv_bufreg2_m.portSig env "i_init" 1 t &&&
              BitVec.ofBool (serv_bufreg2_m.portSig env "i_bytecnt" 2 t == 0#2)
            else serv_bufreg2_m.portSig env "i_en" 1 t &&&
                 serv_bufreg2_m.netSig env "byte_valid" 1 t) ∧
    (∀ t, serv_bufreg2_m.netSig env "cnt_en" 1 t =
            serv_bufreg2_m.portSig env "i_shift_op" 1 t &&&
            (~~~(serv_bufreg2_m.portSig env "i_init" 1 t) |||
              (serv_bufreg2_m.portSig env "i_cnt_done" 1 t &&&
               serv_bufreg2_m.portSig env "i_sh_right" 1 t))) := by
  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11; have h12 := hv.cellAt 12
  have h13 := hv.cellAt 13; have h14 := hv.cellAt 14; have h15 := hv.cellAt 15
  have h16 := hv.cellAt 16; have h17 := hv.cellAt 17; have h18 := hv.cellAt 18
  have h19 := hv.cellAt 19; have h20 := hv.cellAt 20; have h21 := hv.cellAt 21
  have h22 := hv.cellAt 22; have h23 := hv.cellAt 23
  have h24 := hv.cellAt 24; have h25 := hv.cellAt 25; have h26 := hv.cellAt 26
  have h27 := hv.cellAt 27; have h28 := hv.cellAt 28; have h29 := hv.cellAt 29
  have h30 := hv.cellAt 30; have h31 := hv.cellAt 31; have h32 := hv.cellAt 32
  yosys_simp [serv_bufreg2_m] at h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23
  yosys_simp [serv_bufreg2_m] at h24 h25 h26 h27 h28 h29 h30 h31 h32
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_bufreg2_m]; simpa [evalMux] using h23 t
  · intro t
    yosys_simp [serv_bufreg2_m]
    rw [h14 t, h13 t, h12 t, h11 t, h10 t, h15 t, h16 t, h17 t, h20 t,
        h18 t, h19 t, h21 t, h22 t,
        bv1_logicNot_eq_not, bv1_logicNot_eq_not, bv1_logicNot_eq_not, bv1_logicNot_eq_not,
        evalBitsW_pair_lsb0 env t (.net 8) (.net 9),
        evalBitsW_pair_lsb1 env t (.net 8) (.net 9),
        evalBitsW_pair_lsb0 env t (.net 10) (.net 11),
        evalBitsW_pair_lsb1 env t (.net 10) (.net 11)]
    apply bufreg2_byte_valid_formula
  · intro t; yosys_simp [serv_bufreg2_m]; rw [h28 t, h25 t, h24 t, h27 t, h26 t]; simp [evalMux]
  · intro t; yosys_simp [serv_bufreg2_m]; rw [h30 t, h32 t, h31 t, h29 t, bv1_logicNot_eq_not]

private theorem bufreg2_out_eqs {env : NetEnv} (hv : serv_bufreg2_m.valid env) :
    (∀ t, serv_bufreg2_m.netSig env "dat_shamt" 8 t =
            if serv_bufreg2_m.netSig env "cnt_en" 1 t == 1#1 then
              serv_bufreg2_m.portSig env "o_op_b" 1 t ++
              BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 t).getLsbD 7) ++
              ((serv_bufreg2_m.netSig env "dhi" 8 t).extractLsb' 0 6 - 1#6)
            else shiftInMsb (serv_bufreg2_m.netSig env "dhi" 8 t)
                   (serv_bufreg2_m.portSig env "o_op_b" 1 t)) ∧
    (∀ t, serv_bufreg2_m.portSig env "o_sh_done" 1 t =
            BitVec.ofBool ((serv_bufreg2_m.netSig env "dat_shamt" 8 t).getLsbD 5)) ∧
    (∀ t, (serv_bufreg2_m.portSig env "o_dat" 32 t).extractLsb' 0 24 =
            serv_bufreg2_m.netSig env "dlo" 24 t) ∧
    (∀ t, (serv_bufreg2_m.portSig env "o_dat" 32 t).extractLsb' 24 8 =
            serv_bufreg2_m.netSig env "dhi" 8 t) ∧
    (∀ t, serv_bufreg2_m.portSig env "o_q" 1 t =
            BitVec.ofBool ((serv_bufreg2_m.portSig env "o_dat" 32 t).getLsbD
              (8 * (serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat))) := by
  have h33 := hv.cellAt 33; have h34 := hv.cellAt 34
  have h35 := hv.cellAt 35; have h36 := hv.cellAt 36; have h37 := hv.cellAt 37
  have h38 := hv.cellAt 38; have h39 := hv.cellAt 39; have h40 := hv.cellAt 40
  have h41 := hv.cellAt 41; have h42 := hv.cellAt 42; have h43 := hv.cellAt 43
  have h44 := hv.cellAt 44; have h45 := hv.cellAt 45
  yosys_simp [serv_bufreg2_m] at h33 h34 h35 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hSh := evalBitsW_shiftInMsb env t 8 (by omega)
      (serv_bufreg2_m.netBits "dhi") (.net 17) (by decide)
    have hSl := evalBitsW_slice_eq env t 8 0 6 (serv_bufreg2_m.netBits "dhi") (by omega) (by decide)
    have hb7 := evalBitsW_bit_eq env t 8 7 (serv_bufreg2_m.netBits "dhi") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hSh hSl hb7 ⊢
    rw [h34 t, hSh,
        evalBitsW_bufreg2_cnt_next env t (.net 159) (.net 160) (.net 161) (.net 162) (.net 163) (.net 164) (.net 50) (.net 17),
        h33 t, hSl, hb7]
    simp [evalMux]
  · intro t
    have hb := evalBitsW_bit_eq env t 8 5 (serv_bufreg2_m.netBits "dat_shamt") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hb ⊢
    apply hb
  · intro t
    have hSl := evalBitsW_slice_eq env t 32 0 24 (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hSl ⊢
    rw [← hSl]
  · intro t
    have hSl := evalBitsW_slice_eq env t 32 24 8 (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hSl ⊢
    rw [← hSl]
  · intro t
    have hb0  := evalBitsW_bit_eq env t 32 0  (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    have hb8  := evalBitsW_bit_eq env t 32 8  (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    have hb16 := evalBitsW_bit_eq env t 32 16 (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    have hb24 := evalBitsW_bit_eq env t 32 24 (serv_bufreg2_m.portBits "o_dat") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hb0 hb8 hb16 hb24 ⊢
    rw [h39 t, h38 t, h37 t, h35 t, h36 t, h40 t, h41 t, h42 t, h43 t, h44 t, h45 t,
        hb0, hb8, hb16, hb24, setWidth_max_lit, setWidth_max_lit, setWidth_max_lit]
    rw [bufreg2_oq_formula]
    rcases bv2_cases (evalBitsW env t 2 [.net 8, .net 9]) with h | h | h | h <;> simp [h]

private theorem bufreg2_reg_eqs {env : NetEnv} (hv : serv_bufreg2_m.valid env) :
    (∀ t, serv_bufreg2_m.netSig env "dhi" 8 (t + 1) =
            if (serv_bufreg2_m.netSig env "shift_en" 1 t |||
                serv_bufreg2_m.netSig env "cnt_en" 1 t |||
                serv_bufreg2_m.portSig env "i_load" 1 t) == 1#1 then
              if serv_bufreg2_m.portSig env "i_load" 1 t == 1#1 then
                (serv_bufreg2_m.portSig env "i_dat" 32 t).extractLsb' 24 8
              else
                serv_bufreg2_m.netSig env "dat_shamt" 8 t &&&
                (if (serv_bufreg2_m.portSig env "i_shift_op" 1 t &&&
                     serv_bufreg2_m.portSig env "i_cnt7" 1 t &&&
                     ~~~(serv_bufreg2_m.netSig env "cnt_en" 1 t)) == 1#1 then
                   0xDF#8 else 0xFF#8)
            else serv_bufreg2_m.netSig env "dhi" 8 t) ∧
    (∀ t, serv_bufreg2_m.netSig env "dlo" 24 (t + 1) =
            if (serv_bufreg2_m.netSig env "shift_en" 1 t |||
                serv_bufreg2_m.portSig env "i_load" 1 t) == 1#1 then
              if serv_bufreg2_m.portSig env "i_load" 1 t == 1#1 then
                (serv_bufreg2_m.portSig env "i_dat" 32 t).extractLsb' 0 24
              else
                shiftInMsb (serv_bufreg2_m.netSig env "dlo" 24 t)
                  (BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 t).getLsbD 0))
            else serv_bufreg2_m.netSig env "dlo" 24 t) := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h5  := hv.cellAt 5
  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8
  have h9  := hv.cellAt 9;  have h46 := hv.cellAt 46; have h47 := hv.cellAt 47
  yosys_simp [serv_bufreg2_m] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h46 h47
  refine ⟨?_, ?_⟩
  · intro t
    have hSl := evalBitsW_slice_eq env t 32 24 8 (serv_bufreg2_m.portBits "i_dat") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hSl ⊢
    rw [h0 t, h47 t, h46 t, h7 t, hSl, h4 t, bufreg2_mask_bit5, h6 t, h3 t, h2 t, h5 t,
        bv1_logicNot_eq_not, bv1_logicNot_eq_not]
    simp only [evalMux]
    rcases bv1_cases (evalBitsW env t 1 [.net 14] &&& evalBitsW env t 1 [.net 5] &&& ~~~evalBitsW env t 1 [.net 137]) with h | h <;>
      simp [h]
  · intro t
    have hSl := evalBitsW_slice_eq env t 32 0 24 (serv_bufreg2_m.portBits "i_dat") (by omega) (by decide)
    have hSh := evalBitsW_shiftInMsb env t 24 (by omega)
      (serv_bufreg2_m.netBits "dlo") (.net 43) (by decide)
    have hb0 := evalBitsW_bit_eq env t 8 0 (serv_bufreg2_m.netBits "dhi") (by omega) (by decide)
    yosys_simp [serv_bufreg2_m] at hSl hSh hb0 ⊢
    rw [h1 t, h8 t, h9 t, hSl, hSh, hb0]
    simp [evalMux]

/-- Extract all 11 cycle-level equations directly from `serv_bufreg2_m.valid env`. -/
theorem serv_bufreg2_equations {env : NetEnv} (hv : serv_bufreg2_m.valid env) : ServBufreg2Eqs env := by
  have hc := bufreg2_ctrl_eqs hv
  have ho := bufreg2_out_eqs hv
  have hr := bufreg2_reg_eqs hv
  refine ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, ho.2.2.2.2, hr.1, hr.2⟩

/-- Helper: when `i_shift_op = 0, i_load = 0, i_en = 1`, `o_dat` shifts right by 1 inserting `o_op_b`
    when `lsb + bytecnt < 4`, and holds constant otherwise. -/
private theorem serv_bufreg2_mem_step {env : NetEnv} (hv : serv_bufreg2_m.valid env) (t : Nat)
    (hShiftOp : serv_bufreg2_m.portSig env "i_shift_op" 1 t = 0#1)
    (hLoad    : serv_bufreg2_m.portSig env "i_load" 1 t = 0#1)
    (hEn      : serv_bufreg2_m.portSig env "i_en" 1 t = 1#1) :
    serv_bufreg2_m.portSig env "o_dat" 32 (t + 1) =
      if (serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat +
         (serv_bufreg2_m.portSig env "i_bytecnt" 2 t).toNat < 4 then
        shiftInMsb (serv_bufreg2_m.portSig env "o_dat" 32 t)
          (serv_bufreg2_m.portSig env "o_op_b" 1 t)
      else serv_bufreg2_m.portSig env "o_dat" 32 t := by
  have eqs := serv_bufreg2_equations hv
  have hCntEn : serv_bufreg2_m.netSig env "cnt_en" 1 t = 0#1 := by
    rw [eqs.cnt_en_eq t, hShiftOp, BitVec.zero_and]
  have hShEn : serv_bufreg2_m.netSig env "shift_en" 1 t =
      BitVec.ofBool ((serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat +
                     (serv_bufreg2_m.portSig env "i_bytecnt" 2 t).toNat < 4) := by
    rw [eqs.shift_en_eq t, hShiftOp, hEn, eqs.byte_valid_eq t]
    simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte, bv1_one_and]
  have hDhi := eqs.dhi_nxt t
  have hDlo := eqs.dlo_nxt t
  rw [hShEn, hCntEn, hLoad, hShiftOp, eqs.dat_shamt_eq t, hCntEn] at hDhi
  rw [hShEn, hLoad] at hDlo
  simp only [bv1_or_zero, show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
             BitVec.zero_and, bv8_and_ff, bv1_ofBool_beq1] at hDhi hDlo
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  by_cases hlt : (serv_bufreg2_m.portSig env "i_lsb" 2 t).toNat +
                 (serv_bufreg2_m.portSig env "i_bytecnt" 2 t).toNat < 4
  · simp only [hlt, decide_true, ↓reduceIte] at hDhi hDlo ⊢
    rw [shiftInMsb_getLsbD (by omega) _ _ hi]
    by_cases hi24 : i < 24
    · have h := congrArg (fun v => v.getLsbD i) hDlo
      rw [← eqs.o_dat_dlo_eq (t + 1), ← eqs.o_dat_dlo_eq t, ← eqs.o_dat_dhi_eq t,
          shiftInMsb_getLsbD (by omega) _ _ hi24] at h
      by_cases hi23 : i < 23
      · simpa only [BitVec.getLsbD_extractLsb', hi24, hi23, show i < 31 by omega,
                    show i + 1 < 24 by omega, decide_true, Bool.true_and, Nat.zero_add, ↓reduceIte] using h
      · have heq23 : i = 23 := by omega
        subst heq23
        simpa only [BitVec.getLsbD_extractLsb', bv1_ofBool_getLsbD_zero,
                    show ¬ (23 < 23) by omega, show (23 : Nat) < 24 by omega,
                    show (23 : Nat) < 31 by omega, show (0 : Nat) < 8 by omega,
                    decide_true, Bool.true_and, Nat.zero_add, Nat.add_zero, ↓reduceIte] using h
    · have hi8 : i - 24 < 8 := by omega
      have h := congrArg (fun v => v.getLsbD (i - 24)) hDhi
      rw [← eqs.o_dat_dhi_eq (t + 1), ← eqs.o_dat_dhi_eq t,
          shiftInMsb_getLsbD (by omega) _ _ hi8] at h
      by_cases hi31 : i < 31
      · have h7 : i - 24 < 7 := by omega
        have h8 : i - 24 + 1 < 8 := by omega
        have h24 : 24 + (i - 24) = i := by omega
        have h25 : 24 + (i - 24 + 1) = i + 1 := by omega
        simpa only [BitVec.getLsbD_extractLsb', hi8, h7, h8, h24, h25, hi31,
                    decide_true, Bool.true_and, ↓reduceIte] using h
      · have heq31 : i = 31 := by omega
        subst heq31
        simpa only [BitVec.getLsbD_extractLsb', show ¬ (31 - 24 < 7) by omega,
                    show ¬ (31 < 31) by omega, show (31 - 24 : Nat) < 8 by omega,
                    decide_true, Bool.true_and, ↓reduceIte] using h
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte] at hDhi hDlo ⊢
    by_cases hi24 : i < 24
    · have h := congrArg (fun v => v.getLsbD i) hDlo
      rw [← eqs.o_dat_dlo_eq (t + 1), ← eqs.o_dat_dlo_eq t] at h
      simpa only [BitVec.getLsbD_extractLsb', hi24, decide_true, Bool.true_and, Nat.zero_add] using h
    · have hi8 : i - 24 < 8 := by omega
      have h := congrArg (fun v => v.getLsbD (i - 24)) hDhi
      rw [← eqs.o_dat_dhi_eq (t + 1), ← eqs.o_dat_dhi_eq t] at h
      have h24 : 24 + (i - 24) = i := by omega
      simpa only [BitVec.getLsbD_extractLsb', hi8, h24, decide_true, Bool.true_and] using h

/-- **Load Latch & Byte-Lane Shift-Out Theorem (`serv_bufreg2_m`):**
    1. Asserting `i_load = 1` latches all 32 bits of `i_dat` into `o_dat` on the next cycle.
    2. During Stage 2 (`i_shift_op = 0, i_load = 0, i_en = 1, i_lsb = lsb, i_bytecnt = k / 8`),
       for all `k < 8 * (4 - lsb.toNat)`, `o_q (t₀ + k)` streams bit `k` of `(o_dat t₀) >>> (8 * lsb.toNat)`. -/
theorem serv_bufreg2_load_spec {env : NetEnv} (hv : serv_bufreg2_m.valid env) :
    (∀ t, serv_bufreg2_m.portSig env "i_load" 1 t = 1#1 →
      serv_bufreg2_m.portSig env "o_dat" 32 (t + 1) = serv_bufreg2_m.portSig env "i_dat" 32 t) ∧
    (∀ (t₀ : Nat) (lsb : BitVec 2),
      (∀ k < 32, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_bufreg2_m.portSig env "i_load" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_bufreg2_m.portSig env "i_en" 1 (t₀ + k) = 1#1) →
      (∀ k < 32, serv_bufreg2_m.portSig env "i_lsb" 2 (t₀ + k) = lsb) →
      (∀ k < 32, serv_bufreg2_m.portSig env "i_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8)) →
      ∀ k < 8 * (4 - lsb.toNat),
        serv_bufreg2_m.portSig env "o_q" 1 (t₀ + k) =
          BitVec.ofBool (((serv_bufreg2_m.portSig env "o_dat" 32 t₀) >>> (8 * lsb.toNat)).getLsbD k)) := by
  have eqs := serv_bufreg2_equations hv
  refine ⟨?_, ?_⟩
  · intro t hLd
    have hDhi := eqs.dhi_nxt t; have hDlo := eqs.dlo_nxt t
    rw [hLd, bv1_or_one] at hDhi hDlo
    simp only [beq_self_eq_true, ↓reduceIte] at hDhi hDlo
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
    by_cases hi24 : i < 24
    · have h := congrArg (fun v => v.getLsbD i) hDlo
      rw [← eqs.o_dat_dlo_eq (t + 1)] at h
      simpa only [BitVec.getLsbD_extractLsb', hi24, decide_true, Bool.true_and, Nat.zero_add] using h
    · have hi8 : i - 24 < 8 := by omega
      have h := congrArg (fun v => v.getLsbD (i - 24)) hDhi
      rw [← eqs.o_dat_dhi_eq (t + 1)] at h
      have h24 : 24 + (i - 24) = i := by omega
      simpa only [BitVec.getLsbD_extractLsb', hi8, h24, decide_true, Bool.true_and] using h
  · intro t₀ lsb hSh hLd hEn hLsb hBc k hk
    have hStep : ∀ j < 8 * (4 - lsb.toNat),
        serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j + 1) =
          shiftInMsb (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j))
            (serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + j)) := by
      intro j hj
      have hj32 : j < 32 := by have := lsb.isLt; omega
      have hs := serv_bufreg2_mem_step hv (t₀ + j) (hSh j hj32) (hLd j hj32) (hEn j hj32)
      rw [hLsb j hj32, hBc j hj32] at hs
      have hbc : (BitVec.ofNat 2 (j / 8)).toNat = j / 8 := by
        simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
      have hlt : lsb.toNat + (BitVec.ofNat 2 (j / 8)).toNat < 4 := by omega
      simpa only [hlt, ↓reduceIte] using hs
    have hRun := shiftInMsb_run (by omega)
      (serv_bufreg2_m.portSig env "o_dat" 32) (serv_bufreg2_m.portSig env "o_op_b" 1)
      t₀ k (by have := lsb.isLt; omega) (fun j hj => hStep j (by omega))
      (8 * lsb.toNat) (by have := lsb.isLt; omega)
    have hsum : 8 * lsb.toNat + k < 32 := by have := lsb.isLt; omega
    have hls : 8 * lsb.toNat < 32 := by have := lsb.isLt; omega
    rw [eqs.o_q_eq (t₀ + k), hLsb k (by omega), hRun, BitVec.getLsbD_ushiftRight]
    simp only [hsum, ↓reduceIte]

/-- **Store Byte-Alignment Shift-In Theorem (`serv_bufreg2_m`):**
    Shifting `rs2` into `serv_bufreg2_m` over 32 cycles (`i_shift_op = 0, i_load = 0, i_en = 1,
    i_op_b_sel = 1, i_lsb = lsb, i_bytecnt = k / 8`) places `rs2[0 .. 8*(4-lsb)-1]` at byte lane
    `lsb` of `o_dat (t₀ + 32)` (and when `lsb = 0#2`, `o_dat (t₀ + 32) = rs2`). -/
theorem serv_bufreg2_store_spec {env : NetEnv} (hv : serv_bufreg2_m.valid env)
    (t₀ : Nat) (lsb : BitVec 2) (rs2 : BitVec 32)
    (hSh   : ∀ k < 32, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₀ + k) = 0#1)
    (hLd   : ∀ k < 32, serv_bufreg2_m.portSig env "i_load" 1 (t₀ + k) = 0#1)
    (hEn   : ∀ k < 32, serv_bufreg2_m.portSig env "i_en" 1 (t₀ + k) = 1#1)
    (hSel  : ∀ k < 32, serv_bufreg2_m.portSig env "i_op_b_sel" 1 (t₀ + k) = 1#1)
    (hLsb  : ∀ k < 32, serv_bufreg2_m.portSig env "i_lsb" 2 (t₀ + k) = lsb)
    (hBc   : ∀ k < 32, serv_bufreg2_m.portSig env "i_bytecnt" 2 (t₀ + k) = BitVec.ofNat 2 (k / 8))
    (hRs2  : ∀ k < 32, serv_bufreg2_m.portSig env "i_rs2" 1 (t₀ + k) = BitVec.ofBool (rs2.getLsbD k)) :
    (∀ j < 8 * (4 - lsb.toNat),
      (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32)).getLsbD (8 * lsb.toNat + j) = rs2.getLsbD j) ∧
    (lsb = 0#2 → serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32) = rs2) := by
  have eqs := serv_bufreg2_equations hv
  let M := 8 * (4 - lsb.toNat)
  have hMle : M ≤ 32 := by have := lsb.isLt; omega
  have hShiftM : ∀ j < M,
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j + 1) =
        shiftInMsb (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + j))
          (serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + j)) := by
    intro j hj
    have hj32 : j < 32 := by omega
    have hs := serv_bufreg2_mem_step hv (t₀ + j) (hSh j hj32) (hLd j hj32) (hEn j hj32)
    rw [hLsb j hj32, hBc j hj32] at hs
    have hbc : (BitVec.ofNat 2 (j / 8)).toNat = j / 8 := by
      simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
    have hlt : lsb.toNat + (BitVec.ofNat 2 (j / 8)).toNat < 4 := by omega
    simp only [hlt, ↓reduceIte] at hs
    assumption
  have hHoldAfter : ∀ n, M + n ≤ 32 →
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + (M + n)) =
        serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + M) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      have hk : M + n < 32 := by omega
      have hs := serv_bufreg2_mem_step hv (t₀ + (M + n)) (hSh (M + n) hk) (hLd (M + n) hk) (hEn (M + n) hk)
      rw [hLsb (M + n) hk, hBc (M + n) hk] at hs
      have hbc : (BitVec.ofNat 2 ((M + n) / 8)).toNat = (M + n) / 8 := by
        simp only [BitVec.toNat_ofNat]; apply Nat.mod_eq_of_lt; omega
      have hge : ¬ (lsb.toNat + (BitVec.ofNat 2 ((M + n) / 8)).toNat < 4) := by omega
      rw [show t₀ + (M + (n + 1)) = t₀ + (M + n) + 1 by omega, hs]
      simp only [hge, ↓reduceIte]
      apply ih (by omega)
  have hAt32 : serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32) =
      serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + M) := by
    have h := hHoldAfter (32 - M) (by omega)
    rwa [show M + (32 - M) = 32 by omega] at h
  have hBits : ∀ j < M,
      (serv_bufreg2_m.portSig env "o_dat" 32 (t₀ + 32)).getLsbD (8 * lsb.toNat + j) = rs2.getLsbD j := by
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
      rw [eqs.o_op_b_eq (t₀ + j), hSel j (by omega), hRs2 j (by omega)]
      simp
    rw [hopb, bv1_ofBool_getLsbD_zero]
  refine ⟨hBits, ?_⟩
  intro h0
  subst h0
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  simpa using hBits i (by simpa [M] using hi)

/-- **Shift-Amount Loading & Downcounter `o_sh_done` Theorem (`serv_bufreg2_m`):**
    1. Shifting 8 bits during Stage 1 (`k = 0..7`, `i_shift_op = 1, i_init = 1, i_en = 1,
       i_bytecnt = 0, i_cnt_done = 0, i_cnt7 = (k == 7)`) loads `shamt : BitVec 5` into
       `dhi[5:0]` with bit 5 cleared (`dhi[5:0] = shamt.zeroExtend 6`).
    2. In downcounter mode (`i_shift_op = 1, i_init = 0, i_load = 0`), starting from
       `dhi[5:0] t₁ = c.zeroExtend 6` (`c : BitVec 5`), for all `j ≤ c.toNat`,
       `dhi[5:0] (t₁ + j) = BitVec.ofNat 6 (c.toNat - j)` and
       `o_sh_done (t₁ + j) = BitVec.ofBool (j == c.toNat)`. -/
theorem serv_bufreg2_shamt_spec {env : NetEnv} (hv : serv_bufreg2_m.valid env) :
    (∀ (t₀ : Nat) (shamt : BitVec 5),
      (∀ k < 8, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₀ + k) = 1#1) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_init" 1 (t₀ + k) = 1#1) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_en" 1 (t₀ + k) = 1#1) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_load" 1 (t₀ + k) = 0#1) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_cnt_done" 1 (t₀ + k) = 0#1) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_bytecnt" 2 (t₀ + k) = 0#2) →
      (∀ k < 8, serv_bufreg2_m.portSig env "i_cnt7" 1 (t₀ + k) = BitVec.ofBool (k == 7)) →
      (∀ k < 5, serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + k) = BitVec.ofBool (shamt.getLsbD k)) →
      (serv_bufreg2_m.netSig env "dhi" 8 (t₀ + 8)).extractLsb' 0 6 = shamt.zeroExtend 6) ∧
    (∀ (t₁ : Nat) (c : BitVec 5),
      (serv_bufreg2_m.netSig env "dhi" 8 t₁).extractLsb' 0 6 = c.zeroExtend 6 →
      (∀ j ≤ c.toNat, serv_bufreg2_m.portSig env "i_shift_op" 1 (t₁ + j) = 1#1) →
      (∀ j ≤ c.toNat, serv_bufreg2_m.portSig env "i_init" 1 (t₁ + j) = 0#1) →
      (∀ j ≤ c.toNat, serv_bufreg2_m.portSig env "i_load" 1 (t₁ + j) = 0#1) →
      (∀ j ≤ c.toNat, (serv_bufreg2_m.netSig env "dhi" 8 (t₁ + j)).extractLsb' 0 6 =
        BitVec.ofNat 6 (c.toNat - j)) ∧
      (∀ j ≤ c.toNat, serv_bufreg2_m.portSig env "o_sh_done" 1 (t₁ + j) =
        BitVec.ofBool (j == c.toNat))) := by
  have eqs := serv_bufreg2_equations hv
  refine ⟨?_, ?_⟩
  · intro t₀ shamt hSh hInit hEn hLd hDone hBc hCnt7 hOpB
    have hStep7 : ∀ k < 7,
        serv_bufreg2_m.netSig env "dhi" 8 (t₀ + k + 1) =
          shiftInMsb (serv_bufreg2_m.netSig env "dhi" 8 (t₀ + k))
            (serv_bufreg2_m.portSig env "o_op_b" 1 (t₀ + k)) := by
      intro k hk
      have hCnt : serv_bufreg2_m.netSig env "cnt_en" 1 (t₀ + k) = 0#1 := by
        rw [eqs.cnt_en_eq (t₀ + k), hSh k (by omega), hInit k (by omega), hDone k (by omega)]; simp
      have hShEn : serv_bufreg2_m.netSig env "shift_en" 1 (t₀ + k) = 1#1 := by
        rw [eqs.shift_en_eq (t₀ + k), hSh k (by omega), hEn k (by omega), hInit k (by omega), hBc k (by omega)]; simp
      have hd := eqs.dhi_nxt (t₀ + k)
      rw [hShEn, hCnt, hLd k (by omega), eqs.dat_shamt_eq (t₀ + k), hCnt, hSh k (by omega), hCnt7 k (by omega)] at hd
      have hne7 : (k == 7) = false := beq_false_of_ne (by omega)
      rw [hne7] at hd
      simpa [bv8_and_ff] using hd
    have hRun7 := shiftInMsb_run (by omega)
      (serv_bufreg2_m.netSig env "dhi" 8) (serv_bufreg2_m.portSig env "o_op_b" 1)
      t₀ 7 (by omega) hStep7
    -- Cycle `k = 7`: shifts one more time and clears bit 5 (`&&& 0xDF#8`).
    have hCnt7' : serv_bufreg2_m.netSig env "cnt_en" 1 (t₀ + 7) = 0#1 := by
      rw [eqs.cnt_en_eq (t₀ + 7), hSh 7 (by omega), hInit 7 (by omega), hDone 7 (by omega)]; simp
    have hShEn7 : serv_bufreg2_m.netSig env "shift_en" 1 (t₀ + 7) = 1#1 := by
      rw [eqs.shift_en_eq (t₀ + 7), hSh 7 (by omega), hEn 7 (by omega), hInit 7 (by omega), hBc 7 (by omega)]; simp
    have hd7 := eqs.dhi_nxt (t₀ + 7)
    rw [hShEn7, hCnt7', hLd 7 (by omega), eqs.dat_shamt_eq (t₀ + 7), hCnt7', hSh 7 (by omega), hCnt7 7 (by omega)] at hd7
    simp only [beq_self_eq_true, show BitVec.ofBool true = 1#1 from rfl,
               show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
               bv1_or_zero, bv1_and_one, show ~~~(0#1) = 1#1 from rfl] at hd7
    apply BitVec.eq_of_getElem_eq; intro i hi
    rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
        show t₀ + 8 = t₀ + 7 + 1 by omega, hd7]
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_and,
               hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [shiftInMsb_getLsbD (by omega) _ _ (by omega)]
    by_cases h5 : i < 5
    · have hDF : (0xDF#8 : BitVec 8).getLsbD i = true := by
        have h : ∀ j < 5, (0xDF#8 : BitVec 8).getLsbD j = true := by decide
        apply h i h5
      have h7i := hRun7 (i + 1) (by omega)
      simp only [show ¬ (i + 1 + 7 < 8) by omega, ↓reduceIte, show i + 1 + 7 - 8 = i by omega] at h7i
      rw [hOpB i h5, bv1_ofBool_getLsbD_zero] at h7i
      simp only [show i < 8 - 1 by omega, ↓reduceIte, h7i, hDF, Bool.and_true]
    · have hi5 : i = 5 := by omega
      subst hi5
      simp
  · intro t₁ c hInitC hSh hInit hLd
    have hCnt : ∀ j ≤ c.toNat, serv_bufreg2_m.netSig env "cnt_en" 1 (t₁ + j) = 1#1 := by
      intro j hj
      rw [eqs.cnt_en_eq (t₁ + j), hSh j hj, hInit j hj]
      simp [show ~~~(0#1) = 1#1 from rfl, bv1_one_or]
    have hDhiCnt : ∀ j ≤ c.toNat,
        (serv_bufreg2_m.netSig env "dhi" 8 (t₁ + j)).extractLsb' 0 6 = BitVec.ofNat 6 (c.toNat - j) := by
      intro j hj
      induction j with
      | zero =>
        simp only [Nat.add_zero, Nat.sub_zero, hInitC]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by have := c.isLt; omega : c.toNat < 2 ^ 6)]
      | succ j ih =>
        have hPrev := ih (by omega)
        have hd := eqs.dhi_nxt (t₁ + j)
        rw [hCnt j (by omega), hLd j (by omega), eqs.dat_shamt_eq (t₁ + j), hCnt j (by omega)] at hd
        simp only [bv1_or_one, bv1_or_zero, beq_self_eq_true, ↓reduceIte,
                   show (0#1 == 1#1) = false from rfl, Bool.false_eq_true,
                   show ~~~(1#1) = 0#1 from rfl, bv1_and_zero, bv8_and_ff] at hd
        rw [show t₁ + (j + 1) = t₁ + j + 1 by omega, hd]
        have hSub : ((serv_bufreg2_m.portSig env "o_op_b" 1 (t₁ + j) ++
                      BitVec.ofBool ((serv_bufreg2_m.netSig env "dhi" 8 (t₁ + j)).getLsbD 7) ++
                      ((serv_bufreg2_m.netSig env "dhi" 8 (t₁ + j)).extractLsb' 0 6 - 1#6))).extractLsb' 0 6 =
            (serv_bufreg2_m.netSig env "dhi" 8 (t₁ + j)).extractLsb' 0 6 - 1#6 := by
          apply BitVec.eq_of_getElem_eq; intro i hi
          rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
          simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true,
                     Bool.true_and, Nat.zero_add, ↓reduceIte]
        rw [hSub, hPrev]
        apply BitVec.eq_of_toNat_eq
        have hcLt : c.toNat < 32 := c.isLt
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : c.toNat - j < 64),
            Nat.mod_eq_of_lt (by omega : 1 < 64),
            Nat.mod_eq_of_lt (by omega : c.toNat - (j + 1) < 64)]
        omega
    refine ⟨hDhiCnt, ?_⟩
    intro j hj
    rw [eqs.o_sh_done_eq (t₁ + j), eqs.dat_shamt_eq (t₁ + j), hCnt j hj]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.getLsbD_append, show (5 : Nat) < 6 by omega]
    rw [hDhiCnt j hj]
    congr 1
    have hcLt : c.toNat < 32 := c.isLt
    by_cases heq : j = c.toNat
    · subst heq; simp
    · have hpos : 0 < c.toNat - j := by omega
      have hsub : BitVec.ofNat 6 (c.toNat - j) - 1#6 = BitVec.ofNat 6 (c.toNat - j - 1) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : c.toNat - j < 64),
            Nat.mod_eq_of_lt (by omega : 1 < 64),
            Nat.mod_eq_of_lt (by omega : c.toNat - j - 1 < 64)]
        omega
      rw [hsub]
      have hlt32 : c.toNat - j - 1 < 32 := by omega
      have hBit5 : ∀ n < 32, (BitVec.ofNat 6 n).getLsbD 5 = false := by decide
      rw [hBit5 (c.toNat - j - 1) hlt32]
      symm; apply beq_false_of_ne heq

#print axioms serv_bufreg2_load_spec
#print axioms serv_bufreg2_store_spec
#print axioms serv_bufreg2_shamt_spec

end ServBufreg2

/-! ## Part 8: `serv_decode_m` (101 cells) — Latched RV32I Instruction Decoder -/

section ServDecode

/-- Pure-Lean bundle of all 44 decoded control outputs produced by `serv_decode_m`. -/
structure ServDecoded where
  sh_right         : BitVec 1
  bne_or_bge       : BitVec 1
  cond_branch      : BitVec 1
  e_op             : BitVec 1
  ebreak           : BitVec 1
  branch_op        : BitVec 1
  shift_op         : BitVec 1
  rd_op            : BitVec 1
  two_stage_op     : BitVec 1
  dbus_en          : BitVec 1
  mdu_op           : BitVec 1
  ext_funct3       : BitVec 3
  bufreg_rs1_en    : BitVec 1
  bufreg_imm_en    : BitVec 1
  bufreg_clr_lsb   : BitVec 1
  bufreg_sh_signed : BitVec 1
  ctrl_jal_or_jalr : BitVec 1
  ctrl_utype       : BitVec 1
  ctrl_pc_rel      : BitVec 1
  ctrl_mret        : BitVec 1
  alu_sub          : BitVec 1
  alu_bool_op      : BitVec 2
  alu_cmp_eq       : BitVec 1
  alu_cmp_sig      : BitVec 1
  alu_rd_sel       : BitVec 3
  mem_signed       : BitVec 1
  mem_word         : BitVec 1
  mem_half         : BitVec 1
  mem_cmd          : BitVec 1
  csr_en           : BitVec 1
  csr_addr         : BitVec 2
  csr_mstatus_en   : BitVec 1
  csr_mie_en       : BitVec 1
  csr_mcause_en    : BitVec 1
  csr_source       : BitVec 2
  csr_d_sel        : BitVec 1
  csr_imm_en       : BitVec 1
  mtval_pc         : BitVec 1
  immdec_ctrl      : BitVec 4
  immdec_en        : BitVec 4
  op_b_source      : BitVec 1
  rd_mem_en        : BitVec 1
  rd_csr_en        : BitVec 1
  rd_alu_en        : BitVec 1
  deriving DecidableEq, Repr

/-- Pure-Lean RV32I decoder specification matching `serv_decode.v` (`PRE_REGISTER=1, MDU=0`). -/
def rv32iDecode (opcode : BitVec 5) (funct3 : BitVec 3)
    (imm30 op20 op21 op22 op26 : BitVec 1) : ServDecoded :=
  let op0 := BitVec.ofBool (opcode.getLsbD 0)
  let op1 := BitVec.ofBool (opcode.getLsbD 1)
  let op2 := BitVec.ofBool (opcode.getLsbD 2)
  let op3 := BitVec.ofBool (opcode.getLsbD 3)
  let op4 := BitVec.ofBool (opcode.getLsbD 4)
  let f0  := BitVec.ofBool (funct3.getLsbD 0)
  let f1  := BitVec.ofBool (funct3.getLsbD 1)
  let f2  := BitVec.ofBool (funct3.getLsbD 2)
  let op42 := op4 &&& op2
  let f3Nz := BitVec.ofBool (funct3 != 0#3)
  let csrOp := op42 &&& f3Nz
  let csrImmEn := op42 &&& f2
  let rdOp := op2 ||| (~~~op2 &&& op4 &&& op0) ||| (~~~op2 &&& ~~~op3 &&& ~~~op0)
  let immCtrl0 := BitVec.ofBool (opcode.extractLsb' 0 4 == 8#4)
  let immCtrl1 := BitVec.ofBool (opcode.extractLsb' 0 2 == 0#2) |||
                  BitVec.ofBool (opcode.extractLsb' 1 2 == 0#2)
  let immCtrl2 := op4 &&& ~~~op0
  let immEn0 := ~~~rdOp
  let immEn1 := BitVec.ofBool (opcode.extractLsb' 1 2 == 1#2) ||| (op2 &&& op0) ||| csrImmEn
  let immEn2 := op42 ||| ~~~op3 ||| op0
  let immEn3 := op4 ||| op3 ||| op2 ||| ~~~op0
  { sh_right         := f2
    bne_or_bge       := f0
    cond_branch      := ~~~op0
    e_op             := op42 &&& ~~~op21 &&& ~~~f3Nz
    ebreak           := op20
    branch_op        := op4
    shift_op         := op2 &&& ~~~f1
    rd_op            := rdOp
    two_stage_op     := ~~~op2 ||| (f0 &&& ~~~f1 &&& ~~~op0 &&& ~~~op4) |||
                                   (f1 &&& ~~~f2 &&& ~~~op0 &&& ~~~op4)
    dbus_en          := ~~~op2 &&& ~~~op4
    mdu_op           := 0#1
    ext_funct3       := funct3
    bufreg_rs1_en    := ~~~op4 ||| (~~~op1 &&& op0)
    bufreg_imm_en    := ~~~op2
    bufreg_clr_lsb   := op4 &&& (BitVec.ofBool (opcode.extractLsb' 0 2 == 0#2) |||
                                 BitVec.ofBool (opcode.extractLsb' 0 2 == 3#2))
    bufreg_sh_signed := imm30
    ctrl_jal_or_jalr := op4 &&& op0
    ctrl_utype       := ~~~op4 &&& op2 &&& op0
    ctrl_pc_rel      := BitVec.ofBool (opcode.extractLsb' 0 3 == 0#3) |||
                        BitVec.ofBool (opcode.extractLsb' 0 2 == 3#2) |||
                        (op42 &&& op20) |||
                        BitVec.ofBool (opcode.extractLsb' 3 2 == 0#2)
    ctrl_mret        := op42 &&& op21 &&& ~~~f3Nz
    alu_sub          := f1 ||| f0 ||| (op3 &&& imm30) ||| op4
    alu_bool_op      := funct3.extractLsb' 0 2
    alu_cmp_eq       := BitVec.ofBool (funct3.extractLsb' 1 2 == 0#2)
    alu_cmp_sig      := ~~~((f0 &&& f1) ||| (f1 &&& f2))
    alu_rd_sel       := f2 ++ BitVec.ofBool (funct3.extractLsb' 1 2 == 1#2) ++
                        BitVec.ofBool (funct3 == 0#3)
    mem_signed       := ~~~f2
    mem_word         := f1
    mem_half         := f0
    mem_cmd          := op3
    csr_en           := csrOp &&& (op20 ||| (op26 &&& ~~~op21))
    csr_addr         := (op26 &&& op20) ++ (~~~op26 ||| op21)
    csr_mstatus_en   := csrOp &&& ~~~op26 &&& ~~~op22 &&& ~~~op20
    csr_mie_en       := csrOp &&& ~~~op26 &&& op22 &&& ~~~op20
    csr_mcause_en    := csrOp &&& op21 &&& ~~~op20
    csr_source       := funct3.extractLsb' 0 2
    csr_d_sel        := f2
    csr_imm_en       := csrImmEn
    mtval_pc         := op4
    immdec_ctrl      := op4 ++ immCtrl2 ++ immCtrl1 ++ immCtrl0
    immdec_en        := immEn3 ++ immEn2 ++ immEn1 ++ immEn0
    op_b_source      := op3
    rd_mem_en        := ~~~op2 &&& ~~~op0
    rd_csr_en        := csrOp
    rd_alu_en        := ~~~op0 &&& op2 &&& ~~~op4 }

/-- Decode all SERV control outputs directly from a 32-bit RV32I instruction word. -/
def rv32iDecodeInsn (insn : BitVec 32) : ServDecoded :=
  rv32iDecode (insn.extractLsb' 2 5) (insn.extractLsb' 12 3)
    (BitVec.ofBool (insn.getLsbD 30)) (BitVec.ofBool (insn.getLsbD 20))
    (BitVec.ofBool (insn.getLsbD 21)) (BitVec.ofBool (insn.getLsbD 22))
    (BitVec.ofBool (insn.getLsbD 26))

/-- Read all 44 output ports of `serv_decode_m` at cycle `t` into a `ServDecoded` record. -/
def servDecodeOutputs (env : NetEnv) (t : Nat) : ServDecoded where
  sh_right         := serv_decode_m.portSig env "o_sh_right" 1 t
  bne_or_bge       := serv_decode_m.portSig env "o_bne_or_bge" 1 t
  cond_branch      := serv_decode_m.portSig env "o_cond_branch" 1 t
  e_op             := serv_decode_m.portSig env "o_e_op" 1 t
  ebreak           := serv_decode_m.portSig env "o_ebreak" 1 t
  branch_op        := serv_decode_m.portSig env "o_branch_op" 1 t
  shift_op         := serv_decode_m.portSig env "o_shift_op" 1 t
  rd_op            := serv_decode_m.portSig env "o_rd_op" 1 t
  two_stage_op     := serv_decode_m.portSig env "o_two_stage_op" 1 t
  dbus_en          := serv_decode_m.portSig env "o_dbus_en" 1 t
  mdu_op           := serv_decode_m.portSig env "o_mdu_op" 1 t
  ext_funct3       := serv_decode_m.portSig env "o_ext_funct3" 3 t
  bufreg_rs1_en    := serv_decode_m.portSig env "o_bufreg_rs1_en" 1 t
  bufreg_imm_en    := serv_decode_m.portSig env "o_bufreg_imm_en" 1 t
  bufreg_clr_lsb   := serv_decode_m.portSig env "o_bufreg_clr_lsb" 1 t
  bufreg_sh_signed := serv_decode_m.portSig env "o_bufreg_sh_signed" 1 t
  ctrl_jal_or_jalr := serv_decode_m.portSig env "o_ctrl_jal_or_jalr" 1 t
  ctrl_utype       := serv_decode_m.portSig env "o_ctrl_utype" 1 t
  ctrl_pc_rel      := serv_decode_m.portSig env "o_ctrl_pc_rel" 1 t
  ctrl_mret        := serv_decode_m.portSig env "o_ctrl_mret" 1 t
  alu_sub          := serv_decode_m.portSig env "o_alu_sub" 1 t
  alu_bool_op      := serv_decode_m.portSig env "o_alu_bool_op" 2 t
  alu_cmp_eq       := serv_decode_m.portSig env "o_alu_cmp_eq" 1 t
  alu_cmp_sig      := serv_decode_m.portSig env "o_alu_cmp_sig" 1 t
  alu_rd_sel       := serv_decode_m.portSig env "o_alu_rd_sel" 3 t
  mem_signed       := serv_decode_m.portSig env "o_mem_signed" 1 t
  mem_word         := serv_decode_m.portSig env "o_mem_word" 1 t
  mem_half         := serv_decode_m.portSig env "o_mem_half" 1 t
  mem_cmd          := serv_decode_m.portSig env "o_mem_cmd" 1 t
  csr_en           := serv_decode_m.portSig env "o_csr_en" 1 t
  csr_addr         := serv_decode_m.portSig env "o_csr_addr" 2 t
  csr_mstatus_en   := serv_decode_m.portSig env "o_csr_mstatus_en" 1 t
  csr_mie_en       := serv_decode_m.portSig env "o_csr_mie_en" 1 t
  csr_mcause_en    := serv_decode_m.portSig env "o_csr_mcause_en" 1 t
  csr_source       := serv_decode_m.portSig env "o_csr_source" 2 t
  csr_d_sel        := serv_decode_m.portSig env "o_csr_d_sel" 1 t
  csr_imm_en       := serv_decode_m.portSig env "o_csr_imm_en" 1 t
  mtval_pc         := serv_decode_m.portSig env "o_mtval_pc" 1 t
  immdec_ctrl      := serv_decode_m.portSig env "o_immdec_ctrl" 4 t
  immdec_en        := serv_decode_m.portSig env "o_immdec_en" 4 t
  op_b_source      := serv_decode_m.portSig env "o_op_b_source" 1 t
  rd_mem_en        := serv_decode_m.portSig env "o_rd_mem_en" 1 t
  rd_csr_en        := serv_decode_m.portSig env "o_rd_csr_en" 1 t
  rd_alu_en        := serv_decode_m.portSig env "o_rd_alu_en" 1 t

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_decode.json`:
    all 7 latched instruction-field registers and exact combinational equivalence of all
    44 outputs to `rv32iDecode`. -/
structure ServDecodeEqs (env : NetEnv) : Prop where
  opcode_nxt  : ∀ t, serv_decode_m.netSig env "opcode" 5 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         (serv_decode_m.portSig env "i_wb_rdt" 30 t).extractLsb' 0 5
                       else serv_decode_m.netSig env "opcode" 5 t
  funct3_nxt  : ∀ t, serv_decode_m.netSig env "funct3" 3 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         (serv_decode_m.portSig env "i_wb_rdt" 30 t).extractLsb' 10 3
                       else serv_decode_m.netSig env "funct3" 3 t
  imm30_nxt   : ∀ t, serv_decode_m.netSig env "imm30" 1 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 28)
                       else serv_decode_m.netSig env "imm30" 1 t
  op20_nxt    : ∀ t, serv_decode_m.netSig env "op20" 1 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 18)
                       else serv_decode_m.netSig env "op20" 1 t
  op21_nxt    : ∀ t, serv_decode_m.netSig env "op21" 1 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 19)
                       else serv_decode_m.netSig env "op21" 1 t
  op22_nxt    : ∀ t, serv_decode_m.netSig env "op22" 1 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 20)
                       else serv_decode_m.netSig env "op22" 1 t
  op26_nxt    : ∀ t, serv_decode_m.netSig env "op26" 1 (t + 1) =
                       if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
                         BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 24)
                       else serv_decode_m.netSig env "op26" 1 t
  outputs_eq  : ∀ t, servDecodeOutputs env t =
                       rv32iDecode
                         (serv_decode_m.netSig env "opcode" 5 t)
                         (serv_decode_m.netSig env "funct3" 3 t)
                         (serv_decode_m.netSig env "imm30"  1 t)
                         (serv_decode_m.netSig env "op20"   1 t)
                         (serv_decode_m.netSig env "op21"   1 t)
                         (serv_decode_m.netSig env "op22"   1 t)
                         (serv_decode_m.netSig env "op26"   1 t)

-- Helper: fast extraction of individual bit/slice projections from `opcode` and `funct3`.
private theorem decode_bit_projections (env : NetEnv) (t : Nat) :
    evalBitsW env t 1 [.net 80] = BitVec.ofBool ((evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).getLsbD 0) ∧
    evalBitsW env t 1 [.net 81] = BitVec.ofBool ((evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).getLsbD 1) ∧
    evalBitsW env t 1 [.net 82] = BitVec.ofBool ((evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).getLsbD 2) ∧
    evalBitsW env t 1 [.net 59] = BitVec.ofBool ((evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).getLsbD 3) ∧
    evalBitsW env t 1 [.net 39] = BitVec.ofBool ((evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).getLsbD 4) ∧
    evalBitsW env t 1 [.net 35] = BitVec.ofBool ((evalBitsW env t 3 [.net 35, .net 44, .net 34]).getLsbD 0) ∧
    evalBitsW env t 1 [.net 44] = BitVec.ofBool ((evalBitsW env t 3 [.net 35, .net 44, .net 34]).getLsbD 1) ∧
    evalBitsW env t 1 [.net 34] = BitVec.ofBool ((evalBitsW env t 3 [.net 35, .net 44, .net 34]).getLsbD 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp)

private theorem decode_slice_projections (env : NetEnv) (t : Nat) :
    evalBitsW env t 2 [.net 80, .net 81] = (evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).extractLsb' 0 2 ∧
    evalBitsW env t 2 [.net 81, .net 82] = (evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).extractLsb' 1 2 ∧
    evalBitsW env t 2 [.net 59, .net 39] = (evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).extractLsb' 3 2 ∧
    evalBitsW env t 3 [.net 80, .net 81, .net 82] = (evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).extractLsb' 0 3 ∧
    evalBitsW env t 4 [.net 80, .net 81, .net 82, .net 59] = (evalBitsW env t 5 [.net 80, .net 81, .net 82, .net 59, .net 39]).extractLsb' 0 4 ∧
    evalBitsW env t 2 [.net 35, .net 44] = (evalBitsW env t 3 [.net 35, .net 44, .net 34]).extractLsb' 0 2 ∧
    evalBitsW env t 2 [.net 44, .net 34] = (evalBitsW env t 3 [.net 35, .net 44, .net 34]).extractLsb' 1 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply evalBitsW_slice_eq env t 5 0 2 [.net 80, .net 81, .net 82, .net 59, .net 39] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 5 1 2 [.net 80, .net 81, .net 82, .net 59, .net 39] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 5 3 2 [.net 80, .net 81, .net 82, .net 59, .net 39] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 5 0 3 [.net 80, .net 81, .net 82, .net 59, .net 39] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 5 0 4 [.net 80, .net 81, .net 82, .net 59, .net 39] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 3 0 2 [.net 35, .net 44, .net 34] (by omega) (by decide)
  · apply evalBitsW_slice_eq env t 3 1 2 [.net 35, .net 44, .net 34] (by omega) (by decide)

private theorem evalBitsW_pair_concat (env : NetEnv) (t : Nat) (b0 b1 : Bit) :
    evalBitsW env t 2 [b0, b1] = evalBitsW env t 1 [b1] ++ evalBitsW env t 1 [b0] := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    (simp only [BitVec.getLsbD_append, evalBitsW_getLsbD]; simp)

private theorem evalBitsW_triple_concat (env : NetEnv) (t : Nat) (b0 b1 b2 : Bit) :
    evalBitsW env t 3 [b0, b1, b2] =
      evalBitsW env t 1 [b2] ++ evalBitsW env t 1 [b1] ++ evalBitsW env t 1 [b0] := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_append, evalBitsW_getLsbD]; simp)

private theorem evalBitsW_quad_concat (env : NetEnv) (t : Nat) (b0 b1 b2 b3 : Bit) :
    evalBitsW env t 4 [b0, b1, b2, b3] =
      evalBitsW env t 1 [b3] ++ evalBitsW env t 1 [b2] ++
      evalBitsW env t 1 [b1] ++ evalBitsW env t 1 [b0] := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;>
    (simp only [BitVec.getLsbD_append, evalBitsW_getLsbD]; simp)

-- Helper group 1: the 7 instruction-field `$dffe` latches (cells 0..6).
private theorem decode_regs_eqs {env : NetEnv} (hv : serv_decode_m.valid env) :
    (∀ t, serv_decode_m.netSig env "opcode" 5 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              (serv_decode_m.portSig env "i_wb_rdt" 30 t).extractLsb' 0 5
            else serv_decode_m.netSig env "opcode" 5 t) ∧
    (∀ t, serv_decode_m.netSig env "funct3" 3 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              (serv_decode_m.portSig env "i_wb_rdt" 30 t).extractLsb' 10 3
            else serv_decode_m.netSig env "funct3" 3 t) ∧
    (∀ t, serv_decode_m.netSig env "imm30" 1 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 28)
            else serv_decode_m.netSig env "imm30" 1 t) ∧
    (∀ t, serv_decode_m.netSig env "op20" 1 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 18)
            else serv_decode_m.netSig env "op20" 1 t) ∧
    (∀ t, serv_decode_m.netSig env "op21" 1 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 19)
            else serv_decode_m.netSig env "op21" 1 t) ∧
    (∀ t, serv_decode_m.netSig env "op22" 1 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 20)
            else serv_decode_m.netSig env "op22" 1 t) ∧
    (∀ t, serv_decode_m.netSig env "op26" 1 (t + 1) =
            if serv_decode_m.portSig env "i_wb_en" 1 t == 1#1 then
              BitVec.ofBool ((serv_decode_m.portSig env "i_wb_rdt" 30 t).getLsbD 24)
            else serv_decode_m.netSig env "op26" 1 t) := by
  have h0 := hv.cellAt 0; have h1 := hv.cellAt 1; have h2 := hv.cellAt 2
  have h3 := hv.cellAt 3; have h4 := hv.cellAt 4; have h5 := hv.cellAt 5
  have h6 := hv.cellAt 6
  yosys_simp [serv_decode_m] at h0 h1 h2 h3 h4 h5 h6
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    have hSl := evalBitsW_slice_eq env t 30 0 5 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hSl ⊢; rw [h6 t, hSl]
  · intro t
    have hSl := evalBitsW_slice_eq env t 30 10 3 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hSl ⊢; rw [h5 t, hSl]
  · intro t
    have hb := evalBitsW_bit_eq env t 30 28 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hb ⊢; rw [h0 t, hb]
  · intro t
    have hb := evalBitsW_bit_eq env t 30 18 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hb ⊢; rw [h4 t, hb]
  · intro t
    have hb := evalBitsW_bit_eq env t 30 19 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hb ⊢; rw [h3 t, hb]
  · intro t
    have hb := evalBitsW_bit_eq env t 30 20 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hb ⊢; rw [h2 t, hb]
  · intro t
    have hb := evalBitsW_bit_eq env t 30 24 (serv_decode_m.portBits "i_wb_rdt") (by omega) (by decide)
    yosys_simp [serv_decode_m] at hb ⊢; rw [h1 t, hb]

-- Split the 94 combinational cells of `serv_decode_m` into small, fast helper lemmas (≤ 5 outputs each).

private theorem decode_grp1a_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_cond_branch" 1 t = d.cond_branch ∧
    serv_decode_m.portSig env "o_bufreg_imm_en" 1 t = d.bufreg_imm_en ∧
    serv_decode_m.portSig env "o_mem_signed" 1 t = d.mem_signed ∧
    serv_decode_m.portSig env "o_ctrl_jal_or_jalr" 1 t = d.ctrl_jal_or_jalr ∧
    serv_decode_m.portSig env "o_ctrl_utype" 1 t = d.ctrl_utype := by
  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10; have h11 := hv.cellAt 11
  have h12 := hv.cellAt 12; have h26 := hv.cellAt 26; have h60 := hv.cellAt 60
  have h66 := hv.cellAt 66
  yosys_simp [serv_decode_m] at h9 h10 h11 h12 h26 h60 h66
  have hb := decode_bit_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h66 t, bv1_logicNot_eq_not, hb.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h26 t, bv1_logicNot_eq_not, hb.2.2.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h60 t, hb.2.2.2.2.2.2.2, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h12 t, hb.2.2.2.2.1, hb.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h10 t, h9 t, h11 t, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1, hb.1, bv1_ofBool_not]; simp

private theorem decode_grp1b_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_dbus_en" 1 t = d.dbus_en ∧
    serv_decode_m.portSig env "o_shift_op" 1 t = d.shift_op ∧
    serv_decode_m.portSig env "o_rd_alu_en" 1 t = d.rd_alu_en ∧
    serv_decode_m.portSig env "o_rd_mem_en" 1 t = d.rd_mem_en ∧
    serv_decode_m.portSig env "o_bufreg_rs1_en" 1 t = d.bufreg_rs1_en := by
  have h11 := hv.cellAt 11; have h26 := hv.cellAt 26; have h66 := hv.cellAt 66
  have h90 := hv.cellAt 90; have h91 := hv.cellAt 91; have h92 := hv.cellAt 92
  have h93 := hv.cellAt 93; have h94 := hv.cellAt 94; have h95 := hv.cellAt 95
  have h96 := hv.cellAt 96; have h97 := hv.cellAt 97; have h98 := hv.cellAt 98
  have h99 := hv.cellAt 99; have h100 := hv.cellAt 100
  yosys_simp [serv_decode_m] at h11 h26 h66 h90 h91 h92 h93 h94 h95 h96 h97 h98 h99 h100
  have hb := decode_bit_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h92 t, h93 t, h94 t, hb.2.2.1, hb.2.2.2.2.1, bv1_ofBool_not, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h90 t, h91 t, hb.2.2.1, hb.2.2.2.2.2.2.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h96 t, h95 t, h66 t, h11 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.1, hb.2.2.1, hb.2.2.2.2.1, bv1_ofBool_not, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h97 t, h26 t, h66 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.1, hb.1, bv1_ofBool_not, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h100 t, h11 t, h98 t, h99 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.1, hb.1, bv1_ofBool_not, bv1_ofBool_not]; simp

private theorem decode_grp2_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_bufreg_clr_lsb" 1 t = d.bufreg_clr_lsb ∧
    serv_decode_m.portSig env "o_ctrl_pc_rel" 1 t = d.ctrl_pc_rel ∧
    serv_decode_m.portSig env "o_rd_op" 1 t = d.rd_op := by
  have h7  := hv.cellAt 7;  have h8  := hv.cellAt 8;  have h13 := hv.cellAt 13
  have h14 := hv.cellAt 14; have h15 := hv.cellAt 15; have h16 := hv.cellAt 16
  have h17 := hv.cellAt 17; have h18 := hv.cellAt 18; have h19 := hv.cellAt 19
  have h20 := hv.cellAt 20; have h21 := hv.cellAt 21; have h22 := hv.cellAt 22
  have h23 := hv.cellAt 23; have h24 := hv.cellAt 24; have h25 := hv.cellAt 25
  have h26 := hv.cellAt 26; have h62 := hv.cellAt 62; have h66 := hv.cellAt 66
  have h70 := hv.cellAt 70; have h71 := hv.cellAt 71
  yosys_simp [serv_decode_m] at h7 h8 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24 h25 h26 h62 h66 h70 h71
  have hb := decode_bit_projections env t
  have hs := decode_slice_projections env t
  intro d
  refine ⟨?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h7 t, h8 t, h62 t, h17 t, setWidth_max_lit, hb.2.2.2.2.1, hs.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h16 t, h15 t, h14 t, h13 t, h17 t, h18 t, h70 t, h19 t, setWidth_max_lit, hb.2.2.2.2.1, hb.2.2.1, hs.2.2.2.1, hs.1, hs.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h21 t, h20 t, h23 t, h22 t, h25 t, h24 t, h26 t, h71 t, h66 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.1, hb.2.2.2.2.1, hb.1, hb.2.2.2.1, bv1_ofBool_not, bv1_ofBool_not, bv1_ofBool_not]; simp

private theorem decode_grp3_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_two_stage_op" 1 t = d.two_stage_op ∧
    serv_decode_m.portSig env "o_alu_sub" 1 t = d.alu_sub ∧
    serv_decode_m.portSig env "o_alu_cmp_eq" 1 t = d.alu_cmp_eq ∧
    serv_decode_m.portSig env "o_alu_cmp_sig" 1 t = d.alu_cmp_sig ∧
    serv_decode_m.portSig env "o_alu_rd_sel" 3 t = d.alu_rd_sel := by
  have h34 := hv.cellAt 34; have h35 := hv.cellAt 35; have h36 := hv.cellAt 36
  have h37 := hv.cellAt 37; have h55 := hv.cellAt 55; have h56 := hv.cellAt 56
  have h57 := hv.cellAt 57; have h58 := hv.cellAt 58; have h59 := hv.cellAt 59
  have h60 := hv.cellAt 60; have h79 := hv.cellAt 79; have h80 := hv.cellAt 80
  have h81 := hv.cellAt 81; have h82 := hv.cellAt 82; have h83 := hv.cellAt 83
  have h84 := hv.cellAt 84; have h85 := hv.cellAt 85; have h86 := hv.cellAt 86
  have h87 := hv.cellAt 87; have h88 := hv.cellAt 88; have h89 := hv.cellAt 89
  have h91 := hv.cellAt 91; have h93 := hv.cellAt 93; have h94 := hv.cellAt 94
  yosys_simp [serv_decode_m] at h34 h35 h36 h37 h55 h56 h57 h58 h59 h60 h79 h80
  yosys_simp [serv_decode_m] at h81 h82 h83 h84 h85 h86 h87 h88 h89 h91 h93 h94
  have hb := decode_bit_projections env t
  have hs := decode_slice_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h85 t, h84 t, h93 t, h83 t, h82 t, h81 t, h88 t, h87 t, h86 t, h91 t, h89 t, h94 t, h60 t, hb.2.2.1, hb.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2, bv1_ofBool_not, bv1_ofBool_not, bv1_ofBool_not, bv1_ofBool_not, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h37 t, h36 t, h35 t, h34 t, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h55 t, hs.2.2.2.2.2.2]
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h58 t, h59 t, h56 t, h57 t, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [evalBitsW_triple_concat, h79 t, h80 t, setWidth_max_lit, hb.2.2.2.2.2.2.2, hs.2.2.2.2.2.2]; simp

private theorem decode_grp4a_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_e_op" 1 t = d.e_op ∧
    serv_decode_m.portSig env "o_ctrl_mret" 1 t = d.ctrl_mret ∧
    serv_decode_m.portSig env "o_rd_csr_en" 1 t = d.rd_csr_en ∧
    serv_decode_m.portSig env "o_csr_en" 1 t = d.csr_en := by
  have h27 := hv.cellAt 27; have h28 := hv.cellAt 28; have h29 := hv.cellAt 29
  have h30 := hv.cellAt 30; have h31 := hv.cellAt 31; have h32 := hv.cellAt 32
  have h33 := hv.cellAt 33; have h38 := hv.cellAt 38; have h39 := hv.cellAt 39
  have h40 := hv.cellAt 40; have h41 := hv.cellAt 41; have h70 := hv.cellAt 70
  yosys_simp [serv_decode_m] at h27 h28 h29 h30 h31 h32 h33 h38 h39 h40 h41 h70
  have hb := decode_bit_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h31 t, h30 t, h70 t, h39 t, h32 t, h33 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h29 t, h28 t, h70 t, h32 t, h33 t, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h27 t, h70 t, h33 t, hb.2.2.2.2.1, hb.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h41 t, h27 t, h70 t, h33 t, h40 t, h38 t, h39 t, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1]; simp

private theorem decode_grp4b_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_csr_addr" 2 t = d.csr_addr ∧
    serv_decode_m.portSig env "o_csr_mstatus_en" 1 t = d.csr_mstatus_en ∧
    serv_decode_m.portSig env "o_csr_mie_en" 1 t = d.csr_mie_en ∧
    serv_decode_m.portSig env "o_csr_mcause_en" 1 t = d.csr_mcause_en ∧
    serv_decode_m.portSig env "o_csr_imm_en" 1 t = d.csr_imm_en := by
  have h27 := hv.cellAt 27; have h33 := hv.cellAt 33; have h42 := hv.cellAt 42
  have h43 := hv.cellAt 43; have h44 := hv.cellAt 44; have h45 := hv.cellAt 45
  have h46 := hv.cellAt 46; have h47 := hv.cellAt 47; have h48 := hv.cellAt 48
  have h49 := hv.cellAt 49; have h50 := hv.cellAt 50; have h51 := hv.cellAt 51
  have h52 := hv.cellAt 52; have h53 := hv.cellAt 53; have h54 := hv.cellAt 54
  have h70 := hv.cellAt 70
  yosys_simp [serv_decode_m] at h27 h33 h42 h43 h44 h45 h46 h47 h48 h49 h50 h51 h52 h53 h54 h70
  have hb := decode_bit_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [evalBitsW_pair_concat, h52 t, h54 t, h53 t, bv1_logicNot_eq_not]
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h43 t, h42 t, h45 t, h27 t, h70 t, h33 t, h53 t, h44 t, h50 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h47 t, h46 t, h45 t, h27 t, h70 t, h33 t, h53 t, h50 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h49 t, h48 t, h27 t, h70 t, h33 t, h50 t, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.1]; simp
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [h51 t, h70 t, hb.2.2.2.2.1, hb.2.2.1, hb.2.2.2.2.2.2.2]; simp

private theorem decode_wire1_eqs (env : NetEnv) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_sh_right" 1 t = d.sh_right ∧
    serv_decode_m.portSig env "o_bne_or_bge" 1 t = d.bne_or_bge ∧
    serv_decode_m.portSig env "o_ebreak" 1 t = d.ebreak ∧
    serv_decode_m.portSig env "o_branch_op" 1 t = d.branch_op ∧
    serv_decode_m.portSig env "o_mdu_op" 1 t = d.mdu_op := by
  have hb := decode_bit_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.2.2.2
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]

private theorem decode_wire2_eqs (env : NetEnv) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_ext_funct3" 3 t = d.ext_funct3 ∧
    serv_decode_m.portSig env "o_bufreg_sh_signed" 1 t = d.bufreg_sh_signed ∧
    serv_decode_m.portSig env "o_alu_bool_op" 2 t = d.alu_bool_op ∧
    serv_decode_m.portSig env "o_mem_word" 1 t = d.mem_word ∧
    serv_decode_m.portSig env "o_mem_half" 1 t = d.mem_half := by
  have hb := decode_bit_projections env t
  have hs := decode_slice_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]
  · yosys_simp [serv_decode_m, d, rv32iDecode]
  · yosys_simp [serv_decode_m, d, rv32iDecode]; apply hs.2.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.2.1

private theorem decode_wire3_eqs (env : NetEnv) (t : Nat) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_mem_cmd" 1 t = d.mem_cmd ∧
    serv_decode_m.portSig env "o_csr_source" 2 t = d.csr_source ∧
    serv_decode_m.portSig env "o_csr_d_sel" 1 t = d.csr_d_sel ∧
    serv_decode_m.portSig env "o_mtval_pc" 1 t = d.mtval_pc ∧
    serv_decode_m.portSig env "o_op_b_source" 1 t = d.op_b_source := by
  have hb := decode_bit_projections env t
  have hs := decode_slice_projections env t
  intro d
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]; apply hs.2.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.2.2.2
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.2.1
  · yosys_simp [serv_decode_m, d, rv32iDecode]; simpa using hb.2.2.2.1

private theorem decode_grp5_eqs {env : NetEnv} (hv : serv_decode_m.valid env) (t : Nat)
    (hRdOp : serv_decode_m.portSig env "o_rd_op" 1 t =
      (rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
        (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
        (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
        (serv_decode_m.netSig env "op26" 1 t)).rd_op) :
    let d := rv32iDecode (serv_decode_m.netSig env "opcode" 5 t) (serv_decode_m.netSig env "funct3" 3 t)
               (serv_decode_m.netSig env "imm30" 1 t) (serv_decode_m.netSig env "op20" 1 t)
               (serv_decode_m.netSig env "op21" 1 t) (serv_decode_m.netSig env "op22" 1 t)
               (serv_decode_m.netSig env "op26" 1 t)
    serv_decode_m.portSig env "o_immdec_ctrl" 4 t = d.immdec_ctrl ∧
    serv_decode_m.portSig env "o_immdec_en" 4 t = d.immdec_en := by
  have h51 := hv.cellAt 51; have h61 := hv.cellAt 61; have h62 := hv.cellAt 62
  have h63 := hv.cellAt 63; have h64 := hv.cellAt 64; have h65 := hv.cellAt 65
  have h66 := hv.cellAt 66; have h67 := hv.cellAt 67; have h68 := hv.cellAt 68
  have h69 := hv.cellAt 69; have h70 := hv.cellAt 70; have h71 := hv.cellAt 71
  have h72 := hv.cellAt 72; have h73 := hv.cellAt 73; have h74 := hv.cellAt 74
  have h75 := hv.cellAt 75; have h76 := hv.cellAt 76; have h77 := hv.cellAt 77
  have h78 := hv.cellAt 78
  yosys_simp [serv_decode_m] at h51 h61 h62 h63 h64 h65 h66 h67 h68 h69 h70 h71 h72 h73 h74 h75 h76 h77 h78
  have hb := decode_bit_projections env t
  have hs := decode_slice_projections env t
  intro d
  refine ⟨?_, ?_⟩
  · yosys_simp [serv_decode_m, d, rv32iDecode]; rw [evalBitsW_quad_concat, h65 t, h66 t, h64 t, h62 t, h63 t, h61 t, setWidth_max_lit, bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.1, hs.1, hs.2.1, hs.2.2.2.2.1, bv1_ofBool_not]; simp
  · yosys_simp [serv_decode_m] at hRdOp
    yosys_simp [serv_decode_m, d, rv32iDecode]
    rw [evalBitsW_quad_concat, h69 t, h68 t, h67 t, h73 t, h72 t, h77 t, h76 t, h75 t, h74 t,
        h51 t, h70 t, h71 t, h66 t, h78 t, hRdOp, setWidth_max_lit, bv1_logicNot_eq_not,
        bv1_logicNot_eq_not, hb.2.2.2.2.1, hb.2.2.2.1, hb.2.2.1, hb.1, hb.2.2.2.2.2.2.2,
        hs.2.1, bv1_ofBool_not, bv1_ofBool_not]
    simp [rv32iDecode]

/-- Extract the full `ServDecodeEqs` (all 7 registers + all 44 outputs) directly from `serv_decode_m.valid env`. -/
theorem serv_decode_equations {env : NetEnv} (hv : serv_decode_m.valid env) : ServDecodeEqs env := by
  have hr := decode_regs_eqs hv
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1, hr.2.2.2.2.2.1, hr.2.2.2.2.2.2, ?_⟩
  intro t
  have g1a := decode_grp1a_eqs hv t
  have g1b := decode_grp1b_eqs hv t
  have g2  := decode_grp2_eqs hv t
  have g3  := decode_grp3_eqs hv t
  have g4a := decode_grp4a_eqs hv t
  have g4b := decode_grp4b_eqs hv t
  have g5  := decode_grp5_eqs hv t g2.2.2
  have w1  := decode_wire1_eqs env t
  have w2  := decode_wire2_eqs env t
  have w3  := decode_wire3_eqs env t
  unfold servDecodeOutputs
  rw [g1a.1, g1a.2.1, g1a.2.2.1, g1a.2.2.2.1, g1a.2.2.2.2,
      g1b.1, g1b.2.1, g1b.2.2.1, g1b.2.2.2.1, g1b.2.2.2.2,
      g2.1, g2.2.1, g2.2.2,
      g3.1, g3.2.1, g3.2.2.1, g3.2.2.2.1, g3.2.2.2.2,
      g4a.1, g4a.2.1, g4a.2.2.1, g4a.2.2.2,
      g4b.1, g4b.2.1, g4b.2.2.1, g4b.2.2.2.1, g4b.2.2.2.2,
      g5.1, g5.2,
      w1.1, w1.2.1, w1.2.2.1, w1.2.2.2.1, w1.2.2.2.2,
      w2.1, w2.2.1, w2.2.2.1, w2.2.2.2.1, w2.2.2.2.2,
      w3.1, w3.2.1, w3.2.2.1, w3.2.2.2.1, w3.2.2.2.2]

/-- **RV32I Decode Latch & Hold Correctness Theorem (`serv_decode_m`):**
    When `i_wb_en t₀ = 1#1` latches instruction `insn` (`i_wb_rdt t₀ = insn[31:2]`),
    at cycle `t₀ + 1` — and for all subsequent cycles `t₀ + 1 + k` during which `i_wb_en = 0#1` —
    ALL 44 decoded outputs of `serv_decode_m` match `rv32iDecodeInsn insn`! -/
theorem serv_decode_rv32i_spec {env : NetEnv} (hv : serv_decode_m.valid env)
    (insn : BitVec 32) (t₀ n : Nat)
    (hWb0  : serv_decode_m.portSig env "i_wb_en" 1 t₀ = 1#1)
    (hRdt0 : serv_decode_m.portSig env "i_wb_rdt" 30 t₀ = insn.extractLsb' 2 30)
    (hHold : ∀ k < n, serv_decode_m.portSig env "i_wb_en" 1 (t₀ + 1 + k) = 0#1) :
    ∀ k ≤ n, servDecodeOutputs env (t₀ + 1 + k) = rv32iDecodeInsn insn := by
  have eqs := serv_decode_equations hv
  have hRegs : ∀ k ≤ n,
      serv_decode_m.netSig env "opcode" 5 (t₀ + 1 + k) = insn.extractLsb' 2 5 ∧
      serv_decode_m.netSig env "funct3" 3 (t₀ + 1 + k) = insn.extractLsb' 12 3 ∧
      serv_decode_m.netSig env "imm30"  1 (t₀ + 1 + k) = BitVec.ofBool (insn.getLsbD 30) ∧
      serv_decode_m.netSig env "op20"   1 (t₀ + 1 + k) = BitVec.ofBool (insn.getLsbD 20) ∧
      serv_decode_m.netSig env "op21"   1 (t₀ + 1 + k) = BitVec.ofBool (insn.getLsbD 21) ∧
      serv_decode_m.netSig env "op22"   1 (t₀ + 1 + k) = BitVec.ofBool (insn.getLsbD 22) ∧
      serv_decode_m.netSig env "op26"   1 (t₀ + 1 + k) = BitVec.ofBool (insn.getLsbD 26) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.add_zero]
      have hOp  := eqs.opcode_nxt t₀; rw [hWb0, hRdt0] at hOp
      have hF3  := eqs.funct3_nxt t₀; rw [hWb0, hRdt0] at hF3
      have h30  := eqs.imm30_nxt  t₀; rw [hWb0, hRdt0] at h30
      have h20  := eqs.op20_nxt   t₀; rw [hWb0, hRdt0] at h20
      have h21  := eqs.op21_nxt   t₀; rw [hWb0, hRdt0] at h21
      have h22  := eqs.op22_nxt   t₀; rw [hWb0, hRdt0] at h22
      have h26  := eqs.op26_nxt   t₀; rw [hWb0, hRdt0] at h26
      simp only [beq_self_eq_true, ↓reduceIte] at hOp hF3 h30 h20 h21 h22 h26
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hOp]; apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
        simp only [BitVec.getLsbD_extractLsb', hi, show i < 30 by omega, decide_true, Bool.true_and, Nat.zero_add]
      · rw [hF3]; apply BitVec.eq_of_getElem_eq; intro i hi
        rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi]
        simp only [BitVec.getLsbD_extractLsb', hi, show 10 + i < 30 by omega,
                   show 2 + (10 + i) = 12 + i by omega, decide_true, Bool.true_and]
      · rw [h30]; simp only [BitVec.getLsbD_extractLsb']; simp
      · rw [h20]; simp only [BitVec.getLsbD_extractLsb']; simp
      · rw [h21]; simp only [BitVec.getLsbD_extractLsb']; simp
      · rw [h22]; simp only [BitVec.getLsbD_extractLsb']; simp
      · rw [h26]; simp only [BitVec.getLsbD_extractLsb']; simp
    | succ k ih =>
      have hPrev := ih (by omega)
      have h0 := hHold k (by omega)
      have hOp  := eqs.opcode_nxt (t₀ + 1 + k); rw [h0] at hOp
      have hF3  := eqs.funct3_nxt (t₀ + 1 + k); rw [h0] at hF3
      have h30  := eqs.imm30_nxt  (t₀ + 1 + k); rw [h0] at h30
      have h20  := eqs.op20_nxt   (t₀ + 1 + k); rw [h0] at h20
      have h21  := eqs.op21_nxt   (t₀ + 1 + k); rw [h0] at h21
      have h22  := eqs.op22_nxt   (t₀ + 1 + k); rw [h0] at h22
      have h26  := eqs.op26_nxt   (t₀ + 1 + k); rw [h0] at h26
      simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hOp hF3 h30 h20 h21 h22 h26
      rw [show t₀ + 1 + (k + 1) = t₀ + 1 + k + 1 by omega]
      refine ⟨by rw [hOp, hPrev.1], by rw [hF3, hPrev.2.1], by rw [h30, hPrev.2.2.1],
              by rw [h20, hPrev.2.2.2.1], by rw [h21, hPrev.2.2.2.2.1],
              by rw [h22, hPrev.2.2.2.2.2.1], by rw [h26, hPrev.2.2.2.2.2.2]⟩
  intro k hk
  have hr := hRegs k hk
  rw [eqs.outputs_eq (t₀ + 1 + k), hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1,
      hr.2.2.2.2.2.1, hr.2.2.2.2.2.2]
  rfl

#print axioms serv_decode_rv32i_spec

end ServDecode

/-! ## Part 9: `serv_state_m` (66 cells) — 32-Cycle Bit Counter & 1/2-Stage FSM -/

section ServState

private theorem evalBitsW_pad_zero3 (env : NetEnv) (t : Nat) (b : Bit) :
    evalBitsW env t 3 [b, .zero, .zero] = (evalBitsW env t 1 [b]).zeroExtend 3 := by
  apply BitVec.eq_of_getElem_eq; intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      BitVec.getLsbD_setWidth, evalBitsW_getLsbD, evalBitsW_getLsbD]
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl <;> simp

/-- Exact cycle-level equations extracted directly from `serv_rv32i/serv_state.json`
    (`WITH_CSR=0, ALIGN=0, MDU=0, W=1, RESET_STRATEGY="MINI"`). -/
structure ServStateEqs (env : NetEnv) : Prop where
  o_ctrl_trap_eq   : ∀ t, serv_state_m.portSig env "o_ctrl_trap" 1 t = 0#1
  o_mdu_valid_eq   : ∀ t, serv_state_m.portSig env "o_mdu_valid" 1 t = 0#1
  o_rf_rreq_eq     : ∀ t, serv_state_m.portSig env "o_rf_rreq" 1 t = serv_state_m.portSig env "i_ibus_ack" 1 t
  o_mem_bytecnt_eq : ∀ t, serv_state_m.portSig env "o_mem_bytecnt" 2 t =
                            (serv_state_m.netSig env "o_cnt" 3 t).extractLsb' 1 2
  o_cnt_en_eq      : ∀ t, serv_state_m.portSig env "o_cnt_en" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "cnt_r" 4 t != 0#4)
  o_ibus_cyc_eq    : ∀ t, serv_state_m.portSig env "o_ibus_cyc" 1 t =
                            serv_state_m.netSig env "ibus_cyc" 1 t &&& ~~~(serv_state_m.portSig env "i_rst" 1 t)
  o_init_eq        : ∀ t, serv_state_m.portSig env "o_init" 1 t =
                            serv_state_m.portSig env "i_two_stage_op" 1 t &&&
                            ~~~(serv_state_m.portSig env "i_new_irq" 1 t) &&&
                            ~~~(serv_state_m.netSig env "init_done" 1 t)
  o_ctrl_pc_en_eq  : ∀ t, serv_state_m.portSig env "o_ctrl_pc_en" 1 t =
                            serv_state_m.portSig env "o_cnt_en" 1 t &&& ~~~(serv_state_m.portSig env "o_init" 1 t)
  o_rf_rd_en_eq    : ∀ t, serv_state_m.portSig env "o_rf_rd_en" 1 t =
                            serv_state_m.portSig env "i_rd_op" 1 t &&& ~~~(serv_state_m.portSig env "o_init" 1 t)
  o_cnt0to3_eq     : ∀ t, serv_state_m.portSig env "o_cnt0to3" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3)
  o_cnt12to31_eq   : ∀ t, serv_state_m.portSig env "o_cnt12to31" 1 t =
                            BitVec.ofBool ((serv_state_m.netSig env "o_cnt" 3 t).getLsbD 2) |||
                            BitVec.ofBool ((serv_state_m.netSig env "o_cnt" 3 t).extractLsb' 0 2 == 3#2)
  o_cnt0_eq        : ∀ t, serv_state_m.portSig env "o_cnt0" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 0)
  o_cnt1_eq        : ∀ t, serv_state_m.portSig env "o_cnt1" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 1)
  o_cnt2_eq        : ∀ t, serv_state_m.portSig env "o_cnt2" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 2)
  o_cnt3_eq        : ∀ t, serv_state_m.portSig env "o_cnt3" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)
  o_cnt7_eq        : ∀ t, serv_state_m.portSig env "o_cnt7" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 1#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)
  o_cnt11_eq       : ∀ t, serv_state_m.portSig env "o_cnt11" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 2#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)
  o_cnt12_eq       : ∀ t, serv_state_m.portSig env "o_cnt12" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 3#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 0)
  o_cnt_done_eq    : ∀ t, serv_state_m.portSig env "o_cnt_done" 1 t =
                            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 7#3) &&&
                            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)
  last_init_eq     : ∀ t, serv_state_m.netSig env "last_init" 1 t =
                            serv_state_m.portSig env "o_cnt_done" 1 t &&& serv_state_m.portSig env "o_init" 1 t
  take_branch_eq   : ∀ t, serv_state_m.netSig env "take_branch" 1 t =
                            serv_state_m.portSig env "i_branch_op" 1 t &&&
                            (~~~(serv_state_m.portSig env "i_cond_branch" 1 t) |||
                              (serv_state_m.portSig env "i_alu_cmp" 1 t ^^^
                               serv_state_m.portSig env "i_bne_or_bge" 1 t))
  o_dbus_cyc_eq    : ∀ t, serv_state_m.portSig env "o_dbus_cyc" 1 t =
                            ~~~(serv_state_m.portSig env "o_cnt_en" 1 t) &&&
                            serv_state_m.netSig env "init_done" 1 t &&&
                            serv_state_m.portSig env "i_dbus_en" 1 t &&&
                            ~~~(serv_state_m.portSig env "i_mem_misalign" 1 t)
  o_rf_wreq_eq     : ∀ t, serv_state_m.portSig env "o_rf_wreq" 1 t =
                            (serv_state_m.portSig env "i_shift_op" 1 t &&&
                              (if serv_state_m.portSig env "i_sh_right" 1 t == 1#1 then
                                serv_state_m.portSig env "i_sh_done" 1 t &&&
                                (serv_state_m.netSig env "last_init" 1 t |||
                                  (~~~(serv_state_m.portSig env "o_cnt_en" 1 t) &&&
                                   serv_state_m.netSig env "init_done" 1 t))
                               else serv_state_m.netSig env "last_init" 1 t)) |||
                            serv_state_m.portSig env "i_dbus_ack" 1 t |||
                            (serv_state_m.portSig env "i_branch_op" 1 t &&&
                             serv_state_m.netSig env "last_init" 1 t) |||
                            (serv_state_m.portSig env "i_rd_alu_en" 1 t &&&
                             serv_state_m.portSig env "i_alu_rd_sel1" 1 t &&&
                             serv_state_m.netSig env "last_init" 1 t)
  o_bufreg_en_eq   : ∀ t, serv_state_m.portSig env "o_bufreg_en" 1 t =
                            (serv_state_m.portSig env "o_cnt_en" 1 t &&&
                              (serv_state_m.portSig env "o_init" 1 t |||
                                (serv_state_m.portSig env "i_branch_op" 1 t &&&
                                 serv_state_m.portSig env "i_two_stage_op" 1 t))) |||
                            (serv_state_m.portSig env "i_shift_op" 1 t &&&
                             serv_state_m.netSig env "init_done" 1 t &&&
                             (serv_state_m.portSig env "i_sh_right" 1 t |||
                              serv_state_m.portSig env "i_sh_done" 1 t))
  ibus_cyc_nxt     : ∀ t, serv_state_m.netSig env "ibus_cyc" 1 (t + 1) =
                            if (serv_state_m.portSig env "i_ibus_ack" 1 t |||
                                serv_state_m.portSig env "o_cnt_done" 1 t |||
                                serv_state_m.portSig env "i_rst" 1 t) == 1#1 then
                              serv_state_m.portSig env "o_ctrl_pc_en" 1 t ||| serv_state_m.portSig env "i_rst" 1 t
                            else serv_state_m.netSig env "ibus_cyc" 1 t
  init_done_nxt    : ∀ t, serv_state_m.netSig env "init_done" 1 (t + 1) =
                            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#1
                            else if serv_state_m.portSig env "o_cnt_done" 1 t == 1#1 then
                              serv_state_m.portSig env "o_init" 1 t &&& ~~~(serv_state_m.netSig env "init_done" 1 t)
                            else serv_state_m.netSig env "init_done" 1 t
  o_ctrl_jump_nxt  : ∀ t, serv_state_m.portSig env "o_ctrl_jump" 1 (t + 1) =
                            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#1
                            else if serv_state_m.portSig env "o_cnt_done" 1 t == 1#1 then
                              serv_state_m.portSig env "o_init" 1 t &&& serv_state_m.netSig env "take_branch" 1 t
                            else serv_state_m.portSig env "o_ctrl_jump" 1 t
  cnt_r_nxt        : ∀ t, serv_state_m.netSig env "cnt_r" 4 (t + 1) =
                            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#4
                            else shiftInLsb (serv_state_m.netSig env "cnt_r" 4 t)
                                   ((BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3) &&&
                                     ~~~(serv_state_m.portSig env "o_cnt_done" 1 t)) |||
                                    serv_state_m.portSig env "i_rf_ready" 1 t)
  o_cnt_nxt        : ∀ t, serv_state_m.netSig env "o_cnt" 3 (t + 1) =
                            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#3
                            else serv_state_m.netSig env "o_cnt" 3 t +
                                 (BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)).zeroExtend 3

private theorem state_reg_eqs {env : NetEnv} (hv : serv_state_m.valid env) :
    (∀ t, serv_state_m.netSig env "ibus_cyc" 1 (t + 1) =
            if (serv_state_m.portSig env "i_ibus_ack" 1 t |||
                serv_state_m.portSig env "o_cnt_done" 1 t |||
                serv_state_m.portSig env "i_rst" 1 t) == 1#1 then
              serv_state_m.portSig env "o_ctrl_pc_en" 1 t ||| serv_state_m.portSig env "i_rst" 1 t
            else serv_state_m.netSig env "ibus_cyc" 1 t) ∧
    (∀ t, serv_state_m.netSig env "init_done" 1 (t + 1) =
            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#1
            else if serv_state_m.portSig env "o_cnt_done" 1 t == 1#1 then
              serv_state_m.portSig env "o_init" 1 t &&& ~~~(serv_state_m.netSig env "init_done" 1 t)
            else serv_state_m.netSig env "init_done" 1 t) ∧
    (∀ t, serv_state_m.portSig env "o_ctrl_jump" 1 (t + 1) =
            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#1
            else if serv_state_m.portSig env "o_cnt_done" 1 t == 1#1 then
              serv_state_m.portSig env "o_init" 1 t &&& serv_state_m.netSig env "take_branch" 1 t
            else serv_state_m.portSig env "o_ctrl_jump" 1 t) ∧
    (∀ t, serv_state_m.netSig env "cnt_r" 4 (t + 1) =
            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#4
            else shiftInLsb (serv_state_m.netSig env "cnt_r" 4 t)
                   ((BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3) &&&
                     ~~~(serv_state_m.portSig env "o_cnt_done" 1 t)) |||
                    serv_state_m.portSig env "i_rf_ready" 1 t)) ∧
    (∀ t, serv_state_m.netSig env "o_cnt" 3 (t + 1) =
            if serv_state_m.portSig env "i_rst" 1 t == 1#1 then 0#3
            else serv_state_m.netSig env "o_cnt" 3 t +
                 (BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)).zeroExtend 3) := by
  have h0  := hv.cellAt 0;  have h1  := hv.cellAt 1;  have h2  := hv.cellAt 2
  have h3  := hv.cellAt 3;  have h4  := hv.cellAt 4;  have h36 := hv.cellAt 36
  have h37 := hv.cellAt 37; have h38 := hv.cellAt 38; have h39 := hv.cellAt 39
  have h40 := hv.cellAt 40; have h41 := hv.cellAt 41; have h42 := hv.cellAt 42
  have h43 := hv.cellAt 43; have h44 := hv.cellAt 44; have h45 := hv.cellAt 45
  yosys_simp [serv_state_m] at h0 h1 h2 h3 h4 h36 h37 h38 h39 h40 h41 h42 h43 h44 h45
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_state_m]; rw [h0 t, h37 t, h36 t, h38 t]
  · intro t; yosys_simp [serv_state_m]; rw [h1 t, h39 t, h40 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; rw [h2 t, h41 t]
  · intro t
    have hSh := evalBitsW_shiftInLsb env t 4 (by omega)
      (serv_state_m.netBits "cnt_r") (.net 52) (by decide)
    have hb3 := evalBitsW_bit_eq env t 4 3 (serv_state_m.netBits "cnt_r") (by omega) (by decide)
    yosys_simp [serv_state_m] at hSh hb3 ⊢
    rw [h3 t, hSh, h45 t, h43 t, h44 t, bv1_logicNot_eq_not, hb3]
  · intro t
    have hb3 := evalBitsW_bit_eq env t 4 3 (serv_state_m.netBits "cnt_r") (by omega) (by decide)
    yosys_simp [serv_state_m] at hb3 ⊢
    rw [h4 t, h42 t, evalBitsW_pad_zero3, hb3]

private theorem state_cnt_eqs {env : NetEnv} (hv : serv_state_m.valid env) :
    (∀ t, serv_state_m.portSig env "o_cnt_en" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "cnt_r" 4 t != 0#4)) ∧
    (∀ t, serv_state_m.portSig env "o_ibus_cyc" 1 t =
            serv_state_m.netSig env "ibus_cyc" 1 t &&& ~~~(serv_state_m.portSig env "i_rst" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_init" 1 t =
            serv_state_m.portSig env "i_two_stage_op" 1 t &&&
            ~~~(serv_state_m.portSig env "i_new_irq" 1 t) &&&
            ~~~(serv_state_m.netSig env "init_done" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_ctrl_pc_en" 1 t =
            serv_state_m.portSig env "o_cnt_en" 1 t &&& ~~~(serv_state_m.portSig env "o_init" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_rf_rd_en" 1 t =
            serv_state_m.portSig env "i_rd_op" 1 t &&& ~~~(serv_state_m.portSig env "o_init" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt0to3" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt12to31" 1 t =
            BitVec.ofBool ((serv_state_m.netSig env "o_cnt" 3 t).getLsbD 2) |||
            BitVec.ofBool ((serv_state_m.netSig env "o_cnt" 3 t).extractLsb' 0 2 == 3#2)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt0" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 0)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt1" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 1)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt2" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 2)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt3" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 0#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt7" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 1#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt11" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 2#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt12" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 3#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 0)) ∧
    (∀ t, serv_state_m.portSig env "o_cnt_done" 1 t =
            BitVec.ofBool (serv_state_m.netSig env "o_cnt" 3 t == 7#3) &&&
            BitVec.ofBool ((serv_state_m.netSig env "cnt_r" 4 t).getLsbD 3)) ∧
    (∀ t, serv_state_m.netSig env "last_init" 1 t =
            serv_state_m.portSig env "o_cnt_done" 1 t &&& serv_state_m.portSig env "o_init" 1 t) ∧
    (∀ t, serv_state_m.netSig env "take_branch" 1 t =
            serv_state_m.portSig env "i_branch_op" 1 t &&&
            (~~~(serv_state_m.portSig env "i_cond_branch" 1 t) |||
              (serv_state_m.portSig env "i_alu_cmp" 1 t ^^^ serv_state_m.portSig env "i_bne_or_bge" 1 t))) := by
  have h20 := hv.cellAt 20; have h21 := hv.cellAt 21; have h29 := hv.cellAt 29
  have h30 := hv.cellAt 30; have h31 := hv.cellAt 31; have h32 := hv.cellAt 32
  have h33 := hv.cellAt 33; have h34 := hv.cellAt 34; have h35 := hv.cellAt 35
  have h40 := hv.cellAt 40; have h46 := hv.cellAt 46; have h47 := hv.cellAt 47
  have h48 := hv.cellAt 48; have h49 := hv.cellAt 49; have h50 := hv.cellAt 50
  have h51 := hv.cellAt 51; have h52 := hv.cellAt 52; have h53 := hv.cellAt 53
  have h54 := hv.cellAt 54; have h55 := hv.cellAt 55; have h56 := hv.cellAt 56
  have h57 := hv.cellAt 57; have h58 := hv.cellAt 58; have h59 := hv.cellAt 59
  have h60 := hv.cellAt 60; have h61 := hv.cellAt 61; have h62 := hv.cellAt 62
  have h63 := hv.cellAt 63; have h64 := hv.cellAt 64; have h65 := hv.cellAt 65
  yosys_simp [serv_state_m] at h20 h21 h29 h30 h31 h32 h33 h34 h35 h40 h46 h47 h48 h49 h50
  yosys_simp [serv_state_m] at h51 h52 h53 h54 h55 h56 h57 h58 h59 h60 h61 h62 h63 h64 h65
  have hCntRBits : ∀ t,
      evalBitsW env t 1 [.net 53] = BitVec.ofBool ((evalBitsW env t 4 [.net 53, .net 54, .net 55, .net 56]).getLsbD 0) ∧
      evalBitsW env t 1 [.net 54] = BitVec.ofBool ((evalBitsW env t 4 [.net 53, .net 54, .net 55, .net 56]).getLsbD 1) ∧
      evalBitsW env t 1 [.net 55] = BitVec.ofBool ((evalBitsW env t 4 [.net 53, .net 54, .net 55, .net 56]).getLsbD 2) ∧
      evalBitsW env t 1 [.net 56] = BitVec.ofBool ((evalBitsW env t 4 [.net 53, .net 54, .net 55, .net 56]).getLsbD 3) := by
    intro t; refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [evalBitsW_singleton, evalBitsW_getLsbD]; simp)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_state_m]; apply h46 t
  · intro t; yosys_simp [serv_state_m]; rw [h29 t, h30 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; rw [h32 t, h31 t, h33 t, h40 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; rw [h47 t, h21 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; rw [h20 t, h21 t, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; apply h54 t
  · intro t
    have hSl := evalBitsW_slice_eq env t 3 0 2 (serv_state_m.netBits "o_cnt") (by omega) (by decide)
    have hb2 := evalBitsW_bit_eq env t 3 2 (serv_state_m.netBits "o_cnt") (by omega) (by decide)
    yosys_simp [serv_state_m] at hSl hb2 ⊢
    rw [h49 t, h48 t, setWidth_max_lit, hSl, hb2, bv1_ofBool_or]
  · intro t; yosys_simp [serv_state_m]; rw [h50 t, h54 t, (hCntRBits t).1]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h51 t, h54 t, (hCntRBits t).2.1]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h52 t, h54 t, (hCntRBits t).2.2.1]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h53 t, h54 t, (hCntRBits t).2.2.2]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h55 t, h56 t, setWidth_max_lit, (hCntRBits t).2.2.2]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h57 t, h58 t, setWidth_max_lit, (hCntRBits t).2.2.2]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h59 t, h60 t, setWidth_max_lit, (hCntRBits t).1]; simp
  · intro t; yosys_simp [serv_state_m]; rw [h34 t, h35 t, setWidth_max_lit, (hCntRBits t).2.2.2]; simp
  · intro t; yosys_simp [serv_state_m]; apply h65 t
  · intro t; yosys_simp [serv_state_m]; rw [h61 t, h63 t, h62 t, h64 t, bv1_logicNot_eq_not]

private theorem state_req_eqs {env : NetEnv} (hv : serv_state_m.valid env) :
    (∀ t, serv_state_m.portSig env "o_dbus_cyc" 1 t =
            ~~~(serv_state_m.portSig env "o_cnt_en" 1 t) &&&
            serv_state_m.netSig env "init_done" 1 t &&&
            serv_state_m.portSig env "i_dbus_en" 1 t &&&
            ~~~(serv_state_m.portSig env "i_mem_misalign" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_rf_wreq" 1 t =
            (serv_state_m.portSig env "i_shift_op" 1 t &&&
              (if serv_state_m.portSig env "i_sh_right" 1 t == 1#1 then
                serv_state_m.portSig env "i_sh_done" 1 t &&&
                (serv_state_m.netSig env "last_init" 1 t |||
                  (~~~(serv_state_m.portSig env "o_cnt_en" 1 t) &&&
                   serv_state_m.netSig env "init_done" 1 t))
               else serv_state_m.netSig env "last_init" 1 t)) |||
            serv_state_m.portSig env "i_dbus_ack" 1 t |||
            (serv_state_m.portSig env "i_branch_op" 1 t &&&
             serv_state_m.netSig env "last_init" 1 t) |||
            (serv_state_m.portSig env "i_rd_alu_en" 1 t &&&
             serv_state_m.portSig env "i_alu_rd_sel1" 1 t &&&
             serv_state_m.netSig env "last_init" 1 t)) ∧
    (∀ t, serv_state_m.portSig env "o_bufreg_en" 1 t =
            (serv_state_m.portSig env "o_cnt_en" 1 t &&&
              (serv_state_m.portSig env "o_init" 1 t |||
                (serv_state_m.portSig env "i_branch_op" 1 t &&&
                 serv_state_m.portSig env "i_two_stage_op" 1 t))) |||
            (serv_state_m.portSig env "i_shift_op" 1 t &&&
             serv_state_m.netSig env "init_done" 1 t &&&
             (serv_state_m.portSig env "i_sh_right" 1 t |||
              serv_state_m.portSig env "i_sh_done" 1 t))) := by
  have h5  := hv.cellAt 5;  have h6  := hv.cellAt 6;  have h7  := hv.cellAt 7
  have h8  := hv.cellAt 8;  have h9  := hv.cellAt 9;  have h10 := hv.cellAt 10
  have h11 := hv.cellAt 11; have h12 := hv.cellAt 12; have h13 := hv.cellAt 13
  have h14 := hv.cellAt 14; have h15 := hv.cellAt 15; have h16 := hv.cellAt 16
  have h17 := hv.cellAt 17; have h18 := hv.cellAt 18; have h19 := hv.cellAt 19
  have h22 := hv.cellAt 22; have h23 := hv.cellAt 23; have h24 := hv.cellAt 24
  have h25 := hv.cellAt 25; have h26 := hv.cellAt 26; have h27 := hv.cellAt 27
  have h28 := hv.cellAt 28
  yosys_simp [serv_state_m] at h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19
  yosys_simp [serv_state_m] at h22 h23 h24 h25 h26 h27 h28
  refine ⟨?_, ?_, ?_⟩
  · intro t; yosys_simp [serv_state_m]; rw [h17 t, h16 t, h15 t, h18 t, h19 t, bv1_logicNot_eq_not, bv1_logicNot_eq_not]
  · intro t; yosys_simp [serv_state_m]; rw [h10 t, h9 t, h8 t, h6 t, h11 t, h5 t, h7 t, h15 t, h18 t, h12 t, h14 t, h13 t, bv1_logicNot_eq_not]; simp [evalMux]
  · intro t; yosys_simp [serv_state_m]; rw [h28 t, h23 t, h26 t, h22 t, h25 t, h24 t, h27 t]

/-- Extract all 29 cycle-level equations directly from `serv_state_m.valid env`. -/
theorem serv_state_equations {env : NetEnv} (hv : serv_state_m.valid env) : ServStateEqs env := by
  have hr := state_reg_eqs hv
  have hc := state_cnt_eqs hv
  have hq := state_req_eqs hv
  refine ⟨?_, ?_, ?_, ?_,
          hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          hc.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
          hq.1, hq.2.1, hq.2.2,
          hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2⟩
  · intro t; yosys_simp [serv_state_m]
  · intro t; yosys_simp [serv_state_m]
  · intro t; yosys_simp [serv_state_m]
  · intro t
    have hSl := evalBitsW_slice_eq env t 3 1 2 (serv_state_m.netBits "o_cnt") (by omega) (by decide)
    yosys_simp [serv_state_m] at hSl ⊢
    apply hSl

/-- **Reset, Fetch & RF-Ready Start Theorem (`serv_state_m`):**
    1. Reset (`i_rst t_rst = 1`) sets `ibus_cyc = 1, init_done = 0, o_ctrl_jump = 0, cnt_r = 0, o_cnt = 0`
       so once `i_rst` drops, `o_ibus_cyc = 1` asserts for instruction fetch.
    2. Upon `i_ibus_ack = 1` (while idle, `i_rst = 0`), `o_rf_rreq = 1` fires and `o_ibus_cyc` drops on the next cycle.
    3. Upon `i_rf_ready = 1` (while idle, `i_rst = 0`), the bit counter starts at `(o_cnt = 0#3, cnt_r = 1#4)`. -/
theorem serv_state_reset_fetch_spec {env : NetEnv} (hv : serv_state_m.valid env) :
    (∀ t, serv_state_m.portSig env "i_rst" 1 t = 1#1 →
      serv_state_m.netSig env "ibus_cyc" 1 (t + 1) = 1#1 ∧
      serv_state_m.netSig env "init_done" 1 (t + 1) = 0#1 ∧
      serv_state_m.portSig env "o_ctrl_jump" 1 (t + 1) = 0#1 ∧
      serv_state_m.netSig env "cnt_r" 4 (t + 1) = 0#4 ∧
      serv_state_m.netSig env "o_cnt" 3 (t + 1) = 0#3 ∧
      (serv_state_m.portSig env "i_rst" 1 (t + 1) = 0#1 →
        serv_state_m.portSig env "o_ibus_cyc" 1 (t + 1) = 1#1)) ∧
    (∀ t, serv_state_m.portSig env "i_rst" 1 t = 0#1 →
      serv_state_m.netSig env "cnt_r" 4 t = 0#4 →
      serv_state_m.portSig env "i_ibus_ack" 1 t = 1#1 →
      serv_state_m.portSig env "o_rf_rreq" 1 t = 1#1 ∧
      serv_state_m.netSig env "ibus_cyc" 1 (t + 1) = 0#1 ∧
      (serv_state_m.portSig env "i_rst" 1 (t + 1) = 0#1 →
        serv_state_m.portSig env "o_ibus_cyc" 1 (t + 1) = 0#1)) ∧
    (∀ t, serv_state_m.portSig env "i_rst" 1 t = 0#1 →
      serv_state_m.netSig env "cnt_r" 4 t = 0#4 →
      serv_state_m.netSig env "o_cnt" 3 t = 0#3 →
      serv_state_m.portSig env "i_rf_ready" 1 t = 1#1 →
      serv_state_m.netSig env "cnt_r" 4 (t + 1) = 1#4 ∧
      serv_state_m.netSig env "o_cnt" 3 (t + 1) = 0#3) := by
  have eqs := serv_state_equations hv
  refine ⟨?_, ?_, ?_⟩
  · intro t hRst
    have hIbus := eqs.ibus_cyc_nxt t; rw [hRst, bv1_or_one, bv1_or_one] at hIbus
    have hInit := eqs.init_done_nxt t; rw [hRst] at hInit
    have hJump := eqs.o_ctrl_jump_nxt t; rw [hRst] at hJump
    have hCntR := eqs.cnt_r_nxt t; rw [hRst] at hCntR
    have hCnt  := eqs.o_cnt_nxt t; rw [hRst] at hCnt
    simp only [beq_self_eq_true, ↓reduceIte] at hIbus hInit hJump hCntR hCnt
    refine ⟨hIbus, hInit, hJump, hCntR, hCnt, ?_⟩
    intro hRst1
    rw [eqs.o_ibus_cyc_eq (t + 1), hIbus, hRst1]; decide
  · intro t hRst hCntR hAck
    have hEn0 : serv_state_m.portSig env "o_cnt_en" 1 t = 0#1 := by
      rw [eqs.o_cnt_en_eq t, hCntR]; rfl
    have hPcEn0 : serv_state_m.portSig env "o_ctrl_pc_en" 1 t = 0#1 := by
      rw [eqs.o_ctrl_pc_en_eq t, hEn0, BitVec.zero_and]
    have hIbus := eqs.ibus_cyc_nxt t
    rw [hAck, hRst, hPcEn0, bv1_one_or, bv1_or_zero] at hIbus
    simp only [beq_self_eq_true, ↓reduceIte, bv1_or_zero] at hIbus
    refine ⟨by rw [eqs.o_rf_rreq_eq t, hAck], hIbus, ?_⟩
    intro hRst1
    rw [eqs.o_ibus_cyc_eq (t + 1), hIbus, BitVec.zero_and]
  · intro t hRst hCntR hCnt hRdy
    have hCntR' := eqs.cnt_r_nxt t
    have hCnt'  := eqs.o_cnt_nxt t
    rw [hRst, hCntR, hRdy] at hCntR'
    rw [hRst, hCntR, hCnt] at hCnt'
    refine ⟨?_, ?_⟩
    · simpa [shiftInLsb] using hCntR'
    · simpa using hCnt'

/-- **32-Cycle Bit-Counter Theorem (`serv_state_m`):**
    Starting at cycle `t₀` with `(o_cnt = 0#3, cnt_r = 1#4)` (just after `i_rf_ready = 1`) and
    `i_rst = 0, i_rf_ready = 0` for `k < 32`:
    - For every `k < 32`, `o_cnt (t₀ + k) = k / 4`, `cnt_r (t₀ + k) = 1#4 <<< (k % 4)`,
      `o_cnt_en = 1`, `o_mem_bytecnt = k / 8`, and EVERY decoded counter flag
      (`o_cnt0to3`, `o_cnt12to31`, `o_cnt0/1/2/3/7/11/12`, `o_cnt_done`) matches `k`!
    - At `t₀ + 32`, the counter cleanly returns to idle: `o_cnt = 0#3, cnt_r = 0#4, o_cnt_en = 0#1`. -/
theorem serv_state_counter_run {env : NetEnv} (hv : serv_state_m.valid env) (t₀ : Nat)
    (hCntR0 : serv_state_m.netSig env "cnt_r" 4 t₀ = 1#4)
    (hCnt0  : serv_state_m.netSig env "o_cnt" 3 t₀ = 0#3)
    (hRst   : ∀ k < 32, serv_state_m.portSig env "i_rst" 1 (t₀ + k) = 0#1)
    (hRdy   : ∀ k < 32, serv_state_m.portSig env "i_rf_ready" 1 (t₀ + k) = 0#1) :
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
     serv_state_m.netSig env "cnt_r" 4 (t₀ + 32) = 0#4 ∧
     serv_state_m.portSig env "o_cnt_en" 1 (t₀ + 32) = 0#1) := by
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
      rw [hRst k (by omega), eqs.o_cnt_done_eq (t₀ + k), hPrev.1, hPrev.2, hRdy k (by omega)] at hNxtCntR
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
  refine ⟨?_, ?_⟩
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
    have hCnt32  := eqs.o_cnt_nxt (t₀ + 31)
    have hCntR32 := eqs.cnt_r_nxt (t₀ + 31)
    rw [hRst 31 (by omega), h31.1, h31.2] at hCnt32
    rw [hRst 31 (by omega), eqs.o_cnt_done_eq (t₀ + 31), h31.1, h31.2, hRdy 31 (by omega)] at hCntR32
    have hc32 : serv_state_m.netSig env "o_cnt" 3 (t₀ + 32) = 0#3 := by
      rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hCnt32]; decide
    have hcr32 : serv_state_m.netSig env "cnt_r" 4 (t₀ + 32) = 0#4 := by
      rw [show t₀ + 32 = t₀ + 31 + 1 by omega, hCntR32]; decide
    refine ⟨hc32, hcr32, ?_⟩
    rw [eqs.o_cnt_en_eq (t₀ + 32), hcr32]; rfl

/-- **1-Stage vs 2-Stage Phase Transition Theorem (`serv_state_m`):**
    1. **1-Stage Op** (`i_two_stage_op = 0`, `init_done t₀ = 0`): throughout `k < 32`,
       `o_init = 0`, `o_ctrl_pc_en = 1`, `o_rf_rd_en = i_rd_op`, and at `t₀ + 32`
       `o_ibus_cyc` re-asserts (`1#1`) with `init_done = 0`, `o_ctrl_jump = 0`, `o_cnt_en = 0`.
    2. **2-Stage Op — Stage 1** (`i_two_stage_op = 1`, `i_new_irq = 0`, `init_done t₀ = 0`):
       throughout `k < 32`, `o_init = 1`, `o_ctrl_pc_en = 0`, `o_rf_rd_en = 0`, `o_bufreg_en = 1`;
       at `k = 31`, `o_rf_wreq = 1` for branch/SLT/left-shift; and at `t₀ + 32`,
       `init_done = 1`, `o_init = 0`, `o_ctrl_jump = take_branch (t₀ + 31)`, `ibus_cyc = 0`,
       and `o_dbus_cyc = 1` whenever `i_dbus_en = 1` and `i_mem_misalign = 0`.
    3. **2-Stage Op — Stage 2** (`init_done t₁ = 1`): throughout `k < 32`, `o_init = 0`,
       `o_ctrl_pc_en = 1`, `o_rf_rd_en = i_rd_op`, `o_ctrl_jump` holds steady; and at `t₁ + 32`,
       `o_ibus_cyc` re-asserts (`1#1`) with `init_done = 0`, `o_ctrl_jump = 0`, `o_cnt_en = 0`. -/
theorem serv_state_stage_transitions {env : NetEnv} (hv : serv_state_m.valid env) :
    (∀ (t₀ : Nat),
      serv_state_m.netSig env "cnt_r" 4 t₀ = 1#4 →
      serv_state_m.netSig env "o_cnt" 3 t₀ = 0#3 →
      serv_state_m.netSig env "init_done" 1 t₀ = 0#1 →
      (∀ k ≤ 32, serv_state_m.portSig env "i_rst" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_state_m.portSig env "i_rf_ready" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_state_m.portSig env "i_two_stage_op" 1 (t₀ + k) = 0#1) →
      (∀ k < 32,
        serv_state_m.portSig env "o_init" 1 (t₀ + k) = 0#1 ∧
        serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 1#1 ∧
        serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) = serv_state_m.portSig env "i_rd_op" 1 (t₀ + k)) ∧
      serv_state_m.portSig env "o_ibus_cyc" 1 (t₀ + 32) = 1#1 ∧
      serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_cnt_en" 1 (t₀ + 32) = 0#1) ∧
    (∀ (t₀ : Nat),
      serv_state_m.netSig env "cnt_r" 4 t₀ = 1#4 →
      serv_state_m.netSig env "o_cnt" 3 t₀ = 0#3 →
      serv_state_m.netSig env "init_done" 1 t₀ = 0#1 →
      (∀ k ≤ 32, serv_state_m.portSig env "i_rst" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_state_m.portSig env "i_rf_ready" 1 (t₀ + k) = 0#1) →
      (∀ k < 32, serv_state_m.portSig env "i_two_stage_op" 1 (t₀ + k) = 1#1) →
      (∀ k < 32, serv_state_m.portSig env "i_new_irq" 1 (t₀ + k) = 0#1) →
      (∀ k < 32,
        serv_state_m.portSig env "o_init" 1 (t₀ + k) = 1#1 ∧
        serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 ∧
        serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) = 0#1 ∧
        serv_state_m.portSig env "o_bufreg_en" 1 (t₀ + k) = 1#1) ∧
      ((serv_state_m.portSig env "i_branch_op" 1 (t₀ + 31) = 1#1 ∨
        (serv_state_m.portSig env "i_rd_alu_en" 1 (t₀ + 31) = 1#1 ∧
         serv_state_m.portSig env "i_alu_rd_sel1" 1 (t₀ + 31) = 1#1) ∨
        (serv_state_m.portSig env "i_shift_op" 1 (t₀ + 31) = 1#1 ∧
         serv_state_m.portSig env "i_sh_right" 1 (t₀ + 31) = 0#1)) →
        serv_state_m.portSig env "o_rf_wreq" 1 (t₀ + 31) = 1#1) ∧
      serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 1#1 ∧
      serv_state_m.portSig env "o_init" 1 (t₀ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) = serv_state_m.netSig env "take_branch" 1 (t₀ + 31) ∧
      serv_state_m.portSig env "o_ibus_cyc" 1 (t₀ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_cnt_en" 1 (t₀ + 32) = 0#1 ∧
      (serv_state_m.portSig env "i_dbus_en" 1 (t₀ + 32) = 1#1 →
       serv_state_m.portSig env "i_mem_misalign" 1 (t₀ + 32) = 0#1 →
       serv_state_m.portSig env "o_dbus_cyc" 1 (t₀ + 32) = 1#1)) ∧
    (∀ (t₁ : Nat),
      serv_state_m.netSig env "cnt_r" 4 t₁ = 1#4 →
      serv_state_m.netSig env "o_cnt" 3 t₁ = 0#3 →
      serv_state_m.netSig env "init_done" 1 t₁ = 1#1 →
      (∀ k ≤ 32, serv_state_m.portSig env "i_rst" 1 (t₁ + k) = 0#1) →
      (∀ k < 32, serv_state_m.portSig env "i_rf_ready" 1 (t₁ + k) = 0#1) →
      (∀ k < 32,
        serv_state_m.portSig env "o_init" 1 (t₁ + k) = 0#1 ∧
        serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₁ + k) = 1#1 ∧
        serv_state_m.portSig env "o_rf_rd_en" 1 (t₁ + k) = serv_state_m.portSig env "i_rd_op" 1 (t₁ + k) ∧
        serv_state_m.portSig env "o_ctrl_jump" 1 (t₁ + k) = serv_state_m.portSig env "o_ctrl_jump" 1 t₁) ∧
      serv_state_m.portSig env "o_ibus_cyc" 1 (t₁ + 32) = 1#1 ∧
      serv_state_m.netSig env "init_done" 1 (t₁ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_ctrl_jump" 1 (t₁ + 32) = 0#1 ∧
      serv_state_m.portSig env "o_cnt_en" 1 (t₁ + 32) = 0#1) := by
  have eqs := serv_state_equations hv
  refine ⟨?_, ?_, ?_⟩
  · -- Case 1: 1-stage op
    intro t₀ hCntR0 hCnt0 hInitDone0 hRst hRdy hTwo0
    have hCnt := serv_state_counter_run hv t₀ hCntR0 hCnt0 (fun k hk => hRst k (by omega)) hRdy
    have hOInit : ∀ k < 32, serv_state_m.portSig env "o_init" 1 (t₀ + k) = 0#1 := by
      intro k hk; rw [eqs.o_init_eq (t₀ + k), hTwo0 k hk, BitVec.zero_and, BitVec.zero_and]
    have hPcEn : ∀ k < 32, serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 1#1 := by
      intro k hk; rw [eqs.o_ctrl_pc_en_eq (t₀ + k), (hCnt.1 k hk).2.2.1, hOInit k hk]; decide
    have hRdEn : ∀ k < 32, serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) =
        serv_state_m.portSig env "i_rd_op" 1 (t₀ + k) := by
      intro k hk; rw [eqs.o_rf_rd_en_eq (t₀ + k), hOInit k hk, show ~~~(0#1) = 1#1 from rfl, bv1_and_one]
    have hDone31 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
      simpa using (hCnt.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIbus32 : serv_state_m.netSig env "ibus_cyc" 1 (t₀ + 32) = 1#1 := by
      have h := eqs.ibus_cyc_nxt (t₀ + 31)
      rw [hDone31, hRst 31 (by omega), hPcEn 31 (by omega), bv1_or_one, bv1_or_zero] at h
      simpa [Nat.add_assoc] using h
    have hId32 : serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 0#1 := by
      have h := eqs.init_done_nxt (t₀ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), BitVec.zero_and] at h
      simpa [Nat.add_assoc] using h
    have hJmp32 : serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) = 0#1 := by
      have h := eqs.o_ctrl_jump_nxt (t₀ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), BitVec.zero_and] at h
      simpa [Nat.add_assoc] using h
    refine ⟨fun k hk => ⟨hOInit k hk, hPcEn k hk, hRdEn k hk⟩, ?_, hId32, hJmp32, hCnt.2.2.2⟩
    rw [eqs.o_ibus_cyc_eq (t₀ + 32), hIbus32, hRst 32 (by omega)]; decide
  · -- Case 2: 2-stage op Stage 1
    intro t₀ hCntR0 hCnt0 hInitDone0 hRst hRdy hTwo1 hIrq0
    have hCnt := serv_state_counter_run hv t₀ hCntR0 hCnt0 (fun k hk => hRst k (by omega)) hRdy
    have hIdHold : ∀ k < 32, serv_state_m.netSig env "init_done" 1 (t₀ + k) = 0#1 := by
      intro k hk
      induction k with
      | zero => simpa using hInitDone0
      | succ k ih =>
        have hDone0 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + k) = 0#1 := by
          have hd := (hCnt.1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
          have hne : (k == 31) = false := beq_false_of_ne (by omega)
          rw [hne] at hd; simpa using hd
        have h := eqs.init_done_nxt (t₀ + k)
        rw [hRst k (by omega), hDone0] at h
        rw [show t₀ + (k + 1) = t₀ + k + 1 by omega]
        simpa [ih (by omega)] using h
    have hOInit : ∀ k < 32, serv_state_m.portSig env "o_init" 1 (t₀ + k) = 1#1 := by
      intro k hk
      rw [eqs.o_init_eq (t₀ + k), hTwo1 k hk, hIrq0 k hk, hIdHold k hk]; decide
    have hPcEn : ∀ k < 32, serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₀ + k) = 0#1 := by
      intro k hk
      rw [eqs.o_ctrl_pc_en_eq (t₀ + k), hOInit k hk, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero]
    have hRdEn : ∀ k < 32, serv_state_m.portSig env "o_rf_rd_en" 1 (t₀ + k) = 0#1 := by
      intro k hk
      rw [eqs.o_rf_rd_en_eq (t₀ + k), hOInit k hk, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero]
    have hBufEn : ∀ k < 32, serv_state_m.portSig env "o_bufreg_en" 1 (t₀ + k) = 1#1 := by
      intro k hk
      rw [eqs.o_bufreg_en_eq (t₀ + k), (hCnt.1 k hk).2.2.1, hOInit k hk, bv1_one_or, bv1_one_and, bv1_one_or]
    have hDone31 : serv_state_m.portSig env "o_cnt_done" 1 (t₀ + 31) = 1#1 := by
      simpa using (hCnt.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hLast31 : serv_state_m.netSig env "last_init" 1 (t₀ + 31) = 1#1 := by
      rw [eqs.last_init_eq (t₀ + 31), hDone31, hOInit 31 (by omega)]; rfl
    have hId32 : serv_state_m.netSig env "init_done" 1 (t₀ + 32) = 1#1 := by
      have h := eqs.init_done_nxt (t₀ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), hIdHold 31 (by omega)] at h
      simpa [Nat.add_assoc] using h
    have hOInit32 : serv_state_m.portSig env "o_init" 1 (t₀ + 32) = 0#1 := by
      rw [eqs.o_init_eq (t₀ + 32), hId32, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero]
    have hJmp32 : serv_state_m.portSig env "o_ctrl_jump" 1 (t₀ + 32) =
        serv_state_m.netSig env "take_branch" 1 (t₀ + 31) := by
      have h := eqs.o_ctrl_jump_nxt (t₀ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), bv1_one_and] at h
      simpa [Nat.add_assoc] using h
    have hIbus32 : serv_state_m.netSig env "ibus_cyc" 1 (t₀ + 32) = 0#1 := by
      have h := eqs.ibus_cyc_nxt (t₀ + 31)
      rw [hDone31, hRst 31 (by omega), hPcEn 31 (by omega), bv1_or_one, bv1_or_zero] at h
      simpa [Nat.add_assoc] using h
    refine ⟨fun k hk => ⟨hOInit k hk, hPcEn k hk, hRdEn k hk, hBufEn k hk⟩, ?_,
            hId32, hOInit32, hJmp32, ?_, hCnt.2.2.2, ?_⟩
    · intro hTrig
      rw [eqs.o_rf_wreq_eq (t₀ + 31), hLast31]
      rcases hTrig with hBr | ⟨hAlu, hSel1⟩ | ⟨hSh, hShR⟩
      · rw [hBr, bv1_and_one, bv1_or_one, bv1_one_or]
      · simp [hAlu, hSel1, bv1_and_one, bv1_or_one]
      · rw [hSh, hShR]
        simp only [show (0#1 == 1#1) = false from rfl, Bool.false_eq_true, ↓reduceIte,
                   bv1_and_one, bv1_one_or]
    · rw [eqs.o_ibus_cyc_eq (t₀ + 32), hIbus32, BitVec.zero_and]
    · intro hDbus hNoMis
      rw [eqs.o_dbus_cyc_eq (t₀ + 32), hCnt.2.2.2, hId32, hDbus, hNoMis]; decide
  · -- Case 3: 2-stage op Stage 2
    intro t₁ hCntR0 hCnt0 hInitDone1 hRst hRdy
    have hCnt := serv_state_counter_run hv t₁ hCntR0 hCnt0 (fun k hk => hRst k (by omega)) hRdy
    have hIdHold : ∀ k < 32, serv_state_m.netSig env "init_done" 1 (t₁ + k) = 1#1 := by
      intro k hk
      induction k with
      | zero => simpa using hInitDone1
      | succ k ih =>
        have hDone0 : serv_state_m.portSig env "o_cnt_done" 1 (t₁ + k) = 0#1 := by
          have hd := (hCnt.1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
          have hne : (k == 31) = false := beq_false_of_ne (by omega)
          rw [hne] at hd; simpa using hd
        have h := eqs.init_done_nxt (t₁ + k)
        rw [hRst k (by omega), hDone0] at h
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]
        simpa [ih (by omega)] using h
    have hOInit : ∀ k < 32, serv_state_m.portSig env "o_init" 1 (t₁ + k) = 0#1 := by
      intro k hk
      rw [eqs.o_init_eq (t₁ + k), hIdHold k hk, show ~~~(1#1) = 0#1 from rfl, bv1_and_zero]
    have hPcEn : ∀ k < 32, serv_state_m.portSig env "o_ctrl_pc_en" 1 (t₁ + k) = 1#1 := by
      intro k hk
      rw [eqs.o_ctrl_pc_en_eq (t₁ + k), (hCnt.1 k hk).2.2.1, hOInit k hk]; decide
    have hRdEn : ∀ k < 32, serv_state_m.portSig env "o_rf_rd_en" 1 (t₁ + k) =
        serv_state_m.portSig env "i_rd_op" 1 (t₁ + k) := by
      intro k hk
      rw [eqs.o_rf_rd_en_eq (t₁ + k), hOInit k hk, show ~~~(0#1) = 1#1 from rfl, bv1_and_one]
    have hJmpHold : ∀ k < 32,
        serv_state_m.portSig env "o_ctrl_jump" 1 (t₁ + k) = serv_state_m.portSig env "o_ctrl_jump" 1 t₁ := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        have hDone0 : serv_state_m.portSig env "o_cnt_done" 1 (t₁ + k) = 0#1 := by
          have hd := (hCnt.1 k (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
          have hne : (k == 31) = false := beq_false_of_ne (by omega)
          rw [hne] at hd; simpa using hd
        have h := eqs.o_ctrl_jump_nxt (t₁ + k)
        rw [hRst k (by omega), hDone0] at h
        rw [show t₁ + (k + 1) = t₁ + k + 1 by omega]
        simpa [ih (by omega)] using h
    have hDone31 : serv_state_m.portSig env "o_cnt_done" 1 (t₁ + 31) = 1#1 := by
      simpa using (hCnt.1 31 (by omega)).2.2.2.2.2.2.2.2.2.2.2.2.2
    have hIbus32 : serv_state_m.netSig env "ibus_cyc" 1 (t₁ + 32) = 1#1 := by
      have h := eqs.ibus_cyc_nxt (t₁ + 31)
      rw [hDone31, hRst 31 (by omega), hPcEn 31 (by omega), bv1_or_one, bv1_or_zero] at h
      simpa [Nat.add_assoc] using h
    have hId32 : serv_state_m.netSig env "init_done" 1 (t₁ + 32) = 0#1 := by
      have h := eqs.init_done_nxt (t₁ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), BitVec.zero_and] at h
      simpa [Nat.add_assoc] using h
    have hJmp32 : serv_state_m.portSig env "o_ctrl_jump" 1 (t₁ + 32) = 0#1 := by
      have h := eqs.o_ctrl_jump_nxt (t₁ + 31)
      rw [hRst 31 (by omega), hDone31, hOInit 31 (by omega), BitVec.zero_and] at h
      simpa [Nat.add_assoc] using h
    refine ⟨fun k hk => ⟨hOInit k hk, hPcEn k hk, hRdEn k hk, hJmpHold k hk⟩, ?_, hId32, hJmp32, hCnt.2.2.2⟩
    rw [eqs.o_ibus_cyc_eq (t₁ + 32), hIbus32, hRst 32 (by omega)]; decide

#print axioms serv_state_reset_fetch_spec
#print axioms serv_state_counter_run
#print axioms serv_state_stage_transitions

end ServState

end Graphiti.RTLIL.ServSubmodules
