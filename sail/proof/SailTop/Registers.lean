/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Decode

/-!
# The registers `x0` to `x31`
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-- Write `x i`. -/
def setX (r : RegFile) (i : Nat) (v : Word) : RegFile := match i with
  | 0 => r
  | 1 => Function.update r .x1 v
  | 2 => Function.update r .x2 v
  | 3 => Function.update r .x3 v
  | 4 => Function.update r .x4 v
  | 5 => Function.update r .x5 v
  | 6 => Function.update r .x6 v
  | 7 => Function.update r .x7 v
  | 8 => Function.update r .x8 v
  | 9 => Function.update r .x9 v
  | 10 => Function.update r .x10 v
  | 11 => Function.update r .x11 v
  | 12 => Function.update r .x12 v
  | 13 => Function.update r .x13 v
  | 14 => Function.update r .x14 v
  | 15 => Function.update r .x15 v
  | 16 => Function.update r .x16 v
  | 17 => Function.update r .x17 v
  | 18 => Function.update r .x18 v
  | 19 => Function.update r .x19 v
  | 20 => Function.update r .x20 v
  | 21 => Function.update r .x21 v
  | 22 => Function.update r .x22 v
  | 23 => Function.update r .x23 v
  | 24 => Function.update r .x24 v
  | 25 => Function.update r .x25 v
  | 26 => Function.update r .x26 v
  | 27 => Function.update r .x27 v
  | 28 => Function.update r .x28 v
  | 29 => Function.update r .x29 v
  | 30 => Function.update r .x30 v
  | _ => Function.update r .x31 v

theorem run_rX {i : BitVec 5} : run prog (rX_bits (.Regidx i)) r = .done (getX r i.toNat) r := by
  have h : ∀ n < 32, run prog (rX (.Regno n)) r = .done (getX r n) r := by
    intro n hn
    interval_cases n <;> rfl
  exact h _ i.isLt

theorem run_wX {i : BitVec 5} {v} : run prog (wX_bits (.Regidx i) v) r = .done () (setX r i.toNat v) := by
  have h : ∀ n < 32, run prog (wX (.Regno n) v) r = .done () (setX r n v) := by
    intro n hn
    interval_cases n <;> rfl
  exact h _ i.isLt

set_option maxHeartbeats 1000000 in
theorem getX_setX {i j : BitVec 5} {v} : getX (setX r i.toNat v) j.toNat = if i ≠ 0 ∧ i = j then v else getX r j.toNat := by
  have h : ∀ m < 32, ∀ n < 32, getX (setX r m v) n = if m ≠ 0 ∧ m = n then v else getX r n := by
    intro m hm n hn
    interval_cases m <;> interval_cases n <;> rfl
  simpa [BitVec.toNat_eq] using h _ i.isLt _ j.isLt

theorem setX_other {i : BitVec 5} {v} : setX r i.toNat v .PC = r .PC ∧ setX r i.toNat v .nextPC = r .nextPC ∧ (Calm small r → Calm small (setX r i.toNat v)) := by
  have h : ∀ n < 32, setX r n v .PC = r .PC ∧ setX r n v .nextPC = r .nextPC ∧ (Calm small r → Calm small (setX r n v)) := by
    intro n hn
    refine ⟨?_, ?_, fun c => ?_⟩ <;> interval_cases n <;> first | rfl | exact c | exact c.update (by simp [Free])
  exact h _ i.isLt

/-- The registers of our machine are in the model. -/
def Regs (regs : Fin 32 → Word) (r : RegFile) : Prop := ∀ i : BitVec 5, getX r i.toNat = readReg regs i

theorem Regs.write {regs} (h : Regs regs r) {rd v} : Regs (writeReg regs rd v) (setX r rd.toNat v) := by
  intro i
  rw [getX_setX, h i]
  by_cases h₁ : i = rd <;> by_cases h₂ : rd = 0 <;> grind [readReg_writeReg_eq, readReg_writeReg_ne, writeReg_zero, readReg_zero]

end Graphiti.AtomicActions.Rv32.SailTop
