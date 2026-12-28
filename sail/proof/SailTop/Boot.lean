/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Instruction

/-!
# The start of the model

The kernel of Lean runs `boot`: the start values and the reset are those of the model itself.  `x1` to `x31` can be anything.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open LeanRV32I LeanRV32I.Functions
open Lean Elab Tactic Meta

/-- Both sides are equal by computation.  Only the kernel computes. -/
elab "by_computation" : tactic => do
  let g ← getMainGoal
  let some (_, a, _) := (← g.getType).eq? | throwError "not an equation"
  g.assign (← mkEqRefl a)

instance : ∀ x : Register, Inhabited (RegisterType x) := by
  intro x
  cases x <;> exact inferInstanceAs (Inhabited _)

/-- Before the start: `x1` to `x31`, and any value for the others. -/
def before (regs : Fin 32 → Word) : RegFile
  | .x1 => regs 1 | .x2 => regs 2 | .x3 => regs 3 | .x4 => regs 4 | .x5 => regs 5 | .x6 => regs 6 | .x7 => regs 7 | .x8 => regs 8
  | .x9 => regs 9 | .x10 => regs 10 | .x11 => regs 11 | .x12 => regs 12 | .x13 => regs 13 | .x14 => regs 14 | .x15 => regs 15 | .x16 => regs 16
  | .x17 => regs 17 | .x18 => regs 18 | .x19 => regs 19 | .x20 => regs 20 | .x21 => regs 21 | .x22 => regs 22 | .x23 => regs 23 | .x24 => regs 24
  | .x25 => regs 25 | .x26 => regs 26 | .x27 => regs 27 | .x28 => regs 28 | .x29 => regs 29 | .x30 => regs 30 | .x31 => regs 31
  | _ => default

/-- All that `Good` speaks about. -/
def view (r : RegFile) := ((r .cur_privilege, r .hart_state, _get_Mstatus_MIE (r .mstatus), _get_Mstatus_MPRV (r .mstatus)), r .htif_tohost_base,
  r .pma_regions, r .elp, (r .PC : Word), List.ofFn fun i : Fin 32 => getX r i)

set_option maxRecDepth 100000 in
theorem view_boot (small : Bool) (regs : Fin 32 → Word) : (afterwards (boot small) (before regs)).map view =
    some ((.Machine, .HART_ACTIVE (), 0#1, 0#1), none, memoryMap small [ram, devices], 0#1, 0, List.ofFn fun i : Fin 32 => if i = 0 then 0 else regs i) := by
  cases small <;> by_computation

/-- **The start of the model**, for all values of the registers. -/
theorem boots (small : Bool) {regs : Fin 32 → Word} (h : regs 0 = 0) : ∃ r₀ r, afterwards (boot small) r₀ = some r ∧ Good small ⟨0, regs⟩ r := by
  obtain ⟨r, hr, hv⟩ := Option.map_eq_some_iff.mp (view_boot small regs)
  simp only [view, Prod.mk.injEq] at hv
  obtain ⟨⟨h₁, h₂, h₃, h₄⟩, h₅, h₆, h₇, h₈, h₉⟩ := hv
  refine ⟨_, r, hr, ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩, h₈, by simp, fun i => ?_⟩
  have := congrArg (·[i.toNat]?) h₉
  simp only [List.getElem?_ofFn, i.isLt, dite_true, Option.some.injEq] at this
  simp only [RTLIL.GeneralizedRV32ISpec.readReg, this]
  clear * -
  simp [Fin.ext_iff, BitVec.toNat_eq]

end Graphiti.AtomicActions.Rv32.SailTop
