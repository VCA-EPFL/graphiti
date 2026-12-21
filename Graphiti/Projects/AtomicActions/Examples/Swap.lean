/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Register
public import Graphiti.Projects.AtomicActions.Design

@[expose] public section

/-!
# Example: swapping two registers

The Bluespec design
```
module mkSwap;
  Reg#(t) r1 <- mkReg(a);
  Reg#(t) r2 <- mkReg(b);
  rule swap; r1 <= r2; r2 <= r1; endrule
endmodule
```
written as a design (`Module.withActions`), from definition to correctness
proof:

1. `swap_orderable`: the rule passes the orderability lint under the
   registers' matrices (each register reads before it writes).
2. `swap_rule`: the rule really swaps, in every order the matrix allows.  This
   needs atomicity: as two separate graph edges, the second read would see the
   value the first edge just wrote.
3. `twoWrites_void`: a rule writing `r2` twice is void (`_write C _write`).
4. `countedRegister_refines`: an implementation of the register that also counts
   writes refines it, relative to every matrix.
5. `swap_refines`: the swap design built from counted registers refines the swap
   design built from registers, by substitution
   (`Module.refines_cm_withActions_product`).
-/

namespace Graphiti

namespace AtomicActions

namespace Swap

variable (T : Type) (a b : T)

/-- The submodules: two registers side by side. -/
def regs : Module String (T × T) := (register T "r1" a).product (register T "r2" b)

/-- `rule swap; r1 <= r2; r2 <= r1; endrule` -/
def swapRule : Action String :=
  [⟨port "r1" "read", port "r2" "write"⟩, ⟨port "r2" "read", port "r1" "write"⟩]

/-- Each register reads before it writes; the two registers are independent. -/
def regsCM : CM String := CM.sum (register T "r1" a).owns CM.readsBeforeWrite CM.readsBeforeWrite

/-- The design. -/
def swap : Module String (T × T) := (regs T a b).withActions (regsCM T a) [swapRule]

/-! ## 1. Orderability -/

theorem swap_orderable : swapRule.Orderable (regsCM T a) := by
  simp [Action.Orderable, swapRule, Action.ports, regsCM, CM.readsBeforeWrite]

/-! ## 2. The rule swaps -/

variable {T a b}

theorem swap_rule {x y x' y' : T} :
    (regs T a b).fire (regsCM T a) swapRule (x, y) (x', y') ↔ x' = y ∧ y' = x := by
  simp [Module.fire, regs, swapRule, Action.events, exists_vals_succ, regsCM, Ev.ref,
    List.filter_cons]
  simp [Module.fireEv, List.perm_pair_iff, Ev.ref, CM.readsBeforeWrite]
  grind

/-- The design has exactly one internal step: the swap. -/
theorem swap_internals : (swap T a b).internals = [(regs T a b).fire (regsCM T a) swapRule] := rfl

/-! ## 3. A void rule -/

/-- `rule bad; r2 <= r1; r2 <= r1; endrule` -/
def twoWrites : Action String :=
  [⟨port "r1" "read", port "r2" "write"⟩, ⟨port "r1" "read", port "r2" "write"⟩]

theorem twoWrites_void {s s'} : ¬ (regs T a b).fire (regsCM T a) twoWrites s s' :=
  Module.fire_void_of_not_orderable (by
    simp [Action.Orderable, twoWrites, Action.ports, regsCM, CM.readsBeforeWrite,
      List.pairwise_cons])

/-! ## 4. An implementation of the register -/

variable (T) in
/-- A register that also counts its writes. -/
def countedRegister (n : String) (init : T) : Module String (T × Nat) :=
  prim1 T (port n "write") (port n "read") (fun s v s' => s' = (v, s.2 + 1))
    (fun s v s' => v = s.1 ∧ s' = s) (· = (init, 0))

instance {n : String} {init : T} : MatchInterface (countedRegister T n init) (register T n init) :=
  prim1_MatchInterface

theorem countedRegister_refines {n : String} {init : T} {cm : CM String} :
    countedRegister T n init ⊑[cm] register T n init := by
  apply Module.refines_cm_of_refines_no_internals _ rfl
  refine ⟨inferInstance, fun i s => i.1 = s, Module.refines_φ_of_evStep ?_ ?_ ?_, ?_⟩
  · intro p v i s i' hφ he
    simp only [countedRegister, prim1_inp] at he
    obtain ⟨rfl, x, rfl, rfl⟩ := he
    exact ⟨x, x, by simp, .done _, rfl⟩
  · intro p v i s i' hφ he
    simp only [countedRegister, prim1_out] at he
    obtain ⟨rfl, x, rfl, rfl, rfl⟩ := he
    exact ⟨s, s, .done _, by simp [hφ], hφ⟩
  · simp [countedRegister]
  · intro i hi
    simp only [countedRegister, prim1_init_state] at hi
    subst hi
    exact ⟨init, rfl, rfl⟩

/-! ## 5. The design built from implementations refines the design -/

theorem swap_refines :
    ((countedRegister T "r1" a).product (countedRegister T "r2" b)).withActions (regsCM T a)
        [swapRule] ⊑[regsCM T a] swap T a b :=
  Module.refines_cm_withActions_product countedRegister_refines countedRegister_refines

end Swap

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Swap.swap_rule
#print axioms Graphiti.AtomicActions.Swap.swap_refines
