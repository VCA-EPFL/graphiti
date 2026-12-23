/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine

/-!
# Steady handshakes

`Lowers` allows a circuit to take back an offer that was not taken.  Some
neighbours need more, for example the latency-insensitive circuits of the branch
`latencyInsensitive` (`dvr_stable`).  On each channel:

- `Holds`: `valid` without `ready` stays, with the same data;
- `Waits`: `ready` without `valid` stays.

The sender owes the first, the receiver the second.  `Steady` is what a circuit
owes: the first on its outputs, the second on its inputs, whatever its neighbours
do.  It is separate from `Lowers` because a port that shows a register which may
change does not hold its data.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

variable {V R : Type}

/-- An offer stays, with its data, until it is taken. -/
def Chan.Holds (c : Chan V) (v : Nat → V) : Prop :=
  ∀ t, c.valid (v t) = 1#1 → c.ready (v t) = 0#1 →
    c.valid (v (t + 1)) = 1#1 ∧ c.data (v (t + 1)) = c.data (v t)

/-- A receiver that is ready stays ready until something comes. -/
def Chan.Waits (c : Chan V) (v : Nat → V) : Prop :=
  ∀ t, c.ready (v t) = 1#1 → c.valid (v t) = 0#1 → c.ready (v (t + 1)) = 1#1

/-- The circuit does its part of a steady handshake on all channels of `i`.  For
some channels only, use `{ i with outs := ... }`. -/
def Steady (rtl : YosysModule) (i : Pinout V) : Prop :=
  ∀ env, rtl.valid env → (∀ c ∈ i.outs, c.Holds (i.view rtl env)) ∧
    ∀ c ∈ i.ins, c.Waits (i.view rtl env)

/-- It is enough to look at two cycles of the machine, from any registers. -/
theorem Machine.steady {mach : Machine V R} {i : Pinout V} {rtl : YosysModule}
    (hcomp : Computes rtl i mach)
    (h : ∀ r v v', mach.wires r v → mach.wires (mach.next r v) v' →
      (∀ c ∈ i.outs, c.valid v = 1#1 → c.ready v = 0#1 → c.valid v' = 1#1 ∧ c.data v' = c.data v) ∧
      ∀ c ∈ i.ins, c.ready v = 1#1 → c.valid v = 0#1 → c.ready v' = 1#1) :
    Steady rtl i := by
  intro env hv
  obtain ⟨r, -, hrun⟩ := hcomp env hv
  have h := fun t => h _ _ _ (hrun t).1 ((hrun t).2 ▸ (hrun (t + 1)).1)
  exact ⟨fun c hc t => (h t).1 c hc, fun c hc t => (h t).2 c hc⟩

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Machine.steady
