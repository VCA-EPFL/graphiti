/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Check
public import Graphiti.Projects.AtomicActions.Primitives.Multi
public import Graphiti.Projects.AtomicActions.Examples.Pipeline

@[expose] public section

/-!
# Tutorial: an accumulator

```
module mkAcc;
  FIFO#(Nat) q <- mkFIFO;   Reg#(Nat) r <- mkReg(0);
  rule take; r <= q.first + r; q.deq; endrule
  method in(x) = q.enq(x);  method get = r;
endmodule
```

The design, what its rule does, its matrix, and an implementation by
substitution.
-/

namespace Graphiti

namespace AtomicActions

namespace Tutorial

open Module Pipeline

/-! ## 1. The parts -/

/-- `out = in0 + in1` -/
abbrev adder : Module String (Option Nat × Option Nat) := joinNode (fun a b c => c = a + b) "j"

/-- The register and the adder. -/
abbrev regAdd : Module String (Nat × Option Nat × Option Nat) := (register Nat "r" 0).product adder

abbrev regAddCM : CM String := CM.sum (register Nat "r" 0).owns CM.readsBeforeWrite CM.top

/-! ## 2. The rule -/

def take : Action String :=
  [⟨port "f2" "deq", port "j" "in0"⟩, ⟨port "r" "read", port "j" "in1"⟩,
    ⟨port "j" "out", port "r" "write"⟩]

/-! ## 3. The design -/

/-- `bigQueue` is a queue with ports `f1.enq` and `f2.deq`. -/
def acc : Design String (List Nat × Nat × Option Nat × Option Nat) where
  body := (bigQueue Nat).product regAdd
  cm := CM.sum (bigQueue Nat).owns CM.outputsFirst regAddCM
  rules := [take]
  ins := [(port "acc" "in", ⟨[], some (port "f1" "enq")⟩)]
  outs := [(port "acc" "get", ⟨[], some (port "r" "read")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-! ## 4. What the rule does -/

theorem take_does {q r s'} :
    acc.body.fire acc.cm take (q, r, (none, none)) s' ↔
      ∃ x q', q = x :: q' ∧ s' = (q', x + r, (none, none)) := by
  obtain ⟨q', r', n⟩ := s'
  simp [fire, acc, take, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

/-! ## 5. The matrix, computed -/

/-- `in` and `get` touch different parts, so both orders are allowed; and
several `in`s may happen in one step. -/
theorem acc_matrix :
    acc.matrix (.out (port "acc" "get")) (.inp (port "acc" "in")) ∧
      acc.matrix (.inp (port "acc" "in")) (.out (port "acc" "get")) ∧
      acc.matrix (.inp (port "acc" "in")) (.inp (port "acc" "in")) := by
  simp [Design.matrix, CM.derived, portCalls, acc, DPort.calls, Action.ports, CM.outputsFirst]

/-! ## 6. Another implementation, by substitution -/

/-- With the queue made of two FIFOs in a row, it is still an accumulator. -/
theorem acc_two_fifos :
    (acc.withBody ((pipe Nat).product regAdd)).toModule ⊑[acc.matrix] acc.toModule :=
  Design.refines (refines_cm_product_spec pipe_refines_queue refines_cm_refl)

end Tutorial

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Tutorial.take_does
#print axioms Graphiti.AtomicActions.Tutorial.acc_matrix
#print axioms Graphiti.AtomicActions.Tutorial.acc_two_fifos
