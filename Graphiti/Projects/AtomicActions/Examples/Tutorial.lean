/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Check
public import Graphiti.Projects.AtomicActions.Traces
public import Graphiti.Projects.AtomicActions.Primitives.Fifo
public import Graphiti.Projects.AtomicActions.Primitives.Register
public import Graphiti.Projects.AtomicActions.Primitives.Multi

@[expose] public section

/-!
# Tutorial: a running total

Send 3, 4, 10; receive 3, 7, 17.  In Bluespec:

```
FIFO#(Nat) i <- mkFIFO;  Reg#(Nat) r <- mkReg(0);  FIFO#(Nat) o <- mkFIFO;
rule step;
  let t = i.first + r;  i.deq;  r <= t;  o.enq(t);
endrule
method in(x) = i.enq(x);   method out = o.deq;
```

The file goes from the parts to a proof that the design meets its spec.  Copy
it to start a design of your own.
-/

namespace Graphiti

namespace AtomicActions

namespace RunningTotal

open Module

/-! ## 1. The parts -/

abbrev adder : Module String (Option Nat × Option Nat) :=
  joinNode (fun x y t => t = x + y) "add"

abbrev State :=
  List Nat × Nat × List Nat × (Option Nat × Option Nat) × (List Nat × List Nat)

def parts : Module String State :=
  (fifo Nat "i").product <|
    (register Nat "r" 0).product <|
      (fifo Nat "o").product <|
        adder.product (fork2Node Nat "c")

abbrev partsCM : CM String :=
  CM.sum (fifo Nat "i").owns CM.outputsFirst <|
    CM.sum (register Nat "r" 0).owns CM.readsBeforeWrite <|
      CM.sum (fifo Nat "o").owns CM.outputsFirst <|
          CM.sum adder.owns CM.top CM.top

/-! ## 2. The rule -/

def step : Action String :=
  [⟨port "i" "deq", port "add" "in0"⟩,
    ⟨port "r" "read", port "add" "in1"⟩,
    ⟨port "add" "out", port "c" "in"⟩,
    ⟨port "c" "out0", port "r" "write"⟩,
    ⟨port "c" "out1", port "o" "enq"⟩]

/-! ## 3. The design -/

def total : Design String State where
  body := parts
  cm := partsCM
  rules := [step]
  ins := [(port "total" "in", ⟨[], some (port "i" "enq")⟩)]
  outs := [(port "total" "out", ⟨[], some (port "o" "deq")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-! ## 4. What the rule does -/

/-- Waiting inputs, register, results; both nodes are empty between steps. -/
abbrev st (i : List Nat) (r : Nat) (o : List Nat) : State :=
  (i, r, o, (none, none), ([], []))

theorem step_does {i r o s'} :
    total.body.fire total.cm step (st i r o) s' ↔
      ∃ x i', i = x :: i' ∧ s' = st i' (x + r) (o ++ [x + r]) := by
  obtain ⟨i', r', o', n₁, n₂⟩ := s'
  simp [fire, total, parts, step, Action.events, exists_vals_succ, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

example : total.body.fire total.cm step
    (st [3, 4, 10] 0 []) (st [4, 10] 3 [3]) := by
  grind [step_does]

/-! ## 5. What the ports do -/

theorem in_does {p v i r o s'} :
    total.toModule.evStep (.inp p v) (st i r o) s' ↔
      p = port "total" "in" ∧
        ∃ x : Nat, v = ⟨_, x⟩ ∧ s' = st (i ++ [x]) r o := by
  obtain ⟨i', r', o', n₁, n₂⟩ := s'
  by_cases hp : p = port "total" "in"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "i" "enq")
      (by simp [total])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total,
      lookup_cons_ite, hp]

theorem out_does {p v i r o s'} :
    total.toModule.evStep (.out p v) (st i r o) s' ↔
      p = port "total" "out" ∧
        ∃ (y : Nat) (o' : _), v = ⟨_, y⟩ ∧ o = y :: o' ∧ s' = st i r o' := by
  obtain ⟨i', r', o', n₁, n₂⟩ := s'
  by_cases hp : p = port "total" "out"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "o" "deq")
      (by simp [total])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total,
      lookup_cons_ite, hp]

theorem total_internals : total.toModule.internals = [total.body.fire total.cm step] := by
  rw [← fireM_single]
  rfl

/-! ## 6. The spec -/

/-- `in` computes the result at once; `out` hands results over in order. -/
def spec : Module String (Nat × List Nat) :=
  primN
    [(port "total" "in", ⟨Nat, fun s x s' =>
        s' = (x + s.1, s.2 ++ [x + s.1])⟩)]
    [(port "total" "out", ⟨Nat, fun s y s' => s = (s'.1, y :: s'.2)⟩)]
    (· = (0, []))

/-! ## 7. The relation -/

/-- Do all the waiting work: the final total, and the results on the way. -/
def finish (r : Nat) : List Nat → Nat × List Nat
  | [] => (r, [])
  | x :: i => ((finish (x + r) i).1, (x + r) :: (finish (x + r) i).2)

theorem finish_append {r i x} : finish r (i ++ [x]) =
    (x + (finish r i).1, (finish r i).2 ++ [x + (finish r i).1]) := by
  induction i generalizing r with
  | nil => rfl
  | cons y i ih => simp [finish, ih]

/-- The spec is where the design will be once its waiting inputs are done. -/
def Rel (d : State) (s : Nat × List Nat) : Prop :=
  ∃ i r o, d = st i r o ∧ s = ((finish r i).1, o ++ (finish r i).2)

/-! ## 8. The proof -/

instance : MatchInterface total.toModule spec := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, total, spec, primN, PortList.toMap,
      portMap, find?_single, -Batteries.AssocList.find?_eq] <;> rfl

theorem total_correct {cm : CM String} : total.toModule ⊑[cm] spec := by
  refine ⟨inferInstance, Rel, refines_cm_of_lockstep ?ports ?rule, ?start⟩
  case ports =>
    rintro (⟨p, v⟩ | ⟨p, v⟩) _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    · obtain ⟨rfl, x, rfl, rfl⟩ := in_does.mp h
      simp [spec, PortList.Fires, Rel]
      grind [finish_append]
    · obtain ⟨rfl, y, o', rfl, rfl, rfl⟩ := out_does.mp h
      simp [spec, PortList.Fires, Rel]
      grind
  case rule =>
    rintro a ha _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    simp only [total_internals, List.mem_singleton] at ha
    subst ha
    obtain ⟨x, i', rfl, rfl⟩ := step_does.mp h
    refine ⟨_, .done _, i', x + r, o ++ [x + r], rfl, ?_⟩
    simp [finish]
  case start =>
    rintro ⟨i, r, o, n₁, n₂⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rfl, [], 0, [], rfl, rfl⟩

/-! ## 9. Use it -/

/-- `spec` has no internal rules: this is Graphiti's own refinement. -/
theorem total_correct_graphiti : total.toModule ⊑ spec :=
  refines_of_refines_cm (cm := CM.top) rfl total_correct

/-- Whatever the design can be seen doing, the spec can do. -/
theorem total_traces : trace_inclusion total.toModule spec :=
  refines_cm_trace_inclusion (cm := CM.top) total_correct

end RunningTotal

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.RunningTotal.step_does
#print axioms Graphiti.AtomicActions.RunningTotal.total_correct
#print axioms Graphiti.AtomicActions.RunningTotal.total_correct_graphiti
#print axioms Graphiti.AtomicActions.RunningTotal.total_traces
