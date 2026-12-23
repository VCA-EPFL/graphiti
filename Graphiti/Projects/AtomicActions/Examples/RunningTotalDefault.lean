/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Part
public import Graphiti.Projects.AtomicActions.PerMethod
public import Graphiti.Projects.AtomicActions.Traces

@[expose] public section

/-!
# Example: the running total, with the default matrix

The design of `Tutorial.lean`, from parts that carry their matrix.  Nothing
here names a matrix.  The queues have a read `first` and an action `deq`:

```
rule step;  let t = i.first + r;  i.deq;  r <= t;  o.enq(t);  endrule
method in(x) = i.enq(x);   method first = o.first;   method deq = o.deq;
```

The proof is one case per method (`refines_per_method`).
-/

namespace Graphiti

namespace AtomicActions

namespace RunningTotalDefault

open Module

abbrev State :=
  List Nat × Nat × List Nat × (Option Nat × Option Nat) × (List Nat × List Nat) × Unit

def parts : Part String State :=
  .queue Nat "i" ∥ .reg Nat "r" 0 ∥ .queue Nat "o" ∥
    .join (fun x y t => t = x + y) "add" ∥ .fork Nat "c" ∥ .tick "t"

def step : Action String :=
  [⟨port "i" "first", port "add" "in0"⟩,
    ⟨port "r" "read", port "add" "in1"⟩,
    ⟨port "add" "out", port "c" "in"⟩,
    ⟨port "c" "out0", port "r" "write"⟩,
    ⟨port "c" "out1", port "o" "enq"⟩,
    ⟨port "t" "out", port "i" "deq"⟩]

def total : Design String State where
  body := parts.mod
  cm := parts.cm
  rules := [step]
  ins := [(port "total" "in", ⟨[], some (port "i" "enq")⟩),
    (port "total" "deq", ⟨[], some (port "o" "deq")⟩)]
  outs := [(port "total" "first", ⟨[], some (port "o" "first")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-! ## What the rule and the ports do -/

abbrev st (i : List Nat) (r : Nat) (o : List Nat) : State :=
  (i, r, o, (none, none), ([], []), ())

theorem step_does {i r o s'} :
    total.body.fire total.cm step (st i r o) s' ↔
      ∃ x i', i = x :: i' ∧ s' = st i' (x + r) (o ++ [x + r]) := by
  obtain ⟨i', r', o', n₁, n₂, -⟩ := s'
  simp [fire, total, parts, step, Action.events, exists_vals_succ, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

theorem in_does {p v i r o s'} :
    total.toModule.evStep (.inp p v) (st i r o) s' ↔
      (p = port "total" "in" ∧ ∃ x : Nat, v = ⟨_, x⟩ ∧ s' = st (i ++ [x]) r o) ∨
      (p = port "total" "deq" ∧ v = ⟨Unit, ()⟩ ∧ ∃ y o', o = y :: o' ∧ s' = st i r o') := by
  obtain ⟨i', r', o', n₁, n₂, -⟩ := s'
  by_cases hp : p = port "total" "in"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "i" "enq") (by simp [total])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  by_cases hq : p = port "total" "deq"
  · subst hq
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "o" "deq")
      (by simp [total, lookup_cons_ite])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total, lookup_cons_ite, hp, hq]

theorem first_does {p v i r o s'} :
    total.toModule.evStep (.out p v) (st i r o) s' ↔
      p = port "total" "first" ∧ s' = st i r o ∧ ∃ (y : Nat) (o' : _), v = ⟨_, y⟩ ∧ o = y :: o' := by
  obtain ⟨i', r', o', n₁, n₂, -⟩ := s'
  by_cases hp : p = port "total" "first"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "o" "first") (by simp [total])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total, lookup_cons_ite, hp]

theorem total_internals : total.toModule.internals = [total.body.fire total.cm step] := by
  rw [← fireM_single]
  rfl

/-! ## The spec and the proof -/

/-- `in` computes the result at once. -/
def spec : Module String (Nat × List Nat) :=
  primN
    [(port "total" "in", ⟨Nat, fun s x s' => s' = (x + s.1, s.2 ++ [x + s.1])⟩),
      (port "total" "deq", ⟨Unit, fun s _ s' => ∃ y, s = (s'.1, y :: s'.2)⟩)]
    [(port "total" "first", ⟨Nat, fun s y s' => s' = s ∧ ∃ o, s.2 = y :: o⟩)]
    (· = (0, []))

/-- The final total, and the results on the way. -/
def finish (r : Nat) : List Nat → Nat × List Nat
  | [] => (r, [])
  | x :: i => ((finish (x + r) i).1, (x + r) :: (finish (x + r) i).2)

theorem finish_append {r i x} : finish r (i ++ [x]) =
    (x + (finish r i).1, (finish r i).2 ++ [x + (finish r i).1]) := by
  induction i generalizing r with
  | nil => rfl
  | cons y i ih => simp [finish, ih]

def Rel (d : State) (s : Nat × List Nat) : Prop :=
  ∃ i r o, d = st i r o ∧ s = ((finish r i).1, o ++ (finish r i).2)

instance : MatchInterface total.toModule spec := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, total, spec, primN, PortList.toMap,
      portMap, find?_single, -Batteries.AssocList.find?_eq] <;> rfl

theorem total_per_method : refines_per_method total.toModule spec := by
  refine ⟨inferInstance, Rel, ⟨?read, ?act, ?rule⟩, ?start⟩
  case read =>
    rintro p v _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    obtain ⟨rfl, rfl, y, o', rfl, rfl⟩ := first_does.mp h
    simp [spec, PortList.Fires]
  case act =>
    rintro p v _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    rcases in_does.mp h with ⟨rfl, x, rfl, rfl⟩ | ⟨rfl, rfl, y, o', rfl, rfl⟩
    · refine ⟨_, _, by simp [spec, PortList.Fires]; rfl, .done _, i ++ [x], r, o, rfl, ?_⟩
      simp [finish_append]
    · refine ⟨((finish r i).1, o' ++ (finish r i).2), _, ?_, .done _, i, r, o', rfl, rfl⟩
      simp [spec, PortList.Fires]
  case rule =>
    rintro a ha _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    simp only [total_internals, List.mem_singleton] at ha
    subst ha
    obtain ⟨x, i', rfl, rfl⟩ := step_does.mp h
    refine ⟨_, .done _, i', x + r, o ++ [x + r], rfl, ?_⟩
    simp [finish]
  case start =>
    rintro ⟨i, r, o, n₁, n₂, -⟩ ⟨rfl, rfl, rfl, rfl, rfl, -⟩
    exact ⟨_, rfl, [], 0, [], rfl, rfl⟩

/-- Any reads and at most one action at a time, the design is its spec. -/
theorem total_correct : total.toModule ⊑[CM.readsBeforeWrite] spec :=
  refines_cm_of_per_method total_per_method

theorem total_correct_graphiti : total.toModule ⊑ spec :=
  refines_of_per_method total_per_method

end RunningTotalDefault

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.RunningTotalDefault.step_does
#print axioms Graphiti.AtomicActions.RunningTotalDefault.total_correct
#print axioms Graphiti.AtomicActions.RunningTotalDefault.total_correct_graphiti
