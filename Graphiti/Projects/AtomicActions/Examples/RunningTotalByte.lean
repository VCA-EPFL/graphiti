/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Part
public import Graphiti.Projects.AtomicActions.Traces

@[expose] public section

/-!
# Example: the running total on 8 bits

The design that `RunningTotalRTL.lean` lowers to a netlist.  It is the one of
`RunningTotalDefault.lean`, with `first` and `deq` called by one port, `out`.
-/

namespace Graphiti

namespace AtomicActions

namespace RunningTotalRTL

open Module

abbrev Byte := BitVec 8

abbrev State :=
  List Byte × Byte × List Byte × (Option Byte × Option Byte) × (List Byte × List Byte) × Unit

def parts : Part String State :=
  .queue Byte "i" ∥ .reg Byte "r" 0 ∥ .queue Byte "o" ∥
    .join (fun x y t => t = x + y) "add" ∥ .fork Byte "c" ∥ .tick "t"

/-- `rule step;  let t = i.first + r;  i.deq;  r <= t;  o.enq(t);  endrule` -/
def step : Action String :=
  [⟨port "i" "first", port "add" "in0"⟩,
    ⟨port "r" "read", port "add" "in1"⟩,
    ⟨port "add" "out", port "c" "in"⟩,
    ⟨port "c" "out0", port "r" "write"⟩,
    ⟨port "c" "out1", port "o" "enq"⟩,
    ⟨port "t" "out", port "i" "deq"⟩]

/-- `out` calls `o.first` and `o.deq` at once, so it is one ready/valid channel. -/
def total : Design String State where
  body := parts.mod
  cm := parts.cm
  rules := [step]
  ins := [(port "total" "in", ⟨[], some (port "i" "enq")⟩)]
  outs := [(port "total" "out", ⟨[⟨port "t" "out", port "o" "deq"⟩], some (port "o" "first")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

abbrev st (i : List Byte) (r : Byte) (o : List Byte) : State :=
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
      p = port "total" "in" ∧ ∃ x : Byte, v = ⟨_, x⟩ ∧ s' = st (i ++ [x]) r o := by
  obtain ⟨i', r', o', n₁, n₂, -⟩ := s'
  by_cases hp : p = port "total" "in"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "i" "enq") (by simp [total])]
    simp [total, parts, evStep_product, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total, lookup_cons_ite, hp]

theorem out_does {p v i r o s'} :
    total.toModule.evStep (.out p v) (st i r o) s' ↔
      p = port "total" "out" ∧ ∃ (y : Byte) (o' : _), v = ⟨_, y⟩ ∧ o = y :: o' ∧ s' = st i r o' := by
  obtain ⟨i', r', o', n₁, n₂, -⟩ := s'
  by_cases hp : p = port "total" "out"
  · subst hp
    rw [Design.toModule, evStep_withPorts_out (q := port "o" "first")
      (a := [⟨port "t" "out", port "o" "deq"⟩]) (by simp [total])]
    simp [total, parts, Action.events, exists_vals_succ, Ev.ref]
    simp [fireEv, List.perm_pair_iff, Ev.ref]
    grind
  · simp [Design.toModule, evStep_withPorts, Expands, total, lookup_cons_ite, hp]

theorem total_internals : total.toModule.internals = [total.body.fire total.cm step] := by
  rw [← fireM_single]
  rfl

/-- `in` computes the result at once; `out` hands results over in order. -/
def spec : Module String (Byte × List Byte) :=
  primN
    [(port "total" "in", ⟨Byte, fun s x s' => s' = (x + s.1, s.2 ++ [x + s.1])⟩)]
    [(port "total" "out", ⟨Byte, fun s y s' => s = (s'.1, y :: s'.2)⟩)]
    (· = (0, []))

/-- The final total, and the results on the way. -/
def finish (r : Byte) : List Byte → Byte × List Byte
  | [] => (r, [])
  | x :: i => ((finish (x + r) i).1, (x + r) :: (finish (x + r) i).2)

theorem finish_append {r i x} : finish r (i ++ [x]) =
    (x + (finish r i).1, (finish r i).2 ++ [x + (finish r i).1]) := by
  induction i generalizing r with
  | nil => rfl
  | cons y i ih => simp [finish, ih]

def Rel (d : State) (s : Byte × List Byte) : Prop :=
  ∃ i r o, d = st i r o ∧ s = ((finish r i).1, o ++ (finish r i).2)

instance : MatchInterface total.toModule spec := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, total, spec, primN, PortList.toMap,
      portMap, find?_single, -Batteries.AssocList.find?_eq] <;> rfl

theorem total_correct_cm : total.toModule ⊑[CM.top] spec := by
  refine ⟨inferInstance, Rel, refines_cm_of_lockstep ?ports ?rule, ?start⟩
  case ports =>
    rintro (⟨p, v⟩ | ⟨p, v⟩) _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    · obtain ⟨rfl, x, rfl, rfl⟩ := in_does.mp h
      refine ⟨_, by simp [spec, PortList.Fires]; rfl, i ++ [x], r, o, rfl, ?_⟩
      simp [finish_append]
    · obtain ⟨rfl, y, o', rfl, rfl, rfl⟩ := out_does.mp h
      refine ⟨((finish r i).1, o' ++ (finish r i).2), ?_, i, r, o', rfl, rfl⟩
      simp [spec, PortList.Fires]
  case rule =>
    rintro a ha _ _ d' ⟨i, r, o, rfl, rfl⟩ h
    simp only [total_internals, List.mem_singleton] at ha
    subst ha
    obtain ⟨x, i', rfl, rfl⟩ := step_does.mp h
    exact ⟨_, .done _, i', x + r, o ++ [x + r], rfl, by simp [finish]⟩
  case start =>
    rintro ⟨i, r, o, n₁, n₂, -⟩ ⟨rfl, rfl, rfl, rfl, rfl, -⟩
    exact ⟨_, rfl, [], 0, [], rfl, rfl⟩

theorem total_correct : total.toModule ⊑ spec := refines_of_refines_cm rfl total_correct_cm

end RunningTotalRTL

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.RunningTotalRTL.total_correct
