/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Part
public import Graphiti.Projects.AtomicActions.Traces

@[expose] public section

/-!
# Example: a two-stage adder with a running sum

Two inputs, two rules, and a port that only reads.

```
rule add;    m.enq(a.first + b.first);  a.deq;  b.deq;  endrule
rule count;  let t = m.first + s;  m.deq;  s <= t;  o.enq(m.first);  endrule
method a(x) = qa.enq(x);  method b(x) = qb.enq(x);
method out = o.first, o.deq;   method sum = s;
```
-/

namespace Graphiti.AtomicActions.PairSum

open Module

abbrev Word := BitVec 16

abbrev State := List Word × List Word × List Word × Word × List Word ×
  (Option Word × Option Word) × (List Word × List Word) × (Option Word × Option Word) × Unit × Unit

def parts : Part String State :=
  .queue Word "qa" ∥ .queue Word "qb" ∥ .queue Word "m" ∥ .reg Word "s" 0 ∥ .queue Word "o" ∥
    .join (fun x y t => t = x + y) "add" ∥ .fork Word "f" ∥ .join (fun x y t => t = x + y) "acc" ∥
    .tick "t" ∥ .tick "u"

def add : Action String :=
  [⟨port "qa" "first", port "add" "in0"⟩, ⟨port "qb" "first", port "add" "in1"⟩,
    ⟨port "add" "out", port "m" "enq"⟩,
    ⟨port "t" "out", port "qa" "deq"⟩, ⟨port "u" "out", port "qb" "deq"⟩]

def count : Action String :=
  [⟨port "m" "first", port "f" "in"⟩, ⟨port "f" "out0", port "acc" "in0"⟩,
    ⟨port "s" "read", port "acc" "in1"⟩, ⟨port "acc" "out", port "s" "write"⟩,
    ⟨port "f" "out1", port "o" "enq"⟩, ⟨port "t" "out", port "m" "deq"⟩]

def design : Design String State where
  body := parts.mod
  cm := parts.cm
  rules := [add, count]
  ins := [(port "pair" "a", ⟨[], some (port "qa" "enq")⟩),
    (port "pair" "b", ⟨[], some (port "qb" "enq")⟩)]
  outs := [(port "pair" "out", ⟨[⟨port "t" "out", port "o" "deq"⟩], some (port "o" "first")⟩),
    (port "pair" "sum", ⟨[], some (port "s" "read")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-! ## What rules and ports do, when the nodes are empty -/

abbrev st (a b m : List Word) (s : Word) (o : List Word) : State :=
  (a, b, m, s, o, (none, none), ([], []), (none, none), (), ())

section

variable {a b m o : List Word} {s : Word} {v : Σ T : Type, T} {s' : State}

theorem add_does : design.body.fire design.cm add (st a b m s o) s' ↔
    ∃ x a' y b', a = x :: a' ∧ b = y :: b' ∧ s' = st a' b' (m ++ [x + y]) s o := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  simp [fire, design, parts, add, Action.events, exists_vals_succ, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

theorem count_does : design.body.fire design.cm count (st a b m s o) s' ↔
    ∃ x m', m = x :: m' ∧ s' = st a b m' (x + s) (o ++ [x]) := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  simp [fire, design, parts, count, Action.events, exists_vals_succ, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

theorem a_does : design.toModule.evStep (.inp (port "pair" "a") v) (st a b m s o) s' ↔
    ∃ x : Word, v = ⟨_, x⟩ ∧ s' = st (a ++ [x]) b m s o := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "qa" "enq") (by simp [design])]
  simp [design, parts, evStep_product, Ev.ref]
  grind

theorem b_does : design.toModule.evStep (.inp (port "pair" "b") v) (st a b m s o) s' ↔
    ∃ x : Word, v = ⟨_, x⟩ ∧ s' = st a (b ++ [x]) m s o := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "qb" "enq") (by simp [design, lookup_cons_ite])]
  simp [design, parts, evStep_product, Ev.ref]
  grind

theorem out_does : design.toModule.evStep (.out (port "pair" "out") v) (st a b m s o) s' ↔
    ∃ (y : Word) (o' : _), v = ⟨_, y⟩ ∧ o = y :: o' ∧ s' = st a b m s o' := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  rw [Design.toModule, evStep_withPorts_out (q := port "o" "first")
    (a := [⟨port "t" "out", port "o" "deq"⟩]) (by simp [design])]
  simp [design, parts, Action.events, exists_vals_succ, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref]
  grind

theorem sum_does : design.toModule.evStep (.out (port "pair" "sum") v) (st a b m s o) s' ↔
    v = ⟨_, s⟩ ∧ s' = st a b m s o := by
  obtain ⟨a', b', m', r', o', n₁, n₂, n₃, -, -⟩ := s'
  rw [Design.toModule, evStep_withPorts_leftover_out (q := port "s" "read") (by simp [design, lookup_cons_ite])]
  simp [design, parts, evStep_product, Ev.ref]
  grind

end

theorem design_internals : design.toModule.internals =
    [design.body.fire design.cm add, design.body.fire design.cm count] := by
  rw [← fireM_single, ← fireM_single]
  rfl

end Graphiti.AtomicActions.PairSum
