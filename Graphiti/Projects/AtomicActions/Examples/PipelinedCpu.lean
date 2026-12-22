/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Examples.Cpu
public import Graphiti.Projects.AtomicActions.Movers
public import Graphiti.Projects.AtomicActions.Traces

@[expose] public section

/-!
# Example: a pipelined processor

The processor of `Cpu.lean` does an instruction in one atomic rule.  Here it
takes three, and several instructions are in flight:

```
rule issue;  let i = f.first; f.deq; let v = x.rd(i.src);
             s.mark(i); d.enq(i, v);                        endrule
rule exec;   e.enq(compute(d.first)); d.deq;                endrule
rule commit; x.wr(e.first); o.enq(e.first); s.clear; e.deq; endrule
```

The scoreboard `s` holds the destinations in flight; `mark` blocks an
instruction that reads one of them.

Three machines with the same interface, `cpu.in` and `cpu.out`:
- `isa`: `cpu.in` runs the instruction at once.  No internal rule.
- `cpu` (`Cpu.lean`): one internal rule per instruction.
- `pipelined`: three.

Results:
1. `pipelined_refines`, `cpu_refines_isa`, hence `pipelined_refines_isa`:
   relative to every matrix.  The spec follows in lockstep, no mover is needed.
   `isa` has no internal rule, so this also holds for Graphiti's own `⊑`
   (`pipelined_refines_isa_graphiti`), hence for traces.
2. `isa_refines_pipelined`, relative to `CM.outputsFirst`.  Here `isa` does at
   the port what the spec does in rules, so movers are needed: three rules, two
   ports, 48 pairs of calls.  All are automatic (`peel`) but the pairs that meet
   on a queue, which are one fact: `fifo_deq_moves_enq`.
3. `isa_not_refines_pipelined`: with `cpu.in` before `cpu.out` in one step it
   fails.  The matrix tells the latency of the pipeline.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Cpu

open Module

variable {R V : Type} [DecidableEq R]

/-! ## The design -/

variable (R V) in
/-- An issued instruction, with its operands. -/
abbrev Tok := Instr R V × (V × V)

omit [DecidableEq R] in
/-- The write of an issued instruction. -/
def compute (t : Tok R V) : R × V := (t.1.dst, t.1.op t.2.1 t.2.2)

variable (R V) in
/-- The destinations in flight, oldest first. -/
def sboard (n : String) : Module String (List R) :=
  primN
    [(port n "mark", ⟨Tok R V, fun s t s' =>
        (∀ r ∈ s, r ≠ t.1.src.1 ∧ r ≠ t.1.src.2) ∧ s' = s ++ [t.1.dst]⟩),
      (port n "clear", ⟨R × V, fun s x s' => s = x.1 :: s'⟩)]
    [] (· = [])

section Datasheets

variable {n : String} {p : InternalPort String} {v : Σ T : Type, T}

omit [DecidableEq R] in
@[simp] theorem sboard_inp {s s'} : (sboard R V n).evStep (.inp p v) s s' ↔
    (p = port n "mark" ∧ ∃ t : Tok R V, v = ⟨_, t⟩ ∧
      (∀ r ∈ s, r ≠ t.1.src.1 ∧ r ≠ t.1.src.2) ∧ s' = s ++ [t.1.dst]) ∨
    (p = port n "clear" ∧ ∃ x : R × V, v = ⟨_, x⟩ ∧ s = x.1 :: s') := by
  simp only [sboard, primN_inp, PortList.Fires]
  split <;> simp_all

omit [DecidableEq R] in
@[simp] theorem sboard_owns_inp :
    (sboard R V n).owns (.inp p) = decide (p = port n "mark" ∨ p = port n "clear") := by
  simp [sboard]

omit [DecidableEq R] in
@[simp] theorem sboard_owns_out : (sboard R V n).owns (.out p) = false := by
  simp [sboard]

end Datasheets

variable (R V) in
/-- Queues, scoreboard and log, then the nodes. -/
abbrev PipeRest := List (Instr R V) × List (Tok R V) × List (R × V) × List R × List (R × V) ×
  (Option (Instr R V) × Option (Ops R V)) × (List (Tok R V) × List (Tok R V)) × Option (Tok R V) ×
  (List (R × V) × List (R × V)) × (List (R × V) × List (R × V))

variable (R V) in
/-- Pair an instruction with its operands. -/
abbrev decode : Module String (Option (Instr R V) × Option (Ops R V)) :=
  joinNode (fun i o (t : Tok R V) => o.1 = i.src ∧ t = (i, o.2)) "dec"

variable (R V) in
abbrev pipeRest : Module String (PipeRest R V) :=
  (fifo (Instr R V) "f").product <| (fifo (Tok R V) "d").product <| (fifo (R × V) "e").product <|
  (sboard R V "s").product <| (fifo (R × V) "o").product <| (decode R V).product <|
  (fork2Node (Tok R V) "c").product <| (funNode (compute (R := R) (V := V)) "g").product <|
  (fork2Node (R × V) "w1").product (fork2Node (R × V) "w2")

variable (R V) in
abbrev pipeRestCM : CM String :=
  CM.sum (fifo (Instr R V) "f").owns CM.outputsFirst <|
  CM.sum (fifo (Tok R V) "d").owns CM.outputsFirst <|
  CM.sum (fifo (R × V) "e").owns CM.outputsFirst <|
  CM.sum (sboard R V "s").owns CM.top <|
  CM.sum (fifo (R × V) "o").owns CM.outputsFirst <|
  CM.sum (decode R V).owns CM.top <|
  CM.sum (fork2Node (Tok R V) "c").owns CM.top <|
  CM.sum (funNode (compute (R := R) (V := V)) "g").owns CM.top <|
  CM.sum (fork2Node (R × V) "w1").owns CM.top CM.top

/-- One step per component: instance search gives up on this many. -/
instance : DecidableRel (pipeRestCM R V) := by
  repeat' first | refine CM.decidableSum ?_ ?_ | infer_instance

def issue : Action String :=
  [⟨port "f" "deq", port "dec" "in0"⟩, ⟨port "x" "rd", port "dec" "in1"⟩,
    ⟨port "dec" "out", port "c" "in"⟩, ⟨port "c" "out0", port "d" "enq"⟩,
    ⟨port "c" "out1", port "s" "mark"⟩]

def exec : Action String := [⟨port "d" "deq", port "g" "in"⟩, ⟨port "g" "out", port "e" "enq"⟩]

def commitRule : Action String :=
  [⟨port "e" "deq", port "w1" "in"⟩, ⟨port "w1" "out0", port "x" "wr"⟩,
    ⟨port "w1" "out1", port "w2" "in"⟩, ⟨port "w2" "out0", port "o" "enq"⟩,
    ⟨port "w2" "out1", port "s" "clear"⟩]

def cpuIns : Ports String := [(port "cpu" "in", ⟨[], some (port "f" "enq")⟩)]
def cpuOuts : Ports String := [(port "cpu" "out", ⟨[], some (port "o" "deq")⟩)]

/-- The pipelined processor. -/
def pipelined (init : R → V) : Design String ((R → V) × PipeRest R V) where
  body := (regfile "x" init).product (pipeRest R V)
  cm := CM.sum (regfile "x" init).owns CM.readsBeforeWrite (pipeRestCM R V)
  rules := [issue, exec, commitRule]
  ins := cpuIns
  outs := cpuOuts
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

variable {init : R → V}

/-- A state with empty nodes: registers, instructions, issued, executed,
scoreboard, log. -/
abbrev pst (rf : R → V) (q : List (Instr R V)) (d : List (Tok R V)) (e : List (R × V)) (s : List R)
    (o : List (R × V)) : (R → V) × PipeRest R V :=
  (rf, q, d, e, s, o, (none, none), ([], []), none, ([], []), ([], []))

/-! ## What each rule does -/

theorem issue_fire {rf : R → V} {q d e s o s'} :
    (pipelined init).body.fire (pipelined init).cm issue (pst rf q d e s o) s' ↔
      ∃ i q', q = i :: q' ∧ (∀ r ∈ s, r ≠ i.src.1 ∧ r ≠ i.src.2) ∧
        s' = pst rf q' (d ++ [(i, rf i.src.1, rf i.src.2)]) e (s ++ [i.dst]) o := by
  obtain ⟨rf', q', d', e', sb', o', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, pipelined, issue, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

theorem exec_fire {rf : R → V} {q d e s o s'} :
    (pipelined init).body.fire (pipelined init).cm exec (pst rf q d e s o) s' ↔
      ∃ t d', d = t :: d' ∧ s' = pst rf q d' (e ++ [compute t]) s o := by
  obtain ⟨rf', q', d', e', sb', o', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, pipelined, exec, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

theorem commit_fire {rf : R → V} {q d e s o s'} :
    (pipelined init).body.fire (pipelined init).cm commitRule (pst rf q d e s o) s' ↔
      ∃ x e' sb, e = x :: e' ∧ s = x.1 :: sb ∧ s' = pst (upd rf x) q d e' sb (o ++ [x]) := by
  obtain ⟨rf', q', d', e', sb', o', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, pipelined, commitRule, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

/-! ## The ports -/

theorem pipelined_in {p v} {rf : R → V} {q d e s o s'} :
    (pipelined init).toModule.evStep (.inp p v) (pst rf q d e s o) s' ↔
      p = port "cpu" "in" ∧ ∃ i : Instr R V, v = ⟨_, i⟩ ∧ s' = pst rf (q ++ [i]) d e s o := by
  obtain ⟨rf', q', d', e', sb', o', n₁, n₂, n₃, n₄, n₅⟩ := s'
  by_cases hp : p = port "cpu" "in"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "f" "enq")
      (by simp [pipelined, cpuIns])]
    simp [pipelined, evStep_product, Ev.ref]
    grind
  · have h : (pipelined init).ins.lookup p = none := by
      simp [pipelined, cpuIns, lookup_cons_ite, hp]
    simp [Design.toModule, evStep_withPorts_inp_none h, hp]

theorem pipelined_out {p v} {rf : R → V} {q d e s o s'} :
    (pipelined init).toModule.evStep (.out p v) (pst rf q d e s o) s' ↔
      p = port "cpu" "out" ∧ ∃ (x : R × V) (o' : _), v = ⟨_, x⟩ ∧ o = x :: o' ∧
        s' = pst rf q d e s o' := by
  obtain ⟨rf', q', d', e', sb', o', n₁, n₂, n₃, n₄, n₅⟩ := s'
  by_cases hp : p = port "cpu" "out"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "o" "deq")
      (by simp [pipelined, cpuOuts])]
    simp [pipelined, evStep_product, Ev.ref]
    grind
  · have h : (pipelined init).outs.lookup p = none := by
      simp [pipelined, cpuOuts, lookup_cons_ite, hp]
    simp [Design.toModule, evStep_withPorts_out_none h, hp]

theorem cpu_in {p v} {rf : R → V} {q o s'} :
    (cpu init).toModule.evStep (.inp p v) (st rf q o) s' ↔
      p = port "cpu" "in" ∧ ∃ i : Instr R V, v = ⟨_, i⟩ ∧ s' = st rf (q ++ [i]) o := by
  obtain ⟨rf', q', o', n₁, n₂⟩ := s'
  by_cases hp : p = port "cpu" "in"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "f" "enq") (by simp [cpu])]
    simp [cpu, rest, evStep_product, Ev.ref]
    grind
  · have h : (cpu init).ins.lookup p = none := by simp [cpu, lookup_cons_ite, hp]
    simp [Design.toModule, evStep_withPorts_inp_none h, hp]

theorem cpu_out {p v} {rf : R → V} {q o s'} :
    (cpu init).toModule.evStep (.out p v) (st rf q o) s' ↔
      p = port "cpu" "out" ∧ ∃ (x : R × V) (o' : _), v = ⟨_, x⟩ ∧ o = x :: o' ∧ s' = st rf q o' := by
  obtain ⟨rf', q', o', n₁, n₂⟩ := s'
  by_cases hp : p = port "cpu" "out"
  · subst hp
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "o" "deq") (by simp [cpu])]
    simp [cpu, rest, evStep_product, Ev.ref]
    grind
  · have h : (cpu init).outs.lookup p = none := by simp [cpu, lookup_cons_ite, hp]
    simp [Design.toModule, evStep_withPorts_out_none h, hp]

theorem pipelined_internals : (pipelined init).toModule.internals =
    [(pipelined init).body.fire (pipelined init).cm issue,
      (pipelined init).body.fire (pipelined init).cm exec,
      (pipelined init).body.fire (pipelined init).cm commitRule] := by
  simp only [← fireM_single]
  rfl

theorem cpu_internals :
    (cpu init).toModule.internals = [(cpu init).body.fire (cpu init).cm step] := by
  rw [← fireM_single]
  rfl

/-! ## The instruction set -/

/-- The golden model: `cpu.in` runs the instruction, `cpu.out` reads the log. -/
def isa (init : R → V) : Module String ((R → V) × List (R × V)) :=
  primN
    [(port "cpu" "in", ⟨Instr R V, fun s i s' => s' = (upd s.1 (i.exec s.1), s.2 ++ [i.exec s.1])⟩)]
    [(port "cpu" "out", ⟨R × V, fun s x s' => s = (s'.1, x :: s'.2)⟩)] (· = (init, []))

instance : MatchInterface (pipelined init).toModule (cpu init).toModule := by
  apply MatchInterface_simpler <;> intro p <;> rfl

instance : MatchInterface (cpu init).toModule (isa init) := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, cpu, isa, primN, PortList.toMap, portMap, find?_single,
      -AssocList.find?_eq] <;> rfl

/-! ## The pipeline implements the atomic processor -/

/-- The writes in flight, oldest first. -/
def inflight (d : List (Tok R V)) (e : List (R × V)) : List (R × V) := e ++ d.map compute

/-- An issued instruction already happened in the spec: its registers are the
pipeline's with the writes in flight done. -/
def PipeRel (i : (R → V) × PipeRest R V) (s : (R → V) × Rest R V) : Prop :=
  ∃ rf q d e o, i = pst rf q d e ((inflight d e).map Prod.fst) o ∧
    s = st (commit rf (inflight d e)) q (o ++ inflight d e)

/-- **The pipeline implements the atomic processor**, relative to every
matrix.  `issue` is the spec's step; `exec` and `commit` are invisible. -/
theorem pipelined_refines {cm : CM String} :
    (pipelined init).toModule ⊑[cm] (cpu init).toModule := by
  refine ⟨inferInstance, PipeRel, refines_cm_of_lockstep ?_ ?_, ?_⟩
  · rintro (⟨p, v⟩ | ⟨p, v⟩) _ _ i' ⟨rf, q, d, e, o, rfl, rfl⟩ he
    · obtain ⟨rfl, i, rfl, rfl⟩ := pipelined_in.mp he
      exact ⟨_, cpu_in.mpr ⟨rfl, i, rfl, rfl⟩, rf, q ++ [i], d, e, o, rfl, rfl⟩
    · obtain ⟨rfl, x, o', rfl, rfl, rfl⟩ := pipelined_out.mp he
      exact ⟨_, cpu_out.mpr ⟨rfl, x, _, rfl, rfl, rfl⟩, rf, q, d, e, o', rfl, rfl⟩
  · rintro r hr _ _ i' ⟨rf, q, d, e, o, rfl, rfl⟩ he
    simp only [pipelined_internals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · obtain ⟨i, q', rfl, hs, rfl⟩ := issue_fire.mp he
      have h₁ : commit rf (inflight d e) i.src.1 = rf i.src.1 :=
        commit_of_clear fun x hx => (hs _ (List.mem_map_of_mem hx)).1
      have h₂ : commit rf (inflight d e) i.src.2 = rf i.src.2 :=
        commit_of_clear fun x hx => (hs _ (List.mem_map_of_mem hx)).2
      refine ⟨_, .step _ _ _ _ (by simp [cpu_internals]) (step_fire (init := init) |>.mpr ⟨i, q', rfl, rfl⟩)
        (.done _),
        rf, q', d ++ [(i, rf i.src.1, rf i.src.2)], e, o, ?_, ?_⟩
      · simp [inflight, compute]
      · simp [inflight, compute, Instr.exec, ← h₁, ← h₂, ← commit_append]
    · obtain ⟨t, d', rfl, rfl⟩ := exec_fire.mp he
      exact ⟨_, .done _, rf, q, d', e ++ [compute t], o, by simp [inflight], by simp [inflight]⟩
    · obtain ⟨x, e', sb, rfl, hs, rfl⟩ := commit_fire.mp he
      refine ⟨_, .done _, upd rf x, q, d, e', o ++ [x], ?_, by simp [inflight, commit]⟩
      simp_all [inflight]
  · rintro ⟨rf, q, d, e, s, o, n₁, n₂, n₃, n₄, n₅⟩ h
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
    exact ⟨st _ [] [], ⟨rfl, rfl, rfl, rfl, rfl⟩, _, [], [], [], [], rfl, rfl⟩

theorem run_append {rf : R → V} {q : List (Instr R V)} {i} :
    run rf (q ++ [i]) = (upd (run rf q).1 (i.exec (run rf q).1),
      (run rf q).2 ++ [i.exec (run rf q).1]) := by
  induction q generalizing rf with
  | nil => rfl
  | cons j q ih => simp [run, ih]

/-- **The atomic processor implements the instruction set**: the waiting
instructions already happened in the spec. -/
theorem cpu_refines_isa {cm : CM String} : (cpu init).toModule ⊑[cm] isa init := by
  refine ⟨inferInstance, fun i s => ∃ rf q o, i = st rf q o ∧ s = ((run rf q).1, o ++ (run rf q).2),
    refines_cm_of_lockstep ?_ ?_, ?_⟩
  · rintro (⟨p, v⟩ | ⟨p, v⟩) _ _ i' ⟨rf, q, o, rfl, rfl⟩ he
    · obtain ⟨rfl, i, rfl, rfl⟩ := cpu_in.mp he
      exact ⟨_, by simp [isa, PortList.Fires]; rfl, rf, q ++ [i], o, rfl, by simp [run_append]⟩
    · obtain ⟨rfl, x, o', rfl, rfl, rfl⟩ := cpu_out.mp he
      exact ⟨((run rf q).1, o' ++ (run rf q).2), by simp [isa, PortList.Fires], rf, q, o', rfl, rfl⟩
  · rintro r hr _ _ i' ⟨rf, q, o, rfl, rfl⟩ he
    simp only [cpu_internals, List.mem_singleton] at hr
    subst hr
    obtain ⟨i, q', rfl, rfl⟩ := step_fire.mp he
    exact ⟨_, .done _, _, q', _, rfl, by simp [run]⟩
  · rintro ⟨rf, q, o, n₁, n₂⟩ ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨_, rfl, _, [], [], rfl, rfl⟩

/-- The pipeline implements the instruction set. -/
theorem pipelined_refines_isa {cm : CM String} : (pipelined init).toModule ⊑[cm] isa init :=
  refines_cm_trans pipelined_refines cpu_refines_isa

/-- The same for Graphiti's `⊑`: `isa` has no internal rule. -/
theorem pipelined_refines_isa_graphiti : (pipelined init).toModule ⊑ isa init :=
  refines_of_refines_cm (cm := CM.bot) rfl pipelined_refines_isa

/-- Every trace of the pipeline is a trace of the atomic processor, which has
an internal rule. -/
theorem pipelined_traces : trace_inclusion (pipelined init).toModule (cpu init).toModule :=
  refines_cm_trace_inclusion (cm := CM.bot) pipelined_refines

/-! ## The instruction set implements the pipeline: movers -/

instance : MatchInterface (isa init) (pipelined init).toModule :=
  MatchInterface_symmetric _ (MatchInterface_transitive (cpu init).toModule inferInstance inferInstance)

/-- From an idle pipeline, an instruction goes through in three steps. -/
theorem run_one {rf : R → V} {i o} :
    existSR (pipelined init).toModule.internals (pst rf [i] [] [] [] o)
      (pst (upd rf (i.exec rf)) [] [] [] [] (o ++ [i.exec rf])) := by
  refine .step _ _ _ _ (by simp [pipelined_internals]; left; rfl)
    (issue_fire.mpr ⟨i, [], rfl, by simp, rfl⟩) ?_
  refine .step _ _ _ _ (by simp [pipelined_internals]; right; left; rfl)
    (exec_fire.mpr ⟨_, [], rfl, rfl⟩) ?_
  exact .step _ _ _ _ (by simp [pipelined_internals]; right; right; rfl)
    (commit_fire.mpr ⟨_, [], [], rfl, rfl, rfl⟩) (.done _)

theorem isa_refines_pipelined_φ :
    isa init ⊑_{fun i s => s = pst i.1 [] [] [] [] i.2} (pipelined init).toModule := by
  apply refines_φ_of_evStep
  · rintro p v ⟨rf, o⟩ _ i' rfl he
    simp only [isa, primN_inp, PortList.Fires] at he
    split at he
    · obtain ⟨i, rfl, rfl⟩ := he
      rename_i hp
      exact ⟨_, _, pipelined_in.mpr ⟨hp, i, rfl, rfl⟩, run_one, rfl⟩
    · exact he.elim
  · rintro p v ⟨rf, o⟩ _ ⟨rf', o'⟩ rfl he
    simp only [isa, primN_out, PortList.Fires] at he
    split at he
    · obtain ⟨x, rfl, h⟩ := he
      rename_i hp
      cases h
      exact ⟨_, _, .done _, pipelined_out.mpr ⟨hp, x, o', rfl, rfl, rfl⟩, rfl⟩
    · exact he.elim
  · simp [isa]

/-- The only calls that meet on a queue: `deq` then `enq` can be redone as
`enq` then `deq`. -/
theorem fifo_deq_moves_enq {T : Type} {n : String} {x y : Ev String}
    (hx : x.ref = .out (port n "deq")) (hy : y.ref = .inp (port n "enq")) :
    Moves ((fifo T n).evStep x) ((fifo T n).evStep y) := by
  cases x <;> cases y <;> simp [Ev.ref] at hx hy
  subst hx hy
  intro s s₁ s₂ h₁ h₂
  simp at h₁ h₂ ⊢
  grind

/-- Peel the product down to the component both calls touch, if any. -/
macro "peel" hx:ident : tactic => `(tactic| repeat first
  | (refine moves_product_cross ?_; simp [$hx:ident, Ev.ref_inp, Ev.ref_out]; done)
  | (refine moves_product_right ?_ ?_ ?_ <;> [(simp [$hx:ident, Ev.ref_inp, Ev.ref_out]; done);
      (simp [$hx:ident, Ev.ref_inp, Ev.ref_out]; done); skip])
  | (refine moves_product_left ?_ ?_ (fifo_deq_moves_enq (by first | exact $hx | rfl)
        (by first | exact $hx | rfl)) <;> simp [$hx:ident, Ev.ref_inp, Ev.ref_out]; done))

/-- Every rule moves right past `cpu.in`. -/
theorem rules_move_in {v} : ∀ a ∈ (pipelined init).rules,
    Moves ((pipelined init).body.fire (pipelined init).cm a)
      ((pipelined init).body.evStep (.inp (port "f" "enq") v)) := by
  intro a ha
  refine fire_moves fun p hp x hx => ?_
  simp only [pipelined, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl <;>
    simp only [issue, exec, commitRule, Action.ports, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> peel hx

/-- `cpu.out` moves right past every rule. -/
theorem out_moves_rules {v} : ∀ a ∈ (pipelined init).rules,
    Moves ((pipelined init).body.evStep (.out (port "o" "deq") v))
      ((pipelined init).body.fire (pipelined init).cm a) := by
  intro a ha
  refine moves_fire fun p hp x hx => ?_
  simp only [pipelined, List.mem_cons, List.not_mem_nil, or_false] at ha ⊢
  rcases ha with rfl | rfl | rfl <;>
    simp only [issue, exec, commitRule, Action.ports, List.map_cons, List.map_nil, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> peel hx

theorem isa_refines_pipelined : isa init ⊑[CM.outputsFirst] (pipelined init).toModule := by
  refine ⟨inferInstance, _, refines_cm_of_movers isa_refines_pipelined_φ ?_ ?_ ?_, ?_⟩
  · simp [CM.outputsFirst]
  · intro p _ v _ τ hτ s s₁ s₂ h₁ h₂
    rw [pipelined_internals] at hτ
    obtain ⟨a, ha, rfl⟩ :=
      (List.mem_map (f := (pipelined init).body.fire (pipelined init).cm)
        (l := (pipelined init).rules)).mp hτ
    by_cases hp : p = port "cpu" "out"
    · subst hp
      have hl : (pipelined init).outs.lookup (port "cpu" "out") = some ⟨[], some (port "o" "deq")⟩ := by
        simp [pipelined, cpuOuts]
      simp only [Design.toModule, evStep_withPorts_leftover_out hl] at h₁ ⊢
      exact out_moves_rules a ha _ _ _ h₁ h₂
    · exact (evStep_withPorts_out_none (by simp [pipelined, cpuOuts, lookup_cons_ite, hp]) h₁).elim
  · intro _ p v _ τ hτ s s₁ s₂ h₁ h₂
    rw [pipelined_internals] at hτ
    obtain ⟨a, ha, rfl⟩ :=
      (List.mem_map (f := (pipelined init).body.fire (pipelined init).cm)
        (l := (pipelined init).rules)).mp hτ
    by_cases hp : p = port "cpu" "in"
    · subst hp
      have hl : (pipelined init).ins.lookup (port "cpu" "in") = some ⟨[], some (port "f" "enq")⟩ := by
        simp [pipelined, cpuIns]
      simp only [Design.toModule, evStep_withPorts_leftover_inp hl] at h₂ ⊢
      exact rules_move_in a ha _ _ _ h₁ h₂
    · exact (evStep_withPorts_inp_none (by simp [pipelined, cpuIns, lookup_cons_ite, hp]) h₂).elim
  · rintro ⟨rf, o⟩ ⟨rfl, rfl⟩
    exact ⟨pst _ [] [] [] [] [], ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

/-- **The matrix tells the latency.**  If an instruction could go in and its
result come out in one atomic step, `isa` would not implement the pipeline. -/
theorem isa_not_refines_pipelined (i : Instr R V) {cm : CM String}
    (hcm : cm (.inp (port "cpu" "in")) (.out (port "cpu" "out"))) :
    ¬ isa init ⊑[cm] (pipelined init).toModule := by
  rintro ⟨_, φ, h, hinit⟩
  obtain ⟨s, hs, hφ⟩ := hinit (init, []) rfl
  obtain rfl : s = pst init [] [] [] [] [] := by
    obtain ⟨rf, q, d, e, sb, o, n₁, n₂, n₃, n₄, n₅⟩ := s
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := hs
    rfl
  obtain ⟨s₁, s₂, -, hex, ⟨t, h₁, _, h₂, rfl⟩, -, -⟩ := (h _ _ hφ).batch
    [.inp (port "cpu" "in") ⟨_, i⟩, .out (port "cpu" "out") ⟨_, i.exec init⟩]
    (upd init (i.exec init), []) (by simp [CM.Admissible, Ev.ref, hcm])
    (by simp [isa, PortList.Fires])
  obtain rfl := existSR_stuck (P := fun s => s = pst init [] [] [] [] []) (by
    rintro r hr _ s' rfl hstep
    simp only [pipelined_internals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · simp [issue_fire] at hstep
    · simp [exec_fire] at hstep
    · simp [commit_fire] at hstep) rfl hex
  obtain ⟨-, j, -, rfl⟩ := pipelined_in.mp h₁
  simp [pipelined_out] at h₂

end Cpu

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Cpu.issue_fire
#print axioms Graphiti.AtomicActions.Cpu.exec_fire
#print axioms Graphiti.AtomicActions.Cpu.commit_fire
#print axioms Graphiti.AtomicActions.Cpu.pipelined_refines
#print axioms Graphiti.AtomicActions.Cpu.cpu_refines_isa
#print axioms Graphiti.AtomicActions.Cpu.pipelined_refines_isa
#print axioms Graphiti.AtomicActions.Cpu.isa_refines_pipelined
#print axioms Graphiti.AtomicActions.Cpu.isa_not_refines_pipelined
#print axioms Graphiti.AtomicActions.Cpu.pipelined_refines_isa_graphiti
#print axioms Graphiti.AtomicActions.Cpu.pipelined_traces
