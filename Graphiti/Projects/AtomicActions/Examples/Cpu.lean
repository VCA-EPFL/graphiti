/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Check
public import Graphiti.Projects.AtomicActions.Primitives.Multi
public import Graphiti.Projects.AtomicActions.Primitives.Fifo

@[expose] public section

/-!
# Example: a small processor, with bypassing or a scoreboard

```
rule step;                                  // the processor
  let i = f.first; f.deq;
  let v = i.op(x.rd(i.src));
  x.wr(i.dst, v); o.enq(i.dst, v);          // write back, and log the commit
endrule
```

`x` is a register file: `rd` reads two registers, `wr` writes one.  Two designs
implement it with a write buffer `b`, emptied by a rule of its own:

```
rule wb; rf.wr(b.first); b.deq; endrule
method wr(r, v) = b.enq(r, v);
method rd(s)    = forward(b, rf.rd(s));     // bypass
method rd(s)    = rf.rd(s) if (b has no write to s);   // scoreboard
```

1. Both refine the register file, relative to every matrix (`bypass_refines`,
   `scoreboard_refines`).  This is the only place where the buffer, the
   forwarding and the stalls are reasoned about.
2. The processor is proved once, against the register file: its rule is one ISA
   step (`step_fire`), and it runs any program (`cpu_run`).
3. The processors built on the two designs refine it, by substitution
   (`cpu_bypass`, `cpu_scoreboard`).

What it shows about the matrices:
- The derived matrix is a safe default, not the best one.  It forbids
  `wr` before `rd` (`bypass_derived`), yet the bypassed register file allows
  it, because it refines a spec without internal rules.  So the matrix of a
  module should come from its spec; the derived one is for modules without one.
- Refinement is safety only.  The scoreboard stalls where the bypass does not
  (`scoreboard_stalls`, `bypass_reads`), and a register file that never answers
  refines the spec as well (`stuck_refines`).
- No mover fact was needed: the internal rule `wb` is on the implementation's
  side, and the spec has no internal rules.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

namespace Cpu

open Module

variable {R V : Type} [DecidableEq R]

/-! ## The register file and the write buffer -/

variable (R V) in
/-- Two register names and their values. -/
abbrev Ops := (R × R) × (V × V)

/-- Write one register. -/
def upd (rf : R → V) (x : R × V) : R → V := fun r => if r = x.1 then x.2 else rf r

/-- The spec: `rd` reads two registers, `wr` writes one. -/
def regfile (n : String) (init : R → V) : Module String (R → V) :=
  primN [(port n "wr", ⟨R × V, fun s x s' => s' = upd s x⟩)]
    [(port n "rd", ⟨Ops R V, fun s o s' => s' = s ∧ o.2 = (s o.1.1, s o.1.2)⟩)] (· = init)

variable (R V) in
/-- Pending writes.  `view` shows them all; `chk` accepts operands whose
registers have no pending write. -/
def buffer (n : String) : Module String (List (R × V)) :=
  primN
    [(port n "enq", ⟨R × V, fun s x s' => s' = s ++ [x]⟩),
      (port n "chk", ⟨Ops R V, fun s o s' => s' = s ∧ ∀ x ∈ s, x.1 ≠ o.1.1 ∧ x.1 ≠ o.1.2⟩)]
    [(port n "deq", ⟨R × V, fun s x s' => s = x :: s'⟩),
      (port n "view", ⟨List (R × V), fun s w s' => s' = s ∧ w = s⟩)]
    (· = [])

section Datasheets

variable {n : String} {init : R → V} {p : InternalPort String} {v : Σ T : Type, T}

@[simp] theorem regfile_wr {s s'} : (regfile n init).evStep (.inp p v) s s' ↔
    p = port n "wr" ∧ ∃ x : R × V, v = ⟨_, x⟩ ∧ s' = upd s x := by
  simp [regfile, PortList.Fires]

@[simp] theorem regfile_rd {s s'} : (regfile n init).evStep (.out p v) s s' ↔
    p = port n "rd" ∧ ∃ o : Ops R V, v = ⟨_, o⟩ ∧ s' = s ∧ o.2 = (s o.1.1, s o.1.2) := by
  simp [regfile, PortList.Fires]

@[simp] theorem regfile_owns_inp : (regfile n init).owns (.inp p) = decide (p = port n "wr") := by
  simp [regfile]

@[simp] theorem regfile_owns_out : (regfile n init).owns (.out p) = decide (p = port n "rd") := by
  simp [regfile]

omit [DecidableEq R] in
@[simp] theorem buffer_inp {s s'} : (buffer R V n).evStep (.inp p v) s s' ↔
    (p = port n "enq" ∧ ∃ x : R × V, v = ⟨_, x⟩ ∧ s' = s ++ [x]) ∨
    (p = port n "chk" ∧ ∃ o : Ops R V, v = ⟨_, o⟩ ∧ s' = s ∧ ∀ x ∈ s, x.1 ≠ o.1.1 ∧ x.1 ≠ o.1.2) := by
  simp only [buffer, primN_inp, PortList.Fires]
  split <;> simp_all

omit [DecidableEq R] in
@[simp] theorem buffer_out {s s'} : (buffer R V n).evStep (.out p v) s s' ↔
    (p = port n "deq" ∧ ∃ x : R × V, v = ⟨_, x⟩ ∧ s = x :: s') ∨
    (p = port n "view" ∧ ∃ w : List (R × V), v = ⟨_, w⟩ ∧ s' = s ∧ w = s) := by
  simp only [buffer, primN_out, PortList.Fires]
  split <;> simp_all

omit [DecidableEq R] in
@[simp] theorem buffer_owns_inp :
    (buffer R V n).owns (.inp p) = decide (p = port n "enq" ∨ p = port n "chk") := by
  simp [buffer]

omit [DecidableEq R] in
@[simp] theorem buffer_owns_out :
    (buffer R V n).owns (.out p) = decide (p = port n "deq" ∨ p = port n "view") := by
  simp [buffer]

end Datasheets

/-- `enq` comes last, once. -/
def bufferCM : CM String := fun x _ => x ≠ .inp (port "b" "enq")

instance : DecidableRel bufferCM := fun _ _ => by
  unfold bufferCM
  infer_instance

/-- The registers once the pending writes `w` are done. -/
def commit (rf : R → V) (w : List (R × V)) : R → V := w.foldl upd rf

/-- The value of register `r`, given its old value and the pending writes. -/
def forward (w : List (R × V)) (r : R) (v : V) : V :=
  w.foldl (fun v x => if r = x.1 then x.2 else v) v

theorem commit_eq_forward {rf : R → V} {w r} : commit rf w r = forward w r (rf r) := by
  induction w generalizing rf with
  | nil => rfl
  | cons x w ih => simpa [commit, forward, upd] using ih (rf := upd rf x)

/-- A register without pending writes is up to date. -/
theorem commit_of_clear {rf : R → V} {w r} (h : ∀ x ∈ w, x.1 ≠ r) : commit rf w r = rf r := by
  induction w generalizing rf with
  | nil => rfl
  | cons x w ih =>
    rw [show commit rf (x :: w) = commit (upd rf x) w from rfl,
      ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [upd, Ne.symm (h x List.mem_cons_self)]

/-- `rule wb; rf.wr(b.first); b.deq; endrule` -/
def wb : Action String := [⟨port "b" "deq", port "rf" "wr"⟩]

/-- `wr` goes to the buffer. -/
def wrPort : Ports String := [(port "x" "wr", ⟨[], some (port "b" "enq")⟩)]

/-! ## Two implementations of the register file -/

section Units

variable (init : R → V)

/-- The matrix of a register file, a buffer and a transient node. -/
abbrev unitCM : CM String :=
  CM.sum (regfile "rf" init).owns CM.readsBeforeWrite (CM.sum (buffer R V "b").owns bufferCM CM.top)

/-- Bypassing: the pending writes are applied to the operands. -/
def bypassNode : Module String (Option (Ops R V) × Option (List (R × V))) :=
  joinNode (fun o w o' => o' = (o.1, forward w o.1.1 o.2.1, forward w o.1.2 o.2.2)) "j"

/-- `rd`: the old values and the pending writes go through the bypass. -/
def bypassRd : Ports String :=
  [(port "x" "rd", ⟨[⟨port "rf" "rd", port "j" "in0"⟩, ⟨port "b" "view", port "j" "in1"⟩],
    some (port "j" "out")⟩)]

/-- A register file with a write buffer and bypassing. -/
def bypass : Design String ((R → V) × List (R × V) × Option (Ops R V) × Option (List (R × V))) where
  body := (regfile "rf" init).product ((buffer R V "b").product bypassNode)
  cm := unitCM init
  rules := [wb]
  ins := wrPort
  outs := bypassRd
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-- `rd`: the operands are also sent to the buffer, which checks them. -/
def scoreboardRd : Ports String :=
  [(port "x" "rd", ⟨[⟨port "rf" "rd", port "k" "in"⟩, ⟨port "k" "out1", port "b" "chk"⟩],
    some (port "k" "out0")⟩)]

/-- A register file with a write buffer; reads wait for pending writes. -/
def scoreboard : Design String ((R → V) × List (R × V) × List (Ops R V) × List (Ops R V)) where
  body := (regfile "rf" init).product ((buffer R V "b").product (fork2Node (Ops R V) "k"))
  cm := unitCM init
  rules := [wb]
  ins := wrPort
  outs := scoreboardRd
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

end Units

/-! ## Both refine the register file -/

section Refinement

variable {init : R → V}

theorem wb_bypass {rf rf' : R → V} {w w' n n'} :
    (bypass init).body.fire (unitCM init) wb (rf, w, n) (rf', w', n') ↔
      n' = n ∧ ∃ x, w = x :: w' ∧ rf' = upd rf x := by
  simp [fire, bypass, wb, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

theorem wb_scoreboard {rf rf' : R → V} {w w' n n'} :
    (scoreboard init).body.fire (unitCM init) wb (rf, w, n) (rf', w', n') ↔
      n' = n ∧ ∃ x, w = x :: w' ∧ rf' = upd rf x := by
  simp [fire, scoreboard, wb, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

/-- Bypassed reads see the pending writes, and never wait. -/
theorem bypass_rd {v rf w s'} :
    (bypass init).toModule.evStep (.out (port "x" "rd") v) (rf, w, (none, none)) s' ↔
      s' = (rf, w, (none, none)) ∧
        ∃ o : Ops R V, v = ⟨_, o⟩ ∧ o.2 = (commit rf w o.1.1, commit rf w o.1.2) := by
  obtain ⟨rf', w', n'⟩ := s'
  rw [Design.toModule, evStep_withPorts_out (q := port "j" "out")
    (a := [⟨port "rf" "rd", port "j" "in0"⟩, ⟨port "b" "view", port "j" "in1"⟩])
    (by simp [bypass, bypassRd])]
  simp [bypass, bypassNode, Action.events, exists_vals_succ, Ev.ref, List.filter_cons,
    commit_eq_forward]
  grind

/-- Reads under the scoreboard wait until no pending write concerns them. -/
theorem scoreboard_rd {v rf w s'} :
    (scoreboard init).toModule.evStep (.out (port "x" "rd") v) (rf, w, ([], [])) s' ↔
      s' = (rf, w, ([], [])) ∧ ∃ o : Ops R V, v = ⟨_, o⟩ ∧ o.2 = (rf o.1.1, rf o.1.2) ∧
        ∀ x ∈ w, x.1 ≠ o.1.1 ∧ x.1 ≠ o.1.2 := by
  obtain ⟨rf', w', n'⟩ := s'
  rw [Design.toModule, evStep_withPorts_out (q := port "k" "out0")
    (a := [⟨port "rf" "rd", port "k" "in"⟩, ⟨port "k" "out1", port "b" "chk"⟩])
    (by simp [scoreboard, scoreboardRd])]
  simp [scoreboard, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  grind

theorem bypass_wr {v rf w n s'} :
    (bypass init).toModule.evStep (.inp (port "x" "wr") v) (rf, w, n) s' ↔
      ∃ x : R × V, v = ⟨_, x⟩ ∧ s' = (rf, w ++ [x], n) := by
  obtain ⟨rf', w', n'⟩ := s'
  rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "b" "enq") (by simp [bypass, wrPort])]
  simp [bypass, evStep_product, Ev.ref]
  grind

theorem scoreboard_wr {v rf w n s'} :
    (scoreboard init).toModule.evStep (.inp (port "x" "wr") v) (rf, w, n) s' ↔
      ∃ x : R × V, v = ⟨_, x⟩ ∧ s' = (rf, w ++ [x], n) := by
  obtain ⟨rf', w', n'⟩ := s'
  rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "b" "enq")
    (by simp [scoreboard, wrPort])]
  simp [scoreboard, evStep_product, Ev.ref]
  grind

theorem bypass_internals :
    (bypass init).toModule.internals = [(bypass init).body.fire (unitCM init) wb] := by
  rw [← fireM_single]
  rfl

theorem scoreboard_internals :
    (scoreboard init).toModule.internals = [(scoreboard init).body.fire (unitCM init) wb] := by
  rw [← fireM_single]
  rfl

instance : MatchInterface (bypass init).toModule (regfile "x" init) := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, bypass, wrPort, bypassRd, regfile, primN, PortList.toMap,
      portMap, find?_single, AssocList.find?_mapVal, -AssocList.find?_eq] <;> rfl

instance : MatchInterface (scoreboard init).toModule (regfile "x" init) := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [Design.toModule, withPorts, scoreboard, wrPort, scoreboardRd, regfile, primN,
      PortList.toMap, portMap, find?_single, AssocList.find?_mapVal, -AssocList.find?_eq] <;> rfl

theorem commit_append {rf : R → V} {w x} : commit rf (w ++ [x]) = upd (commit rf w) x := by
  simp [commit]

/-- **Bypassing implements the register file**, relative to every matrix.  The
registers of the spec are the implementation's with the pending writes done, so
`wb` is invisible. -/
theorem bypass_refines {cm : CM String} : (bypass init).toModule ⊑[cm] regfile "x" init := by
  apply refines_cm_of_refines_no_internals _ rfl
  refine ⟨inferInstance, fun i s => i.2.2 = (none, none) ∧ s = commit i.1 i.2.1,
    refines_φ_of_evStep ?_ ?_ ?_, ?_⟩
  · rintro p v ⟨rf, w, n⟩ s i' ⟨rfl, rfl⟩ he
    by_cases hp : p = port "x" "wr"
    · subst hp
      obtain ⟨x, rfl, rfl⟩ := bypass_wr.mp he
      exact ⟨upd (commit rf w) x, _, by simp, .done _, rfl, commit_append.symm⟩
    · exact (evStep_withPorts_inp_none (by simp [bypass, wrPort, lookup_cons_ite, hp]) he).elim
  · rintro p v ⟨rf, w, n⟩ s i' ⟨rfl, rfl⟩ he
    by_cases hp : p = port "x" "rd"
    · subst hp
      obtain ⟨rfl, o, rfl, ho⟩ := bypass_rd.mp he
      exact ⟨_, _, .done _, by simp [ho], rfl, rfl⟩
    · exact (evStep_withPorts_out_none (by simp [bypass, bypassRd, lookup_cons_ite, hp]) he).elim
  · rintro r hr ⟨rf, w, n⟩ s ⟨rf', w', n'⟩ ⟨rfl, rfl⟩ he
    obtain rfl : r = (bypass init).body.fire (unitCM init) wb := by
      simpa [bypass_internals] using hr
    obtain ⟨rfl, x, rfl, rfl⟩ := wb_bypass.mp he
    exact ⟨_, .done _, rfl, rfl⟩
  · rintro ⟨rf, w, n⟩ ⟨rfl, rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩

/-- **The scoreboard implements the register file**, relative to every
matrix. -/
theorem scoreboard_refines {cm : CM String} : (scoreboard init).toModule ⊑[cm] regfile "x" init := by
  apply refines_cm_of_refines_no_internals _ rfl
  refine ⟨inferInstance, fun i s => i.2.2 = ([], []) ∧ s = commit i.1 i.2.1,
    refines_φ_of_evStep ?_ ?_ ?_, ?_⟩
  · rintro p v ⟨rf, w, n⟩ s i' ⟨rfl, rfl⟩ he
    by_cases hp : p = port "x" "wr"
    · subst hp
      obtain ⟨x, rfl, rfl⟩ := scoreboard_wr.mp he
      exact ⟨upd (commit rf w) x, _, by simp, .done _, rfl, commit_append.symm⟩
    · exact (evStep_withPorts_inp_none (by simp [scoreboard, wrPort, lookup_cons_ite, hp]) he).elim
  · rintro p v ⟨rf, w, n⟩ s i' ⟨rfl, rfl⟩ he
    by_cases hp : p = port "x" "rd"
    · subst hp
      obtain ⟨rfl, o, rfl, ho, hc⟩ := scoreboard_rd.mp he
      refine ⟨_, _, .done _, ?_, rfl, rfl⟩
      simp [ho, commit_of_clear fun x hx => (hc x hx).1, commit_of_clear fun x hx => (hc x hx).2]
    · exact (evStep_withPorts_out_none (by simp [scoreboard, scoreboardRd, lookup_cons_ite, hp])
        he).elim
  · rintro r hr ⟨rf, w, n⟩ s ⟨rf', w', n'⟩ ⟨rfl, rfl⟩ he
    obtain rfl : r = (scoreboard init).body.fire (unitCM init) wb := by
      simpa [scoreboard_internals] using hr
    obtain ⟨rfl, x, rfl, rfl⟩ := wb_scoreboard.mp he
    exact ⟨_, .done _, rfl, rfl⟩
  · rintro ⟨rf, w, n⟩ ⟨rfl, rfl, rfl⟩
    exact ⟨_, rfl, rfl, rfl⟩

/-- The derived matrix orders `rd` before `wr` and forbids the reverse.  By
`bypass_refines` the design supports both. -/
theorem bypass_derived :
    (bypass init).matrix (.out (port "x" "rd")) (.inp (port "x" "wr")) ∧
      ¬ (bypass init).matrix (.inp (port "x" "wr")) (.out (port "x" "rd")) := by
  simp [Design.matrix, CM.derived, portCalls, bypass, wrPort, bypassRd, DPort.calls, Action.ports,
    bufferCM]

/-- A bypassed read of any registers can always fire. -/
theorem bypass_reads (rf : R → V) (w : List (R × V)) (src : R × R) :
    ∃ v s', (bypass init).toModule.evStep (.out (port "x" "rd") ⟨Ops R V, src, v⟩)
      (rf, w, (none, none)) s' :=
  ⟨(commit rf w src.1, commit rf w src.2), _, bypass_rd.mpr ⟨rfl, _, rfl, rfl⟩⟩

/-- Under the scoreboard, a read of a register with a pending write cannot. -/
theorem scoreboard_stalls {rf : R → V} {x : R × V} {r v s'} :
    ¬ (scoreboard init).toModule.evStep (.out (port "x" "rd") ⟨Ops R V, (x.1, r), v⟩)
      (rf, [x], ([], [])) s' := by
  rw [scoreboard_rd]
  simp

end Refinement

/-! ## The processor -/

variable (R V) in
/-- An instruction: two sources, a destination, an operation. -/
structure Instr where
  src : R × R
  dst : R
  op : V → V → V

/-- The write an instruction makes, from registers `rf`. -/
def Instr.exec (i : Instr R V) (rf : R → V) : R × V := (i.dst, i.op (rf i.src.1) (rf i.src.2))

variable (R V) in
/-- The computation: the operands must be the instruction's. -/
abbrev alu : Module String (Option (Instr R V) × Option (Ops R V)) :=
  joinNode (fun i o x => o.1 = i.src ∧ x = (i.dst, i.op o.2.1 o.2.2)) "alu"

variable (R V) in
/-- Everything but the register file: instruction queue, commit log, nodes. -/
abbrev Rest := List (Instr R V) × List (R × V) ×
  (Option (Instr R V) × Option (Ops R V)) × (List (R × V) × List (R × V))

variable (R V) in
def rest : Module String (Rest R V) :=
  (fifo (Instr R V) "f").product ((fifo (R × V) "o").product ((alu R V).product (fork2Node (R × V) "c")))

variable (R V) in
abbrev restCM : CM String :=
  CM.sum (fifo (Instr R V) "f").owns CM.outputsFirst
    (CM.sum (fifo (R × V) "o").owns CM.outputsFirst (CM.sum (alu R V).owns CM.top CM.top))

/-- `rule step`: fetch, read, compute, write back and commit, atomically. -/
def step : Action String :=
  [⟨port "f" "deq", port "alu" "in0"⟩, ⟨port "x" "rd", port "alu" "in1"⟩,
    ⟨port "alu" "out", port "c" "in"⟩, ⟨port "c" "out0", port "x" "wr"⟩,
    ⟨port "c" "out1", port "o" "enq"⟩]

/-- The processor, on the register file. -/
def cpu (init : R → V) : Design String ((R → V) × Rest R V) where
  body := (regfile "x" init).product (rest R V)
  cm := CM.sum (regfile "x" init).owns CM.readsBeforeWrite (restCM R V)
  rules := [step]
  ins := [(port "cpu" "in", ⟨[], some (port "f" "enq")⟩)]
  outs := [(port "cpu" "out", ⟨[], some (port "o" "deq")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

variable {init : R → V}

/-- An idle state: registers, instructions, log. -/
abbrev st (rf : R → V) (q : List (Instr R V)) (o : List (R × V)) : (R → V) × Rest R V :=
  (rf, q, o, (none, none), ([], []))

/-- **The rule is one ISA step.** -/
theorem step_fire {rf : R → V} {q o s'} :
    (cpu init).body.fire (cpu init).cm step (st rf q o) s' ↔
      ∃ i q', q = i :: q' ∧ s' = st (upd rf (i.exec rf)) q' (o ++ [i.exec rf]) := by
  obtain ⟨rf', q', o', n₁, n₂⟩ := s'
  simp [fire, cpu, rest, step, Action.events, exists_vals_succ, Ev.ref, List.filter_cons]
  simp [fireEv, List.perm_pair_iff, Ev.ref, Instr.exec]
  constructor
  · grind
  · rintro ⟨⟨⟨a, b⟩, d, op⟩, _, rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine ⟨⟨Instr R V, (a, b), d, op⟩, ⟨Ops R V, (a, b), rf a, rf b⟩, ⟨R × V, d, op (rf a) (rf b)⟩,
      ⟨R × V, d, op (rf a) (rf b)⟩, ?_⟩
    simp
    grind

/-- What a program does: final registers and commit log. -/
def run (rf : R → V) : List (Instr R V) → (R → V) × List (R × V)
  | [] => (rf, [])
  | i :: q => let r := run (upd rf (i.exec rf)) q; (r.1, i.exec rf :: r.2)

/-- **The processor runs programs**: it is not void, and it computes `run`. -/
theorem cpu_run {rf : R → V} {q o} :
    existSR (cpu init).toModule.internals (st rf q o) (st (run rf q).1 [] (o ++ (run rf q).2)) := by
  induction q generalizing rf o with
  | nil => simpa [run] using existSR.done _
  | cons i q ih =>
    refine .step _ (st (upd rf (i.exec rf)) q (o ++ [i.exec rf])) _
      ((cpu init).body.fire (cpu init).cm step) ?_ (step_fire.mpr ⟨i, q, rfl, rfl⟩) ?_
    · simp [Design.toModule, withPorts_internals, cpu]
    · simpa [run] using ih (rf := upd rf (i.exec rf)) (o := o ++ [i.exec rf])

/-! ## The implementations, by substitution -/

/-- Any implementation of the register file gives an implementation of the
processor. -/
theorem cpu_subst {S : Type} {x : Module String S}
    (h : x ⊑[CM.readsBeforeWrite] regfile "x" init) :
    ((cpu init).withBody (x.product (rest R V))).toModule ⊑[(cpu init).matrix] (cpu init).toModule :=
  Design.refines (refines_cm_product_spec h refines_cm_refl)

theorem cpu_bypass :
    ((cpu init).withBody ((bypass init).toModule.product (rest R V))).toModule
      ⊑[(cpu init).matrix] (cpu init).toModule :=
  cpu_subst bypass_refines

theorem cpu_scoreboard :
    ((cpu init).withBody ((scoreboard init).toModule.product (rest R V))).toModule
      ⊑[(cpu init).matrix] (cpu init).toModule :=
  cpu_subst scoreboard_refines

/-! ## What refinement does not say -/

/-- A register file whose ports never fire. -/
def stuck (n : String) : Module String Unit :=
  primN [(port n "wr", ⟨R × V, fun _ _ _ => False⟩)] [(port n "rd", ⟨Ops R V, fun _ _ _ => False⟩)]
    (fun _ => True)

/-- It implements the register file too: refinement is safety only.  Progress
needs statements of its own, such as `cpu_run` or `bypass_reads`. -/
theorem stuck_refines {cm : CM String} : stuck (R := R) (V := V) "x" ⊑[cm] regfile "x" init := by
  have : MatchInterface (stuck (R := R) (V := V) "x") (regfile "x" init) := by
    apply MatchInterface_simpler <;> intro p <;>
      simp [stuck, regfile, primN, PortList.toMap, find?_single, AssocList.find?_mapVal,
        -AssocList.find?_eq] <;> rfl
  apply refines_cm_of_refines_no_internals _ rfl
  refine ⟨this, fun _ s => s = init, refines_φ_of_evStep ?_ ?_ ?_, fun _ _ => ⟨init, rfl, rfl⟩⟩ <;>
    simp [stuck, PortList.Fires]

end Cpu

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.Cpu.bypass_refines
#print axioms Graphiti.AtomicActions.Cpu.scoreboard_refines
#print axioms Graphiti.AtomicActions.Cpu.bypass_derived
#print axioms Graphiti.AtomicActions.Cpu.bypass_reads
#print axioms Graphiti.AtomicActions.Cpu.scoreboard_stalls
#print axioms Graphiti.AtomicActions.Cpu.step_fire
#print axioms Graphiti.AtomicActions.Cpu.cpu_run
#print axioms Graphiti.AtomicActions.Cpu.cpu_bypass
#print axioms Graphiti.AtomicActions.Cpu.cpu_scoreboard
#print axioms Graphiti.AtomicActions.Cpu.stuck_refines
