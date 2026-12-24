/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Act
import Graphiti.Projects.AtomicActions.Primitives.Client
import Graphiti.Projects.AtomicActions.Primitives.Fifo
import Graphiti.Projects.AtomicActions.Check
import Graphiti.Projects.AtomicActions.Traces

/-!
# Example: a processor for RV32I, one instruction at a time

All 37 instructions of the base set: arithmetic, branches, jumps, loads and stores.

```
rule fetch;   ib.send(p.first, p.first); p.deq;                            endrule
rule exec;    let (pc, i) <- ib.recv;  let v = x.rd(rs1 i, rs2 i);
              if act(pc, v, i) is write(next, rd, w):  x.wr(rd, w); p.enq(next);  endrule
rule request; let (pc, i) <- ib.recv;  let v = x.rd(rs1 i, rs2 i);
              if act(pc, v, i) is mem(q, todo):        db.send(q, todo);          endrule
rule finish;  let (todo, w) <- db.recv; x.wr(todo.rd, todo.value w); p.enq(todo.next); endrule
```

- `p` holds the next program counter, when there is no instruction in flight;
- `x` is the register file;
- `ib` and `db` are the transactions with the instruction and data memories
  (`Primitives/Client.lean`).  Their methods `req` and `resp` are the four ports.

An illegal instruction matches neither `exec` nor `request`: the processor stops, and so
does the spec.

`core_refines`: this implements `multicycleRV32I`, the spec that SERV was proved against.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

/-! ## The parts -/

abbrev Ops := (BitVec 5 × BitVec 5) × (Word × Word)

/-- The registers.  `x0` is 0, and a write to it does nothing. -/
def xregs (n : String) : Module String Regs :=
  primN [(port n "wr", ⟨BitVec 5 × Word, fun s x s' => s' = writeReg s x.1 x.2⟩)]
    [(port n "rd", ⟨Ops, fun s o s' => s' = s ∧ o.2 = (readReg s o.1.1, readReg s o.1.2)⟩)]
    defaultInitRegs

/-- The next program counter, or nothing while an instruction is in flight. -/
abbrev pcs (n : String) : Module String (List Word) := fifoFrom [0#32] n

/-- Gives the two halves of a pair to two methods. -/
def splitNode (A B : Type) (n : String) : Module String (Option A × Option B) :=
  primN [(port n "in", ⟨A × B, fun s x s' => s = (none, none) ∧ s' = (some x.1, some x.2)⟩)]
    [(port n "fst", ⟨A, fun s a s' => s.1 = some a ∧ s' = (none, s.2)⟩),
      (port n "snd", ⟨B, fun s b s' => s.2 = some b ∧ s' = (s.1, none)⟩)] (· = (none, none))

section Datasheets

variable {n : String} {p : InternalPort String} {v : Σ T : Type, T}

@[simp] theorem xregs_wr {s s'} : (xregs n).evStep (.inp p v) s s' ↔
    p = port n "wr" ∧ ∃ x : BitVec 5 × Word, v = ⟨_, x⟩ ∧ s' = writeReg s x.1 x.2 := by
  simp [xregs, PortList.Fires]

@[simp] theorem xregs_rd {s s'} : (xregs n).evStep (.out p v) s s' ↔
    p = port n "rd" ∧ ∃ o : Ops, v = ⟨_, o⟩ ∧ s' = s ∧
      o.2 = (readReg s o.1.1, readReg s o.1.2) := by
  simp [xregs, PortList.Fires]

@[simp] theorem xregs_owns_inp : (xregs n).owns (.inp p) = decide (p = port n "wr") := by
  simp [xregs]

@[simp] theorem xregs_owns_out : (xregs n).owns (.out p) = decide (p = port n "rd") := by
  simp [xregs]

/-- A rule that reads and writes writes last. -/
@[simp] theorem xregs_fireEv {a b s s'} : (xregs n).fireEv .readsBeforeWrite
    [.out (port n "rd") a, .inp (port n "wr") b] s s' ↔ (∃ o : Ops, a = ⟨_, o⟩ ∧
      o.2 = (readReg s o.1.1, readReg s o.1.2)) ∧
      ∃ x : BitVec 5 × Word, b = ⟨_, x⟩ ∧ s' = writeReg s x.1 x.2 := by
  simp [Module.fireEv, List.perm_pair_iff, Ev.ref, CM.readsBeforeWrite]

variable {A B : Type}

@[simp] theorem splitNode_owns_inp :
    (splitNode A B n).owns (.inp p) = decide (p = port n "in") := by
  simp [splitNode]

@[simp] theorem splitNode_owns_out :
    (splitNode A B n).owns (.out p) = decide (p = port n "fst" ∨ p = port n "snd") := by
  simp [splitNode]

@[simp] theorem splitNode_fireEv_events {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "fst")) ∧
      cm (.inp (port n "in")) (.out (port n "snd")) ∧
      cm (.out (port n "fst")) (.out (port n "snd"))) {a b c s'} :
    (splitNode A B n).fireEv cm [.out (port n "fst") b, .out (port n "snd") c, .inp (port n "in") a]
        (none, none) s' ↔
      s' = (none, none) ∧ ∃ x y, a = ⟨A × B, (x, y)⟩ ∧ b = ⟨A, x⟩ ∧ c = ⟨B, y⟩ := by
  simp [Module.fireEv, List.perm_triple_iff, Ev.ref, hcm, splitNode, PortList.Fires]
  grind

end Datasheets

/-! ## The design -/

/-- An instruction and its program counter. -/
abbrev Fetched := Word × Word

/-- `f` with operands `o` does `a`. -/
def Runs (f : Fetched) (o : Ops) (a : Act) : Prop :=
  o.1 = (rs1 f.2, rs2 f.2) ∧ ∃ dec, decodeRV32I f.2 = some dec ∧ act f.1 o.2.1 o.2.2 dec = a

/-- What is written to `x0` does not matter. -/
def Writes (rd : BitVec 5) (v : Word) (w : BitVec 5 × Word) : Prop :=
  w.1 = rd ∧ (rd ≠ 0#5 → w.2 = v)

/-- `exec`: the write and the next program counter. -/
def Execs (f : Fetched) (o : Ops) (y : (BitVec 5 × Word) × Word) : Prop :=
  ∃ rd v, Runs f o (.write y.2 rd v) ∧ Writes rd v y.1

/-- `request`: the question for the memory, and what to do with the answer. -/
def Requests (f : Fetched) (o : Ops) (y : DMemReq × Pend) : Prop := Runs f o (.mem y.1 y.2)

def finished (x : Pend × Word) : (BitVec 5 × Word) × Word := ((x.1.rd, x.1.value x.2), x.1.next)

/-- The parts, then the nodes. -/
abbrev State := Regs × List Word × Client Word Word Word × Client DMemReq Pend Word ×
  Option Word × (Option Fetched × Option Ops) × (Option Fetched × Option Ops) × Option (Pend × Word) ×
  (Option (BitVec 5 × Word) × Option Word)

abbrev body : Module String State :=
  (xregs "x").product <| (pcs "p").product <| (client Word Word Word "ib").product <|
  (client DMemReq Pend Word "db").product <| (funNode (fun pc : Word => (pc, pc)) "g").product <|
  (joinNode Execs "e").product <| (joinNode Requests "r").product <| (funNode finished "f").product <|
  splitNode (BitVec 5 × Word) Word "s"

abbrev bodyCM : CM String :=
  CM.sum (xregs "x").owns CM.readsBeforeWrite <| CM.sum (pcs "p").owns CM.readsBeforeWrite <|
  CM.sum (client Word Word Word "ib").owns CM.readsBeforeWrite <|
  CM.sum (client DMemReq Pend Word "db").owns CM.readsBeforeWrite <|
  CM.sum (funNode (fun pc : Word => (pc, pc)) "g").owns CM.top <|
  CM.sum (joinNode Execs "e").owns CM.top <| CM.sum (joinNode Requests "r").owns CM.top <|
  CM.sum (funNode finished "f").owns CM.top CM.top

instance : DecidableRel bodyCM := by
  repeat' first | refine CM.decidableSum ?_ ?_ | infer_instance

def fetch : Action String := [⟨port "p" "deq", port "g" "in"⟩, ⟨port "g" "out", port "ib" "send"⟩]

/-- Write a register, and go to the next instruction. -/
def next : Action String := [⟨port "s" "fst", port "x" "wr"⟩, ⟨port "s" "snd", port "p" "enq"⟩]

def exec : Action String :=
  [⟨port "ib" "recv", port "e" "in0"⟩, ⟨port "x" "rd", port "e" "in1"⟩,
    ⟨port "e" "out", port "s" "in"⟩] ++ next

def request : Action String :=
  [⟨port "ib" "recv", port "r" "in0"⟩, ⟨port "x" "rd", port "r" "in1"⟩,
    ⟨port "r" "out", port "db" "send"⟩]

def finish : Action String :=
  [⟨port "db" "recv", port "f" "in"⟩, ⟨port "f" "out", port "s" "in"⟩] ++ next

/-- The ports of the processor, with the names of the spec. -/
def core : Design String State where
  body := body
  cm := bodyCM
  rules := [fetch, exec, request, finish]
  ins := [(↑"ibus_resp", ⟨[], some (port "ib" "resp")⟩), (↑"dbus_resp", ⟨[], some (port "db" "resp")⟩)]
  outs := [(↑"ibus_req", ⟨[], some (port "ib" "req")⟩), (↑"dbus_req", ⟨[], some (port "db" "req")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-- A state with empty nodes. -/
abbrev st (x : Regs) (p : List Word) (ib : Client Word Word Word) (db : Client DMemReq Pend Word) :
    State := (x, p, ib, db, none, (none, none), (none, none), none, (none, none))

/-! ## What each rule does -/

variable {x : Regs} {p : List Word} {ib : Client Word Word Word} {db : Client DMemReq Pend Word}
  {s' : State}

theorem fetch_fire : body.fire bodyCM fetch (st x p ib db) s' ↔
    ∃ pc p', p = pc :: p' ∧ ib = .idle ∧ s' = st x p' (.asked pc pc) db := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, fetch, Action.events, exists_vals_succ, Ev.ref]
  grind

theorem request_fire : body.fire bodyCM request (st x p ib db) s' ↔
    ∃ pc insn q todo, ib = .answered pc insn ∧ db = .idle ∧
      Requests (pc, insn) ((rs1 insn, rs2 insn), readReg x (rs1 insn), readReg x (rs2 insn)) (q, todo) ∧
      s' = st x p .idle (.asked q todo) := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, request, Action.events, exists_vals_succ, Ev.ref, -Sigma.exists, -Sigma.mk.injEq]
  simp
  grind [Requests, Execs, Runs]

theorem exec_fire : body.fire bodyCM exec (st x p ib db) s' ↔
    ∃ pc insn y, ib = .answered pc insn ∧
      Execs (pc, insn) ((rs1 insn, rs2 insn), readReg x (rs1 insn), readReg x (rs2 insn)) y ∧
      s' = st (writeReg x y.1.1 y.1.2) (p ++ [y.2]) .idle db := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, exec, next, Action.events, exists_vals_succ, Ev.ref, -Sigma.exists, -Sigma.mk.injEq]
  simp
  grind [Requests, Execs, Runs]

theorem finish_fire : body.fire bodyCM finish (st x p ib db) s' ↔
    ∃ todo w, db = .answered todo w ∧
      s' = st (writeReg x todo.rd (todo.value w)) (p ++ [todo.next]) ib .idle := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  simp [fire, finish, next, Action.events, exists_vals_succ, Ev.ref, -Sigma.exists, -Sigma.mk.injEq]
  simp [finished]
  grind [Requests, Execs, Runs]

theorem core_internals : core.toModule.internals = [core.body.fire core.cm fetch,
    core.body.fire core.cm exec, core.body.fire core.cm request, core.body.fire core.cm finish] := by
  simp only [← fireM_single]
  rfl

theorem core_inp {q v} : core.toModule.evStep (.inp q v) (st x p ib db) s' ↔
    (q = ↑"ibus_resp" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ ∃ pc, ib = .waiting pc ∧
      s' = st x p (.answered pc a) db) ∨
    (q = ↑"dbus_resp" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ ∃ todo, db = .waiting todo ∧
      s' = st x p ib (.answered todo a)) := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  by_cases h₁ : q = ↑"ibus_resp"
  · subst h₁
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "ib" "resp") (by simp [core])]
    simp [core, evStep_product, Ev.ref]
    grind
  by_cases h₂ : q = ↑"dbus_resp"
  · subst h₂
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "db" "resp")
      (by simp [core, lookup_cons_ite])]
    simp [core, evStep_product, Ev.ref]
    grind
  · have h : core.ins.lookup q = none := by simp [core, lookup_cons_ite, h₁, h₂]
    simp [Design.toModule, evStep_withPorts_inp_none h, h₁, h₂]

theorem core_out {q v} : core.toModule.evStep (.out q v) (st x p ib db) s' ↔
    (q = ↑"ibus_req" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ ∃ pc, ib = .asked a pc ∧
      s' = st x p (.waiting pc) db) ∨
    (q = ↑"dbus_req" ∧ ∃ a : DMemReq, v = ⟨_, a⟩ ∧ ∃ todo, db = .asked a todo ∧
      s' = st x p ib (.waiting todo)) := by
  obtain ⟨x', p', ib', db', n₁, n₂, n₃, n₄, n₅⟩ := s'
  by_cases h₁ : q = ↑"ibus_req"
  · subst h₁
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "ib" "req") (by simp [core])]
    simp [core, evStep_product, Ev.ref]
    grind
  by_cases h₂ : q = ↑"dbus_req"
  · subst h₂
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "db" "req")
      (by simp [core, lookup_cons_ite])]
    simp [core, evStep_product, Ev.ref]
    grind
  · have h : core.outs.lookup q = none := by simp [core, lookup_cons_ite, h₁, h₂]
    simp [Design.toModule, evStep_withPorts_out_none h, h₁, h₂]

/-! ## It implements the instruction set -/

theorem spec_inp {q v} {s s' : MulticycleState} : (multicycleRV32I).evStep (.inp q v) s s' ↔
    (q = ↑"ibus_resp" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ multicycleIbusResp s a s') ∨
    (q = ↑"dbus_resp" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ multicycleDbusResp s a s') := by
  refine (primN_inp (ins := [(↑"ibus_resp", ⟨Word, multicycleIbusResp⟩),
    (↑"dbus_resp", ⟨Word, multicycleDbusResp⟩)]) (outs := []) (init := fun _ => True)).trans ?_
  simp only [PortList.Fires]
  split <;> simp_all

theorem spec_out {q v} {s s' : MulticycleState} : (multicycleRV32I).evStep (.out q v) s s' ↔
    (q = ↑"ibus_req" ∧ ∃ a : Word, v = ⟨_, a⟩ ∧ multicycleIbusReq s a s') ∨
    (q = ↑"dbus_req" ∧ ∃ a : DMemReq, v = ⟨_, a⟩ ∧ multicycleDbusReq s a s') := by
  refine (primN_out (outs := [(↑"ibus_req", ⟨Word, multicycleIbusReq⟩),
    (↑"dbus_req", ⟨DMemReq, multicycleDbusReq⟩)]) (ins := []) (init := fun _ => True)).trans ?_
  simp only [PortList.Fires]
  split <;> simp_all

/-- The operands of `insn`. -/
abbrev operands (x : Regs) (insn : Word) : Ops :=
  ((rs1 insn, rs2 insn), readReg x (rs1 insn), readReg x (rs2 insn))

/-- Where the instruction in flight is.  The spec writes the result of a load when the answer
comes, the processor one rule later. -/
inductive Rel : State → MulticycleState → Prop
  | start {x pc} : Rel (st x [pc] .idle .idle) ⟨⟨pc, x⟩, .fetch⟩
  | asked {x pc} : Rel (st x [] (.asked pc pc) .idle) ⟨⟨pc, x⟩, .fetch⟩
  | waiting {x pc} : Rel (st x [] (.waiting pc) .idle) ⟨⟨pc, x⟩, .waitInsn⟩
  | fetched {x pc i} : Rel (st x [] (.answered pc i) .idle) ⟨⟨pc, x⟩, .exec i⟩
  | request {x pc i q todo} (h : Requests (pc, i) (operands x i) (q, todo)) :
      Rel (st x [] .idle (.asked q todo)) ⟨⟨pc, x⟩, .exec i⟩
  | pending {x todo s} (h : ∀ w, multicycleDbusResp s w
      ⟨⟨todo.next, writeReg x todo.rd (todo.value w)⟩, .fetch⟩) :
      Rel (st x [] .idle (.waiting todo)) s
  | loaded {x todo w} : Rel (st x [] .idle (.answered todo w))
      ⟨⟨todo.next, writeReg x todo.rd (todo.value w)⟩, .fetch⟩

theorem write_x0 {x : Regs} {rd v w} (h : Writes rd v w) : writeReg x w.1 w.2 = writeReg x rd v := by
  obtain ⟨rfl, h⟩ := h
  by_cases h0 : w.1 = 0#5 <;> simp_all [writeReg]

instance : MatchInterface core.toModule multicycleRV32I := by
  apply MatchInterface_simpler <;> intro p <;> rfl

/-- **The processor implements RV32I**, relative to every matrix. -/
theorem core_refines {cm : CM String} : core.toModule ⊑[cm] multicycleRV32I := by
  refine ⟨inferInstance, Rel, refines_cm_of_lockstep ?_ ?_, ?_⟩
  · rintro (⟨q, v⟩ | ⟨q, v⟩) _ _ i' (_ | _ | _ | _ | h | h | _) he
    all_goals first | replace he := core_inp.mp he | replace he := core_out.mp he
    all_goals simp only [reduceCtorEq, false_and, and_false, exists_false, or_false, false_or] at he
    · obtain ⟨rfl, a, rfl, pc, hpc, rfl⟩ := he
      cases hpc
      exact ⟨_, spec_inp.mpr (.inl ⟨rfl, a, rfl, rfl, rfl⟩), .fetched⟩
    · obtain ⟨rfl, a, rfl, todo, ht, rfl⟩ := he
      cases ht
      exact ⟨_, spec_inp.mpr (.inr ⟨rfl, a, rfl, h a⟩), .loaded⟩
    · obtain ⟨rfl, a, rfl, pc, hpc, rfl⟩ := he
      cases hpc
      exact ⟨_, spec_out.mpr (.inl ⟨rfl, _, rfl, rfl, rfl, rfl⟩), .waiting⟩
    · obtain ⟨rfl, a, rfl, todo, ht, rfl⟩ := he
      cases ht
      obtain ⟨-, dec, hdec, hact⟩ := h
      obtain ⟨s, hs, hw⟩ := mem_spec hdec hact
      exact ⟨s, spec_out.mpr (.inr ⟨rfl, _, rfl, hs⟩), .pending hw⟩
  · intro r hr i s i' hφ he
    simp only [core_internals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> cases hφ
    all_goals first
      | (replace he := fetch_fire.mp he) | (replace he := exec_fire.mp he)
      | (replace he := request_fire.mp he) | (replace he := finish_fire.mp he)
    all_goals try simp only [reduceCtorEq, false_and, and_false, exists_false] at he
    · obtain ⟨pc, p', hp, -, rfl⟩ := he
      cases hp
      exact ⟨_, .done _, .asked⟩
    · obtain ⟨pc, insn, y, hi, ⟨rd, v, ⟨-, dec, hdec, hact⟩, hw⟩, rfl⟩ := he
      cases hi
      rename_i x pc _
      have := execNonMem_eq (st := ⟨pc, x⟩) hdec
      rw [hact] at this
      exact ⟨_, .step _ _ _ multicycleExecNonMem (by simp [multicycleRV32I])
        ⟨_, dec, _, rfl, hdec, this, rfl⟩ (.done _), write_x0 hw ▸ .start⟩
    · obtain ⟨pc, insn, q, todo, hi, -, h, rfl⟩ := he
      cases hi
      exact ⟨_, .done _, .request h⟩
    · obtain ⟨todo, w, hi, rfl⟩ := he
      cases hi
      exact ⟨_, .done _, .start⟩
  · rintro ⟨x, p, ib, db, n₁, n₂, n₃, n₄, n₅⟩ ⟨h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨⟨0#32, x⟩, .fetch⟩, ⟨rfl, rfl, h⟩, .start⟩

end AtomicActions.Rv32

end Graphiti

#print axioms Graphiti.AtomicActions.Rv32.core_refines
