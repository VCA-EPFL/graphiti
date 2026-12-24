/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Core
import Graphiti.Projects.AtomicActions.Examples.Rv32.Spec

/-!
# Example: a pipelined processor for RV32I

Fetch, decode, execute, commit, with queues in between.

```
rule fetch;  ib.send(p.guess);                                                     endrule
rule decode; let (pc, i) <- ib.recv;  let v <- x.rd(rs1 i, rs2 i, rd i);
             d.enq(pc, i, v);                                                      endrule

rule drop;   let (pc, i, v) <- d.deq;  p.skip(pc);  e.enq(write(x0, _));           endrule
rule exec;   let (pc, i, v) <- d.deq;  let a = act(pc, v, i);
             if a is not an early load:    p.run(pc, a.next);  e.enq(a.todo);      endrule
rule load;   let (pc, i, v) <- d.deq;  let a = act(pc, v, i);
             if a is the early load q:     p.run(pc, a.next);  e.enq(a.todo);
                                           db.send(q);                             endrule

rule retire; if e.deq is write(rd, w):     x.wr(rd, w);                            endrule
rule loaded; if e.deq is an early load:    let w <- db.recv;  x.wr(rd, value w);   endrule
rule store;  if e.deq is the store q:      db.send(q);  x.wr(x0, _);               endrule
rule device; if e.first is a request q to a device:  mm.send(q);                   endrule
rule finish; let w <- mm.recv;  x.wr(rd, value w)  where rd is from e.deq;         endrule
```

- `p`, the program counters: `guess` is the next address to fetch, `want` the address of the
  next instruction to run.  `run` and `skip` compare with `want`, so there is no epoch: an
  instruction is on the wrong path when its address is not `want`.
- `ib` and `db` are the ports to the memories, with any number of requests in flight; `mm` is
  the port to the devices, with one.
- `x`, the registers and the scoreboard: `rd` waits for the writes in flight, and announces
  one more; `wr` does the oldest.
- `d` holds decoded instructions, and `e` what is left to do for those that ran.  `e` refuses
  a load while it holds a store to the same address.

An early load is one that is not for a device.  Stores and requests to devices leave at
commit, in order.  A dropped instruction becomes a write to `x0`.

This file says what each rule does; `Pipeline/Correct.lean` proves the processor,
`Pipeline/Cases.lean` shows that it does run several instructions at a time, and
`Pipeline/RTL.lean` proves its netlist.
-/

open Batteries (AssocList)

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

/-! ## Values -/

/-- The register that an instruction writes.  Branches and stores write `x0`: they are the
opcodes that end with `100011`. -/
def rd (insn : Word) : BitVec 5 := if insn.extractLsb' 0 6 = 0x23#6 then 0#5 else insn.extractLsb' 7 5

/-- An instruction that has read its registers. -/
abbrev Token := Fetched × (Word × Word)

/-- Where the answer of the memory goes. -/
structure Dest where
  rd : BitVec 5
  funct3 : BitVec 3
  off : BitVec 2

def Dest.value (r : Dest) (w : Word) : Word := (Pend.mk 0#32 r.rd r.funct3 r.off).value w

/-- What is left to do for an instruction that ran. -/
inductive Todo where
  | write (rd : BitVec 5) (v : Word)
  | mem (q : DMemReq) (r : Dest)

def Act.next : Act → Word
  | .write next _ _ => next
  | .mem _ p => p.next

/-- What is written to `x0` does not matter. -/
def Act.Leaves : Act → Todo → Prop
  | .write _ rd v, .write rd' v' => rd' = rd ∧ (rd ≠ 0#5 → v' = v)
  | .mem q p, .mem q' r => q' = q ∧ r = ⟨p.rd, p.funct3, p.off⟩
  | _, _ => False

namespace Todo

/-- The register to write. -/
def dst : Todo → BitVec 5
  | write rd _ => rd
  | mem _ r => r.rd

variable (dev : Word → Bool)

/-- The address, for an early load. -/
def loads : Todo → Option Word
  | mem q _ => if q.we || dev q.addr then none else some q.addr
  | write .. => none

/-- The address, for a store to the memory. -/
def stores : Todo → Option Word
  | mem q _ => if q.we && !dev q.addr then some q.addr else none
  | write .. => none

/-- `t` may go to the memory before `s`, which is older. -/
def Passes (s t : Todo) : Prop := ∀ a, t.loads dev = some a → s.stores dev ≠ some a

end Todo

/-! ## The parts -/

/-- `guess` and `want`.  `run (pc, next)` corrects the guess if `next` is not `pc + 4`. -/
def pcUnit (n : String) : Module String (Word × Word) :=
  primN
    [(port n "run", ⟨Word × Word, fun s x s' => x.1 = s.2 ∧
        s' = (if x.2 = s.2 + 4#32 then s.1 else x.2, x.2)⟩),
      (port n "skip", ⟨Word, fun s pc s' => pc ≠ s.2 ∧ s' = s⟩)]
    [(port n "guess", ⟨Word, fun s pc s' => pc = s.1 ∧ s' = (s.1 + 4#32, s.2)⟩)]
    (· = (0#32, 0#32))

/-- A port to a memory.  The state is that of a `LoadBuffer`, but here `kept` is a queue:
`recv` takes the oldest answer, and shows `view` of its address and its word. -/
def loader (Q : Type) [Request Q] {A : Type} (view : Word × Word → A) (n : String) :
    Module String (LoadBuffer Q) :=
  primN
    [(port n "send", ⟨Q, fun s q s' => s' = s.ask q (Request.loads q)⟩),
      (port n "resp", ⟨Word, fun s w s' => ∃ d l, s.due = d :: l ∧
        s' = { s with due := l, kept := s.kept ++ (d.map (·, w)).toList }⟩)]
    [(port n "req", ⟨Q, fun s q s' => s.Send q s'⟩),
      (port n "recv", ⟨A, fun s a s' => ∃ x l, s.kept = x :: l ∧ a = view x ∧
        s' = { s with kept := l }⟩)]
    (· = {})

/-- The question to the registers: two to read, one to write later.  And the two words. -/
abbrev Issue := (BitVec 5 × BitVec 5 × BitVec 5) × (Word × Word)

/-- The registers, and those with a write in flight, the oldest first. -/
def boardRegs (n : String) : Module String (Regs × List (BitVec 5)) :=
  primN
    [(port n "wr", ⟨BitVec 5 × Word, fun s x s' => ∃ r l, s.2 = r :: l ∧
        s' = (writeReg s.1 x.1 x.2, l)⟩)]
    [(port n "rd", ⟨Issue, fun s o s' => (∀ r ∈ s.2, r = 0#5 ∨ r ≠ o.1.1 ∧ r ≠ o.1.2.1) ∧
        o.2 = (readReg s.1 o.1.1, readReg s.1 o.1.2.1) ∧ s' = (s.1, s.2 ++ [o.1.2.2])⟩)]
    fun s => defaultInitRegs s.1 ∧ s.2 = []

/-- What is left to do, the oldest first. -/
def todos (dev : Word → Bool) (n : String) : Module String (List Todo) :=
  primN [(port n "enq", ⟨Todo, fun s t s' => (∀ x ∈ s, x.Passes dev t) ∧ s' = s ++ [t]⟩)]
    [(port n "deq", ⟨Todo, fun s t s' => s = t :: s'⟩),
      (port n "first", ⟨Todo, fun s t s' => (∃ l, s = t :: l) ∧ s' = s⟩)] (· = [])

section Datasheets

variable {n : String} {p : InternalPort String} {v : Σ T : Type, T}

@[simp] theorem pcUnit_inp {s s'} : (pcUnit n).evStep (.inp p v) s s' ↔
    (p = port n "run" ∧ ∃ x : Word × Word, v = ⟨_, x⟩ ∧ x.1 = s.2 ∧
      s' = (if x.2 = s.2 + 4#32 then s.1 else x.2, x.2)) ∨
    (p = port n "skip" ∧ ∃ x : Word, v = ⟨_, x⟩ ∧ x ≠ s.2 ∧ s' = s) := by
  simp only [pcUnit, primN_inp, PortList.Fires]
  split <;> simp_all

@[simp] theorem pcUnit_out {s s'} : (pcUnit n).evStep (.out p v) s s' ↔
    p = port n "guess" ∧ v = ⟨Word, s.1⟩ ∧ s' = (s.1 + 4#32, s.2) := by
  simp [pcUnit, PortList.Fires]

@[simp] theorem pcUnit_owns_inp :
    (pcUnit n).owns (.inp p) = decide (p = port n "run" ∨ p = port n "skip") := by
  simp [pcUnit]

@[simp] theorem pcUnit_owns_out : (pcUnit n).owns (.out p) = decide (p = port n "guess") := by
  simp [pcUnit]

variable {Q A : Type} [Request Q] {view : Word × Word → A}

@[simp] theorem loader_inp {s s'} : (loader Q view n).evStep (.inp p v) s s' ↔
    (p = port n "send" ∧ ∃ q : Q, v = ⟨_, q⟩ ∧ s' = s.ask q (Request.loads q)) ∨
    (p = port n "resp" ∧ ∃ w : Word, v = ⟨_, w⟩ ∧ ∃ d l, s.due = d :: l ∧
      s' = { s with due := l, kept := s.kept ++ (d.map (·, w)).toList }) := by
  simp only [loader, primN_inp, PortList.Fires]
  split <;> simp_all

@[simp] theorem loader_out {s s'} : (loader Q view n).evStep (.out p v) s s' ↔
    (p = port n "req" ∧ ∃ q : Q, v = ⟨_, q⟩ ∧ s.Send q s') ∨
    (p = port n "recv" ∧ ∃ a : A, v = ⟨_, a⟩ ∧ ∃ x l, s.kept = x :: l ∧ a = view x ∧
      s' = { s with kept := l }) := by
  simp only [loader, primN_out, PortList.Fires]
  split <;> simp_all

@[simp] theorem loader_owns_inp :
    (loader Q view n).owns (.inp p) = decide (p = port n "send" ∨ p = port n "resp") := by
  simp [loader]

@[simp] theorem loader_owns_out :
    (loader Q view n).owns (.out p) = decide (p = port n "req" ∨ p = port n "recv") := by
  simp [loader]

@[simp] theorem boardRegs_inp {s s'} : (boardRegs n).evStep (.inp p v) s s' ↔
    p = port n "wr" ∧ ∃ x : BitVec 5 × Word, v = ⟨_, x⟩ ∧ ∃ r l, s.2 = r :: l ∧
      s' = (writeReg s.1 x.1 x.2, l) := by
  simp [boardRegs, PortList.Fires]

@[simp] theorem boardRegs_out {s s'} : (boardRegs n).evStep (.out p v) s s' ↔
    p = port n "rd" ∧ ∃ o : Issue, v = ⟨_, o⟩ ∧
      (∀ r ∈ s.2, r = 0#5 ∨ r ≠ o.1.1 ∧ r ≠ o.1.2.1) ∧
      o.2 = (readReg s.1 o.1.1, readReg s.1 o.1.2.1) ∧ s' = (s.1, s.2 ++ [o.1.2.2]) := by
  simp [boardRegs, PortList.Fires]

@[simp] theorem boardRegs_owns_inp : (boardRegs n).owns (.inp p) = decide (p = port n "wr") := by
  simp [boardRegs]

@[simp] theorem boardRegs_owns_out : (boardRegs n).owns (.out p) = decide (p = port n "rd") := by
  simp [boardRegs]

variable {dev : Word → Bool}

@[simp] theorem todos_inp {s s'} : (todos dev n).evStep (.inp p v) s s' ↔
    p = port n "enq" ∧ ∃ t : Todo, v = ⟨_, t⟩ ∧ (∀ x ∈ s, x.Passes dev t) ∧ s' = s ++ [t] := by
  simp [todos, PortList.Fires]

@[simp] theorem todos_out {s s'} : (todos dev n).evStep (.out p v) s s' ↔
    (p = port n "deq" ∧ ∃ t : Todo, v = ⟨_, t⟩ ∧ s = t :: s') ∨
    (p = port n "first" ∧ ∃ t : Todo, v = ⟨_, t⟩ ∧ (∃ l, s = t :: l) ∧ s' = s) := by
  simp only [todos, primN_out, PortList.Fires]
  split <;> simp_all

@[simp] theorem todos_owns_inp : (todos dev n).owns (.inp p) = decide (p = port n "enq") := by
  simp [todos]

@[simp] theorem todos_owns_out :
    (todos dev n).owns (.out p) = decide (p = port n "deq" ∨ p = port n "first") := by
  simp [todos]

end Datasheets

/-! ## The design -/

namespace Pipeline

variable (dev : Word → Bool)

def Decodes (f : Fetched) (o : Issue) (t : Token) : Prop :=
  o.1 = (rs1 f.2, rs2 f.2, rd f.2) ∧ t = (f, o.2)

/-- Skip this address, and do nothing: a write to `x0`. -/
def Drops (t : Token) (pc : Word) (a : Todo) : Prop := pc = t.1.1 ∧ ∃ v, a = .write 0#5 v

/-- The instruction runs: it goes from `y.1` to `y.2`, and leaves `a` to do. -/
def Steps (t : Token) (y : Word × Word) (a : Todo) : Prop :=
  ∃ dec, decodeRV32I t.1.2 = some dec ∧ y = (t.1.1, (act t.1.1 t.2.1 t.2.2 dec).next) ∧
    (act t.1.1 t.2.1 t.2.2 dec).Leaves a

def Execs (t : Token) (y : Word × Word) (a : Todo) : Prop := Steps t y a ∧ a.loads dev = none

def Loads (t : Token) (y : Word × Word) (z : Todo × DMemReq) : Prop :=
  Steps t y z.1 ∧ (∃ r, z.1 = .mem z.2 r) ∧ (z.1.loads dev).isSome

def Retires (t : Todo) (w : BitVec 5 × Word) : Prop := t = .write w.1 w.2

def Loaded (t : Todo) (a : Word) (w : BitVec 5 × Word) : Prop :=
  (t.loads dev).isSome ∧ ∃ q r, t = .mem q r ∧ w = (r.rd, r.value a)

def Stores (t : Todo) (q : DMemReq) (w : BitVec 5 × Word) : Prop :=
  (t.stores dev).isSome ∧ (∃ r, t = .mem q r) ∧ w.1 = 0#5

def Asks (t : Todo) (q : DMemReq × Unit) : Prop := dev q.1.addr = true ∧ ∃ r, t = .mem q.1 r

def Finishes (t : Todo) (a : Unit × Word) (w : BitVec 5 × Word) : Prop :=
  ∃ q r, t = .mem q r ∧ w = (r.rd, r.value a.2)

/-- The parts, then the nodes: one for each rule but `fetch`, and two for `load`. -/
abbrev State := (Word × Word) × LoadBuffer Word × LoadBuffer DMemReq × Client DMemReq Unit Word ×
  (Regs × List (BitVec 5)) × List Token × List Todo ×
  (Option Fetched × Option Issue) × (Option Word × Option Todo) ×
  (Option (Word × Word) × Option Todo) × (Option (Word × Word) × Option (Todo × DMemReq)) ×
  (Option Todo × Option DMemReq) × Option Todo × (Option Todo × Option Word) ×
  (Option DMemReq × Option (BitVec 5 × Word)) × Option Todo × (Option Todo × Option (Unit × Word))

abbrev body : Module String State :=
  (pcUnit "p").product <| (loader Word id "ib").product <| (loader DMemReq Prod.snd "db").product <|
  (client DMemReq Unit Word "mm").product <| (boardRegs "x").product <| (fifo Token "d").product <|
  (todos dev "e").product <|
  (joinNode Decodes "decode").product <| (forkNode Drops "drop").product <|
  (forkNode (Execs dev) "exec").product <| (forkNode (Loads dev) "load").product <|
  (splitNode Todo DMemReq "load2").product <| (relNode Retires "retire").product <|
  (joinNode (Loaded dev) "loaded").product <| (forkNode (Stores dev) "store").product <|
  (relNode (Asks dev) "device").product <| joinNode Finishes "finish"

abbrev bodyCM : CM String :=
  CM.sum (pcUnit "p").owns CM.readsBeforeWrite <|
  CM.sum (loader Word id "ib").owns CM.readsBeforeWrite <|
  CM.sum (loader DMemReq Prod.snd "db").owns CM.readsBeforeWrite <|
  CM.sum (client DMemReq Unit Word "mm").owns CM.readsBeforeWrite <|
  CM.sum (boardRegs "x").owns CM.readsBeforeWrite <|
  CM.sum (fifo Token "d").owns CM.readsBeforeWrite <|
  CM.sum (todos dev "e").owns CM.readsBeforeWrite CM.top

instance : DecidableRel (bodyCM dev) := by
  repeat' first | refine CM.decidableSum ?_ ?_ | infer_instance

def fetch : Action String := [⟨port "p" "guess", port "ib" "send"⟩]

def decode : Action String :=
  [⟨port "ib" "recv", port "decode" "in0"⟩, ⟨port "x" "rd", port "decode" "in1"⟩,
    ⟨port "decode" "out", port "d" "enq"⟩]

def drop : Action String :=
  [⟨port "d" "deq", port "drop" "in"⟩, ⟨port "drop" "fst", port "p" "skip"⟩,
    ⟨port "drop" "snd", port "e" "enq"⟩]

def exec : Action String :=
  [⟨port "d" "deq", port "exec" "in"⟩, ⟨port "exec" "fst", port "p" "run"⟩,
    ⟨port "exec" "snd", port "e" "enq"⟩]

def load : Action String :=
  [⟨port "d" "deq", port "load" "in"⟩, ⟨port "load" "fst", port "p" "run"⟩,
    ⟨port "load" "snd", port "load2" "in"⟩, ⟨port "load2" "fst", port "e" "enq"⟩,
    ⟨port "load2" "snd", port "db" "send"⟩]

def retire : Action String :=
  [⟨port "e" "deq", port "retire" "in"⟩, ⟨port "retire" "out", port "x" "wr"⟩]

def loaded : Action String :=
  [⟨port "e" "deq", port "loaded" "in0"⟩, ⟨port "db" "recv", port "loaded" "in1"⟩,
    ⟨port "loaded" "out", port "x" "wr"⟩]

def store : Action String :=
  [⟨port "e" "deq", port "store" "in"⟩, ⟨port "store" "fst", port "db" "send"⟩,
    ⟨port "store" "snd", port "x" "wr"⟩]

def device : Action String :=
  [⟨port "e" "first", port "device" "in"⟩, ⟨port "device" "out", port "mm" "send"⟩]

def finish : Action String :=
  [⟨port "e" "deq", port "finish" "in0"⟩, ⟨port "mm" "recv", port "finish" "in1"⟩,
    ⟨port "finish" "out", port "x" "wr"⟩]

/-- The ports of the processor, with the names of the spec. -/
def pipeline : Design String State where
  body := body dev
  cm := bodyCM dev
  rules := [fetch, decode, drop, exec, load, retire, loaded, store, device, finish]
  ins := [(↑"ibus_resp", ⟨[], some (port "ib" "resp")⟩), (↑"dbus_resp", ⟨[], some (port "db" "resp")⟩),
    (↑"mmio_resp", ⟨[], some (port "mm" "resp")⟩)]
  outs := [(↑"ibus_req", ⟨[], some (port "ib" "req")⟩), (↑"dbus_req", ⟨[], some (port "db" "req")⟩),
    (↑"mmio_req", ⟨[], some (port "mm" "req")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-- A state with empty nodes. -/
abbrev st (p : Word × Word) (ib : LoadBuffer Word) (db : LoadBuffer DMemReq)
    (mm : Client DMemReq Unit Word) (x : Regs × List (BitVec 5)) (d : List Token) (e : List Todo) :
    State :=
  (p, ib, db, mm, x, d, e, (none, none), (none, none), (none, none), (none, none), (none, none),
    none, (none, none), (none, none), none, (none, none))

/-! ## What each rule does -/

variable {dev : Word → Bool} {p : Word × Word} {ib : LoadBuffer Word} {db : LoadBuffer DMemReq}
  {mm : Client DMemReq Unit Word} {x : Regs × List (BitVec 5)} {d : List Token} {e : List Todo}
  {s' : State}

/-- Send each call to its part.  `simp` alone can do it, but it takes ten times longer. -/
macro "route" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [fireEv_sum, fireEv_top, fireEv_nil, fireEv_single, evStep_product,
  Ev.ref,
  pcUnit_owns_inp, pcUnit_owns_out, loader_owns_inp, loader_owns_out, client_owns_inp,
  client_owns_out, boardRegs_owns_inp, boardRegs_owns_out, fifo_owns_inp, fifo_owns_out,
  todos_owns_inp, todos_owns_out, joinNode_owns_inp, joinNode_owns_out, forkNode_owns_inp,
  forkNode_owns_out, relNode_owns_inp, relNode_owns_out, splitNode_owns_inp, splitNode_owns_out,
  List.filter_cons, List.filter_nil, port, InternalPort.mk.injEq, InstIdent.internal.injEq,
  String.reduceEq, reduceCtorEq, and_false, false_and, and_self, or_false, or_true, or_self, false_or,
  true_or, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false] $[$loc]?)

/-- Ask the datasheets what a rule does.  `ds` are the relations of its nodes. -/
macro "fire_rule" a:ident s:ident "[" ds:ident,* "]" : tactic => `(tactic| (
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := $s
  simp only [fire, $a:ident, Action.events, exists_vals_succ, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.length_cons, List.length_nil, List.length_eq_zero_iff, exists_eq_left, Nat.zero_add]
  route
  simp [-Sigma.exists, -Sigma.mk.injEq]
  try simp
  first
    | (constructor <;> intro h <;> first
        | grind [$[$ds:ident],*] | aesop (add norm simp [$[$ds:ident],*]))
    | grind [$[$ds:ident],*]))

theorem fetch_fire : (body dev).fire (bodyCM dev) fetch (st p ib db mm x d e) s' ↔
    s' = st (p.1 + 4#32, p.2) (ib.ask p.1 (some p.1)) db mm x d e := by
  fire_rule fetch s' [loads_word]

theorem decode_fire : (body dev).fire (bodyCM dev) decode (st p ib db mm x d e) s' ↔
    ∃ f l, ib.kept = f :: l ∧ (∀ r ∈ x.2, r = 0#5 ∨ r ≠ rs1 f.2 ∧ r ≠ rs2 f.2) ∧
      s' = st p { ib with kept := l } db mm (x.1, x.2 ++ [rd f.2])
        (d ++ [(f, readReg x.1 (rs1 f.2), readReg x.1 (rs2 f.2))]) e := by
  fire_rule decode s' [Decodes]

theorem drop_fire : (body dev).fire (bodyCM dev) drop (st p ib db mm x d e) s' ↔
    ∃ t d' v, d = t :: d' ∧ t.1.1 ≠ p.2 ∧
      s' = st p ib db mm x d' (e ++ [.write 0#5 v]) := by
  fire_rule drop s' [Drops, Todo.Passes, Todo.loads]

theorem exec_fire : (body dev).fire (bodyCM dev) exec (st p ib db mm x d e) s' ↔
    ∃ t d' next a, d = t :: d' ∧ Execs dev t (p.2, next) a ∧ (∀ y ∈ e, y.Passes dev a) ∧
      s' = st (if next = p.2 + 4#32 then p.1 else next, next) ib db mm x d' (e ++ [a]) := by
  fire_rule exec s' [Execs, Steps]

theorem load_fire : (body dev).fire (bodyCM dev) load (st p ib db mm x d e) s' ↔
    ∃ t d' next a q, d = t :: d' ∧ Loads dev t (p.2, next) (a, q) ∧ (∀ y ∈ e, y.Passes dev a) ∧
      s' = st (if next = p.2 + 4#32 then p.1 else next, next) ib (db.ask q (Request.loads q)) mm x d'
        (e ++ [a]) := by
  fire_rule load s' [Loads, Steps]

theorem retire_fire : (body dev).fire (bodyCM dev) retire (st p ib db mm x d e) s' ↔
    ∃ r v e' m l, e = .write r v :: e' ∧ x.2 = m :: l ∧
      s' = st p ib db mm (writeReg x.1 r v, l) d e' := by
  fire_rule retire s' [Retires]

theorem loaded_fire : (body dev).fire (bodyCM dev) loaded (st p ib db mm x d e) s' ↔
    ∃ q r e' y k m l, e = .mem q r :: e' ∧ ((Todo.mem q r).loads dev).isSome ∧
      db.kept = y :: k ∧ x.2 = m :: l ∧
      s' = st p ib { db with kept := k } mm (writeReg x.1 r.rd (r.value y.2), l) d e' := by
  fire_rule loaded s' [Loaded]

theorem store_fire : (body dev).fire (bodyCM dev) store (st p ib db mm x d e) s' ↔
    ∃ q r e' m l, e = .mem q r :: e' ∧ ((Todo.mem q r).stores dev).isSome ∧ x.2 = m :: l ∧
      s' = st p ib (db.ask q (Request.loads q)) mm (x.1, l) d e' := by
  fire_rule store s' [Stores, writeReg_zero]

theorem device_fire : (body dev).fire (bodyCM dev) device (st p ib db mm x d e) s' ↔
    ∃ q r e', e = .mem q r :: e' ∧ dev q.addr = true ∧ mm = .idle ∧
      s' = st p ib db (.asked q ()) x d e := by
  fire_rule device s' [Asks]

theorem finish_fire : (body dev).fire (bodyCM dev) finish (st p ib db mm x d e) s' ↔
    ∃ q r e' w m l, e = .mem q r :: e' ∧ mm = .answered () w ∧ x.2 = m :: l ∧
      s' = st p ib db .idle (writeReg x.1 r.rd (r.value w), l) d e' := by
  fire_rule finish s' [Finishes]

/-! ## The ports -/

theorem pipeline_inp {q v} : (pipeline dev).toModule.evStep (.inp q v) (st p ib db mm x d e) s' ↔
    PortList.Fires q v (st p ib db mm x d e) s'
      [(↑"ibus_resp", ⟨Word, fun _ w s' => ∃ a l, ib.due = a :: l ∧ s' = st p
          { ib with due := l, kept := ib.kept ++ (a.map (·, w)).toList } db mm x d e⟩),
        (↑"dbus_resp", ⟨Word, fun _ w s' => ∃ a l, db.due = a :: l ∧ s' = st p ib
          { db with due := l, kept := db.kept ++ (a.map (·, w)).toList } mm x d e⟩),
        (↑"mmio_resp", ⟨Word, fun _ w s' => mm = .waiting () ∧
          s' = st p ib db (.answered () w) x d e⟩)] := by
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := s'
  simp only [PortList.Fires]
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "ib" "resp") (by simp [pipeline])]
    simp only [pipeline]
    route
    simp
    grind
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "db" "resp")
      (by simp [pipeline, lookup_cons_ite])]
    simp only [pipeline]
    route
    simp
    grind
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_inp (q := port "mm" "resp")
      (by simp [pipeline, lookup_cons_ite])]
    simp only [pipeline]
    route
    simp
    grind
  · have h : (pipeline dev).ins.lookup q = none := by simp_all [pipeline, lookup_cons_ite]
    simp [Design.toModule, evStep_withPorts_inp_none h]

theorem pipeline_out {q v} : (pipeline dev).toModule.evStep (.out q v) (st p ib db mm x d e) s' ↔
    PortList.Fires q v (st p ib db mm x d e) s'
      [(↑"ibus_req", ⟨Word, fun _ a s' => ∃ b, ib.Send a b ∧ s' = st p b db mm x d e⟩),
        (↑"dbus_req", ⟨DMemReq, fun _ q s' => ∃ b, db.Send q b ∧ s' = st p ib b mm x d e⟩),
        (↑"mmio_req", ⟨DMemReq, fun _ q s' => mm = .asked q () ∧
          s' = st p ib db (.waiting ()) x d e⟩)] := by
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀⟩ := s'
  simp only [PortList.Fires]
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "ib" "req") (by simp [pipeline])]
    simp only [pipeline]
    route
    simp
    grind
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "db" "req")
      (by simp [pipeline, lookup_cons_ite])]
    simp only [pipeline]
    route
    simp
    grind
  split
  · subst q
    rw [Design.toModule, evStep_withPorts_leftover_out (q := port "mm" "req")
      (by simp [pipeline, lookup_cons_ite])]
    simp only [pipeline]
    route
    simp
    grind
  · have h : (pipeline dev).outs.lookup q = none := by simp_all [pipeline, lookup_cons_ite]
    simp [Design.toModule, evStep_withPorts_out_none h]

theorem pipeline_internals : (pipeline dev).toModule.internals =
    (pipeline dev).rules.map ((body dev).fire (bodyCM dev)) := by
  simp only [Design.toModule, withPorts_internals, pipeline, List.map_cons, List.map_nil, fireM_single]
  rfl

end Pipeline

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_inp
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_out
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_internals
