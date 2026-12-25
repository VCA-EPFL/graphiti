/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Core
import Graphiti.Projects.AtomicActions.Examples.Rv32.Spec

/-!
# Example: a pipelined processor for RV32I

Fetch, decode, execute, commit, with queues in between.  It predicts the next address, and an
instruction gets its operands from the ones before it, as soon as they are computed.

```
rule fetch;  ib.send(p.guess);                                                     endrule
rule decode; let (pc, i) <- ib.recv;  let v <- x.rd(registers i, rd i);
             p.come(pc);  d.enq(does(pc, v, i));                                   endrule
rule lose;   let f <- ib.recv;  p.lose(f);                                         endrule

rule drop;   d.deq;  p.skip;  x.skip;                                              endrule
rule exec;   if d.deq is not a load:       p.run(next);  x.fill(word);  e.enq(todo);             endrule
rule load;   if d.deq is the load q:       p.run(next);  x.fill(word);  e.enq(todo);  db.send(q); endrule

rule retire; if e.deq is done f:           let w <- x.first;  x.wr(f w);           endrule
rule loaded; if e.deq is a load:           let w <- db.recv;  x.wr(value w);       endrule
rule store;  if e.deq is a store:          let w <- x.first;  db.send(store of w);  x.wr(_);     endrule
rule device; if e.first is for a device:   let w <- x.first;  mm.send(request with w);           endrule
rule finish; let w <- mm.recv;  x.wr(value w);  e.deq;                             endrule
```

- `p`, the program counter: `want` is the address of the next instruction to run.  `come`
  tells it the addresses of the instructions in `d`; `run` and `skip` say if the oldest one is
  the wanted one.  `guess` is **any address**: a good circuit gives a likely one, and nothing
  else depends on it.  Any fetched instruction may be lost (`lose`): the circuit does this for
  those that it knows to be on a wrong path.
- `ib` and `db` are the ports to the memories, with any number of requests in flight; `mm` is
  the port to the devices, with one.
- `x`, the registers and the writes in flight.  `rd` announces a write; `fill` keeps one word
  for it, and says if this is the value; `first` shows the oldest word, and `wr` does the oldest
  write.  `rd` answers with the value of the last write to the register, and waits if it is not
  known.
- `d` holds decoded instructions, and `e` what is left to do for those that ran.  `e` refuses
  a load while it holds a store to the same address.
- The word that `x` keeps may be half done: `e` says what to do with it at commit.  So a shift
  can take two stages, and so does the word of a store, which moves to its bytes at commit.

`d` holds what an instruction **does**: its result, its next address, its request.  A rule has
no clock, so the design does not say when this is computed.  The circuit keeps the operands in
`d`, and computes the result in the next cycle.

A load is sent before the older instructions commit.  If it is for a device, the answer of the
memory is dropped, and the request to the device leaves at commit, in order, as the stores do.

This file says what each rule does; `Pipeline/Correct.lean` proves the processor,
`Pipeline/Cases.lean` shows that it does run several instructions at a time, and
`Pipeline/RTL.lean` proves its netlist.
-/

open Batteries (AssocList)

namespace Graphiti.AtomicActions.Rv32

open Module
open RTLIL.GeneralizedRV32ISpec

/-! ## Values -/

/-- Is it a branch or a store?  Three bits of the opcode tell it. -/
def noRd (insn : Word) : Bool := insn.getLsbD 5 && !insn.getLsbD 4 && !insn.getLsbD 2

/-- The register that an instruction writes.  Branches and stores write `x0`. -/
def rd (insn : Word) : BitVec 5 := if noRd insn then 0#5 else insn.extractLsb' 7 5

/-- The data of a load means nothing. -/
def clean (q : DMemReq) : DMemReq := if q.we then q else { q with wdata := 0#32 }

/-- Which bytes of the answer of the memory to take. -/
structure Dest where
  funct3 : BitVec 3
  off : BitVec 2

/-- What an instruction does.  A branch has no value to write.  The register to write is not
here: the scoreboard has it. -/
inductive Op where
  | jump (next : Word)
  | write (next : Word) (v : Word)
  | mem (next : Word) (q : DMemReq) (r : Dest)

def Act.op : RV32IInsn → Act → Op
  | .branch .., .write next _ _ => .jump next
  | _, .write next _ v => .write next v
  | _, .mem q p => .mem p.next (clean q) ⟨p.funct3, p.off⟩

@[simp] theorem Act.op_mem {dec q p} : (Act.mem q p).op dec = .mem p.next (clean q) ⟨p.funct3, p.off⟩ := by
  cases dec <;> rfl

/-- A decoded instruction with its operands, as what it does; `none` if it is illegal. -/
abbrev Token := Option Op

def does (pc v₁ v₂ i : Word) : Token :=
  (decodeRV32I i).map fun dec => (act pc v₁ v₂ dec).op dec

def Dest.value (r : Dest) (w : Word) : Word := (Pend.mk 0#32 0#5 r.funct3 r.off).value w

/-- What is left to do for an instruction that ran: `f`, with the word that `x` keeps, or a
request.  The word of a store is not in `q`: `x` has it. -/
inductive Todo where
  | done (f : Word → Word)
  | mem (q : DMemReq) (r : Dest)

/-- The request `q`, with the word `w` in its bytes. -/
def Dest.send (r : Dest) (q : DMemReq) (w : Word) : DMemReq :=
  { q with wdata := w <<< (shift r.funct3 r.off).toNat }

@[simp] theorem Dest.send_addr {r : Dest} {q w} : (r.send q w).addr = q.addr := rfl
@[simp] theorem Dest.send_we {r : Dest} {q w} : (r.send q w).we = q.we := rfl

/-- The address, for a load whose answer is kept: not one of a device. -/
def early (dev : Word → Bool) (q : DMemReq) : Option Word :=
  if q.we || dev q.addr then none else some q.addr

namespace Todo

variable (dev : Word → Bool)

def loads : Todo → Option Word
  | mem q _ => early dev q
  | done _ => none

/-- The address, for a store to the memory. -/
def stores : Todo → Option Word
  | mem q _ => if q.we && !dev q.addr then some q.addr else none
  | done _ => none

/-- `t` may go to the memory before `s`, which is older. -/
def Passes (s t : Todo) : Prop := ∀ a, t.loads dev = some a → s.stores dev ≠ some a

end Todo

/-- A write in flight: the register, and the value if it is known. -/
abbrev Write := BitVec 5 × Option Word

/-- The word that `x` keeps for an instruction that ran.  `known`: it is the value to write. -/
structure Held where
  known : Bool
  word : Word

def Held.value (h : Held) : Option Word := if h.known then some h.word else none

/-- The register to write, and the word. -/
abbrev Entry := BitVec 5 × Held

def Entry.write (m : Entry) : Write := (m.1, m.2.value)

/-- The registers after the writes `ms`, where they are known.  `f` are those before. -/
def look (f : BitVec 5 → Option Word) : List Write → BitVec 5 → Option Word
  | [] => f
  | (r, o) :: ms => look (fun a => if a = r ∧ a ≠ 0#5 then o else f a) ms

/-! ## The parts -/

/-- `want`, and the addresses of the instructions that are coming. -/
def pcUnit (n : String) : Module String (Word × List Word) :=
  primN
    [(port n "come", ⟨Word, fun s pc s' => s' = (s.1, s.2 ++ [pc])⟩),
      (port n "run", ⟨Word, fun s next s' => ∃ l, s.2 = s.1 :: l ∧ s' = (next, l)⟩),
      (port n "skip", ⟨Unit, fun s _ s' => ∃ pc l, s.2 = pc :: l ∧ pc ≠ s.1 ∧ s' = (s.1, l)⟩),
      (port n "lose", ⟨Fetched, fun s _ s' => s' = s⟩)]
    [(port n "guess", ⟨Word, fun s _ s' => s' = s⟩)]
    (· = (0#32, []))

/-- A port to a memory.  The state is that of a `LoadBuffer`, but here `kept` is a queue:
`recv` takes the oldest answer, and shows `view` of its address and its word.  `keep` is the
address of a request whose answer is kept. -/
def loader {Q : Type} (keep : Q → Option Word) {A : Type} (view : Word × Word → A) (n : String) :
    Module String (LoadBuffer Q) :=
  primN
    [(port n "send", ⟨Q, fun s q s' => s' = s.ask q (keep q)⟩),
      (port n "resp", ⟨Word, fun s w s' => ∃ d l, s.due = d :: l ∧
        s' = { s with due := l, kept := s.kept ++ (d.map (·, w)).toList }⟩)]
    [(port n "req", ⟨Q, fun s q s' => s.Send q s'⟩),
      (port n "recv", ⟨A, fun s a s' => ∃ x l, s.kept = x :: l ∧ a = view x ∧
        s' = { s with kept := l }⟩)]
    (· = {})

/-- The question to the registers: two to read, if they are needed, and one to write later. -/
abbrev Ask := Option (BitVec 5) × Option (BitVec 5) × BitVec 5

/-- The question, and the two words. -/
abbrev Issue := Ask × (Word × Word)

/-- The registers, the words of the instructions that ran, and the registers that the others
will write; the oldest first. -/
abbrev Board := Regs × List Entry × List (BitVec 5)

/-- The writes in flight. -/
def Board.writes (s : Board) : List Write := s.2.1.map Entry.write ++ s.2.2.map (·, none)

def Board.Reads (s : Board) (q : Option (BitVec 5)) (v : Word) : Prop :=
  ∀ r, q = some r → look (fun a => some (readReg s.1 a)) s.writes r = some v

def boardRegs (n : String) : Module String Board :=
  primN
    [(port n "wr", ⟨Word, fun s w s' => ∃ m l, s.2.1 = m :: l ∧ s' = (writeReg s.1 m.1 w, l, s.2.2)⟩),
      (port n "fill", ⟨Held, fun s o s' => ∃ r l, s.2.2 = r :: l ∧
        s' = (s.1, s.2.1 ++ [(r, o)], l)⟩),
      (port n "skip", ⟨Unit, fun s _ s' => ∃ r l, s.2.2 = r :: l ∧ s' = (s.1, s.2.1, l)⟩)]
    [(port n "rd", ⟨Issue, fun s o s' => s.Reads o.1.1 o.2.1 ∧ s.Reads o.1.2.1 o.2.2 ∧
        s' = (s.1, s.2.1, s.2.2 ++ [o.1.2.2])⟩),
      (port n "first", ⟨Word, fun s w s' => (∃ m l, s.2.1 = m :: l ∧ w = m.2.word) ∧ s' = s⟩)]
    fun s => defaultInitRegs s.1 ∧ s.2 = ([], [])

/-- What is left to do, the oldest first. -/
def todos (dev : Word → Bool) (n : String) : Module String (List Todo) :=
  primN [(port n "enq", ⟨Todo, fun s t s' => (∀ x ∈ s, x.Passes dev t) ∧ s' = s ++ [t]⟩)]
    [(port n "deq", ⟨Todo, fun s t s' => s = t :: s'⟩),
      (port n "first", ⟨Todo, fun s t s' => (∃ l, s = t :: l) ∧ s' = s⟩)] (· = [])

section Datasheets

variable {n : String} {p : InternalPort String} {v : Σ T : Type, T}

@[simp] theorem pcUnit_inp {s s'} : (pcUnit n).evStep (.inp p v) s s' ↔
    (p = port n "come" ∧ ∃ x : Word, v = ⟨_, x⟩ ∧ s' = (s.1, s.2 ++ [x])) ∨
    (p = port n "run" ∧ ∃ x : Word, v = ⟨_, x⟩ ∧ ∃ l, s.2 = s.1 :: l ∧ s' = (x, l)) ∨
    (p = port n "skip" ∧ ∃ x : Unit, v = ⟨_, x⟩ ∧ ∃ pc l, s.2 = pc :: l ∧ pc ≠ s.1 ∧
      s' = (s.1, l)) ∨
    (p = port n "lose" ∧ ∃ x : Fetched, v = ⟨_, x⟩ ∧ s' = s) := by
  simp only [pcUnit, primN_inp, PortList.Fires]
  split
  · simp_all
  split
  · simp_all
  split <;> simp_all

@[simp] theorem pcUnit_out {s s'} : (pcUnit n).evStep (.out p v) s s' ↔
    p = port n "guess" ∧ (∃ a : Word, v = ⟨_, a⟩) ∧ s' = s := by
  simp [pcUnit, PortList.Fires]

@[simp] theorem pcUnit_owns_inp : (pcUnit n).owns (.inp p) =
    decide (p = port n "come" ∨ p = port n "run" ∨ p = port n "skip" ∨ p = port n "lose") := by
  simp [pcUnit]

@[simp] theorem pcUnit_owns_out : (pcUnit n).owns (.out p) = decide (p = port n "guess") := by
  simp [pcUnit]

variable {Q A : Type} {keep : Q → Option Word} {view : Word × Word → A}

@[simp] theorem loader_inp {s s'} : (loader keep view n).evStep (.inp p v) s s' ↔
    (p = port n "send" ∧ ∃ q : Q, v = ⟨_, q⟩ ∧ s' = s.ask q (keep q)) ∨
    (p = port n "resp" ∧ ∃ w : Word, v = ⟨_, w⟩ ∧ ∃ d l, s.due = d :: l ∧
      s' = { s with due := l, kept := s.kept ++ (d.map (·, w)).toList }) := by
  simp only [loader, primN_inp, PortList.Fires]
  split <;> simp_all

@[simp] theorem loader_out {s s'} : (loader keep view n).evStep (.out p v) s s' ↔
    (p = port n "req" ∧ ∃ q : Q, v = ⟨_, q⟩ ∧ s.Send q s') ∨
    (p = port n "recv" ∧ ∃ a : A, v = ⟨_, a⟩ ∧ ∃ x l, s.kept = x :: l ∧ a = view x ∧
      s' = { s with kept := l }) := by
  simp only [loader, primN_out, PortList.Fires]
  split <;> simp_all

@[simp] theorem loader_owns_inp :
    (loader keep view n).owns (.inp p) = decide (p = port n "send" ∨ p = port n "resp") := by
  simp [loader]

@[simp] theorem loader_owns_out :
    (loader keep view n).owns (.out p) = decide (p = port n "req" ∨ p = port n "recv") := by
  simp [loader]

@[simp] theorem boardRegs_inp {s s'} : (boardRegs n).evStep (.inp p v) s s' ↔
    (p = port n "wr" ∧ ∃ w : Word, v = ⟨_, w⟩ ∧ ∃ m l, s.2.1 = m :: l ∧
      s' = (writeReg s.1 m.1 w, l, s.2.2)) ∨
    (p = port n "fill" ∧ ∃ o : Held, v = ⟨_, o⟩ ∧ ∃ r l, s.2.2 = r :: l ∧
      s' = (s.1, s.2.1 ++ [(r, o)], l)) ∨
    (p = port n "skip" ∧ ∃ x : Unit, v = ⟨_, x⟩ ∧ ∃ r l, s.2.2 = r :: l ∧
      s' = (s.1, s.2.1, l)) := by
  simp only [boardRegs, primN_inp, PortList.Fires]
  split
  · simp_all
  split <;> simp_all

@[simp] theorem boardRegs_out {s s'} : (boardRegs n).evStep (.out p v) s s' ↔
    (p = port n "rd" ∧ ∃ o : Issue, v = ⟨_, o⟩ ∧ s.Reads o.1.1 o.2.1 ∧ s.Reads o.1.2.1 o.2.2 ∧
      s' = (s.1, s.2.1, s.2.2 ++ [o.1.2.2])) ∨
    (p = port n "first" ∧ ∃ w : Word, v = ⟨_, w⟩ ∧ (∃ m l, s.2.1 = m :: l ∧ w = m.2.word) ∧ s' = s) := by
  simp only [boardRegs, primN_out, PortList.Fires]
  split <;> simp_all

@[simp] theorem boardRegs_owns_inp : (boardRegs n).owns (.inp p) =
    decide (p = port n "wr" ∨ p = port n "fill" ∨ p = port n "skip") := by
  simp [boardRegs]

@[simp] theorem boardRegs_owns_out :
    (boardRegs n).owns (.out p) = decide (p = port n "rd" ∨ p = port n "first") := by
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

/-- What an instruction does depends on no other registers than those in `q`. -/
def Enough (i : Word) (q : Ask) : Prop :=
  (q.1 = some (rs1 i) ∨ ∀ pc v v' w, does pc v w i = does pc v' w i) ∧
  (q.2.1 = some (rs2 i) ∨ ∀ pc v w w', does pc v w i = does pc v w' i) ∧ q.2.2 = rd i

def Decodes (f : Fetched) (o : Issue) (z : Word × Token) : Prop :=
  Enough f.2 o.1 ∧ z = (f.1, does f.1 o.2.1 o.2.2 f.2)

/-- The instruction runs: the next address and the word to keep are in `y`, and `a` is left to
do.  A branch writes `x0`, so any word will do. -/
def Steps : Token → Word × Held → Todo → Prop
  | some (.jump next), y, a => y.1 = next ∧ ∃ f, a = .done f
  | some (.write next v), y, a => y.1 = next ∧ ∃ f, a = .done f ∧ f y.2.word = v ∧
      (y.2.known → y.2.word = v)
  | some (.mem next q r), y, a => y.1 = next ∧ y.2.known = false ∧
      ∃ q', clean (r.send q' y.2.word) = q ∧ a = .mem q' r
  | none, _, _ => False

/-- `a` is a load, and `q` asks for the same. -/
def Todo.IsLoad (a : Todo) (q : DMemReq) : Prop := q.we = false ∧ ∃ q' r, a = .mem q' r ∧ clean q = clean q'

def Execs (t : Token) (y : Word × Held) (a : Todo) : Prop := Steps t y a ∧ ∀ q, ¬ Todo.IsLoad a q

def Loads (t : Token) (y : Word × Held) (z : Todo × DMemReq) : Prop :=
  Steps t y z.1 ∧ Todo.IsLoad z.1 z.2

def Drops (_ : Token) (_ _ : Unit) : Prop := True

def Retires (t : Todo) (b w : Word) : Prop := ∃ f, t = .done f ∧ w = f b

def Loaded (t : Todo) (a w : Word) : Prop :=
  (t.loads dev).isSome ∧ ∃ q r, t = .mem q r ∧ w = r.value a

def Stores (t : Todo) (b : Word) (z : DMemReq × Word) : Prop :=
  (t.stores dev).isSome ∧ ∃ q r, t = .mem q r ∧ z.1 = r.send q b

def Asks (t : Todo) (b : Word) (z : DMemReq × Unit) : Prop :=
  ∃ q r, t = .mem q r ∧ dev q.addr = true ∧ z.1 = r.send q b

def Finishes (t : Todo) (a : Unit × Word) (w : Word) : Prop := ∃ q r, t = .mem q r ∧ w = r.value a.2

/-- The parts, then the nodes: one for each rule but `fetch`, and those that split a pair. -/
abbrev State := (Word × List Word) × LoadBuffer Word × LoadBuffer DMemReq × Client DMemReq Unit Word ×
  Board × List Token × List Todo ×
  (Option Fetched × Option Issue) × (Option Word × Option Token) × (Option Unit × Option Unit) ×
  (Option (Word × Held) × Option Todo) × (Option Word × Option Held) ×
  (Option (Word × Held) × Option (Todo × DMemReq)) × (Option Word × Option Held) ×
  (Option Todo × Option DMemReq) × (Option Todo × Option Word) × (Option Todo × Option Word) ×
  (Option Todo × Option Word) × (Option DMemReq × Option Word) × (Option Todo × Option Word) ×
  (Option Todo × Option (Unit × Word))

abbrev body : Module String State :=
  (pcUnit "p").product <| (loader some id "ib").product <| (loader (early dev) Prod.snd "db").product <|
  (client DMemReq Unit Word "mm").product <| (boardRegs "x").product <| (fifo Token "d").product <|
  (todos dev "e").product <|
  (joinNode Decodes "decode").product <| (splitNode Word Token "decode2").product <|
  (forkNode Drops "drop").product <| (forkNode Execs "exec").product <|
  (splitNode Word Held "exec2").product <| (forkNode Loads "load").product <|
  (splitNode Word Held "load2").product <| (splitNode Todo DMemReq "load3").product <|
  (joinNode Retires "retire").product <| (joinNode (Loaded dev) "loaded").product <|
  (joinNode (Stores dev) "store").product <| (splitNode DMemReq Word "store2").product <|
  (joinNode (Asks dev) "device").product <|
  joinNode Finishes "finish"

abbrev bodyCM : CM String :=
  CM.sum (pcUnit "p").owns CM.readsBeforeWrite <|
  CM.sum (loader some id "ib").owns CM.readsBeforeWrite <|
  CM.sum (loader (early dev) Prod.snd "db").owns CM.readsBeforeWrite <|
  CM.sum (client DMemReq Unit Word "mm").owns CM.readsBeforeWrite <|
  CM.sum (boardRegs "x").owns CM.readsBeforeWrite <|
  CM.sum (fifo Token "d").owns CM.readsBeforeWrite <|
  CM.sum (todos dev "e").owns CM.readsBeforeWrite CM.top

instance : DecidableRel (bodyCM dev) := by
  repeat' first | refine CM.decidableSum ?_ ?_ | infer_instance

def fetch : Action String := [⟨port "p" "guess", port "ib" "send"⟩]

def decode : Action String :=
  [⟨port "ib" "recv", port "decode" "in0"⟩, ⟨port "x" "rd", port "decode" "in1"⟩,
    ⟨port "decode" "out", port "decode2" "in"⟩, ⟨port "decode2" "fst", port "p" "come"⟩,
    ⟨port "decode2" "snd", port "d" "enq"⟩]

def lose : Action String := [⟨port "ib" "recv", port "p" "lose"⟩]

def drop : Action String :=
  [⟨port "d" "deq", port "drop" "in"⟩, ⟨port "drop" "fst", port "p" "skip"⟩,
    ⟨port "drop" "snd", port "x" "skip"⟩]

def exec : Action String :=
  [⟨port "d" "deq", port "exec" "in"⟩, ⟨port "exec" "fst", port "exec2" "in"⟩,
    ⟨port "exec2" "fst", port "p" "run"⟩, ⟨port "exec2" "snd", port "x" "fill"⟩,
    ⟨port "exec" "snd", port "e" "enq"⟩]

def load : Action String :=
  [⟨port "d" "deq", port "load" "in"⟩, ⟨port "load" "fst", port "load2" "in"⟩,
    ⟨port "load2" "fst", port "p" "run"⟩, ⟨port "load2" "snd", port "x" "fill"⟩,
    ⟨port "load" "snd", port "load3" "in"⟩, ⟨port "load3" "fst", port "e" "enq"⟩,
    ⟨port "load3" "snd", port "db" "send"⟩]

def retire : Action String :=
  [⟨port "e" "deq", port "retire" "in0"⟩, ⟨port "x" "first", port "retire" "in1"⟩,
    ⟨port "retire" "out", port "x" "wr"⟩]

def loaded : Action String :=
  [⟨port "e" "deq", port "loaded" "in0"⟩, ⟨port "db" "recv", port "loaded" "in1"⟩,
    ⟨port "loaded" "out", port "x" "wr"⟩]

def store : Action String :=
  [⟨port "e" "deq", port "store" "in0"⟩, ⟨port "x" "first", port "store" "in1"⟩,
    ⟨port "store" "out", port "store2" "in"⟩, ⟨port "store2" "fst", port "db" "send"⟩,
    ⟨port "store2" "snd", port "x" "wr"⟩]

def device : Action String :=
  [⟨port "e" "first", port "device" "in0"⟩, ⟨port "x" "first", port "device" "in1"⟩,
    ⟨port "device" "out", port "mm" "send"⟩]

def finish : Action String :=
  [⟨port "e" "deq", port "finish" "in0"⟩, ⟨port "mm" "recv", port "finish" "in1"⟩,
    ⟨port "finish" "out", port "x" "wr"⟩]

/-- The ports of the processor, with the names of the spec. -/
def pipeline : Design String State where
  body := body dev
  cm := bodyCM dev
  rules := [fetch, decode, lose, drop, exec, load, retire, loaded, store, device, finish]
  ins := [(↑"ibus_resp", ⟨[], some (port "ib" "resp")⟩), (↑"dbus_resp", ⟨[], some (port "db" "resp")⟩),
    (↑"mmio_resp", ⟨[], some (port "mm" "resp")⟩)]
  outs := [(↑"ibus_req", ⟨[], some (port "ib" "req")⟩), (↑"dbus_req", ⟨[], some (port "db" "req")⟩),
    (↑"mmio_req", ⟨[], some (port "mm" "req")⟩)]
  rules_order := by check_order
  ins_order := by check_order
  outs_order := by check_order

/-- A state with empty nodes. -/
abbrev st (p : Word × List Word) (ib : LoadBuffer Word) (db : LoadBuffer DMemReq)
    (mm : Client DMemReq Unit Word) (x : Board) (d : List Token) (e : List Todo) :
    State :=
  (p, ib, db, mm, x, d, e, (none, none), (none, none), (none, none), (none, none), (none, none),
    (none, none), (none, none), (none, none), (none, none), (none, none), (none, none), (none, none),
    (none, none), (none, none))

/-! ## What each rule does -/

variable {dev : Word → Bool} {p : Word × List Word} {ib : LoadBuffer Word} {db : LoadBuffer DMemReq}
  {mm : Client DMemReq Unit Word} {x : Board} {d : List Token} {e : List Todo}
  {s' : State}

/-- Send each call to its part.  `simp` alone can do it, but it takes ten times longer. -/
macro "route" loc:(Lean.Parser.Tactic.location)? : tactic => `(tactic| simp only [fireEv_sum, fireEv_top, fireEv_nil, fireEv_single, fireEv_out_inp, evStep_product,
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
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄⟩ := $s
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
    ∃ a, s' = st p (ib.ask a (some a)) db mm x d e := by
  fire_rule fetch s' []

theorem decode_fire : (body dev).fire (bodyCM dev) decode (st p ib db mm x d e) s' ↔
    ∃ f l q v₁ v₂, ib.kept = f :: l ∧ Enough f.2 q ∧ x.Reads q.1 v₁ ∧ x.Reads q.2.1 v₂ ∧
      s' = st (p.1, p.2 ++ [f.1]) { ib with kept := l } db mm (x.1, x.2.1, x.2.2 ++ [q.2.2])
        (d ++ [does f.1 v₁ v₂ f.2]) e := by
  fire_rule decode s' [Decodes]

theorem lose_fire : (body dev).fire (bodyCM dev) lose (st p ib db mm x d e) s' ↔
    ∃ f l, ib.kept = f :: l ∧ s' = st p { ib with kept := l } db mm x d e := by
  fire_rule lose s' []

theorem drop_fire : (body dev).fire (bodyCM dev) drop (st p ib db mm x d e) s' ↔
    ∃ t d' pc l r m, d = t :: d' ∧ p.2 = pc :: l ∧ pc ≠ p.1 ∧ x.2.2 = r :: m ∧
      s' = st (p.1, l) ib db mm (x.1, x.2.1, m) d' e := by
  fire_rule drop s' [Drops]

theorem exec_fire : (body dev).fire (bodyCM dev) exec (st p ib db mm x d e) s' ↔
    ∃ t d' l r m next o a, d = t :: d' ∧ p.2 = p.1 :: l ∧ x.2.2 = r :: m ∧ Execs t (next, o) a ∧
      (∀ y ∈ e, y.Passes dev a) ∧
      s' = st (next, l) ib db mm (x.1, x.2.1 ++ [(r, o)], m) d' (e ++ [a]) := by
  fire_rule exec s' []

theorem load_fire : (body dev).fire (bodyCM dev) load (st p ib db mm x d e) s' ↔
    ∃ t d' l r m next o a q, d = t :: d' ∧ p.2 = p.1 :: l ∧ x.2.2 = r :: m ∧
      Loads t (next, o) (a, q) ∧ (∀ y ∈ e, y.Passes dev a) ∧
      s' = st (next, l) ib (db.ask q (early dev q)) mm (x.1, x.2.1 ++ [(r, o)], m) d' (e ++ [a]) := by
  fire_rule load s' []

theorem retire_fire : (body dev).fire (bodyCM dev) retire (st p ib db mm x d e) s' ↔
    ∃ f e' m l, e = .done f :: e' ∧ x.2.1 = m :: l ∧
      s' = st p ib db mm (writeReg x.1 m.1 (f m.2.word), l, x.2.2) d e' := by
  fire_rule retire s' [Retires]

theorem loaded_fire : (body dev).fire (bodyCM dev) loaded (st p ib db mm x d e) s' ↔
    ∃ q r e' y k m l, e = .mem q r :: e' ∧ (early dev q).isSome ∧ db.kept = y :: k ∧
      x.2.1 = m :: l ∧ s' = st p ib { db with kept := k } mm
        (writeReg x.1 m.1 (r.value y.2), l, x.2.2) d e' := by
  fire_rule loaded s' [Loaded, Todo.loads]

theorem store_fire : (body dev).fire (bodyCM dev) store (st p ib db mm x d e) s' ↔
    ∃ q r e' m l w, e = .mem q r :: e' ∧ ((Todo.mem q r).stores dev).isSome ∧
      x.2.1 = m :: l ∧ s' = st p ib (db.ask (r.send q m.2.word) (early dev q)) mm
        (writeReg x.1 m.1 w, l, x.2.2) d e' := by
  fire_rule store s' [Stores]

theorem device_fire : (body dev).fire (bodyCM dev) device (st p ib db mm x d e) s' ↔
    ∃ q r e' m l, e = .mem q r :: e' ∧ dev q.addr = true ∧ mm = .idle ∧ x.2.1 = m :: l ∧
      s' = st p ib db (.asked (r.send q m.2.word) ()) x d e := by
  fire_rule device s' [Asks]

theorem finish_fire : (body dev).fire (bodyCM dev) finish (st p ib db mm x d e) s' ↔
    ∃ q r e' w m l, e = .mem q r :: e' ∧ mm = .answered () w ∧ x.2.1 = m :: l ∧
      s' = st p ib db .idle (writeReg x.1 m.1 (r.value w), l, x.2.2) d e' := by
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
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄⟩ := s'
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
  obtain ⟨p', ib', db', mm', x', d', e', n₁, n₂, n₃, n₄, n₅, n₆, n₇, n₈, n₉, n₁₀, n₁₁, n₁₂, n₁₃, n₁₄⟩ := s'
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

/-- The parts and the nodes do nothing alone. -/
theorem body_internals : (body dev).internals = [] := by
  have both : ∀ {S T} {a : Module String S} {b : Module String T}, a.internals = [] →
      b.internals = [] → (a.product b).internals = [] := by
    intro S T a b h h'
    simp [Module.product, h, h']
  repeat' first | apply both | rfl

theorem pipeline_internals : (pipeline dev).toModule.internals =
    (pipeline dev).rules.map ((body dev).fire (bodyCM dev)) := by
  rw [Design.toModule, withPorts_internals]
  refine (congrArg _ body_internals).trans ((List.append_nil _).trans ?_)
  exact List.map_congr_left fun _ _ => fireM_single

end Pipeline

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_inp
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_out
#print axioms Graphiti.AtomicActions.Rv32.Pipeline.pipeline_internals
