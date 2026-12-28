/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Act
import Graphiti.Projects.AtomicActions.Primitives.Multi

/-!
# Two specifications of an RV32I processor

Both run one instruction at a time, and have the same ports: `ibus` to the instruction
memory, `dbus` to the data memory, `mmio` to the devices.  `dev a` says that `a` is the
address of a device.

- `simple dev`: `multicycleRV32I`, with the requests to devices on ports of their own.
- `generalized dev`: the same, with a **load buffer** in front of each memory.

A pipeline fetches before it knows the next program counter, and may load early.  `simple`
never does.  In `generalized`, a buffer may ask for any address at any time.  It keeps the
answers, and the core takes its instructions and its loads from there.  This follows section
8.1 of "Making Concurrent Hardware Verification Sequential" (PLDI 2025).

What makes the early loads harmless:
- a store to `a` discards every load of `a` that is kept, or has no answer yet;
- a request to a device is made by the core alone, when it runs the instruction.

`System.lean` proves that nobody outside can tell the two apart, once the memories are
connected.  `SpecCases.lean` has examples of what `generalized` allows.
-/

namespace Graphiti.AtomicActions.Rv32

open RTLIL.GeneralizedRV32ISpec

/-! ## Requests to a memory -/

/-- One word for each address. -/
abbrev Mem := Word → Word

/-- What a request does to a memory. -/
class Request (Q : Type) where
  /-- The address that it loads, if it is a load. -/
  loads : Q → Option Word
  /-- Addresses with the same `cut` are one place in the memory: it is `cut` of them. -/
  write (m : Mem) (q : Q) (cut : Word → Word := id) : Mem
  write_load {m q a cut} : loads q = some a → write m q cut = m

/-- To the instruction memory: only loads. -/
instance : Request Word where
  loads := some
  write m _ _ := m
  write_load _ := rfl

theorem loads_word {a : Word} : Request.loads a = some a := rfl

theorem write_word {m : Mem} {a : Word} {cut : Word → Word} : Request.write m a cut = m := rfl

/-- The bytes of `q.wdata` that `q.sel` selects, and the others from `m`. -/
def writeWord (m : Mem) (q : DMemReq) (cut : Word → Word := id) : Mem := fun a =>
  if a = cut q.addr then maskBytes (m a) (~~~q.sel) ||| maskBytes q.wdata q.sel else m a

instance : Request DMemReq where
  loads q := if q.we then none else some q.addr
  write m q cut := if q.we then writeWord m q cut else m
  write_load h := by grind

/-! ## The load buffer -/

/-- - `out`: requests that are not sent yet;
- `due`: for each request without an answer, the oldest first, sent or not: the address if
  the answer is to be kept;
- `kept`: addresses with the word that the memory gave. -/
structure LoadBuffer (Q : Type) where
  out : List Q := []
  due : List (Option Word) := []
  kept : List (Word × Word) := []

namespace LoadBuffer

variable {Q : Type} (b : LoadBuffer Q)

def ask (q : Q) (d : Option Word) : LoadBuffer Q :=
  { b with out := b.out ++ [q], due := b.due ++ [d] }

/-- Discard every load of the place of `a`: if the answer comes later, it is dropped.  Addresses with the same `cut` are one place. -/
def forget (a : Word) (cut : Word → Word := id) : LoadBuffer Q :=
  { b with
    due := b.due.map fun d => if d.map cut = some (cut a) then none else d
    kept := b.kept.filter (cut ·.1 ≠ cut a) }

/-- **At any time**, ask for any address. -/
def Early [Request Q] (b' : LoadBuffer Q) : Prop :=
  ∃ q a, Request.loads q = some a ∧ b' = b.ask q (some a)

/-- Send the oldest request. -/
def Send (q : Q) (b' : LoadBuffer Q) : Prop := ∃ l, b.out = q :: l ∧ b' = { b with out := l }

/-- The memory answers in order. -/
def Answer (w : Word) (b' : LoadBuffer Q) : Prop :=
  ∃ d l, b.due = d :: l ∧
    b' = { b with due := l, kept := (d.map (·, w)).toList ++ b.kept }

end LoadBuffer

/-! ## The processors -/

/-- The two answers go to the same place: the core waits for one of them at a time. -/
def simple (dev : Word → Bool) : Module String MulticycleState where
  __ := primN
    [(↑"ibus_resp", ⟨Word, multicycleIbusResp⟩),
      (↑"dbus_resp", ⟨Word, multicycleDbusResp⟩),
      (↑"mmio_resp", ⟨Word, multicycleDbusResp⟩)]
    [(↑"ibus_req", ⟨Word, multicycleIbusReq⟩),
      (↑"dbus_req", ⟨DMemReq, fun s q s' => dev q.addr = false ∧ multicycleDbusReq s q s'⟩),
      (↑"mmio_req", ⟨DMemReq, fun s q s' => dev q.addr = true ∧ multicycleDbusReq s q s'⟩)]
    multicycleRV32I.init_state
  internals := [multicycleExecNonMem]

structure Generalized where
  core : MulticycleState
  ibuf : LoadBuffer Word := {}
  dbuf : LoadBuffer DMemReq := {}

namespace Generalized

/-- An instruction that does not use the memory. -/
def exec (s s' : Generalized) : Prop :=
  ∃ c, multicycleExecNonMem s.core c ∧ s' = { s with core := c }

def earlyFetch (s s' : Generalized) : Prop := ∃ b, s.ibuf.Early b ∧ s' = { s with ibuf := b }

def earlyLoad (s s' : Generalized) : Prop := ∃ b, s.dbuf.Early b ∧ s' = { s with dbuf := b }

/-- The core takes an instruction that is kept. -/
def fetch (s s' : Generalized) : Prop :=
  ∃ a w c c', multicycleIbusReq s.core a c ∧ (a, w) ∈ s.ibuf.kept ∧ multicycleIbusResp c w c' ∧
    s' = { s with core := c' }

/-- The core loads a word that is kept. -/
def load (dev : Word → Bool) (s s' : Generalized) : Prop :=
  ∃ q w c c', multicycleDbusReq s.core q c ∧ q.we = false ∧ dev q.addr = false ∧
    (q.addr, w) ∈ s.dbuf.kept ∧ multicycleDbusResp c w c' ∧ s' = { s with core := c' }

/-- The core stores, and does not wait.  The early loads of this address are lost. -/
def store (dev : Word → Bool) (cut : Word → Word) (s s' : Generalized) : Prop :=
  ∃ q w c c', multicycleDbusReq s.core q c ∧ q.we = true ∧ dev q.addr = false ∧
    multicycleDbusResp c w c' ∧ s' = { s with core := c', dbuf := (s.dbuf.forget q.addr cut).ask q none }

end Generalized

open Generalized in
def generalized (dev : Word → Bool) (cut : Word → Word := id) : Module String Generalized where
  __ := primN
    [(↑"ibus_resp", ⟨Word, fun s w s' => ∃ b, s.ibuf.Answer w b ∧ s' = { s with ibuf := b }⟩),
      (↑"dbus_resp", ⟨Word, fun s w s' => ∃ b, s.dbuf.Answer w b ∧ s' = { s with dbuf := b }⟩),
      (↑"mmio_resp", ⟨Word, fun s w s' => ∃ c, multicycleDbusResp s.core w c ∧
        s' = { s with core := c }⟩)]
    [(↑"ibus_req", ⟨Word, fun s a s' => ∃ b, s.ibuf.Send a b ∧ s' = { s with ibuf := b }⟩),
      (↑"dbus_req", ⟨DMemReq, fun s q s' => ∃ b, s.dbuf.Send q b ∧ s' = { s with dbuf := b }⟩),
      (↑"mmio_req", ⟨DMemReq, fun s q s' => dev q.addr = true ∧ ∃ c, multicycleDbusReq s.core q c ∧
        s' = { s with core := c }⟩)]
    fun s => ∃ c, multicycleRV32I.init_state c ∧ s = { core := c }
  internals := [exec, earlyFetch, earlyLoad, fetch, load dev, store dev cut]

/-! ## Datasheets -/

section

variable {dev : Word → Bool} {cut : Word → Word} {p : InternalPort String} {v : Σ T : Type, T}

theorem simple_inp {s s'} : (simple dev).evStep (.inp p v) s s' ↔ PortList.Fires p v s s'
    [(↑"ibus_resp", ⟨Word, multicycleIbusResp⟩), (↑"dbus_resp", ⟨Word, multicycleDbusResp⟩),
      (↑"mmio_resp", ⟨Word, multicycleDbusResp⟩)] :=
  primN_inp (outs := []) (init := fun _ => True)

theorem simple_out {s s'} : (simple dev).evStep (.out p v) s s' ↔ PortList.Fires p v s s'
    [(↑"ibus_req", ⟨Word, multicycleIbusReq⟩),
      (↑"dbus_req", ⟨DMemReq, fun s q s' => dev q.addr = false ∧ multicycleDbusReq s q s'⟩),
      (↑"mmio_req", ⟨DMemReq, fun s q s' => dev q.addr = true ∧ multicycleDbusReq s q s'⟩)] :=
  primN_out (ins := []) (init := fun _ => True)

theorem generalized_inp {s s'} : (generalized dev cut).evStep (.inp p v) s s' ↔ PortList.Fires p v s s'
    [(↑"ibus_resp", ⟨Word, fun s w s' => ∃ b, s.ibuf.Answer w b ∧ s' = { s with ibuf := b }⟩),
      (↑"dbus_resp", ⟨Word, fun s w s' => ∃ b, s.dbuf.Answer w b ∧ s' = { s with dbuf := b }⟩),
      (↑"mmio_resp", ⟨Word, fun s w s' => ∃ c, multicycleDbusResp s.core w c ∧
        s' = { s with core := c }⟩)] :=
  primN_inp (outs := []) (init := fun _ => True)

theorem generalized_out {s s'} : (generalized dev cut).evStep (.out p v) s s' ↔ PortList.Fires p v s s'
    [(↑"ibus_req", ⟨Word, fun s a s' => ∃ b, s.ibuf.Send a b ∧ s' = { s with ibuf := b }⟩),
      (↑"dbus_req", ⟨DMemReq, fun s q s' => ∃ b, s.dbuf.Send q b ∧ s' = { s with dbuf := b }⟩),
      (↑"mmio_req", ⟨DMemReq, fun s q s' => dev q.addr = true ∧ ∃ c, multicycleDbusReq s.core q c ∧
        s' = { s with core := c }⟩)] :=
  primN_out (ins := []) (init := fun _ => True)

end

end Graphiti.AtomicActions.Rv32
