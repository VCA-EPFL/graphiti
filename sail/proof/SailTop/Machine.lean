/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.System
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Run
import LeanRV32I

/-!
# The official model of RISC-V, as a machine with devices

`LeanRV32I` is the Sail model of RISC-V, that Sail translated to Lean for RV32I.  Its function
`try_step` runs one instruction: interrupts, fetch, decode, execute.  A computation of the model
is a tree (a free monad).  Each node is an event: a register is read or written, the memory is
read or written.  The branches of a node are the possible answers.

`sailMachine small cut prog data` gives the answers, one event for each internal step, and runs
`try_step` for ever.
- Registers: a register file, with all registers of the model.
- Fetches read the program `prog`.
- Loads and stores below the devices use a memory that starts with `data`.  Addresses with the same
  `cut` are one place in it.
- Loads and stores of devices (bit 31 of the address) are the only thing that can be seen from
  outside: the request leaves at `mmio_req`, and the answer comes at `mmio_resp`.

The memory map is a register of the model.  Its first value comes from the configuration: memory from
0 to 0x80000000, then devices, from which nothing can be fetched.  With `small`, only the first 4 KB
can be loaded and stored, and the rest of the memory can only be fetched.

## When the machine may do anything

In the state `free` everything is allowed.  Two things lead there, and nothing else.

- **The model takes a trap.**  We see it in the events of the model: only the trap handler of the
  model writes the register `mcause`.  With our configuration, the traps are: an instruction that
  is not in RV32I, `ecall`, `ebreak`, a load or a store with an address that is not a multiple of
  its size, a jump to an address that is not a multiple of 4, a fetch from a device, and with `small`
  a load or a store that is neither in the first 4 KB nor at a device.  There are no interrupts.
- **A device answers a question that nobody asked**, with `stray`.  Without `stray`, the machine never takes such an answer.
  `Traces.lean` shows that the two are the same for devices that only answer requests.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Module
open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions
open Register (pma_regions)
open Dual (dev)

/-! ## Registers -/

/-- One value for each register of the model. -/
abbrev RegFile := (r : Register) → RegisterType r

/-! ## The memory events of the model, as requests on a bus with words -/

/-- The byte lanes of `n` bytes at `a`. -/
def lanes (n : Nat) (a : Word) : BitVec 4 := BitVec.ofNat 4 ((2 ^ n - 1) <<< (a.toNat % 4))

/-- The `n` bytes at `a`, in the word that contains them. -/
def bytesAt (n : Nat) (a w : Word) : BitVec (8 * n) := (w >>> (8 * (a.toNat % 4))).setWidth (8 * n)

/-- An event of the model that uses the memory: is it a fetch, the request, and what the model
gets when the bus answers with a word. -/
structure Access (A : Type) where
  fetch : Bool
  req : DMemReq
  answer : Word → A

/-- An access must be inside one word; other accesses have no meaning, and the machine stops. -/
def access : (o : Outcome Register RegisterType) → Option (Access o.ret)
  | .memRead n _ q =>
    let a : Word := q.pa.setWidth 32
    let r : DMemReq := { addr := wordAlign a, wdata := 0, sel := lanes n a, we := false }
    if a.toNat % 4 + n ≤ 4 then
      match q.access_kind with
      | .AK_ifetch _ => some ⟨true, r, fun w => .Ok (bytesAt n a w, none)⟩
      | .AK_explicit _ => some ⟨false, r, fun w => .Ok (bytesAt n a w, none)⟩
      | _ => none
    else none
  | .memWrite n _ q =>
    let a : Word := q.pa.setWidth 32
    if a.toNat % 4 + n ≤ 4 then
      match q.access_kind, q.value with
      | .AK_explicit _, some v => some ⟨false, { addr := wordAlign a, wdata := v.setWidth 32 <<< (8 * (a.toNat % 4)), sel := lanes n a, we := true },
          fun _ => .Ok (some true)⟩
      | _, _ => none
    else none
  | _ => none

/-- The device sees `q` when the model asks for `p`.  Only the data of the selected bytes of a store has a
meaning: the other wires of `wdata` can have any value. -/
def Shows (p q : DMemReq) : Prop :=
  q.addr = p.addr ∧ q.sel = p.sel ∧ q.we = p.we ∧ (p.we = true → maskBytes q.wdata q.sel = p.wdata)

/-! ## The machine -/

inductive SailState where
  /-- The rest of the instruction, the registers, the data memory. -/
  | run (t : SailM Bool) (r : RegFile) (m : Mem)
  /-- The same, when a device must give a word first. -/
  | wait (k : Word → SailM Bool) (r : RegFile) (m : Mem)
  /-- Everything is allowed. -/
  | free

/-- The answers to the events that use neither a register nor the memory.  A choice of the model can be anything. -/
def Quiet : (o : Outcome Register RegisterType) → o.ret → Prop
  | .regRead _, _ | .regWrite _ _, _ | .memRead .., _ | .memWrite .., _ | .readRam .., _ | .writeRam .., _ => False
  | _, _ => True

/-- One instruction of the model.  The arguments are those of the loop of the model; the first is only printed. -/
def instruction : SailM Bool := try_step 0 true

/-- One event of the model. -/
inductive Step (prog : Mem) (cut : Word → Word) : SailState → SailState → Prop
  | next {b r m} : Step prog cut (.run (.pure b) r m) (.run instruction r m)
  | read {x k r m} : Step prog cut (.run (.impure (.ok (.regRead x)) k) r m) (.run (k (r x)) r m)
  | write {x v k r m} (h : x ≠ .mcause) :
      Step prog cut (.run (.impure (.ok (.regWrite x v)) k) r m) (.run (k ()) (Function.update r x v) m)
  | trap {v k r m} : Step prog cut (.run (.impure (.ok (.regWrite .mcause v)) k) r m) .free
  | fetch {o k r m a} (h : access o = some a) (hf : a.fetch = true) :
      Step prog cut (.run (.impure (.ok o) k) r m) (.run (k (a.answer (prog a.req.addr))) r m)
  | data {o k r m a} (h : access o = some a) (hf : a.fetch = false) (hd : dev a.req.addr = false) :
      Step prog cut (.run (.impure (.ok o) k) r m) (.run (k (a.answer (m (cut a.req.addr)))) r (Request.write m a.req cut))
  | quiet {o k r m x} (h : Quiet o x) : Step prog cut (.run (.impure (.ok o) k) r m) (.run (k x) r m)

/-- The model asks a device. -/
def Ask : SailState → DMemReq → SailState → Prop
  | .run (.impure (.ok o) k) r m, q, s => ∃ a, access o = some a ∧ a.fetch = false ∧ dev a.req.addr = true ∧ Shows a.req q ∧
      s = .wait (fun w => k (a.answer w)) r m
  | .free, _, s => s = .free
  | _, _, _ => False

/-- A device answers.  `stray`: also when the model does not wait. -/
def Answer (stray : Bool) : SailState → Word → SailState → Prop
  | .wait k r m, w, s => s = .run (k w) r m
  | .run .., _, s => stray ∧ s = .free
  | .free, _, s => s = .free

/-! ## The start -/

/-- The registers after a computation that uses only registers. -/
def afterwards {A : Type} : SailM A → RegFile → Option RegFile
  | .pure _, r => some r
  | .impure (.ok o) k, r => match o, k with
    | .regRead x, k => afterwards (k (r x)) r
    | .regWrite x v, k => afterwards (k ()) (Function.update r x v)
    | _, _ => none
  | .impure (.error _) _, _ => none

/-- The memory map that the model starts with, from the one of the configuration. -/
def memoryMap : (small : Bool) → List PMA_Region → List PMA_Region
  | true, memory :: devices => { memory with size := 0x1000 } ::
    { memory with
      base := 0x1000
      size := memory.size - 0x1000
      attributes := { memory.attributes with mem_type := .IOMemory, readable := false, writable := false } } :: devices
  | _, l => l

/-- What the model itself does before the first instruction: the start values that its registers are declared with, a check of the
configuration, and the reset of the hart.  Between them, the memory map is set.  It leaves many registers as they were, among them `x1` to `x31`. -/
def boot (small : Bool) : SailM Unit := do
  sail_model_init ()
  writeReg pma_regions (memoryMap small (← readReg pma_regions))
  init_model ""

/-- **The official model with a program and a data memory**, seen by the devices. -/
def sailMachine (small : Bool) (cut : Word → Word) (prog data : Mem) (stray : Bool := true) : Module String SailState where
  __ := primN [(↑"mmio_resp", ⟨Word, Answer stray⟩)] [(↑"mmio_req", ⟨DMemReq, Ask⟩)]
    fun s => ∃ r₀ r, afterwards (boot small) r₀ = some r ∧ s = .run (.pure false) r data
  internals := [Step prog cut]

end Graphiti.AtomicActions.Rv32.SailTop
