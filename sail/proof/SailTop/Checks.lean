/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Run

/-!
# The two machines on a few programs

`sail` runs a program with the official model, `ours` runs it with the functions of `simple`.  Both give what the devices see, and the registers at the end.
The devices answer every request with the same word.  These are tests, not proofs.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions
open Dual (dev)

def zeroRegs : RegFile := fun r => by cases r <;> exact default

def answered : Word := 0x8091a2b3

structure Seen where
  devices : List DMemReq := []
  pc : Word
  regs : List Word
  /-- After a trap, the official model may do anything: we stop. -/
  trapped : Bool := false
deriving DecidableEq, Repr

def readX (r : RegFile) (i : BitVec 5) : Word :=
  match run (fun _ => 0) (rX_bits (.Regidx i)) r with
  | .done v _ => v
  | _ => 0

def names : List (BitVec 5) := (List.range 32).map (BitVec.ofNat 5)

def sail (small : Bool) (cut : Word → Word) (prog : Mem) (r : RegFile) (n : Nat) : Option Seen := do
  let mut r ← afterwards (boot small) r
  let mut m : Mem := fun a => a * 0x01234567
  let mut d := []
  for _ in [0:n] do
    let mut s := run prog instruction r
    if let .ask q k r' := s then
      if dev q.addr then
        d := d ++ [q]
        s := run prog (k answered) r'
      else
        s := run prog (k (m (cut q.addr))) r'
        m := Request.write m q cut
    match s with
    | .done _ r' => r := r'
    | .trap => return { devices := d, pc := r .PC, regs := names.map (readX r), trapped := true }
    | _ => none
  return { devices := d, pc := r .PC, regs := names.map (readX r) }

/-- What a load or a store asks. -/
def request (st : RV32IState) (insn : Word) : Option DMemReq :=
  match decodeRV32I insn with
  | some (.load op _ rs1 imm) =>
    let a := readReg st.regs rs1 + imm
    some { addr := wordAlign a, wdata := 0, sel := loadSel op a, we := false }
  | some (.store op rs1 rs2 imm) =>
    let a := readReg st.regs rs1 + imm
    let f := storeFormat op a (readReg st.regs rs2)
    some { addr := wordAlign a, wdata := f.1, sel := f.2, we := true }
  | _ => none

def ours (cut : Word → Word) (prog : Mem) (r : RegFile) (n : Nat) (s : Seen) : Seen := Id.run do
  let mut st : RV32IState := { pc := 0, regs := fun i => readX r (BitVec.ofFin i) }
  let mut m : Mem := fun a => a * 0x01234567
  let mut d := []
  for _ in [0:n] do
    if s.trapped && s.pc = st.pc then
      return { devices := d, pc := st.pc, regs := names.map (readReg st.regs), trapped := true }
    let q := request st (prog st.pc)
    let m' := m
    if let some q := q then
      if dev q.addr then d := d ++ [q] else m := Request.write m q cut
    match execRV32I st (prog st.pc) (fun q => if dev q.addr then answered else m' (cut q.addr)) with
    | some st' => st := st'
    | none => return { devices := d, pc := st.pc, regs := names.map (readReg st.regs), trapped := s.trapped }
  return { devices := d, pc := st.pc, regs := names.map (readReg st.regs) }

def program (p : List Word) : Mem := fun a => p.getD (a.toNat / 4 % 1024) 0

def agree (p : List Word) (n : Nat) : Bool :=
  (sail false (· % 4096) (program p) zeroRegs n).any fun s => ours (· % 4096) (program p) zeroRegs n s = s

/-- Loads and stores of all sizes, in the memory and at a device. -/
def loadsAndStores : List Word := [0x02A00093, 0xFFB00113, 0x00209123, 0x00108183, 0x0020a323, 0x00209203, 0x0060a283, 0x00114303, 0x800000b7,
  0x0020a223, 0x00209323, 0x002083a3, 0x0040c103, 0x0060d183, 0x0000a203, 0x00108067]

#guard agree loadsAndStores 16
#guard (sail false (· % 4096) (program loadsAndStores) zeroRegs 16).any fun s => s.devices.length = 7 ∧ !s.trapped

/-- `addi x1, x0, 3; addi x2, x2, 1; blt x2, x1, -4; jal x5, 8; (skipped); jalr x6, x5, 8; auipc; jump to an address that is not a multiple of 4`. -/
def jumps : List Word := [0x00300093, 0x00110113, 0xfe114ee3, 0x008002ef, 0, 0x00c28367, 0x00001397, 0x0020006f]

#guard agree jumps 30
#guard (sail false (· % 4096) (program jumps) zeroRegs 30).any fun s => s.pc = 28 ∧ s.trapped

/-! ## Addresses that are not a multiple of the size -/

/-- `x1 := base + off`, then a load or a store with `funct3 = f` at `x1`. -/
def oneAccess (store : Bool) (f base off : Word) : List Word :=
  [base ||| 0x000000b7, 0x00008093 ||| off <<< 20, (if store then 0x0000a023 &&& 0xffff8fff else 0x0000a103 &&& 0xffff8fff) ||| f <<< 12]

/-- The official model takes a trap exactly when the address is not a multiple of the size, and nothing is asked before.  In the other cases the two machines agree. -/
def aligned (store : Bool) (f size : Word) : Bool :=
  [0, 0x80000000].all fun base => (List.range 8).all fun off =>
    let p := oneAccess store f base off
    (sail false (· % 4096) (program p) zeroRegs 3).any fun s =>
      s.trapped = (BitVec.ofNat 32 off % size ≠ 0) && (!s.trapped || s.devices = [] && s.pc = 8) && agree p 3

#guard aligned false 0 1 && aligned false 1 2 && aligned false 2 4 && aligned false 4 1 && aligned false 5 2
#guard aligned true 0 1 && aligned true 1 2 && aligned true 2 4

/-! ## Many instructions, each one alone, with registers that look random -/

def next (x : Word) : Word := x * 0x9E3779B1 + 0x7F4A7C15 ^^^ (x >>> 15)

def startRegs (seed : Word) : RegFile := Id.run do
  let mut r := zeroRegs
  let mut x := seed
  for i in names do
    x := next (next x)
    let v := if x.getLsbD 7 then (x >>> 20) &&& 0xffc else if x.getLsbD 8 then 0x80000000 ||| (x >>> 24) else x
    if let .done _ r' := run (fun _ => 0) (wX_bits (.Regidx i) v) r then r := r'
  return r

/-- One word that is an instruction of RV32I: with this opcode and a `funct7` that makes sense. -/
def word (x : Word) : Word :=
  let ops : List (BitVec 7) := [0b0110111, 0b0010111, 0b1101111, 0b1100111, 0b1100011, 0b0000011, 0b0100011, 0b0010011, 0b0110011, 0b0000011, 0b0100011]
  let op := ops.getD ((x >>> 27).toNat % 11) 0
  let y := next (next x)
  let y := if op = 0b0110011 ∨ (op = 0b0010011 ∧ y.extractLsb' 12 2 = 1) then y &&& 0x41ffffff else y
  (y >>> 7 <<< 7) ||| op.setWidth 32

structure Count where
  same : Nat := 0
  traps : Nat := 0
  devices : Nat := 0
  skipped : Nat := 0
  bad : List (Word × Word) := []
deriving Repr

def many (small : Bool) (cut : Word → Word) (n : Nat) (seed : Word) : Count := Id.run do
  let mut c : Count := {}
  let mut x := seed
  for _ in [0:n] do
    x := next x
    let w := word x
    let r := startRegs x
    if (decodeRV32I w).isNone then c := { c with skipped := c.skipped + 1 }
    match sail small cut (fun _ => w) r 1 with
    | none => c := { c with bad := (w, x) :: c.bad }
    | some s =>
      if ours cut (fun _ => w) r 1 s = s then
        c := if s.trapped then { c with traps := c.traps + 1 } else { c with same := c.same + 1, devices := c.devices + s.devices.length }
      else if (decodeRV32I w).isSome then c := { c with bad := (w, x) :: c.bad }
  return c

#guard (many false (· % 4096) 300 1).bad = []
#guard (many true id 300 2).bad = []

end Graphiti.AtomicActions.Rv32.SailTop
