/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.Alu

/-!
# The bits of a decoded instruction

In the design, the queue `d` holds what an instruction does (`Token`).  In the circuit it holds
operands and control bits, so that the arithmetic can wait until the next cycle.  `Micro.token`
is what these bits stand for.  The rest of the circuit is then in two halves:
- `Decode.lean`: the bits that go into `d` stand for what the instruction does;
- `Execute.lean`: with the bits that come out of `d`, the gates compute that.
-/

namespace Graphiti.AtomicActions.Rv32

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- `c` is the target of a jump, the value to write for `jalr`, or the data to store.  `minus`
and `uns` are for the adder, `alt` for the shifter. -/
structure Micro where
  (a b c pc4 : Word) (f3 : BitVec 3) (minus uns alt jalr jal br mem st legal : BitVec 1)

namespace Micro

variable (m : Micro)

def sum : Word := (Alu.sum m.minus m.uns m.a m.b).extractLsb' 1 32

/-- The low bits of the address, with an adder of their own. -/
def off : BitVec 2 := m.a.extractLsb' 0 2 + m.b.extractLsb' 0 2

def taken : Bool := Alu.taken m.f3 m.minus m.uns m.a m.b

def next : Word :=
  if m.jalr = 1#1 then m.sum &&& 0xFFFFFFFE#32
  else if m.br &&& .ofBool m.taken ||| m.jal = 1#1 then m.c else m.pc4

def value : Word := if m.jalr = 1#1 then m.c else Alu.value m.f3 m.alt m.minus m.uns m.a m.b

def request : DMemReq :=
  ⟨wordAlign m.sum, m.c <<< (shift m.f3 m.off).toNat, lanes m.f3 m.off, m.st = 1#1⟩

/-- What the bits stand for. -/
def token : Token :=
  if m.legal = 1#1 then some
    (if m.mem = 1#1 then .mem m.next (clean m.request) ⟨m.f3, m.off⟩
      else if m.br = 1#1 then .jump m.next else .write m.next m.value)
  else none

variable {m}

theorem add_eq {u : BitVec 1} {a b : Word} : (Alu.sum 0#1 u a b).extractLsb' 1 32 = a + b := by
  simp [Alu.sum, Alu.sum_add]

theorem sum_eq (h : m.minus = 0#1) : m.sum = m.a + m.b := by rw [sum, h, add_eq]

/-! What the bits of each kind of instruction stand for. -/

theorem token_jump {a b c pc4 u s} : token ⟨a, b, c, pc4, 0#3, 0#1, u, s, 0#1, 1#1, 0#1, 0#1, 0#1, 1#1⟩ =
    some (.write c (a + b)) := by
  simp [token, next, value, Alu.value, add_eq]

theorem token_jalr {a b c pc4 u s} : token ⟨a, b, c, pc4, 0#3, 0#1, u, s, 1#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩ =
    some (.write ((a + b) &&& 0xFFFFFFFE#32) c) := by
  simp [token, next, value, sum_eq]

theorem token_add {a b c pc4 u s} : token ⟨a, b, c, pc4, 0#3, 0#1, u, s, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩ =
    some (.write pc4 (a + b)) := by
  simp [token, next, value, Alu.value, add_eq]

theorem token_alu {a b c pc4 f mi s s'} (h : f = 0#3 → mi = s') (h' : f = 2#3 ∨ f = 3#3 → mi = 1#1)
    (hs : s = s') : token ⟨a, b, c, pc4, f, mi, Alu.unsigned f, s, 0#1, 0#1, 0#1, 0#1, 0#1, 1#1⟩ =
      some (.write pc4 (execAluOp (aluOp f s') a b)) := by
  subst hs
  simp [token, next, value, Alu.value_eq h h']

theorem token_branch {a b c pc4 f s} (h : f ≠ 2#3) (h' : f ≠ 3#3) :
    token ⟨a, b, c, pc4, f, 1#1, Alu.unsigned f, s, 0#1, 0#1, 1#1, 0#1, 0#1, 1#1⟩ =
      some (.jump (if execBranch (branchOp f) a b then c else pc4)) := by
  simp [token, next, taken, Alu.taken_eq h h', ofBool_eq_one]

theorem token_mem {a b c pc4 f u s st} :
    token ⟨a, b, c, pc4, f, 0#1, u, s, 0#1, 0#1, 0#1, 1#1, st, 1#1⟩ =
      some (.mem pc4 (clean (memReq f (st = 1#1) (a + b) c)) ⟨f, (a + b).extractLsb' 0 2⟩) := by
  have low : (a + b).extractLsb' 0 2 = a.extractLsb' 0 2 + b.extractLsb' 0 2 := by
    apply BitVec.eq_of_toNat_eq
    simp [Nat.add_mod]
  simp [token, next, request, memReq, sum_eq, off, low]

end Micro

/-- The fields, one after the other. -/
def microOf (b : BitVec 140) : Micro :=
  ⟨b.extractLsb' 0 32, b.extractLsb' 32 32, b.extractLsb' 64 32, b.extractLsb' 96 32,
    b.extractLsb' 128 3, b.extractLsb' 131 1, b.extractLsb' 132 1, b.extractLsb' 133 1,
    b.extractLsb' 134 1, b.extractLsb' 135 1, b.extractLsb' 136 1, b.extractLsb' 137 1,
    b.extractLsb' 138 1, b.extractLsb' 139 1⟩

/-- The same on the nets of a bus. -/
theorem micro_eq {env : NetEnv} {t k : Nat} : microOf (evalBitsW env t 140 (bus 140 k)) =
    let net := fun w l => evalBitsW env t w l
    ⟨net 32 (bus 32 k), net 32 (bus 32 (k + 32)), net 32 (bus 32 (k + 64)), net 32 (bus 32 (k + 96)),
      net 3 (bus 3 (k + 128)), net 1 [.net (k + 131)], net 1 [.net (k + 132)],
      net 1 [.net (k + 133)], net 1 [.net (k + 134)], net 1 [.net (k + 135)],
      net 1 [.net (k + 136)], net 1 [.net (k + 137)], net 1 [.net (k + 138)],
      net 1 [.net (k + 139)]⟩ := by
  have h := fun i n (h : i + n ≤ 140) => bus_part (env := env) (t := t) (lo := k) i h
  have one : ∀ k, bus 1 k = [.net k] := fun _ => rfl
  simp only [microOf, ← h 0 32 (by decide), ← h 32 32 (by decide), ← h 64 32 (by decide),
    ← h 96 32 (by decide), ← h 128 3 (by decide), ← h 131 1 (by decide), ← h 132 1 (by decide),
    ← h 133 1 (by decide), ← h 134 1 (by decide), ← h 135 1 (by decide), ← h 136 1 (by decide),
    ← h 137 1 (by decide), ← h 138 1 (by decide), ← h 139 1 (by decide), one, Nat.add_zero]

end Graphiti.AtomicActions.Rv32
