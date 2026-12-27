/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Wire

/-!
# A slice of the ECP5: two tables of four inputs, their carry, or two small memories, and two registers

A slice has two halves.  `Slice.cells` is what a slice computes when it has the settings `Slice`; it follows the models of Yosys for the
parts `LUT4`, `CCU2C`, `PFUMX`, `L6MUX21`, `TRELLIS_DPR16X4` and `TRELLIS_FF` (`test/slices.sh` compares them).  Nothing is known about the inside of a table or a
register: this file is an assumption about the chip.

**What is not described has any value.**  A register with other settings (`reg := none`), or a slice in another mode, has no cell for its
outputs.  So nothing can be proved about a design that needs them.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL.Json

/-- What enables the registers of a slice. -/
inductive Enable where
  | never | always | wire | inverted
  deriving DecidableEq, Repr

structure Reg where
  /-- The value at power-up, and after a reset. -/
  set : Bool
  /-- It takes the input `M`, not the output of its half. -/
  direct : Bool
  deriving DecidableEq, Repr

structure Half where
  /-- The table: row `A + 2 B + 4 C + 8 D`. -/
  table : Nat := 0
  /-- The inputs that are always 1, from `A` (0) to `D` (3). -/
  ones : List Nat := []
  /-- The sum does not use the carry that comes in. -/
  inject : Bool := false
  reg : Option Reg := none
  deriving DecidableEq, Repr

inductive Mode where
  | logic | carry
  /-- Two memories of 16 bits, written through slice C. -/
  | memory
  | other
  deriving DecidableEq, Repr

structure Slice where
  mode : Mode := .other
  lo : Half := {}
  hi : Half := {}
  enable : Enable := .never
  /-- When a memory is written. -/
  write : Enable := .never
  deriving DecidableEq, Repr

/-! ## Its wires

`o` is the first wire of the tile, `k < 4` the slice, and `i < 8` the half: `2 k` or `2 k + 1`. -/

section

variable (o k i : Wire)

/-- Input `j` of a table: `A` is 0, `D` is 3. -/
def pin (j : Nat) : Wire := o + 8 * j + i
def pinM : Wire := o + 32 + i
/-- After the multiplexer that chooses between `outF` and `outX`. -/
def pinF : Wire := o + 40 + i
def outQ : Wire := o + 48 + i
def outF : Wire := o + 56 + i
/-- The output of the multiplexer that joins two tables (`i` is even), or two such pairs (`i` is odd). -/
def outX : Wire := o + 64 + i
def pinCE : Wire := o + 72 + k
def pinCLK : Wire := o + 76 + k
def pinLSR : Wire := o + 80 + k
def carryOut : Wire := o + 84 + k
/-- From the slice before, or from the last slice of the tile to the west. -/
def carryIn : Wire := if k = 0 then o - 512 + 87 else o + 83 + k
/-- Inside: the output of the table of four inputs and the one of the table of two, and the carry between the halves. -/
def insideP : Wire := o + 92 + i
def insideG : Wire := o + 100 + i
def carryMid : Wire := o + 108 + k

/-- The two inputs of the wide multiplexer.  The one of the last slice comes from the tile to the east. -/
def wideA : Wire := o + [42, 45, 46, 512 + 43].getD k 0
def wideB : Wire := o + [40, 41, 44, 43].getD k 0

end

/-! ## What it computes -/

/-- Choose the second input when the third is 1. -/
def choose (a b s out : Wire) : Cell := lut 0b11001010 [.net a, .net b, .net s] out

def Half.ins (h : Half) (o i : Wire) : List Bit := (List.range 4).map fun j => if j ∈ h.ones then .one else .net (pin o i j)

/-- The table alone. -/
def Half.logic (h : Half) (o i : Wire) : List Cell := [lut h.table (h.ins o i) (outF o i)]

/-- One digit of an adder: `p` says that the carry goes through, and `g` is the carry when it does not. -/
def Half.carry (h : Half) (o i cin cout : Wire) : List Cell :=
  let p := insideP o i
  let g := insideG o i
  [lut h.table (h.ins o i) p, lut (h.table % 16) ((h.ins o i).take 2) g,
    lut 0b0110 [.net p, if h.inject then .zero else .net cin] (outF o i),
    lut 0b11100100 [.net p, if h.inject then .zero else .net g, .net cin] cout]

/-- The row of the table that holds a bit of the memory: the lowest digit of an address is at input `D`, and the highest one at `A`. -/
def memoryRow (a : Nat) : Nat := a / 8 % 2 + 2 * (a / 2 % 2) + 4 * (a / 4 % 2) + 8 * (a % 2)

/-- A memory of 16 bits, for the slices A and B.  The table is what it holds at first.  A read has no clock.  The address and the data of a
write are inputs of slice C, and its clock and its enable are those of the second half of the tile. -/
def Half.memory (h : Half) (write : Enable) (o i : Wire) : Cell :=
  ⟨"", .mem 1 16 0 4 ((List.range 16).map fun a => (a, 0, h.table.testBit (memoryRow a)))
    [{ clkBits := [.net (o + 89)]
       addrBits := [.net (pin o 4 3), .net (pin o 4 1), .net (pin o 4 2), .net (pin o 4 0)]
       dataBits := [.net (pin o 5 ([2, 0, 3, 1].getD i 0))]
       enBits := [match write with | .never => .zero | .always => .one | _ => .net (o + 91)] }]
    [{ clkEnable := false, transpMask := [false], ceOverSrst := false, srstVal := 0, initBits := [], enBits := [.one], srstBits := [.zero]
       addrBits := [3, 1, 2, 0].map fun j => (h.ins o i).getD j .zero
       dataBits := [.net (outF o i)] }]⟩

def Slice.compute (s : Slice) (o k : Wire) : List Cell :=
  match s.mode with
  | .logic => s.lo.logic o (2 * k) ++ s.hi.logic o (2 * k + 1)
  | .carry => s.lo.carry o (2 * k) (carryIn o k) (carryMid o k) ++ s.hi.carry o (2 * k + 1) (carryMid o k) (carryOut o k)
  | .memory => [s.lo.memory s.write o (2 * k), s.hi.memory s.write o (2 * k + 1)]
  | .other => []

/-- The two multiplexers that make larger tables. -/
def widen (o k : Wire) : List Cell :=
  [choose (outF o (2 * k)) (outF o (2 * k + 1)) (pinM o (2 * k)) (outX o (2 * k)),
    choose (wideA o k) (wideB o k) (pinM o (2 * k + 1)) (outX o (2 * k + 1))]

def Reg.cell (r : Reg) (en : Enable) (o k i : Wire) : Cell :=
  ⟨"", .sdffe 1 true true (en ≠ .inverted) r.set.toNat [.net (pinCLK o k)] [.net (if r.direct then pinM o i else pinF o i)]
    [match en with | .never => .zero | .always => .one | _ => .net (pinCE o k)] [.net (pinLSR o k)] [.net (outQ o i)]⟩

/-- The registers that are described, with the number of their halves. -/
def Slice.regs (s : Slice) (k : Nat) : List (Nat × Reg) :=
  (s.lo.reg.map (2 * k, ·)).toList ++ (s.hi.reg.map (2 * k + 1, ·)).toList

def Slice.cells (s : Slice) (o k : Wire) : List Cell :=
  s.compute o k ++ widen o k ++ (s.regs k).map fun r => r.2.cell s.enable o k r.1

/-- The registers at power-up. -/
def Slice.inits (s : Slice) (o k : Wire) : List (Wire × Bool) := (s.regs k).map fun r => (outQ o r.1, r.2.set)

/-- The wires that a slice reads and a multiplexer of the tile can drive. -/
def reads (o : Wire) : List Wire := (List.range 48 ++ (List.range 12).map (72 + ·)).map (o + ·)

/-- The wires that a slice drives. -/
def IsOutput (o w : Wire) : Prop := o + 56 ≤ w ∧ w < o + 72 ∨ o + 84 ≤ w ∧ w < o + 88 ∨ o + 92 ≤ w ∧ w < o + 112

instance {o w} : Decidable (IsOutput o w) := by unfold IsOutput; infer_instance

/-- A register has no table, so `driven` is 0 for it. -/
theorem driven_output {s : Slice} {o k : Nat} (hk : k < 4) : ∀ c ∈ s.cells o k, driven c = 0 ∨ IsOutput o (driven c) := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  simp only [Slice.cells, List.forall_mem_append, List.forall_mem_map]
  refine ⟨⟨?_, ?_⟩, fun _ _ => .inl rfl⟩
  · unfold Slice.compute
    rcases hk with rfl | rfl | rfl | rfl <;> split <;>
      simp [Half.logic, Half.carry, Half.memory, driven, lut, IsOutput, outF, insideP, insideG, carryMid, carryOut]
  · rcases hk with rfl | rfl | rfl | rfl <;> simp [widen, driven, choose, lut, IsOutput, outX]

end Graphiti.Ecp5
