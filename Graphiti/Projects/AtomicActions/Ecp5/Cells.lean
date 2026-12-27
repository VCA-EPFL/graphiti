/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# The parts of an ECP5, and netlists made of them

What each part does, as in the simulation models of Yosys (`cells_sim.v`).  This is what has to be trusted about the chip, so this
file has nothing else.  Only the forms of the parts that our netlists use are here: a register whose reset is asynchronous,
for example, has no meaning, and such a netlist cannot be written.

A netlist is a list of parts.  A wire (`Bit`) is a number or a constant.  Time is counted in clock cycles, as for RTLIL.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- When a register takes a new value: the parameter `CEMUX`. -/
inductive Enable where
  | always
  | high (ce : Bit)
  | low (ce : Bit)

inductive Cell where
  /-- A table with four inputs. -/
  | lut4 (init : Nat) (a b c d z : Bit)
  /-- The multiplexers that join two tables, and two pairs of tables. -/
  | pfumx (blut alut c0 z : Bit)
  | l6mux21 (d0 d1 sd z : Bit)
  /-- Two bits of a carry chain, without `INJECT1`. -/
  | ccu2c (init0 init1 : Nat) (cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout : Bit)
  /-- A register with a synchronous reset, `SRMODE = LSR_OVER_CE`.  `set` is `REGSET`: its first value, and that of the reset. -/
  | ff (set : Bool) (ce : Enable) (clk lsr di q : Bit)
  /-- A memory of 16 words of 4 bits, read at once and written at the clock.  Bit `4 * a + k` of `init` is bit `k` of word `a`. -/
  | dpr16x4 (init : Nat) (wck wre : Bit) (wad di rad out : List Bit)

/-- The value of a table for these inputs. -/
def lut (init : Nat) (a b c d : Bool) : Bool := init.testBit (a.toNat + 2 * b.toNat + 4 * c.toNat + 8 * d.toNat)

/-- The value of an enable. -/
def Enable.on (v : Bit → Bool) : Enable → Bool
  | always => true
  | high b => v b
  | low b => !v b

/-- The wires of the part have values that it allows. -/
def Cell.Holds (env : NetEnv) : Cell → Prop
  | lut4 init a b c d z => ∀ t, let v := evalBit env t
      v z = lut init (v a) (v b) (v c) (v d)
  | pfumx blut alut c0 z => ∀ t, let v := evalBit env t
      v z = if v c0 then v alut else v blut
  | l6mux21 d0 d1 sd z => ∀ t, let v := evalBit env t
      v z = if v sd then v d1 else v d0
  | ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout => ∀ t, let v := evalBit env t
      let p0 := lut init0 (v a0) (v b0) (v c0) (v d0)
      let p1 := lut init1 (v a1) (v b1) (v c1) (v d1)
      let c := if p0 then v cin else lut init0 (v a0) (v b0) false false
      v s0 = (p0 ^^ v cin) ∧ v s1 = (p1 ^^ c) ∧ v cout = if p1 then c else lut init1 (v a1) (v b1) false false
  | ff set ce _ lsr di q => evalBit env 0 q = set ∧ ∀ t, let v := evalBit env t
      evalBit env (t + 1) q = if v lsr then set else if ce.on v then v di else v q
  | dpr16x4 init _ wre wad di rad out => ∃ m : Nat → Nat → Nat → Bool, ∀ t, ∀ a < 16, ∀ k < 4, let v := evalBit env t
      let b := fun l : List Bit => v (l.getD k .zero)
      m 0 a k = init.testBit (4 * a + k) ∧
      m (t + 1) a k = (if v wre ∧ evalBitsNat env t wad = a then b di else m t a k) ∧
      (evalBitsNat env t rad = a → b out = m t a k)

/-- A netlist made of these parts. -/
structure Netlist where
  name : String
  ports : List Port
  cells : List Cell

namespace Netlist

/-- The executions of the netlist. -/
def valid (m : Netlist) (env : NetEnv) : Prop := ∀ c ∈ m.cells, c.Holds env

/-- Only the ports, in the form that `circuit` uses. -/
def shell (m : Netlist) : YosysModule := { name := m.name, ports := m.ports, cells := [] }

/-- All registers and memories have this clock. -/
def clockedBy (m : Netlist) (clk : Bit) : Bool :=
  m.cells.all fun c => match c with
    | .ff _ _ c .. | .dpr16x4 _ c .. => c == clk
    | _ => true

end Netlist

end Graphiti.AtomicActions.Ecp5
