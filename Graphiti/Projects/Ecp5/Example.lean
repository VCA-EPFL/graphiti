/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Config

/-!
# One tile of a real design

The design is an accumulator of 8 bits, `s <= s + a`, placed and routed by nextpnr.  `text` is what it wrote for the tile in row 36 and column 29, which
has six of the eight registers and their adders.
-/

namespace Graphiti.Ecp5.Example

open Graphiti.RTLIL Graphiti.RTLIL.Json Graphiti.RTLIL.Timed

def text : Text where
  arcs := [
    ("H00L0000", "V02N0001"), ("A0", "H01E0001"), ("A2", "V00T0000"), ("A3", "V02N0701"), ("A4", "V02N0301"), ("A5", "Q5"),
    ("A6", "H00L0000"), ("A7", "Q7"), ("B2", "V02N0101"), ("B3", "Q3"), ("B4", "H00R0000"), ("B5", "V02S0701"), ("B6", "V00B0000"),
    ("B7", "W1_H02E0101"), ("CLK0", "G_HPBX0000"), ("E3_H06E0203", "Q7"), ("E3_H06E0303", "Q5"), ("F2", "F2_SLICE"), ("F3", "F3_SLICE"),
    ("F4", "F4_SLICE"), ("F5", "F5_SLICE"), ("F6", "F6_SLICE"), ("F7", "F7_SLICE"), ("H00R0000", "Q4"), ("MUXCLK1", "CLK0"),
    ("MUXCLK2", "CLK0"), ("MUXCLK3", "CLK0"), ("N1_V01N0101", "Q4"), ("N3_V06N0103", "Q2"), ("V00B0000", "Q6"), ("V00T0000", "Q2"),
    ("W3_H06W0003", "Q3"), ("W3_H06W0303", "Q6")]
  words := [
    ("SLICED.K1.INIT", "0110011001101100"), ("SLICED.K0.INIT", "0110011001101010"), ("SLICEC.K1.INIT", "0110011001101100"),
    ("SLICEC.K0.INIT", "0110011001101010"), ("SLICEB.K1.INIT", "0110011001101010"), ("SLICEB.K0.INIT", "0110011001101100"),
    ("SLICEA.K1.INIT", "1111111111111111"), ("SLICEA.K0.INIT", "0000000000001010")]
  enums := [
    ("SLICED.MODE", "CCU2"), ("SLICED.CCU2.INJECT1_1", "NO"), ("SLICED.C1MUX", "1"), ("SLICED.D1MUX", "1"),
    ("SLICED.CCU2.INJECT1_0", "NO"), ("SLICED.C0MUX", "1"), ("SLICED.D0MUX", "1"), ("SLICEC.MODE", "CCU2"),
    ("SLICEC.CCU2.INJECT1_1", "NO"), ("SLICEC.C1MUX", "1"), ("SLICEC.D1MUX", "1"), ("SLICEC.CCU2.INJECT1_0", "NO"), ("SLICEC.C0MUX", "1"),
    ("SLICEC.D0MUX", "1"), ("SLICEB.MODE", "CCU2"), ("SLICEB.CCU2.INJECT1_1", "NO"), ("SLICEB.C1MUX", "1"), ("SLICEB.D1MUX", "1"),
    ("SLICEB.CCU2.INJECT1_0", "NO"), ("SLICEB.C0MUX", "1"), ("SLICEB.D0MUX", "1"), ("SLICEA.MODE", "CCU2"),
    ("SLICEA.CCU2.INJECT1_1", "YES"), ("SLICEA.A1MUX", "1"), ("SLICEA.B1MUX", "1"), ("SLICEA.C1MUX", "1"), ("SLICEA.D1MUX", "1"),
    ("SLICEA.CCU2.INJECT1_0", "NO"), ("SLICEA.B0MUX", "1"), ("SLICEA.C0MUX", "1"), ("SLICEA.D0MUX", "1"), ("SLICED.GSR", "DISABLED"),
    ("SLICED.REG0.SD", "1"), ("SLICED.REG0.REGSET", "RESET"), ("SLICED.REG0.LSRMODE", "LSR"), ("SLICED.CEMUX", "1"),
    ("LSR0.SRMODE", "LSR_OVER_CE"), ("LSR0.LSRMUX", "LSR"), ("LSR1.SRMODE", "LSR_OVER_CE"), ("LSR1.LSRMUX", "LSR"), ("CLK0.CLKMUX", "CLK"),
    ("SLICEC.GSR", "DISABLED"), ("SLICEC.REG1.SD", "1"), ("SLICEC.REG1.REGSET", "RESET"), ("SLICEC.REG1.LSRMODE", "LSR"),
    ("SLICEC.CEMUX", "1"), ("SLICEC.REG0.SD", "1"), ("SLICEC.REG0.REGSET", "RESET"), ("SLICEC.REG0.LSRMODE", "LSR"),
    ("SLICED.REG1.SD", "1"), ("SLICED.REG1.REGSET", "RESET"), ("SLICED.REG1.LSRMODE", "LSR"), ("SLICEB.GSR", "DISABLED"),
    ("SLICEB.REG1.SD", "1"), ("SLICEB.REG1.REGSET", "RESET"), ("SLICEB.REG1.LSRMODE", "LSR"), ("SLICEB.CEMUX", "1"),
    ("SLICEB.REG0.SD", "1"), ("SLICEB.REG0.REGSET", "RESET"), ("SLICEB.REG0.LSRMODE", "LSR")]

def place : Place := 512 * 29 + 512 * 256 * 36

/-- The first wire of the tile. -/
abbrev o : Wire := place + tile 0 0

/-- The multiplexer `V00T0000`, between the output `Q2` and the input `A2` of the adder. -/
abbrev between : Wire := o + 181

/-- Two delays of the database for speed grade 8, in ps, rounded outwards: `q_to_span0vt`, and `span0vt_to_a` with one reader.  Nothing is said about
the others: they are 0 here, and the route does not use them. -/
def delays : Delays := fun w => if w = between then (136, 141) else if w = pin o 2 0 then (232, 362) else (0, 0)

/-- What drives `A2` in the text: `Q2`, through the multiplexer between them.  The delays are added. -/
theorem route : ∃ t, text.tile = some t ∧ drivers (t.arcs place) (pin o 2 0) = some between ∧
    follow (drivers (t.arcs place)) delays 4 (pin o 2 0) = some (outQ o 2, 368, 503) := by
  have h : text.tile.any (fun t => drivers (t.arcs place) (pin o 2 0) = some between ∧
    follow (drivers (t.arcs place)) delays 4 (pin o 2 0) = some (outQ o 2, 368, 503)) = true := by decide +kernel
  cases e : text.tile <;> simp_all

variable {t : Tile} (ht : text.tile = some t)
include ht

/-- **In cycles**, the adder reads the register. -/
theorem feedback {env : NetEnv} (h : ∀ c ∈ t.cells place, cellValid env c) (n : Nat) : env n (pin o 2 0) = env n (outQ o 2) := by
  obtain ⟨_, e, -, f⟩ := route
  cases ht.symm.trans e
  refine Tile.route_cycles h f n

/-- **In time**, it sees each stable value of the register 368 to 503 ps later. -/
theorem feedback_time {ns : NsNetEnv} {clk : ClockDomain} {rt : RegTiming} (h : ∀ c ∈ t.cells place, cellTimedValid (timing delays rt) clk ns c) :
    HasCombDelay 368 503 id (wave ns (outQ o 2)) (wave ns (pin o 2 0)) := by
  obtain ⟨_, e, -, f⟩ := route
  cases ht.symm.trans e
  refine Tile.route_time h f

end Graphiti.Ecp5.Example

#print axioms Graphiti.Ecp5.Example.feedback
#print axioms Graphiti.Ecp5.Example.feedback_time
