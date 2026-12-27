/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Example.Text

/-!
# One tile of a real design

The tile in row 36 and column 29 of the accumulator (`Text.lean`) has six of the eight registers and their adders.
-/

namespace Graphiti.Ecp5.Example

open Graphiti.RTLIL Graphiti.RTLIL.Json Graphiti.RTLIL.Timed

/-- What nextpnr wrote for this tile. -/
noncomputable def tileText : Text := ((text.logic.get (29 + 8 + 256 * (36 + 8))).map (·.text)).getD {}

def place : Place := 512 * 29 + 512 * 256 * 36

/-- The first wire of the tile. -/
abbrev o : Wire := place + tile 0 0

/-- The multiplexer `V00T0000`, between the output `Q2` and the input `A2` of the adder. -/
abbrev between : Wire := o + 181

/-- Two delays of the database for speed grade 8, in ps, rounded outwards: `q_to_span0vt`, and `span0vt_to_a` with one reader.  Nothing is said about
the others: they are 0 here, and the route does not use them. -/
def delays : Delays := fun w => if w = between then (136, 141) else if w = pin o 2 0 then (232, 362) else (0, 0)

/-- What drives `A2` in the text: `Q2`, through the multiplexer between them.  The delays are added. -/
theorem route : ∃ t, tileText.tile = some t ∧ drivers (t.arcs place) (pin o 2 0) = some between ∧
    follow (drivers (t.arcs place)) delays 4 (pin o 2 0) = some (outQ o 2, 368, 503) := by
  have h : tileText.tile.any (fun t => drivers (t.arcs place) (pin o 2 0) = some between ∧
    follow (drivers (t.arcs place)) delays 4 (pin o 2 0) = some (outQ o 2, 368, 503)) = true := by decide +kernel
  cases e : tileText.tile <;> simp_all

variable {t : Tile} (ht : tileText.tile = some t)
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
