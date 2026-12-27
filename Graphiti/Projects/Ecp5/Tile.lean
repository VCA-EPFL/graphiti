/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Plc2
import Graphiti.Projects.Ecp5.Route
import Graphiti.Projects.Ecp5.Slice

/-!
# A logic tile of the ECP5: four slices and the multiplexers around them

The tile is the same everywhere on the chip: `plc2` lists its multiplexers.  A `Tile` is only the setting of each part, and `Tile.cells` is the
circuit that it then is.

**The border** (`border_cycles`, `border_time`).  Seen from outside, a tile is its slices, and one arc for each wire that a slice reads or
that leaves the tile.  The multiplexers and the wires between them are gone, and their delays are in the arcs that are left.  This is proved once,
for all settings and all places.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Graphiti.RTLIL.Timed

structure Tile where
  /-- For each multiplexer of `plc2`, which input it takes, if any. -/
  picks : List (Option Nat)
  a : Slice
  b : Slice
  c : Slice
  d : Slice

/-- **An assumption about the chip**: the reset of a slice is 0 when no multiplexer drives it.  Any other wire that nothing drives has any
value.  Every design with a register without reset needs this. -/
def idle : List Wire := (List.range 4).map (pinLSR (tile 0 0))

/-- The place of a tile, from the place of the tile `(0, 0)`. -/
abbrev Place := Nat

namespace Tile

/-- The numbers that `Slice.lean` uses for the inputs of slices are those of the database. -/
theorem wired : let o := Ecp5.tile 0 0
    (∀ i < 8, ∀ j < 4, slicePins.lookup s!"{["A", "B", "C", "D"].getD j ""}{i}_SLICE" = some (pin o i j)) ∧
    (∀ i < 8, slicePins.lookup s!"M{i}_SLICE" = some (pinM o i) ∧ slicePins.lookup s!"DI{i}_SLICE" = some (pinF o i)) ∧
    ∀ k < 4, slicePins.lookup s!"CE{k}_SLICE" = some (pinCE o k) ∧ slicePins.lookup s!"CLK{k}_SLICE" = some (pinCLK o k) ∧
      slicePins.lookup s!"LSR{k}_SLICE" = some (pinLSR o k) ∧ (k = 0 → slicePins.lookup "FCI_SLICE" = some (carryIn o k)) ∧
      slicePins.lookup s!"FXA{["A", "B", "C", "D"].getD k ""}_SLICE" = some (wideA o k) ∧
      slicePins.lookup s!"FXB{["A", "B", "C", "D"].getD k ""}_SLICE" = some (wideB o k) := by decide +kernel

variable (t : Tile) (o : Place)

/-- The slices with their numbers. -/
def slices : List (Slice × Nat) := [(t.a, 0), (t.b, 1), (t.c, 2), (t.d, 3)]

/-- The multiplexers that are set. -/
def arcs : List (Wire × Wire) :=
  (plc2.zip t.picks).filterMap fun m => m.2.bind fun p => m.1.choices[p]?.map fun c => (o + m.1.sink, o + c.2)

/-- The resets that are not driven. -/
def resets : List Wire := (idle.map (o + ·)).filter fun w => (drivers (t.arcs o) w).isNone

/-- What is not routing. -/
def logic : List Cell :=
  t.slices.flatMap (fun s => s.1.cells (o + tile 0 0) s.2) ++ (t.resets o).map (lut 0 [])

/-- **The circuit of a tile.** -/
def cells : List Cell := (t.arcs o).map (fun a => arc a.1 a.2) ++ t.logic o

def inits : List (Wire × Bool) := t.slices.flatMap fun s => s.1.inits (o + tile 0 0) s.2

/-- The wires that matter outside of the routing: those that slices read, and those that other tiles can see. -/
def ends : List Wire := reads (o + tile 0 0) ++ (plc2.filter (·.out)).map (o + ·.sink)

/-- The same tile without the inside of its routing. -/
def border (d : Delays) : List Cell := (shorten (t.arcs o) d (ends o)).map (fun a => arc a.1 a.2) ++ t.logic o

variable {t o} {d : Delays}

/-- **In cycles, a tile does what its border says.** -/
theorem border_cycles {env : NetEnv} (h : ∀ c ∈ t.cells o, cellValid env c) : ∀ c ∈ t.border o d, cellValid env c := by
  simp only [cells, border, List.forall_mem_append, List.forall_mem_map] at h ⊢
  refine ⟨shorten_cycles h.1, h.2⟩

/-- One route of a tile, in cycles. -/
theorem route_cycles {env : NetEnv} (h : ∀ c ∈ t.cells o, cellValid env c) {fuel : Nat} {w : Wire} {r : Wire × Nat × Nat}
    (f : follow (drivers (t.arcs o)) d fuel w = some r) (n : Nat) : env n w = env n r.1 := by
  simp only [cells, List.forall_mem_append, List.forall_mem_map] at h
  refine follow_cycles (fun w s hw => arc_valid.mp (h.1 _ (drivers_mem hw))) f n

/-- One route of a tile, in time. -/
theorem route_time {ns : NsNetEnv} {clk : ClockDomain} {rt : RegTiming} (h : ∀ c ∈ t.cells o, cellTimedValid (timing d rt) clk ns c)
    {fuel : Nat} {w : Wire} {r : Wire × Nat × Nat} (f : follow (drivers (t.arcs o)) d fuel w = some r) :
    HasCombDelay r.2.1 r.2.2 id (wave ns r.1) (wave ns w) := by
  simp only [cells, List.forall_mem_append, List.forall_mem_map] at h
  refine follow_time (fun w s hw => arc_timed.mp (h.1 _ (drivers_mem hw))) f

/-! ### In time -/

/-- No multiplexer drives an output of a slice. -/
theorem sinks_apart : ∀ m ∈ plc2, 0 < m.sink ∧ ¬ IsOutput (tile 0 0) m.sink := by decide +kernel

theorem arcs_sink {a : Wire × Wire} (h : a ∈ t.arcs o) : ∃ m ∈ plc2, a.1 = o + m.sink := by
  simp only [arcs, List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
  obtain ⟨⟨m, p⟩, h, -, -, -, -, rfl⟩ := h
  refine ⟨m, (List.of_mem_zip h).1, rfl⟩

theorem undriven {w : Wire} (h : w = 0 ∨ IsOutput (o + tile 0 0) w) : drivers (t.arcs o) w = none := by
  cases e : drivers (t.arcs o) w with
  | none => rfl
  | some s =>
    obtain ⟨m, hm, e⟩ := arcs_sink (drivers_mem e)
    have := sinks_apart m hm
    grind [IsOutput]

theorem logic_undriven {c : Cell} (h : c ∈ t.logic o) : drivers (t.arcs o) (driven c) = none := by
  simp only [logic, slices, List.mem_append, List.mem_flatMap, List.mem_map] at h
  rcases h with ⟨s, hs, h⟩ | ⟨w, h, rfl⟩
  · refine undriven (driven_output ?_ _ h)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    grind
  · simpa [resets, driven, lut] using (List.mem_filter.mp h).2

/-- **In time, a tile does what its border says**, with the delays of whole routes. -/
theorem border_time {ns : NsNetEnv} {clk : ClockDomain} {rt : RegTiming} (h : ∀ c ∈ t.cells o, cellTimedValid (timing d rt) clk ns c) :
    ∀ c ∈ t.border o d, cellTimedValid (timing (total (t.arcs o) d) rt) clk ns c := by
  simp only [cells, border, List.forall_mem_append, List.forall_mem_map] at h ⊢
  refine ⟨shorten_time h.1, fun c hc => timed_congr ?_ (h.2 c hc)⟩
  simp [total, logic_undriven hc]

end Tile

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.Tile.border_cycles
#print axioms Graphiti.Ecp5.Tile.border_time
