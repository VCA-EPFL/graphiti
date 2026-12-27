/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Wire

/-!
# Routes

The setting of the multiplexers says for each wire what drives it.  `follow` goes back from a wire to the first one that no multiplexer
drives: an output of a slice, or a wire that comes from another tile.

- `follow_cycles`: in cycles, both ends have the same value.
- `follow_time`: in time, the delays add up.

A loop of wires has no such end, and `follow` finds none.  Nothing is then known about the wire.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json Graphiti.RTLIL.Timed

/-- What drives each wire, if a multiplexer does. -/
abbrev Drivers := Wire → Option Wire

/-- The other end of the route to `w`, and its delay.  `fuel` is a bound for the number of multiplexers. -/
def follow (drv : Drivers) (d : Delays) : (fuel : Nat) → Wire → Option (Wire × Nat × Nat)
  | fuel, w =>
    match drv w with
    | none => some (w, 0, 0)
    | some s =>
      match fuel with
      | 0 => none
      | fuel + 1 => (follow drv d fuel s).map fun r => (r.1, r.2.1 + (d w).1, r.2.2 + (d w).2)

section

variable {drv : Drivers} {d : Delays} {fuel : Nat} {w s : Wire} {e : Nat × Nat}

theorem follow_cycles {env : NetEnv} (h : ∀ w s, drv w = some s → ∀ t, env t w = env t s)
    (f : follow drv d fuel w = some (s, e)) (t : Nat) : env t w = env t s := by
  induction fuel generalizing w e with
  | zero => unfold follow at f; grind
  | succ fuel ih =>
    unfold follow at f
    cases hw : drv w with
    | none => simp_all
    | some v =>
      simp only [hw, Option.map_eq_some_iff] at f
      obtain ⟨⟨s', e'⟩, f, ⟨⟩⟩ := f
      rw [h w v hw t, ih f]

theorem follow_time {ns : NsNetEnv} (h : ∀ w s, drv w = some s → HasCombDelay (d w).1 (d w).2 id (wave ns s) (wave ns w))
    (f : follow drv d fuel w = some (s, e)) : HasCombDelay e.1 e.2 id (wave ns s) (wave ns w) := by
  induction fuel generalizing w e with
  | zero =>
    unfold follow at f
    split at f
    · simp only [Option.some.injEq, Prod.mk.injEq] at f
      obtain ⟨rfl, rfl⟩ := f
      apply hasCombDelay_id
    · simp at f
  | succ fuel ih =>
    unfold follow at f
    cases hw : drv w with
    | none =>
      simp only [hw, Option.some.injEq, Prod.mk.injEq] at f
      obtain ⟨rfl, rfl⟩ := f
      apply hasCombDelay_id
    | some v =>
      simp only [hw, Option.map_eq_some_iff] at f
      obtain ⟨⟨s', e'⟩, f, ⟨⟩⟩ := f
      apply (ih f).comp (h w v hw)

end

/-! ## All routes of a circuit

`arcs` are the multiplexers that are set, as pairs `(snk, src)`. -/

variable (arcs : List (Wire × Wire)) (d : Delays)

def drivers : Drivers := fun w => (arcs.find? (·.1 == w)).map (·.2)

/-- One arc for each wire in `ends` that is driven: from the other end of its route.  The wires between are gone. -/
def shorten (ends : List Wire) : List (Wire × Wire) :=
  (ends.filter fun w => (drivers arcs w).isSome).filterMap fun w => (follow (drivers arcs) d arcs.length w).map fun r => (w, r.1)

/-- The delays of the new arcs: those of the whole routes. -/
def total : Delays := fun w =>
  match drivers arcs w, follow (drivers arcs) d arcs.length w with
  | some _, some r => r.2
  | _, _ => d w

variable {arcs d} {ends : List Wire}

theorem drivers_mem {w s : Wire} (h : drivers arcs w = some s) : (w, s) ∈ arcs := by
  simp only [drivers, Option.map_eq_some_iff] at h
  obtain ⟨⟨w', s'⟩, h, rfl⟩ := h
  have := List.find?_some h
  have := List.mem_of_find?_eq_some h
  simp_all

theorem shorten_cycles {env : NetEnv} (h : ∀ a ∈ arcs, cellValid env (arc a.1 a.2)) :
    ∀ a ∈ shorten arcs d ends, cellValid env (arc a.1 a.2) := by
  intro a ha
  simp only [shorten, List.mem_filterMap, Option.map_eq_some_iff] at ha
  obtain ⟨w, -, r, f, rfl⟩ := ha
  refine arc_valid.mpr (follow_cycles (fun w s hw => arc_valid.mp (h _ (drivers_mem hw))) f)

theorem shorten_time {ns : NsNetEnv} {clk : ClockDomain} {rt : RegTiming}
    (h : ∀ a ∈ arcs, cellTimedValid (timing d rt) clk ns (arc a.1 a.2)) :
    ∀ a ∈ shorten arcs d ends, cellTimedValid (timing (total arcs d) rt) clk ns (arc a.1 a.2) := by
  intro a ha
  simp only [shorten, List.mem_filterMap, List.mem_filter, Option.map_eq_some_iff] at ha
  obtain ⟨w, ⟨-, hw⟩, r, f, rfl⟩ := ha
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp hw
  have e : total arcs d w = r.2 := by simp [total, hs, f]
  rw [arc_timed, e]
  refine follow_time (fun w s hw => arc_timed.mp (h _ (drivers_mem hw))) f

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.follow_cycles
#print axioms Graphiti.Ecp5.follow_time
