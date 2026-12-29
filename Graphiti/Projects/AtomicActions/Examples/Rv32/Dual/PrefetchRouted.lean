/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchPlaced
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchLive.Part1
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchLive.Part2
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchLive.Part3

/-!
# The placed and routed chip of `prefetch` runs one instruction at a time

- `prefetch_placed_correct`: for each program and all data, what happens at the pads of the chip is what a processor does that runs one instruction at a time.
  The program and the data memory repeat every 16 KB, below the addresses of the devices.
- `prefetch_placed_runs`: the chip has executions, for each program, for all data and for all that is connected to its pads.

`PrefetchPlaced.lean` has the connection of the clocks and of the pads.  The delays are not part of this.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

open Lowering Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.Ecp5 (Placement)
open Graphiti.RTLIL.Json hiding Cell

/-- **The placed and routed chip, seen from its pads, runs one instruction at a time**, for each program and data. -/
theorem prefetch_placed_correct (rom : Nat → Word) (data : Mem) :
    { circuit prefetchRouted.shell board with init_state := onFpga.Runs (firstContents rom data) } ⊑_sync
      downliftRV (system (simple dev) (repeats 4096 rom) data Prefetch.has (wrap 4096)).toModule :=
  syncRefines_trans (prefetch_placed rom data) (Prefetch.on_memories_correct rom data)

kernel_all live 10

theorem routed_live : prefetchRouted.Live ranks := by
  have s := liveOnce
  simp only [Placement.startLive.raw_eq, Placement.booksLive.raw_eq, Placement.memoriesLive.raw_eq, Bool.and_eq_true] at s
  have t := live.all
  simp only [live, Placement.tilesLive.raw_eq] at t
  exact ⟨s.1.1, sizes.1 ▸ t, s.1.2, s.2⟩

/-- **The chip has executions**, for all that is around it: `e` is its state, `out e` are the inputs that it gives in a cycle. -/
theorem prefetch_placed_runs (rom : Nat → Word) (data : Mem) {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E) :
    ∃ (env : NetEnv) (e : Nat → E), onFpga.Runs (firstContents rom data) env ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ a ∈ prefetchRouted.inputs, ∀ t, evalBitsW env t a.2.length (a.2.map .net) = out (e t) a.1 a.2.length :=
  routed_live.runs (routed_checked _ _) _ e₀ out next

/-- The inputs are the clock and what the devices give. -/
theorem prefetch_placed_inputs : prefetchRouted.inputs.map (fun a => (a.1, a.2.length)) =
    [("clk", 1), ("mmio_resp_valid", 1), ("mmio_resp_data", 32), ("mmio_req_ready", 1)] := by decide +kernel

end Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced

#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_placed_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.PrefetchPlaced.prefetch_placed_runs
