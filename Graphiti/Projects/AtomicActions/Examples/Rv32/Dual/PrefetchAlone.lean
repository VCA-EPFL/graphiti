/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchLoose
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickAlone

/-!
# `prefetch` with memories that always answer

What `QuickAlone.lean` is for `quick`.  The ports for the memories are those of the 16 KB chip, and `far` is what the large table answers: any value.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Lowering
open Ecp5 hiding Cell
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- The layer of each cell. -/
def layers : List Nat := computed% layersOf looseNet.cells

/-- `ghost` is as for `quick`. -/
def aloneInputs : List Port :=
  prefetchNet.ports.filter (fun p => p.name ∈ ["clk", "ibus_resp_data", "dbus_resp_data", "mmio_req_ready", "mmio_resp_valid", "mmio_resp_data"]) ++
    [⟨"words", .input, wiresOf word0 ++ wiresOf word1⟩, ⟨"loaded", .input, wiresOf putLoad⟩, ⟨"far", .input, wiresOf far⟩, ⟨"ghost", .input, wiresOf ghostIn⟩]

def floating : List Nat := computed% undriven aloneInputs looseNet.cells

def alonePorts : List Port :=
  aloneInputs ++ [⟨"floating", .input, floating.map .net⟩] ++
    prefetchNet.ports.filter (fun p => p.name ∈ ["mmio_req_valid", "mmio_req_addr", "mmio_req_data", "mmio_req_sel", "mmio_req_we", "mmio_resp_ready"]) ++
    [⟨"rom_enable", .output, [.net spare]⟩, ⟨"rom_address", .output, ((wiresOf ireqA).drop 3).take 11⟩, ⟨"rom_load", .output, wiresOf free⟩,
      ⟨"ram_enable", .output, [.net (spare + 2)]⟩, ⟨"ram_writes", .output, wiresOf puts⟩, ⟨"ram_off", .output, (wiresOf dreqA).drop 31⟩,
      ⟨"ram_address", .output, ((wiresOf dreqA).drop 2).take 12⟩, ⟨"ram_data", .output, wiresOf dreqD⟩, ⟨"ram_load", .output, wiresOf moves⟩]

/-- Some layers of `alone`. -/
def partOf (k n : Nat) : List Cell := layersAt layers looseNet.cells k n

/-- What `alone` is.  In `alone`, all is computed. -/
def ordered : YosysModule where
  name := "prefetch_alone"
  ports := alonePorts
  cells := partOf 0 1 ++ partOf 1 1 ++ partOf 2 2 ++ partOf 4 10
  inits := looseNet.inits

noncomputable def cells0 : List Cell := computed% partOf 0 1
noncomputable def cells1 : List Cell := computed% partOf 1 1
noncomputable def cells2 : List Cell := computed% partOf 2 2
noncomputable def cells4 : List Cell := computed% partOf 4 10

theorem cells0_eq : cells0 = partOf 0 1 := by decide +kernel
theorem cells1_eq : cells1 = partOf 1 1 := by decide +kernel
theorem cells2_eq : cells2 = partOf 2 2 := by decide +kernel
theorem cells4_eq : cells4 = partOf 4 10 := by decide +kernel

@[implemented_by ordered]
noncomputable def alone : YosysModule where
  name := "prefetch_alone"
  ports := computed% alonePorts
  cells := cells0 ++ cells1 ++ cells2 ++ cells4
  inits := looseNet.inits

theorem alone_cells : alone.cells = partOf 0 1 ++ partOf 1 1 ++ partOf 2 2 ++ partOf 4 10 := by
  rw [← cells0_eq, ← cells1_eq, ← cells2_eq, ← cells4_eq]
  rfl

theorem layers_fit : fitsIn layers looseNet.cells 14 = true := by decide +kernel

theorem mem_alone {c : Cell} (h : c ∈ unordered more prefetchNet) : c ∈ alone.cells := by
  obtain ⟨k, small, m⟩ := mem_layers layers_fit (unordered_eq ▸ h)
  have m : ∀ a n, a ≤ k → k < a + n → c ∈ partOf a n := m
  simp only [alone_cells, List.mem_append]
  grind

end Graphiti.AtomicActions.Rv32.Dual.Prefetch
