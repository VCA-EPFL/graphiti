/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickLoose

/-!
# `quick` with memories that always answer

The mapped netlist is not `quick` for every behaviour of the memories: only for memories that take each request and answer it in the next cycle.
`alone` is `quick` with cells that say this.  More things differ, so that it can be compared with the parts of the chip:

- the registers that take the words of the memories (`loads`) are gone, because on the chip they are in the block memories.  Their wires are inputs
  (`words`, `loaded`), and what the memories get are outputs;
- a few registers have copies, which `Ecp5/Invariants.lean` needs (`limited`);
- wires of `quick` that nothing drives are inputs (`floating`);
- the cells are in dependency order (`layer`), as `exec` wants them.

`QuickLoose.lean` has the cells, and this file their order.  `quick_of_alone` (`QuickOnChip.lean`) says that an execution of `alone` is one of `quick`, if the
registers that are gone do what registers do.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Ecp5 hiding Cell
open Fast (bad0)
open Exp (mux)
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## Dependency order -/

/-- The elements of a list that are in the layer `k`; the first list has the layer of each element. -/
def layer {α : Type} (k : Nat) : List Nat → List α → List α
  | i :: L, a :: l => bif i.beq k then a :: layer k L l else layer k L l
  | _, _ => []

theorem mem_layer {α : Type} {L : List Nat} {l : List α} {a : α} (n : L.length = l.length) (h : a ∈ l) : ∃ k ∈ L, a ∈ layer k L l := by
  induction L generalizing l with
  | nil => cases l <;> simp_all
  | cons i L ih =>
    obtain _ | ⟨b, l⟩ := l
    · simp at n
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨i, by simp, by simp [layer]⟩
    · obtain ⟨k, m, h⟩ := ih (by simpa using n) h
      exact ⟨k, by simp [m], by cases e : i.beq k <;> simp [layer, e, h]⟩

/-- The layer of each cell: after all those that drive its wires. -/
def layersOf (cells : List Cell) : List Nat := Id.run do
  let shapes := (cells.map fun c => (now (fun _ _ _ => 0) c.spec).map Driver.shape).toArray
  let mut drives : Std.HashMap Nat Nat := {}
  for h : i in [0:shapes.size] do for s in shapes[i] do for b in s.out do
    if let some n := netOf b then drives := drives.insert n i
  let mut out := Array.replicate shapes.size 0
  let mut change := true
  while change do
    change := false
    for h : i in [0:shapes.size] do for s in shapes[i] do for b in s.reads do
      if let some j := netOf b >>= (drives[·]?) then
        if out[i]! ≤ out[j]! then out := out.set! i (out[j]! + 1); change := true
  return out.toList

/-- The cells of `layer k` for `n` numbers `k`. -/
def layersAt (layers : List Nat) (cells : List Cell) (k n : Nat) : List Cell := (List.range n).flatMap fun i => layer (k + i) layers cells

/-- Each cell has a layer below `n`. -/
def fitsIn (layers : List Nat) (cells : List Cell) (n : Nat) : Bool := layers.length.beq cells.length && layers.all (Nat.blt · n)

theorem mem_layers {layers : List Nat} {cells : List Cell} {n : Nat} (fit : fitsIn layers cells n = true) {c : Cell} (h : c ∈ cells) :
    ∃ k < n, ∀ a m, a ≤ k → k < a + m → c ∈ layersAt layers cells a m := by
  simp only [fitsIn, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at fit
  obtain ⟨k, hk, m⟩ := mem_layer fit.1 h
  exact ⟨k, fit.2 k hk, fun a m _ _ => List.mem_flatMap.mpr ⟨k - a, by grind, by grind⟩⟩

/-! ## The netlist -/

/-- The layer of each cell. -/
def layers : List Nat := computed% layersOf looseNet.cells

/-- `unused` has the outputs of the data memory that nothing reads.  The chip has other values than `quick` in one register, and `ghost` brings them in. -/
def aloneInputs : List Port :=
  quickNet.ports.filter (fun p => p.name ∈ ["clk", "ibus_resp_data", "dbus_resp_data", "mmio_req_ready", "mmio_resp_valid", "mmio_resp_data"]) ++
    [⟨"unused", .input, bus 4 (spare + 4)⟩, ⟨"words", .input, wiresOf word0 ++ wiresOf word1⟩, ⟨"loaded", .input, wiresOf putLoad⟩, ⟨"ghost", .input, wiresOf ghostIn⟩]

/-- The wires that something reads and nothing drives.  `quick` has them because it takes over words of `fast` that it does not need. -/
def undriven (inputs : List Port) (cells : List Cell) : List Nat := Id.run do
  let wires := List.filterMap netOf
  let driven := Std.HashSet.ofList (inputs.flatMap (wires ·.bits) ++ cells.flatMap fun c => (now (fun _ _ _ => 0) c.spec ++ (reg? c.spec).toList).flatMap (wires ·.out))
  return ((cells.flatMap fun c => wires (cellPins c.spec)).filter (!driven.contains ·)).eraseDups

def floating : List Nat := computed% undriven aloneInputs looseNet.cells

def alonePorts : List Port :=
  aloneInputs ++ [⟨"floating", .input, floating.map .net⟩] ++
    quickNet.ports.filter (fun p => p.name ∈ ["mmio_req_valid", "mmio_req_addr", "mmio_req_data", "mmio_req_sel", "mmio_req_we", "mmio_resp_ready"]) ++
    [⟨"rom_enable", .output, [.net spare]⟩, ⟨"rom_address", .output, ((wiresOf ireqA).drop 3).take 9⟩, ⟨"rom_load", .output, wiresOf free⟩,
      ⟨"ram_enable", .output, [.net (spare + 2)]⟩, ⟨"ram_write", .output, wiresOf dreqW⟩, ⟨"ram_lanes", .output, wiresOf dreqS⟩,
      ⟨"ram_address", .output, ((wiresOf dreqA).drop 2).take 10⟩, ⟨"ram_data", .output, wiresOf dreqD⟩, ⟨"ram_load", .output, wiresOf moves⟩]

/-- Some layers of `alone`. -/
def partOf (k n : Nat) : List Cell := layersAt layers looseNet.cells k n

/-- What `alone` is.  In `alone`, all is computed. -/
def ordered : YosysModule where
  name := "quick_alone"
  ports := alonePorts
  cells := partOf 0 1 ++ partOf 1 1 ++ partOf 2 2 ++ partOf 4 10
  inits := looseNet.inits

-- the kernel compares these lists with the ones above; one list alone would be too long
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
  name := "quick_alone"
  ports := computed% alonePorts
  cells := cells0 ++ cells1 ++ cells2 ++ cells4
  inits := looseNet.inits

theorem alone_cells : alone.cells = partOf 0 1 ++ partOf 1 1 ++ partOf 2 2 ++ partOf 4 10 := by
  rw [← cells0_eq, ← cells1_eq, ← cells2_eq, ← cells4_eq]
  rfl

theorem layers_fit : fitsIn layers looseNet.cells 14 = true := by decide +kernel

theorem mem_alone {c : Cell} (h : c ∈ unordered shakes quickNet) : c ∈ alone.cells := by
  obtain ⟨k, small, m⟩ := mem_layers layers_fit (unordered_eq ▸ h)
  have m : ∀ a n, a ≤ k → k < a + n → c ∈ partOf a n := m
  simp only [alone_cells, List.mem_append]
  grind

end Graphiti.AtomicActions.Rv32.Dual
