/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Memory
import Graphiti.Projects.Ecp5.Rename
import Graphiti.Projects.Ecp5.Database.Cib
import Graphiti.Projects.Ecp5.Database.Memories
import Graphiti.Projects.Ecp5.Database.Pads
import Graphiti.Projects.Ecp5.Database.Clocks25
import Graphiti.Projects.Ecp5.Database.Clocks85

/-!
# A whole chip

`Device.read` gives the circuit that the text of a configuration describes: all tiles that it names, and the long wires of the clock network between
them.  `Circuit.resolved` is this circuit without its routing: each input of a cell is what drives it, a constant or an output of
another cell.

**Pads.**  A pad has three wires: `padIn` is what comes from the outside, `padOut` is what the chip wants to drive, and it does when `padOff` is 0.

**Clocks.**  A cell in cycles does not look at its clock.  So it must be checked that all clocks of the resolved circuit are the same wire
(`Circuit.ClockedBy`).
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL.Json

/-! ## Circuits -/

structure Circuit where
  /-- The multiplexers that are set, and the connections that are always there: the wire that is driven, and the one that drives it. -/
  arcs : List (Wire × Wire) := []
  /-- The wires that are constant. -/
  ties : List (Wire × Bool) := []
  logic : List Cell := []
  /-- The registers at power-up. -/
  inits : List (Wire × Bool) := []

namespace Circuit

variable (c : Circuit)

def append (c d : Circuit) : Circuit := ⟨c.arcs ++ d.arcs, c.ties ++ d.ties, c.logic ++ d.logic, c.inits ++ d.inits⟩

def cells : List Cell := c.arcs.map (fun a => arc a.1 a.2) ++ c.ties.map (fun a => tie a.1 a.2) ++ c.logic

/-- What a run of the circuit is, in cycles. -/
def Runs (env : NetEnv) : Prop := (∀ i ∈ c.inits, env 0 i.1 = i.2) ∧ ∀ d ∈ c.cells, cellValid env d

/-- What drives a wire in the end: a constant, or a wire that no routing drives.  A route with more than 1000 steps is not followed. -/
def lookup (arcs : Tree Wire) (ties : Tree Bool) (w : Wire) : Bit :=
  match follow arcs.get (fun _ => (0, 0)) 1000 w with
  | some r => match ties.get r.1 with
    | some b => if b then .one else .zero
    | none => .net r.1
  | none => .net w

def source (w : Wire) : Bit := lookup (.ofList c.arcs) (.ofList c.ties) w

def resolved : List Cell :=
  let arcs := Tree.ofList c.arcs
  let ties := Tree.ofList c.ties
  c.logic.map (rename fun | .net w => lookup arcs ties w | b => b)

/-- All registers and memories have the clock `clk`, and take their inputs when it rises. -/
def ClockedBy (clk : Wire) : Prop := ∀ d ∈ c.resolved, ∀ k ∈ d.spec.clockDomains, k = ([.net clk], true)

/-- The wires that a cell drives. -/
def outputs (d : Cell) : List Wire :=
  let y : List Bit := match d.spec with
    | .lut _ _ _ y => y
    | .sdffe _ _ _ _ _ _ _ _ _ q => q
    | .mem _ _ _ _ _ _ rd => rd.flatMap MemRdPort.dataBits
    | .binary _ _ _ _ _ _ _ _ y => y
    | _ => []
  y.filterMap fun | .net w => some w | _ => none

/-- All wires that something drives. -/
def driven : List Wire := c.arcs.map (·.1) ++ c.ties.map (·.1) ++ c.logic.flatMap outputs

/-- No wire has two drivers. -/
def OneDriver : Prop := c.driven.Nodup

/-- A fast way to see it. -/
def oneDriver : Bool := (Tree.distinct 26 c.driven).isSome

theorem oneDriver_sound (h : c.oneDriver = true) : c.OneDriver := Tree.nodup_of_distinct h

instance {clk} : Decidable (c.ClockedBy clk) := by unfold ClockedBy; infer_instance

variable {c} {env : NetEnv}

theorem Runs.source (h : c.Runs env) (t : Nat) (w : Wire) : evalBit env t (c.source w) = env t w := by
  simp only [Runs, cells, List.forall_mem_append, List.forall_mem_map] at h
  unfold Circuit.source Circuit.lookup
  split
  · next r f =>
    have e := follow_cycles (fun w s hw => arc_valid.mp (h.2.1.1 _ (Tree.get_ofList hw))) f t
    split
    · next b hb =>
      have := tie_valid.mp (h.2.1.2 _ (Tree.get_ofList hb)) t
      rw [e, this]
      cases b <;> rfl
    · simpa using e.symm
  · rfl

/-- **The circuit without its routing.** -/
theorem Runs.resolved (h : c.Runs env) : ∀ d ∈ c.resolved, cellValid env d := by
  simp only [Circuit.resolved, List.forall_mem_map]
  intro d hd
  refine (rename_valid (env := env) (fun t b => ?_) d).mpr (h.2 d (by simp [cells, hd]))
  cases b with
  | net w => simpa only [evalBit, Circuit.source] using h.source t w
  | _ => rfl

end Circuit

/-! ## The text of a chip -/

/-- One tile of the text. -/
structure Block where
  /-- The name in the text, such as `MIB_R0C31:TMID_0`, and its parts. -/
  tile : Name
  kind : Name
  x : Nat
  y : Nat
  text : Text

structure Device where
  clocks : List (Name × List Mux)
  buffers : List (Wire × Wire)
  taps : Taps

def lfe5u25 : Device := ⟨clocks25K, buffers25K, taps25K⟩
def lfe5u85 : Device := ⟨clocks85K, buffers85K, taps85K⟩

/-- The long wires of the clock network.  The clocks of a tile come from a column of its row, and those of the column from the middle of
its quarter of the chip. -/
def Taps.link (t : Taps) (w : Wire) : Option (Wire × Wire) :=
  let n := w % 512
  let x := w / 512 % 256 - 8
  let y := w / (512 * 256) - 8
  if 129 ≤ n ∧ n < 145 then
    (t.columns.find? (x ≤ ·.right)).map fun c => (w, Ecp5.tile c.column y + (if x ≤ c.left then 276 else 292) + (n - 129))
  else if 308 ≤ n ∧ n < 324 then
    (t.columns.find? (·.column = x)).bind fun c =>
      let s := if y ≤ t.half then c.up else c.down
      let v := Ecp5.tile s.1 s.2 + n
      if v = w then none else some (w, v)
  else none

/-- The multiplexers of a tile that brings clocks to a row. -/
def tapMuxes : List Mux :=
  let digits := [n!"00", n!"01", n!"02", n!"03", n!"04", n!"05", n!"06", n!"07", n!"08", n!"09", n!"10", n!"11", n!"12", n!"13", n!"14", n!"15"]
  [(n!"L_HPBX", 276), (n!"R_HPBX", 292)].flatMap fun s => digits.zipIdx.map fun d =>
    ⟨.join [s.1, d.1, n!"00"], Ecp5.tile 0 0 + s.2 + d.2, false, [(.join [n!"G_VPTX", d.1, n!"00"], Ecp5.tile 0 0 + 308 + d.2)]⟩

namespace Block

variable (dev : Device) (b : Block)

def place : Place := 512 * b.x + 512 * 256 * b.y

/-- Move the connections to the place of the tile, and add the long wires that they use. -/
def moved (o : Place) (l : List (Wire × Wire)) : List (Wire × Wire) :=
  let l := l.map fun a => (o + a.1, o + a.2)
  l ++ (l.map (·.2)).eraseDups.filterMap dev.taps.link

/-- The constants of an interconnect tile, if none of them is also driven. -/
def constants (routes : List (Wire × Wire)) : Option (List (Wire × Bool)) :=
  let l := ties.filterMap fun k => (find b.text.enums k.1).map fun v => (b.place + k.2.1, (v = n!"1") ^^ k.2.2)
  if ∀ a ∈ l, a.1 ∉ routes.map (b.place + ·.1) then some l else none

/-- **What one tile of the text means.**  A tile that is not described must not have connections. -/
def read : Option Circuit :=
  if b.kind = n!"PLC2" then
    b.text.tile.map fun t => ⟨moved dev b.place t.routes, (t.resets b.place).map (·, false),
      t.slices.flatMap fun s => s.1.cells (b.place + Ecp5.tile 0 0) s.2, t.inits b.place⟩
  else if b.kind ∈ cibKinds then do
    let r ← settings cib b.text.arcs
    return { arcs := moved dev b.place r, ties := ← b.constants r }
  else if b.kind = n!"TAP_DRIVE" ∨ b.kind = n!"TAP_DRIVE_CIB" then
    (settings tapMuxes b.text.arcs).map fun r => { arcs := moved dev b.place r }
  else match find dev.clocks b.tile, find padKinds b.kind with
    | some k, _ => if b.text.enums = [] then (settings k b.text.arcs).map fun r => { arcs := r } else none
    | none, some k => (settings k.1 b.text.arcs).map fun r => { arcs := moved dev b.place (r ++ k.2) }
    | none, none => if b.text.arcs = [] then some {} else none

/-- The block memory that begins in this tile.  Its inside has the wires from 340. -/
def memory (tied : Wire → Option Bool) : Option (List Cell) :=
  (find memoryKinds b.kind).map fun k => b.text.memory k.1 (k.2.1.at b.place) (k.2.2.at b.place) tied (Ecp5.tile b.x b.y + 340)

end Block

/-- **The circuit that a text describes.**  The block memories are read last, because the other tiles say which of their pins are constant. -/
def Device.read (dev : Device) (l : List Block) (memories : List Block := []) : Option Circuit := do
  let c : Circuit := (← l.mapM (Block.read dev)).foldr Circuit.append { arcs := dev.buffers }
  let ties := Tree.ofList c.ties
  return { c with logic := (← memories.mapM (Block.memory · ties.get)).flatten ++ c.logic }

/-- The wires of the pads, `p` from `A` (0) to `D` (3), in the tile `(x, y)` that has them. -/
def padIn (x y p : Nat) : Wire := tile x y + 324 + p
def padOut (x y p : Nat) : Wire := tile x y + 328 + p
def padOff (x y p : Nat) : Wire := tile x y + 332 + p

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.Circuit.Runs.resolved
