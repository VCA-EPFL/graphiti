/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Tile

/-!
# The text of a configuration

`nextpnr` writes a design as text, and `ecppack` makes the bits of the chip from it.  `Text` is what this text says about one tile, and
`Text.tile` is its meaning for a logic tile.  The settings of the four slices are kept apart (`SLICEA.MODE` is `.MODE` in the first one): most slices
of a chip have the same settings, and the kernel then reads them once.

A connection that the chip does not have is an error.  A setting that `Slice.lean` does not describe is not one: the part is then left
out, so its outputs have any value.  The same is true for a slice whose mode is not in the text.  Any other setting that is absent has the default
of the database.
-/

namespace Graphiti.Ecp5

abbrev Enums := List (Name × Name)

structure Settings where
  /-- The tables and other numbers, the highest digit first. -/
  words : List (Name × Nat) := []
  enums : Enums := []

structure Text extends Settings where
  /-- Which wire each multiplexer takes. -/
  arcs : List (Name × Name) := []
  /-- The settings of the slices `A` to `D`, for a logic tile. -/
  slices : List Settings := []

/-! ## Settings

These functions get only what they look at, and no other part of the text: the kernel computes the same term only once. -/

namespace Enums

variable (t : Enums)

def enum (name : List Name) (default : Name) : Name := (find t (Name.join name)).getD default

/-- The clock and the reset of the whole tile have the form that `Reg.cell` describes. -/
def plain : Bool :=
  [n!"0", n!"1"].all fun i => t.enum [n!"CLK", i, n!".CLKMUX"] n!"CLK" = n!"CLK" ∧ t.enum [n!"LSR", i, n!".LSRMUX"] n!"LSR" = n!"LSR" ∧
    t.enum [n!"LSR", i, n!".SRMODE"] n!"LSR_OVER_CE" = n!"LSR_OVER_CE"

/-! The settings of a slice.  `plain` is about the tile. -/

def reg (plain : Bool) (i : Name) : Option Reg :=
  if plain ∧ t.enum [n!".GSR"] n!"ENABLED" = n!"DISABLED" ∧ t.enum [n!".REG", i, n!".LSRMODE"] n!"LSR" = n!"LSR" then
    some ⟨t.enum [n!".REG", i, n!".REGSET"] n!"SET" = n!"SET", t.enum [n!".REG", i, n!".SD"] n!"1" = n!"0"⟩
  else none

def ones (i : Name) : List Nat :=
  (List.range 4).filter fun j => t.enum [n!".", [n!"A", n!"B", n!"C", n!"D"].getD j 0, i, n!"MUX"] n!"" = n!"1"

def enable (name : List Name) (default : Name) : Enable :=
  let e := t.enum name default
  if e = n!"0" then .never else if e = n!"1" then .always else if e = n!"INV" then .inverted else .wire

/-- `writes` says that slice C gives the address and the data for memories, and `first` that this is slice A or B. -/
def mode (plain writes first : Bool) : Mode :=
  let mode := t.enum [n!".MODE"] n!""
  if mode = n!"LOGIC" then .logic
  else if mode = n!"CCU2" ∧ [n!"0", n!"1"].all fun i => t.enum [n!".CCU2.INJECT1_", i] n!"YES" ∈ [n!"YES", n!"NO"] then .carry
  else if mode = n!"DPRAM" ∧ writes ∧ t.enable [n!".WREMUX"] n!"WRE" ≠ .inverted ∧ plain ∧ first then .memory
  else .other

/-- The inputs `M` are wires, not constants. -/
def wired : Bool := [n!"0", n!"1"].all fun i => t.enum [n!".M", i, n!"MUX"] n!"" ∉ [n!"0", n!"1", n!"INV"]

end Enums

namespace Settings

def half (words : List (Name × Nat)) (t : Enums) (plain : Bool) (i : Name) : Half where
  table := (find words (Name.join [n!".K", i, n!".INIT"])).getD 65535
  ones := t.ones i
  inject := t.enum [n!".CCU2.INJECT1_", i] n!"YES" = n!"YES"
  reg := t.reg plain i

def slice (plain writes first : Bool) : Settings → Slice
  | ⟨words, t⟩ => ⟨t.mode plain writes first, half words t plain n!"0", half words t plain n!"1", t.enable [n!".CEMUX"] n!"CE", t.enable [n!".WREMUX"] n!"WRE"⟩

def wired : Settings → Bool
  | ⟨_, t⟩ => t.wired

/-- Slice C gives the address and the data for memories. -/
def writes : Settings → Bool
  | ⟨_, t⟩ => t.enum [n!".MODE"] n!"LOGIC" = n!"RAMW"

def plain : Settings → Bool
  | ⟨_, t⟩ => t.plain

end Settings

namespace Text

variable (t : Text)

/-- Slice `k`. -/
def slice (k : Nat) : Slice := (t.slices.getD k {}).slice t.plain (t.slices.getD 2 {}).writes (k < 2)

/-- **The logic tile that a text describes.** -/
def tile : Option Tile :=
  if t.slices.all Settings.wired then
    match h : settings plc2 t.arcs with
    | some r => some ⟨r, settings_sinks h, t.slice 0, t.slice 1, t.slice 2, t.slice 3⟩
    | none => none
  else none

end Text

end Graphiti.Ecp5
