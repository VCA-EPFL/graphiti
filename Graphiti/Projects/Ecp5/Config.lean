/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Tile

/-!
# The text of a configuration

`nextpnr` writes a design as text, and `ecppack` makes the bits of the chip from it.  `Text` is what this text says about one tile, and
`Text.tile` is its meaning for a logic tile.  The connections must have the order of the database (`test/config.py` sorts them).

A connection that the chip does not have is an error.  A setting that `Slice.lean` does not describe is not one: the part is then left
out, so its outputs have any value.  The same is true for a slice whose mode is not in the text.  Any other setting that is absent has the default
of the database.
-/

namespace Graphiti.Ecp5

structure Text where
  /-- Which wire each multiplexer takes. -/
  arcs : List (Name × Name) := []
  /-- The tables, the highest row first. -/
  words : List (Name × Nat) := []
  enums : List (Name × Name) := []

namespace Text

variable (t : Text)

def enum (name : List Name) (default : Name) : Name := (find t.enums (Name.join name)).getD default

/-- The clock and the reset of the whole tile have the form that `Reg.cell` describes. -/
def plain : Bool :=
  [n!"0", n!"1"].all fun i => t.enum [n!"CLK", i, n!".CLKMUX"] n!"CLK" = n!"CLK" ∧ t.enum [n!"LSR", i, n!".LSRMUX"] n!"LSR" = n!"LSR" ∧
    t.enum [n!"LSR", i, n!".SRMODE"] n!"LSR_OVER_CE" = n!"LSR_OVER_CE"

/-- The settings of a slice are read with its name, such as `SLICEA`. -/
def reg (s i : Name) : Option Reg :=
  if t.plain ∧ t.enum [s, n!".GSR"] n!"ENABLED" = n!"DISABLED" ∧ t.enum [s, n!".REG", i, n!".LSRMODE"] n!"LSR" = n!"LSR" then
    some ⟨t.enum [s, n!".REG", i, n!".REGSET"] n!"SET" = n!"SET", t.enum [s, n!".REG", i, n!".SD"] n!"1" = n!"0"⟩
  else none

def half (s i : Name) : Half where
  table := (find t.words (Name.join [s, n!".K", i, n!".INIT"])).getD 65535
  ones := (List.range 4).filter fun j => t.enum [s, n!".", [n!"A", n!"B", n!"C", n!"D"].getD j 0, i, n!"MUX"] n!"" = n!"1"
  inject := t.enum [s, n!".CCU2.INJECT1_", i] n!"YES" = n!"YES"
  reg := t.reg s i

def enable (name : List Name) (default : Name) : Enable :=
  let e := t.enum name default
  if e = n!"0" then .never else if e = n!"1" then .always else if e = n!"INV" then .inverted else .wire

def slice (s : Name) : Slice where
  mode :=
    let mode := t.enum [s, n!".MODE"] n!""
    let write := t.enable [s, n!".WREMUX"] n!"WRE"
    if mode = n!"LOGIC" then .logic
    else if mode = n!"CCU2" ∧ [n!"0", n!"1"].all fun i => t.enum [s, n!".CCU2.INJECT1_", i] n!"YES" ∈ [n!"YES", n!"NO"] then .carry
    else if mode = n!"DPRAM" ∧ t.enum [n!"SLICEC.MODE"] n!"LOGIC" = n!"RAMW" ∧ write ≠ .inverted ∧ t.plain ∧ (s = n!"SLICEA" ∨ s = n!"SLICEB") then .memory
    else .other
  lo := t.half s n!"0"
  hi := t.half s n!"1"
  enable := t.enable [s, n!".CEMUX"] n!"CE"
  write := t.enable [s, n!".WREMUX"] n!"WRE"

/-- **The logic tile that a text describes.**  The inputs `M` of the slices are wires, not constants. -/
def tile : Option Tile :=
  if ∀ s ∈ [n!"SLICEA", n!"SLICEB", n!"SLICEC", n!"SLICED"], ∀ i ∈ [n!"0", n!"1"], t.enum [s, n!".M", i, n!"MUX"] n!"" ∉ [n!"0", n!"1", n!"INV"] then
    match h : settings plc2 t.arcs with
    | some r => some ⟨r, settings_sinks h, t.slice n!"SLICEA", t.slice n!"SLICEB", t.slice n!"SLICEC", t.slice n!"SLICED"⟩
    | none => none
  else none

end Text

end Graphiti.Ecp5
