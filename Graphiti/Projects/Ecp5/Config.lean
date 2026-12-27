/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Tile

/-!
# The text of a configuration

`nextpnr` writes a design as text, and `ecppack` makes the bits of the chip from it.  `Text` is what this text says about one tile, and
`Text.tile` is its meaning.

A connection that the chip does not have is an error.  A setting that `Slice.lean` does not describe is not one: the part is then left
out, so its outputs have any value.  A setting that is absent has the default of the database.
-/

namespace Graphiti.Ecp5

structure Text where
  /-- Which wire each multiplexer takes. -/
  arcs : List (String × String) := []
  /-- The tables, the highest row first. -/
  words : List (String × String) := []
  enums : List (String × String) := []

namespace Text

variable (t : Text)

def enum (name default : String) : String := (t.enums.lookup name).getD default

/-- For each multiplexer of the chip, the input that the text names. -/
def picks : Option (List (Option Nat)) :=
  plc2.mapM fun m => match t.arcs.lookup m.name with
    | none => some none
    | some src => (m.choices.findIdx? (·.1 = src)).map some

/-- All connections are about multiplexers of the chip, and there is one for each.  The inputs `M` of the slices are not tied. -/
def Known : Prop := (t.arcs.map (·.1)).Nodup ∧ (∀ a ∈ t.arcs, a.1 ∈ plc2.map (·.name)) ∧
  ∀ s ∈ ["A", "B", "C", "D"], ∀ i ∈ ["0", "1"], t.enum s!"SLICE{s}.M{i}MUX" s!"M{i}" = s!"M{i}"

instance : Decidable t.Known := by unfold Known; infer_instance

def number (s : String) : Nat := s.toList.foldl (fun n c => 2 * n + (if c = '1' then 1 else 0)) 0

/-- The clock and the reset of the whole tile have the form that `Reg.cell` describes. -/
def plain : Bool :=
  ["0", "1"].all fun i => t.enum s!"CLK{i}.CLKMUX" "CLK" = "CLK" ∧ t.enum s!"LSR{i}.LSRMUX" "LSR" = "LSR" ∧
    t.enum s!"LSR{i}.SRMODE" "LSR_OVER_CE" = "LSR_OVER_CE"

def reg (s i : String) : Option Reg :=
  if t.plain ∧ t.enum s!"SLICE{s}.GSR" "ENABLED" = "DISABLED" ∧ t.enum s!"SLICE{s}.REG{i}.LSRMODE" "LSR" = "LSR" then
    some ⟨t.enum s!"SLICE{s}.REG{i}.REGSET" "SET" = "SET", t.enum s!"SLICE{s}.REG{i}.SD" "1" = "0"⟩
  else none

def half (s i : String) : Half where
  table := number ((t.words.lookup s!"SLICE{s}.K{i}.INIT").getD "1111111111111111")
  ones := (List.range 4).filter fun j => t.enum s!"SLICE{s}.{["A", "B", "C", "D"].getD j ""}{i}MUX" "" = "1"
  inject := t.enum s!"SLICE{s}.CCU2.INJECT1_{i}" "YES" = "YES"
  reg := t.reg s i

def slice (s : String) : Slice where
  mode :=
    if t.enum s!"SLICE{s}.MODE" "LOGIC" = "LOGIC" then .logic
    else if t.enum s!"SLICE{s}.MODE" "LOGIC" = "CCU2" ∧ ["0", "1"].all fun i => t.enum s!"SLICE{s}.CCU2.INJECT1_{i}" "YES" ∈ ["YES", "NO"] then .carry
    else .other
  lo := t.half s "0"
  hi := t.half s "1"
  enable := match t.enum s!"SLICE{s}.CEMUX" "CE" with | "0" => .never | "1" => .always | "INV" => .inverted | _ => .wire

/-- **The tile that a text describes.** -/
def tile : Option Tile :=
  if t.Known then t.picks.map fun p => ⟨p, t.slice "A", t.slice "B", t.slice "C", t.slice "D"⟩ else none

end Text

end Graphiti.Ecp5
