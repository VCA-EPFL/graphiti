/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedLoad

/-!
# What is wrong with a placement

`Placement.faults` computes the same checks as the kernel (`Placement.Checked`), but compiled, in seconds, and says which part, pin and wire a wrong one is about.
It is a help to find mistakes, not a proof: `Placement.Checked` is.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json
open AtomicActions.Ecp5 (BlockRam Chip)

def inputsOf : Part → List Bit
  | .lut4 _ a b c d _ => [a, b, c, d]
  | .pfumx a b c _ | .l6mux21 a b c _ => [a, b, c]
  | .ccu2c _ _ ci a b c d a' b' c' d' _ _ _ => [ci, a, b, c, d, a', b', c', d']
  | .ff _ _ c l d _ => [c, l, d]
  | .dpr16x4 _ c e w d r _ => [c, e] ++ w ++ d ++ r

def outputOf : Part → String × Bit
  | .lut4 _ _ _ _ _ z => ("table", z)
  | .pfumx _ _ _ z => ("multiplexer of two tables", z)
  | .l6mux21 _ _ _ z => ("multiplexer of four tables", z)
  | .ccu2c _ _ _ _ _ _ _ _ _ _ _ z _ _ => ("carry", z)
  | .ff _ _ _ _ _ z => ("register", z)
  | .dpr16x4 _ _ _ _ _ _ o => ("small memory", o.headD .x)

/-- The names of the wires of a tile. -/
def wireNames : Std.HashMap Nat String := Id.run do
  let mut m : Std.HashMap Nat String := {}
  for x in plc2 do for (n, w) in (x.name, x.sink) :: x.choices do
    if w / 512 = tile 0 0 / 512 then m := m.insertIfNew (w % 512) (Name.text n)
  for i in [0:8] do m := (((m.insert (40 + i) s!"DI{i}").insert (56 + i) s!"F{i}").insert (48 + i) s!"Q{i}").insert (64 + i) s!"OFX{i}"
  for i in [0:4] do m := ((m.insert (324 + i) s!"PAD_IN{i}").insert (328 + i) s!"PAD_OUT{i}").insert (84 + i) s!"FCO{i}"
  return m

namespace Placement

variable (p : Placement)

/-- `name` gives a wire of the netlist its name.  At most `most` faults of each kind. -/
def faults (chip : Chip) (name : Nat → String) (most : Nat := 5) : List String := Id.run do
  let mut nets : Std.HashMap Wire String := {}
  for c in chip.logic.cells do for b in (outputOf c).2 :: inputsOf c do
    if let (.net n, .net w) := (b, goal p.wires b) then nets := nets.insertIfNew w (name n)
  let place (w : Wire) := s!"X{w / 512 % 256 - 8}/Y{w / 512 / 256 - 8}/{wireNames.getD (w % 512) (toString (w % 512))}"
  let wire : Bit → String
    | .net w => place w ++ (nets[w]?.map (s!" ({·})")).getD ""
    | .zero => "0" | .one => "1" | _ => "no value"
  let net : Bit → String | .net n => name n | .zero => "0" | .one => "1" | _ => "no value"
  let found (b : Bit) : String := match origin p.table b with
    | .net w => match p.table.back w with
      | .net v => if v ≠ w then "it comes over more than 63 switches, which `look` does not follow" else
          if nets.contains w then s!"it comes from {wire (.net w)}" else s!"its route ends at {place w}, which drives nothing here"
      | _ => "it comes over more than 63 switches, which `look` does not follow"
    | b => s!"it is the constant {wire b}"
  -- the pins that are not connected as in the netlist
  let pins (l : List (String × Bit × Wire)) : List String := l.filterMap fun (pin, want, w) =>
    if sameBit (origin p.table (.net w)) (goal p.wires want) then none else some s!"pin {pin} at {place w} should have {net want}, from {wire (goal p.wires want)}: {found (.net w)}"
  -- the inputs of a table may be exchanged
  let ins (h : Half) (o i : Nat) (want : List Bit) (init : Nat) : List String :=
    let have' := (h.ins o i).map fun b => (b, origin p.table b)
    let missing := want.filter fun b => goal p.wires b matches .net _ && !have'.any fun x => sameBit x.2 (goal p.wires b)
    let more := have'.filter fun x => x.2 matches .net _ && !want.any fun b => sameBit x.2 (goal p.wires b)
    if agree h.table (have'.map (·.2)) init (want.map (goal p.wires)) then [] else
    if missing.isEmpty && more.isEmpty then [s!"the inputs are right, but its table is {Nat.toDigits 16 h.table |> String.ofList} (netlist: {Nat.toDigits 16 init |> String.ofList}, for the inputs in another order)"] else
      missing.map (fun b => s!"no input comes from {net b}, at {wire (goal p.wires b)}") ++ more.map fun x => s!"the input {wire x.1} is not in the netlist: {found x.1}"
  let explain (c : Part) : List String := match goal p.wires (outputOf c).2 with
    | .net w =>
      let o := 512 * (w / 512); let k := w % 512
      let s := ((p.layout.logic.get (w / 512)).map (·.text.slice (k % 8 / 2))).getD (({} : Text).slice 0)
      let i := k % 8
      match c with
      | .lut4 init a b c d _ => ins (s.halfOf i) o i [a, b, c, d] init
      | .pfumx _ _ c _ => pins [("M", c, pinM o i)]
      | .l6mux21 a b c _ => pins [("M", c, pinM o i), ("FXA", a, wideA o (i / 2)), ("FXB", b, wideB o (i / 2))]
      | .ccu2c x y ci a b c d a' b' c' d' _ _ _ => pins [("carry", ci, carryIn o (i / 2))] ++ ins s.lo o i [a, b, c, d] x ++ ins s.hi o (i + 1) [a', b', c', d'] y
      | .ff _ e c l d _ => pins <| [("CLK", c, pinCLK o (i / 2)), ("LSR", l, pinLSR o (i / 2)), ("D", d, if ((s.halfOf i).reg.map (·.direct)).getD false then pinM o i else pinF o i)] ++
          match e with | .high b | .low b => [("CE", b, pinCE o (i / 2))] | .always => []
      | _ => []
    | b => [s!"the proposal gives its output {wire b}"]
  let some' (l : List String) : List String := if l.length ≤ most then l else l.take most ++ [s!"... and {l.length - most} more like this"]
  let tiles := (p.tiles.filter fun b => (b.read p.device).isNone).map fun b => s!"tile {Name.text b.tile}: Lean does not know one of its settings or connections"
  let kinds := (p.layout.memories.filter fun b => (find memoryKinds b.kind).isNone).map fun b => s!"tile {Name.text b.tile}: not a tile of a block memory"
  let mut T := p.last
  let mut extra := []
  for (w, n) in p.extra do
    unless added T p.layout.logic w (Table.meaning w n) do
      extra := extra ++ [s!"{place w}, which place and route added, should have the value of {wire (Table.meaning w n)}"]
    T := T.add 1 [(w, n)] id
  let wrong := (List.range 8).map fun i => Task.spawn fun _ => (cut (chip.logic.cells.length / 8 + 1) i chip.logic.cells).filter fun c => !fits p.table p.layout.logic p.wires c
  let same := (List.range p.parts).map fun i => Task.spawn fun _ => p.gatherFits i
  let ticks := (List.range p.parts).map fun i => Task.spawn fun _ => (cut p.size i p.tiles).flatMap fun b =>
    if b.kind = n!"PLC2" then [0, 1, 2, 3].flatMap fun k => ((b.text.slice k).clocks (512 * b.page) k).filter (!p.clockFits ·) else []
  let cells := (wrong.flatMap (·.get)).map fun c =>
    let why := explain c
    s!"{(outputOf c).1} of {net (outputOf c).2} at {wire (goal p.wires (outputOf c).2)}: " ++ if why.isEmpty then "its kind or its settings differ" else "; ".intercalate why
  let lists (l : List (String × List Bit × List Wire)) := pins (l.flatMap fun (n, b, w) => ((b.zip w).zipIdx.map fun (x, i) => (s!"{n}{i}", x.1, x.2)))
  let blocks := (p.numbers.zip chip.blocks).flatMap fun (n, b) => match p.memories.find? (·.number = n) with
    | none => [s!"block memory {n}: a pin that has to be constant is not, or its form is not known (does the text have its constants?)"]
    | some m => if blockFits p.table p.wires m b then [] else
      let l := match b with
        | .rom _ c e a _ r => if m.form matches .bytes then lists <| [("CLK", [c], [m.b.clk]), ("CE", [e], [m.b.enable]), ("address ", a, m.b.addr.drop 3)] ++ r.toList.map fun r => ("OCE", [r], [m.b.load])
          else lists <| [("CLK", [c], [m.b.clk]), ("CE", [e], [m.b.enable]), ("address ", a, m.b.addr.drop 5)] ++ r.toList.map fun r => ("OCE", [r, r], [m.a.load, m.b.load])
        | .nibble _ c e w o a d _ r => lists <| [("CLK", [c], [m.a.clk]), ("CE", [e], [m.a.enable]), ("WE", [w], [m.a.write]), ("CS", [o], [m.a.select.getD 0 0]), ("address ", a, m.a.addr.drop 2), ("data ", d, m.a.data)] ++ r.toList.map fun r => ("OCE", [r], [m.a.load])
        | .ram _ c e w l a d _ r => lists <| [("CLK", [c], [m.a.clk]), ("CE", [e], [m.a.enable]), ("WE", [w], [m.a.write]), ("lane ", l, m.a.addr.take 2), ("address ", a, m.a.addr.drop 4), ("data ", d, m.a.data)] ++ r.toList.map fun r => ("OCE", [r], [m.a.load])
      (if l.isEmpty then ["its form or its outputs differ"] else l).map (s!"block memory {n}: " ++ ·)
  let clocks := (ticks.flatMap (·.get) ++ (p.memories.flatMap (·.clocks)).filter (!p.clockFits ·)).map fun w => s!"the clock pin {place w} does not have the clock"
  let ports := (p.pads.zip chip.logic.ports).flatMap fun (a, b) => if p.portFits a b then [] else
    if a.1 ≠ b.name || a.2.1 ≠ b.direction then [s!"the proposal has the port {a.1} in the place of {b.name}"] else
      let l := lists [(b.name ++ " ", b.bits, a.2.2)]
      if l.isEmpty then [s!"port {b.name}: a pad is not switched on, or the number of pads differs"] else l
  let known := some' tiles ++ some' kinds ++ some' extra ++ some' cells ++ some' blocks ++ some' clocks ++ some' ports
  -- the rest of `Placement.Checked`
  let good := p.startFits && same.all (·.get) && p.kindsFit && T.same p.table && p.numbers.length = chip.blocks.length && decide p.numbers.Nodup && p.pads.length = chip.logic.ports.length
  return if known.isEmpty && !good then ["a check fails that this report does not explain"] else known

end Placement

end Graphiti.Ecp5
