import Graphiti.Projects.Ecp5.Chip

/-!
`lake env lean --run placed.lean 25|85 FILE.config` reads a configuration of nextpnr and writes its circuit without the routing, one cell in a line, for `placed.py`.
Nothing here is part of a proof.
-/

open Graphiti.Ecp5 Graphiti.RTLIL.Json

/-- The order that `settings` expects. -/
def order (muxes : List Mux) : Std.HashMap Nat Nat := .ofList (muxes.zipIdx.map fun m => (m.1.name, m.2))

def number (s : String) : Nat := s.toList.foldl (fun n c => 2 * n + (if c = '1' then 1 else 0)) 0

/-- The numbers after `R` and `C` in the name of a tile. -/
def position (tile : String) : Nat × Nat :=
  let t := (tile.splitOn ":").headD ""
  let r := (t.splitOn "R").getLastD ""
  match (r.splitOn "C").map String.toNat? with
  | [some y, some x] => (x, y)
  | _ => (0, 0)

def load (file : String) : IO (Array Block × Array Block) := do
  let plc := order plc2
  let c := order cib
  let finish := fun (tile : String) (t : Text) =>
    let kind := (tile.splitOn ":").getLastD ""
    let o := if kind = "PLC2" then plc else c
    let arcs := (t.arcs.toArray.qsort fun a b => o.getD a.1 0 < o.getD b.1 0).toList
    let (x, y) := position tile
    (⟨.ofString tile, .ofString kind, x, y, { t with arcs }⟩ : Block)
  let mut tiles := #[]
  let mut groups := #[]
  let mut cur : Option (Bool × String × Text) := none
  for l in (← IO.FS.readFile file).splitOn "\n" ++ [""] do
    match (l.splitOn " ").filter (· ≠ ""), cur with
    | ".tile" :: n :: _, _ => cur := some (false, n, {})
    | ".tile_group" :: n :: _, _ => cur := some (true, n, {})
    | ["arc:", s, d], some (g, n, t) => cur := some (g, n, { t with arcs := (.ofString s, .ofString d) :: t.arcs })
    | ["word:", s, d], some (g, n, t) => cur := some (g, n, { t with words := (.ofString s, number d) :: t.words })
    | ["enum:", s, d], some (g, n, t) => cur := some (g, n, { t with enums := (.ofString s, .ofString d) :: t.enums })
    | [], some (g, n, t) => do
      if g then groups := groups.push (finish n t) else tiles := tiles.push (finish n t)
      cur := none
    | _, _ => pure ()
  return (tiles, groups)

def bit : Bit → String | .net n => s!"{n}" | .zero => "zero" | .one => "one" | _ => "any"
def bits (l : List Bit) : String := ",".intercalate (l.map bit)

def line (c : Cell) : String := match c.spec with
  | .lut _ t a y => s!"lut {bits y} {t} {bits a}"
  | .sdffe _ p r e v clk d en rst q => s!"ff {bits q} {p}{r}{e} {v} {bits clk} {bits d} {bits en} {bits rst}"
  | .mem w n _ _ init [wr] [rd] => s!"mem {bits rd.dataBits} {w} {n} {rd.clkEnable} {bits rd.clkBits} {bits rd.addrBits} {bits rd.enBits} {bits wr.clkBits} {bits wr.addrBits} {bits wr.dataBits} {bits wr.enBits} {init.foldl (fun n b => if b.2.2 then n + 2 ^ b.1 else n) 0}"
  | .mem w n _ _ [] [] [rd] => s!"mem {bits rd.dataBits} {w} {n} {rd.clkEnable} {bits rd.clkBits} {bits rd.addrBits} {bits rd.enBits} none none none none 0"
  | .binary _ _ _ _ _ _ a b y => s!"eq {bits y} {bits a} {bits b}"
  | _ => "error"

def main : List String → IO Unit
  | [size, file] => do
    let dev := if size = "25" then lfe5u25 else lfe5u85
    let (tiles, groups) ← load file
    match dev.read tiles.toList groups.toList with
    | none => do
      for b in tiles do
        if (b.read dev).isNone then IO.eprintln s!"not read: {b.x} {b.y}"
      throw (.userError "the configuration was not read")
    | some c =>
      IO.eprintln s!"{tiles.size} tiles, {groups.size} block memories, {c.arcs.length} arcs, {c.logic.length} cells; one driver for each wire: {c.oneDriver}"
      let arcs := Tree.ofList c.arcs
      let ties := Tree.ofList c.ties
      for d in c.resolved do
        IO.println (line d)
      for b in tiles do
        if (find padKinds b.kind).isSome then
          for (x, y) in [(b.x, b.y), (b.x, b.y - 2), (b.x - 1, b.y)] do
            for p in List.range 4 do
              IO.println s!"pad {x} {y} {p} {bit (Circuit.lookup arcs ties (padOut x y p))} {bit (Circuit.lookup arcs ties (padOff x y p))}"
  | _ => IO.eprintln "placed.lean 25|85 FILE.config"
