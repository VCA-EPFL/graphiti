/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean
import Graphiti.Projects.Ecp5.Chip

/-!
# Configurations from files

`ecp5_chip c from "f.config"` reads the file that `nextpnr-ecp5 --textcfg` writes, next to the Lean file, and defines

- `c`, the `Layout` for `Device.read`, and
- `c.contents`, what the file says that its block memories hold at first.

The reader has to be trusted, so it writes what it has read again, and compares it with the lines of the file.  It leaves out comments and bits that the
database does not know (`unknown:`).
-/

namespace Graphiti.Ecp5

open Lean Elab Command

deriving instance ToExpr for Settings
deriving instance ToExpr for Text
deriving instance ToExpr for Block

/-- What a file says. -/
structure Configuration where
  tiles : Array Block := #[]
  memories : Array Block := #[]
  /-- For each number, the 2048 words of 9 bits as one number. -/
  contents : Array (Nat × Nat) := #[]

def digits (base : Nat) (s : String) : Nat := s.foldl (fun n c => base * n + (if c.isDigit then c.toNat - 48 else c.toNat - 87)) 0

/-- `MIB_R12C34:KIND`: its kind, and its column and row. -/
def position (tile : String) : Option (Name × Nat × Nat) := do
  let [t, kind] := tile.splitOn ":" | none
  let [y, x] := ((t.splitOn "R").getLastD "").splitOn "C" | none
  return (.ofString kind, ← x.toNat?, ← y.toNat?)

/-- Add a setting, to a slice if it has one in front. -/
def Text.set (t : Text) (name : String) (f : Name → Settings → Settings) : Text :=
  match ["SLICEA", "SLICEB", "SLICEC", "SLICED"].findIdx? (name.startsWith ·) with
  | some k => { t with slices := (if t.slices.isEmpty then List.replicate 4 {} else t.slices).modify k (f (.ofString (name.drop 6).copy)) }
  | none => { t with toSettings := f (.ofString name) t.toSettings }

def readConfiguration (file : String) : Except String Configuration := do
  let mut c : Configuration := {}
  let mut cur : Option (Bool × String × Text) := none
  let mut words : Option (Nat × Array String) := none
  for l in (file.splitOn "\n").toArray.push "" do
    match (l.splitOn " ").filter (· ≠ ""), cur, words with
    | ".tile" :: n :: _, _, _ => cur := some (false, n, {})
    | ".tile_group" :: n :: _, _, _ => cur := some (true, n, {})
    | [".bram_init", n], _, _ => words := some (n.toNat?.getD 0, #[])
    | ["arc:", a, b], some (g, n, t), _ => cur := some (g, n, { t with arcs := (.ofString a, .ofString b) :: t.arcs })
    | ["word:", a, b], some (g, n, t), _ => cur := some (g, n, t.set a fun a s => { s with words := (a, digits 2 b) :: s.words })
    | ["enum:", a, b], some (g, n, t), _ => cur := some (g, n, t.set a fun a s => { s with enums := (a, .ofString b) :: s.enums })
    | "unknown:" :: _, _, _ => pure ()
    | ".comment" :: _, _, _ => pure ()
    | ".device" :: _, _, _ => pure ()
    | [], some (g, n, t), _ => do
      let some (kind, x, y) := position n | throw s!"not a tile: {n}"
      if g then c := { c with memories := c.memories.push ⟨.ofString n, kind, x, y, t⟩ } else c := { c with tiles := c.tiles.push ⟨.ofString n, kind, x, y, t⟩ }
      cur := none
    | [], _, some (n, w) => do
      c := { c with contents := c.contents.push (n, w.foldr (fun w n => n <<< 9 + digits 16 w) 0) }
      words := none
    | [], none, none => pure ()
    | l, none, some (n, w) => words := some (n, w ++ l.toArray)
    | _, _, _ => throw s!"this line is not known: {l}"
  return c

/-! ### Write it again -/

def Name.text (n : Name) : String := .ofList (((List.range (n.log2 / 8 + 1)).map fun i => Char.ofNat (n / 256 ^ i % 256)).reverse)

/-- The lines of a tile, without its name. -/
def Text.lines (t : Text) : Array String := Id.run do
  let settings (front : String) (s : Settings) := (s.words.map fun (a, n) => s!"word: {front}{Name.text a} {String.ofList (Nat.toDigits 2 n)}") ++
    s.enums.map fun (a, v) => s!"enum: {front}{Name.text a} {Name.text v}"
  let slices := (t.slices.zip ["SLICEA", "SLICEB", "SLICEC", "SLICED"]).flatMap fun (s, n) => settings n s
  return (t.arcs.map (fun (a, b) => s!"arc: {Name.text a} {Name.text b}") ++ settings "" t.toSettings ++ slices).toArray.qsort (· < ·)

/-- All that was read, for each tile and each content of a memory. -/
def Configuration.lines (c : Configuration) : Array (String × Array String) :=
  let words (n : Nat) := (Array.range 2048).map fun i => String.ofList (Nat.toDigits 16 (n / 2 ^ (9 * i) % 512))
  (c.tiles.map fun b => (".tile " ++ Name.text b.tile, b.text.lines)) ++ (c.memories.map fun b => (".tile_group " ++ Name.text b.tile, b.text.lines)) ++
    c.contents.map fun (n, x) => (s!".bram_init {n}", words x)

/-- The same from the file, line by line.  Zeros in front of a number are left out. -/
def fileLines (file : String) : Array (String × Array String) := Id.run do
  let short (s : String) := let l := s.toList.dropWhile (· = '0'); String.ofList (if l.isEmpty then ['0'] else l)
  let part (k : String) : Array (String × List String) := (file.splitOn "\n\n").toArray.filterMap fun p =>
    match (p.splitOn "\n").filter fun l => l ≠ "" && !l.startsWith "unknown:" && !l.startsWith ".comment" && !l.startsWith ".device" with
    | h :: ls => if h.startsWith (k ++ " ") then some (h, ls) else none
    | [] => none
  let setting (l : String) : String := match l.splitOn " " with
    | ["word:", a, n] => s!"word: {a} {short n}"
    | _ => l
  let tiles (k : String) : Array (String × Array String) := (part k).map fun (h, ls) => (" ".intercalate ((h.splitOn " ").take 2), (ls.map setting).toArray.qsort (· < ·))
  return tiles ".tile" ++ tiles ".tile_group" ++ (part ".bram_init").map fun (h, ls) => (h, (ls.flatMap fun l => ((l.splitOn " ").filter (· ≠ "")).map short).toArray)

/-- Read a configuration, and see that nothing was lost. -/
def readChecked (file : String) : Except String Configuration := do
  let c ← readConfiguration file
  let (a, b) := (c.lines, fileLines file)
  for i in [0:max a.size b.size] do
    unless a[i]? = b[i]? do throw s!"this part was not read well: {(b[i]?.getD ("", #[])).1}"
  return c

/-- Numbers without `OfNat`, so that the kernel sees them at once. -/
def raw (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``OfNat.ofNat 3 then some e.appFn!.appArg! else none

/-- A long list, as a tree of short ones. -/
partial def longList {α : Type} [ToExpr α] (l : List α) : Expr :=
  if l.length ≤ 100 then raw (toExpr l) else
    mkApp3 (mkConst ``List.append [0]) (toTypeExpr α) (longList (l.take (l.length / 2))) (longList (l.drop (l.length / 2)))

/-- A book from pages in the order of their numbers. -/
partial def shelf {α : Type} (a : Array (Nat × α)) (i n : Nat) : Book α :=
  match a[i + n / 2]? with
  | some x => if n = 0 then .leaf else .node (shelf a i (n / 2)) x.1 x.2 (shelf a (i + n / 2 + 1) (n - n / 2 - 1))
  | none => .leaf

/-- The tiles in the order that `Table.add` needs: connections for the same page come one after the other. -/
def Configuration.layout (c : Configuration) : Layout :=
  let page (a : Wire × Wire) := a.1 / 512
  let sorted (b : Block) : Block :=
    let arcs := b.text.arcs.toArray.map fun a => (((setting plc2 a).map page).getD 0, a)
    { b with text := { b.text with arcs := ((arcs.qsort fun a b => a.1 < b.1).map (·.2)).toList } }
  let (l, o) := c.tiles.partition (·.kind = n!"PLC2")
  let l := (l.map fun b => (b.page, sorted b)).qsort fun a b => a.1 < b.1
  ⟨shelf l 0 l.size, o.toList, c.memories.toList⟩

deriving instance ToExpr for Book
deriving instance ToExpr for Layout

/-- Define a constant, without the checks of the compiler. -/
def define (name : Lean.Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name, levelParams := [], type, value, hints := .regular 1, safety := .safe }

/-- The text of a file next to the Lean file. -/
def fileHere (f : String) : CommandElabM String := do
  IO.FS.readFile (((System.FilePath.mk (← getFileName)).parent.getD ".") / f)

elab "ecp5_chip " c:ident " from " f:str : command => do
  let conf ← ofExcept (readChecked (← fileHere f.getString))
  let name := (← getCurrNamespace) ++ c.getId
  let l := conf.layout
  define (name ++ `logic) (toTypeExpr (Book Block)) (raw (toExpr l.logic))
  define name (mkConst ``Layout) (mkApp3 (mkConst ``Layout.mk) (mkConst (name ++ `logic)) (longList l.others) (longList l.memories))
  define (name ++ `contents) (toTypeExpr (List (Nat × Nat))) (raw (toExpr conf.contents.toList))

end Graphiti.Ecp5
