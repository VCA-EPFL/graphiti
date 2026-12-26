/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Contract
import Graphiti.Projects.AtomicActions.Lowering.Text
import Graphiti.Projects.RTLIL.JsonExport
import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# The file that Yosys reads

`m.text` is the netlist `m` in the JSON format of Yosys, and `read_text` says that this text means `m`: the reader
`YosysModule.read?` gets `m` back from it.  The reader is `J.read` for the text, and for the cells `decodeCellSpec`, the
function that reads the cells of every file from Yosys in this repository.  It asks for all fields by name.

`m.Printable` is a check that computes: no two cells have the same name, and the parameters of the memories agree with their wires.
Yosys accepts a number for a parameter of 32 bits, so widths are printed as numbers; a string of bits has its first bit at the end.
-/

namespace Graphiti.AtomicActions.Lowering.Text

open Graphiti.RTLIL Graphiti.RTLIL.Json
open private ParamVal.bits ParamVal.nat ParamVal.toNat ParamVal.bit? parseBinBit? sliceBits paramSliceNat decodeCellSpec from Graphiti.Projects.RTLIL.JsonImport

/-! ## The printer -/

def ofBit : Bit → J
  | .zero => .str "0"
  | .one => .str "1"
  | .x => .str "x"
  | .z => .str "z"
  | .net n => .num n

def ofBits (l : List Bit) : J := .arr (l.map ofBit)

def ofDirection : Direction → J
  | .input => .str "input"
  | .output => .str "output"
  | .inout => .str "inout"

/-- A parameter: a number, or bits, the first one last. -/
inductive Par where
  | nat (n : Nat)
  | bits (l : List Char)

def ofPar : Par → J
  | .nat n => .num n
  | .bits l => .str (.ofList l.reverse)

abbrev flag (b : Bool) : Nat := if b then 1 else 0
abbrev bitChar (b : Bool) : Char := if b then '1' else '0'

/-- The type of a cell with the name `n`, its parameters, its wires. -/
def parts (n : String) : CellSpec → String × List (String × Par) × List (String × Direction × List Bit)
  | .unary op s wa wy a y => (op.yosysType, [("A_SIGNED", .nat (flag s)), ("A_WIDTH", .nat wa), ("Y_WIDTH", .nat wy)],
      [("A", .input, a), ("Y", .output, y)])
  | .binary op s s' wa wb wy a b y => (op.yosysType, [("A_SIGNED", .nat (flag s)), ("B_SIGNED", .nat (flag s')), ("A_WIDTH", .nat wa),
      ("B_WIDTH", .nat wb), ("Y_WIDTH", .nat wy)], [("A", .input, a), ("B", .input, b), ("Y", .output, y)])
  | .mux w a b s y => ("$mux", [("WIDTH", .nat w)], [("A", .input, a), ("B", .input, b), ("S", .input, s), ("Y", .output, y)])
  | .dff w p c d q => ("$dff", [("WIDTH", .nat w), ("CLK_POLARITY", .nat (flag p))],
      [("CLK", .input, c), ("D", .input, d), ("Q", .output, q)])
  | .dffe w p e c d en q => ("$dffe", [("WIDTH", .nat w), ("CLK_POLARITY", .nat (flag p)), ("EN_POLARITY", .nat (flag e))],
      [("CLK", .input, c), ("D", .input, d), ("EN", .input, en), ("Q", .output, q)])
  | .mem w size off ab init wps rps =>
    let r := rps.length
    let k := wps.length
    ("$mem_v2", [("WIDTH", .nat w), ("SIZE", .nat size), ("OFFSET", .nat off), ("ABITS", .nat ab), ("RD_PORTS", .nat r), ("WR_PORTS", .nat k),
      ("MEMID", .bits ('\\' :: n.toList).reverse), ("INIT", .bits (if init = [] then ['x'] else init.map (bitChar ·.2.2))),
      ("RD_CLK_ENABLE", .bits (rps.map (bitChar ·.clkEnable))), ("RD_CLK_POLARITY", .bits (rps.map (bitChar ·.clkPol))),
      ("RD_TRANSPARENCY_MASK", .bits (rps.flatMap (·.transpMask.map bitChar))), ("RD_COLLISION_X_MASK", .bits (.replicate (r * k) '0')),
      ("RD_WIDE_CONTINUATION", .bits (.replicate r '0')), ("RD_CE_OVER_SRST", .bits (rps.map (bitChar ·.ceOverSrst))),
      ("RD_ARST_VALUE", .bits (.replicate (r * w) 'x')), ("RD_SRST_VALUE", .bits (.replicate (r * w) 'x')),
      ("RD_INIT_VALUE", .bits (.replicate (r * w) 'x')),
      ("WR_CLK_ENABLE", .bits (wps.map (bitChar ·.clkEnable))), ("WR_CLK_POLARITY", .bits (wps.map (bitChar ·.clkPol))),
      ("WR_PRIORITY_MASK", .bits (wps.flatMap (·.prioMask.map bitChar))), ("WR_WIDE_CONTINUATION", .bits (.replicate k '0'))],
     [("RD_CLK", .input, rps.flatMap (·.clkBits)), ("RD_EN", .input, rps.flatMap (·.enBits)), ("RD_ARST", .input, .replicate r .zero),
      ("RD_SRST", .input, rps.flatMap (·.srstBits)), ("RD_ADDR", .input, rps.flatMap (·.addrBits)), ("RD_DATA", .output, rps.flatMap (·.dataBits)),
      ("WR_CLK", .input, wps.flatMap (·.clkBits)), ("WR_EN", .input, wps.flatMap (·.enBits)), ("WR_ADDR", .input, wps.flatMap (·.addrBits)),
      ("WR_DATA", .input, wps.flatMap (·.dataBits))])
  | _ => ("", [], [])

def ofCell (c : Cell) : String × J :=
  let (ty, ps, ws) := parts c.name c.spec
  (c.name, .obj [("hide_name", .num 0), ("type", .str ty), ("parameters", .obj (ps.map fun p => (p.1, ofPar p.2))), ("attributes", .obj []),
    ("port_directions", .obj (ws.map fun p => (p.1, ofDirection p.2.1))), ("connections", .obj (ws.map fun p => (p.1, ofBits p.2.2)))])

def ofPort (p : Port) : String × J := (p.name, .obj [("direction", ofDirection p.direction), ("bits", ofBits p.bits)])

/-- A name for some nets, and the first value of a register. -/
def ofName (p : String × List Bit) : String × J := (p.1, .obj [("hide_name", .num 0), ("bits", ofBits p.2), ("attributes", .obj [])])
def ofInit (p : Nat × Bool) : String × J := ("init_" ++ .ofList (digits p.1), .obj [("hide_name", .num 0), ("bits", ofBits [.net p.1]),
  ("attributes", .obj [("init", .str (.ofList [bitChar p.2]))])])

def ofModule (m : YosysModule) : J := .obj [("modules", .obj [(m.name, .obj [("attributes", .obj [("top", .num 1)]),
  ("ports", .obj (m.ports.map ofPort)), ("cells", .obj (m.cells.map ofCell)), ("netnames", .obj (m.netnames.map ofName ++ m.inits.map ofInit))])])]

/-- **The file.** -/
def _root_.Graphiti.RTLIL.Json.YosysModule.text (m : YosysModule) : String := .ofList (ofModule m).print

/-! ## The reader -/

def J.get (k : String) : J → Option J
  | .obj l => l.lookup k
  | _ => none

def J.fields? : J → Option (List (String × J))
  | .obj l => some l
  | _ => none

def toBit : J → Option Bit
  | .str s => if s = "0" then some .zero else if s = "1" then some .one else if s = "x" then some .x else if s = "z" then some .z else none
  | .num n => some (.net n)
  | _ => none

def toBits : J → Option (List Bit)
  | .arr l => l.mapM toBit
  | _ => none

def toDirection : J → Option Direction
  | .str s => if s = "input" then some .input else if s = "output" then some .output else if s = "inout" then some .inout else none
  | _ => none

def toPar (j : J) := match j with
  | .str s => some (ParamVal.bits s)
  | .num n => some (ParamVal.nat n)
  | _ => none

def toCell (c : String × J) : Option Cell := do
  let some (.str ty) := c.2.get "type" | none
  let ps ← (← (← c.2.get "parameters").fields?).mapM fun p => (toPar p.2).map (p.1, ·)
  let ws ← (← (← c.2.get "connections").fields?).mapM fun p => (toBits p.2).map (p.1, ·)
  match decodeCellSpec ty ps ws with
  | .unknown _ => none
  | s => some ⟨c.1, s⟩

def toPort (p : String × J) : Option Port :=
  return ⟨p.1, ← toDirection (← p.2.get "direction"), ← toBits (← p.2.get "bits")⟩

def toName (p : String × J) : Option ((String × List Bit) ⊕ (Nat × Bool)) := do
  let l ← toBits (← p.2.get "bits")
  match (← p.2.get "attributes").get "init", l with
  | none, l => some (.inl (p.1, l))
  | some (.str s), [.net n] => if s = "1" then some (.inr (n, true)) else if s = "0" then some (.inr (n, false)) else none
  | _, _ => none

def toModule (j : J) : Option YosysModule := do
  let [(name, j)] ← (← j.get "modules").fields? | none
  let ports ← (← (← j.get "ports").fields?).mapM toPort
  let cells ← (← (← j.get "cells").fields?).mapM toCell
  let names ← (← (← j.get "netnames").fields?).mapM toName
  return { name, ports, cells, netnames := names.filterMap Sum.getLeft?, inits := names.filterMap Sum.getRight? }

/-- **What a text means**, if it is a netlist. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.read? (s : String) : Option YosysModule := (J.read s.toList).bind toModule

/-! ## They agree -/

/-- The wires of a memory have the widths that its parameters say. -/
def printable : CellSpec → Bool
  | .unary .. | .binary .. | .mux .. | .dff .. | .dffe .. => true
  | .mem w size _ ab init wps rps =>
    (init.isEmpty || init.map (fun b => (b.1, b.2.1)) == (List.range size).flatMap fun a => (List.range w).map fun b => (a, b)) &&
    wps.all (fun p => p.clkBits.length == 1 && p.addrBits.length == ab && p.dataBits.length == w && p.enBits.length == w &&
      p.prioMask.length == wps.length) &&
    rps.all fun p => p.clkBits.length == 1 && p.addrBits.length == ab && p.dataBits.length == w && p.enBits.length == 1 &&
      p.srstBits.length == 1 && p.transpMask.length == wps.length && p.srstVal == 0 && p.initBits.isEmpty
  | _ => false

def _root_.Graphiti.RTLIL.Json.YosysModule.Printable (m : YosysModule) : Bool :=
  m.cells.all (printable ·.spec) && decide (m.cells.map Cell.name).Nodup

theorem mapM_map' {α β γ : Type} {f : α → β} {g : β → Option γ} {r : α → γ} {l : List α} (h : ∀ a ∈ l, g (f a) = some (r a)) :
    (l.map f).mapM g = some (l.map r) := by
  induction l <;> simp_all [List.mapM_cons]

theorem mapM_map {α β : Type} {f : α → β} {g : β → Option α} {l : List α} (h : ∀ a ∈ l, g (f a) = some a) :
    (l.map f).mapM g = some l := by
  simpa using mapM_map' h

theorem toBits_ofBits (l : List Bit) : toBits (ofBits l) = some l :=
  mapM_map fun b _ => by cases b <;> simp [ofBit, toBit]

theorem toPort_ofPort (p : Port) : toPort (ofPort p) = some p := by
  obtain ⟨n, d, l⟩ := p
  cases d <;> simp [toPort, ofPort, J.get, List.lookup, toBits_ofBits, toDirection, ofDirection]

def readPar (p : Par) := match p with
  | .nat n => ParamVal.nat n
  | .bits l => ParamVal.bits (.ofList l.reverse)

theorem toNat_nat (n : Nat) : ParamVal.toNat (readPar (.nat n)) = n := rfl

/-- A character as a bit. -/
def bitAt (l : List Char) (i : Nat) : Option Bool :=
  match l[i]? with
  | some '0' => some false
  | some '1' => some true
  | _ => none

theorem bit_par (l : List Char) (i : Nat) : ParamVal.bit? i (readPar (.bits l)) = bitAt l i := by
  simp [readPar, ParamVal.bit?, parseBinBit?, bitAt]
  rfl

theorem bitAt_map {α : Type} {l : List α} {f : α → Bool} {i : Nat} (h : i < l.length) : bitAt (l.map (bitChar <| f ·)) i = some (f l[i]) := by
  cases e : f l[i] <;> simp [bitAt, h, e] <;> rfl

theorem bitAt_x {n i : Nat} : bitAt (.replicate n 'x') i = none := by
  simp only [bitAt, List.getElem?_replicate]
  split <;> simp_all

/-- A part of a list of parts of the same size. -/
theorem slice_flatMap {α β : Type} {l : List α} {f : α → List β} {n i : Nat} (h : ∀ a ∈ l, (f a).length = n) (hi : i < l.length) :
    ((l.flatMap f).drop (i * n)).take n = f l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := h a (by simp)
    cases i with
    | zero => simp [← ha]
    | succ i =>
      rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' ha]
      exact ih (by grind) (by grind)

theorem bitAt_flatMap {α : Type} {l : List α} {f : α → List Bool} {n i j : Nat} (h : ∀ a ∈ l, (f a).length = n) (hi : i < l.length)
    (hj : j < n) : bitAt (l.flatMap fun a => (f a).map bitChar) (i * n + j) = (f l[i])[j]? := by
  have s := slice_flatMap (f := fun a => (f a).map bitChar) (n := n) (by simpa using h) hi
  have : (l.flatMap fun a => (f a).map bitChar)[i * n + j]? = ((f l[i]).map bitChar)[j]? := by
    rw [← s, List.getElem?_take_of_lt hj, List.getElem?_drop]
  have hf := h _ (List.getElem_mem hi)
  rw [bitAt, this]
  cases e : (f l[i])[j]'(by omega) <;> simp [hf, hj, e] <;> rfl

theorem slice {α : Type} {l : List α} {f : α → List Bit} {n i : Nat} (h : ∀ a ∈ l, (f a).length = n) (hi : i < l.length) :
    sliceBits (l.flatMap f) (i * n) n = f l[i] := slice_flatMap h hi

theorem slice_one {α : Type} {l : List α} {f : α → List Bit} {i : Nat} (h : ∀ a ∈ l, (f a).length = 1) (hi : i < l.length) :
    sliceBits (l.flatMap f) i 1 = f l[i] := by simpa using slice h hi

theorem nonempty {α : Type} {l : List α} {f : α → List Bit} {i : Nat} (h : ∀ a ∈ l, (f a).length = 1) (hi : i < l.length) :
    (l.flatMap f).isEmpty = false := by
  have := slice_one h hi
  have := h _ (List.getElem_mem hi)
  cases e : l.flatMap f <;> simp_all [sliceBits]

theorem mask_read {α : Type} {l : List α} {f : α → List Bool} {n i : Nat} {d : Nat → Bool} (h : ∀ a ∈ l, (f a).length = n) (hi : i < l.length) :
    ((List.range n).map fun j => (bitAt (l.flatMap fun a => (f a).map bitChar) (i * n + j)).getD (d j)) = f l[i] := by
  have := h _ (List.getElem_mem hi)
  refine List.ext_getElem (by simp [this]) fun j hj hj' => ?_
  simp [bitAt_flatMap h hi (show j < n by simpa using hj), hj']

theorem range_map {α : Type} {l : List α} {f : Nat → α} (h : ∀ i (hi : i < l.length), f i = l[i]) : (List.range l.length).map f = l :=
  List.ext_getElem (by simp) fun i _ h' => by simp [h i h']

theorem chunks {α : Type} {l : List α} {n w : Nat} (h : l.length = n * w) : (List.range n).flatMap (fun a => (l.drop (a * w)).take w) = l := by
  induction n generalizing l with
  | zero => simp_all
  | succ n ih =>
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have := ih (l := l.drop w) (by simp [h, Nat.succ_mul])
    simp only [List.drop_drop] at this
    simp [Nat.succ_mul, Nat.add_comm _ w, this]

theorem init_read {w size : Nat} {init : List (Nat × Nat × Bool)} (h : init = [] ∨
      init.map (fun b => (b.1, b.2.1)) = (List.range size).flatMap fun a => (List.range w).map fun b => (a, b)) :
    ((List.range size).flatMap fun a => (List.range w).filterMap fun b =>
      (bitAt (if init = [] then ['x'] else init.map fun x => bitChar x.2.2) (a * w + b)).map fun v => (a, b, v)) = init := by
  by_cases e : init = []
  · have : ∀ i, bitAt ['x'] i = none := fun i => bitAt_x (n := 1)
    simp [e, this]
  rcases h with h | h
  · exact absurd h e
  have len : init.length = size * w := by simpa using congrArg List.length h
  conv_rhs => rw [← chunks len]
  simp only [e, ite_false]
  refine List.flatMap_congr fun a ha => ?_
  have ha := List.mem_range.mp ha
  have bound : a * w + w ≤ init.length := by rw [len, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ ha
  have key : ∀ b (hb : b < w), (init[a * w + b].1, init[a * w + b].2.1) = (a, b) := fun b hb => by
    have s := slice_flatMap (l := List.range size) (f := fun a => (List.range w).map fun b => (a, b)) (n := w) (by simp) (by simpa using ha)
    rw [← h] at s
    have := congrArg (·[b]?) s
    simpa [List.getElem?_take, hb, show a * w + b < init.length by omega] using this
  have g : ∀ b ∈ List.range w, ((bitAt (init.map fun x => bitChar x.2.2) (a * w + b)).map fun v => (a, b, v)) = some (init[a * w + b]?.getD (0, 0, false)) :=
    fun b hb => by
      have hb := List.mem_range.mp hb
      have hl : a * w + b < init.length := by omega
      have := key b hb
      rw [bitAt_map (f := fun x : Nat × Nat × Bool => x.2.2) hl]
      grind
  rw [List.filterMap_congr g, show (fun b => some (init[a * w + b]?.getD (0, 0, false))) = some ∘ fun b => init[a * w + b]?.getD (0, 0, false) from rfl,
    List.filterMap_eq_map]
  refine List.ext_getElem (by simp; omega) fun b hb _ => ?_
  have : a * w + b < init.length := by simp at hb; omega
  simp [this]

theorem decode_parts {n : String} {c : CellSpec} (h : printable c) :
    decodeCellSpec (parts n c).1 ((parts n c).2.1.map fun p => (p.1, readPar p.2)) ((parts n c).2.2.map fun p => (p.1, p.2.2)) = c := by
  cases c with
  | unary op s => cases op <;> cases s <;> rfl
  | binary op s s' => cases op <;> cases s <;> cases s' <;> rfl
  | mux => rfl
  | dff w p => cases p <;> rfl
  | dffe w p e => cases p <;> cases e <;> rfl
  | mem w size off ab init wps rps =>
    simp only [printable, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true, List.isEmpty_iff] at h
    obtain ⟨⟨hi, hw⟩, hr⟩ := h
    simp only [decodeCellSpec, parts, List.map_cons, List.map_nil, List.find?_cons, String.reduceBEq, Option.map_some, Option.getD_some,
      Option.bind_some, bit_par, toNat_nat]
    congr 1
    · exact init_read hi
    · refine range_map fun i hi => ?_
      rw [slice (f := MemWrPort.addrBits) (by simp_all) hi, slice (f := MemWrPort.dataBits) (by simp_all) hi,
        slice (f := MemWrPort.enBits) (by simp_all) hi, slice_one (f := MemWrPort.clkBits) (by simp_all) hi, mask_read (by simp_all) hi,
        nonempty (f := MemWrPort.clkBits) (by simp_all) hi]
      simp [bitAt_map hi]
    · refine range_map fun i hi => ?_
      have h := hr _ (List.getElem_mem hi)
      rw [slice (f := MemRdPort.addrBits) (by simp_all) hi, slice (f := MemRdPort.dataBits) (by simp_all) hi,
        slice_one (f := MemRdPort.enBits) (by simp_all) hi, slice_one (f := MemRdPort.srstBits) (by simp_all) hi,
        slice_one (f := MemRdPort.clkBits) (by simp_all) hi, mask_read (by simp_all) hi, nonempty (f := MemRdPort.clkBits) (by simp_all) hi]
      have e₁ : rps[i].enBits.isEmpty = false := by cases e : rps[i].enBits <;> simp_all
      have e₂ : rps[i].srstBits.isEmpty = false := by cases e : rps[i].srstBits <;> simp_all
      have z : ∀ k, paramSliceNat (some (readPar (.bits (.replicate (rps.length * w) 'x')))) (i * w) k = 0 := fun k => by
        induction k <;> simp_all [paramSliceNat, bit_par, bitAt_x]
      simp only [bitAt_map hi, bitAt_x, z, e₁, e₂]
      generalize rps[i] = r at h
      cases r
      simp_all
  | _ => simp [printable] at h

theorem toCell_ofCell {c : Cell} (h : printable c.spec) : toCell (ofCell c) = some c := by
  have ps : ∀ l : List (String × Par), (l.map fun p => (p.1, ofPar p.2)).mapM (fun p => (toPar p.2).map (p.1, ·)) =
      some (l.map fun p => (p.1, readPar p.2)) := fun l => mapM_map' fun p _ => by cases p with | mk k p => cases p <;> rfl
  have ws : ∀ l : List (String × Direction × List Bit), (l.map fun p => (p.1, ofBits p.2.2)).mapM (fun p => (toBits p.2).map (p.1, ·)) =
      some (l.map fun p => (p.1, p.2.2)) := fun l => mapM_map' fun p _ => by simp [toBits_ofBits]
  obtain ⟨n, c⟩ := c
  have d := decode_parts (n := n) h
  simp [toCell, ofCell, J.get, List.lookup, J.fields?, ps, ws, d]
  cases c <;> simp_all [printable]

theorem toName_ofName (p : String × List Bit) : toName (ofName p) = some (.inl p) := by
  simp [toName, ofName, J.get, List.lookup, toBits_ofBits]

theorem toName_ofInit (p : Nat × Bool) : toName (ofInit p) = some (.inr p) := by
  have h : String.singleton (bitChar true) = "1" ∧ String.singleton (bitChar false) = "0" := by decide
  obtain ⟨n, _ | _⟩ := p <;> simp [toName, ofInit, J.get, List.lookup, toBits_ofBits, h]

theorem inl_inr {α β : Type} : (∀ l : List α, l.filterMap (Sum.getLeft? (β := β) ∘ Sum.inl) = l) ∧
    (∀ l : List β, l.filterMap (Sum.getRight? (α := α) ∘ Sum.inr) = l) ∧ (∀ l : List α, l.filterMap (Sum.getRight? (β := β) ∘ Sum.inl) = []) ∧
    ∀ l : List β, l.filterMap (Sum.getLeft? (α := α) ∘ Sum.inr) = [] := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> intro l <;> simp [show (Sum.getLeft? (β := β) ∘ Sum.inl : α → _) = some from rfl,
    show (Sum.getRight? (α := α) ∘ Sum.inr : β → _) = some from rfl]

/-- **The file means the netlist**: reading it gives the netlist back. -/
theorem read_text {m : YosysModule} (h : m.Printable) : YosysModule.read? m.text = some m := by
  simp only [YosysModule.Printable, Bool.and_eq_true, List.all_eq_true] at h
  have names : (m.netnames.map ofName ++ m.inits.map ofInit).mapM toName = some (m.netnames.map .inl ++ m.inits.map .inr) := by
    simp [List.mapM_append, mapM_map' (r := Sum.inl) fun p _ => toName_ofName p, mapM_map' (r := Sum.inr) fun p _ => toName_ofInit p]
  simp [YosysModule.read?, YosysModule.text, J.read_print, toModule, ofModule, J.get, List.lookup, J.fields?,
    mapM_map fun p _ => toPort_ofPort p, mapM_map fun c hc => toCell_ofCell (h.1 c hc), names, List.filterMap_append, List.filterMap_map, inl_inr]

/-! ## Names and defaults -/

/-- One write port has nobody to give way to; a file says it. -/
def alone : CellSpec → CellSpec
  | .mem w size off ab init [p] rps => .mem w size off ab init [{ p with prioMask := [false] }] rps
  | c => c

theorem alone_cases (c : CellSpec) : alone c = c ∨ ∃ w size off ab init p rps, c = .mem w size off ab init [p] rps ∧
    alone c = .mem w size off ab init [{ p with prioMask := [false] }] rps := by
  unfold alone
  split <;> simp

/-- The same netlist, with a number at the end of the name of each cell: in a file, names are distinct. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.numbered (m : YosysModule) : YosysModule :=
  { m with cells := m.cells.zipIdx.map fun c => ⟨c.1.name ++ "_" ++ .ofList (digits c.2), alone c.1.spec⟩ }

theorem digits_plain {n : Nat} : ∀ c ∈ digits n, c ≠ '_' := by
  have d : ∀ k < 10, Char.ofNat (48 + k) ≠ '_' := by decide
  induction n using digits.induct with
  | case1 n h => rw [digits, ite_eq_left h]; simpa using d n h
  | case2 n h ih => rw [digits, ite_eq_right h]; simpa using fun c hc => hc.elim (ih c) fun e => e ▸ d _ (Nat.mod_lt _ (by decide))

theorem numbered_nodup (m : YosysModule) : (m.numbered.cells.map Cell.name).Nodup := by
  have inj : ∀ {a b : String} {i j : Nat}, a ++ "_" ++ .ofList (digits i) = b ++ "_" ++ .ofList (digits j) → i = j := by
    intro a b i j h
    have h := congrArg (fun s => s.toList.reverse.takeWhile (· != '_')) h
    have t : ∀ (i : Nat) (l : List Char), ((digits i).reverse ++ '_' :: l).takeWhile (· != '_') = (digits i).reverse := fun i l => by
      rw [List.takeWhile_append_of_pos (by simpa using fun c hc => digits_plain c hc)]
      simp
    have h : digits i = digits j := by simpa [t] using h
    have h : scan .none (digits i ++ []) = scan .none (digits j ++ []) := by rw [h]
    rw [scan_digits, scan_digits] at h
    simpa [scan] using h
  simp only [YosysModule.numbered, List.map_map, List.nodup_iff_getElem?_ne_getElem?]
  intro i j hij hj
  simp only [List.length_map, List.length_zipIdx] at hj
  simpa [hj, hij.trans hj] using fun e => hij.ne (inj e)

theorem one_write {env : NetEnv} {t off size w ab : Nat} {p : MemWrPort} {k : List Bool} {l : List Nat} {m : MemArray w} :
    applyMemWritesIdx off size w ab env t [{ p with prioMask := k }] l m = applyMemWritesIdx off size w ab env t [p] l m := by
  induction l generalizing m with
  | nil => rfl
  | cons j l ih => cases j <;> simp [ih]

/-- The names of the cells mean nothing. -/
theorem numbered_valid {m : YosysModule} {env : NetEnv} : m.numbered.valid env ↔ m.valid env := by
  have same : ∀ c : Cell, ∀ n, cellValid env ⟨n, alone c.spec⟩ ↔ cellValid env c := fun ⟨_, c⟩ n => by
    rcases alone_cases c with e | ⟨_, _, _, _, _, _, _, rfl, e⟩ <;> rw [e]
    · rfl
    · simp [cellValid, one_write]
  simp only [YosysModule.valid, YosysModule.numbered, List.forall_mem_map, same]
  refine and_congr_right fun _ => ⟨fun h c hc => ?_, fun h c hc => h c.1 (List.fst_mem_of_mem_zipIdx hc)⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
  exact h (m.cells[i], i) (by simp [List.mem_zipIdx_iff_getElem?, hi])

/-- The file for `m`. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.file (m : YosysModule) : String := m.numbered.text

/-- **The file means the netlist**, with numbers in the names. -/
theorem read_file {m : YosysModule} (h : m.cells.all (printable <| alone ·.spec)) : YosysModule.read? m.file = some m.numbered := by
  refine read_text ?_
  simp only [YosysModule.Printable, Bool.and_eq_true, decide_eq_true_eq, numbered_nodup, and_true]
  simp only [YosysModule.numbered, List.all_map, List.all_eq_true] at h ⊢
  exact fun c hc => h c.1 (List.fst_mem_of_mem_zipIdx hc)

/-- What was proved about a netlist holds for the one in the file. -/
theorem _root_.Graphiti.AtomicActions.Lowering.Sound.numbered {V S : Type} {m : StringModule S} {cm rtl} {i : Pinout V} (h : Sound m cm rtl i) : Sound m cm rtl.numbered i := by
  refine ⟨⟨h.ports, ?_, fun d => ?_⟩, fun env hv => h.cycles env (numbered_valid.mp hv)⟩
  · have := h.clocked
    simp only [ClockedBy, YosysModule.numbered, List.all_map, List.all_eq_true] at this ⊢
    intro c hc
    have := this c.1 (List.fst_mem_of_mem_zipIdx hc)
    rcases alone_cases c.1.spec with e | ⟨_, _, _, _, _, _, _, h, e⟩
    · simp only [Function.comp_apply, e]
      exact this
    · simp only [Function.comp_apply, h, e] at this ⊢
      exact this
  · obtain ⟨env, hv, hp⟩ := h.runs d
    exact ⟨env, numbered_valid.mpr hv, hp⟩

end Graphiti.AtomicActions.Lowering.Text

#print axioms Graphiti.AtomicActions.Lowering.Text.read_text
#print axioms Graphiti.AtomicActions.Lowering.Text.read_file
#print axioms Graphiti.AtomicActions.Lowering.Text.numbered_valid
#print axioms Graphiti.AtomicActions.Lowering.Sound.numbered
