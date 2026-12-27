/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean
import Graphiti.Projects.AtomicActions.Ecp5.Equivalent

/-!
# Mapped netlists from files

`ecp5_netlist m from "f" of gold` reads two files next to the Lean file, and defines

- `m`, the netlist in `f.cells`, and
- the theorem `m.checked`: all checks of `Checked` hold for `m` and `gold`, with the data in `f.proof`.

Nothing here has to be trusted: `m` is a value that can be printed, and the kernel does all checks of the theorem again.

The words of a line of `f.cells` are: `P` name direction wires, for a port, and the arguments of a part, with a letter for its kind.
The wires are numbers; 0 and 1 are the constants.  The enable of a register is 1, a wire, or `-` and a wire.
A line of `f.proof` is

- `K` node literal: a register and what it is in the proved netlist,
- `M` and the fields of a `Ram`,
- `S` node literal nodes: the node is equal to the literal, and a table over the last nodes shows it,
- `T` node literal node node nodes: the same, but the table shows it for the next two nodes, which have the same replacements,
- `R` phase: use what the memories of this phase read, or
- `E` table nodes: one more gate, over the four nodes.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

deriving instance Lean.ToExpr for Enable
deriving instance Lean.ToExpr for Ecp5.Cell
deriving instance Lean.ToExpr for Ram
deriving instance Lean.ToExpr for Ins
deriving instance Lean.ToExpr for Step

/-! ## The netlist -/

def bitOfNat : Nat → Bit
  | 0 => .zero
  | 1 => .one
  | n => .net n

def readCell (k : Char) (l : List String) : Option Cell := do
  let nat (s : String) := s.toNat?
  let bits := (l.map fun s => bitOfNat (nat s |>.getD 0)).toArray
  let b (i : Nat) := bits.getD i .zero
  let n (i : Nat) := l[i]? >>= nat
  match k with
  | 'L' => return .lut4 (← n 0) (b 1) (b 2) (b 3) (b 4) (b 5)
  | 'F' => return .pfumx (b 0) (b 1) (b 2) (b 3)
  | 'X' => return .l6mux21 (b 0) (b 1) (b 2) (b 3)
  | 'C' => return .ccu2c (← n 0) (← n 1) (b 2) (b 3) (b 4) (b 5) (b 6) (b 7) (b 8) (b 9) (b 10) (b 11) (b 12) (b 13)
  | 'R' =>
    let ce ← l[1]?
    let ce := if ce == "1" then .always else if ce.startsWith "-" then .low (bitOfNat ((ce.drop 1).toNat?.getD 0)) else .high (b 1)
    return .ff ((← n 0) == 1) ce (b 2) (b 3) (b 4) (b 5)
  | 'D' =>
    let four (i : Nat) := (bits.toList.drop i).take 4
    return .dpr16x4 (← n 0) (b 1) (b 2) (four 3) (four 7) (four 11) (four 15)
  | _ => none

def readNetlist (name file : String) : Except String Netlist := do
  let mut ports := #[]
  let mut cells := #[]
  for line in file.splitOn "\n" do
    match line.splitOn " " with
    | "P" :: name :: dir :: l => ports := ports.push ⟨name, if dir == "input" then .input else .output, l.map fun s => bitOfNat (s.toNat?.getD 0)⟩
    | k :: l => unless k.isEmpty do match readCell k.front l with
      | some c => cells := cells.push c
      | none => throw s!"this is not a part: {line}"
    | [] => pure ()
  return ⟨name, ports.toList, cells.toList⟩

/-! ## The data of the proof -/

inductive Hint where
  | link (n l : Nat)
  | ram (r : Ram)
  | step (n l x y : Nat) (leaves : List Nat)
  | reads (phase : Nat)
  | more (i : Ins)

def readHint (line : String) : Option Hint := do
  let k :: l := line.splitOn " " | none
  match k, ← l.mapM (·.toNat?) with
  | "K", [n, l] => return .link n l
  | "M", i :: port :: row :: col :: ra :: wa :: wd :: en :: phase :: reads => return .ram ⟨i, port, row, col, ra, wa, wd, en, reads, phase⟩
  | "S", n :: l :: leaves => return .step n l n (l / 2) leaves
  | "T", n :: l :: x :: y :: leaves => return .step n l x y leaves
  | "R", [phase] => return .reads phase
  | "E", [f, a, b, c, d] => return .more ⟨f, a, b, c, d⟩
  | _, _ => none

/-- Numbers of `w` bits as one number. -/
partial def packed (w : Nat) (a : Array Nat) : Nat := go 0 a.size
where go (i n : Nat) : Nat := if n = 0 then 0 else if n = 1 then a[i]! else go i (n / 2) + go (i + n / 2) (n - n / 2) <<< (w * (n / 2))

/-- Where the wires of one side are, as `place` wants them. -/
def places (kind : Nat) (l : Array Node) : Nat := Id.run do
  let mut a := #[]
  for h : i in [0:l.size] do
    if l[i].id % 4 == kind then
      let n := l[i].id / 4
      if n ≥ a.size then a := a ++ Array.replicate (n + 1 - a.size) 0
      a := a.set! n i
  return packed 20 a

/-- The data for `Checked`. -/
structure Data where
  (PG PM A G Q R₀ : Nat)
  nodes : Array Node

def data (gold : YosysModule) (m : Netlist) (links : List (Nat × Lit)) (more : List Ins) : Data :=
  let ids := (cells gold m 0 0 0).toArray
  let PG := places 1 ids
  let PM := places 2 ids
  let A := (startMask gold.inits 0).getD 0
  let l := (nodes gold m PG PM A more).toArray
  ⟨PG, PM, A, packed 104 (l.map (·.code)), packed 48 (l.map fun nd => nd.kind + 4 * nd.id), (addPairs (known gold m PG PM links) 0).getD 0, l⟩

/-- The node `n` is `l`: the gates between the nodes `x` and `y` and the leaves, as a `Step`.  `reps` has the replacements up to here. -/
def step (code : Array Nat) (reps : Array Nat) (n l x y : Nat) (leaves : List Nat) : Step := Id.run do
  let rep x := let c := reps.getD x 0; if c == 0 then x else (c - 1) / 2
  -- an input counts if the table looks at it
  let ins x := let c := code.getD x 0; [0, 1, 2, 3].map fun j =>
    if (List.range 16).any fun r => c.testBit r != c.testBit (r ^^^ 2 ^ j) then rep (input c j) else 0
  let mut pos : Std.HashMap Nat Nat := {(0, 0)}
  for x in leaves do pos := pos.insert x pos.size
  let mut gates := #[]
  let mut todo := [(x, false), (y, false)]
  while !todo.isEmpty do
    let (x, ready) :: rest := todo | break
    todo := rest
    if pos.contains x then continue
    if ready then
      let place j := pos.getD ((ins x).getD j 0) 0
      gates := gates.push ⟨x, place 0, place 1, place 2, place 3⟩
      pos := pos.insert x pos.size
    else todo := ((ins x).map (·, false)) ++ (x, true) :: rest
  return ⟨n, l, leaves.length, packed 20 (0 :: leaves).toArray, gates.toList, pos.getD y 0, pos.getD x 0⟩

/-! ## The question for the program that writes `f.proof` -/

/-- The nodes, what is known at the start of a cycle except for the registers, which nodes have to be equal, and the small memories. -/
def question (gold : YosysModule) (m : Netlist) : String := Id.run do
  let d := data gold m [] []
  let at_ := place d.PM
  let list (l : List Nat) := s!"{l}"
  let nodes := d.nodes.map fun nd => list (nd.id :: nd.kind :: nd.code % 65536 :: if nd.code == 0 then [] else [0, 1, 2, 3].map (input nd.code))
  let known := (known gold m d.PG d.PM []).map fun x => list [x.1, x.2]
  let ports := gold.ports.flatMap fun p => (p.bits.zip (m.shell.portBits p.name)).map fun x => list [place d.PG x.1, at_ x.2]
  let rams := (m.cells.filterMap dpr?).map fun r => s!"[{at_ r.wre},{list (r.wad.map at_)},{list (r.di.map at_)},{list (r.rad.map at_)},{list (r.out.map at_)}]"
  let mems := gold.cells.zipIdx.filterMap fun (c, i) => match c.spec with
    | .mem w _ _ abits .. => some (list [i, w, abits])
    | _ => none
  return s!"\{\"nodes\":{nodes.toList},\n\"known\":{known},\n\"ports\":{ports},\n\"rams\":{rams},\n\"mems\":{mems}}"

/-! ## The command -/

section

open Lean Elab Command

/-- Numbers without `OfNat`, so that the kernel sees them at once. -/
def raw (e : Expr) : Expr := e.replace fun e => if e.isAppOfArity ``OfNat.ofNat 3 then some e.appFn!.appArg! else none

/-- A long list, as a tree of short ones. -/
partial def longList {α : Type} [ToExpr α] (l : List α) : Expr :=
  if l.length ≤ 200 then raw (toExpr l) else
    mkApp3 (mkConst ``List.append [0]) (toTypeExpr α) (longList (l.take (l.length / 2))) (longList (l.drop (l.length / 2)))

private def define (n : Name) (type value : Expr) : CommandElabM Unit :=
  liftCoreM <| addDecl <| .defnDecl { name := n, levelParams := [], type, value, hints := .regular 1, safety := .safe }

elab "leaf_tables%" : term => return raw (toExpr leafTables)

/-- `leafTables`, computed. -/
noncomputable def leafValues : List Nat := leaf_tables%

theorem leafValues_eq : leafValues = leafTables := by decide +kernel

theorem Chain.table {gold : YosysModule} {G Q PM R R' R'' : Nat} {rams : List (Dpr × Ram)} (l : List Step)
    (e : Ecp5.sweep leafValues G l R = some R') (rest : Chain gold G Q PM rams R' R'') : Chain gold G Q PM rams R R'' :=
  .sweep l (by rwa [leafValues_eq] at e) rest

theorem Checked.of {gold gold' : YosysModule} {m : Netlist} {more PG PM A G Q R₀ R links rams} (e : gold' = gold)
    (c : Checked gold' m more PG PM A G Q R₀ R links rams) : Checked gold m more PG PM A G Q R₀ R links rams := e ▸ c

/-- How much work for the kernel goes into one theorem. -/
def pieceSize : Nat := 6000

elab "ecp5_netlist " m:ident " from " f:str " of " gold:ident : command => withScope (fun s => { s with opts := Elab.async.set s.opts false }) do
  -- one theorem after the other: all at once need too much memory
  let path := ((System.FilePath.mk (← getFileName)).parent.getD ".") / f.getString
  let m := m.getId.toString
  let name (s : String) := m ++ "." ++ s
  let full (s : String) : CommandElabM Name := return (← getCurrNamespace) ++ s.toName
  let nat (s : String) (n : Nat) := do define (← full (name s)) (mkConst ``Nat) (mkRawNatLit n)
  let list {α : Type} [ToExpr α] (s : String) (l : List α) : CommandElabM Unit := do define (← full (name s)) (toTypeExpr (List α)) (longList l)
  let run (text : String) : CommandElabM Unit := do
    elabCommand (← ofExcept (Parser.runParserCategory (← getEnv) `command text))
  let check (s p : String) := run s!"theorem {name s} : {p} := by decide +kernel"
  let g := name "gold"
  let goldValue ← unsafe liftTermElabM do
    let c ← realizeGlobalConstNoOverloadWithInfo gold
    Meta.evalExpr YosysModule (mkConst ``YosysModule) (mkConst c)
  let net ← ofExcept (readNetlist m (← IO.FS.readFile (path.withExtension "cells")))
  -- the proved netlist, computed
  let goldName ← full g
  define goldName (mkConst ``YosysModule) (mkAppN (mkConst ``YosysModule.mk) #[toExpr goldValue.name, raw (toExpr goldValue.ports), longList goldValue.cells,
    longList goldValue.inits, longList goldValue.netnames])
  check "same" s!"{g} = {gold.getId}"
  define (← full m) (mkConst ``Netlist) (mkApp3 (mkConst ``Netlist.mk) (toExpr net.name) (raw (toExpr net.ports)) (longList net.cells))
  let hints ← ((← IO.FS.readFile (path.withExtension "proof")).splitOn "\n").filter (· != "") |>.mapM fun line =>
    match readHint line with | some h => pure h | none => throwError "this is not a hint: {line}"
  let links := hints.filterMap fun | .link n l => some (n, l) | _ => none
  let rams := hints.filterMap fun | .ram r => some r | _ => none
  let more := hints.filterMap fun | .more i => some i | _ => none
  let d := data goldValue net links more
  nat "PG" d.PG; nat "PM" d.PM; nat "A" d.A; nat "G" d.G; nat "Q" d.Q; nat "r0" d.R₀
  list "more" more; list "links" links; list "ramList" rams
  check "start" s!"startMask ({g}).inits 0 = some {m}.A"
  check "packed" s!"rows (nodes {g} {m} {m}.PG {m}.PM {m}.A {m}.more) 0 0 0 0 0 0 = some ({m}.G, {m}.Q)"
  check "pins" s!"pinsOk? {g} {m} {m}.PG {m}.PM {m}.Q = true"
  check "fits" s!"(({m}).withRams {m}.ramList).all (fitsAt {g}) = true"
  check "known" s!"addPairs (known {g} {m} {m}.PG {m}.PM {m}.links) 0 = some {m}.r0"
  -- the way from `r0` to the end, in pieces
  let code := d.nodes.map (·.code)
  let mut R := d.R₀
  let mut reps := (Array.range code.size).map (slot 24 R ·)
  let mut chain := ""
  let mut i := 0
  let mut piece : Array Step := #[]
  let mut work := 0
  for h in hints ++ [.reads 0] do
    if !piece.isEmpty && (h matches .reads _ || work > pieceSize) then
      R := packed 24 reps
      list s!"steps{i}" piece.toList; nat s!"r{i + 1}" R
      check s!"sweep{i}" s!"sweep leafValues {m}.G {m}.steps{i} {m}.r{i} = some {m}.r{i + 1}"
      chain := chain ++ s!".table _ {m}.sweep{i} <| "
      i := i + 1; piece := #[]; work := 0
    match h with
    | .step n l x y leaves =>
      let s := step code reps n l x y leaves
      piece := piece.push s; work := work + s.gates.length + 2; reps := reps.set! n (l + 1)
    | .reads (phase + 1) =>
      let some R' := addRams goldValue d.Q d.PM (phase + 1) (net.withRams rams) R | throwError "the memories of phase {phase + 1} do not agree"
      R := R'; reps := (Array.range code.size).map (slot 24 R ·)
      nat s!"r{i + 1}" R
      check s!"reads{i}" s!"addRams {g} {m}.Q {m}.PM {phase + 1} (({m}).withRams {m}.ramList) {m}.r{i} = some {m}.r{i + 1}"
      chain := chain ++ s!".reads _ {m}.reads{i} <| "
      i := i + 1
    | _ => pure ()
  check "linked" s!"{m}.links.all (linkOk {m}.Q {m}.r{i}) = true"
  check "writes" s!"(({m}).withRams {m}.ramList).all (writesOk {m}.Q {m}.PM {m}.r{i} {g}) = true"
  check "agree" s!"portsOk {g} {m} {m}.PG {m}.PM {m}.Q {m}.r{i} = true"
  run s!"theorem {m}.checked : Checked {gold.getId} {m} {m}.more {m}.PG {m}.PM {m}.A {m}.G {m}.Q {m}.r0 {m}.r{i} {m}.links {m}.ramList :=
    .of {m}.same ⟨{m}.start, {m}.packed, {m}.pins, {m}.fits, {m}.known, {chain}.done, {m}.linked, {m}.writes, {m}.agree⟩"

end

end Graphiti.AtomicActions.Ecp5
