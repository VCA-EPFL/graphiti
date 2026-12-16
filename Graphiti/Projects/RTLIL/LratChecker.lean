/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Std.Data.HashMap
import Graphiti.Projects.RTLIL.JsonImport

/-!
# Standalone Executable Indexed-LRAT Equivalence & Invariant Checker (`LratChecker`)

Zero-Mathlib, zero-Batteries executable core of `Graphiti.Projects.RTLIL.RtlilAbstractor`,
importing ONLY `JsonImport` and `Std.Data.HashMap` so it can be compiled natively in seconds
with `leanc -O3` to verify 100,000+-gate RTLIL circuits (`mem_ctrl`) in a few seconds while
remaining the **exact** function proven sound by `RtlilAbstractor.checkInvProof_sound` and
`RtlilAbstractor.checkLratEquiv_syncEquiv` (`mDst.toStreamModule ≃_sync mSrc.toStreamModule`).
-/

namespace Graphiti.RTLIL.LratChecker

open Graphiti.RTLIL.Json

/-! ## 1. Acyclic Combinational DAG & Port Pairing Checks -/

/-- Decidable extraction of `(outNet, inputBits)` for supported 1-bit combinational cells. -/
def combGateInfo : CellSpec → Option (Nat × List Bit)
  | .unary .not false 1 1 [a] [.net y]              => some (y, [a])
  | .unary .pos false 1 1 [a] [.net y]              => some (y, [a])
  | .binary .and false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .binary .or  false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .binary .xor false false 1 1 1 [a] [b] [.net y] => some (y, [a, b])
  | .lut w _ a [.net y] => if a.length == w then some (y, a) else none
  | _ => none

/-- Check that every bit in `bs` is valid under `defined`. -/
def bitsDefined (defined : Array Bool) (bs : List Bit) : Bool :=
  bs.all fun b =>
    match b with
    | .zero | .one => true
    | .net nid => defined.getD nid false
    | .x | .z => false

/-- Check topological well-formedness of a list of combinational cells against `defined`. -/
def checkCombCells (defined : Array Bool) : List Cell → Bool
  | [] => true
  | c :: cs =>
    match combGateInfo c.spec with
    | none => false
    | some (y, ins) =>
      if h : 2 ≤ y ∧ y < defined.size then
        if !defined[y] && bitsDefined defined ins then
          checkCombCells (defined.set y true) cs
        else false
      else false

def maxBitNet (acc : Nat) : Bit → Nat
  | .net nid => max acc nid
  | _ => acc

def maxPortNet (m : YosysModule) : Nat :=
  m.ports.foldl (fun acc p => p.bits.foldl maxBitNet acc) 2

def maxCellNet (m : YosysModule) : Nat :=
  m.cells.foldl (fun acc c =>
    match combGateInfo c.spec with
    | some (y, ins) => ins.foldl maxBitNet (max acc y)
    | none => acc) (maxPortNet m)

def initInputDefined (m : YosysModule) : Option (Array Bool) :=
  let sz := maxCellNet m + 1
  let arr := Array.replicate sz false
  m.inputPorts.foldlM (fun a p =>
    p.bits.foldlM (fun a' b =>
      match b with
      | .net nid =>
        if h : 2 ≤ nid ∧ nid < a'.size then some (a'.set nid true)
        else none
      | .zero | .one => some a'
      | .x | .z => none) a) arr

def checkCombDag (m : YosysModule) : Bool :=
  if !m.inits.isEmpty then false
  else
    match initInputDefined m with
    | none => false
    | some def0 => checkCombCells def0 m.cells

def checkAllCovered (n : Nat) (order : List Nat) : Bool :=
  let seen := order.foldl
    (fun (arr : Array Bool) i => if h : i < arr.size then arr.set i true h else arr)
    (Array.replicate n false)
  seen.all id

def reorderModule (m : YosysModule) (order : List Nat) : YosysModule :=
  if order.isEmpty then m
  else
    let arr := m.cells.toArray
    { m with cells := order.filterMap (fun i => arr[i]?) }

def checkCombDagOrder (m : YosysModule) (order : List Nat) : Bool :=
  if order.isEmpty then checkCombDag m
  else checkAllCovered m.cells.length order && checkCombDag (reorderModule m order)

def pairPortBits : List Port → List Port → List (Bit × Bit)
  | [], [] => []
  | p1 :: ps1, p2 :: ps2 => p1.bits.zip p2.bits ++ pairPortBits ps1 ps2
  | _, _ => []

/-! ## 2. Tseitin CNF & Indexed LRAT / RUP Checker -/

/-- SAT literal encoded as `2 * var + (if negated then 1 else 0)`. -/
abbrev Lit := Nat

/-- Disjunctive clause of literals. -/
abbrev Clause := List Lit

/-- Indexed clause database (`clauseId ↦ clause`). -/
abbrev ClauseDB := Std.HashMap Nat Clause

@[inline] def posLit (v : Nat) : Lit := 2 * v
@[inline] def negLit (v : Nat) : Lit := 2 * v + 1
@[inline] def negateLit (l : Lit) : Lit :=
  if l % 2 == 1 then l - 1 else l + 1

def bitToLit (shift : Nat) (isDst : Bool) : Bit → Option Lit
  | .zero    => some 0
  | .one     => some 1
  | .net nid =>
    if isDst then
      if nid ≥ 2 then some (posLit (shift + nid)) else none
    else
      if 2 ≤ nid && nid < shift then some (posLit nid) else none
  | .x => none
  | .z => none

def bitsToLits (shift : Nat) (isDst : Bool) : List Bit → Option (List Lit)
  | [] => some []
  | b :: bs => do
    let l ← bitToLit shift isDst b
    let ls ← bitsToLits shift isDst bs
    pure (l :: ls)

def lutGuardLits : Nat → List Lit → List Lit
  | _, [] => []
  | idx, l :: ls => (if idx % 2 == 1 then negateLit l else l) :: lutGuardLits (idx / 2) ls

def lutRowClause (yLit : Lit) (mask : Nat) (aLits : List Lit) (idx : Nat) : Clause :=
  (if mask.testBit idx then yLit else negateLit yLit) :: lutGuardLits idx aLits

def lutAllClausesAux (yLit : Lit) (mask : Nat) (aLits : List Lit) : Nat → List Clause
  | 0 => []
  | n + 1 => lutRowClause yLit mask aLits n :: lutAllClausesAux yLit mask aLits n

def cellToCnf (shift : Nat) (isDst : Bool) : CellSpec → Option (List Clause)
  | .unary .not false 1 1 [a] [.net y] => do
    let la ← bitToLit shift isDst a
    let ly ← bitToLit shift isDst (.net y)
    pure [[ly, la], [negateLit ly, negateLit la]]
  | .unary .pos false 1 1 [a] [.net y] => do
    let la ← bitToLit shift isDst a
    let ly ← bitToLit shift isDst (.net y)
    pure [[negateLit ly, la], [ly, negateLit la]]
  | .binary .and false false 1 1 1 [a] [b] [.net y] => do
    let la ← bitToLit shift isDst a
    let lb ← bitToLit shift isDst b
    let ly ← bitToLit shift isDst (.net y)
    pure [[negateLit ly, la], [negateLit ly, lb], [ly, negateLit la, negateLit lb]]
  | .binary .or false false 1 1 1 [a] [b] [.net y] => do
    let la ← bitToLit shift isDst a
    let lb ← bitToLit shift isDst b
    let ly ← bitToLit shift isDst (.net y)
    pure [[ly, negateLit la], [ly, negateLit lb], [negateLit ly, la, lb]]
  | .binary .xor false false 1 1 1 [a] [b] [.net y] => do
    let la ← bitToLit shift isDst a
    let lb ← bitToLit shift isDst b
    let ly ← bitToLit shift isDst (.net y)
    pure [
      [negateLit ly, la, lb],
      [negateLit ly, negateLit la, negateLit lb],
      [ly, negateLit la, lb],
      [ly, la, negateLit lb]
    ]
  | .lut w mask a [.net y] =>
    if a.length == w && w ≤ 6 then do
      let aLits ← bitsToLits shift isDst a
      let ly ← bitToLit shift isDst (.net y)
      pure (lutAllClausesAux ly mask aLits (1 <<< w))
    else none
  | _ => none

inductive ClauseScan where
  | sat
  | conflict
  | unit (u : Lit)
  | multi
  deriving DecidableEq, Repr

def scanClauseAux (assign : Std.HashMap Nat Bool) : List Lit → Option Lit → ClauseScan
  | [], none => .conflict
  | [], some u => .unit u
  | l :: ls, acc =>
    match assign[l / 2]? with
    | some b =>
      let litVal := if l % 2 == 1 then !b else b
      if litVal then .sat
      else scanClauseAux assign ls acc
    | none =>
      match acc with
      | none => scanClauseAux assign ls (some l)
      | some _ => .multi

def scanClause (assign : Std.HashMap Nat Bool) (cl : Clause) : ClauseScan :=
  scanClauseAux assign cl none

def assumeNegClause (cl : Clause) (assign : Std.HashMap Nat Bool) :
    Option (Std.HashMap Nat Bool) :=
  match cl with
  | [] => some assign
  | l :: ls =>
    let v := l / 2
    let want := l % 2 == 1
    match assign[v]? with
    | some b =>
      if b == want then assumeNegClause ls assign
      else none
    | none => assumeNegClause ls (assign.insert v want)

def checkRupHints (db : ClauseDB) (assign : Std.HashMap Nat Bool) : List Nat → Bool
  | [] => false
  | hid :: rest =>
    match db[hid]? with
    | none => false
    | some hcl =>
      match scanClause assign hcl with
      | .conflict => true
      | .unit u =>
        checkRupHints db (assign.insert (u / 2) (!(u % 2 == 1))) rest
      | .sat | .multi => false

def checkRupStep (db : ClauseDB) (cl : Clause) (hints : List Nat) : Bool :=
  match assumeNegClause cl ∅ with
  | none => true
  | some a0 => checkRupHints db a0 hints

inductive LratStep where
  | add (cid : Nat) (cl : Clause) (hints : List Nat)
  | del (cids : List Nat)
  deriving Repr

def runLratSteps (db : ClauseDB) : List LratStep → Option ClauseDB
  | [] => some db
  | .add cid cl hints :: rest =>
    if checkRupStep db cl hints then
      runLratSteps (db.insert cid cl) rest
    else none
  | .del cids :: rest =>
    runLratSteps (cids.foldl (fun d id => d.erase id) db) rest

def addClauses (db : ClauseDB) (nextCid : Nat) : List Clause → ClauseDB × Nat
  | [] => (db, nextCid)
  | cl :: cls => addClauses (db.insert nextCid cl) (nextCid + 1) cls

def addModuleCellsCnf (shift : Nat) (isDst : Bool) :
    List Cell → ClauseDB → Nat → Option (ClauseDB × Nat)
  | [], db, nextCid => some (db, nextCid)
  | c :: cs, db, nextCid => do
    let cls ← cellToCnf shift isDst c.spec
    let (db', nextCid') := addClauses db nextCid cls
    addModuleCellsCnf shift isDst cs db' nextCid'

def addInputEquivCnf (shift : Nat) :
    List (Bit × Bit) → ClauseDB → Nat → Option (ClauseDB × Nat)
  | [], db, nextCid => some (db, nextCid)
  | (bSrc, bDst) :: rest, db, nextCid => do
    let lSrc ← bitToLit shift false bSrc
    let lDst ← bitToLit shift true bDst
    let (db', nextCid') := addClauses db nextCid [[negateLit lSrc, lDst], [lSrc, negateLit lDst]]
    addInputEquivCnf shift rest db' nextCid'

def buildInvInitDB (mSrc : YosysModule) (shift : Nat) : Option (ClauseDB × Nat) := do
  let db0 : ClauseDB := (∅ : ClauseDB).insert 0 [1]
  addModuleCellsCnf shift false mSrc.cells db0 1

def checkInvProof (mSrc : YosysModule) (shift : Nat) (steps : List LratStep)
    (invCid : Nat) (invCl : Clause) : Bool :=
  match buildInvInitDB mSrc shift with
  | none => false
  | some (db0, _) =>
    match runLratSteps db0 steps with
    | none => false
    | some dbFinal => dbFinal[invCid]? == some invCl

structure LratEquivCert where
  shift        : Nat
  srcOrder     : List Nat
  dstOrder     : List Nat
  steps        : List LratStep
  outProofCids : List (Nat × Nat)
  deriving Repr

def buildEquivInitDB (mSrc mDst : YosysModule) (shift : Nat) : Option (ClauseDB × Nat) := do
  let db0 : ClauseDB := (∅ : ClauseDB).insert 0 [1]
  let (db1, n1) ← addInputEquivCnf shift (pairPortBits mSrc.inputPorts mDst.inputPorts) db0 1
  let (db2, n2) ← addModuleCellsCnf shift false mSrc.cells db1 n1
  addModuleCellsCnf shift true mDst.cells db2 n2

def checkOutputsProven (shift : Nat) (dbFinal : ClauseDB) :
    List (Bit × Bit) → List (Nat × Nat) → Bool
  | [], [] => true
  | (bSrc, bDst) :: ps, (cidF, cidB) :: cs =>
    match bitToLit shift false bSrc, bitToLit shift true bDst with
    | some lSrc, some lDst =>
      let ok :=
        (lSrc == lDst) ||
        (dbFinal[cidF]? == some [negateLit lSrc, lDst] &&
         dbFinal[cidB]? == some [lSrc, negateLit lDst])
      if ok then checkOutputsProven shift dbFinal ps cs else false
    | _, _ => false
  | _, _ => false

def checkLratEquiv (mSrc mDst : YosysModule) (cert : LratEquivCert) : Bool :=
  if !(mDst.sameInterface mSrc) then false
  else if mDst.inputPorts ≠ mSrc.inputPorts then false
  else if !(checkCombDagOrder mSrc cert.srcOrder) || !(checkCombDagOrder mDst cert.dstOrder) then false
  else
    match buildEquivInitDB mSrc mDst cert.shift with
    | none => false
    | some (db0, _) =>
      match runLratSteps db0 cert.steps with
      | none => false
      | some dbFinal =>
        checkOutputsProven cert.shift dbFinal
          (pairPortBits mSrc.outputPorts mDst.outputPorts) cert.outProofCids

end Graphiti.RTLIL.LratChecker
