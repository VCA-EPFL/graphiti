/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean.Data.Json
public import Graphiti.Core.Types

/-!
# CompCert RTL syntax, arities, and JSON codecs

Defines the CompCert RTL instruction set (`Comparison`, `Condition`, `Operation`, `MemoryChunk`, `Addressing`,
`Instruction`, `Code`, `Function`, `Program`), their `ToString`/`ToJson`/`FromJson` instances, and pure syntactic
queries (`arity`, `successors`, `wellFormed`, `supported`, `Function.instr`).
-/

@[expose] public section

namespace Graphiti.CFG

@[simp] abbrev Reg := Nat
@[simp] abbrev Ptrofs := Int
@[simp] abbrev Node := Nat
@[simp] abbrev Ident := Nat

abbrev Port := InternalPort String

inductive Comparison : Type where
| Ceq : Comparison
| Cne : Comparison
| Clt : Comparison
| Cle : Comparison
| Cgt : Comparison
| Cge : Comparison
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

instance : ToString Comparison where
  toString
  | .Ceq => "Ceq"
  | .Cne => "Cne"
  | .Clt => "Clt"
  | .Cle => "Cle"
  | .Cgt => "Cgt"
  | .Cge => "Cge"

inductive Condition : Type where
| Ccomp (comp : Comparison)
| Ccompu (comp : Comparison)
| Ccompimm (comp : Comparison) (imm : Int)
| Ccompuimm (comp : Comparison) (imm : Int)
| Ccompl (comp : Comparison)
| Ccomplu (comp : Comparison)
| Ccomplimm (comp : Comparison) (imm : Int)
| Ccompluimm (comp : Comparison) (imm : Int)
| Ccompf (comp : Comparison)
| Cnotcompf (comp : Comparison)
| Ccompfs (comp : Comparison)
| Cnotcompfs (comp : Comparison)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

instance : ToString Condition where
  toString
  | .Ccomp comp => s!"Ccomp {comp}"
  | .Ccompu comp => s!"Ccompu {comp}"
  | .Ccompimm comp imm => s!"Ccompimm {comp} {imm}"
  | .Ccompuimm comp imm => s!"Ccompuimm {comp} {imm}"
  | .Ccompl comp => s!"Ccompl {comp}"
  | .Ccomplu comp => s!"Ccomplu {comp}"
  | .Ccomplimm comp imm => s!"Ccomplimm {comp} {imm}"
  | .Ccompluimm comp imm => s!"Ccompluimm {comp} {imm}"
  | .Ccompf comp => s!"Ccompf {comp}"
  | .Cnotcompf comp => s!"Cnotcompf {comp}"
  | .Ccompfs comp => s!"Ccompfs {comp}"
  | .Cnotcompfs comp => s!"Cnotcompfs {comp}"

/-- The number of registers a condition reads. -/
def Condition.arity : Condition → Nat
  | .Ccompimm .. | .Ccompuimm .. | .Ccomplimm .. | .Ccompluimm .. => 1
  | _ => 2

inductive Operation : Type where
| Omove
| Ointconst (imm : Int)
| Olongconst (imm : Int)
| Ofloatconst (imm : Int)
| Osingleconst (imm : Int)
| Oaddrsymbol (id : Ident) (ofs : Ptrofs)
| Oaddrstack (ofs : Ptrofs)
| Ocast8signed
| Ocast16signed
| Oadd
| Oaddimm (imm : Int)
| Oneg
| Osub
| Omul
| Omulhs
| Omulhu
| Odiv
| Odivu
| Omod
| Omodu
| Oand
| Oandimm (imm : Int)
| Oor
| Oorimm (imm : Int)
| Oxor
| Oxorimm (imm : Int)
| Oshl
| Oshlimm (imm : Int)
| Oshr
| Oshrimm (imm : Int)
| Oshru
| Oshruimm (imm : Int)
| Oshrximm (imm : Int)
| Omakelong
| Olowlong
| Ohighlong
| Ocast32signed
| Ocast32unsigned
| Oaddl
| Oaddlimm (imm : Int)
| Onegl
| Osubl
| Omull
| Omullhs
| Omullhu
| Odivl
| Odivlu
| Omodl
| Omodlu
| Oandl
| Oandlimm (imm : Int)
| Oorl
| Oorlimm (imm : Int)
| Oxorl
| Oxorlimm (imm : Int)
| Oshll
| Oshllimm (imm : Int)
| Oshrl
| Oshrlimm (imm : Int)
| Oshrlu
| Oshrluimm (imm : Int)
| Oshrxlimm (imm : Int)
| Onegf
| Oabsf
| Oaddf
| Osubf
| Omulf
| Odivf
| Onegfs
| Oabsfs
| Oaddfs
| Osubfs
| Omulfs
| Odivfs
| Osingleoffloat
| Ofloatofsingle
| Ointoffloat
| Ointuoffloat
| Ofloatofint
| Ofloatofintu
| Ointofsingle
| Ointuofsingle
| Osingleofint
| Osingleofintu
| Olongoffloat
| Olonguoffloat
| Ofloatoflong
| Ofloatoflongu
| Olongofsingle
| Olonguofsingle
| Osingleoflong
| Osingleoflongu
| Ocmp (cond : Condition)
| Osel (cond : Condition)
deriving Repr, Lean.ToJson, Lean.FromJson, Inhabited, DecidableEq

instance : ToString Operation where
  toString
  | .Ocmp cond => s!"Ocmp ({cond})"
  | .Osel cond => s!"Osel ({cond})"
  | op => (repr op).pretty.replace s!"{``Operation}." ""

/-- The number of registers an operation reads. -/
def Operation.arity : Operation → Nat
  | .Ointconst _ | .Olongconst _ | .Ofloatconst _ | .Osingleconst _ | .Oaddrsymbol .. | .Oaddrstack _ => 0
  | .Oadd | .Osub | .Omul | .Omulhs | .Omulhu | .Odiv | .Odivu | .Omod | .Omodu | .Oand | .Oor | .Oxor
  | .Oshl | .Oshr | .Oshru | .Omakelong
  | .Oaddl | .Osubl | .Omull | .Omullhs | .Omullhu | .Odivl | .Odivlu | .Omodl | .Omodlu | .Oandl | .Oorl | .Oxorl
  | .Oshll | .Oshrl | .Oshrlu
  | .Oaddf | .Osubf | .Omulf | .Odivf | .Oaddfs | .Osubfs | .Omulfs | .Odivfs => 2
  | .Ocmp c => c.arity
  | .Osel c => c.arity + 2
  | _ => 1

inductive MemoryChunk : Type where
| Mbool
| Mint8signed
| Mint8unsigned
| Mint16signed
| Mint16unsigned
| Mint32
| Mint64
| Mfloat32
| Mfloat64
| Many32
| Many64
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

instance : ToString MemoryChunk where
  toString
  | .Mbool => "bool"
  | .Mint8signed => "int8signed"
  | .Mint8unsigned => "int8unsigned"
  | .Mint16signed => "int16signed"
  | .Mint16unsigned => "int16unsigned"
  | .Mint32 => "int32"
  | .Mint64 => "int64"
  | .Mfloat32 => "float32"
  | .Mfloat64 => "float64"
  | .Many32 => "any32"
  | .Many64 => "any64"

inductive Addressing : Type where
| Aindexed (ofs : Ptrofs)
| Aglobal (id : Ident) (ofs : Ptrofs)
| Ainstack (ofs : Ptrofs)
deriving Repr, DecidableEq, Lean.ToJson, Lean.FromJson, Inhabited

instance : ToString Addressing where
  toString
  | .Aindexed ofs => s!"Aindexed {ofs}"
  | .Aglobal id ofs => s!"Aglobal {id} {ofs}"
  | .Ainstack ofs => s!"Ainstack {ofs}"

deriving instance Lean.ToJson for Sum
deriving instance Lean.FromJson for Sum

inductive Instruction : Type where
| Inop (next : Node)
| Iop (operation : Operation) (regs : List Reg) (dest : Reg) (next : Node)
| Iload (chunk : MemoryChunk) (addr : Addressing) (regs : List Reg) (dest : Reg) (next : Node)
| Istore (chunk : MemoryChunk) (addr : Addressing) (regs : List Reg) (source : Reg) (next : Node)
| Icall (dest : Reg) (function : Sum Reg String) (args : List Reg) (next : Node)
| Icond (cond : Condition) (regs : List Reg) (true_next : Node) (false_next : Node)
| Ijumptable (reg : Reg) (table : List Node)
| Ireturn (reg : Option Reg)
deriving Repr, Lean.ToJson, Lean.FromJson, Inhabited, DecidableEq

instance : ToString Instruction where
  toString
  | .Inop _ => "Inop"
  | .Iop op r d _ => s!"Iop ({op}, {r}, {d})"
  | .Iload chk addr r d _ => s!"Iload ({chk}, {addr}, {r}, {d})"
  | .Istore chk addr r s _ => s!"Istore ({chk}, {addr}, {r}, {s})"
  | .Icall _ _ _ _ => "Icall"
  | .Icond c r _ _ => s!"Icond ({c}, {r})"
  | .Ijumptable r _ => s!"Ijumptable ({r})"
  | .Ireturn r => s!"Ireturn {r}"

def Instruction.successors : Instruction → List Node
  | .Inop n | .Iop _ _ _ n | .Iload _ _ _ _ n | .Istore _ _ _ _ n | .Icall _ _ _ n => [n]
  | .Icond _ _ n₁ n₂ => [n₁, n₂]
  | .Ijumptable _ tbl => tbl
  | .Ireturn _ => []

/-- An instruction whose operation or condition has the right number of arguments. -/
def Instruction.wellFormed : Instruction → Bool
  | .Iop o args _ _ => args.length = o.arity
  | .Icond c args _ _ => args.length = c.arity
  | _ => true

/-- `codeToCCCFG` is defined for these instructions. -/
def Instruction.supported : Instruction → Bool
  | .Inop _ | .Iop .. | .Icond .. | .Ireturn _ => true
  | .Iload .. | .Istore .. | .Icall .. | .Ijumptable .. => false

def Code : Type := Std.TreeMap String Instruction
deriving Repr, Lean.ToJson, Lean.FromJson, Inhabited

structure Function : Type where
  params : List Reg
  stacksize : Nat
  code : Code
  entrypoint : Node
deriving Repr, Lean.ToJson, Lean.FromJson, Inhabited

/-- The instruction at a program counter. -/
def Function.instr (f : Function) (pc : Node) : Option Instruction := Std.TreeMap.get? f.code (toString pc)

def Program : Type := Std.TreeMap String Function
deriving Repr, Lean.ToJson, Lean.FromJson, Inhabited

end Graphiti.CFG
