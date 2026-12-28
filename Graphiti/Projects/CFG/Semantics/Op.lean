/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Value

/-!
# Conditions, operations and addressing modes

`evalCondition`, `evalOperation` and `evalAddressing` follow `riscV/Op.v` of CompCert.  They return `none` where
CompCert gets stuck, which includes an application to the wrong number of arguments.

`Condition.unit` and `Operation.unit` are the functional units of the dataflow graph.  They only see the operands, and
always produce a result.  `Condition.unit_eq` and `Operation.unit_eq` show that a functional unit agrees with CompCert
whenever CompCert defines the result.
-/

@[expose] public section

namespace Graphiti.CFG

/-- `eval_condition` -/
def evalCondition (valid : Block → Int → Bool) : Condition → List Val → Option Bool
  | .Ccomp c, [v₁, v₂] => v₁.cmp? c v₂
  | .Ccompu c, [v₁, v₂] => v₁.cmpu? c v₂
  | .Ccompimm c n, [v] => v.cmp? c (.int (.ofInt 32 n))
  | .Ccompuimm c n, [v] => v.cmpu? c (.int (.ofInt 32 n))
  | .Ccompl c, [v₁, v₂] => v₁.cmpl? c v₂
  | .Ccomplu c, [v₁, v₂] => v₁.cmplu? valid c v₂
  | .Ccomplimm c n, [v] => v.cmpl? c (.long (.ofInt 64 n))
  | .Ccompluimm c n, [v] => v.cmplu? valid c (.long (.ofInt 64 n))
  | .Ccompf c, [v₁, v₂] => v₁.cmpf? c v₂
  | .Cnotcompf c, [v₁, v₂] => (v₁.cmpf? c v₂).map not
  | .Ccompfs c, [v₁, v₂] => v₁.cmpfs? c v₂
  | .Cnotcompfs c, [v₁, v₂] => (v₁.cmpfs? c v₂).map not
  | _, _ => none

/-- The part of CompCert's global environment that evaluation depends on. -/
structure Symbols where
  find : Ident → Option Block
deriving Inhabited

/-- `Genv.symbol_address` -/
def Symbols.address (ge : Symbols) (id : Ident) (ofs : Ptrofs) : Val :=
  match ge.find id with
  | some b => .ptr b (.ofInt 64 ofs)
  | none => .undef

section Eval

open Val

/-- The operations that only depend on their operands. -/
def Operation.eval : Operation → List Val → Option Val
  | .Omove, [v] => some v
  | .Ointconst n, [] => some (.int (.ofInt 32 n))
  | .Olongconst n, [] => some (.long (.ofInt 64 n))
  | .Ofloatconst n, [] => some (.float (.ofBitVec (.ofInt 64 n)))
  | .Osingleconst n, [] => some (.single (.ofBitVec (.ofInt 32 n)))
  | .Ocast8signed, [v] => some (v.int₁ fun n => (n.truncate 8).signExtend 32)
  | .Ocast16signed, [v] => some (v.int₁ fun n => (n.truncate 16).signExtend 32)
  | .Oadd, [v₁, v₂] => some (v₁.int₂ (· + ·) v₂)
  | .Oaddimm n, [v] => some (v.int₁ (· + .ofInt 32 n))
  | .Oneg, [v] => some (v.int₁ (- ·))
  | .Osub, [v₁, v₂] => some (v₁.int₂ (· - ·) v₂)
  | .Omul, [v₁, v₂] => some (v₁.int₂ (· * ·) v₂)
  | .Omulhs, [v₁, v₂] => some (v₁.int₂ (mulh BitVec.toInt) v₂)
  | .Omulhu, [v₁, v₂] => some (v₁.int₂ (mulh (·.toNat)) v₂)
  | .Odiv, [v₁, v₂] => v₁.divs? .sdiv v₂
  | .Odivu, [v₁, v₂] => v₁.divu? .udiv v₂
  | .Omod, [v₁, v₂] => v₁.divs? .srem v₂
  | .Omodu, [v₁, v₂] => v₁.divu? .umod v₂
  | .Oand, [v₁, v₂] => some (v₁.int₂ (· &&& ·) v₂)
  | .Oandimm n, [v] => some (v.int₁ (· &&& .ofInt 32 n))
  | .Oor, [v₁, v₂] => some (v₁.int₂ (· ||| ·) v₂)
  | .Oorimm n, [v] => some (v.int₁ (· ||| .ofInt 32 n))
  | .Oxor, [v₁, v₂] => some (v₁.int₂ (· ^^^ ·) v₂)
  | .Oxorimm n, [v] => some (v.int₁ (· ^^^ .ofInt 32 n))
  | .Oshl, [v₁, v₂] => some (v₁.shift .shiftLeft v₂)
  | .Oshlimm n, [v] => some (v.shift .shiftLeft (.int (.ofInt 32 n)))
  | .Oshr, [v₁, v₂] => some (v₁.shift .sshiftRight v₂)
  | .Oshrimm n, [v] => some (v.shift .sshiftRight (.int (.ofInt 32 n)))
  | .Oshru, [v₁, v₂] => some (v₁.shift .ushiftRight v₂)
  | .Oshruimm n, [v] => some (v.shift .ushiftRight (.int (.ofInt 32 n)))
  | .Oshrximm n, [v] => v.shrx? (.int (.ofInt 32 n))
  | .Omakelong, [v₁, v₂] => some (v₁.longofwords v₂)
  | .Olowlong, [v] => some v.loword
  | .Ohighlong, [v] => some v.hiword
  | .Ocast32signed, [v] => some (v.longofint (.signExtend 64))
  | .Ocast32unsigned, [v] => some (v.longofint (.zeroExtend 64))
  | .Oaddl, [v₁, v₂] => some (v₁.addl v₂)
  | .Oaddlimm n, [v] => some (v.addl (.long (.ofInt 64 n)))
  | .Onegl, [v] => some (v.long₁ (- ·))
  | .Osubl, [v₁, v₂] => some (v₁.subl v₂)
  | .Omull, [v₁, v₂] => some (v₁.long₂ (· * ·) v₂)
  | .Omullhs, [v₁, v₂] => some (v₁.long₂ (mullh BitVec.toInt) v₂)
  | .Omullhu, [v₁, v₂] => some (v₁.long₂ (mullh (·.toNat)) v₂)
  | .Odivl, [v₁, v₂] => v₁.divls? .sdiv v₂
  | .Odivlu, [v₁, v₂] => v₁.divlu? .udiv v₂
  | .Omodl, [v₁, v₂] => v₁.divls? .srem v₂
  | .Omodlu, [v₁, v₂] => v₁.divlu? .umod v₂
  | .Oandl, [v₁, v₂] => some (v₁.long₂ (· &&& ·) v₂)
  | .Oandlimm n, [v] => some (v.long₁ (· &&& .ofInt 64 n))
  | .Oorl, [v₁, v₂] => some (v₁.long₂ (· ||| ·) v₂)
  | .Oorlimm n, [v] => some (v.long₁ (· ||| .ofInt 64 n))
  | .Oxorl, [v₁, v₂] => some (v₁.long₂ (· ^^^ ·) v₂)
  | .Oxorlimm n, [v] => some (v.long₁ (· ^^^ .ofInt 64 n))
  | .Oshll, [v₁, v₂] => some (v₁.shiftl .shiftLeft v₂)
  | .Oshllimm n, [v] => some (v.shiftl .shiftLeft (.int (.ofInt 32 n)))
  | .Oshrl, [v₁, v₂] => some (v₁.shiftl .sshiftRight v₂)
  | .Oshrlimm n, [v] => some (v.shiftl .sshiftRight (.int (.ofInt 32 n)))
  | .Oshrlu, [v₁, v₂] => some (v₁.shiftl .ushiftRight v₂)
  | .Oshrluimm n, [v] => some (v.shiftl .ushiftRight (.int (.ofInt 32 n)))
  | .Oshrxlimm n, [v] => v.shrxl? (.int (.ofInt 32 n))
  | .Onegf, [v] => some (v.float₁ .neg)
  | .Oabsf, [v] => some (v.float₁ .abs)
  | .Oaddf, [v₁, v₂] => some (v₁.float₂ .add v₂)
  | .Osubf, [v₁, v₂] => some (v₁.float₂ .sub v₂)
  | .Omulf, [v₁, v₂] => some (v₁.float₂ .mul v₂)
  | .Odivf, [v₁, v₂] => some (v₁.float₂ .div v₂)
  | .Onegfs, [v] => some (v.single₁ .neg)
  | .Oabsfs, [v] => some (v.single₁ .abs)
  | .Oaddfs, [v₁, v₂] => some (v₁.single₂ .add v₂)
  | .Osubfs, [v₁, v₂] => some (v₁.single₂ .sub v₂)
  | .Omulfs, [v₁, v₂] => some (v₁.single₂ .mul v₂)
  | .Odivfs, [v₁, v₂] => some (v₁.single₂ .div v₂)
  | .Osingleoffloat, [v] => some (match v with | .float a => ofSingle (Float.ofBits a).toFloat32 | _ => .undef)
  | .Ofloatofsingle, [v] => some (match v with | .single a => ofFloat (Float32.ofBits a).toFloat | _ => .undef)
  | .Ointoffloat, [v] => v.ofFloat? (toSigned? 32) .int
  | .Ointuoffloat, [v] => v.ofFloat? (toUnsigned? 32) .int
  | .Ofloatofint, [v] => v.ofInt? fun n => ofFloat (.ofInt n.toInt)
  | .Ofloatofintu, [v] => v.ofInt? fun n => ofFloat (.ofNat n.toNat)
  | .Ointofsingle, [v] => v.ofSingle? (toSigned? 32) .int
  | .Ointuofsingle, [v] => v.ofSingle? (toUnsigned? 32) .int
  | .Osingleofint, [v] => v.ofInt? fun n => ofSingle (Float.ofInt n.toInt).toFloat32
  | .Osingleofintu, [v] => v.ofInt? fun n => ofSingle (Float.ofNat n.toNat).toFloat32
  | .Olongoffloat, [v] => v.ofFloat? (toSigned? 64) .long
  | .Olonguoffloat, [v] => v.ofFloat? (toUnsigned? 64) .long
  | .Ofloatoflong, [v] => v.ofLong? fun n => ofFloat (Int64.ofBitVec n).toFloat
  | .Ofloatoflongu, [v] => v.ofLong? fun n => ofFloat (UInt64.ofBitVec n).toFloat
  | .Olongofsingle, [v] => v.ofSingle? (toSigned? 64) .long
  | .Olonguofsingle, [v] => v.ofSingle? (toUnsigned? 64) .long
  | .Osingleoflong, [v] => v.ofLong? fun n => ofSingle (Int64.ofBitVec n).toFloat32
  | .Osingleoflongu, [v] => v.ofLong? fun n => ofSingle (UInt64.ofBitVec n).toFloat32
  | _, _ => none

variable (ge : Symbols) (sp : Val) (valid : Block → Int → Bool)

/-- `eval_operation` -/
def evalOperation : Operation → List Val → Option Val
  | .Oaddrsymbol id ofs, [] => some (ge.address id ofs)
  | .Oaddrstack ofs, [] => some (sp.offsetPtr ofs)
  | .Ocmp c, vs => if vs.length = c.arity then some (ofOptBool (evalCondition valid c vs)) else none
  | .Osel c, v₁ :: v₂ :: vs =>
    if vs.length = c.arity then
      some (match evalCondition valid c vs with | some b => if b then v₁ else v₂ | none => .undef)
    else none
  | op, vs => op.eval vs

/-- `eval_addressing` -/
def evalAddressing : Addressing → List Val → Option Val
  | .Aindexed ofs, [v] => some (v.offsetPtr ofs)
  | .Aglobal id ofs, [] => some (ge.address id ofs)
  | .Ainstack ofs, [] => some (sp.offsetPtr ofs)
  | _, _ => none

end Eval

/-! ### Functional units -/

/-- The condition as a functional unit: it treats every pointer as valid and picks `false` for an undefined result. -/
def Condition.unit (c : Condition) (vs : List Val) : Bool := (evalCondition (fun _ _ => true) c vs).getD false

/-- The operation as a functional unit, which does not see the stack pointer, the symbols or the memory. -/
def Operation.unit (op : Operation) (vs : List Val) : Val :=
  (evalOperation default .undef (fun _ _ => true) op vs).getD .undef

theorem evalCondition_valid {valid c vs b} (h : evalCondition valid c vs = some b) :
    evalCondition (fun _ _ => true) c vs = some b := by
  unfold evalCondition at h
  split at h <;> grind [evalCondition, Val.cmplu?_valid]

theorem Condition.unit_eq {valid c vs b} (h : evalCondition valid c vs = some b) : Condition.unit c vs = b := by
  simp [Condition.unit, evalCondition_valid h]

theorem Operation.unit_eq {ge sp valid op vs v} (h : evalOperation ge sp valid op vs = some v) (hv : vs ≠ []) :
    v.Lessdef (Operation.unit op vs) := by
  unfold evalOperation at h
  split at h <;> simp_all only [Operation.unit, evalOperation, ne_eq, not_true]
  next c => cases hc : evalCondition valid c vs <;> grind [evalCondition_valid, Val.ofOptBool]
  next c _ _ vs => cases hc : evalCondition valid c vs <;> grind [evalCondition_valid]
  · simp

end Graphiti.CFG
