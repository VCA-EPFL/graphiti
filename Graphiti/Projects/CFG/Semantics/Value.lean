/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.RTL

/-!
# Values

Run-time values and their arithmetic, following `common/Values.v` of CompCert for a 64-bit target
(`Archi.ptr64 = true`).  A partial operation, such as a division, returns `none` where CompCert gets stuck.

Floats are stored as their bits, so that equality of values is decidable.
-/

@[expose] public section

namespace Graphiti.CFG

abbrev Block := Nat

inductive Val where
| undef
| int (n : BitVec 32)
| long (n : BitVec 64)
| float (bits : UInt64)
| single (bits : UInt32)
| ptr (b : Block) (ofs : BitVec 64)
deriving Repr, DecidableEq, Inhabited

namespace Comparison

def eval {α} [DecidableEq α] (lt : α → α → Bool) (c : Comparison) (a b : α) : Bool :=
  match c with
  | .Ceq => a = b
  | .Cne => a ≠ b
  | .Clt => lt a b
  | .Cle => !lt b a
  | .Cgt => lt b a
  | .Cge => !lt a b

def evalFloat (c : Comparison) (a b : Float) : Bool :=
  match c with
  | .Ceq => a == b
  | .Cne => a != b
  | .Clt => a < b
  | .Cle => a ≤ b
  | .Cgt => a > b
  | .Cge => a ≥ b

/-- Pointers into different blocks can only be compared for equality. -/
def evalDifferentBlocks : Comparison → Option Bool
  | .Ceq => some false
  | .Cne => some true
  | _ => none

end Comparison

namespace Val

/-- `Val.lessdef`: an undefined value may be refined to any value. -/
def Lessdef (v w : Val) : Prop := v = .undef ∨ v = w

@[simp, grind .] theorem Lessdef.refl (v : Val) : v.Lessdef v := .inr rfl

@[simp, grind .] theorem Lessdef.undef (v : Val) : Val.undef.Lessdef v := .inl rfl

def ofBool (b : Bool) : Val := .int (if b then 1 else 0)

/-- `Val.of_optbool` -/
def ofOptBool : Option Bool → Val
  | some b => ofBool b
  | none => .undef

/-! ### Lifting functions on machine integers and floats to values -/

def int₁ (f : BitVec 32 → BitVec 32) : Val → Val
  | .int n => .int (f n)
  | _ => .undef

def int₂ (f : BitVec 32 → BitVec 32 → BitVec 32) : Val → Val → Val
  | .int n, .int m => .int (f n m)
  | _, _ => .undef

def long₁ (f : BitVec 64 → BitVec 64) : Val → Val
  | .long n => .long (f n)
  | _ => .undef

def long₂ (f : BitVec 64 → BitVec 64 → BitVec 64) : Val → Val → Val
  | .long n, .long m => .long (f n m)
  | _, _ => .undef

def ofFloat (f : Float) : Val := .float f.toBits
def ofSingle (f : Float32) : Val := .single f.toBits

def float₁ (f : Float → Float) : Val → Val
  | .float a => ofFloat (f (.ofBits a))
  | _ => .undef

def float₂ (f : Float → Float → Float) : Val → Val → Val
  | .float a, .float b => ofFloat (f (.ofBits a) (.ofBits b))
  | _, _ => .undef

def single₁ (f : Float32 → Float32) : Val → Val
  | .single a => ofSingle (f (.ofBits a))
  | _ => .undef

def single₂ (f : Float32 → Float32 → Float32) : Val → Val → Val
  | .single a, .single b => ofSingle (f (.ofBits a) (.ofBits b))
  | _, _ => .undef

/-! ### 32-bit integers -/

/-- Shifts are undefined if the shift amount is not smaller than the width. -/
def shift (f : BitVec 32 → Nat → BitVec 32) : Val → Val → Val
  | .int n, .int m => if m.toNat < 32 then .int (f n m.toNat) else .undef
  | _, _ => .undef

/-- Signed division and modulus are undefined for a zero divisor and for `INT_MIN / -1`. -/
def divs? (f : BitVec 32 → BitVec 32 → BitVec 32) : Val → Val → Option Val
  | .int n, .int m => if m = 0 ∨ (n = BitVec.intMin 32 ∧ m = -1) then none else some (.int (f n m))
  | _, _ => none

def divu? (f : BitVec 32 → BitVec 32 → BitVec 32) : Val → Val → Option Val
  | .int n, .int m => if m = 0 then none else some (.int (f n m))
  | _, _ => none

/-- Division by a power of two that rounds towards zero. -/
def shrx? : Val → Val → Option Val
  | .int n, .int m => if m.toNat < 31 then some (.int (n.sdiv (1 <<< m.toNat))) else none
  | _, _ => none

/-- The high half of a product. -/
def mulh (toInt : BitVec 32 → Int) (n m : BitVec 32) : BitVec 32 := .ofInt 32 (toInt n * toInt m / 2 ^ 32)

/-! ### 64-bit integers and pointers -/

def shiftl (f : BitVec 64 → Nat → BitVec 64) : Val → Val → Val
  | .long n, .int m => if m.toNat < 64 then .long (f n m.toNat) else .undef
  | _, _ => .undef

def divls? (f : BitVec 64 → BitVec 64 → BitVec 64) : Val → Val → Option Val
  | .long n, .long m => if m = 0 ∨ (n = BitVec.intMin 64 ∧ m = -1) then none else some (.long (f n m))
  | _, _ => none

def divlu? (f : BitVec 64 → BitVec 64 → BitVec 64) : Val → Val → Option Val
  | .long n, .long m => if m = 0 then none else some (.long (f n m))
  | _, _ => none

def shrxl? : Val → Val → Option Val
  | .long n, .int m => if m.toNat < 63 then some (.long (n.sdiv (1 <<< m.toNat))) else none
  | _, _ => none

def mullh (toInt : BitVec 64 → Int) (n m : BitVec 64) : BitVec 64 := .ofInt 64 (toInt n * toInt m / 2 ^ 64)

def addl : Val → Val → Val
  | .long n, .long m => .long (n + m)
  | .ptr b ofs, .long n
  | .long n, .ptr b ofs => .ptr b (ofs + n)
  | _, _ => .undef

def subl : Val → Val → Val
  | .long n, .long m => .long (n - m)
  | .ptr b ofs, .long n => .ptr b (ofs - n)
  | .ptr b ofs, .ptr b' ofs' => if b = b' then .long (ofs - ofs') else .undef
  | _, _ => .undef

def offsetPtr (v : Val) (ofs : Ptrofs) : Val :=
  match v with
  | .ptr b o => .ptr b (o + .ofInt 64 ofs)
  | _ => .undef

def longofwords : Val → Val → Val
  | .int hi, .int lo => .long (hi ++ lo)
  | _, _ => .undef

def loword : Val → Val
  | .long n => .int (n.truncate 32)
  | _ => .undef

def hiword : Val → Val
  | .long n => .int ((n >>> 32).truncate 32)
  | _ => .undef

def longofint (f : BitVec 32 → BitVec 64) : Val → Val
  | .int n => .long (f n)
  | _ => .undef

/-! ### Conversions between integers and floats -/

/-- `f` rounded towards zero, if the result lies in `[lo, hi)`. -/
def trunc? (lo hi : Float) (f : Float) : Option Float :=
  let t := if f < 0 then f.ceil else f.floor
  if lo ≤ t ∧ t < hi then some t else none

/-- Conversion to an integer of width `w`, which is undefined if the integer part of `f` does not fit. -/
def toSigned? (w : Nat) (f : Float) : Option (BitVec w) :=
  (trunc? (-(2 ^ (w - 1) : Nat).toFloat) (2 ^ (w - 1) : Nat).toFloat f).map (.ofInt w ·.toInt64.toInt)

def toUnsigned? (w : Nat) (f : Float) : Option (BitVec w) :=
  (trunc? 0 (2 ^ w : Nat).toFloat f).map (.ofNat w ·.toUInt64.toNat)

def ofFloat? {α} (f : Float → Option α) (mk : α → Val) : Val → Option Val
  | .float a => (f (.ofBits a)).map mk
  | _ => none

def ofSingle? {α} (f : Float → Option α) (mk : α → Val) : Val → Option Val
  | .single a => (f (Float32.ofBits a).toFloat).map mk
  | _ => none

def ofInt? (f : BitVec 32 → Val) : Val → Option Val
  | .int n => some (f n)
  | _ => none

def ofLong? (f : BitVec 64 → Val) : Val → Option Val
  | .long n => some (f n)
  | _ => none

/-! ### Comparisons

`valid b ofs` states that the pointer `(b, ofs)` is valid in the current memory.  Comparing an invalid pointer is
undefined.
-/

def cmp? (c : Comparison) : Val → Val → Option Bool
  | .int n, .int m => some (c.eval BitVec.slt n m)
  | _, _ => none

def cmpu? (c : Comparison) : Val → Val → Option Bool
  | .int n, .int m => some (c.eval BitVec.ult n m)
  | _, _ => none

def cmpl? (c : Comparison) : Val → Val → Option Bool
  | .long n, .long m => some (c.eval BitVec.slt n m)
  | _, _ => none

def cmplu? (valid : Block → Int → Bool) (c : Comparison) (v₁ v₂ : Val) : Option Bool :=
  let weakValid b (ofs : BitVec 64) := valid b ofs.toNat || valid b (ofs.toNat - 1)
  match v₁, v₂ with
  | .long n, .long m => some (c.eval BitVec.ult n m)
  | .long n, .ptr b ofs
  | .ptr b ofs, .long n => if n = 0 ∧ weakValid b ofs then c.evalDifferentBlocks else none
  | .ptr b₁ ofs₁, .ptr b₂ ofs₂ =>
    if b₁ = b₂ then
      if weakValid b₁ ofs₁ ∧ weakValid b₂ ofs₂ then some (c.eval BitVec.ult ofs₁ ofs₂) else none
    else if valid b₁ ofs₁.toNat ∧ valid b₂ ofs₂.toNat then c.evalDifferentBlocks else none
  | _, _ => none

def cmpf? (c : Comparison) : Val → Val → Option Bool
  | .float a, .float b => some (c.evalFloat (.ofBits a) (.ofBits b))
  | _, _ => none

def cmpfs? (c : Comparison) : Val → Val → Option Bool
  | .single a, .single b => some (c.evalFloat (Float32.ofBits a).toFloat (Float32.ofBits b).toFloat)
  | _, _ => none

/-- Comparing under a weaker validity check gives the same result, if the result was defined. -/
theorem cmplu?_valid {valid c v₁ v₂ b} (h : cmplu? valid c v₁ v₂ = some b) :
    cmplu? (fun _ _ => true) c v₁ v₂ = some b := by
  cases v₁ <;> cases v₂ <;> grind [cmplu?]

end Val

end Graphiti.CFG
