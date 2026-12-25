/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Schedule

/-!
# Gates on wide buses

`gates` turns the equations of a netlist into equations between `BitVec`s, and keeps the
buses folded: a bus of 32 nets stays `bus 32 lo`.  It is meant for netlists that compute, such
as an ALU.  Write these without `yosys_eval%`, which would list the nets.

RTLIL extends the inputs of a gate to a common width.  The lemmas here say what is left when
the widths are already equal.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

section

variable {w k : Nat} {s : Bool} {a b : BitVec w} {c : BitVec k}

theorem setWidth_max : a.setWidth (max w w) = a.cast (by simp) := by
  apply BitVec.eq_of_toNat_eq
  simp

theorem signExtend_max : a.signExtend (max w w) = a.cast (by simp) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, BitVec.getLsbD_cast]
  grind

/-- A cast changes nothing that a gate computes. -/
theorem cast_gates {w' : Nat} (h : w = w') (n : Nat) :
    (a.cast h == b.cast h) = (a == b) ∧ (a.cast h).toInt = a.toInt ∧
    ∀ i, ((a.cast h).sshiftRight n).getLsbD i = (a.sshiftRight n).getLsbD i := by
  subst h
  simp

theorem gate_eq : evalEq s s 1 a b = .ofBool (a == b) := by
  cases s <;> simp [setWidth_max, signExtend_max, cast_gates (n := 0)]

theorem gate_lt : evalLt false false 1 a b = .ofBool (a.ult b) := by
  simp [setWidth_max, BitVec.ult]

theorem gate_slt : evalLt true true 1 a b = .ofBool (a.slt b) := by
  simp [signExtend_max, BitVec.slt, cast_gates (b := b) (n := 0)]

theorem gate_shl : evalShl false w a c = a <<< c.toNat := by simp

theorem gate_shr : evalShr false w a c = a >>> c.toNat := by
  apply BitVec.eq_of_toNat_eq
  simp [setWidth_max, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) a.isLt)]

theorem gate_sshr : evalSshr true w a c = a.sshiftRight c.toNat := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [evalSshr, rtlilExt, signExtend_max, if_true, BitVec.getLsbD_setWidth, hi, decide_true,
    Bool.true_and, (cast_gates (b := a) _ _).2.2]

theorem gate_mux {x : BitVec 1} : evalMux a b x = if x = 1#1 then b else a := by simp

end

/-! ## Parts of a bus -/

section

variable {env : NetEnv} {t w lo : Nat}

theorem bus_length : (bus w lo).length = w := by simp [bus]

/-- `n` nets of a bus. -/
theorem bus_part {n : Nat} (k : Nat) (h : k + n ≤ w) :
    evalBitsW env t n (bus n (lo + k)) = (evalBitsW env t w (bus w lo)).extractLsb' k n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, bus_length]
  have : k + i < w := by omega
  simp [bus, hi, this, Nat.add_assoc]

/-- One net of a bus. -/
theorem bus_bit (k : Nat) (h : k < w) : evalBitsW env t 1 [.net (lo + k)] =
    .ofBool ((evalBitsW env t w (bus w lo)).getLsbD k) := by
  rw [evalBitsW_singleton, evalBitsW_getLsbD]
  simp [bus, h]

/-- Buses one after the other, the lowest bits first. -/
theorem append_eq {m n : Nat} {l l' : List Bit} (h : l.length = n) :
    evalBitsW env t (m + n) (l ++ l') = evalBitsW env t m l' ++ evalBitsW env t n l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_append, evalBitsW_getLsbD, List.length_append, List.getElem_append]
  grind

/-- More copies of the top bit. -/
theorem sign_eq {k n : Nat} {l : List Bit} {b : Bit} (h : l.length = k + 1) (hb : l[k] = b)
    (hw : w ≤ k + 1 + n) : evalBitsW env t w (l ++ List.replicate n b) =
      (evalBitsW env t (k + 1) l).signExtend w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_signExtend, evalBitsW_getLsbD, List.length_append,
    List.length_replicate, List.getElem_append, BitVec.msb_eq_getLsbD_last]
  grind

/-- The bits of a constant. -/
def constBits (w n : Nat) : List Bit :=
  (List.range w).map fun k => if n.testBit k then .one else .zero

theorem constBits_eq {n : Nat} : evalBitsW env t w (constBits w n) = BitVec.ofNat w n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [evalBitsW_getLsbD, BitVec.getLsbD_ofNat]
  cases h : n.testBit i <;> simp [constBits, hi, h]

/-- One bit, extended with zeros. -/
theorem bit_zext {b : Bit} {n : Nat} : evalBitsW env t (n + 1) (b :: List.replicate n .zero) =
    (evalBitsW env t 1 [b]).setWidth (n + 1) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_setWidth, evalBitsW_getLsbD]
  cases i <;> simp [List.getElem?_replicate] <;> grind [evalBit]

end

/-! ## Short names for gates

Each is named after the first net that it drives. -/

namespace Gate

def all (l : List Nat) (z : Nat) : Cell :=
  ⟨s!"and{z}", .unary .reduceAnd false l.length 1 (l.map .net) [.net z]⟩
def any (l : List Nat) (z : Nat) : Cell :=
  ⟨s!"or{z}", .unary .reduceOr false l.length 1 (l.map .net) [.net z]⟩
def not (a z : Nat) : Cell := ⟨s!"not{z}", .unary .not false 1 1 [.net a] [.net z]⟩
/-- `z := if s then b else a`. -/
def mux (w : Nat) (a b : List Bit) (s z : Nat) : Cell := ⟨s!"mux{z}", .mux w a b [.net s] (bus w z)⟩
def eq (w : Nat) (a b : List Bit) (z : Nat) : Cell :=
  ⟨s!"eq{z}", .binary .eq false false w w 1 a b [.net z]⟩
def xor (w : Nat) (a b : List Bit) (z : Nat) : Cell :=
  ⟨s!"xor{z}", .binary .xor false false w w w a b (bus w z)⟩
def add (w : Nat) (a b : List Bit) (z : Nat) : Cell :=
  ⟨s!"add{z}", .binary .add false false w w w a b (bus w z)⟩
/-- A register.  Net 2 is the clock. -/
def reg (w : Nat) (d : List Bit) (q : Nat) : Cell := ⟨s!"reg{q}", .dff w true [.net 2] d (bus w q)⟩
/-- A register that loads when `en` is 1. -/
def load (w : Nat) (d : List Bit) (en q : Nat) : Cell :=
  ⟨s!"reg{q}", .dffe w true true [.net 2] d [.net en] (bus w q)⟩

end Gate

/-- One net is a bus of one. -/
theorem bus_one {n : Nat} : bus 1 n = [.net n] := rfl

theorem load_eq {w : Nat} {q d : BitVec w} {en : BitVec 1} :
    (dffeSpec w).next q (d, en) = if en = 1#1 then d else q := by
  simp [dffeSpec]

theorem zero_bit {env : NetEnv} {t : Nat} : evalBitsW env t 1 [.zero] = 0#1 := by
  simp [evalBitsW_singleton, evalBit]

theorem one_bit {env : NetEnv} {t : Nat} : evalBitsW env t 1 [.one] = 1#1 := by
  simp [evalBitsW_singleton, evalBit]

/-- The equations of a netlist, on whole buses. -/
macro "gates" "[" ms:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [YosysModule.valid, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, forall_const, and_true, cellValid, evalUnaryOp, evalBinaryOp, gate_eq, gate_lt,
    gate_slt, gate_shl, gate_shr, gate_sshr, gate_mux, evalNot, evalAnd, evalOr, evalXor, evalAdd,
    evalSub, rtlilExt_same, $ms,*] $[$loc]?)

/-- The same for a list of `Gate`s. -/
macro "gates!" "[" ms:Lean.Parser.Tactic.simpLemma,* "]" loc:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| gates [Gate.all, Gate.any, Gate.not, Gate.mux, Gate.eq, Gate.xor, Gate.add, Gate.reg,
    Gate.load, bus_one, List.map_cons, List.map_nil, List.length_cons, List.length_nil, Nat.reduceAdd,
    all_cons, any_cons, all_nil, any_nil, constBits_eq, load_eq, zero_bit, one_bit, bit_and_one, BitVec.or_zero, $ms,*] $[$loc]?)

end Graphiti.AtomicActions.Lowering
