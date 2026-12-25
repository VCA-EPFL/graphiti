/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Act
import Graphiti.Projects.AtomicActions.Lowering.Gates
import Graphiti.Projects.AtomicActions.Lowering.Ram

/-!
# The ALU

Gates only.  `f3` is the field `funct3` of the instruction, and `alt` chooses subtraction and
the arithmetic shift.  `y` is the result, `taken` says if a branch with this `funct3` is taken.

One adder computes sums, differences and comparisons.  One shifter, to the right, computes the
three shifts: a shift to the left reverses the bits before and after.
-/

namespace Graphiti.AtomicActions.Rv32

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- The operation of an arithmetic instruction. -/
def aluOp (f3 : BitVec 3) (alt : BitVec 1) : AluOp :=
  if f3 = 0#3 then if alt = 1#1 then .sub else .add
  else if f3 = 1#3 then .sll else if f3 = 2#3 then .slt else if f3 = 3#3 then .sltu
  else if f3 = 4#3 then .xor else if f3 = 5#3 then if alt = 1#1 then .sra else .srl
  else if f3 = 6#3 then .or else .and

def branchOp (f3 : BitVec 3) : BranchOp :=
  if f3 = 0#3 then .beq else if f3 = 1#3 then .bne else if f3 = 4#3 then .blt
  else if f3 = 5#3 then .bge else if f3 = 6#3 then .bltu else .bgeu

namespace Alu

/-! ## The arithmetic of the adder and of the shifter -/

section

variable {x y : BitVec 32} {h k l : BitVec 1} {n : Nat}

/-- An operand of the adder: `l` below makes the carry, `h` above is the sign. -/
def wrap (h : BitVec 1) (x : BitVec 32) (l : BitVec 1) : BitVec 34 := h ++ (x ++ l)

theorem toNat_wrap : (wrap h x l).toNat = 2 ^ 33 * h.toNat + 2 * x.toNat + l.toNat := by
  have hl : l.toNat < 2 ^ 1 := l.isLt
  have hx : (x ++ l).toNat < 2 ^ 33 := (x ++ l).isLt
  rw [wrap, BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt hx, BitVec.toNat_append,
    ← Nat.shiftLeft_add_eq_or_of_lt hl]
  simp only [Nat.shiftLeft_eq]
  omega

theorem sum_add : (wrap h x 1#1 + wrap k y 0#1).extractLsb' 1 32 = x + y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, toNat_wrap, Nat.shiftRight_eq_div_pow]
  simp
  omega

/-- The lowest bits carry the 1 of `x - y = x + ~y + 1`. -/
theorem sum_sub : (wrap h x 1#1 + wrap k (~~~y) 1#1).extractLsb' 1 32 = x - y := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_add, toNat_wrap, Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub, BitVec.toNat_not]
  simp
  omega

/-- The top bit is the sign of the difference of the two numbers, both with one more bit. -/
theorem less_unsigned : (wrap 0#1 x 1#1 + wrap 1#1 (~~~y) 1#1)[33] = x.ult y := by
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    BitVec.ult, BitVec.toNat_add, toNat_wrap, BitVec.toNat_not]
  simp
  omega

theorem less_signed : (wrap (.ofBool x[31]) x 1#1 +
    wrap (.ofBool !y[31]) (~~~y) 1#1)[33] = x.slt y := by
  simp only [← BitVec.getLsbD_eq_getElem, BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq,
    BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_add, toNat_wrap, BitVec.toNat_not,
    BitVec.toNat_ofBool]
  by_cases hx : x.toNat / 2 ^ 31 % 2 = 1 <;> by_cases hy : y.toNat / 2 ^ 31 % 2 = 1 <;>
    simp only [hx, hy, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.toNat_true,
      Bool.toNat_false] <;>
    simp <;> omega

theorem shift_zero : ((0#1 ++ x).sshiftRight n).extractLsb' 0 32 = x >>> n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_sshiftRight]
  grind

theorem shift_sign : ((BitVec.ofBool x[31] ++ x).sshiftRight n).extractLsb' 0 32 =
    x.sshiftRight n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_sshiftRight, BitVec.msb_eq_getLsbD_last, ← BitVec.getLsbD_eq_getElem]
  grind

theorem shift_left : (x.reverse >>> n).reverse = x <<< n := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_reverse, BitVec.getMsbD]
  grind

theorem not_eq : y ^^^ 4294967295#32 = ~~~y := BitVec.xor_allOnes

theorem word_eq {b : Bool} : (BitVec.ofBool b).setWidth 32 = if b then 1#32 else 0#32 := by
  cases b <;> rfl

theorem fill_eq {b : Bool} : (BitVec.ofBool b ++ h ++ k == 7#3) = (b && h == 1#1 && k == 1#1) := by
  revert b h k
  decide

end

/-! ## The functions that the gates compute

`f` is `funct3`, and `s` says that a shift copies the sign.  `m` and `u` are for the adder:
subtract, and compare as unsigned numbers. -/

/-- `x + y` or `x - y`, in the bits 1 to 32. -/
def sum (m u : BitVec 1) (x y : BitVec 32) : BitVec 34 :=
  let y := if m = 1#1 then ~~~y else y
  wrap (if u = 1#1 then 0#1 else .ofBool x[31]) x 1#1 + wrap (if u = 1#1 then 1#1 else .ofBool y[31]) y m

def value (f : BitVec 3) (s m u : BitVec 1) (x y : BitVec 32) : BitVec 32 :=
  let top := s &&& (.ofBool (f.getLsbD 2) &&& .ofBool x[31])
  let z := ((top ++ if f.getLsbD 2 then x else x.reverse).sshiftRight
    (y.extractLsb' 0 5).toNat).extractLsb' 0 32
  if f.getLsbD 2 then
    if f.getLsbD 1 then if f.getLsbD 0 then x &&& y else x ||| y
    else if f.getLsbD 0 then z else x ^^^ y
  else if f.getLsbD 1 then (BitVec.ofBool (sum m u x y)[33]).setWidth 32
  else if f.getLsbD 0 then z.reverse else (sum m u x y).extractLsb' 1 32

def taken (f : BitVec 3) (m u : BitVec 1) (x y : BitVec 32) : Bool :=
  (if f.getLsbD 2 then (sum m u x y)[33] else x == y) ^^ f.getLsbD 0

/-- The `u` of each `funct3`. -/
def unsigned (f : BitVec 3) : BitVec 1 := .ofBool (if f.getLsbD 2 then f.getLsbD 1 else f.getLsbD 0)

theorem f3_cases (f : BitVec 3) : f = 0#3 ∨ f = 1#3 ∨ f = 2#3 ∨ f = 3#3 ∨ f = 4#3 ∨ f = 5#3 ∨
    f = 6#3 ∨ f = 7#3 := by
  revert f; decide

section

variable {f : BitVec 3} {s m : BitVec 1} {x y : BitVec 32}

theorem sum_eq : (sum 0#1 0#1 x y).extractLsb' 1 32 = x + y := by simp [sum, sum_add]

theorem value_eq (h : f = 0#3 → m = s) (h' : f = 2#3 ∨ f = 3#3 → m = 1#1) :
    value f s m (unsigned f) x y = execAluOp (aluOp f s) x y := by
  rcases f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases s with rfl | rfl <;>
    simp_all [value, sum, unsigned, aluOp, execAluOp, word_eq, sum_add, sum_sub, less_signed,
      less_unsigned, shift_zero, shift_sign, shift_left]

theorem taken_eq (h : f ≠ 2#3) (h' : f ≠ 3#3) (hm : f.getLsbD 2 = true → m = 1#1) :
    taken f m (unsigned f) x y = execBranch (branchOp f) x y := by
  rcases f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp_all [taken, sum, unsigned, branchOp, execBranch, bne, less_signed, less_unsigned]

end

/-! ## The gates -/

/-- The operands are `bus 32 a` and `bus 32 b`, `value` is `bus 32 n`, `taken` is net `n + 32`,
and the sum is `bus 32 (n + 201)`. -/
def core (f3 : Nat) (alt minus uns : Bit) (a b n : Nat) : List Cell := [
  -- `a + b`, or `a + ~b + 1`: the lowest bit makes the carry, the top bit is `less`
  ⟨"alu.b", .binary .xor false false 32 32 32 (bus 32 b) (List.replicate 32 minus)
    (bus 32 (n + 100))⟩,
  ⟨"alu.a_top", .mux 1 [.net (a + 31)] [.zero] [uns] [.net (n + 35)]⟩,
  ⟨"alu.b_top", .mux 1 [.net (n + 131)] [.one] [uns] [.net (n + 36)]⟩,
  ⟨"alu.sum", .binary .add false false 34 34 34 ([.one] ++ (bus 32 a ++ [.net (n + 35)]))
    ([minus] ++ (bus 32 (n + 100) ++ [.net (n + 36)])) (bus 34 (n + 200))⟩,
  -- a shift to the right, of the reversed bits for `sll`
  ⟨"alu.turn", .mux 32 (bus 32 a).reverse (bus 32 a) [.net (f3 + 2)] (bus 32 (n + 300))⟩,
  ⟨"alu.fill", .unary .reduceAnd false 3 1 [alt, .net (f3 + 2), .net (a + 31)] [.net (n + 37)]⟩,
  ⟨"alu.shift", .binary .sshr true false 33 5 33 (bus 32 (n + 300) ++ [.net (n + 37)]) (bus 5 b)
    (bus 33 (n + 400))⟩,
  ⟨"alu.xor", .binary .xor false false 32 32 32 (bus 32 a) (bus 32 b) (bus 32 (n + 500))⟩,
  ⟨"alu.or", .binary .or false false 32 32 32 (bus 32 a) (bus 32 b) (bus 32 (n + 600))⟩,
  ⟨"alu.and", .binary .and false false 32 32 32 (bus 32 a) (bus 32 b) (bus 32 (n + 700))⟩,
  -- choose by the bits of `f3`
  ⟨"alu.y01", .mux 32 (bus 32 (n + 201)) (bus 32 (n + 400)).reverse [.net f3] (bus 32 (n + 800))⟩,
  ⟨"alu.y45", .mux 32 (bus 32 (n + 500)) (bus 32 (n + 400)) [.net f3] (bus 32 (n + 900))⟩,
  ⟨"alu.y67", .mux 32 (bus 32 (n + 600)) (bus 32 (n + 700)) [.net f3] (bus 32 (n + 1000))⟩,
  ⟨"alu.y03", .mux 32 (bus 32 (n + 800)) (.net (n + 233) :: List.replicate 31 .zero)
    [.net (f3 + 1)] (bus 32 (n + 1100))⟩,
  ⟨"alu.y47", .mux 32 (bus 32 (n + 900)) (bus 32 (n + 1000)) [.net (f3 + 1)] (bus 32 (n + 1200))⟩,
  ⟨"alu.y", .mux 32 (bus 32 (n + 1100)) (bus 32 (n + 1200)) [.net (f3 + 2)] (bus 32 n)⟩,
  ⟨"alu.eq", .binary .eq false false 32 32 1 (bus 32 a) (bus 32 b) [.net (n + 38)]⟩,
  ⟨"alu.test", .mux 1 [.net (n + 38)] [.net (n + 233)] [.net (f3 + 2)] [.net (n + 39)]⟩,
  ⟨"alu.taken", .binary .xor false false 1 1 1 [.net (n + 39)] [.net f3] [.net (n + 32)]⟩]

/-- The gates, with `minus` and `unsigned` from `funct3`. -/
def cells (f3 : Nat) (alt : Bit) (a b n : Nat) : List Cell :=
  ⟨"alu.minus", .unary .reduceOr false 4 1 (bus 3 f3 ++ [alt]) [.net (n + 33)]⟩ ::
  ⟨"alu.unsigned", .mux 1 [.net f3] [.net (f3 + 1)] [.net (f3 + 2)] [.net (n + 34)]⟩ ::
  core f3 alt (.net (n + 33)) (.net (n + 34)) a b n

theorem flip (b : Bool) : BitVec.ofBool b ^^^ 1#1 = .ofBool !b := by cases b <;> rfl

variable {env : NetEnv} {f3 n a b : Nat} {alt : Bit}

theorem one_eq {t : Nat} : evalBitsW env t 1 [.one] = 1#1 := rfl

theorem zero_eq {t : Nat} : evalBitsW env t 1 [.zero] = 0#1 := rfl

theorem reverse_eq {t : Nat} :
    evalBitsW env t 32 (bus 32 a).reverse = (evalBitsW env t 32 (bus 32 a)).reverse := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_reverse, BitVec.getMsbD, evalBitsW_getLsbD, bus]
  grind

/-- A bus with one more net at each end. -/
theorem wrap_eq {t : Nat} {l h : Bit} : evalBitsW env t 34 (l :: (bus 32 a ++ [h])) =
    wrap (evalBitsW env t 1 [h]) (evalBitsW env t 32 (bus 32 a)) (evalBitsW env t 1 [l]) := by
  rw [wrap, ← List.singleton_append, append_eq (m := 33) (n := 1) rfl, append_eq (m := 1) (n := 32) bus_length]
  apply BitVec.eq_of_getLsbD_eq
  grind

theorem core_eq {minus uns : Bit} (h : ∀ c ∈ core f3 alt minus uns a b n, cellValid env c) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    let f := net 3 (bus 3 f3)
    let x := net 32 (bus 32 a)
    let y := net 32 (bus 32 b)
    net 32 (bus 32 n) = value f (net 1 [alt]) (net 1 [minus]) (net 1 [uns]) x y ∧
    net 1 [.net (n + 32)] = .ofBool (taken f (net 1 [minus]) (net 1 [uns]) x y) ∧
    net 32 (bus 32 (n + 201)) = (sum (net 1 [minus]) (net 1 [uns]) x y).extractLsb' 1 32 := by
  gates [core] at h
  have b0 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 0 (by omega)
  have b1 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 1 (by omega)
  have b2 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 2 (by omega)
  have a31 := bus_bit (env := env) (t := t) (w := 32) (lo := a) 31 (by omega)
  have b31 := bus_bit (env := env) (t := t) (w := 32) (lo := n + 100) 31 (by omega)
  have sum := bus_part (env := env) (t := t) (w := 34) (lo := n + 200) (n := 32) 1 (by omega)
  have less := bus_bit (env := env) (t := t) (w := 34) (lo := n + 200) 33 (by omega)
  have moved := bus_part (env := env) (t := t) (w := 33) (lo := n + 400) (n := 32) 0 (by omega)
  have sh := bus_part (env := env) (t := t) (w := 32) (lo := b) (n := 5) 0 (by omega)
  have fill := append_eq (env := env) (t := t) (m := 1) (l' := [.net (n + 37)])
    (bus_length (w := 32) (lo := n + 300))
  have ands := append_eq (env := env) (t := t) (m := 2) (l := [alt])
    (l' := [.net (f3 + 2), .net (a + 31)]) (n := 1) rfl
  have ands' := append_eq (env := env) (t := t) (m := 1) (l := [.net (f3 + 2)])
    (l' := [.net (a + 31)]) (n := 1) rfl
  simp only [Nat.add_zero, Nat.add_assoc, Nat.reduceAdd, List.cons_append, List.nil_append] at *
  simp only [h, b0, b1, b2, a31, b31, sum, less, moved, sh, fill, ands, ands', wrap_eq,
    reverse_eq, bit_zext, eval_replicate]
  clear h b0 b1 b2 a31 b31 sum less moved sh fill ands ands'
  generalize evalBitsW env t 3 (bus 3 f3) = f
  generalize evalBitsW env t 1 [alt] = s
  generalize evalBitsW env t 1 [minus] = m
  generalize evalBitsW env t 1 [uns] = u
  generalize evalBitsW env t 32 (bus 32 a) = x
  generalize evalBitsW env t 32 (bus 32 b) = y
  rcases f3_cases f with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bit_cases m with rfl | rfl <;> rcases bit_cases u with rfl | rfl <;>
    rcases bit_cases s with rfl | rfl <;>
    simp [value, taken, Alu.sum, flip, not_eq, fill_eq, one_eq, zero_eq]

theorem cells_eq (h : ∀ c ∈ cells f3 alt a b n, cellValid env c) (t : Nat) :
    let net := fun w l => evalBitsW env t w l
    let x := net 32 (bus 32 a)
    let y := net 32 (bus 32 b)
    net 32 (bus 32 n) = execAluOp (aluOp (net 3 (bus 3 f3)) (net 1 [alt])) x y ∧
    (net 3 (bus 3 f3) ≠ 2#3 → net 3 (bus 3 f3) ≠ 3#3 → net 1 [.net (n + 32)] =
      .ofBool (execBranch (branchOp (net 3 (bus 3 f3))) x y)) := by
  simp only [cells, List.forall_mem_cons] at h
  obtain ⟨hm, hu, h⟩ := h
  obtain ⟨h₁, h₂, -⟩ := core_eq h t
  gates [append_eq (env := env) (m := 1) (l' := [alt]) (bus_length (w := 3) (lo := f3))] at hm hu
  have b0 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 0 (by omega)
  have b1 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 1 (by omega)
  have b2 := bus_bit (env := env) (t := t) (w := 3) (lo := f3) 2 (by omega)
  simp only [Nat.add_zero] at b0
  replace hu : evalBitsW env t 1 [.net (n + 34)] = unsigned (evalBitsW env t 3 (bus 3 f3)) := by
    simp only [hu, b0, b1, b2, unsigned, ofBool_eq_one]
    split <;> rfl
  dsimp only at h₁ h₂ ⊢
  rw [h₁, h₂, hu]
  specialize hm t
  clear h₁ h₂ hu h b0 b1 b2
  generalize evalBitsW env t 3 (bus 3 f3) = f at *
  generalize evalBitsW env t 1 [alt] = s at *
  constructor
  · refine value_eq ?_ ?_ <;> rw [hm] <;> clear hm <;> revert f s <;> decide
  · intro h h'
    rw [taken_eq h h']
    rw [hm]
    clear hm h h'
    revert f s
    decide

end Alu

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Alu.cells_eq
