/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Cells

/-!
# The address pins of a small memory in another order

If the pins for writing and those for reading change their places in the same way, then only the words change their places inside.  This is right for a
memory that starts with 0.
-/

namespace Graphiti.AtomicActions.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- The number whose bit `j` is the bit `p[j]` of `n`. -/
def forth (n : Nat) : List Nat → Nat
  | [] => 0
  | j :: p => (n.testBit j).toNat + 2 * forth n p

/-- The number that `forth` changes into `a`. -/
def back (p : List Nat) (a : Nat) : Nat := ((List.range 16).find? fun n => forth n p == a).getD 16

/-- The list `p` is an order of 0 to 3. -/
def isOrder (p : List Nat) : Bool := (List.range 16).all fun n => back p (forth n p) == n && Nat.blt (back p n) 16 && forth (back p n) p == n

def turnBits (p : List Nat) (l : List Bit) : List Bit := p.map (l.getD · .zero)

/-- The pin `p[j]` of a memory comes to the place `j`: the first order is for the first memory. -/
def turnCells : List (List Nat) → List Cell → List Cell
  | _, [] => []
  | p :: ps, .dpr16x4 init wck wre wad di rad out :: l =>
    bif isOrder p && init.beq 0 && wad.length.beq 4 && rad.length.beq 4 then .dpr16x4 0 wck wre (turnBits p wad) di (turnBits p rad) out :: turnCells ps l
    else .dpr16x4 init wck wre wad di rad out :: turnCells ps l
  | ps, c :: l => c :: turnCells ps l

def Netlist.turn (m : Netlist) (orders : List (List Nat)) : Netlist := { m with cells := turnCells orders m.cells }

variable {env : NetEnv}

theorem turnBits_value {p : List Nat} {l : List Bit} {t : Nat} : evalBitsNat env t (turnBits p l) = forth (evalBitsNat env t l) p := by
  induction p with
  | nil => rfl
  | cons j p ih =>
    have : (evalBitsNat env t l).testBit j = evalBit env t (l.getD j .zero) := by
      rw [evalBitsNat_testBit]
      grind [evalBit]
    simp only [turnBits, List.map_cons, evalBitsNat, forth, this] at ih ⊢
    rw [ih]
    cases evalBit env t (l.getD j .zero) <;> simp

theorem turn_iff {p : List Nat} {n a : Nat} (h : isOrder p = true) (hn : n < 16) (ha : a < 16) : forth n p = a ↔ n = back p a := by
  simp only [isOrder, List.all_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq, Nat.blt_eq] at h
  grind

theorem four_bits {l : List Bit} {t : Nat} (h : l.length = 4) : evalBitsNat env t l < 16 := by
  refine Nat.lt_pow_two_of_testBit (n := 4) _ fun i hi => ?_
  simp only [evalBitsNat_testBit, show ¬i < l.length by omega, dite_false]

theorem turn_holds {orders : List (List Nat)} {l : List Cell} (h : ∀ c ∈ l, c.Holds env) : ∀ c ∈ turnCells orders l, c.Holds env := by
  fun_induction turnCells orders l with
  | case1 => simp
  | case2 p ps init wck wre wad di rad out l ok ih =>
    simp only [Bool.and_eq_true, Nat.beq_eq] at ok
    obtain ⟨⟨⟨order, rfl⟩, hw⟩, hr⟩ := ok
    simp only [List.forall_mem_cons] at h ⊢
    refine ⟨?_, ih h.2⟩
    obtain ⟨m, hm⟩ := h.1
    have small : ∀ a < 16, back p a < 16 := by
      simp only [isOrder, List.all_eq_true, List.mem_range, Bool.and_eq_true, Nat.blt_eq] at order
      grind
    refine ⟨fun t a k => m t (back p a) k, fun t a ha k hk => ?_⟩
    have := hm t (back p a) (small a ha) k hk
    simp only [turnBits_value, turn_iff order (four_bits hw) ha, turn_iff order (four_bits hr) ha]
    simpa using this
  | case3 | case4 => simp_all

theorem Netlist.turn_valid {m : Netlist} (orders : List (List Nat)) (h : m.valid env) : (m.turn orders).valid env := turn_holds h

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.Netlist.turn_valid
