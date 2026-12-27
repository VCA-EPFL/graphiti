/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Cells
import Graphiti.Projects.AtomicActions.Ecp5.Words
import Graphiti.Projects.AtomicActions.Lowering.OnePass

/-!
# A netlist of parts has executions

`Netlist.rtlil` writes each part with cells of Yosys, so that what is known about RTLIL can be used: if this netlist has no loop and no wire
that is driven twice (`Netlist.runs`, which computes), then there is an execution for all inputs, also when they depend on earlier outputs.
-/

namespace Graphiti.AtomicActions.Ecp5

set_option linter.constructorNameAsVariable false

open Graphiti.RTLIL Graphiti.RTLIL.Json Lowering

/-- The table of a function of `n` bits. -/
def tableOf (n : Nat) (f : (Nat → Bool) → Bool) : Nat := Nat.ofBits (n := 2 ^ n) fun i => f i.val.testBit

attribute [irreducible] tableOf

/-- The cells that do the same as a part. -/
def Cell.rtlil : Cell → List CellSpec
  | lut4 init a b c d z => [.lut 4 (tableOf 4 fun v => lut init (v 0) (v 1) (v 2) (v 3)) [a, b, c, d] [z]]
  | pfumx x y s z | l6mux21 x y s z => [.lut 3 (tableOf 3 fun v => if v 2 then v 1 else v 0) [x, y, s] [z]]
  | ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout =>
    let p0 (v : Nat → Bool) := lut init0 (v 0) (v 1) (v 2) (v 3)
    let c (v : Nat → Bool) := if p0 v then v 4 else lut init0 (v 0) (v 1) false false
    let p1 (v : Nat → Bool) := lut init1 (v 5) (v 6) (v 7) (v 8)
    let l := [a0, b0, c0, d0, cin, a1, b1, c1, d1]
    [.lut 5 (tableOf 5 fun v => p0 v ^^ v 4) [a0, b0, c0, d0, cin] [s0], .lut 9 (tableOf 9 fun v => p1 v ^^ c v) l [s1],
      .lut 9 (tableOf 9 fun v => if p1 v then c v else lut init1 (v 5) (v 6) false false) l [cout]]
  | ff set .always clk lsr di q => [.sdff 1 true true set.toNat [clk] [di] [lsr] [q]]
  | ff set (.high ce) clk lsr di q => [.sdffe 1 true true true set.toNat [clk] [di] [ce] [lsr] [q]]
  | ff set (.low ce) clk lsr di q => [.sdffe 1 true true false set.toNat [clk] [di] [ce] [lsr] [q]]
  | dpr16x4 init wck wre wad di rad out =>
    [.mem 4 16 0 4 ((List.range 16).flatMap fun a => (List.range 4).map fun k => (a, k, init.testBit (4 * a + k)))
      [{ clkBits := [wck], addrBits := wad, dataBits := di, enBits := [wre, wre, wre, wre] }]
      [{ clkEnable := false, transpMask := [false], ceOverSrst := false, srstVal := 0, initBits := [], addrBits := rad, dataBits := out,
         enBits := [.one], srstBits := [.zero] }]]

/-- The first value of a register. -/
def Cell.first : Cell → Option (Nat × Bool)
  | ff set _ _ _ _ (.net q) => some (q, set)
  | _ => none

/-- A register has a wire, and a memory has all its wires. -/
def Cell.whole : Cell → Bool
  | ff _ _ _ _ _ q => (q matches .net _)
  | dpr16x4 _ _ _ wad di rad out => [wad, di, rad, out].all (·.length == 4)
  | _ => true

def Netlist.rtlil (m : Netlist) : YosysModule :=
  { name := m.name, ports := m.ports, cells := m.cells.flatMap fun c => c.rtlil.map (⟨"", ·⟩), inits := m.cells.filterMap Cell.first }

def Netlist.runs (m : Netlist) : Bool := m.cells.all Cell.whole && m.rtlil.onePass

theorem one_bit {env : NetEnv} {t : Nat} {b : Bit} : evalBitsW env t 1 [b] = .ofBool (evalBit env t b) := by
  simp only [evalBitsW, evalBitsNat]
  cases evalBit env t b <;> rfl

theorem ofBool_inj {a b : Bool} : BitVec.ofBool a = .ofBool b ↔ a = b := by cases a <;> cases b <;> decide

theorem lut_table {env : NetEnv} {n : Nat} {f : (Nat → Bool) → Bool} {l : List Bit} {z : Bit}
    (h : cellValid env ⟨"", .lut n (tableOf n f) l [z]⟩) (hl : l.length = n) (t : Nat) :
    evalBit env t z = f fun i => evalBit env t (l.getD i .zero) := by
  subst hl
  have : (evalBitsW env t l.length l).toNat.testBit = fun i => evalBit env t (l.getD i .zero) :=
    funext fun i => by rw [BitVec.testBit_toNat, word_getLsbD, evalBit_eq_bit]
  have h := h t
  unfold tableOf at h
  rw [one_bit, evalLut, Nat.testBit_ofBits_lt _ _ (BitVec.isLt _), this] at h
  rw [← ofBool_inj, h]
  split <;> simp_all

theorem Cell.holds_of_rtlil {env : NetEnv} {c : Cell} (whole : c.whole = true) (first : ∀ p ∈ c.first, env 0 p.1 = p.2)
    (h : ∀ s ∈ c.rtlil, cellValid env ⟨"", s⟩) : c.Holds env := by
  cases c with
  | lut4 | pfumx | l6mux21 => exact lut_table (h _ (.head _)) rfl
  | ccu2c =>
    simp only [rtlil, List.forall_mem_cons] at h
    intro t
    have h₀ := lut_table h.1 rfl t
    have h₁ := lut_table h.2.1 rfl t
    have h₂ := lut_table h.2.2.1 rfl t
    simp only [List.getD_cons_zero, List.getD_cons_succ] at h₀ h₁ h₂
    exact ⟨h₀, h₁, h₂⟩
  | ff set ce clk lsr di q =>
    obtain ⟨n, rfl⟩ : ∃ n, q = .net n := by cases q <;> simp_all [Cell.whole]
    refine ⟨first (n, set) rfl, fun t => ?_⟩
    have set1 : BitVec.ofNat 1 set.toNat = .ofBool set := by cases set <;> rfl
    have on (b : Bool) : (BitVec.ofBool b == 1#1) = b := by cases b <;> rfl
    cases ce <;> have := (h _ (.head _)) t <;> simp only [one_bit, set1, sdffSpec, sdffeSpec, activeBit, on] at this <;>
      rw [← ofBool_inj, this] <;> grind [Enable.on]
  | dpr16x4 init wck wre wad di rad out =>
    simp only [Cell.whole, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at whole
    obtain ⟨wa, d, ra, o⟩ := whole
    obtain ⟨m, start, step, reads⟩ := h _ (.head _)
    have read := reads _ (.head _)
    simp only [memReadPortValid, Bool.false_eq_true, ite_false] at read
    have bits {l : List Bit} (hl : l.length = 4) (t k) : (evalBitsW env t 4 l).getLsbD k = evalBit env t (l.getD k .zero) := by
      rw [← hl, word_getLsbD, evalBit_eq_bit]
    have num {l : List Bit} (hl : l.length = 4) (t) : (evalBitsW env t 4 l).toNat = evalBitsNat env t l := by
      rw [← hl, word_toNat, number_eq]
    refine ⟨fun t a k => (m t a).getLsbD k, fun t a ha k hk => ⟨?_, ?_, fun e => ?_⟩⟩
    · simpa using start (a, k, init.testBit (4 * a + k)) (by simp; omega)
    · have en : (evalBitsW env t 4 [wre, wre, wre, wre]).getLsbD k = evalBit env t wre := by
        rw [bits rfl]; rcases k with _ | _ | _ | _ | k <;> first | rfl | omega
      simp only [step, applyMemWrites, memWritePort, num wa]
      clear h start step reads read first
      by_cases e : evalBitsNat env t wad = a
      · rw [ite_eq_left (by omega), applyBitMask, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_and, BitVec.getLsbD_not, en, bits d]
        cases evalBit env t wre <;> simp [hk, e]
      · rw [ite_eq_right (by omega), ite_eq_right (by simp [e])]
    · simp only [← bits o, read, num ra, e]

theorem Netlist.valid_of_rtlil {m : Netlist} {env : NetEnv} (whole : m.cells.all Cell.whole = true) (h : m.rtlil.valid env) : m.valid env :=
  fun c hc => c.holds_of_rtlil (List.all_eq_true.mp whole c hc) (fun p hp => h.1 p (List.mem_filterMap.mpr ⟨c, hc, hp⟩))
    fun s hs => h.2 _ (List.mem_flatMap.mpr ⟨c, hc, List.mem_map.mpr ⟨s, hs, rfl⟩⟩)

/-- **There are executions**: `m.rtlil` has them for all inputs, and they are executions of the parts. -/
theorem Netlist.reactive {m : Netlist} (h : m.runs = true) : Reactive m.rtlil ∧ ∀ env, m.rtlil.valid env → m.valid env := by
  simp only [runs, Bool.and_eq_true] at h
  exact ⟨reactive_of_wellFormed (wellFormed_of_onePass h.2), fun _ => valid_of_rtlil h.1⟩

end Graphiti.AtomicActions.Ecp5

#print axioms Graphiti.AtomicActions.Ecp5.Netlist.reactive
