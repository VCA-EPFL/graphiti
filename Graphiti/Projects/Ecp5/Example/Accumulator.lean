/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Example.Text

/-!
# The accumulator is still correct after it was placed and routed

`accumulates`: in each run of the chip with this configuration, the pads `s` are 0 at first, and in each cycle the pads `a` are added to them.  The
statement speaks only of pads, so nothing is said about where the logic is.

`facts` is what the kernel computes from the text.  It is all that the proof needs from it: which cells the chip has, once the routing is gone.
-/

namespace Graphiti.Ecp5.Example

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-! ## The ports, and where nextpnr put them -/

def clk : Wire := padIn 27 0 1

/-- `s[0]` to `s[7]`. -/
def places : List (Nat × Nat × Nat) := [(29, 0, 0), (0, 35, 2), (72, 35, 1), (35, 0, 0), (15, 50, 1), (33, 0, 1), (15, 50, 0), (0, 35, 3)]

def s : List Bit := places.map fun p => .net (padOut p.1 p.2.1 p.2.2)
def a : List Bit := [padIn 33 0 0, padIn 27 0 0, padIn 72 35 2, padIn 72 35 0, padIn 29 0 1, padIn 0 35 1, padIn 18 50 0, padIn 72 35 3].map .net

/-! ## An adder made of slices -/

/-- One digit of the sum, with the wires that it uses. -/
structure Digit where
  /-- The register comes first in the table. -/
  first : Bool
  a : Wire
  q : Wire
  /-- The sum, the carry that goes out, and the two wires inside. -/
  d : Wire
  carry : Wire
  p : Wire
  g : Wire

def Digit.logic (x : Digit) (carry : Wire) : List Cell :=
  let ins := if x.first then [.net x.q, .net x.a] else [.net x.a, .net x.q]
  let table := if x.first then 0b0110011001101100 else 0b0110011001101010
  [lut table (ins ++ [.one, .one]) x.p, lut (table % 16) ins x.g, lut 0b0110 [.net x.p, .net carry] x.d, lut 0b11100100 [.net x.p, .net x.g, .net carry] x.carry,
    ⟨"", .sdffe 1 true true true 0 [.net clk] [.net x.d] [.one] [.zero] [.net x.q]⟩]

def adder (carry : Wire) : List Digit → List Cell
  | [] => []
  | x :: l => x.logic carry ++ adder x.carry l

variable {env : NetEnv}

theorem bits_nil {t : Nat} : evalBitsNat env t [] = 0 := rfl

theorem bits_cons {t : Nat} {b : Bit} {l : List Bit} : evalBitsNat env t (b :: l) = (evalBit env t b).toNat + 2 * evalBitsNat env t l := by
  simp only [evalBitsNat, Bool.toNat, Bool.cond_eq_ite]

theorem digit {x : Digit} {carry : Wire} (h : ∀ c ∈ x.logic carry, cellValid env c) (t : Nat) :
    (env (t + 1) x.q).toNat + 2 * (env t x.carry).toNat = (env t x.q).toNat + (env t x.a).toNat + (env t carry).toNat := by
  obtain ⟨first, a, q, d, c, p, g⟩ := x
  simp only [Digit.logic, List.forall_mem_cons, lut_valid] at h
  obtain ⟨hp, hg, hd, hc, hq, -⟩ := h
  have hq : env (t + 1) q = env t d := by simpa [sdffeSpec, evalBitsW_singleton, ofBool_inj] using hq t
  cases first <;>
    simp only [hq, hd, hc, hp, hg, bits_nil, bits_cons, evalBit, List.cons_append, List.nil_append, ite_true, ite_false, Bool.false_eq_true] <;>
    cases env t a <;> cases env t q <;> cases env t carry <;> decide

/-- **The digits make a sum.** -/
theorem adder_sum {l : List Digit} {carry : Wire} (h : ∀ c ∈ adder carry l, cellValid env c) (t : Nat) :
    ∃ r, evalBitsNat env (t + 1) (l.map (.net ·.q)) + 2 ^ l.length * r =
      evalBitsNat env t (l.map (.net ·.q)) + evalBitsNat env t (l.map (.net ·.a)) + (env t carry).toNat := by
  induction l generalizing carry with
  | nil => exists (env t carry).toNat; simp
  | cons x l ih =>
    simp only [adder, List.forall_mem_append] at h
    obtain ⟨r, e⟩ := ih h.2
    have := digit h.1 t
    exists r
    simp only [List.map_cons, bits_cons, evalBit, List.length_cons, Nat.pow_succ]
    grind

/-! ## The adder in the chip -/

/-- The first wire of the tile with the digits 0 to 5.  The other two are in the next tile. -/
def o : Wire := tile 29 36

/-- The digit in half `i` of a tile. -/
def at' (first : Bool) (a o i : Wire) : Digit :=
  ⟨first, a, outQ o i, outF o i, if i % 2 = 0 then carryMid o (i / 2) else carryOut o (i / 2), insideP o i, insideG o i⟩

def digits : List Digit :=
  [at' true (padIn 33 0 0) o 2, at' false (padIn 27 0 0) o 3, at' false (padIn 72 35 2) o 4, at' true (padIn 72 35 0) o 5, at' false (padIn 29 0 1) o 6,
    at' true (padIn 0 35 1) o 7, at' false (padIn 18 50 0) (o + 512) 0, at' false (padIn 72 35 3) (o + 512) 1]

/-- The first slice makes a carry that is 0.  nextpnr takes this 0 from a table in the tile to the west. -/
def start : List Cell :=
  let z := outF (o - 512) 0
  [lut 0 [.one, .one, .one, .one] z, lut 10 [.net z, .one, .one, .one] (insideP o 0), lut 10 [.net z, .one] (insideG o 0),
    lut 0b11100100 [.net (insideP o 0), .net (insideG o 0), .net (carryIn o 0)] (carryMid o 0), lut 65535 [.one, .one, .one, .one] (insideP o 1),
    lut 0b11100100 [.net (insideP o 1), .zero, .net (carryMid o 0)] (carryOut o 0)]

/-- What the proof needs from a circuit. -/
def Fits (c : Circuit) : Prop := c.memories.isEmpty ∧
  (∀ d ∈ start ++ adder (carryOut o 0) digits, ∃ e ∈ c.resolved fun _ _ _ => false, e.spec = d.spec) ∧ (∀ x ∈ digits, (x.q, false) ∈ c.inits) ∧
  (∀ p ∈ places.zip digits, c.source (padOut p.1.1 p.1.2.1 p.1.2.2) = .net p.2.q) ∧ ∀ p ∈ places, c.source (padOff p.1 p.2.1 p.2.2) = .zero

instance {c} : Decidable (Fits c) := by unfold Fits; infer_instance

/-- **What the kernel computes from the text.** -/
theorem facts : (lfe5u25.read text).any (fun c => c.oneDriver && decide (c.ClockedBy clk) && decide (Fits c)) = true := by decide +kernel

/-! ## The theorem -/

/-- The value of 8 pads. -/
def byte (env : NetEnv) (t : Nat) (l : List Bit) : BitVec 8 := evalBitsW env t 8 l

variable {c : Circuit} {contents : Contents}

theorem start_zero (h : ∀ d ∈ start, cellValid env d) (t : Nat) : env t (carryOut o 0) = false := by
  simp only [start, List.forall_mem_cons, lut_valid, bits_cons, bits_nil, evalBit] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := h
  simp only [h6, h5, h4, h3, h2, h1]
  cases env t (carryIn o 0) <;> decide

/-- The pads `s` show the registers. -/
theorem shown (hc : Fits c) (h : c.Runs contents env) (t : Nat) : byte env t s = byte env t (digits.map (.net ·.q)) := by
  have := hc.2.2.2.1
  simp only [places, digits, at', List.zip_cons_cons, List.zip_nil_right, List.forall_mem_cons] at this
  have e : ∀ w q : Wire, c.source w = .net q → env t w = env t q := fun w q e => by
    have := h.source t w
    rw [e] at this
    simp_all
  simp only [byte, s, places, digits, at', List.map_cons, List.map_nil, evalBitsW, bits_cons, evalBit]
  grind

/-- **The chip adds.**  This is about each circuit that the text describes, and each of its runs. -/
theorem accumulates (hc : lfe5u25.read text = some c) (h : c.Runs contents env) :
    byte env 0 s = 0 ∧ (∀ t, byte env (t + 1) s = byte env t s + byte env t a) ∧ ∀ t, ∀ p ∈ places, env t (padOff p.1 p.2.1 p.2.2) = false := by
  have f := facts
  simp only [hc, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at f
  obtain ⟨none, f⟩ := f.2
  have v : ∀ d ∈ start ++ adder (carryOut o 0) digits, cellValid env d := fun d hd => by
    obtain ⟨e, he, i⟩ := f.1 d hd
    have same : c.resolved contents = c.resolved fun _ _ _ => false := by simp [Circuit.resolved, Circuit.parts, List.isEmpty_iff.mp none]
    simpa only [cellValid, i] using h.resolved e (by rwa [same])
  rw [List.forall_mem_append] at v
  refine ⟨?_, fun t => ?_, fun t p hp => ?_⟩
  · have i : ∀ x ∈ digits, env 0 x.q = false := fun x hx => h.1 _ (f.2.1 x hx)
    simp only [digits, at', List.forall_mem_cons] at i
    rw [shown ⟨none, f⟩ h]
    simp [byte, digits, at', evalBitsW, i]
  · obtain ⟨r, e⟩ := adder_sum v.2 t
    have ha : digits.map (Bit.net ·.a) = a := rfl
    have hl : digits.length = 8 := rfl
    simp only [start_zero v.1, ha, hl, Bool.toNat_false] at e
    rw [shown ⟨none, f⟩ h (t + 1), shown ⟨none, f⟩ h t]
    simp only [byte, evalBitsW, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  · have := h.source t (padOff p.1 p.2.1 p.2.2)
    simpa [f.2.2.2 p hp] using this.symm

/-- All registers have the same clock, the one of the pad `clk`, and no wire has two drivers. -/
theorem one_clock (hc : lfe5u25.read text = some c) : c.ClockedBy clk ∧ c.OneDriver := by
  have f := facts
  simp only [hc, Option.any_some, Bool.and_eq_true, decide_eq_true_eq] at f
  refine ⟨f.1.2, c.oneDriver_sound f.1.1⟩

end Graphiti.Ecp5.Example

#print axioms Graphiti.Ecp5.Example.accumulates
#print axioms Graphiti.Ecp5.Example.one_clock
