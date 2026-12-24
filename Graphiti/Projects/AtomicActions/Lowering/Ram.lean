/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine

/-!
# A memory with one write port

`ram` is an RTLIL memory with `2 ^ aw` words of `w` bits, all zero at the start.  With
`blank := false` nothing is known about its contents at the start.
It has one write port, and any number of read ports that answer in the same
cycle.  A read in the cycle of a write to the same address shows the old word.

`ram_valid` says the same with a function from addresses to words.  Proofs about
a netlist should use this lemma and never unfold the cell.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- `reads` lists the address and the data of each read port. -/
def ram (aw w : Nat) (clk : Bit) (wAddr wData : List Bit) (wEn : Bit)
    (reads : List (List Bit × List Bit)) (blank : Bool := true) : CellSpec :=
  .mem w (2 ^ aw) 0 aw
    (if blank then (List.range (2 ^ aw)).flatMap fun a => (List.range w).map fun k => (a, k, false)
      else [])
    [{ clkBits := [clk], addrBits := wAddr, dataBits := wData, enBits := List.replicate w wEn }]
    (reads.map fun r =>
      { clkEnable := false, transpMask := [false], ceOverSrst := false, srstVal := 0,
        initBits := [], addrBits := r.1, dataBits := r.2, enBits := [.one], srstBits := [.zero] })

theorem eval_replicate {env : NetEnv} {t w : Nat} {b : Bit} :
    evalBitsW env t w (List.replicate w b) =
      if evalBitsW env t 1 [b] = 1#1 then BitVec.allOnes w else 0#w := by
  have h : (evalBitsW env t 1 [b]).getLsbD 0 = evalBit env t b := by
    rw [evalBitsW_getLsbD]
    rfl
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [evalBitsW_getLsbD]
  rcases bit_cases (evalBitsW env t 1 [b]) with e | e <;> rw [e] at h ⊢ <;>
    simp [hk, ← h, -evalBit]

theorem write_masked {aw w : Nat} {m : MemArray w} {a d : BitVec aw} {x : BitVec w} {en : BitVec 1} :
    memWritePort 0 (2 ^ aw) m a x (if en = 1#1 then BitVec.allOnes w else 0#w) d.toNat =
      if en = 1#1 ∧ d = a then x else m d.toNat := by
  have := d.isLt
  rcases bit_cases en with rfl | rfl <;> by_cases h : d = a <;>
    simp_all [memWritePort, applyBitMask, BitVec.toNat_inj]

theorem ram_runs {env : NetEnv} {n aw w clk wAddr wData wEn reads blank}
    (h : cellValid env ⟨n, ram aw w clk wAddr wData wEn reads blank⟩) :
    ∃ f : Nat → BitVec aw → BitVec w, (blank → f 0 = fun _ => 0#w) ∧
      (∀ t, f (t + 1) = fun a =>
        if evalBitsW env t 1 [wEn] = 1#1 ∧ a = evalBitsW env t aw wAddr
        then evalBitsW env t w wData else f t a) ∧
      ∀ r ∈ reads, ∀ t, evalBitsW env t w r.2 = f t (evalBitsW env t aw r.1) := by
  obtain ⟨mem, h0, hs, hr⟩ := h
  refine ⟨fun t a => mem t a.toNat, ?_, fun t => ?_, fun r hm t => ?_⟩
  · rintro rfl
    funext a
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := h0 (a.toNat, k, false) (List.mem_flatMap.mpr
      ⟨_, List.mem_range.mpr a.isLt, List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩⟩)
    simpa only [Nat.zero_add, BitVec.getLsbD_zero] using this
  · funext a
    simp only [hs, applyMemWrites, eval_replicate, write_masked]
  · have := hr _ (List.mem_map_of_mem hm) t
    simpa only [Bool.false_eq_true, ite_false] using this

theorem ram_valid {env : NetEnv} {n aw w clk wAddr wData wEn reads}
    (h : cellValid env ⟨n, ram aw w clk wAddr wData wEn reads⟩) :
    ∃ f : Nat → BitVec aw → BitVec w, (f 0 = fun _ => 0#w) ∧
      (∀ t, f (t + 1) = fun a =>
        if evalBitsW env t 1 [wEn] = 1#1 ∧ a = evalBitsW env t aw wAddr
        then evalBitsW env t w wData else f t a) ∧
      ∀ r ∈ reads, ∀ t, evalBitsW env t w r.2 = f t (evalBitsW env t aw r.1) := by
  simpa using ram_runs h

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.ram_valid
