/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Traces
import Graphiti.Projects.AtomicActions.Examples.Rv32.OnChip
import Graphiti.Projects.RTLIL.DownliftRV

/-!
# Chips with clock cycles, and the official model

- `small_memory`, `whole_memory`: the two forms of the data memory.  With the first, there is memory below 4 KB only, and a load or a store
  at another address that is not a device is a trap (`small := true`).  With the second, there is memory at each address below the devices (`small := false`).
- `clocked_sail`, `clocked_traces`: a chip that implements our machine implements the model, and its events are traces of the model.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Module AtomicActions.Ecp5
open Graphiti.RTLIL Graphiti.RTLIL.GeneralizedRV32ISpec Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Dual

/-- Where the model can load or store, and there is no device, there is memory. -/
theorem inside_align {a : Word} (h : may true a (.Load .Data) = true) (hd : dev (wordAlign a) = false) : inside (wordAlign a) = true := by
  have h₁ : (wordAlign a).toNat ≤ a.toNat := by simpa [wordAlign] using Nat.and_le_left
  have h₂ : (wordAlign a).toNat % 4 = 0 := by
    have := Nat.and_mod_two_pow (n := 2) (a := a.toNat) (b := 0xFFFFFFFC)
    simpa [wordAlign] using this
  have h₃ : (wordAlign a).getLsbD 31 = a.getLsbD 31 := by simp [wordAlign]
  simp only [dev, h₃] at hd
  simp [may, inside, BitVec.getLsbD_eq_getElem] at h ⊢
  grind

/-- The first form: `inside` are the word addresses below 4 KB. -/
theorem small_memory (prog data : Mem) (cm : CM String) :
    (system (simple dev) prog data inside).toModule ⊑[cm] sailMachine true id prog data ∧ (system (simple dev) prog data inside).toModule ⊑ sailMachine true id prog data :=
  ⟨simple_sail true (fun _ => inside_align) _ _ _ _, simple_sail_refines true (fun _ => inside_align) _ _ _⟩

/-- The second form: memory everywhere below the devices, and `cut` says which addresses are one place.  For example, `around`. -/
theorem whole_memory (cut : Word → Word) (prog data : Mem) (cm : CM String) :
    (system (simple dev) prog data (fun _ => true) cut).toModule ⊑[cm] sailMachine false cut prog data ∧
      (system (simple dev) prog data (fun _ => true) cut).toModule ⊑ sailMachine false cut prog data :=
  ⟨simple_sail false (by simp) _ _ _ _, simple_sail_refines false (by simp) _ _ _⟩

/-- The events of a run with clock cycles, one cycle after the other, are a trace. -/
theorem cycles_trace {S : Type} {m : StringModule S} {st : RVStreamState m} (h : syncValid (downliftRV m) st) :
    ∃ l : Nat → Trace String, (∀ t, MatchesCycleEvents m st t (l t)) ∧ ∀ n, spec_behaviour m ((List.range n).flatMap l) := by
  choose l hl hs using h.1.2
  refine ⟨l, hl, fun n => ⟨⟨st.stateSeq 0, m⟩, ⟨st.stateSeq n, m⟩, ⟨h.1.1, rfl⟩, ?_⟩⟩
  let _ := state_transition m
  induction n with
  | zero => exact .refl _
  | succ n ih => simpa [List.range_succ] using ih.trans_star _ _ _ _ _ (hs n)

section

variable {T : Type} {chip : StringModule T} {small : Bool} {has : Word → Bool} {cut : Word → Word} {prog data : Mem}

theorem clocked_sail (hh : ∀ a, may small a (.Load .Data) = true → dev (wordAlign a) = false → has (wordAlign a) = true)
    (h : chip ⊑_sync downliftRV (system (simple dev) prog data has cut).toModule) : chip ⊑_sync downliftRV (sailMachine small cut prog data) :=
  syncRefines_trans h (downliftRV_monotone (simple_sail_refines small hh _ _ _))

/-- For each run of the chip there is a run of the model with the same signals.  Its events of the first `n` cycles are a trace of the model.
For devices that only answer requests, only a trap leads to `free`. -/
theorem clocked_traces (h : chip ⊑_sync downliftRV (sailMachine small cut prog data)) {s} (hs : syncValid chip s) :
    ∃ st : RVStreamState (sailMachine small cut prog data),
      (∀ p v, portIn chip s p v → portIn (downliftRV (sailMachine small cut prog data)) st p v) ∧
      (∀ p v, portOut chip s p v → portOut (downliftRV (sailMachine small cut prog data)) st p v) ∧
      ∃ l : Nat → Trace String, (∀ t, MatchesCycleEvents _ st t (l t)) ∧ ∀ n, let events := (List.range n).flatMap l
        spec_behaviour (sailMachine small cut prog data) events ∧ (Polite 0 events → spec_behaviour (sailMachine small cut prog data false) events) := by
  obtain ⟨st, hst, hi, ho⟩ := h.2 s hs
  obtain ⟨l, hl, hb⟩ := cycles_trace hst
  exact ⟨st, hi, ho, l, hl, fun n => ⟨hb n, polite_traces (hb n)⟩⟩

end

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.small_memory
#print axioms Graphiti.AtomicActions.Rv32.SailTop.whole_memory
#print axioms Graphiti.AtomicActions.Rv32.SailTop.clocked_sail
#print axioms Graphiti.AtomicActions.Rv32.SailTop.clocked_traces
