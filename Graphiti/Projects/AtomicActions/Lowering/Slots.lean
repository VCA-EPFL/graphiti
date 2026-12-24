/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Gates

/-!
# A queue of `n` places, whose contents are on wires

`Slots.cells` are the gates and registers of a shift queue: the oldest value is in place 0,
and all values move by one place when it leaves.  One value may leave and one may come in the
same cycle, in that order.

It is a building block for parts that look at all the values in flight, such as a scoreboard.
`Slots.runs` gives the list that is stored, as `ram_runs` does for a memory: proofs about a
netlist use it and never unfold the cells.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- `n` places of `w` bits.  The nets go from `lo` to `lo + n * (4 + 3 * w)`. -/
structure Slots where
  name : String
  n : Nat
  w : Nat
  lo : Nat

namespace Slots

variable (s : Slots)

/-- Is place `i` full? -/
def full (i : Nat) : Nat := s.lo + i
/-- What is in place `i`, if it is full. -/
def data (i : Nat) : Nat := s.lo + 4 * s.n + i * s.w

/-! The same, once the oldest value has left. -/

def full' (i : Nat) : Nat := s.lo + s.n + i
def data' (i : Nat) : Nat := s.lo + 4 * s.n + s.n * s.w + i * s.w

/-! The next values of the registers. -/

def comes (i : Nat) : Nat := s.lo + 2 * s.n + i
def fullD (i : Nat) : Nat := s.lo + 3 * s.n + i
def dataD (i : Nat) : Nat := s.lo + 4 * s.n + 2 * s.n * s.w + i * s.w

/-- `deq` and `enq` say what happens in this cycle; `x` is the new value. -/
def place (clk deq enq : Bit) (x : List Bit) (i : Nat) : List Cell := [
  ⟨s!"{s.name}{i}.full_moved", .mux 1 [.net (s.full i)]
    [if i + 1 < s.n then .net (s.full (i + 1)) else .zero] [deq] [.net (s.full' i)]⟩,
  ⟨s!"{s.name}{i}.data_moved", .mux s.w (bus s.w (s.data i))
    (bus s.w (s.data (if i + 1 < s.n then i + 1 else i))) [deq] (bus s.w (s.data' i))⟩,
  -- the new value goes to the first place that is free
  ⟨s!"{s.name}{i}.comes", .binary .and false false 1 1 1 [enq]
    [if i = 0 then .one else .net (s.full' (i - 1))] [.net (s.comes i)]⟩,
  ⟨s!"{s.name}{i}.full_next", .binary .or false false 1 1 1 [.net (s.full' i)] [.net (s.comes i)]
    [.net (s.fullD i)]⟩,
  ⟨s!"{s.name}{i}.data_next", .mux s.w x (bus s.w (s.data' i)) [.net (s.full' i)]
    (bus s.w (s.dataD i))⟩,
  ⟨s!"{s.name}{i}.full_reg", .dff 1 true [clk] [.net (s.fullD i)] [.net (s.full i)]⟩,
  ⟨s!"{s.name}{i}.data_reg", .dff s.w true [clk] (bus s.w (s.dataD i)) (bus s.w (s.data i))⟩]

def cells (clk deq enq : Bit) (x : List Bit) : List Cell :=
  (List.range s.n).flatMap (s.place clk deq enq x)

/-- Empty at the start. -/
def inits : List (Nat × Bool) := (List.range s.n).map fun i => (s.full i, false)

/-- The nets show the list `q`. -/
structure Shows (env : NetEnv) (t : Nat) (full data : Nat → Nat) (q : List (BitVec s.w)) : Prop where
  length : q.length ≤ s.n
  full : ∀ i < s.n, evalBitsW env t 1 [.net (full i)] = .ofBool (decide (i < q.length))
  data : ∀ i x, q[i]? = some x → evalBitsW env t s.w (bus s.w (data i)) = x

variable {s} {env : NetEnv} {clk deq enq : Bit} {x : List Bit}

/-- What is left once the oldest value has left. -/
abbrev left (env : NetEnv) (t : Nat) (deq : Bit) {w : Nat} (q : List (BitVec w)) : List (BitVec w) :=
  if evalBitsW env t 1 [deq] = 1#1 then q.tail else q

theorem Shows.moved {t} {q : List (BitVec s.w)} (h : ∀ c ∈ s.cells clk deq enq x, cellValid env c)
    (hq : s.Shows env t s.full s.data q) :
    s.Shows env t s.full' s.data' (left env t deq q) := by
  replace h : ∀ i < s.n, ∀ c ∈ s.place clk deq enq x i, cellValid env c := fun i hi c hc =>
    h c (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  gates [place] at h
  have len := hq.length
  have last : ∀ i, evalBitsW env t 1 [if i + 1 < s.n then .net (s.full (i + 1)) else .zero] =
      .ofBool (decide (i + 1 < q.length)) := by
    intro i
    split
    · grind [hq.full]
    · simp [evalBitsW_singleton, evalBit, show ¬ i + 1 < q.length by omega]
  refine ⟨by grind, fun i hi => ?_, fun i y hy => ?_⟩
  · rw [(h i hi).1, last, hq.full i hi]
    split <;> simp [*, Nat.lt_sub_iff_add_lt]
  · have hi : i < s.n := by grind
    rw [(h i hi).2.1]
    unfold left at hy
    split at hy <;> grind [hq.data]

theorem Shows.next {t} {q : List (BitVec s.w)} (h : ∀ c ∈ s.cells clk deq enq x, cellValid env c)
    (hq : s.Shows env t s.full' s.data' q) : s.Shows env (t + 1) s.full s.data
      ((q ++ if evalBitsW env t 1 [enq] = 1#1 then [evalBitsW env t s.w x] else []).take s.n) := by
  replace h : ∀ i < s.n, ∀ c ∈ s.place clk deq enq x i, cellValid env c := fun i hi c hc =>
    h c (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  gates [place] at h
  have len := hq.length
  have before : ∀ i < s.n, evalBitsW env t 1 [if i = 0 then .one else .net (s.full' (i - 1))] =
      .ofBool (decide (i ≤ q.length)) := by
    intro i hi
    split
    · simp [evalBitsW_singleton, evalBit, *]
    · rw [hq.full (i - 1) (by omega)]
      congr 2
      simp
      omega
  refine ⟨by simp, fun i hi => ?_, fun i y hy => ?_⟩
  · obtain ⟨-, -, c, d, -, r, -⟩ := h i hi
    rw [r, d, c, before i hi, hq.full i hi]
    rcases bit_cases (evalBitsW env t 1 [enq]) with e | e <;>
      simp [e, BitVec.ofBool_or_ofBool, hi]
    grind
  · have hi : i < s.n := by grind
    obtain ⟨-, -, -, -, d, -, r⟩ := h i hi
    rw [r, d, hq.full i hi]
    simp only [ofBool_eq_one, decide_eq_true_eq]
    split <;> split at hy <;> grind [hq.data]

/-- **The list in the queue.**  A new value is lost if there is no place. -/
theorem runs (h : ∀ c ∈ s.cells clk deq enq x, cellValid env c)
    (h0 : ∀ p ∈ s.inits, env 0 p.1 = p.2) : ∃ q : Nat → List (BitVec s.w), q 0 = [] ∧
      ∀ t, s.Shows env t s.full s.data (q t) ∧ s.Shows env t s.full' s.data' (left env t deq (q t)) ∧
        q (t + 1) = (left env t deq (q t) ++
          if evalBitsW env t 1 [enq] = 1#1 then [evalBitsW env t s.w x] else []).take s.n := by
  let q : Nat → List (BitVec s.w) := Nat.rec [] fun t q => (left env t deq q ++
    if evalBitsW env t 1 [enq] = 1#1 then [evalBitsW env t s.w x] else []).take s.n
  have shows : ∀ t, s.Shows env t s.full s.data (q t) := by
    intro t
    induction t with
    | zero =>
      refine ⟨by simp [q], fun i hi => ?_, by simp [q]⟩
      have := h0 _ (List.mem_map_of_mem (List.mem_range.mpr hi))
      simp [evalBitsW_singleton, evalBit, this, q]
    | succ t ih => simpa only [q] using (ih.moved h).next h
  exact ⟨q, rfl, fun t => ⟨shows t, (shows t).moved h, rfl⟩⟩

end Slots

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Slots.runs
