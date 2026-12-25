/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Gates

/-!
# A queue of `n` places, whose contents are on wires

`Slots.control` are the gates and registers of a shift queue: the oldest value is in place 0,
and all values move by one place when it leaves.  One value may leave and one may come in the
same cycle, in that order.

The design gives the gates for the data: `dataD i` is the value that comes to place `i`, the one
of the next place if there is one, and otherwise the new one (`Fills`).  So a new value that is
chosen out of several can be chosen together with this.  `Slots.fill` are the gates for a value
that is on a bus.  A place loads whenever nobody needs what is in it: then its registers do not
wait to know if a value comes.

It is a building block for parts that look at all the values in flight, such as a scoreboard.
`Slots.runs` gives the list that is stored, as `ram_runs` does for a memory: proofs about a
netlist use it and never unfold the cells.  `Slots.flags` is for a register that says something
about the value in each place.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- `n` places of `w` bits.  The nets go from `lo` to `lo + n * (6 + 2 * w)`. -/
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
def data (i : Nat) : Nat := s.lo + 6 * s.n + i * s.w

/-- Is the next place full?  There is none after the last. -/
def more (i : Nat) : Bit := if i + 1 < s.n then .net (s.full (i + 1)) else .zero
/-- Is place `i` full, once the oldest value has left? -/
def full' (i : Nat) : Nat := s.lo + s.n + i

/-! The next values of the registers. -/

def comes (i : Nat) : Nat := s.lo + 2 * s.n + i
def fullD (i : Nat) : Nat := s.lo + 3 * s.n + i
def empty (i : Nat) : Nat := s.lo + 4 * s.n + i
def loads (i : Nat) : Nat := s.lo + 5 * s.n + i
def dataD (i : Nat) : Nat := s.lo + 6 * s.n + s.n * s.w + i * s.w

/-- `deq` and `enq` say what happens in this cycle. -/
def place (clk deq enq : Bit) (i : Nat) : List Cell := [
  ⟨s!"{s.name}{i}.full_moved", .mux 1 [.net (s.full i)] [s.more i] [deq] [.net (s.full' i)]⟩,
  -- the new value goes to the first place that is free
  ⟨s!"{s.name}{i}.comes", .binary .and false false 1 1 1 [enq]
    [if i = 0 then .one else .net (s.full' (i - 1))] [.net (s.comes i)]⟩,
  ⟨s!"{s.name}{i}.full_next", .binary .or false false 1 1 1 [.net (s.full' i)] [.net (s.comes i)]
    [.net (s.fullD i)]⟩,
  ⟨s!"{s.name}{i}.full_reg", .dff 1 true [clk] [.net (s.fullD i)] [.net (s.full i)]⟩,
  ⟨s!"{s.name}{i}.empty", .unary .not false 1 1 [.net (s.full i)] [.net (s.empty i)]⟩,
  ⟨s!"{s.name}{i}.loads", .binary .or false false 1 1 1 [.net (s.empty i)] [deq] [.net (s.loads i)]⟩,
  ⟨s!"{s.name}{i}.data_reg", .dffe s.w true true [clk] (bus s.w (s.dataD i)) [.net (s.loads i)]
    (bus s.w (s.data i))⟩]

def control (clk deq enq : Bit) : List Cell := (List.range s.n).flatMap (s.place clk deq enq)

/-- The new value is on the nets `x`. -/
def fill (x : List Bit) : List Cell := (List.range s.n).map fun i =>
  ⟨s!"{s.name}{i}.data_next", .mux s.w x (bus s.w (s.data (if i + 1 < s.n then i + 1 else i)))
    [s.more i] (bus s.w (s.dataD i))⟩

def cells (clk deq enq : Bit) (x : List Bit) : List Cell := s.control clk deq enq ++ s.fill x

/-- Empty at the start. -/
def inits : List (Nat × Bool) := (List.range s.n).map fun i => (s.full i, false)

/-- The nets show the list `q`. -/
structure Shows (env : NetEnv) (t : Nat) (q : List (BitVec s.w)) : Prop where
  length : q.length ≤ s.n
  full : ∀ i < s.n, evalBitsW env t 1 [.net (s.full i)] = .ofBool (decide (i < q.length))
  data : ∀ i x, q[i]? = some x → evalBitsW env t s.w (bus s.w (s.data i)) = x

/-- The new value is `x`. -/
def Fills (env : NetEnv) (x : Nat → BitVec s.w) : Prop := ∀ t, ∀ i < s.n,
  evalBitsW env t s.w (bus s.w (s.dataD i)) = if evalBitsW env t 1 [s.more i] = 1#1 then
    evalBitsW env t s.w (bus s.w (s.data (i + 1))) else x t

variable {s} {env : NetEnv} {clk deq enq : Bit}

theorem more_last {t i : Nat} (h : ¬ i + 1 < s.n) : evalBitsW env t 1 [s.more i] = 0#1 := by
  simp [more, h, evalBitsW_singleton, evalBit]

theorem fill_fills {x : List Bit} (h : ∀ c ∈ s.fill x, cellValid env c) :
    s.Fills env fun t => evalBitsW env t s.w x := by
  intro t i hi
  have h := h _ (List.mem_map_of_mem (List.mem_range.mpr hi)) t
  simp only [gate_mux] at h
  rw [h]
  split
  · by_cases hn : i + 1 < s.n <;> simp_all [more_last]
  · rfl

/-- Net `fullD i` says whether place `i` is full in the next cycle. -/
theorem full_next (h : ∀ c ∈ s.control clk deq enq, cellValid env c) (t i : Nat) (hi : i < s.n) :
    evalBitsW env (t + 1) 1 [.net (s.full i)] = evalBitsW env t 1 [.net (s.fullD i)] :=
  h ⟨s!"{s.name}{i}.full_reg", .dff 1 true [clk] [.net (s.fullD i)] [.net (s.full i)]⟩
    (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp [place]⟩) t

/-- What is left once the oldest value has left. -/
abbrev left (env : NetEnv) (t : Nat) (deq : Bit) {w : Nat} (q : List (BitVec w)) : List (BitVec w) :=
  if evalBitsW env t 1 [deq] = 1#1 then q.tail else q

theorem Shows.more {t} {q : List (BitVec s.w)} (hq : s.Shows env t q) (i : Nat) :
    evalBitsW env t 1 [s.more i] = .ofBool (decide (i + 1 < q.length)) := by
  have := hq.length
  by_cases h : i + 1 < s.n
  · simp only [Slots.more, h, ite_true, hq.full]
  · rw [more_last h]
    simp [show ¬ i + 1 < q.length by omega]

theorem Shows.moved {t} {q : List (BitVec s.w)} (hq : s.Shows env t q)
    (h : ∀ c ∈ s.control clk deq enq, cellValid env c) (i : Nat) (hi : i < s.n) :
    evalBitsW env t 1 [.net (s.full' i)] = .ofBool (decide (i < (left env t deq q).length)) := by
  have h := h _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩) t
  simp only [gate_mux] at h
  rw [h, hq.more, hq.full i hi]
  split <;> simp [*, Nat.lt_sub_iff_add_lt]

/-- Does a new value come to place `i`, or to one before? -/
theorem Shows.come {t} {q : List (BitVec s.w)} (hq : s.Shows env t q)
    (h : ∀ c ∈ s.control clk deq enq, cellValid env c) (i : Nat) (hi : i < s.n) :
    evalBitsW env t 1 [.net (s.comes i)] = evalBitsW env t 1 [enq] &&&
      .ofBool (decide (i ≤ (left env t deq q).length)) := by
  have m := hq.moved h (i - 1) (by omega)
  have h := h _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩) t
  simp only [evalBinaryOp, evalAnd, rtlilExt_same] at h
  rw [h]
  congr 1
  split
  · simp [evalBitsW_singleton, evalBit, *]
  · rw [m]
    congr 2
    simp
    omega

theorem Shows.next {t} {q : List (BitVec s.w)} {x : Nat → BitVec s.w} (hq : s.Shows env t q)
    (h : ∀ c ∈ s.control clk deq enq, cellValid env c) (hx : s.Fills env x) : s.Shows env (t + 1)
      ((left env t deq q ++ if evalBitsW env t 1 [enq] = 1#1 then [x t] else []).take s.n) := by
  have moved := hq.moved h
  have come := hq.come h
  replace h : ∀ i < s.n, ∀ c ∈ s.place clk deq enq i, cellValid env c := fun i hi c hc =>
    h c (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  gates [place] at h
  have len := hq.length
  refine ⟨by simp, fun i hi => ?_, fun i y hy => ?_⟩
  · obtain ⟨-, -, d, r, -⟩ := h i hi
    rw [r, d, come i hi, moved i hi]
    rcases bit_cases (evalBitsW env t 1 [enq]) with e | e <;>
      simp [e, BitVec.ofBool_or_ofBool, hi]
    congr 1
    rw [Bool.eq_iff_iff]
    simp
    omega
  · have hi : i < s.n := by grind
    obtain ⟨-, -, -, -, e, l, r⟩ := h i hi
    rw [r, l, e, hq.full i hi, hx t i hi, hq.more]
    have d₀ := hq.data i
    have d₁ := hq.data (i + 1)
    clear h hx moved come hq
    rcases bit_cases (evalBitsW env t 1 [deq]) with e | e <;> simp [left, e, ofBool_eq_one] at hy ⊢ <;>
      split at hy <;> grind

/-- **The list in the queue.**  A new value is lost if there is no place. -/
theorem runs {x : Nat → BitVec s.w} (h : ∀ c ∈ s.control clk deq enq, cellValid env c)
    (hx : s.Fills env x) (h0 : ∀ p ∈ s.inits, env 0 p.1 = p.2) :
    ∃ q : Nat → List (BitVec s.w), q 0 = [] ∧ ∀ t, s.Shows env t (q t) ∧
      q (t + 1) = (left env t deq (q t) ++
        if evalBitsW env t 1 [enq] = 1#1 then [x t] else []).take s.n := by
  let q : Nat → List (BitVec s.w) := Nat.rec [] fun t q => (left env t deq q ++
    if evalBitsW env t 1 [enq] = 1#1 then [x t] else []).take s.n
  refine ⟨q, rfl, fun t => ⟨?_, rfl⟩⟩
  induction t with
  | zero =>
    refine ⟨by simp [q], fun i hi => ?_, by simp [q]⟩
    have := h0 _ (List.mem_map_of_mem (List.mem_range.mpr hi))
    simp [evalBitsW_singleton, evalBit, this, q]
  | succ t ih => simpa only [q] using ih.next h hx

/-! ## Flags -/

/-- Net `lo + i` is a register that says "place `i` has a value with `p`".  Net `px` says it of
the new value. -/
def flag (name : String) (lo : Nat) (clk deq px : Bit) (i : Nat) : List Cell := [
  ⟨s!"{name}{i}.moved", .mux 1 [.net (lo + i)] [if i + 1 < s.n then .net (lo + (i + 1)) else .zero]
    [deq] [.net (lo + s.n + i)]⟩,
  ⟨s!"{name}{i}.comes", .binary .and false false 1 1 1 [.net (s.comes i)] [px] [.net (lo + 2 * s.n + i)]⟩,
  ⟨s!"{name}{i}.next", .mux 1 [.net (lo + 2 * s.n + i)] [.net (lo + s.n + i)] [.net (s.full' i)]
    [.net (lo + 3 * s.n + i)]⟩,
  ⟨s!"{name}{i}.reg", .dff 1 true [clk] [.net (lo + 3 * s.n + i)] [.net (lo + i)]⟩]

def flags (name : String) (lo : Nat) (clk deq px : Bit) : List Cell :=
  (List.range s.n).flatMap (s.flag name lo clk deq px)

/-- Net `lo + n + i` says the same once the oldest value has left. -/
theorem flags_moved {name lo px t} {q : List (BitVec s.w)} {p : BitVec s.w → Bool}
    (hf : ∀ c ∈ s.flags name lo clk deq px, cellValid env c) (len : q.length ≤ s.n)
    (h : ∀ i < s.n, evalBitsW env t 1 [.net (lo + i)] = .ofBool (q[i]?.any p)) (i : Nat) (hi : i < s.n) :
    evalBitsW env t 1 [.net (lo + s.n + i)] = .ofBool ((left env t deq q)[i]?.any p) := by
  have m := hf _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩) t
  have last : evalBitsW env t 1 [if i + 1 < s.n then .net (lo + (i + 1)) else .zero] =
      .ofBool (q[i + 1]?.any p) := by
    split
    · exact h _ ‹_›
    · rw [List.getElem?_eq_none (by omega)]
      simp [evalBitsW_singleton, evalBit]
  simp only [gate_mux, last, h i hi] at m
  rw [m]
  split <;> simp [left, *]

theorem flags_show {name lo px} {x : Nat → BitVec s.w} {q : Nat → List (BitVec s.w)}
    {p : BitVec s.w → Bool} (h : ∀ c ∈ s.control clk deq enq, cellValid env c)
    (hf : ∀ c ∈ s.flags name lo clk deq px, cellValid env c)
    (h0 : ∀ i < s.n, env 0 (lo + i) = false) (q0 : q 0 = [])
    (hq : ∀ t, s.Shows env t (q t) ∧ q (t + 1) = (left env t deq (q t) ++
        if evalBitsW env t 1 [enq] = 1#1 then [x t] else []).take s.n)
    (hp : ∀ t, evalBitsW env t 1 [enq] = 1#1 → evalBitsW env t 1 [px] = .ofBool (p (x t)))
    (t : Nat) : ∀ i < s.n, evalBitsW env t 1 [.net (lo + i)] = .ofBool ((q t)[i]?.any p) := by
  have hf' := hf
  replace hf : ∀ i < s.n, ∀ c ∈ s.flag name lo clk deq px i, cellValid env c := fun i hi c hc =>
    hf c (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩)
  gates [flag] at hf
  induction t with
  | zero =>
    intro i hi
    simp [evalBitsW_singleton, evalBit, h0 i hi, q0]
  | succ t ih =>
    intro i hi
    obtain ⟨-, c, n, r⟩ := hf i hi
    obtain ⟨shows, next⟩ := hq t
    have len := shows.length
    rw [r, n, c, flags_moved hf' len ih i hi, shows.moved h i hi, shows.come h i hi, next]
    have hp := hp t
    clear hf hf' ih shows next c n r h hq
    rcases bit_cases (evalBitsW env t 1 [enq]) with e | e <;>
      rcases bit_cases (evalBitsW env t 1 [deq]) with d | d <;>
      simp [left, e, d, ofBool_eq_one, hi] at hp ⊢ <;> grind

end Slots

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Slots.runs
#print axioms Graphiti.AtomicActions.Lowering.Slots.flags_show
