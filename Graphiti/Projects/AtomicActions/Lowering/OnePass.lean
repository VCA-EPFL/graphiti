/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Receptive

/-!
# `wellFormed`, in one pass

`YosysModule.wellFormed` compares every gate with every other one.  For a netlist of more
than a hundred cells, this is too slow for `decide +kernel`.  `YosysModule.onePass` goes once
through the list of gates, and remembers the nets that it has seen as the bits of one number.
`wellFormed_of_onePass`: it implies `wellFormed`.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- The net that a bit stands for.  `x` and `z` count as the nets 0 and 1. -/
def netOf : Bit → Option Nat
  | .net n => some n
  | .x => some 0
  | .z => some 1
  | _ => none

local instance : LawfulBEq Bit where
  eq_of_beq {a b} h := by
    cases a <;> cases b <;> first | rfl | cases h | exact congrArg _ (eq_of_beq (α := Nat) h)
  rfl {a} := by
    cases a <;> first | rfl | exact beq_self_eq_true (α := Nat) _

theorem disjoint_iff {o r : List Bit} :
    bitsDisjoint o r = true ↔ ∀ b ∈ r, ∀ n, netOf b = some n → Bit.net n ∉ o := by
  simp only [bitsDisjoint, List.all_eq_true]
  refine forall₂_congr fun b _ => ?_
  cases b <;> simp [netOf] <;> grind

theorem distinct_of {w : Nat} {l : List Bit} (hw : l.length = w) (hn : l.Nodup)
    (h : ∀ b ∈ l, ∃ n, b = .net n) : bitsDistinctNets w l = true := by
  simp only [bitsDistinctNets, hw, beq_self_eq_true, Bool.true_and, List.all_eq_true, List.mem_range]
  intro i hi
  obtain ⟨n, hb⟩ := h l[i] (List.getElem_mem _)
  simp only [List.getElem?_eq_getElem (hw ▸ hi), hb, beq_iff_eq, List.findIdx?_eq_some_iff_getElem]
  refine ⟨hw ▸ hi, trivial, fun j hj hj' => ?_⟩
  have := (hn.getElem_inj_iff (i := j) (j := i)).mp (hj'.trans hb.symm)
  omega

/-- Computes `m` first, so that the kernel does not compute it again for each use. -/
def now! {α : Type} (m : Nat) (f : Nat → α) : α :=
  match m with
  | 0 => f 0
  | m + 1 => f (m + 1)

@[simp] theorem now!_eq {α : Type} {m : Nat} {f : Nat → α} : now! m f = f m := by
  cases m <;> rfl

/-- Add the net `n` to the set `m`, which has a bit for each net.  The kernel looks at the lowest 64 bits of a number to find it in its tables, so these bits
have to be different for different sets: without that, 2000 steps take 40 s and not 2 s.  They have no other meaning. -/
def add (m n : Nat) : Nat := (m ||| 1 <<< (n + 64)) ^^^ (n % 2 ^ 64)

/-- The net `n` is in the set. -/
def has (m n : Nat) : Bool := m.testBit (n + 64)

/-- Add the nets of `l`. -/
def mark (m : Nat) : List Bit → Nat
  | [] => m
  | b :: l => now! ((netOf b).elim m (add m)) (mark · l)

/-- Add the nets of `l`, if they are new. -/
def claim (m : Nat) : List Bit → Option Nat
  | [] => some m
  | .net n :: l => if has m n then none else now! (add m n) (claim · l)
  | _ => none

/-- The net `k` is in `m`. -/
def Has (m k : Nat) : Prop := has m k = true

theorem has_add {m n k : Nat} : Has (add m n) k ↔ Has m k ∨ n = k := by
  have : (n % 2 ^ 64).testBit (k + 64) = false := by rw [Nat.testBit_mod_two_pow]; simp
  simp [Has, has, add, Nat.testBit_xor, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, this, -Nat.reducePow]

theorem has_mark {m k : Nat} {l : List Bit} :
    Has (mark m l) k ↔ Has m k ∨ ∃ b ∈ l, netOf b = some k := by
  induction l generalizing m with
  | nil => simp [mark]
  | cons b l ih =>
    rw [mark, now!_eq, ih]
    cases h : netOf b <;> simp [h, has_add, or_assoc]

theorem claim_spec {m m' : Nat} {l : List Bit} (h : claim m l = some m') :
    (∀ k, Has m' k ↔ Has m k ∨ Bit.net k ∈ l) ∧ (∀ k, Bit.net k ∈ l → ¬ Has m k) ∧
    (∀ b ∈ l, ∃ n, b = .net n) ∧ l.Nodup := by
  induction l generalizing m with
  | nil => simp_all [claim]
  | cons b l ih =>
    cases b <;> simp only [claim, reduceCtorEq, now!_eq] at h
    split at h
    · simp at h
    · rename_i n hn
      change ¬ Has m n at hn
      have := ih h
      simp only [has_add] at this
      grind

/-- The nets that a gate drives are new: it drives none that it reads, or that an earlier
gate drives or reads. -/
def pass (m : Nat) : List Shape → Option Nat
  | [] => some m
  | d :: l =>
    if d.out.length = d.w then (claim (mark m d.reads) d.out).elim none (pass · l) else none

theorem pass_spec {m m' : Nat} {l : List Shape} (h : pass m l = some m') :
    (∀ d ∈ l, d.ok = true ∧ (∀ k, Bit.net k ∈ d.out → ¬ Has m k ∧ Has m' k) ∧
      ∀ b ∈ d.out, ∃ n, b = .net n) ∧
    l.Pairwise (·.before ·) ∧ ∀ k, Has m k → Has m' k := by
  induction l generalizing m with
  | nil => simp_all [pass]
  | cons d l ih =>
    simp only [pass] at h
    split at h
    · rename_i hw
      cases hc : claim (mark m d.reads) d.out with
      | none => simp [hc] at h
      | some m₁ =>
        rw [hc] at h
        obtain ⟨h₁, h₂, h₃, h₄⟩ := claim_spec hc
        obtain ⟨i₁, i₂, i₃⟩ := ih h
        simp only [has_mark] at h₁ h₂
        refine ⟨List.forall_mem_cons.mpr ⟨⟨?_, by grind, h₃⟩, by grind⟩,
          List.pairwise_cons.mpr ⟨fun e he => ?_, i₂⟩, by grind⟩
        · simp only [Shape.ok, Bool.and_eq_true, disjoint_iff]
          exact ⟨distinct_of hw h₄ h₃, by grind⟩
        · simp only [Shape.before, disjoint_iff, List.mem_append]
          rintro b (hb | hb) n hn hne
          · obtain ⟨k, rfl⟩ := h₃ b hb
            grind [netOf]
          · grind
    · simp at h

/-- The same check as `wellFormed`, for big netlists. -/
def _root_.Graphiti.RTLIL.Json.YosysModule.onePass (m : YosysModule) : Bool :=
  let now := (nowAt m (fun _ _ _ => 0) (fun _ _ _ => 0) 0).map Driver.shape
  m.cells.all (supported ·.spec) &&
  (pass 0 (m.regs.map fun r => ⟨r.w, r.out, []⟩)).elim false (fun regs =>
    (pass (mark regs (m.inits.map (.net ·.1))) now).isSome) &&
  (claim 0 (m.inits.map (.net ·.1))).isSome

theorem wellFormed_of_onePass {m : YosysModule} (h : m.onePass = true) : m.wellFormed = true := by
  simp only [YosysModule.onePass, Bool.and_eq_true] at h
  obtain ⟨⟨hs, hp⟩, hi⟩ := h
  cases hr : pass 0 (m.regs.map fun r => ⟨r.w, r.out, []⟩) with
  | none => simp [hr] at hp
  | some regs =>
    obtain ⟨last, hn⟩ := Option.isSome_iff_exists.mp (show _ = true by rwa [hr] at hp)
    obtain ⟨r₁, r₂, -⟩ := pass_spec hr
    obtain ⟨n₁, n₂, -⟩ := pass_spec hn
    simp only [List.forall_mem_map, List.pairwise_map] at r₁ r₂
    simp only [YosysModule.wellFormed, Bool.and_eq_true, pairwiseB_iff, List.all_eq_true]
    refine ⟨⟨⟨⟨⟨⟨by simpa using hs, fun d hd => (n₁ d hd).1⟩, n₂⟩, fun r hr => ?_⟩, ?_⟩, ?_⟩,
      ?_⟩
    · have hr := r₁ r hr
      simp only [Shape.ok, Bool.and_eq_true] at hr
      refine ⟨hr.1.1, fun d hd => disjoint_iff.mpr fun b hb k hk hd' => ?_⟩
      have := ((n₁ d hd).2.1 k hd').1
      obtain ⟨n, rfl⟩ := hr.2.2 b hb
      grind [netOf, has_mark]
    · simpa [Shape.before] using r₂
    · intro p hp d hd
      have := (n₁ d hd).2.1 p.1
      simp only [has_mark, List.mem_map] at this
      simp only [disjoint_iff, List.mem_singleton]
      grind [netOf]
    · obtain ⟨all, h⟩ := Option.isSome_iff_exists.mp hi
      have := (claim_spec h).2.2.2
      rw [List.Nodup, List.pairwise_map] at this
      simpa using this

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.wellFormed_of_onePass
