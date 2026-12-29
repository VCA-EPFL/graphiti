/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.OnChip

/-!
# Larger memories, one bit of the words at a time

A memory of 16 KB needs eight block memories, and each of them has some bits of all words.  Which bits are together only matters for the wires on the chip.  So
these theorems ask for each bit of a word alone that some block memory keeps it (`Fixed`, `Column`).

The memories have `size` words and repeat after them.  `wrap size` gives the place of an address, like `around` for 1024 words.
-/

namespace Graphiti.AtomicActions.Rv32

open Module Lowering Ecp5
open Graphiti.RTLIL
open Graphiti.RTLIL.Json hiding Cell
open RTLIL.GeneralizedRV32ISpec

/-- The place of an address in a memory that repeats after `size` words. -/
def wrap (size : Nat) (a : Word) : Word := BitVec.ofNat 32 (4 * (a.toNat / 4 % size))

/-- A program of `size` words, for all addresses. -/
def repeats (size : Nat) (rom : Nat → Word) : Mem := fun a => rom (a.toNat / 4 % size)

theorem wrap_around : wrap 1024 = around := rfl

theorem repeats_repeated : repeats 1024 = repeated := rfl

section

variable {env : NetEnv} {clk : Bit} {n size : Nat}

/-! ## Instructions -/

/-- The bit `data` gives the bit `k` of the words `2 * row + i`. -/
def Fixed (env : NetEnv) (take : Nat) (rom : Nat → Word) (row : Nat → Nat) (data : Bit) (i k : Nat) : Prop :=
  ∀ t, evalBit env (t + 1) data = if env t take then (rom (2 * row t + i)).getLsbD k else evalBit env t data

/-- **A program memory with `2 * rows` words**: each access gives two of them. -/
theorem fixed_serves {rows : Nat} {rom : Nat → Word} {h : Handshake} {addr data : List Bit} (c : ∀ c ∈ h.cells clk n, c.Holds env)
    (b : ∀ i < 2, ∀ k < 32, Fixed env n rom (fun t => (evalBitsW env t 32 addr).toNat / 8 % rows) (data.getD (32 * i + k) .zero) i k)
    (aligned : ∀ t, (evalBitsW env t 32 addr).toNat % 8 = 0) :
    Serves (repeats (2 * rows) rom)
      (fun t => if evalBit env t h.valid && evalBit env t h.ready then [evalBitsW env t 32 addr, evalBitsW env t 32 addr + 4#32] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then
        [(evalBitsW env t 64 data).extractLsb' 0 32, (evalBitsW env t 64 data).extractLsb' 32 32] else []) := by
  have half : ∀ t, ∀ i < 2, (evalBitsW env (t + 1) 64 data).extractLsb' (32 * i) 32 =
      if env t n then rom (2 * ((evalBitsW env t 32 addr).toNat / 8 % rows) + i) else (evalBitsW env t 64 data).extractLsb' (32 * i) 32 := by
    intro t i hi
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := b i hi k hk t
    rw [apply_ite (BitVec.getLsbD · k)]
    simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, word_bit (show 32 * i + k < 64 by omega)] using this
  refine serves_of (M := fun _ => repeats (2 * rows) rom) (A := fun t => [_, _]) (q := fun t => [_, _]) c rfl (fun t ht => ?_) fun t ht => ?_
  · have a := aligned t
    have l := (evalBitsW env t 32 addr).isLt
    have h₀ := half t 0 (by omega)
    have h₁ := half t 1 (by omega)
    simp only [ht, ite_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h₀ h₁
    refine ⟨_, asks_word, _, asks_word, ?_⟩
    have even : ∀ x, 2 * (x % rows) = 2 * x % (2 * rows) := fun x => (Nat.mul_mod_mul_left ..).symm
    have odd : ∀ x, 2 * (x % rows) + 1 = (2 * x + 1) % (2 * rows) := fun x => by
      have e : 2 * x + 1 = 2 * (x % rows) + 1 + 2 * rows * (x / rows) := by have := Nat.mod_add_div x rows; grind
      rw [e, Nat.add_mul_mod_self_left]
      rcases Nat.eq_zero_or_pos rows with rfl | pos
      · simp
      · have := Nat.mod_lt x pos
        rw [Nat.mod_eq_of_lt (a := 2 * (x % rows) + 1) (by omega)]
    have first : (evalBitsW env t 32 addr).toNat / 4 = 2 * ((evalBitsW env t 32 addr).toNat / 8) := by omega
    have second : ((evalBitsW env t 32 addr).toNat + 4) % 2 ^ 32 / 4 = 2 * ((evalBitsW env t 32 addr).toNat / 8) + 1 := by omega
    simp only [List.nil_append, List.cons_append, h₀, h₁, repeats, BitVec.toNat_add, BitVec.toNat_ofNat, List.map_nil, evFires_nil, ← even, ← odd, first,
      show 4 % 2 ^ 32 = 4 from rfl, second]
  · have h₀ := half t 0 (by omega)
    have h₁ := half t 1 (by omega)
    simp only [ht, Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ite_false] at h₀ h₁
    simp [h₀, h₁]

/-! ## Data -/

/-- Some memory keeps the bit `k` of all words: `m` is what it has, `row` the word of the access, `put` says that this bit is written.  An access that is not
`exact` gives any value. -/
def Column (env : NetEnv) (take size : Nat) (init : Mem) (row : Nat → Nat) (put exact : Nat → Bool) (wdata rdata : Bit) (k : Nat) : Prop :=
  ∃ m : Nat → Nat → Bool, (∀ r < size, m 0 r = (init (.ofNat 32 (4 * r))).getLsbD k) ∧ ∀ t,
    (∀ r < size, m (t + 1) r = if env t take ∧ put t ∧ row t = r then evalBit env t wdata else m t r) ∧
    if env t take then exact t → evalBit env (t + 1) rdata = m t (row t) else evalBit env (t + 1) rdata = evalBit env t rdata

/-- **A data memory of `size` words that repeats**, with exact loads for the addresses `has`. -/
theorem column_serves {init : Mem} {h : Handshake} {addr wdata sel rdata : List Bit} {we : Bit} {has : Word → Bool} (pos : 0 < size) (small : size ≤ 2 ^ 30)
    (c : ∀ c ∈ h.cells clk n, c.Holds env)
    (b : ∀ k < 32, Column env n size init (fun t => (evalBitsW env t 32 addr).toNat / 4 % size) (fun t => evalBit env t we && evalBit env t (sel.getD (k / 8) .zero))
      (fun t => has (evalBitsW env t 32 addr)) (wdata.getD k .zero) (rdata.getD k .zero) k) :
    let q := fun t => (⟨evalBitsW env t 32 addr, evalBitsW env t 32 wdata, evalBitsW env t 4 sel, evalBit env t we⟩ : DMemReq)
    Serves init (fun t => if evalBit env t h.valid && evalBit env t h.ready then [q t] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then [evalBitsW env t 32 rdata] else []) has (wrap size) := by
  intro q
  let M : Nat → Mem := fun t => t.rec init fun t m => if env t n then Request.write m (q t) (wrap size) else m
  have next : ∀ t, M (t + 1) = if env t n then Request.write (M t) (q t) (wrap size) else M t := fun t => rfl
  have place : ∀ r < size, ∀ a : Word, BitVec.ofNat 32 (4 * r) = wrap size a ↔ a.toNat / 4 % size = r := fun r hr a => by
    have := Nat.mod_lt (a.toNat / 4) pos
    rw [wrap, ← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  -- the bit `k` of each word is there, and an access shows it
  have inv : ∀ k < 32, ∃ m : Nat → Nat → Bool, (∀ t, ∀ r < size, m t r = (M t (.ofNat 32 (4 * r))).getLsbD k) ∧ ∀ t,
      if env t n then has (q t).addr → evalBit env (t + 1) (rdata.getD k .zero) = m t ((q t).addr.toNat / 4 % size)
        else evalBit env (t + 1) (rdata.getD k .zero) = evalBit env t (rdata.getD k .zero) := by
    intro k hk
    obtain ⟨m, start, step⟩ := b k hk
    refine ⟨m, fun t => ?_, fun t => (step t).2⟩
    induction t with
    | zero => exact start
    | succ t ih =>
      intro r hr
      have p := place r hr (q t).addr
      rw [(step t).1 r hr, ih r hr, next]
      split <;> [rw [ite_eq_left (by grind), write_bit hk]; skip] <;> [skip; split <;> [rw [write_bit hk]; skip]] <;> grind [word_bit]
  refine serves_of (M := M) (A := fun t => [evalBitsW env t 32 rdata]) (q := fun t => [q t]) c rfl (fun t ht => ?_) fun t ht => ?_
  · refine ⟨_, mem_takes.mpr ⟨q t, evalBitsW env (t + 1) 32 rdata, rfl, fun a ha yes => ?_, rfl⟩, by simp [next, ht]⟩
    have e : a = (q t).addr := by
      simp only [Request.loads] at ha
      split at ha <;> simp_all
    subst e
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨m, s, r⟩ := inv k hk
    have r := r t
    simp only [ht, ite_true] at r
    rw [word_bit hk, r yes, s t _ (Nat.mod_lt _ pos)]
    rfl
  · refine ⟨by simp [next, ht], ?_⟩
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨m, s, r⟩ := inv k hk
    have r := r t
    simp only [ht, Bool.false_eq_true, ite_false] at r
    rw [word_bit hk, word_bit hk, r]

end

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.fixed_serves
#print axioms Graphiti.AtomicActions.Rv32.column_serves
