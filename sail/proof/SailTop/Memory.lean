/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Execute

/-!
# Loads and stores

An address that is not a multiple of the size is a trap, and so is an address that the memory map does not allow.  Otherwise the
model asks for one access, inside one word.
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-- An aligned access is inside one word. -/
theorem inside_word {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4) (ha : a.toNat % n = 0) : a.toNat % 4 + n ≤ 4 := by
  rcases hn with rfl | rfl | rfl <;> omega

/-- An aligned access is inside one page. -/
theorem one_page {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4) (ha : a.toNat % n = 0) :
    run prog (split_on_page_boundary a n) r = .done ((n : Int), 0) r := by
  have h : ∀ k : Word, a &&& k = 0 → k &&& 0xFFFFF000#32 = 0 → (a + k) &&& 0xFFFFF000#32 = a &&& 0xFFFFF000#32 := by
    intro k h₁ h₂
    rw [BitVec.add_eq_or_of_and_eq_zero _ _ h₁]
    ext i hi
    have := congrArg (·.getLsbD i) h₂
    grind
  have low : ∀ i, a.toNat % 2 ^ i = 0 → a.toNat &&& (2 ^ i - 1) = 0 := fun i h => by rw [Nat.and_two_pow_sub_one_eq_mod, h]
  have hm : a &&& 0xFFFFF000#32 = BitVec.subInt (BitVec.addInt a n) 1 &&& 0xFFFFF000#32 := by
    rcases hn with rfl | rfl | rfl
    · rw [show BitVec.subInt (BitVec.addInt a (1 : Nat)) 1 = a by change a + 1#32 - 1#32 = a; bv_omega]
    · rw [show BitVec.subInt (BitVec.addInt a (2 : Nat)) 1 = a + 1#32 by change a + 2#32 - 1#32 = _; bv_omega]
      exact (h _ (BitVec.eq_of_toNat_eq (by simpa using low 1 ha)) (by decide)).symm
    · rw [show BitVec.subInt (BitVec.addInt a (4 : Nat)) 1 = a + 3#32 by change a + 4#32 - 1#32 = _; bv_omega]
      exact (h _ (BitVec.eq_of_toNat_eq (by simpa using low 2 ha)) (by decide)).symm
  have mask : ∀ m, m = 0xFFFFF000#32 → ¬(a &&& m = BitVec.subInt (BitVec.addInt a n) 1 &&& m) → False := by grind
  follow []
  exact fun h => (mask _ (by change Sail.BitVec.updateSubrange (ones : Word) ((Functions.pagesize_bits : Int) - 1).toNat 0 (zeros (n := 12)) = _; decide) h).elim

/-- What a load or a store does: it asks, and has the result `x w` when the answer is `w`; or there is a trap. -/
def AsksOrTraps {X : Type} (prog : Mem) (r : RegFile) (ok : Prop) (q : DMemReq) (x : Word → X) (s : Stop (Result X ExecutionResult)) : Prop :=
  (ok ∧ ∃ k, s = .ask q k r ∧ ∀ w r', run prog (k w) r' = .done (.Ok (x w)) r') ∨ (¬ok ∧ ∃ e pc, s = .done (.Err (.Trap (.Machine, e, pc))) r)

theorem whole : (∀ v : BitVec 8, BitVec.extractLsb 7 0 v = v) ∧ (∀ v : BitVec 16, BitVec.extractLsb 15 0 v = v) ∧ ∀ v : BitVec 32, BitVec.extractLsb 31 0 v = v := by
  refine ⟨?_, ?_, ?_⟩ <;> intro v <;> exact BitVec.eq_of_getLsbD_eq fun i hi => by simp; omega

theorem overwrites : (∀ v : BitVec 8, Sail.BitVec.updateSubrange (zeros : BitVec 8) 7 0 v = v) ∧ (∀ v : BitVec 16, Sail.BitVec.updateSubrange (zeros : BitVec 16) 15 0 v = v) ∧
    ∀ v : BitVec 32, Sail.BitVec.updateSubrange (zeros : BitVec 32) 31 0 v = v := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros]

theorem load (c : Calm small r) {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    AsksOrTraps prog r (a.toNat % n = 0 ∧ may small a (.Load .Data)) { addr := wordAlign a, wdata := 0, sel := lanes n a, we := false } (bytesAt n a)
      (run prog (vmem_read_addr (.Virtaddr a) n (.Load .Data) false false false) r) := by
  generalize hs : run _ _ _ = s
  by_cases ha : a.toNat % n = 0
  · have hk : Asks (.Load .Data) := .inr (.inl rfl)
    have h := checked (prog := prog) c hn ha hk
    have h' := no_translation (prog := prog) c (a := a) hk
    have h'' := machine_mode (prog := prog) c hk
    have hw := inside_word hn ha
    have hp (r) := one_page (prog := prog) (r := r) hn ha
    cases hm : may small a (.Load .Data) <;> simp only [hm] at h
    · follow [aligned_vaddr, ha, Functions.not, ↓hp, misaligned_order, sys_misaligned_order_decreasing, bits_of_physaddr, plus_zero, back, MemoryOpResult_drop_meta, same_paddr, ↓h', c.mode, ↓h'', ↓h, fault, ↓no_pmp c, ↓no_device c, bits_of_virtaddr, hw] at hs
      exact .inr ⟨by simp [hm], _, _, hs.symm⟩
    · follow [aligned_vaddr, ha, Functions.not, ↓hp, misaligned_order, sys_misaligned_order_decreasing, bits_of_physaddr, plus_zero, back, MemoryOpResult_drop_meta, same_paddr, ↓h', c.mode, ↓h'', ↓h, fault, ↓no_pmp c, ↓no_device c, bits_of_virtaddr, hw] at hs
      refine .inl ⟨by simp [ha], _, hs.symm, fun w r' => ?_⟩
      clear hs h h' h'' hp
      rcases hn with rfl | rfl | rfl <;> 
        follow [misaligned_order, sys_misaligned_order_decreasing, MemoryOpResult_drop_meta] <;> simp only [overwrites]
  · follow [aligned_vaddr, ha, Functions.not, c.mode] at hs
    exact .inr ⟨by simp [ha], _, _, hs.symm⟩

theorem store (c : Calm small r) {a : Word} {n : Nat} {v : BitVec (8 * n)} (hn : n = 1 ∨ n = 2 ∨ n = 4) :
    AsksOrTraps prog r (a.toNat % n = 0 ∧ may small a (.Store .Data)) { addr := wordAlign a, wdata := v.setWidth 32 <<< (8 * (a.toNat % 4)), sel := lanes n a, we := true } (fun _ => true)
      (run prog (vmem_write_addr (.Virtaddr a) n v (.Store .Data) false false false) r) := by
  generalize hs : run _ _ _ = s
  by_cases ha : a.toNat % n = 0
  · have hk : Asks (.Store .Data) := .inr (.inr rfl)
    have h := checked (prog := prog) c hn ha hk
    have h' := no_translation (prog := prog) c (a := a) hk
    have h'' := machine_mode (prog := prog) c hk
    have hw := inside_word hn ha
    have hp (r) := one_page (prog := prog) (r := r) hn ha
    cases hm : may small a (.Store .Data) <;> simp only [hm] at h
    · follow [aligned_vaddr, ha, Functions.not, ↓hp, misaligned_order, sys_misaligned_order_decreasing, bits_of_physaddr, plus_zero, back, MemoryOpResult_drop_meta, same_paddr, ↓h', c.mode, ↓h'', ↓h, fault, ↓no_pmp c, ↓no_device c, bits_of_virtaddr, hw] at hs
      exact .inr ⟨by simp [hm], _, _, hs.symm⟩
    · follow [aligned_vaddr, ha, Functions.not, ↓hp, misaligned_order, sys_misaligned_order_decreasing, bits_of_physaddr, plus_zero, back, MemoryOpResult_drop_meta, same_paddr, ↓h', c.mode, ↓h'', ↓h, fault, ↓no_pmp c, ↓no_device c, bits_of_virtaddr, hw] at hs
      refine .inl ⟨by simp [ha], ?_⟩
      clear h h' h'' hp
      subst hs
      rcases hn with rfl | rfl | rfl <;>
        refine ⟨_, ask_congr (by simp [Sail.BitVec.extractLsb, whole]) rfl, fun w r' => ?_⟩ <;>
        follow [misaligned_order, sys_misaligned_order_decreasing]
  · follow [aligned_vaddr, ha, Functions.not, c.mode] at hs
    exact .inr ⟨by simp [ha], _, _, hs.symm⟩

end Graphiti.AtomicActions.Rv32.SailTop
