/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Run

/-!
# The start of an instruction: interrupts and fetch
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-! ## The configuration -/

def noMisaligned : PMAMisalignedExceptions := { load_store := some .AlignmentException, vector := some .AlignmentException, amo := .AccessFault }

/-- The two regions of the configuration: the memory. -/
def ram : PMA_Region where
  base := 0
  size := 0x80000000
  include_in_device_tree := true
  attributes := {
    mem_type := .MainMemory, cacheable := true, coherent := true, executable := true, readable := true, writable := true
    read_idempotent := true, write_idempotent := true, misaligned_exceptions := noMisaligned
    atomic_support := .AMONone, reservability := .RsrvNone, supports_cbo_zero := false, supports_pte_read := false, supports_pte_write := false
    misaligned_atomicity_granule_size_exp := 0, vector_misaligned_atomicity_granule_size_exp := 0 }

/-- The devices. -/
def devices : PMA_Region where
  base := 0x80000000
  size := 0x80000000
  include_in_device_tree := false
  attributes := { ram.attributes with
    mem_type := .IOMemory, cacheable := false, executable := false, read_idempotent := false, write_idempotent := false }

/-- What a region allows. -/
structure Allows (x w : Bool) (p : PMA) : Prop where
  executable : p.executable = x
  readable : p.readable = w
  writable : p.writable = w
  misaligned : p.misaligned_exceptions = noMisaligned

theorem region {a : Word} {n : Nat} (hn : n = 1 ∨ n = 2 ∨ n = 4) (ha : a.toNat % n = 0) :
    ∃ q, matching_pma_region (memoryMap small [ram, devices]) (.Physaddr (a.setWidth 34)) n = some q ∧
      Allows (!a.getLsbD 31) (a.getLsbD 31 || !small || decide (a.toNat < 4096)) q.attributes := by
  have ha' : a.toNat + n ≤ 2 ^ 32 := by rcases hn with rfl | rfl | rfl <;> omega
  have h31 : a.getLsbD 31 = decide (2 ^ 31 ≤ a.toNat) := by
    simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
    omega
  have hs : (zero_extend (a.setWidth 34) : BitVec 64).toNat = a.toNat := by
    simp [zero_extend, Sail.BitVec.zeroExtend]
    omega
  have hn' : (to_bits (l := 64) n).toNat = n := by rcases hn with rfl | rfl | rfl <;> rfl
  have key (q : PMA_Region) (hq : q.base.toNat + q.size.toNat < 2 ^ 63) :
      range_subset (zero_extend (a.setWidth 34)) (to_bits (l := 64) n) q.base q.size =
        decide (q.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ q.base.toNat + q.size.toNat) := by
    rw [Bool.eq_iff_iff]
    simp only [range_subset, zopz0zIzJ_u, BitVec.toNatInt, BitVec.toNat_add, BitVec.toNat_sub, hs, hn', Bool.and_eq_true, decide_eq_true_eq, Int.ofNat_eq_natCast]
    omega
  have rest (l : List PMA_Region) (q) (hq : q.base.toNat + q.size.toNat < 2 ^ 63) :
      matching_pma_region_bits_range (q :: l) (zero_extend (a.setWidth 34)) (to_bits (l := 64) n) =
        if q.base.toNat ≤ a.toNat ∧ a.toNat + n ≤ q.base.toNat + q.size.toNat then some q
        else matching_pma_region_bits_range l (zero_extend (a.setWidth 34)) (to_bits (l := 64) n) := by
    simp [matching_pma_region_bits_range, key _ hq]
  rw [h31, matching_pma_region, bits_of_physaddr]
  have h₁ : a.toNat < 2 ^ 31 → a.toNat + n ≤ 2 ^ 31 := by rcases hn with rfl | rfl | rfl <;> omega
  have h₂ : a.toNat < 2 ^ 12 → a.toNat + n ≤ 2 ^ 12 := by rcases hn with rfl | rfl | rfl <;> omega
  have h₀ : 0 < n := by omega
  clear hs hn' key ha hn
  have pos {c : Prop} [Decidable c] {x y : Option PMA_Region} {P : PMA_Region → Prop}
      (hx : c → ∃ q, x = some q ∧ P q) (hy : ¬c → ∃ q, y = some q ∧ P q) : ∃ q, (if c then x else y) = some q ∧ P q := by
    split <;> grind
  cases small <;> simp only [memoryMap] <;> (repeat rw [rest _ _ (by simp [ram, devices])]) <;> clear rest <;>
    simp only [ram, devices, matching_pma_region_bits_range] <;> (repeat' refine pos (fun _ => ?_) (fun _ => ?_)) <;>
    first
    | exact ⟨_, rfl, by constructor <;> simp at * <;> omega⟩
    | (simp at *; omega)

theorem run_enabled {e b} (h : currentlyEnabled e = pure b) : run prog (currentlyEnabled e) r = .done b r := by rw [h]; rfl

theorem no_S : currentlyEnabled .Ext_S = pure false := by simp [currentlyEnabled, hartSupports]
theorem no_Zca : currentlyEnabled .Ext_Zca = pure false := by simp [currentlyEnabled, hartSupports]
theorem has_Ziccif : currentlyEnabled .Ext_Ziccif = pure true := by simp [currentlyEnabled, hartSupports]
theorem no_Zicfilp : currentlyEnabled .Ext_Zicfilp = pure false := by simp [currentlyEnabled, hartSupports]

/-! ## The state between two instructions -/

/-- The register `x i`. -/
def getX (r : RegFile) : Nat → Word
  | 0 => 0 | 1 => r .x1 | 2 => r .x2 | 3 => r .x3 | 4 => r .x4 | 5 => r .x5 | 6 => r .x6 | 7 => r .x7
  | 8 => r .x8 | 9 => r .x9 | 10 => r .x10 | 11 => r .x11 | 12 => r .x12 | 13 => r .x13 | 14 => r .x14 | 15 => r .x15
  | 16 => r .x16 | 17 => r .x17 | 18 => r .x18 | 19 => r .x19 | 20 => r .x20 | 21 => r .x21 | 22 => r .x22 | 23 => r .x23
  | 24 => r .x24 | 25 => r .x25 | 26 => r .x26 | 27 => r .x27 | 28 => r .x28 | 29 => r .x29 | 30 => r .x30 | _ => r .x31

/-- What stays true for ever, as long as there is no trap: machine mode, no interrupts, and the memory map. -/
structure Calm (small : Bool) (r : RegFile) : Prop where
  mode : r .cur_privilege = .Machine
  active : r .hart_state = .HART_ACTIVE ()
  interrupts : _get_Mstatus_MIE (r .mstatus) = 0#1
  plain : _get_Mstatus_MPRV (r .mstatus) = 0#1
  terminal : r .htif_tohost_base = none
  map : r .pma_regions = memoryMap small [ram, devices]
  landing : r .elp = 0#1

variable (c : Calm small r)
include c

theorem no_interrupt : run prog (dispatchInterrupt .Machine) r = .done none r := by
  follow [↓run_enabled no_S, c.interrupts]

/-- What a fetch, a load and a store ask for. -/
def Asks (k : MemoryAccessType mem_payload) : Prop := k = .InstructionFetch () ∨ k = .Load .Data ∨ k = .Store .Data

theorem no_translation {a k} (hk : Asks k) :
    run prog (translateAddr (.Virtaddr a) k) r = .done (.Ok (.Physaddr (a.setWidth 34), .PBMT_PMA, ())) r := by
  rcases hk with rfl | rfl | rfl <;>
    follow [c.mode, c.plain, zero_extend, Sail.BitVec.zeroExtend, bits_of_virtaddr, init_ext_ptw]

theorem machine_mode {k} (hk : Asks k) : run prog (effectivePrivilege k (r .mstatus) .Machine) r = .done .Machine r := by
  rcases hk with rfl | rfl | rfl <;> follow [c.plain]

theorem no_pmp {a n k} : run prog (pmpCheck a n k .Machine) r = .done none r := by
  follow [sys_pmp_count]

/-- Is the access possible, with the memory map? -/
def may (small : Bool) (a : Word) : MemoryAccessType mem_payload → Bool
  | .InstructionFetch () => !a.getLsbD 31
  | _ => a.getLsbD 31 || !small || decide (a.toNat < 4096)

def fault : MemoryAccessType mem_payload → ExceptionType
  | .InstructionFetch () => .E_Fetch_Access_Fault ()
  | .Load _ => .E_Load_Access_Fault ()
  | _ => .E_SAMO_Access_Fault ()

omit c in
theorem aligned_paddr {a : Word} {n : Nat} (ha : a.toNat % n = 0) : is_aligned_paddr (.Physaddr (a.setWidth 34)) n = true := by
  have : a.toNat % 17179869184 = a.toNat := by omega
  simp [is_aligned_paddr, BitVec.toNatInt, this, ← Int.ofNat_tmod, ha]

theorem checked {a : Word} {n k} (hn : n = 1 ∨ n = 2 ∨ n = 4) (ha : a.toNat % n = 0) (hk : Asks k) :
    run prog (check_pma_with_pmp_priority k .PBMT_PMA .Machine (.Physaddr (a.setWidth 34)) n false) r =
      if may small a k then .done (.Ok { splittable := .CannotSplit, granule_size_exp := 0 }) r else .done (.Err (fault k)) r := by
  obtain ⟨q, hq, h⟩ := region (small := small) hn ha
  rcases hk with rfl | rfl | rfl <;>
    follow [c.map, hq, h.executable, h.readable, h.writable, override_PMA, Functions.not, aligned_paddr ha, no_pmp c, may, fault] <;> grind

omit c in
theorem aligned_vaddr {a : Word} {n : Nat} : is_aligned_vaddr (.Virtaddr a) n = decide (a.toNat % n = 0) := by
  rw [Bool.eq_iff_iff]
  simp only [is_aligned_vaddr, BitVec.toNatInt, Int.ofNat_eq_natCast, ← Int.ofNat_tmod, beq_iff_eq, decide_eq_true_eq]
  omega

theorem no_device {a n} : run prog (within_mmio_readable a n) r = .done false r ∧ run prog (within_mmio_writable a n) r = .done false r := by
  constructor <;> follow [get_config_rvfi, plat_have_clint, plat_have_sig, c.terminal, Functions.not]

omit c in
theorem plus_zero {n} {a : BitVec n} : BitVec.addInt a 0 = a := by simp [BitVec.addInt]

omit c in
theorem back {a : Word} : (a.setWidth 34).setWidth 32 = a := by ext; simp

omit c in
theorem low {a : Word} (ha : a.toNat % 4 = 0) : a.getLsbD 0 = false ∧ a.getLsbD 1 = false := by
  constructor <;> simp [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq] <;> omega

omit c in
theorem low_bits {a : Word} (ha : a.toNat % 4 = 0) : BitVec.access a 0 = 0#1 ∧ BitVec.access a 1 = 0#1 := by
  have := low ha
  simp_all [BitVec.access]

omit c in
theorem word_aligned {a : Word} (ha : a.toNat % 4 = 0) : wordAlign a = a := by
  obtain ⟨h₀, h₁⟩ := low ha
  have mask : ∀ i < 32, (0xFFFFFFFC#32).getLsbD i = decide (2 ≤ i) := by decide
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [wordAlign, BitVec.getLsbD_and, mask i hi]
  obtain _ | _ | i := i <;> simp_all

omit c in
theorem overwrite {v : Word} : Sail.BitVec.updateSubrange (zeros : BitVec 32) 31 0 v = v := by
  simp [Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', zeros]

omit c in
theorem same_paddr {a} : (physaddr.Physaddr a == .Physaddr a) = true := by
  simp [BEq.beq, instBEqPhysaddr.beq]

omit c in
theorem whole_word {a w : Word} (ha : a.toNat % 4 = 0) : bytesAt 4 a w = w := by
  simp [bytesAt, ha]

theorem fetch_bytes_eq {a : Word} (ha : a.toNat % 4 = 0) :
    run prog (fetch_bytes a a 4) r = if a.getLsbD 31 then .done (.FetchBytes_Exception (.E_Fetch_Access_Fault ())) r else .done (.FetchBytes_Success (prog a)) r := by
  have hk : Asks (.InstructionFetch ()) := .inl rfl
  have h := checked (prog := prog) c (.inr (.inr rfl)) ha hk
  have h' := no_translation (prog := prog) c (a := a) hk
  have h'' := machine_mode (prog := prog) c hk
  cases h31 : a.getLsbD 31 <;> simp only [may, h31] at h <;>
    follow [h31, ha, misaligned_order, sys_misaligned_order_decreasing, bits_of_physaddr, plus_zero, back, word_aligned ha, whole_word ha, MemoryOpResult_drop_meta, overwrite, same_paddr, ext_fetch_check_pc, ↓h', c.mode, ↓h'', ↓h, may, fault, ↓no_pmp c, ↓no_device c]

theorem fetch_eq (hp : (r .PC : Word).toNat % 4 = 0) :
    run prog (Functions.fetch ()) r =
      if (r .PC : Word).getLsbD 31 then .done (.F_Error (.E_Fetch_Access_Fault (), r .PC)) r
      else if isRVC (Sail.BitVec.extractLsb (prog (r .PC)) 15 0) then .done (.F_RVC (Sail.BitVec.extractLsb (prog (r .PC)) 15 0)) r
      else .done (.F_Base (prog (r .PC))) r := by
  have h := fetch_bytes_eq (prog := prog) c hp
  obtain ⟨h₀, h₁⟩ := low_bits hp
  cases h31 : (r .PC : Word).getLsbD 31 <;> simp only [h31] at h <;>
    follow [h31, ↓h, h₀, h₁, get_config_rvfi, ext_fetch_check_pc, aligned_vaddr, hp, ↓run_enabled has_Ziccif, ↓run_enabled no_Zca]

end Graphiti.AtomicActions.Rv32.SailTop
