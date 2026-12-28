/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Blocks
import Graphiti.Projects.AtomicActions.Examples.Rv32.Closed

/-!
# The memories of a processor, in the block memories of an ECP5

Each memory has 4 KB.  A register says that an answer is there, and a request is taken when there is none, or when it leaves in this cycle.

- `program`: two words at once.  Its contents never change, and they repeat every 4 KB.
- `dataMemory`: the data memory, at the addresses `inside`.  A store at another address does nothing, and a load there gives any word.

Both do what the module `memory` does (`Serves`), for all contents at the start.
-/

namespace Graphiti.AtomicActions.Rv32

open Module Lowering Ecp5
open Graphiti.RTLIL
open Graphiti.RTLIL.Json hiding Cell
open RTLIL.GeneralizedRV32ISpec

/-! ## When a request is taken -/

structure Handshake where
  (valid ready respValid respReady : Bit)

/-- The wire `n` says that a request is taken. -/
def Handshake.cells (h : Handshake) (clk : Bit) (n : Nat) : List Cell :=
  [.lut4 0b1101 h.respValid h.respReady .zero .zero h.ready, .lut4 0b10100010 h.valid h.respValid h.respReady .zero (.net n),
    .lut4 0b10101110 h.valid h.respValid h.respReady .zero (.net (n + 1)), .ff false .always clk .zero (.net (n + 1)) h.respValid]

section

variable {env : NetEnv} {clk : Bit} {n : Nat}

theorem on_net {t n : Nat} : evalBit env t (.net n) = env t n := rfl
theorem on_zero {t : Nat} : evalBit env t .zero = false := rfl
theorem on_one {t : Nat} : evalBit env t .one = true := rfl

theorem Handshake.runs {h : Handshake} (c : ∀ c ∈ h.cells clk n, c.Holds env) : evalBit env 0 h.respValid = false ∧
    ∀ t, let v := evalBit env t
      env t n = (v h.valid && v h.ready) ∧ v h.ready = (!v h.respValid || v h.respReady) ∧
        evalBit env (t + 1) h.respValid = (env t n || v h.respValid && !v h.respReady) := by
  simp only [cells, List.forall_mem_cons, Cell.Holds, lut] at c
  obtain ⟨r, g, f, ⟨z, s⟩, -⟩ := c
  refine ⟨z, fun t => ?_⟩
  replace r := r t
  replace g := g t
  replace f := f t
  replace s := s t
  simp only [on_net, on_zero, Enable.on] at r g f s ⊢
  rw [s, f, g, r]
  cases evalBit env t h.valid <;> cases evalBit env t h.respValid <;> cases evalBit env t h.respReady <;> decide

/-- **What a memory with one register does**: `A` are the answers that it shows, and `M` are its contents. -/
theorem serves_of {Q : Type} [Request Q] {init : Mem} {has : Word → Bool} {cut : Word → Word} {h : Handshake} (c : ∀ c ∈ h.cells clk n, c.Holds env)
    {M : Nat → Mem} {A : Nat → List Word} {q : Nat → List Q} (start : M 0 = init)
    (take : ∀ t, env t n = true → (memory Q init "mem" has cut).evFires (exchange [] (q t)) (M t, []) (M (t + 1), A (t + 1)))
    (keep : ∀ t, env t n = false → M (t + 1) = M t ∧ A (t + 1) = A t) :
    Serves init (fun t => if evalBit env t h.valid && evalBit env t h.ready then q t else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then A t else []) has cut := by
  obtain ⟨z, r⟩ := Handshake.runs c
  refine ⟨fun t => (M t, if evalBit env t h.respValid then A t else []), ⟨?_, fun t => ?_⟩⟩
  · dsimp only
    rw [z, start]
    rfl
  obtain ⟨g, rd, s⟩ := r t
  have gives : ∀ (l : List Word) m, (memory Q init "mem" has cut).evFires (l.map (.out (port "mem" "resp") ⟨Word, ·⟩)) (m, l) (m, []) := fun l m => by
    induction l with
    | nil => rfl
    | cons w l ih => simpa [mem_gives] using ih
  dsimp only at g rd s ⊢
  rw [← g, s]
  refine evFires_append.mpr ?_
  cases hg : env t n
  · obtain ⟨m, a⟩ := keep t hg
    rw [m, a]
    cases evalBit env t h.respValid <;> cases evalBit env t h.respReady <;> simp [gives]
  · refine ⟨(M t, []), ?_, by simpa [exchange] using take t hg⟩
    have : evalBit env t h.respValid = true → evalBit env t h.respReady = true := by grind
    cases hv : evalBit env t h.respValid <;> simp_all

/-! ## The words of a wire -/

theorem word_bit {t w k : Nat} {l : List Bit} (h : k < w) : (evalBitsW env t w l).getLsbD k = evalBit env t (l.getD k .zero) := by
  rw [evalBitsW_getLsbD]
  grind [evalBit]

theorem number_part {t i w : Nat} {l : List Bit} (h : i + w ≤ 32) :
    evalBitsNat env t ((List.range w).map fun k => l.getD (i + k) .zero) = (evalBitsW env t 32 l).toNat / 2 ^ i % 2 ^ w := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  rw [evalBitsNat_testBit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, BitVec.testBit_toNat]
  by_cases hk : k < w
  · rw [word_bit (by omega)]
    simp [hk, Nat.add_comm]
  · simp [hk]

/-! ## Instructions -/

/-- The words at `8 * a` and `8 * a + 4`. -/
def program (rom : Nat → Word) (h : Handshake) (clk : Bit) (addr data : List Bit) (n : Nat) : List BlockRam :=
  [0, 1].map fun i => .rom (fun a k => (rom (2 * a + i)).getLsbD k) clk (.net n) ((List.range 9).map fun k => addr.getD (3 + k) .zero)
    ((List.range 32).map fun k => data.getD (32 * i + k) .zero)

/-- The contents of the instruction memory, for all addresses. -/
def repeated (rom : Nat → Word) : Mem := fun a => rom (a.toNat / 4 % 1024)

theorem asks_word {init m : Mem} {l : List Word} {a : Word} :
    (memory Word init "mem").evStep (.inp (port "mem" "req") ⟨Word, a⟩) (m, l) (m, l ++ [m a]) :=
  mem_takes.mpr ⟨a, _, rfl, by simp [loads_word], rfl⟩

theorem program_serves {rom : Nat → Word} {h : Handshake} {addr data : List Bit} (c : ∀ c ∈ h.cells clk n, c.Holds env)
    (b : ∀ b ∈ program rom h clk addr data n, b.Holds env) (aligned : ∀ t, (evalBitsW env t 32 addr).toNat % 8 = 0) :
    Serves (repeated rom)
      (fun t => if evalBit env t h.valid && evalBit env t h.ready then [evalBitsW env t 32 addr, evalBitsW env t 32 addr + 4#32] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then
        [(evalBitsW env t 64 data).extractLsb' 0 32, (evalBitsW env t 64 data).extractLsb' 32 32] else []) := by
  have half : ∀ t, ∀ i < 2, (evalBitsW env (t + 1) 64 data).extractLsb' (32 * i) 32 =
      if env t n then rom (2 * ((evalBitsW env t 32 addr).toNat / 8 % 512) + i) else (evalBitsW env t 64 data).extractLsb' (32 * i) 32 := by
    intro t i hi
    have := b _ (List.mem_map_of_mem (a := i) (by grind)) t
    simp only [number_part (show 3 + 9 ≤ 32 by omega), List.length_map, List.length_range] at this
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    have := this k hk
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.getD_some, on_net] at this
    rw [apply_ite (BitVec.getLsbD · k)]
    simpa only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, word_bit (show 32 * i + k < 64 by omega), List.getD_eq_getElem?_getD,
      Nat.reducePow] using this
  refine serves_of (M := fun _ => repeated rom) (A := fun t => [_, _]) (q := fun t => [_, _]) c rfl (fun t ht => ?_) fun t ht => ?_
  · have a := aligned t
    have l := (evalBitsW env t 32 addr).isLt
    have h₀ := half t 0 (by omega)
    have h₁ := half t 1 (by omega)
    simp only [ht, ite_true, Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h₀ h₁
    refine ⟨_, asks_word, _, asks_word, ?_⟩
    simp only [List.nil_append, List.cons_append, h₀, h₁, repeated, BitVec.toNat_add, BitVec.toNat_ofNat, List.map_nil, evFires_nil]
    congr 4 <;> omega
  · have h₀ := half t 0 (by omega)
    have h₁ := half t 1 (by omega)
    simp only [ht, Nat.mul_zero, Nat.mul_one, Bool.false_eq_true, ite_false] at h₀ h₁
    simp [h₀, h₁]

/-! ## Data -/

/-- The addresses of the data memory. -/
def inside (a : Word) : Bool := a.toNat < 4096 ∧ a.toNat % 4 = 0

/-- The wire `n + 6` is `we`, for an address of the memory. -/
def writeGate (addr : List Bit) (we : Bit) (n : Nat) : List Cell :=
  let a := fun k => addr.getD k .zero
  [.lut4 1 (a 0) (a 1) (a 12) (a 13) (.net n), .lut4 1 (a 14) (a 15) (a 16) (a 17) (.net (n + 1)), .lut4 1 (a 18) (a 19) (a 20) (a 21) (.net (n + 2)),
    .lut4 1 (a 22) (a 23) (a 24) (a 25) (.net (n + 3)), .lut4 1 (a 26) (a 27) (a 28) (a 29) (.net (n + 4)),
    .lut4 0x8000 (.net n) (.net (n + 1)) (.net (n + 2)) (.net (n + 3)) (.net (n + 5)),
    .lut4 0b1111111011111111 (a 30) (a 31) .zero we (.net (n + 7)), .lut4 0b1000 (.net (n + 4)) (.net (n + 5)) (.net (n + 7)) .zero (.net (n + 6))]

/-- The part of the word `a` in the memory `h`.  Bits 8 and 17 are not used. -/
def halfword (m : Mem) (h a k : Nat) : Bool := k % 9 < 8 && (m (.ofNat 32 (4 * a))).getLsbD (16 * h + 8 * (k / 9) + k % 9)

/-- The low and the high half of each word. -/
def dataMemory (init : Mem) (clk : Bit) (addr wdata sel rdata : List Bit) (take we : Bit) (n : Nat) : List BlockRam :=
  [0, 1].map fun h => .ram (halfword init h) clk take we ((List.range 2).map fun j => sel.getD (2 * h + j) .zero)
    ((List.range 10).map fun k => addr.getD (2 + k) .zero)
    ((List.range 18).map fun k => if k % 9 < 8 then wdata.getD (16 * h + 8 * (k / 9) + k % 9) .zero else .zero)
    ((List.range 18).map fun k => if k % 9 < 8 then rdata.getD (16 * h + 8 * (k / 9) + k % 9) .zero else .net (n + 2 * h + k / 9))

theorem getD_range {α : Type} {f : Nat → α} {n k : Nat} {d : α} (h : k < n) : ((List.range n).map f).getD k d = f k := by
  simp [h]

theorem write_bit {m : Mem} {q : DMemReq} {a : Word} {cut : Word → Word} {k : Nat} (h : k < 32) : (Request.write m q cut a).getLsbD k =
    if q.we = true ∧ a = cut q.addr ∧ q.sel.getLsbD (k / 8) = true then q.wdata.getLsbD k else (m a).getLsbD k := by
  by_cases we : q.we = true <;> by_cases ad : a = cut q.addr <;> by_cases se : q.sel.getLsbD (k / 8) = true <;>
    simp [Request.write, writeWord, we, ad, se, maskBytes_bit h, h, show k / 8 < 4 by omega, -BitVec.getLsbD_eq_getElem]

theorem lut_tables : ∀ a b c d, lut 1 a b c d = (!a && !b && !c && !d) ∧ lut 0x8000 a b c d = (a && b && c && d) ∧
    lut 0b1000 a b c d = (a && b && !c && !d) ∧ lut 0b1111111011111111 a b c d = !(!a && !b && !c && d) := by decide

theorem inside_bits {a : Word} : inside a = true ↔ ∀ k < 32, k < 2 ∨ 12 ≤ k → a.getLsbD k = false := by
  simp only [inside, decide_eq_true_eq, ← BitVec.testBit_toNat]
  refine ⟨fun ⟨l, z⟩ k _ h => ?_, fun h => ⟨Nat.lt_pow_two_of_testBit (n := 12) _ fun k hk => ?_, Nat.eq_of_testBit_eq fun k => ?_⟩⟩
  · rcases h with h | h
    · have := Nat.testBit_mod_two_pow a.toNat 2 k
      rw [show a.toNat % 2 ^ 2 = 0 from z] at this
      simpa [h] using this.symm
    · have := Nat.pow_le_pow_right (n := 2) (by omega) h
      grind [Nat.testBit_lt_two_pow]
  · by_cases k < 32 <;> grind [BitVec.testBit_toNat]
  · rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
    by_cases k < 2 <;> grind

theorem writeGate_runs {addr : List Bit} {we : Bit} (c : ∀ c ∈ writeGate addr we n, c.Holds env) (t : Nat) :
    env t (n + 6) = (evalBit env t we && inside (evalBitsW env t 32 addr)) := by
  simp only [writeGate, List.forall_mem_cons, Cell.Holds, lut_tables, on_net, on_zero] at c
  obtain ⟨c₀, c₁, c₂, c₃, c₄, c₅, c₇, c₆, -⟩ := c
  rw [c₆, c₇, c₅, c₄, c₃, c₂, c₁, c₀, Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, inside_bits, Bool.not_eq_true', Bool.not_not]
  constructor
  · rintro h
    refine ⟨by grind, fun k hk r => ?_⟩
    rw [word_bit hk]
    interval_cases k <;> grind
  · rintro ⟨w, h⟩
    have h := fun k hk r => (word_bit (l := addr) (t := t) (env := env) hk).symm.trans (h k hk r)
    simp (discharger := decide) only [w, h]
    simp

/-- The memories in general.  `on` enables the write: only for a place that they have. -/
theorem dataMemory_places {init : Mem} {h : Handshake} {addr wdata sel rdata : List Bit} {we on : Bit} {m : Nat} {has : Word → Bool} {cut : Word → Word}
    (c : ∀ c ∈ h.cells clk n, c.Holds env) (g : ∀ t, evalBit env t on = (evalBit env t we && inside (cut (evalBitsW env t 32 addr))))
    (same : ∀ a, inside (cut a) = true → a.toNat / 4 % 1024 = (cut a).toNat / 4) (real : ∀ a, has a = true → inside (cut a) = true)
    (b : ∀ b ∈ dataMemory init clk addr wdata sel rdata (.net n) on m, b.Holds env) :
    let q := fun t => (⟨evalBitsW env t 32 addr, evalBitsW env t 32 wdata, evalBitsW env t 4 sel, evalBit env t we⟩ : DMemReq)
    Serves init (fun t => if evalBit env t h.valid && evalBit env t h.ready then [q t] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then [evalBitsW env t 32 rdata] else []) has cut := by
  intro q
  let M : Nat → Mem := fun t => t.rec init fun t m => if env t n then Request.write m (q t) cut else m
  have next : ∀ t, M (t + 1) = if env t n then Request.write (M t) (q t) cut else M t := fun t => rfl
  have split : ∀ k < 32, ∃ h < 2, ∃ i < 18, i % 9 < 8 ∧ k = 16 * h + 8 * (i / 9) + i % 9 ∧ k / 8 = 2 * h + i / 9 := fun k hk =>
    ⟨k / 16, by omega, 9 * (k / 8 % 2) + k % 8, by omega, by omega, by omega, by omega⟩
  -- the memory `h` has its part of each word, and shows it
  have inv : ∀ h < 2, ∃ m : Nat → Nat → Nat → Bool, (∀ t a, inside a = true → ∀ i < 18, i % 9 < 8 →
      m t (a.toNat / 4) i = (M t a).getLsbD (16 * h + 8 * (i / 9) + i % 9)) ∧ ∀ t, ∀ i < 18, i % 9 < 8 →
      evalBit env (t + 1) (rdata.getD (16 * h + 8 * (i / 9) + i % 9) .zero) =
        if env t n then m t ((q t).addr.toNat / 4 % 1024) i else evalBit env t (rdata.getD (16 * h + 8 * (i / 9) + i % 9) .zero) := by
    intro h hh
    obtain ⟨m, start, step⟩ := b _ (List.mem_map_of_mem (a := h) (by grind))
    simp only [number_part (show 2 + 10 ≤ 32 by omega), List.length_map, List.length_range, on_net, g] at step
    refine ⟨m, fun t => ?_, fun t i hi lo => ?_⟩
    · induction t with
      | zero =>
        intro a ha i hi lo
        simp only [inside, decide_eq_true_eq] at ha
        have : BitVec.ofNat 32 (4 * (a.toNat / 4)) = a := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ofNat]
          omega
        simp [start, halfword, lo, this, M]
      | succ t ih =>
        intro a ha i hi lo
        rw [(step t).1 _ i hi, getD_range (by omega), getD_range hi, if_pos lo, ih a ha i hi lo, next]
        have place : (inside (cut (q t).addr) = true ∧ (q t).addr.toNat / 4 % 1024 = a.toNat / 4) ↔ a = cut (q t).addr := by
          have := same (q t).addr
          rw [← BitVec.toNat_inj]
          simp only [inside, decide_eq_true_eq] at ha this ⊢
          omega
        have byte : (16 * h + 8 * (i / 9) + i % 9) / 8 = 2 * h + i / 9 := by omega
        split
        · next e => rw [if_pos e.1, write_bit (by omega), byte]; grind [word_bit]
        · next e => split <;> [rw [write_bit (by omega), byte]; skip] <;> grind [word_bit]
    · have := (step t).2 i hi
      rwa [getD_range hi, if_pos lo] at this
  refine serves_of (M := M) (A := fun t => [evalBitsW env t 32 rdata]) (q := fun t => [q t]) c rfl (fun t ht => ?_) fun t ht => ?_
  · refine ⟨_, mem_takes.mpr ⟨q t, evalBitsW env (t + 1) 32 rdata, rfl, fun a ha yes => ?_, rfl⟩, by simp [next, ht]⟩
    have e : a = (q t).addr := by
      simp only [Request.loads] at ha
      split at ha <;> simp_all
    subst e
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨h, hh, i, hi, lo, e, -⟩ := split k hk
    obtain ⟨m, s, r⟩ := inv h hh
    rw [word_bit hk, e, r t i hi lo, if_pos ht, ← s t _ (real _ yes) i hi lo, same _ (real _ yes)]
  · refine ⟨by simp [next, ht], ?_⟩
    congr 1
    apply BitVec.eq_of_getLsbD_eq
    intro k hk
    obtain ⟨h, hh, i, hi, lo, e, -⟩ := split k hk
    obtain ⟨m, s, r⟩ := inv h hh
    rw [word_bit hk, word_bit hk, e, r t i hi lo, ht]
    rfl

/-- The memory of the first 4 KB. -/
theorem dataMemory_serves {init : Mem} {h : Handshake} {addr wdata sel rdata : List Bit} {we : Bit} (c : ∀ c ∈ h.cells clk n, c.Holds env)
    (g : ∀ c ∈ writeGate addr we (n + 2), c.Holds env)
    (b : ∀ b ∈ dataMemory init clk addr wdata sel rdata (.net n) (.net (n + 8)) (n + 10), b.Holds env) :
    let q := fun t => (⟨evalBitsW env t 32 addr, evalBitsW env t 32 wdata, evalBitsW env t 4 sel, evalBit env t we⟩ : DMemReq)
    Serves init (fun t => if evalBit env t h.valid && evalBit env t h.ready then [q t] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then [evalBitsW env t 32 rdata] else []) inside :=
  dataMemory_places (on := .net (n + 8)) c (fun t => by simpa using writeGate_runs g t) (fun a ha => by simp [inside] at ha ⊢; omega) (fun _ => id) b

/-- The place of an address in a memory that repeats every 4 KB. -/
def around (a : Word) : Word := BitVec.ofNat 32 (4 * (a.toNat / 4 % 1024))

theorem around_inside {a : Word} : inside (around a) = true ∧ a.toNat / 4 % 1024 = (around a).toNat / 4 := by
  simp only [inside, around, BitVec.toNat_ofNat, decide_eq_true_eq]
  omega

/-- **Without a check of the address, the memory repeats every 4 KB**, and all loads are exact. -/
theorem dataMemory_repeats {init : Mem} {h : Handshake} {addr wdata sel rdata : List Bit} {we : Bit} {m : Nat} (c : ∀ c ∈ h.cells clk n, c.Holds env)
    (b : ∀ b ∈ dataMemory init clk addr wdata sel rdata (.net n) we m, b.Holds env) :
    let q := fun t => (⟨evalBitsW env t 32 addr, evalBitsW env t 32 wdata, evalBitsW env t 4 sel, evalBit env t we⟩ : DMemReq)
    Serves init (fun t => if evalBit env t h.valid && evalBit env t h.ready then [q t] else [])
      (fun t => if evalBit env t h.respValid && evalBit env t h.respReady then [evalBitsW env t 32 rdata] else []) (cut := around) :=
  dataMemory_places c (fun t => by simp [around_inside]) (fun _ _ => around_inside.2) (fun _ _ => around_inside.1) b

end

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.program_serves
#print axioms Graphiti.AtomicActions.Rv32.dataMemory_serves
#print axioms Graphiti.AtomicActions.Rv32.dataMemory_repeats
