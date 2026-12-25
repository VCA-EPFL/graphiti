/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Decode
import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Execute

/-!
# The commit stage

From the oldest thing to do and the word that `x` keeps for it: the value to write, and what to send
to a memory.

A shift ends here, with the shifts by 4 and 8 and then those by 1 and 2: two choices out of four words.
A word that is known already goes the same way, and moves by 0.
-/

namespace Graphiti.AtomicActions.Rv32.Commit

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Datapath (answer todo loaded shiftBits shift_eq loaded_eq)

/-! ## The nets -/

/-- The oldest value in `e`, in the order of `todoOf`.  `funct3` and the low bits of the address are
where `Datapath.loads` reads them. -/
def top := 7350
def topBits : List Bit := bus 31 top ++ (bus 3 (todo + 37) ++ (bus 2 (todo + 40) ++ bus 8 (top + 36)))

/-- "It is for a device": bit 31 of the address. -/
def dev := top + 30
def isSt := top + 36

/-- The word that `x` keeps, the answer of the memory, and the one of a device. -/
def kept := 7500
def fromMemory := 7700
def fromDevice := 7800

/-- What to store, and in which bytes; the bytes that a load in the execute stage asks for. -/
def data := 7900
def lane := 7940
def loadLane := 7944

/-- Inner nets. -/
def m := 10600

/-! ## The gates -/

/-- The word on `bus 32 a`, moved by `k` places. -/
def moved (a k : Nat) : List Bit := bus (32 - k) (a + k) ++ List.replicate k (.net (top + 42))

def shifts : List Cell := open Gate in [
  mux 32 (bus 32 kept) (moved kept 4) (top + 40) m,
  mux 32 (moved kept 8) (moved kept 12) (top + 40) (m + 40),
  mux 32 (bus 32 m) (bus 32 (m + 40)) (top + 41) (m + 80),
  mux 32 (bus 32 (m + 80)) (moved (m + 80) 1) (top + 38) (m + 120),
  mux 32 (moved (m + 80) 2) (moved (m + 80) 3) (top + 38) (m + 160),
  mux 32 (bus 32 (m + 120)) (bus 32 (m + 160)) (top + 39) (m + 200),
  mux 32 (bus 32 (m + 200)) (bus 32 (m + 200)).reverse (top + 37) (m + 240),
  mux 32 (bus 32 loaded) (bus 32 (m + 240)) top Decode.writing]

/-- The bytes for `funct3` on `bus 3 f` and the low bits of the address on `bus 2 off`. -/
def bytes (f off n z : Nat) : List Cell := open Gate in [
  mux 4 (constBits 4 1) (constBits 4 3) f n,
  ⟨s!"lanes{z}", .binary .shl false false 4 2 4 (bus 4 n) (bus 2 off) (bus 4 (n + 4))⟩,
  mux 4 (bus 4 (n + 4)) (constBits 4 15) (f + 1) z]

def cells : List Cell :=
  shifts ++ Datapath.loads ++ bytes (todo + 37) (todo + 40) (m + 280) lane ++
    bytes (Execute.d + 256) Execute.result (m + 290) loadLane ++ open Gate in [
    mux 32 (bus 32 fromMemory) (bus 32 fromDevice) dev answer,
    shiftBits (todo + 40) (todo + 37) (m + 300),
    ⟨"store_data", .binary .shl false false 32 5 32 (bus 32 kept) (bus 5 (m + 300)) (bus 32 data)⟩]

/-! ## What they compute -/

/-- A part of `lastShift`. -/
def move (x : BitVec 1) (n : Nat) (w : Word) : Word := (BitVec.signExtend 48 (x ++ w) >>> n).extractLsb' 0 32

theorem move_bit {x : BitVec 1} {n k : Nat} {w : Word} (hn : n < 16) (hk : k < 32) :
    (move x n w).getLsbD k = if n + k < 32 then w.getLsbD (n + k) else x.getLsbD 0 := by
  simp only [move, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_signExtend,
    BitVec.msb_eq_getLsbD_last, bit33]
  grind

theorem move_move {x : BitVec 1} {n k : Nat} {w : Word} (h : n + k < 16) : move x n (move x k w) = move x (n + k) w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [move_bit (by omega) hi, move_bit h hi]
  by_cases h' : n + i < 32
  · rw [ite_eq_left h', move_bit (by omega) h']
    grind
  · grind

theorem move_zero {x : BitVec 1} {w : Word} : move x 0 w = w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [move_bit (by omega) hi]
  simp [hi]

section

variable {env : NetEnv} {t : Nat}

theorem moved_eq {a k : Nat} (hk : k < 16) : evalBitsW env t 32 (moved a k) =
    move (evalBitsW env t 1 [.net (top + 42)]) k (evalBitsW env t 32 (bus 32 a)) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [move_bit hk hi, evalBitsW_getLsbD, evalBitsW_getLsbD, evalBitsW_getLsbD]
  have : i < 32 - k ↔ k + i < 32 := by omega
  have len : i < 32 - k + k := by omega
  by_cases h : k + i < 32 <;> simp [moved, bus, List.getElem_append, this, h, hi, len, Nat.add_assoc]

/-- Two choices out of four. -/
theorem amount_eq {x : BitVec 1} {n : BitVec 4} {w : Word} :
    let y := if n.getLsbD 3 then if n.getLsbD 2 then move x 12 w else move x 8 w else
      if n.getLsbD 2 then move x 4 w else w
    (if n.getLsbD 1 then if n.getLsbD 0 then move x 3 y else move x 2 y else
      if n.getLsbD 0 then move x 1 y else y) = move x n.toNat w := by
  have : ∀ n : BitVec 4, n.toNat = (if n.getLsbD 1 then if n.getLsbD 0 then 3 else 2 else if n.getLsbD 0 then 1 else 0) +
      if n.getLsbD 3 then if n.getLsbD 2 then 12 else 8 else if n.getLsbD 2 then 4 else 0 := by decide
  rw [this n]
  cases n.getLsbD 0 <;> cases n.getLsbD 1 <;> cases n.getLsbD 2 <;> cases n.getLsbD 3 <;>
    simp [move_move, move_zero]

theorem bytes_eq {f off n z : Nat} (h : ∀ c ∈ bytes f off n z, cellValid env c) : evalBitsW env t 4 (bus 4 z) =
    lanes (evalBitsW env t 3 (bus 3 f)) (evalBitsW env t 2 (bus 2 off)) := by
  gates! [bytes] at h
  have b₀ : evalBitsW env t 1 [.net f] = _ := bus_bit (w := 3) 0 (by omega)
  have b₁ : evalBitsW env t 1 [.net (f + 1)] = _ := bus_bit (w := 3) (lo := f) 1 (by omega)
  simp only [h, b₀, b₁, lanes, ofBool_eq_one]

end

variable {env : NetEnv} (h : ∀ c ∈ cells, cellValid env c) (t : Nat)
include h

/-- **The value to write.** -/
theorem writing_eq : evalBitsW env t 32 (bus 32 Decode.writing) = if evalBitsW env t 1 [.net top] = 1#1 then
      lastShift (evalBitsW env t 1 [.net (top + 37)]) (evalBitsW env t 1 [.net (top + 42)])
        (evalBitsW env t 4 (bus 4 (top + 38))) (evalBitsW env t 32 (bus 32 kept))
    else Dest.value ⟨evalBitsW env t 3 (bus 3 (todo + 37)), evalBitsW env t 2 (bus 2 (todo + 40))⟩
      (if evalBitsW env t 1 [.net dev] = 1#1 then evalBitsW env t 32 (bus 32 fromDevice)
        else evalBitsW env t 32 (bus 32 fromMemory)) := by
  have l := loaded_eq (fun c hc => h c (by simp [cells, hc])) t ⟨0#32, 0#5,
    evalBitsW env t 3 (bus 3 (todo + 37)), evalBitsW env t 2 (bus 2 (todo + 40))⟩ rfl rfl
  have a := h (Gate.mux 32 (bus 32 fromMemory) (bus 32 fromDevice) dev answer) (by simp [cells])
  have h : ∀ c ∈ shifts, cellValid env c := fun c hc => h c (by simp [cells, hc])
  gates! [shifts, moved_eq, Nat.reduceLT, Alu.reverse_eq] at h
  gates! [] at a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := h
  have b := fun k hk => bus_bit (env := env) (t := t) (w := 4) (lo := top + 38) k hk
  have b₀ : evalBitsW env t 1 [.net (top + 38)] = _ := b 0 (by omega)
  have b₁ : evalBitsW env t 1 [.net (top + 39)] = _ := b 1 (by omega)
  have b₂ : evalBitsW env t 1 [.net (top + 40)] = _ := b 2 (by omega)
  have b₃ : evalBitsW env t 1 [.net (top + 41)] = _ := b 3 (by omega)
  dsimp only at l
  rw [h₈, l, a, h₇, h₆, h₅, h₄, h₃, h₂, h₁, b₀, b₁, b₂, b₃]
  simp only [ofBool_eq_one]
  rw [amount_eq]
  rfl

theorem data_eq : evalBitsW env t 32 (bus 32 data) = evalBitsW env t 32 (bus 32 kept) <<<
    (shift (evalBitsW env t 3 (bus 3 (todo + 37))) (evalBitsW env t 2 (bus 2 (todo + 40)))).toNat := by
  have s := shift_eq (t := t) (h (shiftBits (todo + 40) (todo + 37) (m + 300)) (by simp [cells]))
  have d := h ⟨"store_data", .binary .shl false false 32 5 32 (bus 32 kept) (bus 5 (m + 300)) (bus 32 data)⟩
    (by simp [cells])
  gates [] at d
  rw [d, s]

theorem lane_eq : evalBitsW env t 4 (bus 4 lane) =
    lanes (evalBitsW env t 3 (bus 3 (todo + 37))) (evalBitsW env t 2 (bus 2 (todo + 40))) :=
  bytes_eq (n := m + 280) fun c hc => h c (by simp [cells, hc])

theorem loadLane_eq : evalBitsW env t 4 (bus 4 loadLane) = lanes (evalBitsW env t 3 (bus 3 (Execute.d + 256)))
    (evalBitsW env t 2 (bus 2 Execute.result)) :=
  bytes_eq (n := m + 290) fun c hc => h c (by simp [cells, hc])

omit h in
/-- The oldest thing to do. -/
theorem top_eq : todoOf (evalBitsW env t 44 topBits) =
    let mem := memOf (evalBitsW env t 30 (bus 30 (top + 1))) (evalBitsW env t 3 (bus 3 (todo + 37)))
      (evalBitsW env t 2 (bus 2 (todo + 40)))
    if evalBitsW env t 1 [.net (top + 43)] = 1#1 then mem 0#1 else if evalBitsW env t 1 [.net isSt] = 1#1 then mem 1#1
    else .done (lastShift (evalBitsW env t 1 [.net (top + 37)]) (evalBitsW env t 1 [.net (top + 42)])
      (evalBitsW env t 4 (bus 4 (top + 38)))) := by
  simp only [todoOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

end Graphiti.AtomicActions.Rv32.Commit

#print axioms Graphiti.AtomicActions.Rv32.Commit.writing_eq
#print axioms Graphiti.AtomicActions.Rv32.Commit.top_eq
