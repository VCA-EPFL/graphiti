/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.Rules
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Slots

/-!
# A circuit for the last queue

What is left to do, in two places.  A load is refused while one of them has a store to the
same address.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- The devices have the addresses from `0x80000000` on. -/
def mmio (a : Word) : Bool := a.getLsbD 31

/-- Bit 0 says if this is a request; then the request, and where its answer goes.  A write
has its value in the place of the data to store. -/
def todoOf (b : BitVec 80) : Todo :=
  if b.getLsbD 0 then .mem (reqOf (b.extractLsb' 1 69))
    ⟨b.extractLsb' 70 5, b.extractLsb' 75 3, b.extractLsb' 78 2⟩
  else .write (b.extractLsb' 70 5) (b.extractLsb' 33 32)

namespace Todos

structure Wires where
  (enqValid : BitVec 1) (enqReady : BitVec 1) (enqData : BitVec 80)
  (deqValid : BitVec 1) (deqReady : BitVec 1) (firstReady : BitVec 1) (deqData : BitVec 80)

/-- `deq` and `first` show the same value. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("enq_valid", .input, 1), ("enq_ready", .output, 1),
    ("enq_data", .input, 80), ("deq_valid", .output, 1), ("deq_ready", .input, 1),
    ("first_ready", .input, 1), ("deq_data", .output, 80)]
  clock := "clk"
  read r := ⟨r "enq_valid" 1, r "enq_ready" 1, r "enq_data" 80, r "deq_valid" 1, r "deq_ready" 1,
    r "first_ready" 1, r "deq_data" 80⟩
  ins := [⟨port "e" "enq", Todo, Wires.enqValid, Wires.enqReady, fun v => todoOf v.enqData⟩]
  outs := [⟨port "e" "deq", Todo, Wires.deqValid, Wires.deqReady, fun v => todoOf v.deqData⟩,
    ⟨port "e" "first", Todo, Wires.deqValid, Wires.firstReady, fun v => todoOf v.deqData⟩]

theorem pins_fit : pins.Fits (todos mmio "e") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.out (port "e" "first"), .out (port "e" "deq"), .inp (port "e" "enq")]

/-- An early load. -/
def early (b : BitVec 80) : Bool := b.getLsbD 0 && !b.getLsbD 69 && !b.getLsbD 32

/-- `x`, which is older, is a store to the address of `y`. -/
def hits (y x : BitVec 80) : Bool :=
  (x.getLsbD 0 && x.getLsbD 69) && x.extractLsb' 1 32 == y.extractLsb' 1 32

theorem passes {x y : BitVec 80} (h : early y → hits y x = false) :
    (todoOf x).Passes mmio (todoOf y) := by
  intro a
  have we : ∀ b : BitVec 80, (b.extractLsb' 1 69).extractLsb' 68 1 = 1#1 ↔ b.getLsbD 69 := by
    intro b
    rw [← ofBool_eq_one]
    constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp
  have addr : ∀ b : BitVec 80, (b.extractLsb' 1 69).extractLsb' 0 32 = b.extractLsb' 1 32 := by
    intro b
    apply BitVec.eq_of_getLsbD_eq
    simp
    grind
  simp only [early, hits] at h
  simp only [todoOf]
  split <;> split <;> simp_all only [Todo.loads, Todo.stores, reqOf, mmio] <;> simp
  grind

def machine : Machine Wires (List (BitVec 80)) where
  start q := q = []
  wires q v := q.length ≤ 2 ∧ v.deqValid = .ofBool (decide (0 < q.length)) ∧
    (∀ x, q[0]? = some x → v.deqData = x) ∧
    (v.enqReady = 1#1 → q.length < 2 ∧ ∀ x ∈ q, early v.enqData → hits v.enqData x = false)
  next q v := left' v q ++ if v.enqValid = 1#1 ∧ v.enqReady = 1#1 then [v.enqData] else []
where left' v q := if v.deqReady = 1#1 then q.tail else q

theorem machine_obeys : machine.Obeys (todos mmio "e") (.line order) pins
    fun q s => s = q.map todoOf :=
  .of_line (fun v => [⟨v.deqValid, v.firstReady, .out (port "e" "first") ⟨_, todoOf v.deqData⟩⟩,
      ⟨v.deqValid, v.deqReady, .out (port "e" "deq") ⟨_, todoOf v.deqData⟩⟩,
      ⟨v.enqReady, v.enqValid, .inp (port "e" "enq") ⟨_, todoOf v.enqData⟩⟩])
    (fun _ => rfl) (by decide) (fun _ => .swap _ _ _) (.swap _ _ _)
    (fun r (hr : r = []) => ⟨[], rfl, by simp [hr]⟩) (by
      rintro q v _ ⟨-, h₁, h₂, h₃⟩ rfl
      refine ⟨_, ?_, rfl⟩
      have pass : v.enqReady = 1#1 → ∀ x ∈ q, (todoOf x).Passes mmio (todoOf v.enqData) :=
        fun h x hx => passes ((h₃ h).2 x hx)
      cases q <;> by_cases hd : v.deqReady = 1#1 <;> by_cases hf : v.firstReady = 1#1 <;>
        by_cases he : v.enqValid = 1#1 <;> by_cases hr : v.enqReady = 1#1 <;>
        simp_all [Offer.shown, machine, machine.left'])

/-- Two places, from net 1000 on. -/
abbrev slots : Slots := ⟨"e", 2, 80, 1000⟩

/-- `z` says if place `i` has a store to the address of the new value. -/
def compare (i z : Nat) : List Cell := [
  ⟨s!"same{i}", .binary .eq false false 32 32 1 (bus 32 (slots.data i + 1)) (bus 32 101) [.net (z + 1)]⟩,
  ⟨s!"store{i}", .binary .and false false 1 1 1 [.net (slots.data i)] [.net (slots.data i + 69)]
    [.net (z + 2)]⟩,
  ⟨s!"hit{i}", .binary .and false false 1 1 1 [.net (z + 2)] [.net (z + 1)] [.net (z + 3)]⟩,
  ⟨s!"stored{i}", .binary .and false false 1 1 1 [.net (slots.full i)] [.net (z + 3)] [.net z]⟩]

def rtl : YosysModule where
  name := "todos"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"enq_valid", .input, [.net 3]⟩,
    ⟨"enq_ready", .output, [.net 4]⟩, ⟨"enq_data", .input, bus 80 100⟩,
    ⟨"deq_valid", .output, [.net (slots.full 0)]⟩, ⟨"deq_ready", .input, [.net 6]⟩,
    ⟨"first_ready", .input, [.net 7]⟩, ⟨"deq_data", .output, bus 80 (slots.data 0)⟩]
  cells := slots.cells (.net 2) (.net 6) (.net 10) (bus 80 100) ++ (compare 0 20 ++ compare 1 30) ++ [
    ⟨"load", .unary .not false 1 1 [.net 169] [.net 11]⟩,
    ⟨"memory", .unary .not false 1 1 [.net 132] [.net 12]⟩,
    ⟨"request", .binary .and false false 1 1 1 [.net 100] [.net 11] [.net 13]⟩,
    ⟨"early", .binary .and false false 1 1 1 [.net 13] [.net 12] [.net 14]⟩,
    ⟨"stored", .binary .or false false 1 1 1 [.net 20] [.net 30] [.net 15]⟩,
    ⟨"blocked", .binary .and false false 1 1 1 [.net 14] [.net 15] [.net 16]⟩,
    ⟨"passes", .unary .not false 1 1 [.net 16] [.net 17]⟩,
    ⟨"room", .unary .not false 1 1 [.net (slots.full 1)] [.net 18]⟩,
    ⟨"enq_ready", .binary .and false false 1 1 1 [.net 18] [.net 17] [.net 4]⟩,
    ⟨"enqs", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 10]⟩]
  inits := slots.inits
  netnames := []

section

variable {env : NetEnv} {t lo : Nat}

theorem bit (k : Nat) (h : k < 80 := by omega) : evalBitsW env t 1 [.net (lo + k)] =
    .ofBool ((evalBitsW env t 80 (bus 80 lo)).getLsbD k) := bus_bit k h

theorem addr : evalBitsW env t 32 (bus 32 (lo + 1)) =
    (evalBitsW env t 80 (bus 80 lo)).extractLsb' 1 32 := bus_part 1 (by omega)

theorem compare_eq {i z} (h : ∀ c ∈ compare i z, cellValid env c) : evalBitsW env t 1 [.net z] =
    evalBitsW env t 1 [.net (slots.full i)] &&& .ofBool (hits (evalBitsW env t 80 (bus 80 100))
      (evalBitsW env t 80 (bus 80 (slots.data i)))) := by
  gates [compare] at h
  have first := bit (env := env) (t := t) (lo := slots.data i) 0
  rw [Nat.add_zero] at first
  simp only [h, hits, addr (lo := 100), addr (lo := slots.data i), bit (lo := slots.data i) 69,
    first, BitVec.ofBool_and_ofBool]

/-- What the queue accepts. -/
theorem ready {q : List (BitVec 80)} (hv : rtl.valid env)
    (hq : slots.Shows env t slots.full slots.data q) (on : evalBitsW env t 1 [.net 4] = 1#1) :
    q.length < 2 ∧ ∀ x ∈ q, early (evalBitsW env t 80 (bus 80 100)) →
      hits (evalBitsW env t 80 (bus 80 100)) x = false := by
  have h := hv.2
  simp only [rtl, List.forall_mem_append] at h
  obtain ⟨⟨-, h₀, h₁⟩, h⟩ := h
  gates [compare_eq h₀, compare_eq h₁] at h
  have d₀ := hq.data 0
  have first : evalBitsW env t 1 [.net 100] = _ := bit (lo := 100) 0
  simp only [h, first, bit (lo := 100) 69, bit (lo := 100) 32,
    hq.full 0 (by decide), hq.full 1 (by decide), BitVec.not_ofBool, BitVec.ofBool_and_ofBool,
    BitVec.ofBool_or_ofBool, ofBool_eq_one] at on
  clear h h₀ h₁ hq hv first
  generalize evalBitsW env t 80 (bus 80 100) = x at *
  generalize evalBitsW env t 80 (bus 80 (slots.data 0)) = y at *
  generalize evalBitsW env t 80 (bus 80 (slots.data 1)) = z at *
  match q with
  | [] => simp
  | [_] => simp_all [early]; grind
  | _ :: _ :: _ => simp at on

end

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h := hv.2
  simp only [rtl, List.forall_mem_append] at h
  obtain ⟨⟨hs, -⟩, h⟩ := h
  obtain ⟨q, h0, hq⟩ := Slots.runs hs hv.1
  gates [] at h
  refine ⟨q, h0, fun t => ?_⟩
  obtain ⟨now, -, next⟩ := hq t
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 80 (bus 80 100), evalBitsW env t 1 [.net (slots.full 0)],
      evalBitsW env t 1 [.net 6], evalBitsW env t 1 [.net 7],
      evalBitsW env t 80 (bus 80 (slots.data 0))⟩ := rfl
  have enqs := h.2.2.2.2.2.2.2.2.2 t
  rw [ports]
  refine ⟨⟨now.length, now.full 0 (by decide), now.data 0, ready hv now⟩, ?_⟩
  rw [next, List.take_of_length_le] <;> simp only [machine, machine.left', enqs, bit_and_eq_one]
  have := ready hv now
  have := now.length
  simp only [Slots.left, List.length_append]
  split <;> split <;> simp <;> grind

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (todos mmio "e") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Todos

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Todos.rtl_tracks
