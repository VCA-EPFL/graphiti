/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.Rules
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Schedule
import Graphiti.Projects.AtomicActions.Lowering.Slots

/-!
# A circuit for the last queue

What is left to do, in three places.  A load is refused while one of them has a store.  The
design asks for less, that the store is not to the same address, but then the queue would
compare addresses that are computed late in the cycle.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- The devices have the addresses from `0x80000000` on. -/
def mmio (a : Word) : Bool := a.getLsbD 31

/-- Bit 0 says if this is a request; then the request, and which bytes of the answer to take. -/
def todoOf (b : BitVec 75) : Todo :=
  if b.getLsbD 0 then .mem (reqOf (b.extractLsb' 1 69)) ⟨b.extractLsb' 70 3, b.extractLsb' 73 2⟩
  else .done

namespace Todos

structure Wires where
  (enqValid : BitVec 1) (enqReady : BitVec 1) (enqData : BitVec 75)
  (deqValid : BitVec 1) (deqReady : BitVec 1) (firstReady : BitVec 1) (deqData : BitVec 75)

/-- `deq` and `first` show the same value. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("enq_valid", .input, 1), ("enq_ready", .output, 1),
    ("enq_data", .input, 75), ("deq_valid", .output, 1), ("deq_ready", .input, 1),
    ("first_ready", .input, 1), ("deq_data", .output, 75)]
  clock := "clk"
  read r := ⟨r "enq_valid" 1, r "enq_ready" 1, r "enq_data" 75, r "deq_valid" 1, r "deq_ready" 1,
    r "first_ready" 1, r "deq_data" 75⟩
  ins := [⟨port "e" "enq", Todo, Wires.enqValid, Wires.enqReady, fun v => todoOf v.enqData⟩]
  outs := [⟨port "e" "deq", Todo, Wires.deqValid, Wires.deqReady, fun v => todoOf v.deqData⟩,
    ⟨port "e" "first", Todo, Wires.deqValid, Wires.firstReady, fun v => todoOf v.deqData⟩]

theorem pins_fit : pins.Fits (todos mmio "e") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.out (port "e" "first"), .out (port "e" "deq"), .inp (port "e" "enq")]

def load (b : BitVec 75) : Bool := b.getLsbD 0 && !b.getLsbD 69

def store (b : BitVec 75) : Bool := b.getLsbD 0 && b.getLsbD 69

theorem passes {x y : BitVec 75} (h : load y → store x = false) :
    (todoOf x).Passes mmio (todoOf y) := by
  intro a
  have we : ∀ b : BitVec 75, (b.extractLsb' 1 69).extractLsb' 68 1 = 1#1 ↔ b.getLsbD 69 := by
    intro b
    rw [← ofBool_eq_one]
    constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp
  simp only [load, store] at h
  simp only [todoOf]
  split <;> split <;> simp_all [Todo.loads, Todo.stores, reqOf, early]

def machine : Machine Wires (List (BitVec 75)) where
  start q := q = []
  wires q v := q.length ≤ 3 ∧ v.deqValid = .ofBool (decide (0 < q.length)) ∧
    (∀ x, q[0]? = some x → v.deqData = x) ∧
    (v.enqReady = 1#1 → q.length < 3 ∧ ∀ x ∈ q, load v.enqData → store x = false)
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

/-- Three places, from net 1000 on. -/
abbrev slots : Slots := ⟨"e", 3, 75, 1000⟩

/-- Net `20 + i` says if place `i` has a store. -/
def isStore (i : Nat) : Cell := ⟨s!"store{i}", .unary .reduceAnd false 3 1
  [.net (slots.full i), .net (slots.data i), .net (slots.data i + 69)] [.net (20 + i)]⟩

def rtl : YosysModule where
  name := "todos"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"enq_valid", .input, [.net 3]⟩,
    ⟨"enq_ready", .output, [.net 4]⟩, ⟨"enq_data", .input, bus 75 100⟩,
    ⟨"deq_valid", .output, [.net (slots.full 0)]⟩, ⟨"deq_ready", .input, [.net 6]⟩,
    ⟨"first_ready", .input, [.net 7]⟩, ⟨"deq_data", .output, bus 75 (slots.data 0)⟩]
  cells := slots.cells (.net 2) (.net 6) (.net 10) (bus 75 100) ++ [isStore 0, isStore 1, isStore 2,
    ⟨"store", .unary .reduceOr false 3 1 [.net 20, .net 21, .net 22] [.net 15]⟩,
    ⟨"no_store", .unary .not false 1 1 [.net 169] [.net 11]⟩,
    ⟨"blocked", .unary .reduceAnd false 3 1 [.net 100, .net 11, .net 15] [.net 16]⟩,
    ⟨"passes", .unary .not false 1 1 [.net 16] [.net 17]⟩,
    ⟨"room", .unary .not false 1 1 [.net (slots.full 2)] [.net 18]⟩,
    ⟨"enq_ready", .binary .and false false 1 1 1 [.net 18] [.net 17] [.net 4]⟩,
    ⟨"enqs", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 10]⟩]
  inits := slots.inits
  netnames := []

theorem bit {env : NetEnv} {t lo : Nat} (k : Nat) (h : k < 75 := by omega) :
    evalBitsW env t 1 [.net (lo + k)] = .ofBool ((evalBitsW env t 75 (bus 75 lo)).getLsbD k) :=
  bus_bit k h

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h := hv.2
  simp only [rtl, List.forall_mem_append] at h
  obtain ⟨hs, h⟩ := h
  obtain ⟨q, h0, hq⟩ := Slots.runs hs hv.1
  gates [isStore, all_cons, any_cons, all_nil, any_nil, List.length_cons, List.length_nil,
    Nat.reduceAdd] at h
  refine ⟨q, h0, fun t => ?_⟩
  obtain ⟨now, -, next⟩ := hq t
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 75 (bus 75 100), evalBitsW env t 1 [.net (slots.full 0)],
      evalBitsW env t 1 [.net 6], evalBitsW env t 1 [.net 7],
      evalBitsW env t 75 (bus 75 (slots.data 0))⟩ := rfl
  have len : (q t).length ≤ 3 := now.length
  -- what the queue accepts
  have ready : evalBitsW env t 1 [.net 4] = 1#1 → (q t).length < 3 ∧
      ∀ x ∈ q t, load (evalBitsW env t 75 (bus 75 100)) → store x = false := by
    have first : ∀ lo, evalBitsW env t 1 [.net lo] = _ := fun lo => bit (lo := lo) 0
    simp only [h, first 100, bit (lo := 100) 69, first (slots.data _), bit (lo := slots.data _) 69,
      now.full _ (show 0 < 3 by decide), now.full _ (show 1 < 3 by decide),
      now.full _ (show 2 < 3 by decide), BitVec.not_ofBool, BitVec.ofBool_and_ofBool,
      BitVec.ofBool_or_ofBool, ofBool_eq_one, bit_and_one, BitVec.or_zero]
    refine fun on => ⟨by simp at on; omega, fun x hx hl => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have d := now.data i _ (List.getElem?_eq_getElem hi)
    rw [← d]
    clear hv hs h hq now next ports first d hx
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    generalize evalBitsW env t 75 (bus 75 100) = y at *
    generalize (q t).length = n at *
    simp only [load, store] at hl ⊢
    rcases this with rfl | rfl | rfl <;>
      generalize evalBitsW env t 75 (bus 75 (slots.data 0)) = a at * <;>
      generalize evalBitsW env t 75 (bus 75 (slots.data 1)) = b at * <;>
      generalize evalBitsW env t 75 (bus 75 (slots.data 2)) = c at * <;>
      simp only [hi, decide_true, Bool.true_and, Bool.not_eq_true', Bool.and_eq_true] at * <;> grind
  have enqs := h.2.2.2.2.2.2.2.2.2 t
  rw [ports]
  refine ⟨⟨len, now.full 0 (by decide), now.data 0, ready⟩, ?_⟩
  rw [next, List.take_of_length_le] <;> simp only [machine, machine.left', enqs, bit_and_eq_one]
  simp only [Slots.left, List.length_append]
  split <;> split <;> simp <;> grind

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (todos mmio "e") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Todos

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Todos.rtl_tracks
