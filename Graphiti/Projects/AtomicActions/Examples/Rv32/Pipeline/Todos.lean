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
compare addresses that are computed late in the cycle.  "There is a store" is a register, so
that this does not take time either.
-/

namespace Graphiti.AtomicActions.Rv32

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- The devices have the addresses from `0x80000000` on. -/
def mmio (a : Word) : Bool := a.getLsbD 31

/-- The end of a shift: by `n` places to the right, `x` comes in at the top, and `turn` says that
the bits are in the wrong order. -/
def lastShift (turn x : BitVec 1) (n : BitVec 4) (w : Word) : Word :=
  let z := (BitVec.signExtend 48 (x ++ w) >>> n.toNat).extractLsb' 0 32
  if turn = 1#1 then z.reverse else z

/-- What a request to the memory needs: bits 2 to 31 of the address, `funct3`, the low bits of the
address, and if it is a store.  The data are not there. -/
def memOf (addr : BitVec 30) (f3 : BitVec 3) (off : BitVec 2) (st : BitVec 1) : Todo :=
  .mem ⟨addr ++ 0#2, 0#32, lanes f3 off, st = 1#1⟩ ⟨f3, off⟩

/-- The bits of a request (0 to 35), "it is a store" (36), a shift to finish (37 to 42), and "it is a
load" (43). -/
def todoOf (b : BitVec 44) : Todo :=
  let mem := memOf (b.extractLsb' 1 30) (b.extractLsb' 31 3) (b.extractLsb' 34 2)
  if b.extractLsb' 43 1 = 1#1 then mem 0#1 else if b.extractLsb' 36 1 = 1#1 then mem 1#1
  else .done (lastShift (b.extractLsb' 37 1) (b.extractLsb' 42 1) (b.extractLsb' 38 4))

/-- Bit 0 says that there is no request.  This follows from the bits 36 and 43, but it is better to
know it early. -/
def TodoOk (b : BitVec 44) : Prop := b.extractLsb' 0 1 = ~~~(b.extractLsb' 43 1 ||| b.extractLsb' 36 1) ∧
  b.extractLsb' 43 1 &&& b.extractLsb' 36 1 = 0#1

namespace Todos

structure Wires where
  (enqValid : BitVec 1) (enqReady : BitVec 1) (enqData : BitVec 44)
  (deqValid : BitVec 1) (deqReady : BitVec 1) (firstReady : BitVec 1) (deqData : BitVec 44)

/-- `deq` and `first` show the same value. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("enq_valid", .input, 1), ("enq_ready", .output, 1),
    ("enq_data", .input, 44), ("deq_valid", .output, 1), ("deq_ready", .input, 1),
    ("first_ready", .input, 1), ("deq_data", .output, 44)]
  clock := "clk"
  read r := ⟨r "enq_valid" 1, r "enq_ready" 1, r "enq_data" 44, r "deq_valid" 1, r "deq_ready" 1,
    r "first_ready" 1, r "deq_data" 44⟩
  ins := [⟨port "e" "enq", Todo, Wires.enqValid, Wires.enqReady, fun v => todoOf v.enqData⟩]
  outs := [⟨port "e" "deq", Todo, Wires.deqValid, Wires.deqReady, fun v => todoOf v.deqData⟩,
    ⟨port "e" "first", Todo, Wires.deqValid, Wires.firstReady, fun v => todoOf v.deqData⟩]

theorem pins_fit : pins.Fits (todos mmio "e") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.out (port "e" "first"), .out (port "e" "deq"), .inp (port "e" "enq")]

def store (b : BitVec 44) : Bool := b.getLsbD 36

theorem bit_eq {w : Nat} {x : BitVec w} {k : Nat} : x.getLsbD k = decide (x.extractLsb' k 1 = 1#1) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, ← ofBool_eq_one]
  constructor <;> intro h <;> rw [← h] <;> apply BitVec.eq_of_getLsbD_eq <;> simp

theorem passes {x y : BitVec 44} (h : y.extractLsb' 43 1 = 1#1 → store x = false) :
    (todoOf x).Passes mmio (todoOf y) := by
  intro a
  simp only [store, bit_eq] at h
  simp only [todoOf, memOf]
  split <;> split <;> (try split) <;> (try split) <;> simp_all [Todo.loads, Todo.stores, early]

def machine : Machine Wires (List (BitVec 44)) where
  start q := q = []
  wires q v := q.length ≤ 3 ∧ v.deqValid = .ofBool (decide (0 < q.length)) ∧
    (∀ x, q[0]? = some x → v.deqData = x) ∧ (v.enqReady = 1#1 → q.length < 3 ∧
      ∀ x ∈ q, v.enqData.extractLsb' 43 1 = 1#1 → store x = false)
  next q v := (if v.deqReady = 1#1 then q.tail else q) ++
    if v.enqValid &&& v.enqReady = 1#1 then [v.enqData] else []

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
        simp_all [Offer.shown, machine, bit_and_eq_one])

/-- What holds for all values that come holds for those in the queue. -/
theorem kept {P : BitVec 44 → Prop} {q : Nat → List (BitVec 44)} {v : Nat → Wires}
    (hs : machine.start (q 0)) (hr : machine.Run q v)
    (h : ∀ t, (v t).enqValid = 1#1 → P (v t).enqData) (t : Nat) : ∀ x ∈ q t, P x := by
  induction t with
  | zero => simp_all [machine]
  | succ t ih =>
    rw [(hr t).2]
    simp only [machine, bit_and_eq_one]
    grind [List.mem_of_mem_tail]

/-! ## The netlist

Net 20 is the register "there is a store". -/

/-- Three places, from net 1000 on. -/
abbrev slots : Slots := ⟨"e", 3, 44, 1000⟩

def rtl : YosysModule where
  name := "todos"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"enq_valid", .input, [.net 3]⟩,
    ⟨"enq_ready", .output, [.net 4]⟩, ⟨"enq_data", .input, bus 44 100⟩,
    ⟨"deq_valid", .output, [.net (slots.full 0)]⟩, ⟨"deq_ready", .input, [.net 6]⟩,
    ⟨"first_ready", .input, [.net 7]⟩, ⟨"deq_data", .output, bus 44 (slots.data 0)⟩]
  cells := slots.cells (.net 2) (.net 6) (.net 10) (bus 44 100) ++
    slots.flags "store" 30 (.net 2) (.net 6) (.net 136) ++ open Gate in [
    all [10, 136] 21, any [33, 34, 35, 21] 22, reg 1 [.net 22] 20,
    all [143, 20] 11, not 11 12, not (slots.full 2) 13, all [13, 12] 4, all [3, 4] 10]
  inits := (20, false) :: ((List.range 3).map (fun i => (30 + i, false)) ++ slots.inits)
  netnames := []

theorem any_three {T : Type} {p : T → Bool} : ∀ {l : List T}, l.length ≤ 3 →
    l.any p = (l[0]?.any p || (l[1]?.any p || l[2]?.any p))
  | [], _ | [_], _ | [_, _], _ | [_, _, _], _ => by simp
  | _ :: _ :: _ :: _ :: _, h => by simp at h

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h := hv.2
  simp only [rtl, Slots.cells, List.forall_mem_append] at h
  obtain ⟨⟨⟨hc, hd⟩, hf⟩, h⟩ := h
  obtain ⟨i₀, h0⟩ := List.forall_mem_cons.mp hv.1
  obtain ⟨i₁, h0⟩ := List.forall_mem_append.mp h0
  obtain ⟨q, q0, hq⟩ := Slots.runs hc (Slots.fill_fills hd) h0
  have flag := Slots.flags_show (p := store) hc hf
    (fun i hi => i₁ _ (List.mem_map_of_mem (List.mem_range.mpr hi))) q0 hq
    (fun t _ => bus_bit (w := 44) (lo := 100) 36 (by omega))
  gates! [] at h
  obtain ⟨new, any, reg, wait, go, room, ready, enq⟩ := h
  have three := fun t => (hq t).1.length
  have small : ∀ t, evalBitsW env t 1 [.net 10] = 1#1 → (q t).length < 3 := by
    intro t
    simp only [enq, ready, room, (hq t).1.full 2 (by simp), bit_and_eq_one, bit_not_eq_one]
    simp
    grind
  have next : ∀ t, q (t + 1) = (if evalBitsW env t 1 [.net 6] = 1#1 then (q t).tail else q t) ++
      if evalBitsW env t 1 [.net 10] = 1#1 then [evalBitsW env t 44 (bus 44 100)] else [] := by
    intro t
    rw [(hq t).2, List.take_of_length_le]
    have := small t
    have := three t
    simp only [Slots.left, List.length_append]
    split <;> split <;> simp <;> grind
  -- the register tells the truth
  have some : ∀ t, evalBitsW env t 1 [.net 20] = .ofBool ((q t).any store) := by
    intro t
    cases t with
    | zero => simp [evalBitsW_singleton, evalBit, i₀, q0]
    | succ t =>
      have m : ∀ i < 3, evalBitsW env t 1 [.net (33 + i)] =
          .ofBool ((Slots.left env t (.net 6) (q t))[i]?.any store) :=
        Slots.flags_moved hf (three t) (flag t)
      have l : (Slots.left env t (.net 6) (q t)).length ≤ 3 := by
        have := three t
        simp only [Slots.left]
        split <;> grind
      rw [reg, any, new, next, List.any_append, any_three l]
      rw [show evalBitsW env t 1 [.net 33] = _ from m 0 (by simp), m 1 (by simp), m 2 (by simp)]
      have b := bus_bit (env := env) (t := t) (w := 44) (lo := 100) 36 (by omega)
      rw [b]
      rcases bit_cases (evalBitsW env t 1 [.net 10]) with e | e <;>
        simp [e, BitVec.ofBool_or_ofBool, store, Bool.or_assoc]
  refine ⟨q, q0, fun t => ?_⟩
  obtain ⟨now, -⟩ := hq t
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 44 (bus 44 100), evalBitsW env t 1 [.net (slots.full 0)],
      evalBitsW env t 1 [.net 6], evalBitsW env t 1 [.net 7],
      evalBitsW env t 44 (bus 44 (slots.data 0))⟩ := rfl
  rw [ports]
  refine ⟨⟨three t, now.full 0 (by decide), now.data 0, fun on => ?_⟩, ?_⟩
  · have load : evalBitsW env t 1 [.net 143] = (evalBitsW env t 44 (bus 44 100)).extractLsb' 43 1 :=
      bus_part (w := 44) (n := 1) (lo := 100) 43 (by omega)
    simp only [ready, room, go, wait, some, load, now.full 2 (by simp), bit_and_eq_one, bit_not_eq_one] at on
    refine ⟨by grind [ofBool_eq_one], fun x hx hl => ?_⟩
    have hl : (evalBitsW env t 44 (bus 44 100)).extractLsb' 43 1 = 1#1 := hl
    rw [hl] at on
    simp at on
    grind
  · rw [next]
    simp only [machine, enq]

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (todos mmio "e") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Todos

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.Todos.rtl_tracks
