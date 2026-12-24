/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.RegisterFile
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Slots

/-!
# A circuit for the registers and their scoreboard

The memory of `RegisterFile.lean`, and the last three registers announced.  `wr` comes before
`rd`: a read in the cycle of a write sees the new word, and does not wait for it.
-/

namespace Graphiti.AtomicActions.Rv32.Board

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open RegisterFile (view read_view write_view)

structure Wires where
  (rdValid : BitVec 1) (rdReady : BitVec 1) (addr1 addr2 dst : BitVec 5) (data1 data2 : Word)
  (wrValid : BitVec 1) (wrReady : BitVec 1) (wrAddr : BitVec 5) (wrData : Word)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("rd_valid", .output, 1), ("rd_ready", .input, 1),
    ("rd_addr1", .input, 5), ("rd_addr2", .input, 5), ("rd_dst", .input, 5),
    ("rd_data1", .output, 32), ("rd_data2", .output, 32), ("wr_valid", .input, 1),
    ("wr_ready", .output, 1), ("wr_addr", .input, 5), ("wr_data", .input, 32)]
  clock := "clk"
  read r := ⟨r "rd_valid" 1, r "rd_ready" 1, r "rd_addr1" 5, r "rd_addr2" 5, r "rd_dst" 5,
    r "rd_data1" 32, r "rd_data2" 32, r "wr_valid" 1, r "wr_ready" 1, r "wr_addr" 5, r "wr_data" 32⟩
  ins := [⟨port "x" "wr", BitVec 5 × Word, Wires.wrValid, Wires.wrReady,
    fun v => (v.wrAddr, v.wrData)⟩]
  outs := [⟨port "x" "rd", Issue, Wires.rdValid, Wires.rdReady,
    fun v => ((v.addr1, v.addr2, v.dst), v.data1, v.data2)⟩]

theorem pins_fit : pins.Fits (boardRegs "x") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) := [.inp (port "x" "wr"), .out (port "x" "rd")]

/-- The memory once `wr` is done. -/
def look (f : BitVec 5 → Word) (v : Wires) : BitVec 5 → Word := fun a =>
  if (v.wrValid = 1#1 ∧ v.wrReady = 1#1) ∧ a = v.wrAddr then v.wrData else f a

/-- The registers announced, once `wr` is done. -/
def left (q : List (BitVec 5)) (v : Wires) : List (BitVec 5) :=
  if v.wrValid = 1#1 ∧ v.wrReady = 1#1 then q.tail else q

def machine : Machine Wires ((BitVec 5 → Word) × List (BitVec 5)) where
  start r := r.2 = []
  wires r v := (v.wrReady = 1#1 → 0 < r.2.length) ∧
    v.data1 = readReg (view (look r.1 v)) v.addr1 ∧ v.data2 = readReg (view (look r.1 v)) v.addr2 ∧
    (v.rdValid = 1#1 → ∀ d ∈ left r.2 v, d = 0#5 ∨ d ≠ v.addr1 ∧ d ≠ v.addr2)
  next r v := (look r.1 v,
    left r.2 v ++ if v.rdReady = 1#1 ∧ v.rdValid = 1#1 then [v.dst] else [])

theorem view_look {f v} : view (look f v) = if v.wrValid = 1#1 ∧ v.wrReady = 1#1 then
    writeReg (view f) v.wrAddr v.wrData else view f := by
  unfold look
  split <;> simp [write_view, *]

theorem machine_obeys : machine.Obeys (boardRegs "x") (.line order) pins
    fun r s => (view r.1, r.2) = s :=
  .of_line (fun v => [⟨v.wrReady, v.wrValid, .inp (port "x" "wr") ⟨_, (v.wrAddr, v.wrData)⟩⟩,
      ⟨v.rdValid, v.rdReady, .out (port "x" "rd")
        ⟨Issue, ((v.addr1, v.addr2, v.dst), v.data1, v.data2)⟩⟩])
    (fun _ => rfl) (by decide) (fun _ => .swap _ _ _) (.swap _ _ _)
    (fun r (hr : r.2 = []) => ⟨_, ⟨by simp [defaultInitRegs, view], hr⟩, rfl⟩) (by
      rintro ⟨f, q⟩ v _ ⟨h₁, h₂, h₃, h₄⟩ rfl
      refine ⟨_, ?_, rfl⟩
      simp only [machine, left, view_look] at *
      cases q <;> by_cases hw : v.wrValid = 1#1 <;> by_cases hc : v.wrReady = 1#1 <;>
        by_cases hr : v.rdReady = 1#1 <;> by_cases hd : v.rdValid = 1#1 <;>
        simp_all [Offer.shown])

/-- Three places, from net 1000 on. -/
abbrev slots : Slots := ⟨"busy", 3, 5, 1000⟩

/-- `z` says if the register in place `i` is one of those to read. -/
def compare (i z : Nat) : List Cell := [
  ⟨s!"same1_{i}", .binary .eq false false 5 5 1 (bus 5 (slots.data' i)) (bus 5 10) [.net (z + 1)]⟩,
  ⟨s!"same2_{i}", .binary .eq false false 5 5 1 (bus 5 (slots.data' i)) (bus 5 15) [.net (z + 2)]⟩,
  ⟨s!"same{i}", .binary .or false false 1 1 1 [.net (z + 1)] [.net (z + 2)] [.net (z + 3)]⟩,
  ⟨s!"not_x0_{i}", .unary .reduceOr false 5 1 (bus 5 (slots.data' i)) [.net (z + 4)]⟩,
  ⟨s!"reads{i}", .binary .and false false 1 1 1 [.net (z + 3)] [.net (z + 4)] [.net (z + 5)]⟩,
  ⟨s!"waits{i}", .binary .and false false 1 1 1 [.net (slots.full' i)] [.net (z + 5)] [.net z]⟩]

/-- Read register `addr` into `z`: the word in the memory, or the one that is written, or 0. -/
def look1 (i addr z : Nat) : List Cell := [
  ⟨s!"same_wr{i}", .binary .eq false false 5 5 1 (bus 5 addr) (bus 5 25) [.net (z + 32)]⟩,
  ⟨s!"new{i}", .binary .and false false 1 1 1 [.net 6] [.net (z + 32)] [.net (z + 33)]⟩,
  ⟨s!"fresh{i}", .mux 32 (bus 32 (z + 40)) (bus 32 300) [.net (z + 33)] (bus 32 (z + 80))⟩,
  ⟨s!"x0_{i}", .binary .eq false false 5 5 1 (bus 5 addr) (constBits 5 0) [.net (z + 34)]⟩,
  ⟨s!"data{i}", .mux 32 (bus 32 (z + 80)) (constBits 32 0) [.net (z + 34)] (bus 32 z)⟩]

def rtl : YosysModule where
  name := "registers"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"rd_valid", .output, [.net 3]⟩,
    ⟨"rd_ready", .input, [.net 4]⟩, ⟨"rd_addr1", .input, bus 5 10⟩, ⟨"rd_addr2", .input, bus 5 15⟩,
    ⟨"rd_dst", .input, bus 5 20⟩, ⟨"rd_data1", .output, bus 32 400⟩,
    ⟨"rd_data2", .output, bus 32 600⟩, ⟨"wr_valid", .input, [.net 5]⟩,
    ⟨"wr_ready", .output, [.net (slots.full 0)]⟩, ⟨"wr_addr", .input, bus 5 25⟩,
    ⟨"wr_data", .input, bus 32 300⟩]
  cells := ⟨"mem", ram 5 32 (.net 2) (bus 5 25) (bus 32 300) (.net 6)
      [(bus 5 10, bus 32 440), (bus 5 15, bus 32 640)] (blank := false)⟩ ::
    (slots.cells (.net 2) (.net 6) (.net 7) (bus 5 20) ++
      (compare 0 30 ++ compare 1 40 ++ compare 2 50) ++ (look1 1 10 400 ++ look1 2 15 600) ++ [
      ⟨"writes", .binary .and false false 1 1 1 [.net 5] [.net (slots.full 0)] [.net 6]⟩,
      ⟨"reads", .binary .and false false 1 1 1 [.net 4] [.net 3] [.net 7]⟩,
      ⟨"waits01", .binary .or false false 1 1 1 [.net 30] [.net 40] [.net 60]⟩,
      ⟨"waits", .binary .or false false 1 1 1 [.net 60] [.net 50] [.net 61]⟩,
      ⟨"no_wait", .unary .not false 1 1 [.net 61] [.net 62]⟩,
      ⟨"room", .unary .not false 1 1 [.net (slots.full' 2)] [.net 63]⟩,
      ⟨"rd_valid", .binary .and false false 1 1 1 [.net 62] [.net 63] [.net 3]⟩])
  inits := slots.inits
  netnames := []

section

variable {env : NetEnv} {t : Nat}

theorem compare_eq {i z} (h : ∀ c ∈ compare i z, cellValid env c) : evalBitsW env t 1 [.net z] =
    evalBitsW env t 1 [.net (slots.full' i)] &&&
      let d := evalBitsW env t 5 (bus 5 (slots.data' i))
      .ofBool ((d == evalBitsW env t 5 (bus 5 10) || d == evalBitsW env t 5 (bus 5 15)) &&
        d != 0#5) := by
  gates [compare] at h
  simp [h]

/-- A read of register `addr`. -/
theorem look1_eq {i addr z} (h : ∀ c ∈ look1 i addr z, cellValid env c) {f : BitVec 5 → Word}
    (hr : evalBitsW env t 32 (bus 32 (z + 40)) = f (evalBitsW env t 5 (bus 5 addr))) :
    let a := evalBitsW env t 5 (bus 5 addr)
    evalBitsW env t 32 (bus 32 z) = if a = 0#5 then 0#32 else
      if evalBitsW env t 1 [.net 6] = 1#1 ∧ a = evalBitsW env t 5 (bus 5 25) then
        evalBitsW env t 32 (bus 32 300) else f a := by
  gates [look1, constBits_eq] at h
  simp [h, hr, ofBool_eq_one, bit_and_eq_one]

/-- When `rd` can be called. -/
theorem ready {q : List (BitVec 5)} (hv : rtl.valid env)
    (hq : slots.Shows env t slots.full' slots.data' q) (on : evalBitsW env t 1 [.net 3] = 1#1) :
    q.length < 3 ∧ ∀ d ∈ q, d = 0#5 ∨ d ≠ evalBitsW env t 5 (bus 5 10) ∧
      d ≠ evalBitsW env t 5 (bus 5 15) := by
  have h := (List.forall_mem_cons.mp hv.2).2
  simp only [List.forall_mem_append] at h
  obtain ⟨⟨⟨-, ⟨c₀, c₁⟩, c₂⟩, -⟩, h⟩ := h
  gates [compare_eq c₀, compare_eq c₁, compare_eq c₂] at h
  have d₀ := hq.data 0
  have d₁ := hq.data 1
  simp only [h, hq.full 0 (by decide), hq.full 1 (by decide), hq.full 2 (by decide),
    BitVec.not_ofBool, BitVec.ofBool_and_ofBool, BitVec.ofBool_or_ofBool, ofBool_eq_one] at on
  clear h c₀ c₁ c₂ hq hv
  generalize evalBitsW env t 5 (bus 5 10) = r at *
  generalize evalBitsW env t 5 (bus 5 15) = r' at *
  generalize evalBitsW env t 5 (bus 5 (slots.data' 0)) = x at *
  generalize evalBitsW env t 5 (bus 5 (slots.data' 1)) = y at *
  match q with
  | [] | [_] | [_, _] => simp_all <;> grind
  | _ :: _ :: _ :: _ => simp at on

end

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  obtain ⟨f, -, hf, hr⟩ := ram_runs hmem
  simp only [List.forall_mem_append] at h
  obtain ⟨⟨⟨hs, ⟨c₀, c₁⟩, c₂⟩, l₁, l₂⟩, h⟩ := h
  obtain ⟨q, h0, hq⟩ := Slots.runs hs hv.1
  gates [] at h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  refine ⟨fun t => (f t, q t), h0, fun t => ?_⟩
  obtain ⟨now, after, next⟩ := hq t
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 5 (bus 5 10), evalBitsW env t 5 (bus 5 15), evalBitsW env t 5 (bus 5 20),
      evalBitsW env t 32 (bus 32 400), evalBitsW env t 32 (bus 32 600), evalBitsW env t 1 [.net 5],
      evalBitsW env t 1 [.net (slots.full 0)], evalBitsW env t 5 (bus 5 25),
      evalBitsW env t 32 (bus 32 300)⟩ := rfl
  obtain ⟨writes, reads, w, w', w'', room, valid⟩ := h
  rw [ports]
  refine ⟨⟨fun hw => ?_, ?_, ?_, fun hd => ?_⟩, ?_⟩
  · simpa only [now.full 0 (by decide), ofBool_eq_one, decide_eq_true_eq] using hw
  · simp only [read_view, look, ← bit_and_eq_one, ← writes]
    exact look1_eq l₁ (hr.1 t)
  · simp only [read_view, look, ← bit_and_eq_one, ← writes]
    exact look1_eq l₂ (hr.2 t)
  · simp only [left, ← bit_and_eq_one, ← writes] at *
    exact (ready hv after hd).2
  · have fits := ready hv after
    have := after.length
    dsimp only
    rw [next, List.take_of_length_le]
    · unfold machine look left
      simp only [← bit_and_eq_one, ← writes, ← reads, hf]
    · simp only [reads, bit_and_eq_one, List.length_append]
      split <;> simp <;> grind

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (boardRegs "x") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.Board

#print axioms Graphiti.AtomicActions.Rv32.Board.rtl_tracks
