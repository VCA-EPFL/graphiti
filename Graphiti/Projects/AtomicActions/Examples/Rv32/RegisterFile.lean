/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Core
import Graphiti.Projects.AtomicActions.Lowering.Parts
import Graphiti.Projects.AtomicActions.Lowering.Ram

/-!
# A circuit for the register file

A memory with two read ports and one write port, whose contents are unknown at the start.
A read of `x0` gives 0, whatever is in the memory.  A read in the cycle of a write shows the
old word: reads come before writes.
-/

namespace Graphiti.AtomicActions.Rv32.RegisterFile

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

structure Wires where
  (rdEn : BitVec 1) (addr1 addr2 : BitVec 5) (data1 data2 : Word)
  (wrEn : BitVec 1) (wrAddr : BitVec 5) (wrData : Word)

/-- Both methods are always ready. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("rd_en", .input, 1), ("rd_addr1", .input, 5),
    ("rd_addr2", .input, 5), ("rd_data1", .output, 32), ("rd_data2", .output, 32),
    ("wr_en", .input, 1), ("wr_addr", .input, 5), ("wr_data", .input, 32)]
  clock := "clk"
  read r := ⟨r "rd_en" 1, r "rd_addr1" 5, r "rd_addr2" 5, r "rd_data1" 32, r "rd_data2" 32,
    r "wr_en" 1, r "wr_addr" 5, r "wr_data" 32⟩
  ins := [⟨port "x" "wr", BitVec 5 × Word, Wires.wrEn, fun _ => 1#1, fun v => (v.wrAddr, v.wrData)⟩]
  outs := [⟨port "x" "rd", Ops, fun _ => 1#1, Wires.rdEn,
    fun v => ((v.addr1, v.addr2), v.data1, v.data2)⟩]

theorem pins_fit : pins.Fits (xregs "x") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-- The registers, for a memory. -/
def view (f : BitVec 5 → Word) : Regs := fun i => if i = 0 then 0#32 else f (.ofFin i)

theorem read_view {f r} : readReg (view f) r = if r = 0#5 then 0#32 else f r := by
  by_cases h : r = 0#5
  · simp [h]
  · have : r.toFin ≠ 0 := fun h' => h (BitVec.eq_of_toFin_eq h')
    simp [readReg, view, h, this]

theorem write_view {f a x} : writeReg (view f) a x = view fun b => if b = a then x else f b := by
  funext i
  have : BitVec.ofFin i = a ↔ i.val = a.toNat := by simp [← BitVec.toNat_inj]
  have z : a = 0#5 ↔ a.toNat = 0 := by simp [← BitVec.toNat_inj]
  by_cases h : a = 0#5 <;> by_cases hi : i = 0 <;> simp [writeReg, view, h, hi, this] <;> grind

def machine : Machine Wires (BitVec 5 → Word) where
  start _ := True
  wires f v := v.data1 = readReg (view f) v.addr1 ∧ v.data2 = readReg (view f) v.addr2
  next f v := fun a => if v.wrEn = 1#1 ∧ a = v.wrAddr then v.wrData else f a

theorem machine_obeys : machine.Obeys (xregs "x") .readsBeforeWrite pins fun f s => s = view f :=
  .of_one pins.handshakes (fun f _ => ⟨_, show defaultInitRegs _ by simp [defaultInitRegs, view], rfl⟩)
    (fun _ => .refl _)
    (fun v => by
      simp only [CM.Admissible, Pinout.handshakes, pins, List.filter_cons, List.filter_nil]
      split <;> split <;> simp [Ev.ref, CM.readsBeforeWrite])
    (by simp [pins, Pinout.refs, CM.readsBeforeWrite]) (by simp [pins, Pinout.refs]) (by
      rintro f ⟨re, a₁, a₂, d₁, d₂, we, wa, wd⟩ _ ⟨h₁, h₂⟩ rfl
      dsimp only at h₁ h₂
      subst h₁ h₂
      refine ⟨_, ?_, rfl⟩
      rcases bit_cases re with rfl | rfl <;> rcases bit_cases we with rfl | rfl <;>
        simp [machine, Pinout.handshakes, pins, write_view])

def rtl : YosysModule where
  name := "register_file"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"rd_en", .input, [.net 3]⟩,
    ⟨"rd_addr1", .input, bus 5 10⟩, ⟨"rd_addr2", .input, bus 5 15⟩,
    ⟨"rd_data1", .output, bus 32 100⟩, ⟨"rd_data2", .output, bus 32 200⟩,
    ⟨"wr_en", .input, [.net 4]⟩, ⟨"wr_addr", .input, bus 5 20⟩, ⟨"wr_data", .input, bus 32 300⟩]
  cells := [
    ⟨"mem", ram 5 32 (.net 2) (bus 5 20) (bus 32 300) (.net 4)
      [(bus 5 10, bus 32 400), (bus 5 15, bus 32 500)] (blank := false)⟩,
    ⟨"x0_1", .binary .eq false false 5 5 1 (bus 5 10) (constBits 5 0) [.net 5]⟩,
    ⟨"x0_2", .binary .eq false false 5 5 1 (bus 5 15) (constBits 5 0) [.net 6]⟩,
    ⟨"data1", .mux 32 (bus 32 400) (constBits 32 0) [.net 5] (bus 32 100)⟩,
    ⟨"data2", .mux 32 (bus 32 500) (constBits 32 0) [.net 6] (bus 32 200)⟩]
  inits := []
  netnames := []

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  obtain ⟨f, -, hs, hr⟩ := ram_runs hmem
  gates [constBits_eq] at h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  refine ⟨f, trivial, fun t => ⟨?_, ?_⟩⟩
  · yosys_simp [rtl, Pinout.view, pins, machine]
    simp [h, hr, read_view, ofBool_eq_one]
  · yosys_simp [rtl, Pinout.view, pins, machine, hs]

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (xregs "x") .readsBeforeWrite
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.RegisterFile

#print axioms Graphiti.AtomicActions.Rv32.RegisterFile.rtl_tracks
