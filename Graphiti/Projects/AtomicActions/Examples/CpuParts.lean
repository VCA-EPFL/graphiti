/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Parts
import Graphiti.Projects.AtomicActions.Examples.PipelinedCpuRTL

/-!
# Circuits for the parts of the processor

- `Bypass`: the register file.  A read in the cycle of a write sees the new word, so its
  matrix is `CM.writesBeforeReads`.  (The memory alone shows the old word, and has the
  opposite matrix.)
- `Board`: the scoreboard, two places.  `clear` comes before `mark`.

Each is proved for its spec from `Cpu.lean` or `PipelinedCpu.lean`, alone.  The queues
come from `Lowering/Parts.lean`.
-/

namespace Graphiti.AtomicActions.Cpu

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

/-! ## Values as bits -/

def Code.ofBits (b : BitVec 27) : Code :=
  ⟨b.extractLsb' 0 2, b.extractLsb' 2 3, b.extractLsb' 5 3, b.extractLsb' 8 3, b.extractLsb' 11 16⟩

def instrOf (b : BitVec 27) : Instr Reg Word := (Code.ofBits b).decode

/-- An issued instruction: the instruction, then its two operands. -/
def tokOf (b : BitVec 59) : Tok Reg Word :=
  (instrOf (b.extractLsb' 0 27), b.extractLsb' 27 16, b.extractLsb' 43 16)

def writeOf (b : BitVec 19) : Reg × Word := (b.extractLsb' 0 3, b.extractLsb' 3 16)

/-! ## The register file -/

namespace Bypass

structure Wires where
  (rdEn : BitVec 1) (addr1 addr2 : Reg) (data1 data2 : Word)
  (wrEn : BitVec 1) (wrAddr : Reg) (wrData : Word)

/-- Both methods are always ready. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("rd_en", .input, 1), ("rd_addr1", .input, 3),
    ("rd_addr2", .input, 3), ("rd_data1", .output, 16), ("rd_data2", .output, 16),
    ("wr_en", .input, 1), ("wr_addr", .input, 3), ("wr_data", .input, 16)]
  clock := "clk"
  read r := ⟨r "rd_en" 1, r "rd_addr1" 3, r "rd_addr2" 3, r "rd_data1" 16, r "rd_data2" 16,
    r "wr_en" 1, r "wr_addr" 3, r "wr_data" 16⟩
  ins := [⟨port "x" "wr", Reg × Word, Wires.wrEn, fun _ => 1#1, fun v => (v.wrAddr, v.wrData)⟩]
  outs := [⟨port "x" "rd", Ops Reg Word, fun _ => 1#1, Wires.rdEn,
    fun v => ((v.addr1, v.addr2), v.data1, v.data2)⟩]

abbrev spec : Module String (Reg → Word) := regfile "x" fun _ => 0#16

theorem pins_fit : pins.Fits spec := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

theorem handshakes_eq {v} : pins.handshakes v =
    (if v.rdEn = 1#1 then [.out (port "x" "rd") ⟨Ops Reg Word, ((v.addr1, v.addr2), v.data1, v.data2)⟩]
      else []) ++
      if v.wrEn = 1#1 then [.inp (port "x" "wr") ⟨Reg × Word, (v.wrAddr, v.wrData)⟩] else [] := by
  rcases bit_cases v.rdEn with h | h <;> rcases bit_cases v.wrEn with h' | h' <;>
    simp [Pinout.handshakes, pins, h, h']

/-- What a read shows: the word that is being written, or the one in the memory. -/
def look (rf : Reg → Word) (en : BitVec 1) (wr : Reg × Word) (a : Reg) : Word :=
  if en = 1#1 ∧ a = wr.1 then wr.2 else rf a

def machine : Machine Wires (Reg → Word) where
  start rf := rf = fun _ => 0#16
  wires rf v := v.data1 = look rf v.wrEn (v.wrAddr, v.wrData) v.addr1 ∧
    v.data2 = look rf v.wrEn (v.wrAddr, v.wrData) v.addr2
  next rf v := look rf v.wrEn (v.wrAddr, v.wrData)

theorem look_off {rf wr} : look rf 0#1 wr = rf := by
  funext
  simp [look]

theorem look_on {rf wr} : look rf 1#1 wr = upd rf wr := by
  funext
  simp [look, upd]

theorem machine_obeys : machine.Obeys spec .writesBeforeReads pins fun rf s => s = rf :=
  .of_one
    (fun v => (if v.wrEn = 1#1 then [.inp (port "x" "wr") ⟨_, (v.wrAddr, v.wrData)⟩] else []) ++
      if v.rdEn = 1#1 then [.out (port "x" "rd") ⟨_, ((v.addr1, v.addr2), v.data1, v.data2)⟩]
        else [])
    (fun _ hr => ⟨_, hr, rfl⟩)
    (fun v => List.perm_append_comm.trans (.of_eq (by
      simp only [Pinout.handshakes, pins, List.filter_cons, List.filter_nil]
      split <;> split <;> simp_all)))
    (fun v => by
      simp only [CM.Admissible]
      split <;> split <;> simp [Ev.ref, CM.writesBeforeReads])
    (by simp [pins, Pinout.refs, CM.writesBeforeReads]) (by simp [pins, Pinout.refs]) (by
      rintro rf ⟨re, a₁, a₂, d₁, d₂, we, wa, wd⟩ _ ⟨h₁, h₂⟩ rfl
      dsimp only at h₁ h₂
      subst h₁ h₂
      refine ⟨_, ?_, rfl⟩
      rcases bit_cases re with rfl | rfl <;> rcases bit_cases we with rfl | rfl <;>
        simp [machine, look_off, look_on])

def core : YosysModule := yosys_eval% {
  name := "bypass_regfile"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"rd_en", .input, [.net 3]⟩,
    ⟨"rd_addr1", .input, bus 3 4⟩, ⟨"rd_addr2", .input, bus 3 7⟩,
    ⟨"rd_data1", .output, bus 16 10⟩, ⟨"rd_data2", .output, bus 16 26⟩,
    ⟨"wr_en", .input, [.net 42]⟩, ⟨"wr_addr", .input, bus 3 43⟩, ⟨"wr_data", .input, bus 16 46⟩]
  cells := [
    ⟨"same1", .binary .eq false false 3 3 1 (bus 3 4) (bus 3 43) [.net 62]⟩,
    ⟨"same2", .binary .eq false false 3 3 1 (bus 3 7) (bus 3 43) [.net 63]⟩,
    ⟨"new1", .binary .and false false 1 1 1 [.net 42] [.net 62] [.net 64]⟩,
    ⟨"new2", .binary .and false false 1 1 1 [.net 42] [.net 63] [.net 65]⟩,
    ⟨"data1", .mux 16 (bus 16 66) (bus 16 46) [.net 64] (bus 16 10)⟩,
    ⟨"data2", .mux 16 (bus 16 82) (bus 16 46) [.net 65] (bus 16 26)⟩]
  inits := []
  netnames := [] }

def rtl : YosysModule := { core with
  cells := ⟨"mem", ram 3 16 (.net 2) (bus 3 43) (bus 16 46) (.net 42)
    [(bus 3 4, bus 16 66), (bus 3 7, bus 16 82)]⟩ :: core.cells }

theorem look_mux {rf : Reg → Word} {en wr a} :
    look rf en wr a = evalMux (rf a) wr.2 (en &&& .ofBool (a == wr.1)) := by
  rcases bit_cases en with rfl | rfl <;> cases ha : a == wr.1 <;> simp_all [look]

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  obtain ⟨f, h0, hs, hr⟩ := ram_valid hmem
  refine ⟨f, h0, fun t => ⟨?_, ?_⟩⟩
  · simp only [machine, look_mux]
    yosys_simp [core, beq_extended] at h
    yosys_simp [bus, List.range_succ] at hr
    yosys_simp [rtl, core, Pinout.view, pins]
    simp only [h, hr]
    trivial
  · rw [hs]
    simp only [machine, look]
    yosys_simp [rtl, core, Pinout.view, pins]
    yosys_simp [bus, List.range_succ]
    rfl

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks spec .writesBeforeReads
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Bypass

/-! ## The scoreboard -/

namespace Board

structure Wires where
  (clearValid : BitVec 1) (clearReady : BitVec 1) (clear : BitVec 19)
  (markValid : BitVec 1) (markReady : BitVec 1) (mark : BitVec 59)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("clear_valid", .input, 1), ("clear_ready", .output, 1),
    ("clear_data", .input, 19), ("mark_valid", .input, 1), ("mark_ready", .output, 1),
    ("mark_data", .input, 59)]
  clock := "clk"
  read r := ⟨r "clear_valid" 1, r "clear_ready" 1, r "clear_data" 19, r "mark_valid" 1,
    r "mark_ready" 1, r "mark_data" 59⟩
  ins := [⟨port "s" "mark", Tok Reg Word, Wires.markValid, Wires.markReady, fun v => tokOf v.mark⟩,
    ⟨port "s" "clear", Reg × Word, Wires.clearValid, Wires.clearReady, fun v => writeOf v.clear⟩]
  outs := []

abbrev spec : Module String (List Reg) := sboard Reg Word "s"

theorem pins_fit : pins.Fits spec := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

theorem handshakes_eq {v} : pins.handshakes v =
    (if v.markValid = 1#1 ∧ v.markReady = 1#1 then [.inp (port "s" "mark") ⟨Tok Reg Word, tokOf v.mark⟩]
      else []) ++
      if v.clearValid = 1#1 ∧ v.clearReady = 1#1 then
        [.inp (port "s" "clear") ⟨Reg × Word, writeOf v.clear⟩] else [] := by
  simp only [Pinout.handshakes, pins, List.filter_cons, List.filter_nil, decide_eq_true_eq]
  split <;> split <;> rfl

/-- `clear`, then `mark`, once each. -/
def clearFirst : CM String := fun x y => x = .inp (port "s" "clear") ∧ y = .inp (port "s" "mark")

instance : DecidableRel clearFirst := fun _ _ => by
  unfold clearFirst
  infer_instance

/-- Two places, the oldest first. -/
structure Regs where
  (v0 : BitVec 1) (a0 : Reg) (v1 : BitVec 1) (a1 : Reg)

namespace Regs

variable (r : Regs) (v : Wires)

def clears : BitVec 1 := v.clearValid &&& v.clearReady
def marks : BitVec 1 := v.markValid &&& v.markReady

/-! The places after `clear`. -/

def u0 : BitVec 1 := if clears v = 1#1 then r.v1 else r.v0
def b0 : Reg := if clears v = 1#1 then r.a1 else r.a0
def u1 : BitVec 1 := r.v1 &&& ~~~clears v

/-- The new instruction reads the register in the first place. -/
def hazard : BitVec 1 := r.u0 v &&&
  (BitVec.ofBool (v.mark.extractLsb' 2 3 == r.b0 v) ||| .ofBool (v.mark.extractLsb' 5 3 == r.b0 v))

def next : Regs where
  v0 := r.u0 v ||| marks v
  a0 := if r.u0 v = 1#1 then r.b0 v else v.mark.extractLsb' 8 3
  v1 := r.u1 v ||| (marks v &&& r.u0 v)
  a1 := if r.u1 v = 1#1 then r.a1 else v.mark.extractLsb' 8 3

end Regs

def machine : Machine Wires Regs where
  start r := r.v0 = 0#1 ∧ r.v1 = 0#1
  wires r v := v.clearReady = r.v0 &&& .ofBool (v.clear.extractLsb' 0 3 == r.a0) ∧
    v.markReady = ~~~r.u1 v &&& ~~~r.hazard v
  next := Regs.next

def Rel (r : Regs) (s : List Reg) : Prop :=
  s = held r.v0 r.a0 ++ held r.v1 r.a1 ∧ (r.v1 = 1#1 → r.v0 = 1#1)

theorem does_clear {r : Regs} {v : Wires} {s} (h : Rel r s)
    (hw : v.clearReady = r.v0 &&& .ofBool (v.clear.extractLsb' 0 3 == r.a0)) :
    spec.evFires (if Regs.clears v = 1#1 then [.inp (port "s" "clear") ⟨_, writeOf v.clear⟩] else [])
      s (held (r.u0 v) (r.b0 v) ++ held (r.u1 v) r.a1) ∧ (r.u1 v = 1#1 → r.u0 v = 1#1) := by
  obtain ⟨rfl, h⟩ := h
  have : Regs.clears v = 1#1 → r.v0 = 1#1 ∧ (writeOf v.clear).1 = r.a0 := by
    rw [Regs.clears, hw]
    rcases bit_cases r.v0 with h₀ | h₀ <;> cases ha : v.clear.extractLsb' 0 3 == r.a0 <;>
      simp_all [writeOf]
  rcases bit_cases (Regs.clears v) with hc | hc <;> rcases bit_cases r.v1 with h₁ | h₁ <;>
    simp_all [Regs.u0, Regs.b0, Regs.u1, held]

theorem does_mark {r : Regs} {v : Wires} (h : r.u1 v = 1#1 → r.u0 v = 1#1)
    (hw : v.markReady = ~~~r.u1 v &&& ~~~r.hazard v) :
    ∃ s, spec.evFires (if Regs.marks v = 1#1 then [.inp (port "s" "mark") ⟨_, tokOf v.mark⟩] else [])
      (held (r.u0 v) (r.b0 v) ++ held (r.u1 v) r.a1) s ∧ Rel (r.next v) s := by
  have : Regs.marks v = 1#1 → r.u1 v = 0#1 ∧ (r.u0 v = 1#1 →
      r.b0 v ≠ (tokOf v.mark).1.src.1 ∧ r.b0 v ≠ (tokOf v.mark).1.src.2) := by
    rw [Regs.marks, hw, Regs.hazard]
    rcases bit_cases (r.u0 v) with h₀ | h₀ <;> rcases bit_cases (r.u1 v) with h₁ | h₁ <;>
      cases ha : v.mark.extractLsb' 2 3 == r.b0 v <;>
      cases hb : v.mark.extractLsb' 5 3 == r.b0 v <;>
      simp_all [tokOf, instrOf, Code.ofBits, Code.decode]
    grind
  refine ⟨held (r.next v).v0 (r.next v).a0 ++ held (r.next v).v1 (r.next v).a1, ?_, rfl, ?_⟩ <;>
    rcases bit_cases (Regs.marks v) with hm | hm <;> rcases bit_cases (r.u0 v) with h₀ | h₀ <;>
    rcases bit_cases (r.u1 v) with h₁ | h₁ <;>
    simp [Regs.next, held, hm, h₀, h₁] at h this ⊢ <;>
    simp_all [tokOf, instrOf, Code.ofBits, Code.decode]

theorem machine_obeys : machine.Obeys spec clearFirst pins Rel :=
  .of_one
    (fun v => (if Regs.clears v = 1#1 then [.inp (port "s" "clear") ⟨_, writeOf v.clear⟩] else []) ++
      if Regs.marks v = 1#1 then [.inp (port "s" "mark") ⟨_, tokOf v.mark⟩] else [])
    (fun r hr => ⟨[], rfl, by simp_all [machine, Rel, held]⟩)
    (fun v => List.perm_append_comm.trans (.of_eq (by
      by_cases hc : v.clearValid = 1#1 ∧ v.clearReady = 1#1 <;>
        by_cases hm : v.markValid = 1#1 ∧ v.markReady = 1#1 <;>
        simp [Pinout.handshakes, pins, Regs.clears, Regs.marks,
          bit_and_eq_one, hc, hm])))
    (fun v => by
      simp only [CM.Admissible]
      split <;> split <;> simp [Ev.ref, clearFirst])
    (by simp [pins, Pinout.refs, clearFirst]) (by simp [pins, Pinout.refs]) (by
      rintro r v s ⟨h₁, h₂⟩ hr
      obtain ⟨hc, hu⟩ := does_clear hr h₁
      obtain ⟨s', hm, hr'⟩ := does_mark hu h₂
      exact ⟨s', evFires_append.mpr ⟨_, hc, hm⟩, hr'⟩)

/-- Nets: `v0` 10, `a0` 11, `v1` 14, `a1` 15; after `clear`: `u0` 20, `b0` 21, `u1` 24. -/
def rtl : YosysModule := yosys_eval% {
  name := "scoreboard"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"clear_valid", .input, [.net 3]⟩,
    ⟨"clear_ready", .output, [.net 4]⟩, ⟨"clear_data", .input, bus 19 50⟩,
    ⟨"mark_valid", .input, [.net 5]⟩, ⟨"mark_ready", .output, [.net 6]⟩,
    ⟨"mark_data", .input, bus 59 100⟩]
  cells := [
    ⟨"oldest", .binary .eq false false 3 3 1 (bus 3 50) (bus 3 11) [.net 30]⟩,
    ⟨"clear_ready", .binary .and false false 1 1 1 [.net 10] [.net 30] [.net 4]⟩,
    ⟨"clears", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 31]⟩,
    ⟨"keeps", .unary .not false 1 1 [.net 31] [.net 32]⟩,
    ⟨"u0", .mux 1 [.net 10] [.net 14] [.net 31] [.net 20]⟩,
    ⟨"b0", .mux 3 (bus 3 11) (bus 3 15) [.net 31] (bus 3 21)⟩,
    ⟨"u1", .binary .and false false 1 1 1 [.net 14] [.net 32] [.net 24]⟩,
    ⟨"reads1", .binary .eq false false 3 3 1 (bus 3 102) (bus 3 21) [.net 33]⟩,
    ⟨"reads2", .binary .eq false false 3 3 1 (bus 3 105) (bus 3 21) [.net 34]⟩,
    ⟨"reads", .binary .or false false 1 1 1 [.net 33] [.net 34] [.net 35]⟩,
    ⟨"hazard", .binary .and false false 1 1 1 [.net 20] [.net 35] [.net 36]⟩,
    ⟨"clear_of_hazard", .unary .not false 1 1 [.net 36] [.net 37]⟩,
    ⟨"room", .unary .not false 1 1 [.net 24] [.net 38]⟩,
    ⟨"mark_ready", .binary .and false false 1 1 1 [.net 38] [.net 37] [.net 6]⟩,
    ⟨"marks", .binary .and false false 1 1 1 [.net 5] [.net 6] [.net 39]⟩,
    ⟨"v0_next", .binary .or false false 1 1 1 [.net 20] [.net 39] [.net 40]⟩,
    ⟨"a0_next", .mux 3 (bus 3 108) (bus 3 21) [.net 20] (bus 3 41)⟩,
    ⟨"second", .binary .and false false 1 1 1 [.net 39] [.net 20] [.net 44]⟩,
    ⟨"v1_next", .binary .or false false 1 1 1 [.net 24] [.net 44] [.net 45]⟩,
    ⟨"a1_next", .mux 3 (bus 3 108) (bus 3 15) [.net 24] (bus 3 46)⟩,
    ⟨"v0_reg", .dff 1 true [.net 2] [.net 40] [.net 10]⟩,
    ⟨"a0_reg", .dff 3 true [.net 2] (bus 3 41) (bus 3 11)⟩,
    ⟨"v1_reg", .dff 1 true [.net 2] [.net 45] [.net 14]⟩,
    ⟨"a1_reg", .dff 3 true [.net 2] (bus 3 46) (bus 3 15)⟩]
  inits := [(10, false), (14, false)]
  netnames := [("v0", [.net 10]), ("a0", bus 3 11), ("v1", [.net 14]), ("a1", bus 3 15)] }

def regs (env : NetEnv) (t : Nat) : Regs :=
  ⟨rtl.netSig env "v0" 1 t, rtl.netSig env "a0" 3 t, rtl.netSig env "v1" 1 t,
    rtl.netSig env "a1" 3 t⟩

theorem mux_ite {w : Nat} {a b : BitVec w} {c : BitVec 1} :
    evalMux a b c = if c = 1#1 then b else a := by
  rcases bit_cases c with rfl | rfl <;> simp

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  refine ⟨regs env, ⟨evalBitsW_zero_of_inits (rtl.netBits "v0") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "v1") 0#1 hv⟩, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl, beq_extended, mux_ite] at h
  yosys_simp [rtl, regs, machine, Pinout.view, pins, Regs.next, Regs.hazard, Regs.u0, Regs.b0,
    Regs.u1, Regs.clears, Regs.marks, extract_bits]
  simp only [h, BitVec.ofBool_or_ofBool]
  repeat' constructor

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks spec clearFirst
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Board

end Graphiti.AtomicActions.Cpu

#print axioms Graphiti.AtomicActions.Cpu.Bypass.rtl_tracks
#print axioms Graphiti.AtomicActions.Cpu.Board.rtl_tracks
