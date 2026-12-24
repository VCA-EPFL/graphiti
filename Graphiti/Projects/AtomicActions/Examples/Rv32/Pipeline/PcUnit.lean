/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Gates

/-!
# A circuit for the program counters

Two registers, `guess` and `want`.  `run` and `skip` come before `guess`: when a jump runs,
the address to fetch is right in the same cycle.
-/

namespace Graphiti.AtomicActions.Rv32.PcUnit

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

structure Wires where
  (runValid : BitVec 1) (runReady : BitVec 1) (skipValid : BitVec 1) (skipReady : BitVec 1)
  (pc : Word) (next : Word) (guessReady : BitVec 1) (guess : Word)

/-- `run` and `skip` look at the same `pc`. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("run_valid", .input, 1), ("run_ready", .output, 1),
    ("skip_valid", .input, 1), ("skip_ready", .output, 1), ("pc", .input, 32),
    ("next", .input, 32), ("guess_ready", .input, 1), ("guess", .output, 32)]
  clock := "clk"
  read r := ⟨r "run_valid" 1, r "run_ready" 1, r "skip_valid" 1, r "skip_ready" 1, r "pc" 32,
    r "next" 32, r "guess_ready" 1, r "guess" 32⟩
  ins := [⟨port "p" "run", Word × Word, Wires.runValid, Wires.runReady, fun v => (v.pc, v.next)⟩,
    ⟨port "p" "skip", Word, Wires.skipValid, Wires.skipReady, Wires.pc⟩]
  outs := [⟨port "p" "guess", Word, fun _ => 1#1, Wires.guessReady, Wires.guess⟩]

theorem pins_fit : pins.Fits (pcUnit "p") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.inp (port "p" "run"), .inp (port "p" "skip"), .out (port "p" "guess")]

/-- The address to fetch, once `run` is done. -/
def guess (r : Word × Word) (v : Wires) : Word :=
  if v.runValid = 1#1 ∧ v.pc = r.2 ∧ v.next ≠ r.2 + 4#32 then v.next else r.1

def machine : Machine Wires (Word × Word) where
  start r := r = (0#32, 0#32)
  wires r v := v.runReady = .ofBool (v.pc == r.2) ∧ v.skipReady = .ofBool (v.pc != r.2) ∧
    v.guess = guess r v
  next r v := (if v.guessReady = 1#1 then guess r v + 4#32 else guess r v,
    if v.runValid = 1#1 ∧ v.pc = r.2 then v.next else r.2)

theorem machine_obeys : machine.Obeys (pcUnit "p") (.line order) pins fun r s => r = s :=
  .of_line (fun v => [⟨v.runReady, v.runValid, .inp (port "p" "run") ⟨_, (v.pc, v.next)⟩⟩,
      ⟨v.skipReady, v.skipValid, .inp (port "p" "skip") ⟨_, v.pc⟩⟩,
      ⟨1#1, v.guessReady, .out (port "p" "guess") ⟨_, v.guess⟩⟩])
    (fun _ => rfl) (by decide) (fun _ => List.perm_append_comm (l₁ := [_, _]) (l₂ := [_]))
    (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _])) (fun r hr => ⟨r, hr, rfl⟩) (by
      rintro r v _ ⟨h₁, h₂, h₃⟩ rfl
      refine ⟨_, ?_, rfl⟩
      by_cases hp : v.pc = r.2 <;> by_cases hr : v.runValid = 1#1 <;>
        by_cases hs : v.skipValid = 1#1 <;> by_cases hg : v.guessReady = 1#1 <;>
        by_cases hn : v.next = r.2 + 4#32 <;>
        simp [Offer.shown, machine, guess, ofBool_eq_one, h₁, h₂, h₃, hp, hr, hs, hg, hn])

/-- `guess` is `bus 32 400` and `want` is `bus 32 500`. -/
def rtl : YosysModule where
  name := "pc_unit"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"run_valid", .input, [.net 3]⟩,
    ⟨"run_ready", .output, [.net 4]⟩, ⟨"skip_valid", .input, [.net 5]⟩,
    ⟨"skip_ready", .output, [.net 6]⟩, ⟨"pc", .input, bus 32 100⟩, ⟨"next", .input, bus 32 200⟩,
    ⟨"guess_ready", .input, [.net 7]⟩, ⟨"guess", .output, bus 32 300⟩]
  cells := [
    ⟨"right_path", .binary .eq false false 32 32 1 (bus 32 100) (bus 32 500) [.net 4]⟩,
    ⟨"wrong_path", .unary .not false 1 1 [.net 4] [.net 6]⟩,
    ⟨"runs", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 8]⟩,
    ⟨"want4", .binary .add false false 32 32 32 (bus 32 500) (constBits 32 4) (bus 32 600)⟩,
    ⟨"in_line", .binary .eq false false 32 32 1 (bus 32 200) (bus 32 600) [.net 9]⟩,
    ⟨"jumps", .unary .not false 1 1 [.net 9] [.net 10]⟩,
    ⟨"redirect", .binary .and false false 1 1 1 [.net 8] [.net 10] [.net 11]⟩,
    ⟨"guess", .mux 32 (bus 32 400) (bus 32 200) [.net 11] (bus 32 300)⟩,
    ⟨"guess4", .binary .add false false 32 32 32 (bus 32 300) (constBits 32 4) (bus 32 700)⟩,
    ⟨"guess_next", .mux 32 (bus 32 300) (bus 32 700) [.net 7] (bus 32 800)⟩,
    ⟨"want_next", .mux 32 (bus 32 500) (bus 32 200) [.net 8] (bus 32 900)⟩,
    ⟨"guess_reg", .dff 32 true [.net 2] (bus 32 800) (bus 32 400)⟩,
    ⟨"want_reg", .dff 32 true [.net 2] (bus 32 900) (bus 32 500)⟩]
  inits := (List.range 32).map (fun k => (400 + k, false)) ++
    (List.range 32).map fun k => (500 + k, false)
  netnames := [("guess_reg", bus 32 400), ("want_reg", bus 32 500)]

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h := hv.2
  gates [rtl, constBits_eq] at h
  refine ⟨fun t => (evalBitsW env t 32 (bus 32 400), evalBitsW env t 32 (bus 32 500)),
    congrArg₂ _ (evalBitsW_zero_of_inits _ 0#32 hv) (evalBitsW_zero_of_inits _ 0#32 hv),
    fun t => ?_⟩
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 1 [.net 5], evalBitsW env t 1 [.net 6], evalBitsW env t 32 (bus 32 100),
      evalBitsW env t 32 (bus 32 200), evalBitsW env t 1 [.net 7], evalBitsW env t 32 (bus 32 300)⟩ :=
    rfl
  rw [ports]
  simp only [machine, guess, h]
  simp [ofBool_eq_one, bit_and_eq_one, bne, and_assoc]

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (pcUnit "p") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.PcUnit

#print axioms Graphiti.AtomicActions.Rv32.PcUnit.rtl_tracks
