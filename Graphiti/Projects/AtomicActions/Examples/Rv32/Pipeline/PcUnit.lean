/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Schedule
import Graphiti.Projects.AtomicActions.Lowering.Gates
import Graphiti.Projects.AtomicActions.Lowering.Slots
import Graphiti.Projects.AtomicActions.Lowering.Ram

/-!
# A circuit for the program counter

`want`, and one place for the address of the instruction that is coming.

**Right or wrong path.**  Whether this address is `want` is known at the start of a cycle: it
was compared in the cycle before, when the instruction came.  The new `want` was computed in
that cycle too, so the address is compared with each value that `want` can get.  Only after an
indirect jump the comparison takes one cycle more (`known`).

**The guess.**  A table of 32 jumps gives the target of the last jump at each address, and
otherwise the guess is the next word.  The first instruction on a wrong path corrects the guess
and the table.  No proof is about the guess: the design allows any.
-/

namespace Graphiti.AtomicActions.Rv32.PcUnit

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

structure Wires where
  (comeValid : BitVec 1) (comeReady : BitVec 1) (comePc : Word)
  (runValid : BitVec 1) (runReady : BitVec 1)
  (indirect : BitVec 1) (jump : BitVec 1) (ptr : Word) (target : Word) (next4 : Word)
  (skipValid : BitVec 1) (skipReady : BitVec 1) (guessReady : BitVec 1) (guess : Word)

/-- The next address, chosen out of three. -/
def Wires.next (v : Wires) : Word :=
  if v.indirect = 1#1 then v.ptr else if v.jump = 1#1 then v.target else v.next4

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("come_valid", .input, 1), ("come_ready", .output, 1),
    ("come_pc", .input, 32), ("run_valid", .input, 1), ("run_ready", .output, 1),
    ("indirect", .input, 1), ("jump", .input, 1), ("ptr", .input, 32), ("target", .input, 32),
    ("next4", .input, 32), ("skip_valid", .input, 1), ("skip_ready", .output, 1),
    ("guess_ready", .input, 1), ("guess", .output, 32)]
  clock := "clk"
  read r := ⟨r "come_valid" 1, r "come_ready" 1, r "come_pc" 32, r "run_valid" 1, r "run_ready" 1,
    r "indirect" 1, r "jump" 1, r "ptr" 32, r "target" 32, r "next4" 32, r "skip_valid" 1,
    r "skip_ready" 1, r "guess_ready" 1, r "guess" 32⟩
  ins := [⟨port "p" "come", Word, Wires.comeValid, Wires.comeReady, Wires.comePc⟩,
    ⟨port "p" "run", Word, Wires.runValid, Wires.runReady, Wires.next⟩,
    ⟨port "p" "skip", Unit, Wires.skipValid, Wires.skipReady, fun _ => ()⟩]
  outs := [⟨port "p" "guess", Word, fun _ => 1#1, Wires.guessReady, Wires.guess⟩]

theorem pins_fit : pins.Fits (pcUnit "p") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.inp (port "p" "run"), .inp (port "p" "skip"), .inp (port "p" "come"), .out (port "p" "guess")]

/-- `full`: an instruction is coming, at `pc`.  `good` is the comparison, once it is `known`. -/
structure Regs where
  (want pc : Word) (full known good : BitVec 1)

def Wires.runs (v : Wires) : Prop := v.runValid = 1#1 ∧ v.runReady = 1#1
def Wires.skips (v : Wires) : Prop := v.skipValid = 1#1 ∧ v.skipReady = 1#1
def Wires.comes (v : Wires) : Prop := v.comeValid = 1#1 ∧ v.comeReady = 1#1

instance {v : Wires} : Decidable v.runs := by unfold Wires.runs; infer_instance
instance {v : Wires} : Decidable v.skips := by unfold Wires.skips; infer_instance
instance {v : Wires} : Decidable v.comes := by unfold Wires.comes; infer_instance

def machine : Machine Wires Regs where
  start r := r.want = 0#32 ∧ r.full = 0#1
  wires r v := v.runReady = r.full &&& (r.known &&& r.good) ∧
    v.skipReady = r.full &&& (r.known &&& ~~~r.good) ∧
    (v.comeReady = 1#1 → r.full = 0#1 ∨ v.runs ∨ v.skips)
  next r v := {
    want := if v.runs then v.next else r.want
    pc := if v.comes then v.comePc else r.pc
    full := if v.comes then 1#1 else if v.runs ∨ v.skips then 0#1 else r.full
    known := .ofBool !decide (v.comes ∧ v.runs ∧ v.indirect = 1#1)
    good := .ofBool (if v.comes then
      if v.runs then if v.jump = 1#1 then v.comePc == v.target else v.comePc == v.next4
      else v.comePc == r.want else r.pc == r.want) }

/-- What the registers mean. -/
def Rel (r : Regs) (s : Word × List Word) : Prop := s = (r.want, held r.full r.pc) ∧
  (r.full = 1#1 → r.known = 1#1 → (r.good = 1#1 ↔ r.pc = r.want))

theorem machine_obeys : machine.Obeys (pcUnit "p") (.line order) pins Rel :=
  .of_line (fun v => [⟨v.runReady, v.runValid, .inp (port "p" "run") ⟨_, v.next⟩⟩,
      ⟨v.skipReady, v.skipValid, .inp (port "p" "skip") ⟨Unit, ()⟩⟩,
      ⟨v.comeReady, v.comeValid, .inp (port "p" "come") ⟨_, v.comePc⟩⟩,
      ⟨1#1, v.guessReady, .out (port "p" "guess") ⟨_, v.guess⟩⟩])
    (fun _ => rfl) (by decide)
    (fun _ => (List.perm_append_comm (l₁ := [_, _]) (l₂ := [_, _])).trans
      (.trans (.swap _ _ _) (.cons _ (.refl _))))
    (by decide)
    (fun r hr => ⟨_, rfl, by simp [hr.1, hr.2, held], by simp [hr.2]⟩) (by
      rintro ⟨want, pc, full, known, good⟩ v _ ⟨h₁, h₂, h₃⟩ ⟨rfl, h⟩
      dsimp only at h h₁ h₂ h₃
      refine ⟨_, ?_, rfl, ?_⟩
      · have hr : v.runs → full = 1#1 ∧ pc = want := by
          rintro ⟨-, hr⟩
          rw [h₁, bit_and_eq_one, bit_and_eq_one] at hr
          grind
        have hs : v.skips → full = 1#1 ∧ pc ≠ want := by
          rintro ⟨-, hs⟩
          rw [h₂, bit_and_eq_one, bit_and_eq_one, bit_not_eq_one] at hs
          grind
        have hc : v.comes → full = 0#1 ∨ v.runs ∨ v.skips := fun h => h₃ h.2
        have shown : ∀ {a b : BitVec 1} {e}, Offer.shown ⟨a, b, e⟩ = if b = 1#1 ∧ a = 1#1 then [e] else [] :=
          fun {a b e} => by simp only [Offer.shown, and_comm]
        simp only [List.flatMap_cons, List.flatMap_nil, shown]
        change (pcUnit "p").evFires ((if v.runs then _ else _) ++ ((if v.skips then _ else _) ++
          ((if v.comes then _ else _) ++ _))) _ _
        clear h h₁ h₂ h₃ shown
        rcases bit_cases full with rfl | rfl <;> by_cases r : v.runs <;> by_cases s : v.skips <;>
          by_cases c : v.comes <;> by_cases g : v.guessReady = 1#1 <;> simp_all [machine, held]
      · simp only [machine]
        split <;> split <;> simp_all [ofBool_eq_one, Wires.next]
        grind)

/-! ## The netlist

`want`, `pc` and `guess` are `bus 32 1000`, `1100` and `1200`; `last`, the address of the last
instruction that ran, is `bus 32 1300`; `full`, `known`, `good` and `corrected` are the nets 40
to 43. -/

def rtl : YosysModule where
  name := "pc_unit"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"come_valid", .input, [.net 3]⟩,
    ⟨"come_ready", .output, [.net 4]⟩, ⟨"come_pc", .input, bus 32 100⟩,
    ⟨"run_valid", .input, [.net 5]⟩, ⟨"run_ready", .output, [.net 6]⟩,
    ⟨"indirect", .input, [.net 7]⟩, ⟨"jump", .input, [.net 8]⟩, ⟨"ptr", .input, bus 32 200⟩,
    ⟨"target", .input, bus 32 300⟩, ⟨"next4", .input, bus 32 400⟩,
    ⟨"skip_valid", .input, [.net 9]⟩, ⟨"skip_ready", .output, [.net 10]⟩,
    ⟨"guess_ready", .input, [.net 11]⟩, ⟨"guess", .output, bus 32 1200⟩]
  cells := [
    -- on the right path, or on the wrong one
    ⟨"right_known", .binary .and false false 1 1 1 [.net 41] [.net 42] [.net 12]⟩,
    ⟨"run_ready", .binary .and false false 1 1 1 [.net 40] [.net 12] [.net 6]⟩,
    ⟨"bad", .unary .not false 1 1 [.net 42] [.net 13]⟩,
    ⟨"wrong_known", .binary .and false false 1 1 1 [.net 41] [.net 13] [.net 14]⟩,
    ⟨"skip_ready", .binary .and false false 1 1 1 [.net 40] [.net 14] [.net 10]⟩,
    ⟨"runs", .binary .and false false 1 1 1 [.net 5] [.net 6] [.net 15]⟩,
    ⟨"skips", .binary .and false false 1 1 1 [.net 9] [.net 10] [.net 16]⟩,
    ⟨"leaves", .binary .or false false 1 1 1 [.net 15] [.net 16] [.net 17]⟩,
    ⟨"empty", .unary .not false 1 1 [.net 40] [.net 18]⟩,
    ⟨"come_ready", .binary .or false false 1 1 1 [.net 18] [.net 17] [.net 4]⟩,
    ⟨"comes", .binary .and false false 1 1 1 [.net 3] [.net 4] [.net 19]⟩,
    -- the registers
    ⟨"near", .mux 32 (bus 32 400) (bus 32 300) [.net 8] (bus 32 500)⟩,
    ⟨"next", .mux 32 (bus 32 500) (bus 32 200) [.net 7] (bus 32 600)⟩,
    ⟨"want_reg", .dffe 32 true true [.net 2] (bus 32 600) [.net 15] (bus 32 1000)⟩,
    ⟨"pc_reg", .dffe 32 true true [.net 2] (bus 32 100) [.net 19] (bus 32 1100)⟩,
    ⟨"stays", .mux 1 [.net 40] [.zero] [.net 17] [.net 20]⟩,
    ⟨"full_next", .binary .or false false 1 1 1 [.net 19] [.net 20] [.net 21]⟩,
    ⟨"full_reg", .dff 1 true [.net 2] [.net 21] [.net 40]⟩,
    -- the comparisons, chosen with `and` and `or`: the choice comes last
    ⟨"is_target", .binary .eq false false 32 32 1 (bus 32 100) (bus 32 300) [.net 22]⟩,
    ⟨"is_next4", .binary .eq false false 32 32 1 (bus 32 100) (bus 32 400) [.net 23]⟩,
    ⟨"is_want", .binary .eq false false 32 32 1 (bus 32 100) (bus 32 1000) [.net 24]⟩,
    ⟨"was_want", .binary .eq false false 32 32 1 (bus 32 1100) (bus 32 1000) [.net 25]⟩,
    ⟨"both", .binary .and false false 1 1 1 [.net 19] [.net 15] [.net 26]⟩,
    ⟨"no_jump", .unary .not false 1 1 [.net 8] [.net 27]⟩,
    ⟨"no_run", .unary .not false 1 1 [.net 15] [.net 28]⟩,
    ⟨"no_come", .unary .not false 1 1 [.net 19] [.net 29]⟩,
    ⟨"case_target", .unary .reduceAnd false 3 1 [.net 26, .net 8, .net 22] [.net 30]⟩,
    ⟨"case_next4", .unary .reduceAnd false 3 1 [.net 26, .net 27, .net 23] [.net 31]⟩,
    ⟨"case_want", .unary .reduceAnd false 3 1 [.net 19, .net 28, .net 24] [.net 32]⟩,
    ⟨"case_wait", .binary .and false false 1 1 1 [.net 29] [.net 25] [.net 33]⟩,
    ⟨"good_next", .unary .reduceOr false 4 1 [.net 30, .net 31, .net 32, .net 33] [.net 34]⟩,
    ⟨"good_reg", .dff 1 true [.net 2] [.net 34] [.net 42]⟩,
    ⟨"late", .binary .and false false 1 1 1 [.net 26] [.net 7] [.net 35]⟩,
    ⟨"known_next", .unary .not false 1 1 [.net 35] [.net 36]⟩,
    ⟨"known_reg", .dff 1 true [.net 2] [.net 36] [.net 41]⟩,
    -- the guess: 30 bits of the target, and 9 bits of the address of the jump, negated
    ⟨"last_reg", .dffe 32 true true [.net 2] (bus 32 1100) [.net 15] (bus 32 1300)⟩,
    ⟨"first_wrong", .unary .not false 1 1 [.net 43] [.net 50]⟩,
    ⟨"correct", .binary .and false false 1 1 1 [.net 16] [.net 50] [.net 51]⟩,
    ⟨"corrected_or", .binary .or false false 1 1 1 [.net 43] [.net 51] [.net 52]⟩,
    ⟨"corrected_next", .mux 1 [.net 52] [.zero] [.net 15] [.net 53]⟩,
    ⟨"corrected_reg", .dff 1 true [.net 2] [.net 53] [.net 43]⟩,
    ⟨"last_tag", .unary .not false 9 9 (bus 9 1307) (bus 9 60)⟩,
    ⟨"guess_tag", .unary .not false 9 9 (bus 9 1207) (bus 9 70)⟩,
    ⟨"targets", ram 5 39 (.net 2) (bus 5 1302) (bus 30 1002 ++ bus 9 60) (.net 51)
      [(bus 5 1202, bus 39 700)]⟩,
    ⟨"hit", .binary .eq false false 9 9 1 (bus 9 730) (bus 9 70) [.net 54]⟩,
    ⟨"guess4", .binary .add false false 32 32 32 (bus 32 1200) (constBits 32 4) (bus 32 800)⟩,
    ⟨"likely", .mux 32 (bus 32 800) (constBits 2 0 ++ bus 30 700) [.net 54] (bus 32 900)⟩,
    ⟨"moves", .mux 32 (bus 32 1200) (bus 32 900) [.net 11] (bus 32 1400)⟩,
    ⟨"guess_next", .mux 32 (bus 32 1400) (bus 32 1000) [.net 51] (bus 32 1500)⟩,
    ⟨"guess_reg", .dff 32 true [.net 2] (bus 32 1500) (bus 32 1200)⟩]
  inits := (40, false) :: (43, false) :: ((List.range 32).map (fun k => (1000 + k, false)) ++
    (List.range 32).map fun k => (1200 + k, false))
  netnames := [("guess_reg", bus 32 1200), ("want_reg", bus 32 1000)]

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h := hv.2
  gates [rtl, constBits_eq, all_cons, any_cons, all_nil, any_nil, List.length_cons,
    List.length_nil, Nat.reduceAdd] at h
  obtain ⟨g₁, g₂, g₃, g₄, g₅, runs, skips, g₈, g₉, g₁₀, comes, h⟩ := h
  refine ⟨fun t => ⟨evalBitsW env t 32 (bus 32 1000), evalBitsW env t 32 (bus 32 1100),
      evalBitsW env t 1 [.net 40], evalBitsW env t 1 [.net 41], evalBitsW env t 1 [.net 42]⟩,
    ⟨evalBitsW_zero_of_inits _ 0#32 hv, evalBitsW_zero_of_inits _ 0#1 hv⟩, fun t => ?_⟩
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 32 (bus 32 100), evalBitsW env t 1 [.net 5], evalBitsW env t 1 [.net 6],
      evalBitsW env t 1 [.net 7], evalBitsW env t 1 [.net 8], evalBitsW env t 32 (bus 32 200),
      evalBitsW env t 32 (bus 32 300), evalBitsW env t 32 (bus 32 400), evalBitsW env t 1 [.net 9],
      evalBitsW env t 1 [.net 10], evalBitsW env t 1 [.net 11], evalBitsW env t 32 (bus 32 1200)⟩ :=
    rfl
  rw [ports]
  constructor
  · simp only [machine, g₁, g₂, g₃, g₄, g₅, g₈, g₉, g₁₀, runs, skips, true_and, Wires.runs, Wires.skips]
    generalize evalBitsW env t 1 [.net 40] = full
    generalize evalBitsW env t 1 [.net 41] = known
    generalize evalBitsW env t 1 [.net 42] = good
    generalize evalBitsW env t 1 [.net 5] = r
    generalize evalBitsW env t 1 [.net 9] = s
    clear * -
    revert full known good r s
    decide
  · simp only [machine, Wires.runs, Wires.skips, Wires.comes, Wires.next, ← bit_and_eq_one, ← runs,
      ← skips, ← comes, h, g₈]
    clear * -
    generalize evalBitsW env t 1 [.net 15] = r
    generalize evalBitsW env t 1 [.net 16] = s
    generalize evalBitsW env t 1 [.net 19] = c
    generalize evalBitsW env t 1 [.net 40] = full
    generalize evalBitsW env t 1 [.net 7] = i
    generalize evalBitsW env t 1 [.net 8] = j
    rcases bit_cases r with rfl | rfl <;> rcases bit_cases s with rfl | rfl <;>
      rcases bit_cases c with rfl | rfl <;> rcases bit_cases i with rfl | rfl <;>
      rcases bit_cases j with rfl | rfl <;> simp [evalBitsW_singleton, evalBit]

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (pcUnit "p") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.PcUnit

#print axioms Graphiti.AtomicActions.Rv32.PcUnit.rtl_tracks
