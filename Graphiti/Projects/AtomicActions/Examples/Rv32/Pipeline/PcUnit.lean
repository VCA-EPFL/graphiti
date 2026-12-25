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
that cycle too, and it is not known early if a branch is taken.  So two addresses are kept, the
target of the jump (`far`) and the other one (`near`), with a bit that says which one is `want`,
and there is one comparison with each.  After an indirect jump the comparison takes one cycle
more (`late`).

**The guess.**  The first instruction on a wrong path corrects it.  Otherwise it is the next
word, or the target of a jump:
- a table of 32 jumps gives the target;
- 256 counters of two bits say if the jump is likely, given its address and which way the last 8
  jumps went.

No proof is about the guess: the design allows any.  The unit also gives a bit that changes at
each correction, `epoch`, to lose the instructions that were fetched before it.  It is no more
than a hint for the rules, and nothing is proved about it.
-/

namespace Graphiti.AtomicActions.Rv32.PcUnit

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

/-- `insn` is the word at `comePc`, which the unit does not look at. -/
structure Wires where
  (comeValid : BitVec 1) (comeReady : BitVec 1) (comePc : Word)
  (runValid : BitVec 1) (runReady : BitVec 1)
  (jump : BitVec 1) (indirect : BitVec 1) (target : Word) (ptr : Word) (next4 : Word)
  (skipValid : BitVec 1) (skipReady : BitVec 1) (loseValid : BitVec 1) (insn : Word)
  (guessReady : BitVec 1) (guess : Word)

def Wires.near (v : Wires) : Word := if v.indirect = 1#1 then v.ptr else v.next4

/-- The next address, chosen out of three. -/
def Wires.next (v : Wires) : Word := if v.jump = 1#1 then v.target else v.near

/-- `epoch`, `tags` and `run_hit` are for the guesses.  `tags` is noted with each fetch: the
`epoch`, and if the table knows this address.  This second bit comes back when the instruction
runs. -/
def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("come_valid", .input, 1), ("come_ready", .output, 1),
    ("come_pc", .input, 32), ("run_valid", .input, 1), ("run_ready", .output, 1),
    ("jump", .input, 1), ("indirect", .input, 1), ("target", .input, 32), ("ptr", .input, 32),
    ("next4", .input, 32), ("skip_valid", .input, 1), ("skip_ready", .output, 1),
    ("lose_valid", .input, 1), ("insn", .input, 32), ("guess_ready", .input, 1),
    ("guess", .output, 32), ("epoch", .output, 1), ("tags", .output, 2), ("run_hit", .input, 1)]
  clock := "clk"
  read r := ⟨r "come_valid" 1, r "come_ready" 1, r "come_pc" 32, r "run_valid" 1, r "run_ready" 1,
    r "jump" 1, r "indirect" 1, r "target" 32, r "ptr" 32, r "next4" 32, r "skip_valid" 1,
    r "skip_ready" 1, r "lose_valid" 1, r "insn" 32, r "guess_ready" 1, r "guess" 32⟩
  ins := [⟨port "p" "come", Word, Wires.comeValid, Wires.comeReady, Wires.comePc⟩,
    ⟨port "p" "run", Word, Wires.runValid, Wires.runReady, Wires.next⟩,
    ⟨port "p" "skip", Unit, Wires.skipValid, Wires.skipReady, fun _ => ()⟩,
    ⟨port "p" "lose", Fetched, Wires.loseValid, fun _ => 1#1, fun v => (v.comePc, v.insn)⟩]
  outs := [⟨port "p" "guess", Word, fun _ => 1#1, Wires.guessReady, Wires.guess⟩]

theorem pins_fit : pins.Fits (pcUnit "p") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) := [.inp (port "p" "run"), .inp (port "p" "skip"),
  .inp (port "p" "come"), .inp (port "p" "lose"), .out (port "p" "guess")]

/-- `full`: an instruction is coming, at `pc`.  `goodF` and `goodN` say if this is `far` or
`near`, unless the comparison is `late`. -/
structure Regs where
  (far near pc : Word) (jumped full late goodF goodN : BitVec 1)

def Regs.want (r : Regs) : Word := if r.jumped = 1#1 then r.far else r.near
def Regs.good (r : Regs) : BitVec 1 := if r.jumped = 1#1 then r.goodF else r.goodN

def Wires.runs (v : Wires) : BitVec 1 := v.runValid &&& v.runReady

def machine : Machine Wires Regs where
  start r := r.jumped = 0#1 ∧ r.near = 0#32 ∧ r.full = 0#1 ∧ r.late = 0#1
  wires r v := v.runReady = r.full &&& (~~~r.late &&& r.good) ∧
    v.skipReady = r.full &&& (~~~r.late &&& ~~~r.good) ∧ v.comeReady = ~~~r.full ||| v.runs
  next r v :=
    let test (x : Word) : BitVec 1 := if r.late = 1#1 then .ofBool (r.pc == r.want) else
      .ofBool (v.comePc == if v.runs = 1#1 then x else r.want)
    let new := v.comeReady ||| r.late
    { far := if v.runs = 1#1 then v.target else r.far
      near := if v.runs = 1#1 then v.near else r.near
      jumped := if v.runs = 1#1 then v.jump else r.jumped
      pc := if v.comeReady = 1#1 then v.comePc else r.pc
      full := if v.comeReady = 1#1 then v.comeValid else
        if v.skipValid &&& v.skipReady = 1#1 then 0#1 else r.full
      late := v.runs &&& (v.indirect &&& v.comeValid)
      goodF := if new = 1#1 then test v.target else r.goodF
      goodN := if new = 1#1 then test v.next4 else r.goodN }

/-- What the registers mean. -/
def Rel (r : Regs) (s : Word × List Word) : Prop := s = (r.want, held r.full r.pc) ∧
  (r.late = 1#1 → r.full = 1#1) ∧
  (r.full = 1#1 → r.late = 0#1 → (r.good = 1#1 ↔ r.pc = r.want))

theorem machine_obeys : machine.Obeys (pcUnit "p") (.line order) pins Rel :=
  .of_line (fun v => [⟨v.runReady, v.runValid, .inp (port "p" "run") ⟨_, v.next⟩⟩,
      ⟨v.skipReady, v.skipValid, .inp (port "p" "skip") ⟨Unit, ()⟩⟩,
      ⟨v.comeReady, v.comeValid, .inp (port "p" "come") ⟨_, v.comePc⟩⟩,
      ⟨1#1, v.loseValid, .inp (port "p" "lose") ⟨Fetched, (v.comePc, v.insn)⟩⟩,
      ⟨1#1, v.guessReady, .out (port "p" "guess") ⟨_, v.guess⟩⟩])
    (fun _ => rfl) (by decide)
    (fun _ => (List.perm_append_comm (l₁ := [_, _, _, _]) (l₂ := [_])).trans
      (.cons _ (.trans (.cons _ (.swap _ _ _)) (.swap _ _ _))))
    (by decide)
    (fun r hr => ⟨_, rfl, by simp [Regs.want, hr.1, hr.2, held], by simp [hr.2]⟩) (by
      rintro r v _ ⟨h₁, h₂, h₃⟩ ⟨rfl, hl, h⟩
      have next : v.runs = 1#1 → (machine.next r v).want = v.next := by
        simp +contextual [machine, Regs.want, Wires.next]
      have stay : v.runs = 0#1 → (machine.next r v).want = r.want := by
        simp +contextual [machine, Regs.want]
      have runs : v.runs = v.runValid &&& v.runReady := rfl
      have idle : ∀ s, (pcUnit "p").evFires
          ((if v.loseValid = 1#1 then [.inp (port "p" "lose") ⟨Fetched, (v.comePc, v.insn)⟩] else []) ++
            if v.guessReady = 1#1 then [.out (port "p" "guess") ⟨Word, v.guess⟩] else []) s s := by
        intro s
        split <;> (split <;> simp)
      refine ⟨_, ?_, rfl, ?_, ?_⟩
      · generalize (machine.next r v).want = w at *
        rcases bit_cases r.full with f | f <;> rcases bit_cases r.late with l | l <;>
          rcases bit_cases r.good with g | g <;> rcases bit_cases v.runValid with a | a <;>
          rcases bit_cases v.skipValid with b | b <;> rcases bit_cases v.comeValid with c | c <;>
          simp only [f, l, g, a] at h h₁ h₂ runs <;> simp at h h₁ h₂ runs <;>
          simp only [runs, f] at next stay h₃ <;> simp at next stay h₃ <;>
          simp [machine, held, Offer.shown, f, a, b, c, h₁, h₂, h₃, next, stay, h, runs, idle]
      · simp only [machine, h₃, runs, h₁]
        rcases bit_cases r.full with f | f <;> rcases bit_cases v.runValid with a | a <;>
          simp [f, a] at hl ⊢ <;> grind
      · simp only [machine, Regs.good, Regs.want, h₃, runs] at *
        generalize v.runReady = rr at *
        generalize v.skipReady = sr at *
        subst h₁ h₂
        clear runs next stay h₃ idle
        rcases bit_cases r.full with f | f <;> rcases bit_cases r.late with l | l <;>
          rcases bit_cases v.runValid with a | a <;> rcases bit_cases r.jumped with j | j <;>
          rcases bit_cases r.goodF with g | g <;> rcases bit_cases r.goodN with g' | g' <;>
          simp [f, l, a, j, g, g'] at h hl ⊢ <;> grind [Wires.near])

/-! ## The netlist

`far`, `near` and `pc` are `bus 32 1000`, `1100` and `1200`; `want` is `bus 32 1300` and `guess`
is `bus 32 1400`; `full`, `late`, `jumped`, `goodF` and `goodN` are the nets 40 to 44. -/

open Gate in
def core : List Cell := [
  mux 32 (bus 32 1100) (bus 32 1000) 42 1300, mux 1 [.net 44] [.net 43] 42 20,
  -- on the right path, or on the wrong one
  not 41 22, not 20 23, all [40, 22, 20] 6, all [40, 22, 23] 10,
  all [5, 6] 15, all [9, 10] 16, not 40 18, any [18, 15] 4,
  -- the registers
  mux 1 [.net 40] [.zero] 16 24, mux 1 [.net 24] [.net 3] 4 25, reg 1 [.net 25] 40,
  all [15, 7, 3] 26, reg 1 [.net 26] 41,
  load 1 [.net 8] 15 42, load 32 (bus 32 300) 15 1000,
  mux 32 (bus 32 400) (bus 32 200) 7 1600, load 32 (bus 32 1600) 15 1100,
  load 32 (bus 32 100) 4 1200,
  -- the comparisons, chosen when they are done
  eq 32 (bus 32 100) (bus 32 300) 27, eq 32 (bus 32 100) (bus 32 400) 28,
  eq 32 (bus 32 100) (bus 32 1300) 29, eq 32 (bus 32 1200) (bus 32 1300) 30,
  mux 1 [.net 29] [.net 27] 15 31, mux 1 [.net 31] [.net 30] 41 32,
  mux 1 [.net 29] [.net 28] 15 33, mux 1 [.net 33] [.net 30] 41 34,
  any [4, 41] 35, load 1 [.net 32] 35 43, load 1 [.net 34] 35 44]

/-- The guesses.  Net 10 says that this cycle corrects the last one.

The next address to guess is `bus 32 1500`.  The table has the target of a jump, 30 bits, and 9
bits of its address, negated: at the start no address is in it.  A counter is stored with its
top bit negated, so that all start at "likely, but not sure". -/
def guesses : List Cell := open Gate in [
  mux 32 (bus 32 1500) (bus 32 1300) 10 1400,
  -- the table: is the address there, and is the jump likely?
  ⟨"targets", ram 5 39 (.net 2) (bus 5 1702) (bus 30 1302 ++ bus 9 60) (.net 51)
    [(bus 5 1502, bus 39 1800)]⟩,
  ⟨"guess_tag", .unary .not false 9 9 (bus 9 1507) (bus 9 70)⟩,
  ⟨"last_tag", .unary .not false 9 9 (bus 9 1707) (bus 9 60)⟩,
  eq 9 (bus 9 1830) (bus 9 70) 50, not 90 91, all [50, 91] 52, all [52, 12] 53,
  add 32 (bus 32 1300) ([.zero, .zero, .net 12] ++ List.replicate 29 .zero) 1900,
  add 32 (bus 32 1500) ([.zero, .zero, .net 12] ++ List.replicate 29 .zero) 1940,
  mux 32 (bus 32 1940) ([.zero, .zero] ++ bus 30 1800) 53 1980,
  mux 32 (bus 32 1980) (bus 32 1900) 10 2020, reg 32 (bus 32 2020) 1500,
  -- the epoch, and what to note
  xor 1 [.net 45] [.net 10] 46, reg 1 [.net 46] 45, not 10 54, all [50, 54] 47,
  -- the last instruction that ran, and the one before
  load 32 (bus 32 1200) 15 1700, load 8 (bus 8 1702) 15 2100, load 1 [.net 13] 15 55,
  any [8, 7] 56, load 1 [.net 56] 15 57, reg 1 [.net 15] 58, all [10, 57] 51,
  -- which way the last jumps went, for the instructions that ran and for the guesses
  any [55, 57] 59, all [58, 59] 80,
  mux 8 (bus 8 2110) ([.net 57] ++ bus 7 2110) 80 2120, reg 8 (bus 8 2120) 2110,
  load 8 (bus 8 2110) 58 2130,
  mux 8 (bus 8 2140) ([.net 91] ++ bus 7 2140) 50 2150, mux 8 (bus 8 2140) (bus 8 2150) 12 2160,
  mux 8 (bus 8 2160) (bus 8 2120) 10 2170, reg 8 (bus 8 2170) 2140,
  -- where the next counter is
  mux 8 (bus 8 1502) (bus 8 1302) 10 2180, mux 8 (bus 8 2140) (bus 8 2120) 10 2190,
  xor 8 (bus 8 2180) (bus 8 2190) 2200, any [12, 10] 81, load 8 (bus 8 2200) 81 2210,
  ⟨"likely", ram 8 1 (.net 2) (bus 8 2230) [.net 86] (.net 82) [(bus 8 2210, [.net 90])]⟩,
  -- count, in three steps: find the counter, add or subtract, write
  xor 8 (bus 8 2100) (bus 8 2130) 2240, reg 8 (bus 8 2240) 2220, reg 1 [.net 80] 83,
  reg 1 [.net 57] 84,
  ⟨"counters", ram 8 2 (.net 2) (bus 8 2230) (bus 2 85) (.net 82) [(bus 8 2220, bus 2 92)]⟩,
  not 93 94, all [94, 92] 95, any [94, 92] 96, not 92 97, all [94, 97] 98, any [94, 97] 99,
  mux 1 [.net 95] [.net 96] 84 100000, not 100000 100001, mux 1 [.net 98] [.net 99] 84 100002,
  reg 8 (bus 8 2220) 2230, reg 1 [.net 83] 82, reg 2 [.net 100002, .net 100001] 85]

def rtl : YosysModule where
  name := "pc_unit"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"come_valid", .input, [.net 3]⟩,
    ⟨"come_ready", .output, [.net 4]⟩, ⟨"come_pc", .input, bus 32 100⟩,
    ⟨"run_valid", .input, [.net 5]⟩, ⟨"run_ready", .output, [.net 6]⟩,
    ⟨"jump", .input, [.net 8]⟩, ⟨"indirect", .input, [.net 7]⟩, ⟨"target", .input, bus 32 300⟩,
    ⟨"ptr", .input, bus 32 200⟩, ⟨"next4", .input, bus 32 400⟩,
    ⟨"skip_valid", .input, [.net 9]⟩, ⟨"skip_ready", .output, [.net 10]⟩,
    ⟨"lose_valid", .input, [.net 11]⟩, ⟨"insn", .input, bus 32 500⟩,
    ⟨"guess_ready", .input, [.net 12]⟩, ⟨"guess", .output, bus 32 1400⟩,
    ⟨"epoch", .output, [.net 45]⟩, ⟨"tags", .output, [.net 46, .net 47]⟩, ⟨"run_hit", .input, [.net 13]⟩]
  cells := core ++ guesses
  inits := (40, false) :: (41, false) :: (42, false) :: (List.range 32).map (fun k => (1100 + k, false)) ++
    (45, false) :: (List.range 32).map (fun k => (1500 + k, false))
  netnames := []

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  have h : ∀ c ∈ core, cellValid env c := fun c hc => hv.2 c (List.mem_append_left _ hc)
  gates! [core] at h
  refine ⟨fun t => ⟨evalBitsW env t 32 (bus 32 1000), evalBitsW env t 32 (bus 32 1100),
      evalBitsW env t 32 (bus 32 1200), evalBitsW env t 1 [.net 42], evalBitsW env t 1 [.net 40],
      evalBitsW env t 1 [.net 41], evalBitsW env t 1 [.net 43], evalBitsW env t 1 [.net 44]⟩,
    ⟨evalBitsW_zero_of_inits _ 0#1 hv, evalBitsW_zero_of_inits _ 0#32 hv,
      evalBitsW_zero_of_inits _ 0#1 hv, evalBitsW_zero_of_inits _ 0#1 hv⟩, fun t => ?_⟩
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3], evalBitsW env t 1 [.net 4],
      evalBitsW env t 32 (bus 32 100), evalBitsW env t 1 [.net 5], evalBitsW env t 1 [.net 6],
      evalBitsW env t 1 [.net 8], evalBitsW env t 1 [.net 7], evalBitsW env t 32 (bus 32 300),
      evalBitsW env t 32 (bus 32 200), evalBitsW env t 32 (bus 32 400), evalBitsW env t 1 [.net 9],
      evalBitsW env t 1 [.net 10], evalBitsW env t 1 [.net 11], evalBitsW env t 32 (bus 32 500),
      evalBitsW env t 1 [.net 12], evalBitsW env t 32 (bus 32 1400)⟩ := rfl
  rw [ports]
  simp only [machine, Wires.runs, Wires.near, Regs.good, Regs.want, h]
  clear * -
  generalize evalBitsW env t 1 [.net 40] = full
  generalize evalBitsW env t 1 [.net 41] = late
  generalize evalBitsW env t 1 [.net 5] = r
  generalize evalBitsW env t 1 [.net 9] = s
  generalize (if evalBitsW env t 1 [.net 42] = 1#1 then evalBitsW env t 1 [.net 43] else
    evalBitsW env t 1 [.net 44]) = good
  rcases bit_cases full with rfl | rfl <;> rcases bit_cases late with rfl | rfl <;>
    rcases bit_cases r with rfl | rfl <;> rcases bit_cases s with rfl | rfl <;>
    rcases bit_cases good with rfl | rfl <;> simp

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (pcUnit "p") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.PcUnit

#print axioms Graphiti.AtomicActions.Rv32.PcUnit.rtl_tracks
