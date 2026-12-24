/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Ram
import Graphiti.Projects.AtomicActions.Lowering.Steady
import Graphiti.Projects.AtomicActions.Examples.PipelinedCpu

/-!
# Example: the pipelined processor, down to a netlist

The design of `PipelinedCpu.lean`, unchanged, with 8 registers of 16 bits that
start at zero.  In the design an instruction carries its operation as a
function; `Code.decode` says which bits stand for which function.

Compared to `PairSumRTL.lean`: a memory, a rule whose firing depends on data (the
hazard), and state that is in no register (the scoreboard, the sources of an issued
instruction).

Written by a model that followed the skill `lower-actions-to-rtlil`.
-/

namespace Graphiti.AtomicActions.Cpu

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering

/-! ## The pinout -/

abbrev Reg := BitVec 3
abbrev Word := BitVec 16

/-- An instruction as bits. -/
structure Code where
  (op : BitVec 2) (src1 src2 dst : Reg) (imm : Word)

/-- The operations: add, subtract, and, add a constant. -/
def alu16 (op : BitVec 2) (imm x y : Word) : Word :=
  if op = 0#2 then x + y else if op = 1#2 then x - y else if op = 2#2 then x &&& y else x + imm

def Code.decode (c : Code) : Instr Reg Word := ⟨(c.src1, c.src2), c.dst, alu16 c.op c.imm⟩

/-- The wires of the netlist in one cycle, except the clock. -/
structure Wires where
  (inValid : BitVec 1) (inReady : BitVec 1) (inCode : Code)
  (outValid : BitVec 1) (outReady : BitVec 1) (outReg : Reg) (outData : Word)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("in_valid", .input, 1), ("in_ready", .output, 1),
    ("in_op", .input, 2), ("in_src1", .input, 3), ("in_src2", .input, 3), ("in_dst", .input, 3),
    ("in_imm", .input, 16), ("out_valid", .output, 1), ("out_ready", .input, 1),
    ("out_reg", .output, 3), ("out_data", .output, 16)]
  clock := "clk"
  read w := ⟨w "in_valid" 1, w "in_ready" 1,
    ⟨w "in_op" 2, w "in_src1" 3, w "in_src2" 3, w "in_dst" 3, w "in_imm" 16⟩,
    w "out_valid" 1, w "out_ready" 1, w "out_reg" 3, w "out_data" 16⟩
  ins := [⟨port "cpu" "in", Instr Reg Word, Wires.inValid, Wires.inReady, (·.inCode.decode)⟩]
  outs := [⟨port "cpu" "out", Reg × Word, Wires.outValid, Wires.outReady,
    fun v => (v.outReg, v.outData)⟩]

/-- The processor with registers that start at zero. -/
abbrev cpu16 : Design String ((Reg → Word) × PipeRest Reg Word) := pipelined fun _ => 0#16

theorem pins_fit : pins.Fits cpu16.toModule := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## One clock cycle

One place and a "full" bit for each queue: `f`, `d`, `e`, `o`.  In a cycle: `in` and
`out`, in any order, then `commit`, `exec`, `issue`, each if it can.  Later steps
see what the earlier ones free, and `in` sees what `issue` will free, so all of them
can happen in one cycle.

`issue` stalls when it reads the destination of `d` or `e`, also if `e` commits in
this cycle: the memory still shows the old word. -/

structure Regs where
  rf : Reg → Word
  (fFull : BitVec 1) (f : Code)
  (dFull : BitVec 1) (dOp : BitVec 2) (dDst : Reg) (dImm x y : Word)
  (eFull : BitVec 1) (e : Reg × Word)
  (oFull : BitVec 1) (o : Reg × Word)

namespace Regs

/-- The output register is free, or freed in this cycle. -/
def room (r : Regs) (v : Wires) : BitVec 1 := ~~~r.oFull ||| v.outReady

def commits (r : Regs) (v : Wires) : BitVec 1 := r.eFull &&& r.room v

def eFree (r : Regs) (v : Wires) : BitVec 1 := ~~~r.eFull ||| r.commits v

def execs (r : Regs) (v : Wires) : BitVec 1 := r.dFull &&& r.eFree v

def dFree (r : Regs) (v : Wires) : BitVec 1 := ~~~r.dFull ||| r.execs v

/-- The waiting instruction reads register `a`. -/
def reads (r : Regs) (a : Reg) : BitVec 1 :=
  BitVec.ofBool (r.f.src1 == a) ||| BitVec.ofBool (r.f.src2 == a)

/-- It reads a register with a write in flight. -/
def hazard (r : Regs) : BitVec 1 := r.dFull &&& r.reads r.dDst ||| r.eFull &&& r.reads r.e.1

/-- It can be issued, if there is room. -/
def able (r : Regs) : BitVec 1 := r.fFull &&& ~~~r.hazard

def issues (r : Regs) (v : Wires) : BitVec 1 := r.able &&& r.dFree v

def ready (r : Regs) (v : Wires) : BitVec 1 := ~~~r.fFull ||| r.issues v

def next (r : Regs) (v : Wires) : Regs where
  rf := if r.commits v = 1#1 then upd r.rf r.e else r.rf
  fFull := if r.ready v = 1#1 then v.inValid else r.fFull
  f := if r.ready v = 1#1 then v.inCode else r.f
  dFull := if r.dFree v = 1#1 then r.able else r.dFull
  dOp := if r.issues v = 1#1 then r.f.op else r.dOp
  dDst := if r.issues v = 1#1 then r.f.dst else r.dDst
  dImm := if r.issues v = 1#1 then r.f.imm else r.dImm
  x := if r.issues v = 1#1 then r.rf r.f.src1 else r.x
  y := if r.issues v = 1#1 then r.rf r.f.src2 else r.y
  eFull := if r.eFree v = 1#1 then r.dFull else r.eFull
  e := if r.execs v = 1#1 then (r.dDst, alu16 r.dOp r.dImm r.x r.y) else r.e
  oFull := if r.room v = 1#1 then r.eFull else r.oFull
  o := if r.commits v = 1#1 then r.e else r.o

end Regs

def machine : Machine Wires Regs where
  start r := (r.rf = fun _ => 0#16) ∧ r.fFull = 0#1 ∧ r.dFull = 0#1 ∧ r.eFull = 0#1 ∧ r.oFull = 0#1
  wires r v := v.inReady = r.ready v ∧ v.outValid = r.oFull ∧ (v.outReg, v.outData) = r.o
  next := Regs.next

/-- A state of the pipeline: the scoreboard follows from the stages. -/
abbrev pipe (rf : Reg → Word) (q : List (Instr Reg Word)) (d : List (Tok Reg Word))
    (e o : List (Reg × Word)) : (Reg → Word) × PipeRest Reg Word :=
  pst rf q d e ((inflight d e).map Prod.fst) o

/-- The issued instruction.  Its sources `src` are in no register: nobody reads them. -/
def Regs.tok (r : Regs) (src : Reg × Reg) : Tok Reg Word :=
  (⟨src, r.dDst, alu16 r.dOp r.dImm⟩, r.x, r.y)

/-- The registers as a state of the design. -/
def Regs.toState (r : Regs) (src : Reg × Reg) : (Reg → Word) × PipeRest Reg Word :=
  pipe r.rf (held r.fFull r.f.decode) (held r.dFull (r.tok src))
    (held r.eFull r.e) (held r.oFull r.o)

/-! ### The phases of a cycle

Each looks only at the bits of the queues it touches.  `does_issue` also depends on the
hazard, so its condition is a parameter, `go`. -/

section

variable {rf : Reg → Word} {q : List (Instr Reg Word)} {d : List (Tok Reg Word)}
  {e o : List (Reg × Word)} {f g : BitVec 1}

theorem fires_out (rdy : BitVec 1) {x} : cpu16.toModule.evFires
    (if f = 1#1 ∧ rdy = 1#1 then [.out (port "cpu" "out") ⟨_, x⟩] else [])
    (pipe rf q d e (held f x)) (pipe rf q d e (held (f &&& ~~~rdy) x)) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases rdy with rfl | rfl <;>
    simp [held, pipelined_out]

theorem fires_in {p : Prop} [Decidable p] {i} : cpu16.toModule.evFires
    (if p then [.inp (port "cpu" "in") ⟨_, i⟩] else [])
    (pipe rf q d e o) (pipe rf (q ++ if p then [i] else []) d e o) := by
  split <;> simp [pipelined_in]

theorem does_commit {x y} :
    Does cpu16.toModule (pipe rf q d (held f x) (held g y)) []
    (pipe (if f &&& ~~~g = 1#1 then upd rf x else rf) q d (held (f &&& g) x)
      (held (f ||| g) (if f &&& ~~~g = 1#1 then x else y))) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases g with rfl | rfl <;> simp [held]
  all_goals first
    | exact .refl
    | exact .fire (by simp [pipelined]) (commit_fire.mpr ⟨x, [], _, rfl, rfl, rfl⟩)

theorem does_exec {t x} :
    Does cpu16.toModule (pipe rf q (held f t) (held g x) o) []
    (pipe rf q (held (f &&& g) t)
      (held (f ||| g) (if f &&& ~~~g = 1#1 then compute t else x)) o) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases g with rfl | rfl <;> simp [held]
  all_goals first
    | exact .refl
    | exact .fire (by simp [pipelined]) (exec_fire.mpr ⟨t, [], rfl, rfl⟩)

theorem does_issue {go : BitVec 1} {i t} (h : go = 1#1 → f = 1#1 ∧ g = 0#1 ∧
      ∀ x ∈ e, x.1 ≠ i.src.1 ∧ x.1 ≠ i.src.2) :
    Does cpu16.toModule (pipe rf (held f i ++ q) (held g t) e o) []
      (pipe rf (held (f &&& ~~~go) i ++ q)
        (held (g ||| go) (if go = 1#1 then (i, rf i.src.1, rf i.src.2) else t)) e o) := by
  rcases bit_cases go with rfl | rfl
  · rcases bit_cases f with rfl | rfl <;> simpa using .refl
  · obtain ⟨rfl, rfl, h⟩ := h rfl
    refine .fire (by simp [pipelined]) (issue_fire.mpr ⟨i, q, rfl, ?_, ?_⟩)
    · simpa [held, inflight] using h
    · simp [held, inflight, compute]

end

instance : DecidableRel cpu16.matrix :=
  inferInstanceAs (DecidableRel (CM.derived
    (CM.sum (regfile "x" fun _ : Reg => 0#16).owns CM.readsBeforeWrite (pipeRestCM Reg Word)) _ _))

/-- `in` and `out` use different queues, so they can be used in any order. -/
theorem ports_commute :
    PortsCommute cpu16.toModule pins.refs fun s => ∃ rf q d e o, s = pipe rf q d e o where
  stays := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) - _ _ ⟨rf, q, d, e, o, rfl⟩ h
    · obtain ⟨-, i, -, rfl⟩ := pipelined_in.mp h
      exact ⟨_, _, _, _, _, rfl⟩
    · obtain ⟨-, x, o', -, -, rfl⟩ := pipelined_out.mp h
      exact ⟨_, _, _, _, _, rfl⟩
  swap := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) (⟨p', v'⟩ | ⟨p', v'⟩) he hf hn _ s' ⟨rf, q, d, e, o, rfl⟩ <;>
      simp [pins, Pinout.refs, Ev.ref] at he hf hn <;> subst he hf <;>
      simp [evFires_cons, pipelined_in, pipelined_out] <;> grind [pipelined_in, pipelined_out]

theorem Regs.reads_zero {r : Regs} {a : Reg} :
    r.reads a = 0#1 ↔ a ≠ r.f.src1 ∧ a ≠ r.f.src2 := by
  rw [Regs.reads]
  cases h₁ : r.f.src1 == a <;> cases h₂ : r.f.src2 == a <;> simp <;> grind

/-- Without a hazard, the sources are not written by the stages ahead. -/
theorem Regs.clear {r : Regs} (h : r.hazard = 0#1) :
    (r.dFull = 1#1 → r.dDst ≠ r.f.src1 ∧ r.dDst ≠ r.f.src2) ∧
      (r.eFull = 1#1 → r.e.1 ≠ r.f.src1 ∧ r.e.1 ≠ r.f.src2) := by
  simp only [← Regs.reads_zero]
  rw [Regs.hazard] at h
  rcases bit_cases r.dFull with hd | hd <;> rcases bit_cases r.eFull with he | he <;>
    simp_all

/-- Without a hazard and with the output taken, a full pipeline moves as a whole. -/
theorem Regs.all_fire {r : Regs} {v : Wires} (hf : r.fFull = 1#1) (hd : r.dFull = 1#1)
    (he : r.eFull = 1#1) (hz : r.hazard = 0#1) (ht : v.outReady = 1#1) :
    r.commits v = 1#1 ∧ r.execs v = 1#1 ∧ r.issues v = 1#1 ∧ r.ready v = 1#1 := by
  simp [Regs.ready, Regs.issues, Regs.able, Regs.dFree, Regs.execs, Regs.eFree, Regs.commits,
    Regs.room, hf, hd, he, hz, ht]

/-- One cycle is the handshakes, then the three rules. -/
theorem cycle (r : Regs) (v : Wires) (src : Reg × Reg) (hw : machine.wires r v) :
    ∃ s, cpu16.toModule.evFires (pins.handshakes v) (r.toState src) s ∧
      Does cpu16.toModule s []
        ((r.next v).toState (if r.issues v = 1#1 then r.f.decode.src else src)) := by
  obtain ⟨h₁, h₂, h₃⟩ := hw
  let new := if v.inValid = 1#1 ∧ v.inReady = 1#1 then [v.inCode.decode] else []
  refine ⟨pipe r.rf (held r.fFull r.f.decode ++ new) (held r.dFull (r.tok src))
    (held r.eFull r.e) (held (r.oFull &&& ~~~v.outReady) r.o), ?_, ?_⟩
  · convert evFires_append.mpr ⟨_, fires_out v.outReady, fires_in (i := v.inCode.decode)
      (p := v.inValid = 1#1 ∧ v.inReady = 1#1)⟩ using 1
    · simp [h₂, Pinout.handshakes, pins, List.filter_cons]
      grind
    · rfl
  have h : Does cpu16.toModule (pipe r.rf (held r.fFull r.f.decode ++ new)
      (held r.dFull (r.tok src)) (held r.eFull r.e) (held (r.oFull &&& ~~~v.outReady) r.o)) _ _ :=
    does_commit.trans <| does_exec.trans <| does_issue (go := r.issues v) ?_
  · convert h using 1 <;> clear h <;>
      rcases bit_cases r.fFull with hf | hf <;> rcases bit_cases r.dFull with hd | hd <;>
      rcases bit_cases r.eFull with he | he <;> rcases bit_cases r.oFull with ho | ho <;>
      rcases bit_cases v.outReady with ht | ht <;> rcases bit_cases r.hazard with hz | hz <;>
      simp [new, h₁, hf, hd, he, ho, ht, hz,
        Regs.toState, held, Regs.next, Regs.ready, Regs.issues, Regs.able, Regs.dFree,
        Regs.execs, Regs.eFree, Regs.commits, Regs.room, Regs.tok, compute, Code.decode]
    all_goals grind [upd, Regs.clear]
  · rcases bit_cases r.fFull with hf | hf <;> rcases bit_cases r.dFull with hd | hd <;>
      rcases bit_cases r.eFull with he | he <;> rcases bit_cases r.oFull with ho | ho <;>
      rcases bit_cases v.outReady with ht | ht <;>
      simp [hf, hd, he, ho, ht, held, Regs.issues, Regs.able, Regs.dFree,
        Regs.execs, Regs.eFree, Regs.commits, Regs.room, Regs.tok, compute, Code.decode]
    all_goals grind [Regs.clear]

/-- With empty queues there is nothing to output. -/
theorem empty_silent {c : Chan Wires} {rf} :
    ¬ CanOutput cpu16.toModule c (pipe rf [] [] [] []) := by
  intro h
  rcases h.now with ⟨v, s', h⟩ | ⟨a, ha, s', h⟩
  · simpa using pipelined_out.mp h
  · simp only [pipelined_internals, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl
    · simpa using issue_fire.mp h
    · simpa using exec_fire.mp h
    · simpa using commit_fire.mp h

/-- While the output is taken, only a hazard stops an instruction. -/
theorem Regs.flow {r r' : Regs} {v : Wires} (hn : r' = r.next v) (h : v.outReady = 1#1) :
    r'.oFull = r.eFull ∧ r'.eFull = r.dFull ∧ r'.dFull = r.able ∧
      r.ready v = ~~~r.fFull ||| r.able := by
  subst hn
  rcases bit_cases r.dFull with hd | hd <;> rcases bit_cases r.eFull with he | he <;>
    simp [Regs.next, Regs.ready, Regs.issues, Regs.dFree, Regs.execs, Regs.eFree, Regs.commits,
      Regs.room, h, hd, he]

theorem machine_implements :
    machine.Implements cpu16.toModule cpu16.matrix pins fun r s => ∃ src, s = r.toState src where
  start := by
    rintro r ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨_, ?_, (0#3, 0#3), rfl⟩
    simp only [Regs.toState, held, h₁, h₂, h₃, h₄, h₅]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  ordered := Pinout.ordered (by check_order)
  cycle := by
    rintro r v _ tr hw ⟨src, rfl⟩ hp -
    obtain ⟨d, hf, hr⟩ := cycle r v src hw
    exact ⟨_, ports_commute.cycle (fun _ => Pinout.mem_refs)
      ((Pinout.handshakes_refs v).nodup (by simp [pins, Pinout.refs]))
      ⟨_, _, _, _, _, rfl⟩ hf hr hp, _, rfl⟩
  outputs := by
    rintro r v _ hrun ⟨src, rfl⟩ c hc hcan htake
    obtain rfl := List.mem_singleton.mp hc
    have w : ∀ t, (v t).outValid = (r t).oFull := fun t => (hrun t).1.2.1
    have fl := fun t => Regs.flow (hrun t).2 (htake t _ hc)
    rcases bit_cases (r 0).oFull with ho | ho
    · rcases bit_cases (r 0).eFull with he | he
      · rcases bit_cases (r 0).dFull with hd | hd
        · rcases bit_cases (r 0).fFull with hf | hf
          · simp only [Regs.toState, held, ho, he, hd, hf] at hcan
            exact (empty_silent hcan).elim
          · exact ⟨3, by simp [w, fl 2, fl 1, fl 0, Regs.able, Regs.hazard, he, hd, hf]⟩
        · exact ⟨2, by simp [w, fl 1, fl 0, hd]⟩
      · exact ⟨1, by simp [w, fl 0, he]⟩
    · exact ⟨0, by simp [w, ho]⟩
  inputs := by
    rintro r v _ hrun - c hc - htake -
    obtain rfl := List.mem_singleton.mp hc
    have w : ∀ t, (v t).inReady = (r t).ready (v t) := fun t => (hrun t).1.1
    have fl := fun t => Regs.flow (hrun t).2 (htake t _ (List.mem_singleton.mpr rfl))
    rcases bit_cases (r 0).able with h₀ | h₀
    · rcases bit_cases (r 1).able with h₁ | h₁
      · have hd : (r 2).dFull = 0#1 := by simp [fl 1, h₁]
        have he : (r 2).eFull = 0#1 := by simp [fl 1, fl 0, h₀]
        refine ⟨2, ?_⟩
        rcases bit_cases (r 2).fFull with hf | hf <;>
          simp [w, (fl 2).2.2.2, Regs.able, Regs.hazard, hd, he, hf]
      · exact ⟨1, by simp [w, fl, h₁]⟩
    · exact ⟨0, by simp [w, fl, h₀]⟩

/-! ## The netlist -/

/-- The register file: written by `commit`, read at the sources in `f`. -/
def rfCell : Cell :=
  ⟨"rf", ram 3 16 (.net 2) (bus 3 151) (bus 16 154) (.net 332)
    [(bus 3 63, bus 16 170), (bus 3 66, bus 16 186)]⟩

/-- Everything but the register file. -/
def core : YosysModule := yosys_eval% {
  name := "pipelined_cpu"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"in_valid", .input, [.net 3]⟩, ⟨"in_ready", .output, [.net 4]⟩, ⟨"in_op", .input, bus 2 5⟩,
    ⟨"in_src1", .input, bus 3 7⟩, ⟨"in_src2", .input, bus 3 10⟩, ⟨"in_dst", .input, bus 3 13⟩,
    ⟨"in_imm", .input, bus 16 16⟩, ⟨"out_valid", .output, [.net 32]⟩,
    ⟨"out_ready", .input, [.net 33]⟩, ⟨"out_reg", .output, bus 3 34⟩,
    ⟨"out_data", .output, bus 16 37⟩]
  cells := [
    -- the ALU: one adder for both additions
    ⟨"is_sub", .binary .eq false false 2 2 1 (bus 2 91) [.one, .zero] [.net 210]⟩,
    ⟨"is_and", .binary .eq false false 2 2 1 (bus 2 91) [.zero, .one] [.net 211]⟩,
    ⟨"is_imm", .binary .eq false false 2 2 1 (bus 2 91) [.one, .one] [.net 212]⟩,
    ⟨"addend", .mux 16 (bus 16 128) (bus 16 96) [.net 212] (bus 16 213)⟩,
    ⟨"sum", .binary .add false false 16 16 16 (bus 16 112) (bus 16 213) (bus 16 229)⟩,
    ⟨"diff", .binary .sub false false 16 16 16 (bus 16 112) (bus 16 128) (bus 16 245)⟩,
    ⟨"conj", .binary .and false false 16 16 16 (bus 16 112) (bus 16 128) (bus 16 261)⟩,
    ⟨"and_or_sum", .mux 16 (bus 16 229) (bus 16 261) [.net 211] (bus 16 277)⟩,
    ⟨"alu", .mux 16 (bus 16 277) (bus 16 245) [.net 210] (bus 16 293)⟩,
    -- which stages move
    ⟨"o_empty", .unary .not false 1 1 [.net 32] [.net 330]⟩,
    ⟨"room", .binary .or false false 1 1 1 [.net 330] [.net 33] [.net 331]⟩,
    ⟨"commits", .binary .and false false 1 1 1 [.net 150] [.net 331] [.net 332]⟩,
    ⟨"e_empty", .unary .not false 1 1 [.net 150] [.net 333]⟩,
    ⟨"e_free", .binary .or false false 1 1 1 [.net 333] [.net 332] [.net 334]⟩,
    ⟨"execs", .binary .and false false 1 1 1 [.net 90] [.net 334] [.net 335]⟩,
    ⟨"d_empty", .unary .not false 1 1 [.net 90] [.net 336]⟩,
    ⟨"d_free", .binary .or false false 1 1 1 [.net 336] [.net 335] [.net 337]⟩,
    -- the scoreboard
    ⟨"src1_d", .binary .eq false false 3 3 1 (bus 3 63) (bus 3 93) [.net 338]⟩,
    ⟨"src2_d", .binary .eq false false 3 3 1 (bus 3 66) (bus 3 93) [.net 339]⟩,
    ⟨"reads_d", .binary .or false false 1 1 1 [.net 338] [.net 339] [.net 340]⟩,
    ⟨"src1_e", .binary .eq false false 3 3 1 (bus 3 63) (bus 3 151) [.net 341]⟩,
    ⟨"src2_e", .binary .eq false false 3 3 1 (bus 3 66) (bus 3 151) [.net 342]⟩,
    ⟨"reads_e", .binary .or false false 1 1 1 [.net 341] [.net 342] [.net 343]⟩,
    ⟨"hazard_d", .binary .and false false 1 1 1 [.net 90] [.net 340] [.net 344]⟩,
    ⟨"hazard_e", .binary .and false false 1 1 1 [.net 150] [.net 343] [.net 345]⟩,
    ⟨"hazard", .binary .or false false 1 1 1 [.net 344] [.net 345] [.net 346]⟩,
    ⟨"no_hazard", .unary .not false 1 1 [.net 346] [.net 347]⟩,
    ⟨"able", .binary .and false false 1 1 1 [.net 60] [.net 347] [.net 348]⟩,
    ⟨"issues", .binary .and false false 1 1 1 [.net 348] [.net 337] [.net 349]⟩,
    ⟨"f_empty", .unary .not false 1 1 [.net 60] [.net 350]⟩,
    ⟨"ready", .binary .or false false 1 1 1 [.net 350] [.net 349] [.net 4]⟩,
    -- the stages
    ⟨"fFull_reg", .dffe 1 true true [.net 2] [.net 3] [.net 4] [.net 60]⟩,
    ⟨"fOp_reg", .dffe 2 true true [.net 2] (bus 2 5) [.net 4] (bus 2 61)⟩,
    ⟨"fSrc1_reg", .dffe 3 true true [.net 2] (bus 3 7) [.net 4] (bus 3 63)⟩,
    ⟨"fSrc2_reg", .dffe 3 true true [.net 2] (bus 3 10) [.net 4] (bus 3 66)⟩,
    ⟨"fDst_reg", .dffe 3 true true [.net 2] (bus 3 13) [.net 4] (bus 3 69)⟩,
    ⟨"fImm_reg", .dffe 16 true true [.net 2] (bus 16 16) [.net 4] (bus 16 72)⟩,
    ⟨"dFull_reg", .dffe 1 true true [.net 2] [.net 348] [.net 337] [.net 90]⟩,
    ⟨"dOp_reg", .dffe 2 true true [.net 2] (bus 2 61) [.net 349] (bus 2 91)⟩,
    ⟨"dDst_reg", .dffe 3 true true [.net 2] (bus 3 69) [.net 349] (bus 3 93)⟩,
    ⟨"dImm_reg", .dffe 16 true true [.net 2] (bus 16 72) [.net 349] (bus 16 96)⟩,
    ⟨"x_reg", .dffe 16 true true [.net 2] (bus 16 170) [.net 349] (bus 16 112)⟩,
    ⟨"y_reg", .dffe 16 true true [.net 2] (bus 16 186) [.net 349] (bus 16 128)⟩,
    ⟨"eFull_reg", .dffe 1 true true [.net 2] [.net 90] [.net 334] [.net 150]⟩,
    ⟨"eDst_reg", .dffe 3 true true [.net 2] (bus 3 93) [.net 335] (bus 3 151)⟩,
    ⟨"eVal_reg", .dffe 16 true true [.net 2] (bus 16 293) [.net 335] (bus 16 154)⟩,
    ⟨"oFull_reg", .dffe 1 true true [.net 2] [.net 150] [.net 331] [.net 32]⟩,
    ⟨"oDst_reg", .dffe 3 true true [.net 2] (bus 3 151) [.net 332] (bus 3 34)⟩,
    ⟨"oVal_reg", .dffe 16 true true [.net 2] (bus 16 154) [.net 332] (bus 16 37)⟩]
  inits := [(32, false), (60, false), (90, false), (150, false)]
  netnames := [("fFull", [.net 60]), ("fOp", bus 2 61), ("fSrc1", bus 3 63), ("fSrc2", bus 3 66),
    ("fDst", bus 3 69), ("fImm", bus 16 72), ("dFull", [.net 90]), ("dOp", bus 2 91),
    ("dDst", bus 3 93), ("dImm", bus 16 96), ("x", bus 16 112), ("y", bus 16 128),
    ("eFull", [.net 150]), ("eDst", bus 3 151), ("eVal", bus 16 154)] }

def rtl : YosysModule := { core with cells := rfCell :: core.cells }

def regs (env : NetEnv) (rf : Reg → Word) (t : Nat) : Regs where
  rf := rf
  fFull := rtl.netSig env "fFull" 1 t
  f := ⟨rtl.netSig env "fOp" 2 t, rtl.netSig env "fSrc1" 3 t, rtl.netSig env "fSrc2" 3 t,
    rtl.netSig env "fDst" 3 t, rtl.netSig env "fImm" 16 t⟩
  dFull := rtl.netSig env "dFull" 1 t
  dOp := rtl.netSig env "dOp" 2 t
  dDst := rtl.netSig env "dDst" 3 t
  dImm := rtl.netSig env "dImm" 16 t
  x := rtl.netSig env "x" 16 t
  y := rtl.netSig env "y" 16 t
  eFull := rtl.netSig env "eFull" 1 t
  e := (rtl.netSig env "eDst" 3 t, rtl.netSig env "eVal" 16 t)
  oFull := rtl.portSig env "out_valid" 1 t
  o := (rtl.portSig env "out_reg" 3 t, rtl.portSig env "out_data" 16 t)

/-- The ALU of the netlist adds in one place. -/
theorem alu16_shared {op : BitVec 2} {imm x y : Word} : alu16 op imm x y =
    evalMux (evalMux (x + evalMux y imm (.ofBool (op == 3#2))) (x &&& y) (.ofBool (op == 2#2)))
      (x - y) (.ofBool (op == 1#2)) := by
  have : op = 0#2 ∨ op = 1#2 ∨ op = 2#2 ∨ op = 3#2 := by revert op; decide
  rcases this with rfl | rfl | rfl | rfl <;> simp [alu16]

/-! A register that is written or kept, field by field and word by word: this is how the
netlist stores it. -/

section

variable {p : Prop} [Decidable p]

theorem code_ite {a b : Code} : (if p then a else b) = ⟨if p then a.op else b.op,
    if p then a.src1 else b.src1, if p then a.src2 else b.src2, if p then a.dst else b.dst,
    if p then a.imm else b.imm⟩ := by
  split <;> rfl

theorem upd_ite {rf : Reg → Word} {x : Reg × Word} :
    (if p then upd rf x else rf) = fun a => if p ∧ a = x.1 then x.2 else rf a := by
  funext a
  split <;> simp [upd, *]

end

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  obtain ⟨f, h0, hs, hr⟩ := ram_valid hmem
  refine ⟨fun t => regs env (f t) t, ⟨h0, evalBitsW_zero_of_inits (rtl.netBits "fFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "dFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "eFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.portBits "out_valid") 0#1 hv⟩, fun t => ?_⟩
  yosys_simp [core, beq_extended, beq_extended_const] at h
  yosys_simp [bus, List.range_succ] at hr hs
  have gates : let r := regs env (f t) t; let v := pins.view rtl env t
      r.room v = evalBitsW env t 1 [.net 331] ∧ r.commits v = evalBitsW env t 1 [.net 332] ∧
      r.eFree v = evalBitsW env t 1 [.net 334] ∧ r.execs v = evalBitsW env t 1 [.net 335] ∧
      r.dFree v = evalBitsW env t 1 [.net 337] ∧ r.able = evalBitsW env t 1 [.net 348] ∧
      r.issues v = evalBitsW env t 1 [.net 349] ∧ r.ready v = evalBitsW env t 1 [.net 4] := by
    yosys_simp [rtl, core, regs, Pinout.view, pins, Regs.ready, Regs.issues, Regs.able,
      Regs.hazard, Regs.reads, Regs.dFree, Regs.execs, Regs.eFree, Regs.commits, Regs.room]
    simp only [h, BitVec.ofBool_or_ofBool]
    trivial
  simp only [machine, Regs.next, gates, alu16_shared, upd_ite, code_ite, pair_ite]
  yosys_simp [rtl, core, regs, Pinout.view, pins]
  simp only [h, hs, hr]
  trivial

/-! ## The result -/

theorem correct_of_lowers {rtl : YosysModule} (h : Lowers cpu16.toModule cpu16.matrix rtl pins) :
    circuit rtl pins ⊑_sync downliftRV (isa (R := Reg) (V := Word) fun _ => 0#16) :=
  h.refines pins_fit pipelined_refines_isa_graphiti

/-- The netlist implements the design: it runs, follows the rules, and makes
progress. -/
theorem rtl_lowers : Lowers cpu16.toModule cpu16.matrix rtl pins :=
  Machine.lowers rfl (by decide +kernel) (by decide +kernel) rtl_computes machine_implements

/-- So it implements the instruction set. -/
theorem rtl_correct :
    circuit rtl pins ⊑_sync downliftRV (isa (R := Reg) (V := Word) fun _ => 0#16) :=
  correct_of_lowers rtl_lowers

/-- An offer stays until it is taken, and `in_ready` until something comes. -/
theorem rtl_steady : Steady rtl pins := Machine.steady rtl_computes fun r v v' h h' => by
  obtain ⟨h₁, h₂, h₃⟩ := h
  obtain ⟨h₁', h₂', h₃'⟩ := h'
  simp only [pins, List.mem_singleton, forall_eq, h₁, h₂, h₃, h₁', h₂', h₃']
  refine ⟨fun hv hr => ?_, fun hr hv => ?_⟩
  · simp [machine, Regs.next, Regs.room, Regs.commits, hv, hr]
  · have : (r.next v).fFull = 0#1 := by simp [Regs.next, hr, hv]
    simp [machine, Regs.ready, this]

end Graphiti.AtomicActions.Cpu

#print axioms Graphiti.AtomicActions.Cpu.rtl_lowers
#print axioms Graphiti.AtomicActions.Cpu.rtl_correct
#print axioms Graphiti.AtomicActions.Cpu.rtl_steady
