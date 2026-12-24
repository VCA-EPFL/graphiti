/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine
import Graphiti.Projects.AtomicActions.Lowering.Steady
import Graphiti.Projects.AtomicActions.Examples.PairSum

/-!
# Example: the two-stage adder, down to a netlist

The design of `PairSum.lean`: several ports, and two rules that may fire in the
same cycle.  With this many control bits, `cycle` is not proved case by case but
phase by phase: one lemma per port and per rule, each about the bits it uses.

Written by a model that followed the skill `lower-actions-to-rtlil`.
-/

namespace Graphiti.AtomicActions.PairSum

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering

/-- The wires of the netlist in one cycle, except the clock. -/
structure Wires where
  (aValid aReady : BitVec 1) (aData : Word)
  (bValid bReady : BitVec 1) (bData : Word)
  (outValid outReady : BitVec 1) (outData : Word)
  (sumValid sumReady : BitVec 1) (sumData : Word)

def pins : Pinout Wires where
  ports := [("clk", .input, 1),
    ("a_valid", .input, 1), ("a_ready", .output, 1), ("a_data", .input, 16),
    ("b_valid", .input, 1), ("b_ready", .output, 1), ("b_data", .input, 16),
    ("out_valid", .output, 1), ("out_ready", .input, 1), ("out_data", .output, 16),
    ("sum_valid", .output, 1), ("sum_ready", .input, 1), ("sum_data", .output, 16)]
  clock := "clk"
  read w := ⟨w "a_valid" 1, w "a_ready" 1, w "a_data" 16, w "b_valid" 1, w "b_ready" 1, w "b_data" 16,
    w "out_valid" 1, w "out_ready" 1, w "out_data" 16, w "sum_valid" 1, w "sum_ready" 1, w "sum_data" 16⟩
  ins := [⟨port "pair" "a", Word, Wires.aValid, Wires.aReady, Wires.aData⟩,
    ⟨port "pair" "b", Word, Wires.bValid, Wires.bReady, Wires.bData⟩]
  outs := [⟨port "pair" "out", Word, Wires.outValid, Wires.outReady, Wires.outData⟩,
    ⟨port "pair" "sum", Word, Wires.sumValid, Wires.sumReady, Wires.sumData⟩]

theorem pins_fit : pins.Fits design.toModule := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

/-! ## One clock cycle

One register and a "full" bit for each queue.  In a cycle: the ports, in any
order, then `count`, then `add`, each if it can.  `add` sees what `count` frees,
and the inputs see what `add` will free, so every stage refills in the cycle that
empties it.  `sum` shows the total before `count` changes it. -/

structure Regs where
  (aFull : BitVec 1) (a : Word) (bFull : BitVec 1) (b : Word) (mFull : BitVec 1) (m : Word)
  (s : Word) (oFull : BitVec 1) (o : Word)

namespace Regs

/-- The output register is free, or freed in this cycle. -/
def room (r : Regs) (v : Wires) : BitVec 1 := ~~~r.oFull ||| v.outReady

def counts (r : Regs) (v : Wires) : BitVec 1 := r.mFull &&& r.room v

/-- The middle register is free, or freed in this cycle. -/
def mFree (r : Regs) (v : Wires) : BitVec 1 := ~~~r.mFull ||| r.counts v

def both (r : Regs) : BitVec 1 := r.aFull &&& r.bFull

def adds (r : Regs) (v : Wires) : BitVec 1 := r.both &&& r.mFree v

def aReady (r : Regs) (v : Wires) : BitVec 1 := ~~~r.aFull ||| r.adds v

def bReady (r : Regs) (v : Wires) : BitVec 1 := ~~~r.bFull ||| r.adds v

def next (r : Regs) (v : Wires) : Regs where
  aFull := if r.aReady v = 1#1 then v.aValid else r.aFull
  a := if r.aReady v = 1#1 then v.aData else r.a
  bFull := if r.bReady v = 1#1 then v.bValid else r.bFull
  b := if r.bReady v = 1#1 then v.bData else r.b
  mFull := if r.mFree v = 1#1 then r.both else r.mFull
  m := if r.adds v = 1#1 then r.a + r.b else r.m
  s := if r.counts v = 1#1 then r.m + r.s else r.s
  oFull := if r.room v = 1#1 then r.mFull else r.oFull
  o := if r.counts v = 1#1 then r.m else r.o

end Regs

def machine : Machine Wires Regs where
  start r := r.aFull = 0#1 ∧ r.bFull = 0#1 ∧ r.mFull = 0#1 ∧ r.s = 0#16 ∧ r.oFull = 0#1
  wires r v := v.aReady = r.aReady v ∧ v.bReady = r.bReady v ∧ v.outValid = r.oFull ∧
    v.outData = r.o ∧ v.sumValid = 1#1 ∧ v.sumData = r.s
  next := Regs.next

/-- The registers as a state of the design. -/
def Regs.toState (r : Regs) : State :=
  st (held r.aFull r.a) (held r.bFull r.b) (held r.mFull r.m) r.s (held r.oFull r.o)

/-! ### The phases of a cycle

Each looks only at the bits of the queues it touches. -/

section

variable {a b m o : List Word} {s x y z : Word} {f g h : BitVec 1}

theorem fires_out (rdy : BitVec 1) : design.toModule.evFires
    (if f = 1#1 ∧ rdy = 1#1 then [.out (port "pair" "out") ⟨_, x⟩] else [])
    (st a b m s (held f x)) (st a b m s (held (f &&& ~~~rdy) x)) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases rdy with rfl | rfl <;>
    simp [held, out_does]

theorem fires_sum {p : Prop} [Decidable p] : design.toModule.evFires
    (if p then [.out (port "pair" "sum") ⟨_, s⟩] else []) (st a b m s o) (st a b m s o) := by
  split <;> simp [sum_does]

theorem fires_a {p : Prop} [Decidable p] : design.toModule.evFires
    (if p then [.inp (port "pair" "a") ⟨_, x⟩] else []) (st a b m s o)
    (st (a ++ if p then [x] else []) b m s o) := by
  split <;> simp [a_does]

theorem fires_b {p : Prop} [Decidable p] : design.toModule.evFires
    (if p then [.inp (port "pair" "b") ⟨_, x⟩] else []) (st a b m s o)
    (st a (b ++ if p then [x] else []) m s o) := by
  split <;> simp [b_does]

theorem does_count : Does design.toModule (st a b (held f x) s (held g y)) []
    (st a b (held (f &&& g) x) (if f &&& ~~~g = 1#1 then x + s else s)
      (held (f ||| g) (if f &&& ~~~g = 1#1 then x else y))) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases g with rfl | rfl <;> simp [held]
  all_goals first
    | exact .refl
    | exact .fire (by simp [design]) (count_does.mpr ⟨x, [], rfl, rfl⟩)

theorem does_add : Does design.toModule
    (st (held f x ++ a) (held g y ++ b) (held h z) s o) []
    (st (held (if f &&& g &&& ~~~h = 1#1 then 0#1 else f) x ++ a)
      (held (if f &&& g &&& ~~~h = 1#1 then 0#1 else g) y ++ b)
      (held (f &&& g ||| h) (if f &&& g &&& ~~~h = 1#1 then x + y else z)) s o) := by
  rcases bit_cases f with rfl | rfl <;> rcases bit_cases g with rfl | rfl <;>
    rcases bit_cases h with rfl | rfl <;> simp [held]
  all_goals first
    | exact .refl
    | exact .fire (by simp [design]) (add_does.mpr ⟨x, a, y, b, rfl, rfl, rfl⟩)

end

instance : DecidableRel design.matrix :=
  inferInstanceAs (DecidableRel (CM.derived parts.cm _ _))

/-- No two ports use the same queue, so they can be used in any order. -/
theorem ports_commute :
    PortsCommute design.toModule pins.refs fun d => ∃ a b m s o, d = st a b m s o where
  stays := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) he _ _ ⟨a, b, m, s, o, rfl⟩ h <;>
      simp [pins, Pinout.refs, Ev.ref] at he <;> rcases he with rfl | rfl <;>
      simp only [a_does, b_does, out_does, sum_does] at h <;> grind
  swap := by
    rintro (⟨p, v⟩ | ⟨p, v⟩) (⟨q, w⟩ | ⟨q, w⟩) he hf hn _ s' ⟨a, b, m, s, o, rfl⟩ <;>
      simp [pins, Pinout.refs, Ev.ref] at he hf <;> rcases he with rfl | rfl <;>
      rcases hf with rfl | rfl <;> simp [Ev.ref] at hn <;> rintro ⟨_, h, _, h', rfl⟩ <;>
      simp only [a_does, b_does, out_does, sum_does] at h <;>
      (first | obtain ⟨rfl, rfl⟩ := h | obtain ⟨_, rfl, rfl⟩ := h | obtain ⟨_, _, rfl, rfl, rfl⟩ := h) <;>
      simp only [a_does, b_does, out_does, sum_does] at h' <;>
      (first | obtain ⟨rfl, rfl⟩ := h' | obtain ⟨_, rfl, rfl⟩ := h' | obtain ⟨_, _, rfl, rfl, rfl⟩ := h') <;>
      simp [a_does, b_does, out_does, sum_does]

/-- The handshakes of the cycle, then `count` and `add`, each if it can fire. -/
theorem cycle (r : Regs) (v : Wires) (hw : machine.wires r v) :
    ∃ d, design.toModule.evFires (pins.handshakes v) r.toState d ∧
      Does design.toModule d [] (r.next v).toState := by
  obtain ⟨aFull, a, bFull, b, mFull, m, s, oFull, o⟩ := r
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hw
  refine ⟨st (held aFull a ++ if v.aValid = 1#1 ∧ v.aReady = 1#1 then [v.aData] else [])
    (held bFull b ++ if v.bValid = 1#1 ∧ v.bReady = 1#1 then [v.bData] else [])
    (held mFull m) s (held (oFull &&& ~~~v.outReady) o), ?_, ?_⟩
  · have h := evFires_append.mpr ⟨_, fires_out (f := oFull) (x := o) (a := held aFull a) (b := held bFull b)
        (m := held mFull m) (s := s) v.outReady, evFires_append.mpr
      ⟨_, fires_sum (p := v.sumReady = 1#1), evFires_append.mpr
        ⟨_, fires_a (x := v.aData) (p := v.aValid = 1#1 ∧ v.aReady = 1#1),
          fires_b (x := v.bData) (p := v.bValid = 1#1 ∧ v.bReady = 1#1)⟩⟩⟩
    convert h using 1
    · simp [h₃, h₅, Pinout.handshakes, pins, List.filter_cons]
      grind
    · rfl
  · have h := (does_count (f := mFull) (g := oFull &&& ~~~v.outReady) (x := m) (y := o)
        (s := s)).trans
      (does_add (f := aFull) (g := bFull) (x := a) (y := b)
        (a := if v.aValid = 1#1 ∧ v.aReady = 1#1 then [v.aData] else [])
        (b := if v.bValid = 1#1 ∧ v.bReady = 1#1 then [v.bData] else []))
    convert h using 1 <;> clear h <;>
      rcases bit_cases aFull with rfl | rfl <;> rcases bit_cases bFull with rfl | rfl <;>
      rcases bit_cases mFull with rfl | rfl <;> rcases bit_cases oFull with rfl | rfl <;>
      rcases bit_cases v.outReady with ht | ht <;>
      simp [h₁, h₂, ht, Regs.toState, held, Regs.next, Regs.aReady, Regs.bReady, Regs.adds,
        Regs.both, Regs.mFree, Regs.counts, Regs.room]

/-- Without a result, a middle value or a pair of inputs, `out` has nothing to show. -/
theorem out_silent {c : Chan Wires} {a b s} (hc : c.name = port "pair" "out")
    (hab : a = [] ∨ b = []) : ¬ CanOutput design.toModule c (st a b [] s []) := by
  intro h
  rcases h.now with ⟨v, s', h⟩ | ⟨r, hr, s', h⟩
  · obtain ⟨y, o, -, h, -⟩ := out_does.mp (hc ▸ h)
    simp at h
  · simp only [design_internals, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · obtain ⟨x, a', y, b', rfl, rfl, -⟩ := add_does.mp h
      simp at hab
    · simpa using count_does.mp h

theorem machine_implements :
    machine.Implements design.toModule design.matrix pins fun r d => d = r.toState where
  start := by
    rintro r ⟨h₁, h₂, h₃, h₄, h₅⟩
    refine ⟨_, ?_, rfl⟩
    simp only [Regs.toState, held, h₁, h₂, h₃, h₄, h₅]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial, trivial⟩
  ordered := Pinout.ordered (by check_order)
  cycle := by
    rintro r v _ tr hw rfl hp -
    obtain ⟨d, hf, hr⟩ := cycle r v hw
    exact ⟨_, ports_commute.cycle (fun _ => Pinout.mem_refs)
      ((Pinout.handshakes_refs v).nodup (by simp [pins, Pinout.refs]))
      ⟨_, _, _, _, _, rfl⟩ hf hr hp, rfl⟩
  outputs := by
    rintro r v _ hrun rfl c hc hcan -
    have w := fun t => (hrun t).1
    have n := fun t => (hrun t).2
    simp only [machine] at w n
    simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · rcases bit_cases (r 0).oFull with ho | ho
      · rcases bit_cases (r 0).mFull with hm | hm
        · by_cases hab : (r 0).both = 1#1
          · refine ⟨2, (w 2).2.2.1.trans ?_⟩
            simp [n 1, n 0, Regs.next, Regs.room, Regs.mFree, ho, hm, hab]
          · refine (out_silent rfl ?_ (by simpa [Regs.toState, held, ho, hm] using hcan)).elim
            revert hab
            rcases bit_cases (r 0).aFull with ha | ha <;>
              rcases bit_cases (r 0).bFull with hb | hb <;> simp [Regs.both, ha, hb]
        · refine ⟨1, (w 1).2.2.1.trans ?_⟩
          simp [n 0, Regs.next, Regs.room, ho, hm]
      · exact ⟨0, (w 0).2.2.1.trans ho⟩
    · exact ⟨0, (w 0).2.2.2.2.1⟩
  inputs := by
    rintro r v _ hrun rfl c hc - htake hoffer
    have w := fun t => (hrun t).1
    have na : (r 1).aFull = ((r 0).next (v 0)).aFull := congrArg _ (hrun 0).2
    have nb : (r 1).bFull = ((r 0).next (v 0)).bFull := congrArg _ (hrun 0).2
    simp only [machine] at w
    have ht : ∀ t, (v t).outReady = 1#1 := fun t => htake t _ List.mem_cons_self
    have oa : (v 0).aValid = 1#1 := hoffer 0 _ List.mem_cons_self
    have ob : (v 0).bValid = 1#1 := hoffer 0 _ (.tail _ (.head _))
    have free : ∀ t, (r t).mFree (v t) = 1#1 := fun t => by
      rcases bit_cases (r t).mFull with h | h <;> simp [Regs.mFree, Regs.counts, Regs.room, h, ht]
    simp only [pins, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases bit_cases (r 0).aFull with ha | ha <;> rcases bit_cases (r 0).bFull with hb | hb <;>
      rcases hc with rfl | rfl
    all_goals first
      | refine ⟨0, ?_⟩
        simp [w, Regs.aReady, Regs.bReady, Regs.adds, Regs.both, free, ha, hb]
        done
      | refine ⟨1, ?_⟩
        simp [w, na, nb, Regs.next, Regs.aReady, Regs.bReady, Regs.adds, Regs.both, free, ha, hb,
          oa, ob]

/-! ## The netlist -/

/-- `sum_valid` is the constant 1; `out_valid`, `out_data` and `sum_data` are registers. -/
def rtl : YosysModule := yosys_eval% {
  name := "pair_sum"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"a_valid", .input, [.net 3]⟩, ⟨"a_ready", .output, [.net 4]⟩, ⟨"a_data", .input, bus 16 5⟩,
    ⟨"b_valid", .input, [.net 21]⟩, ⟨"b_ready", .output, [.net 22]⟩, ⟨"b_data", .input, bus 16 23⟩,
    ⟨"out_valid", .output, [.net 39]⟩, ⟨"out_ready", .input, [.net 40]⟩,
    ⟨"out_data", .output, bus 16 41⟩,
    ⟨"sum_valid", .output, [.one]⟩, ⟨"sum_ready", .input, [.net 57]⟩,
    ⟨"sum_data", .output, bus 16 58⟩]
  cells := [
    ⟨"a_plus_b", .binary .add false false 16 16 16 (bus 16 75) (bus 16 92) (bus 16 125)⟩,
    ⟨"m_plus_s", .binary .add false false 16 16 16 (bus 16 109) (bus 16 58) (bus 16 141)⟩,
    ⟨"o_empty", .unary .not false 1 1 [.net 39] [.net 157]⟩,
    ⟨"room", .binary .or false false 1 1 1 [.net 157] [.net 40] [.net 158]⟩,
    ⟨"counts", .binary .and false false 1 1 1 [.net 108] [.net 158] [.net 159]⟩,
    ⟨"m_empty", .unary .not false 1 1 [.net 108] [.net 160]⟩,
    ⟨"m_free", .binary .or false false 1 1 1 [.net 160] [.net 159] [.net 161]⟩,
    ⟨"both", .binary .and false false 1 1 1 [.net 74] [.net 91] [.net 162]⟩,
    ⟨"adds", .binary .and false false 1 1 1 [.net 162] [.net 161] [.net 163]⟩,
    ⟨"a_empty", .unary .not false 1 1 [.net 74] [.net 164]⟩,
    ⟨"a_ready", .binary .or false false 1 1 1 [.net 164] [.net 163] [.net 4]⟩,
    ⟨"b_empty", .unary .not false 1 1 [.net 91] [.net 165]⟩,
    ⟨"b_ready", .binary .or false false 1 1 1 [.net 165] [.net 163] [.net 22]⟩,
    ⟨"aFull_reg", .dffe 1 true true [.net 2] [.net 3] [.net 4] [.net 74]⟩,
    ⟨"a_reg", .dffe 16 true true [.net 2] (bus 16 5) [.net 4] (bus 16 75)⟩,
    ⟨"bFull_reg", .dffe 1 true true [.net 2] [.net 21] [.net 22] [.net 91]⟩,
    ⟨"b_reg", .dffe 16 true true [.net 2] (bus 16 23) [.net 22] (bus 16 92)⟩,
    ⟨"mFull_reg", .dffe 1 true true [.net 2] [.net 162] [.net 161] [.net 108]⟩,
    ⟨"m_reg", .dffe 16 true true [.net 2] (bus 16 125) [.net 163] (bus 16 109)⟩,
    ⟨"s_reg", .dffe 16 true true [.net 2] (bus 16 141) [.net 159] (bus 16 58)⟩,
    ⟨"oFull_reg", .dffe 1 true true [.net 2] [.net 108] [.net 158] [.net 39]⟩,
    ⟨"o_reg", .dffe 16 true true [.net 2] (bus 16 109) [.net 159] (bus 16 41)⟩]
  inits := (39, false) :: (74, false) :: (91, false) :: (108, false) ::
    (List.range 16).map (fun k => (58 + k, false))
  netnames := [("aFull", [.net 74]), ("a", bus 16 75), ("bFull", [.net 91]), ("b", bus 16 92),
    ("mFull", [.net 108]), ("m", bus 16 109)] }

def regs (env : NetEnv) (t : Nat) : Regs :=
  ⟨rtl.netSig env "aFull" 1 t, rtl.netSig env "a" 16 t, rtl.netSig env "bFull" 1 t,
    rtl.netSig env "b" 16 t, rtl.netSig env "mFull" 1 t, rtl.netSig env "m" 16 t,
    rtl.portSig env "sum_data" 16 t, rtl.portSig env "out_valid" 1 t,
    rtl.portSig env "out_data" 16 t⟩

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  refine ⟨regs env, ⟨evalBitsW_zero_of_inits (rtl.netBits "aFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "bFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.netBits "mFull") 0#1 hv,
    evalBitsW_zero_of_inits (rtl.portBits "sum_data") 0#16 hv,
    evalBitsW_zero_of_inits (rtl.portBits "out_valid") 0#1 hv⟩, fun t => ?_⟩
  have h := hv.2
  yosys_simp [rtl] at h
  yosys_simp [rtl, regs, machine, Pinout.view, pins, Regs.next, Regs.aReady, Regs.bReady,
    Regs.adds, Regs.both, Regs.mFree, Regs.counts, Regs.room]
  simp only [h]
  trivial

/-! ## The result -/

/-- The netlist implements the design: it runs, follows the rules, and makes
progress. -/
theorem rtl_lowers : Lowers design.toModule design.matrix rtl pins :=
  Machine.lowers rfl (by decide +kernel) (by decide +kernel) rtl_computes machine_implements

/-! ## Steady handshakes: all channels but `sum` -/

/-- An offer on `out` stays until it is taken, and `ready` until something comes. -/
theorem rtl_steady : Steady rtl { pins with outs := pins.outs.take 1 } :=
  Machine.steady (i := { pins with outs := pins.outs.take 1 }) rtl_computes fun r v v' h h' => by
    obtain ⟨h₁, h₂, h₃, h₄, -⟩ := h
    obtain ⟨h₁', h₂', h₃', h₄', -⟩ := h'
    simp only [pins, List.take, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, h₁, h₂, h₃, h₄, h₁', h₂', h₃', h₄']
    refine ⟨fun hv hr => ?_, fun hr hv => ?_, fun hr hv => ?_⟩
    · simp [machine, Regs.next, Regs.room, Regs.counts, hv, hr]
    · have : (r.next v).aFull = 0#1 := by simp [Regs.next, hr, hv]
      simp [machine, Regs.aReady, this]
    · have : (r.next v).bFull = 0#1 := by simp [Regs.next, hr, hv]
      simp [machine, Regs.bReady, this]

/-- `sum` shows a register, which `count` changes also when nobody reads it. -/
theorem sum_not_steady : ¬ Steady rtl pins := by
  intro h
  obtain ⟨env, hv, hin⟩ := rtl_lowers.runs fun p w _ => if p = "sum_ready" then 0 else BitVec.ofNat w 1
  obtain ⟨r, ⟨ha, hb, -, hs, -⟩, hrun⟩ := rtl_computes env hv
  have hold := (h env hv).1 _ (List.mem_cons_of_mem _ List.mem_cons_self)
  yosys_simp [YosysModule.inputPorts, rtl] at hin
  have hw : ∀ t, let v := pins.view rtl env t; v.aValid = 1#1 ∧ v.aData = 1#16 ∧
      v.bValid = 1#1 ∧ v.bData = 1#16 ∧ v.outReady = 1#1 ∧ v.sumReady = 0#1 := by
    yosys_simp [Pinout.view, pins, rtl]
    simp [hin]
  generalize pins.view rtl env = v at *
  have same : ∀ t, (r (t + 1)).s = (r t).s := fun t => by
    have w := fun t => (hrun t).1.2.2.2.2
    simpa [w] using (hold t (w t).1 (hw t).2.2.2.2.2).2
  have n := fun t => (hrun t).2
  have go : ∀ t, (r t).counts (v t) = (r t).mFull ∧ (r t).mFree (v t) = 1#1 := fun t => by
    rcases bit_cases (r t).mFull with hm | hm <;>
      simp [Regs.mFree, Regs.counts, Regs.room, hw, hm]
  -- cycle 0 accepts 1 and 1, cycle 1 adds them, cycle 2 counts the result
  have h₁ : (r 1).both = 1#1 ∧ (r 1).a = 1#16 ∧ (r 1).b = 1#16 := by
    simp [n 0, machine, Regs.next, Regs.both, Regs.aReady, Regs.bReady, hw, ha, hb]
  have h₂ : (r 2).mFull = 1#1 ∧ (r 2).m = 2#16 := by
    simp [n 1, machine, Regs.next, Regs.adds, go, h₁]
  have h₃ : (r 3).s = 2#16 + (r 2).s := by
    simp [n 2, machine, Regs.next, go, h₂]
  simp [same, hs] at h₃

end Graphiti.AtomicActions.PairSum

#print axioms Graphiti.AtomicActions.PairSum.rtl_lowers
#print axioms Graphiti.AtomicActions.PairSum.rtl_steady
#print axioms Graphiti.AtomicActions.PairSum.sum_not_steady
