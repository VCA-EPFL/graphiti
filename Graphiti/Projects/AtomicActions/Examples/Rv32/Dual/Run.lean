/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Spec
import Graphiti.Projects.AtomicActions.Lowering.Wide
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Compute

/-!
# What the specification can do in a cycle

The processor follows `generalized mmio` (`Spec.lean`), with two instructions in one answer of the
instruction memory: `spec`.  Data addresses with the same `cut` are one place of the memory.  A cycle of the circuit is a sequence of the steps in this file.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module
open Datapath (funct3)

/-- The addresses of the devices. -/
abbrev dev (a : Word) : Bool := a.getLsbD 31

/-- One request asks for two words, at `z` and `z + 4`. -/
abbrev spec (cut : Word → Word := id) : StringModule (WideState Generalized Word Word) :=
  wide (generalized dev cut) Word (fun x y z => x = z ∧ y = z + 4#32) ↑"ibus_resp" ↑"ibus_req"
    [↑"dbus_resp", ↑"mmio_resp"] [↑"dbus_req", ↑"mmio_req"]

/-- Between two cycles, all requests are sent.  `i` and `d` are the answers that are still to come. -/
def st (c : MulticycleState) (i : List (Option Word)) (ik : List (Word × Word)) (d : List (Option Word))
    (dk : List (Word × Word)) : Generalized := ⟨c, ⟨[], i, ik⟩, ⟨[], d, dk⟩⟩

/-- In this cycle, `spec` goes from `s` to `s'` with these uses of the ports. -/
abbrev Goes (s : Generalized) (tr : Trace String) (s' : Generalized) (cut : Word → Word := id) : Prop :=
  Does (spec cut) (wst Word s) tr (wst Word s')

/-- The processor will take the instruction at `pc`. -/
abbrev ready (pc : Word) (x : Regs) : MulticycleState := ⟨⟨pc, x⟩, .fetch⟩

variable {cut : Word → Word} {c c' : MulticycleState} {i d : List (Option Word)} {ik dk : List (Word × Word)}

theorem apart : Apart [↑"dbus_resp", ↑"mmio_resp"] [↑"dbus_req", ↑"mmio_req"] := by simp [Apart]

/-- A rule of the specification. -/
theorem rule {s s' : Generalized} {r} (hr : r ∈ (generalized dev cut).internals) (h : r s s') : Goes s [] s' cut :=
  wide_does (.rule hr h)

theorem Goes.andThen {s s₁ s' : Generalized} {a b : Trace String} (h : Goes s a s₁ cut) (h' : Goes s₁ b s' cut) : Goes s (a ++ b) s' cut :=
  Does.trans h h'

/-! ## Memory -/

theorem ibus_req {z : Word} : Goes (st c [] ik d dk) [.output ↑"ibus_req" ⟨_, z⟩]
    (st c [some z, some (z + 4#32)] ik d dk) cut := by
  have one : ∀ {i o a}, Goes ⟨c, ⟨o, i, ik⟩, ⟨[], d, dk⟩⟩ [] ⟨c, ⟨o ++ [a], i ++ [some a], ik⟩, ⟨[], d, dk⟩⟩ cut := fun {i o a} =>
    rule (r := Generalized.earlyFetch) (by simp [generalized]) ⟨_, ⟨a, a, rfl, rfl⟩, rfl⟩
  exact (one.andThen one).andThen (.out ((wide_out apart).mpr ⟨z, z + 4#32, z, _, _, rfl, ⟨rfl, rfl⟩,
    generalized_out.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩),
    generalized_out.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩), rfl⟩))

theorem ibus_resp {a b x y : Word} : Goes (st c [some a, some b] ik d dk) [.input ↑"ibus_resp" ⟨_, (x, y)⟩]
    (st c [] ((b, y) :: (a, x) :: ik) d dk) cut :=
  .inp ((wide_inp apart).mpr ⟨x, y, _, _, rfl,
    generalized_inp.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩),
    generalized_inp.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩), rfl⟩)

theorem dbus_resp {a : Option Word} {w : Word} : Goes (st c i ik [a] dk) [.input ↑"dbus_resp" ⟨_, w⟩]
    (st c i ik [] ((a.map (·, w)).toList ++ dk)) cut :=
  .inp ((wide_inp_other (by simp) (by simp) (by simp)).mpr ⟨_,
    generalized_inp.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, _, rfl, rfl⟩, rfl⟩), rfl⟩)

theorem dbus_send {q : DMemReq} : Goes ⟨c, ⟨[], i, ik⟩, ⟨[q], d, dk⟩⟩ [.output ↑"dbus_req" ⟨_, q⟩] (st c i ik d dk) cut :=
  .out ((wide_out_other (by simp) (by simp) (by simp)).mpr ⟨_,
    generalized_out.mpr (by simp [PortList.Fires]; exact ⟨_, ⟨_, rfl, rfl⟩, rfl⟩), rfl⟩)

/-- A load of any address. -/
theorem dbus_load {q : DMemReq} (h : q.we = false) : Goes (st c i ik [] dk) [.output ↑"dbus_req" ⟨_, q⟩]
    (st c i ik [some q.addr] dk) cut :=
  .andThen (rule (r := Generalized.earlyLoad) (by simp [generalized])
    ⟨_, ⟨q, q.addr, by simp [Request.loads, h], rfl⟩, rfl⟩) dbus_send

/-! ## Instructions -/

/-- The registers after `w` has written `y`. -/
def put (x : Regs) (w y : Word) : Regs := if is writes w then writeReg x (Insn.rd w) y else x

/-- `a` and `b` are the registers that `w` reads.  One that it does not use can be anything. -/
def Args (x : Regs) (w a b : Word) : Prop :=
  (is uses₁ w → a = readReg x (rs1 w)) ∧ (is uses₂ w → b = readReg x (rs2 w))

variable {pc w a b : Word} {x : Regs}

/-- An operand that is not used does not matter. -/
theorem unused {a' b' : Word} (legal : is isLegal w) (ha : is uses₁ w → a = a') (hb : is uses₂ w → b = b') :
    (is isBr w = false → Insn.value w pc a b = Insn.value w pc a' b') ∧ Insn.next w pc a b = Insn.next w pc a' b' ∧
      (is isLd w || is isSt w → a = a') ∧ (is isSt w → b = b') := by
  simp only [Insn.value, Insn.next, Insn.arg]
  generalize of imm w = im, of offset w = off, Insn.op w = o at *
  flags
  simp only [@op_bits w] at *
  generalize w.extractLsb' 2 5 = p, w.getLsbD 30 = alt at *
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at legal
  obtain ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ := legal <;> simp [h] at ha hb ⊢ <;> simp [*]

/-- A register that nobody writes. -/
theorem put_eq {y : Word} (legal : is isLegal w) :
    writeReg x (if is isBr w || is isSt w then 0#5 else Insn.rd w) y = put x w y := by
  have : is writes w = (!(is isBr w || is isSt w) && Insn.rd w != 0#5) := by
    flags
    simp only [@op_bits w] at *
    generalize w.extractLsb' 2 5 = p, w.getLsbD 30 = alt at *
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at legal
    obtain ⟨-, ((((((((h | h) | h) | h) | h) | h) | h) | h) | h)⟩ := legal <;> simp [h, bne, beq_eq_decide]
  simp only [put, writeReg, this]
  cases is isBr w || is isSt w <;> by_cases h : Insn.rd w = 0#5 <;> simp [h]

theorem fetches (k : (pc, w) ∈ ik) : Goes (st (ready pc x) i ik d dk) [] (st ⟨⟨pc, x⟩, .exec w⟩ i ik d dk) cut :=
  rule (r := Generalized.fetch) (by simp [generalized])
    ⟨pc, w, _, _, ⟨rfl, rfl, rfl⟩, k, ⟨rfl, rfl⟩, rfl⟩

/-- **An instruction that does not use the memory.** -/
theorem runs (k : (pc, w) ∈ ik) (legal : is isLegal w) (mem : is isLd w = false ∧ is isSt w = false) (args : Args x w a b)
    (cut : Word → Word := id) : Goes (st (ready pc x) i ik d dk) []
      (st (ready (Insn.next w pc a b) (put x w (Insn.value w pc a b))) i ik d dk) cut := by
  obtain ⟨dec, hd, h⟩ := effect legal
  refine .andThen (fetches k) (rule (r := Generalized.exec) (by simp [generalized]) ⟨_, ⟨w, dec, _, rfl, hd, ?_, rfl⟩, rfl⟩)
  obtain ⟨hv, hn, -⟩ := unused (pc := pc) legal args.1 args.2
  rw [execNonMem_eq hd, h, hn, ← put_eq legal]
  simp only [mem, Bool.or_false, Bool.false_eq_true, ite_false]
  by_cases br : is isBr w
  · simp [br, st]
  · simp [br, hv, st]

/-- The address of a load or a store. -/
abbrev place' (w a : Word) : Word := a + of imm w

/-- What a load writes, if the memory answers `y`. -/
def loaded (w a y : Word) : Word := (Pend.mk 0#32 0#5 (funct3 w) ((place' w a).extractLsb' 0 2)).value y

/-- The request of a load or a store: the data are free for a load. -/
structure Asks (w a b : Word) (q : DMemReq) : Prop where
  addr : q.addr = wordAlign (place' w a)
  sel : q.sel = lanes (funct3 w) ((place' w a).extractLsb' 0 2)
  we : q.we = is isSt w
  data : is isSt w → q.wdata = b <<< (shift (funct3 w) ((place' w a).extractLsb' 0 2)).toNat

theorem requests (legal : is isLegal w) (mem : is isLd w || is isSt w) (args : Args x w a b) {q} (hq : Asks w a b q) :
    ∃ s, multicycleDbusReq ⟨⟨pc, x⟩, .exec w⟩ q s ∧
      ∀ y, multicycleDbusResp s y (ready (pc + 4#32) (put x w (loaded w a y))) := by
  obtain ⟨dec, hd, h⟩ := effect legal
  obtain ⟨-, -, ha, hb⟩ := unused (pc := pc) legal args.1 args.2
  obtain ⟨q, da, se, we⟩ := q
  obtain ⟨rfl, rfl, rfl, hda⟩ := hq
  obtain ⟨s, hs, hy⟩ := mem_spec hd ((h pc _ _).trans (ite_eq_left mem))
  rw [← ha mem] at hs hy
  refine ⟨s, ?_, fun y => ?_⟩
  · by_cases store : is isSt w
    · obtain rfl : da = _ := hda store
      simpa [memReq, store, hb store] using hs
    · obtain ⟨insn, hi, h | ⟨_, _, _, _, _, _, _, _, we, _⟩⟩ := hs
      · exact ⟨insn, hi, .inl h⟩
      · simp [memReq, store] at we
  · have hy := hy y
    have : is isBr w = false := by
      flags
      simp only [Bool.or_eq_true, decide_eq_true_eq] at mem
      rcases mem with h | h <;> simp [h]
    rw [← put_eq legal, this]
    simpa [loaded, Pend.value] using hy

theorem dev_align {y : Word} : dev (wordAlign y) = y.getLsbD 31 := by simp [dev, wordAlign]

/-- **A load** of a word that is kept. -/
theorem loads_kept (k : (pc, w) ∈ ik) (legal : is isLegal w) (mem : is isLd w) (args : Args x w a b)
    (far : (place' w a).getLsbD 31 = false) {y} (hy : (wordAlign (place' w a), y) ∈ dk)
    (cut : Word → Word := id) : Goes (st (ready pc x) i ik d dk) [] (st (ready (pc + 4#32) (put x w (loaded w a y))) i ik d dk) cut := by
  have store : is isSt w = false := by
    flags
    simp at mem
    simp [mem]
  obtain ⟨s, hs, h⟩ := requests (pc := pc) legal (by simp [mem]) args (q := ⟨_, 0, _, _⟩) ⟨rfl, rfl, rfl, by simp [store]⟩
  exact .andThen (fetches k) (rule (r := Generalized.load dev) (by simp [generalized])
    ⟨_, y, _, _, hs, store, dev_align.trans far, hy, h y, rfl⟩)

/-- **A store**: the request goes out at once, and the program goes on. -/
theorem stores (k : (pc, w) ∈ ik) (legal : is isLegal w) (mem : is isSt w) (args : Args x w a b)
    (far : (place' w a).getLsbD 31 = false) {q} (hq : Asks w a b q) :
    ∃ dk', Goes (st (ready pc x) i ik [] dk) [.output ↑"dbus_req" ⟨_, q⟩] (st (ready (pc + 4#32) (put x w 0#32)) i ik [none] dk') cut := by
  obtain ⟨s, hs, h⟩ := requests (pc := pc) legal (by simp [mem]) args hq
  have same : put x w 0#32 = put x w (loaded w a 0#32) := by
    have : is writes w = false := by
      flags
      simp only [@op_bits w] at *
      simp at mem
      simp [mem]
    simp [put, this]
  rw [same]
  exact ⟨_, .andThen (.andThen (fetches k) (rule (r := Generalized.store dev cut) (by simp [generalized])
    ⟨q, 0#32, _, _, hs, hq.we.trans mem, by rw [hq.addr]; exact dev_align.trans far, h 0#32, rfl⟩)) dbus_send⟩

/-- **A device** gets the request when the program is there, and the program waits for the answer. -/
theorem device_req (legal : is isLegal w) (mem : is isLd w || is isSt w) (args : Args x w a b)
    (near : (place' w a).getLsbD 31 = true) {q} (hq : Asks w a b q) :
    ∃ c, (∀ {i ik d dk}, (pc, w) ∈ ik → Goes (st (ready pc x) i ik d dk) [.output ↑"mmio_req" ⟨_, q⟩] (st c i ik d dk) cut) ∧
      ∀ y, multicycleDbusResp c y (ready (pc + 4#32) (put x w (loaded w a y))) := by
  obtain ⟨s, hs, h⟩ := requests (pc := pc) legal mem args hq
  exact ⟨s, fun k => .andThen (fetches k) (.out ((wide_out_other (by simp) (by simp) (by simp)).mpr ⟨_,
    generalized_out.mpr (by simp [PortList.Fires, -BitVec.getLsbD_eq_getElem]; exact ⟨by rw [hq.addr]; exact dev_align.trans near, _, hs, rfl⟩), rfl⟩)), h⟩

theorem device_resp {y : Word} (h : multicycleDbusResp c y c') :
    Goes (st c i ik d dk) [.input ↑"mmio_resp" ⟨_, y⟩] (st c' i ik d dk) cut :=
  .inp ((wide_inp_other (by simp) (by simp) (by simp)).mpr ⟨_,
    generalized_inp.mpr (by simp [PortList.Fires]; exact ⟨_, h, rfl⟩), rfl⟩)

end Graphiti.AtomicActions.Rv32.Dual
