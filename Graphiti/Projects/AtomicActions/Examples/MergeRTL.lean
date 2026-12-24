/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Parts
import Graphiti.Projects.AtomicActions.Lowering.Schedule

/-!
# Example: two rules that want the same method

Three queues and two rules:

    rule left;  o.enq(a.first); a.deq; endrule
    rule right; o.enq(b.first); b.deq; endrule

In the design, a step does one rule, so there is nothing to decide.  In the circuit both
could happen in one cycle, but `o` has one `enq`.  The schedule lists `left` first, and
the generated gates let `right` fire only when `left` does not.

This choice is in the circuit only: the design allows any.  It is not fair, and nothing
here says that `right` ever fires.
-/

namespace Graphiti.AtomicActions.Merge

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

/-! ## 1. The design -/

abbrev Byte := BitVec 8

abbrev parts : Module String ((List Byte × List Byte) × List Byte) :=
  ((fifo Byte "a").product (fifo Byte "b")).product (fifo Byte "o")

def left : Action String := [⟨port "a" "deq", port "o" "enq"⟩]

def right : Action String := [⟨port "b" "deq", port "o" "enq"⟩]

def merge : Module String ((List Byte × List Byte) × List Byte) :=
  parts.withActions .top [left, right]

theorem left_fire {a b o a' b' o'} : parts.fire .top left ((a, b), o) ((a', b'), o') ↔
    ∃ x, a = x :: a' ∧ b' = b ∧ o' = o ++ [x] := by
  rw [left, parts, Module.fire_wire CM.top_separates (by simp) (by simp)]
  simp [Module.evStep_product, Ev.ref]
  grind

theorem right_fire {a b o a' b' o'} : parts.fire .top right ((a, b), o) ((a', b'), o') ↔
    ∃ x, b = x :: b' ∧ a' = a ∧ o' = o ++ [x] := by
  rw [right, parts, Module.fire_wire CM.top_separates (by simp) (by simp)]
  simp [Module.evStep_product, Ev.ref]
  grind

/-! ## 2. The control -/

/-- The methods with their nets, and the rules, the most urgent first. -/
def control : Schedule where
  methods := [⟨.out (port "a" "deq"), .net 40, .net 44⟩, ⟨.inp (port "a" "enq"), .net 4, .net 3⟩,
    ⟨.out (port "b" "deq"), .net 41, .net 46⟩, ⟨.inp (port "b" "enq"), .net 6, .net 5⟩,
    ⟨.out (port "o" "deq"), .net 24, .net 25⟩, ⟨.inp (port "o" "enq"), .net 42, .net 43⟩]
  rules := [⟨"left", 44, [.out (port "a" "deq"), .inp (port "o" "enq")], []⟩,
    ⟨"right", 46, [.out (port "b" "deq"), .inp (port "o" "enq")], []⟩]

theorem control_ok : control.Ok := by decide

abbrev partsCM : CM String := .sum ((fifo Byte "a").product (fifo Byte "b")).owns
  (.sum (fifo Byte "a").owns .outputsFirst .outputsFirst) .outputsFirst

theorem allowed : ∀ p ∈ control.places, p.Pairwise partsCM := by check_order

theorem order : partsCM.OneOrder control.places := by check_order

/-- What is generated.  `left` waits for its two calls.  `right` waits for its own, and for
`left` not to fire.  `o.enq` is asked for when one of them fires. -/
example : control.gates = [
    ⟨"left", .unary .reduceAnd false 2 1 [.net 40, .net 42] [.net 44]⟩,
    ⟨"right", .unary .reduceAnd false 3 1 [.net 41, .net 42, .net 47] [.net 46]⟩,
    ⟨"right.first", .unary .logicNot false 1 1 [.net 44] [.net 47]⟩,
    ⟨"ask43", .unary .reduceOr false 2 1 [.net 44, .net 46] [.net 43]⟩] := by decide +kernel

/-! ## 3. The netlist -/

structure Wires where
  (aValid : BitVec 1) (aReady : BitVec 1) (aData : Byte)
  (bValid : BitVec 1) (bReady : BitVec 1) (bData : Byte)
  (oValid : BitVec 1) (oReady : BitVec 1) (oData : Byte)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("a_valid", .input, 1), ("a_ready", .output, 1),
    ("a_data", .input, 8), ("b_valid", .input, 1), ("b_ready", .output, 1), ("b_data", .input, 8),
    ("o_valid", .output, 1), ("o_ready", .input, 1), ("o_data", .output, 8)]
  clock := "clk"
  read r := ⟨r "a_valid" 1, r "a_ready" 1, r "a_data" 8, r "b_valid" 1, r "b_ready" 1,
    r "b_data" 8, r "o_valid" 1, r "o_ready" 1, r "o_data" 8⟩
  ins := [⟨port "a" "enq", Byte, Wires.aValid, Wires.aReady, Wires.aData⟩,
    ⟨port "b" "enq", Byte, Wires.bValid, Wires.bReady, Wires.bData⟩]
  outs := [⟨port "o" "deq", Byte, Wires.oValid, Wires.oReady, Wires.oData⟩]

/-- The only gate written by hand chooses the byte for `o`. -/
def glue : YosysModule := yosys_eval% {
  name := "merge"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"a_valid", .input, [.net 3]⟩, ⟨"a_ready", .output, [.net 4]⟩, ⟨"a_data", .input, bus 8 8⟩,
    ⟨"b_valid", .input, [.net 5]⟩, ⟨"b_ready", .output, [.net 6]⟩, ⟨"b_data", .input, bus 8 16⟩,
    ⟨"o_valid", .output, [.net 24]⟩, ⟨"o_ready", .input, [.net 25]⟩, ⟨"o_data", .output, bus 8 32⟩]
  cells := control.gates ++ [⟨"byte", .mux 8 (bus 8 56) (bus 8 48) [.net 44] (bus 8 64)⟩]
  inits := []
  netnames := [] }

def queueA : Instance := ⟨"a", Queue.rtl 8, 1000, [("clk", [.net 2]), ("enq_valid", [.net 3]),
  ("enq_ready", [.net 4]), ("enq_data", bus 8 8), ("deq_valid", [.net 40]),
  ("deq_ready", [.net 44]), ("deq_data", bus 8 48)]⟩

def queueB : Instance := ⟨"b", Queue.rtl 8, 1100, [("clk", [.net 2]), ("enq_valid", [.net 5]),
  ("enq_ready", [.net 6]), ("enq_data", bus 8 16), ("deq_valid", [.net 41]),
  ("deq_ready", [.net 46]), ("deq_data", bus 8 56)]⟩

def queueO : Instance := ⟨"o", Queue.rtl 8, 1200, [("clk", [.net 2]), ("enq_valid", [.net 43]),
  ("enq_ready", [.net 42]), ("enq_data", bus 8 64), ("deq_valid", [.net 24]),
  ("deq_ready", [.net 25]), ("deq_data", bus 8 32)]⟩

def rtl : YosysModule := yosys_eval% assemble glue [queueA, queueB, queueO]

theorem glue_control : control.gates ⊆ glue.cells := by decide +kernel
theorem rtl_glue : PartOf glue rtl .net [] = true := by decide +kernel
theorem fits_a : queueA.fits rtl = true := by decide +kernel
theorem fits_b : queueB.fits rtl = true := by decide +kernel
theorem fits_o : queueO.fits rtl = true := by decide +kernel

/-! ## 4. A cycle -/

abbrev queue (n : String) : Pinout (Queue.Wires 8) := Queue.pins (T := Byte) n id

def offers (env : NetEnv) (t : Nat) : List Offer :=
  ((queue "a").offers (queueA.view (queue "a") env t) ++
    (queue "b").offers (queueB.view (queue "b") env t)) ++
    (queue "o").offers (queueO.view (queue "o") env t)

/-- The nets in `control` are the right ones. -/
theorem nets {env t} : control.Nets env t (offers env t) := rfl

theorem inside : Inside rtl parts partsCM
    (((queue "a").refs ++ (queue "b").refs) ++ (queue "o").refs)
    fun env t => (offers env t).flatMap Offer.shown := by
  simp only [offers, List.flatMap_append, Pinout.offers_shown]
  exact .and (.and
    (Instance.inside fits_a rfl Queue.pins_fit fun _ => Queue.rtl_tracks)
    (Instance.inside fits_b rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order))
    (Instance.inside fits_o rfl Queue.pins_fit fun _ => Queue.rtl_tracks) (by check_order)

theorem gates_valid {env} (hv : rtl.valid env) : ∀ c ∈ control.gates, cellValid env c :=
  fun c hc => (PartOf.valid rtl_glue hv).2 c (glue_control hc)

/-- The byte for `o` comes from the queue whose rule fires. -/
theorem byte {env} (hv : rtl.valid env) (t : Nat) :
    (On env t (.net 44) → evalBitsW env t 8 (bus 8 64) = evalBitsW env t 8 (bus 8 48)) ∧
      (On env t (.net 46) → evalBitsW env t 8 (bus 8 64) = evalBitsW env t 8 (bus 8 56)) := by
  have one : On env t (.net 46) → ¬ On env t (.net 44) := fun hr hl =>
    control.exclusive (gates_valid hv) (r := control.rules[1]) (q := control.rules[0])
      (by decide) (by decide) (by decide) hr hl (a := .inp (port "o" "enq")) (by decide) (by decide)
  have h : evalBitsW env t 8 (bus 8 64) = evalMux (evalBitsW env t 8 (bus 8 56))
      (evalBitsW env t 8 (bus 8 48)) (evalBitsW env t 1 [.net 44]) :=
    (PartOf.valid rtl_glue hv).2 glue.cells[4] (List.getElem_mem (by decide)) t
  rw [h, evalMux]
  grind

/-- The calls of a rule that fires are a step of the design. -/
theorem picked {env} (hv : rtl.valid env) (t : Nat) : ∀ r ∈ control.rules, On env t (.net r.net) →
    Step parts merge Eq control.places (pick (offers env t) r.calls) [] := by
  intro r hr on
  refine ⟨control.place control_ok nets hr, ?_⟩
  revert r
  simp only [control, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  constructor <;> intro on <;>
    rintro ⟨⟨a, b⟩, o⟩ ⟨⟨a', b'⟩, o'⟩ _ rfl h
  · refine ⟨_, .rule (r := parts.fire .top left) (by simp [merge, Module.withActions_internals])
      (left_fire.mpr ⟨evalBitsW env t 8 (bus 8 48), ?_⟩), rfl⟩
    change parts.evFires [.out (port "a" "deq") ⟨Byte, evalBitsW env t 8 (bus 8 48)⟩,
      .inp (port "o" "enq") ⟨Byte, evalBitsW env t 8 (bus 8 64)⟩] _ _ at h
    simp [evStep_product, Ev.ref, (byte hv t).1 on] at h
    grind
  · refine ⟨_, .rule (r := parts.fire .top right) (by simp [merge, Module.withActions_internals])
      (right_fire.mpr ⟨evalBitsW env t 8 (bus 8 56), ?_⟩), rfl⟩
    change parts.evFires [.out (port "b" "deq") ⟨Byte, evalBitsW env t 8 (bus 8 56)⟩,
      .inp (port "o" "enq") ⟨Byte, evalBitsW env t 8 (bus 8 64)⟩] _ _ at h
    simp [evStep_product, Ev.ref, (byte hv t).2 on] at h
    grind

/-- A port of the design is a port of a part. -/
theorem port_step {v : Wires} : ∀ e ∈ pins.handshakes v, Step parts merge Eq control.places [e] [e] := by
  intro e he
  have hr : e.ref ∈ pins.refs := Pinout.mem_refs he
  have place : ∀ r ∈ pins.refs, [r] ∈ control.places := by decide
  have shown : ∀ r ∈ pins.refs, ¬ r.HiddenBy ([left, right].flatMap Action.inputs)
      ([left, right].flatMap Action.outputs) := by
    simp [pins, Pinout.refs, PortRef.HiddenBy, left, right, Action.inputs, Action.outputs]
  exact ⟨place _ hr, fun s s' _ hs hf =>
    ⟨s', hs ▸ .batch (evFires_withActions.mpr ⟨by simpa using shown _ hr, hf⟩), rfl⟩⟩

/-- The free methods of the parts are the ports of the design. -/
theorem ports_offers {env t} : ((offers env t).filter fun o =>
      control.rules.all fun r => decide (o.ev.ref ∉ r.calls)).Perm
    (pins.offers (pins.view rtl env t)) :=
  List.perm_append_comm (l₁ := [_, _]) (l₂ := [_])

theorem cycle {env} (hv : rtl.valid env) (t : Nat) : ∃ F : List (List (Ev String)),
    (∀ c ∈ F, Step parts merge Eq control.places c []) ∧ ((offers env t).flatMap Offer.shown).Perm
      (F.flatten ++ (pins.handshakes (pins.view rtl env t)).flatMap ([·])) := by
  refine ⟨_, ?_, (control.cycle control_ok (gates_valid hv) nets).trans (.append_left _ ?_)⟩
  · simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
    rintro _ ⟨r, ⟨hr, on⟩, rfl⟩
    exact picked hv t r hr on
  · rw [List.flatMap_singleton', ← Pinout.offers_shown]
    exact ports_offers.flatMap_right _

/-! ## 5. The result -/

abbrev matrix : CM String := partsCM.exposed control.places ([·])

theorem rtl_sound : Sound merge matrix rtl pins :=
  ⟨⟨by decide +kernel, by decide +kernel, receptive_of_wellFormed (by decide +kernel)⟩,
    inside.rules allowed order (fun s h => ⟨s, h, rfl⟩) (fun _ => rfl) (fun _ _ => port_step)
      fun _ => cycle⟩

end Graphiti.AtomicActions.Merge

#print axioms Graphiti.AtomicActions.Merge.rtl_sound
