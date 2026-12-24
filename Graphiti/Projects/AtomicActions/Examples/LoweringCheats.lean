/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.RunningTotalRTL

/-!
# Useless netlists, and why the contract rejects them

Refinement alone is satisfied by a circuit that does nothing.  Each part of
`Lowers` rules out one of these:

- `gated` has a register clocked by a data wire: rejected by `clocked`;
- `unclocked` has a memory written without a clock: rejected by `clocked`;
- `loop` has contradictory equations: rejected by `runs`;
- `dead` is never ready: rejected by the progress of inputs;
- `sink` accepts everything and never outputs: rejected by the progress of
  outputs.
-/

namespace Graphiti.AtomicActions.RunningTotalRTL.Cheats

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Lowering

/-! ## A register on the wrong clock -/

def gated : YosysModule :=
  { rtl with cells := ⟨"bad", .dff 1 true [.net 3] [.net 3] [.net 99]⟩ :: rtl.cells }

theorem gated_rejected : ¬ Lowers total.toModule total.matrix gated pins :=
  fun h => absurd h.clocked (by decide +kernel)

/-- A memory whose write port has no clock.  Its meaning is that of a clocked one. -/
def unclocked : YosysModule :=
  { rtl with cells := ⟨"bad", .mem 1 2 0 1 []
      [{ clkEnable := false, addrBits := [.net 3], dataBits := [.net 3], enBits := [.net 3] }] []⟩ ::
    rtl.cells }

theorem unclocked_rejected : ¬ Lowers total.toModule total.matrix unclocked pins :=
  fun h => absurd h.clocked (by decide +kernel)

/-! ## A wire equal to its own negation -/

def loop : YosysModule :=
  { rtl with cells := ⟨"bad", .unary .not false 1 1 [.net 99] [.net 99]⟩ :: rtl.cells }

theorem loop_rejected : ¬ Lowers total.toModule total.matrix loop pins := by
  intro h
  obtain ⟨env, hv, -⟩ := h.runs fun _ _ _ => 0
  have h := hv.cell "bad"
  yosys_simp [loop] at h

/-! ## Constant outputs -/

/-- No gate: `in_ready` is the constant `r` and `out_valid` is 0. -/
def const (r : Bit) : YosysModule where
  name := "const"
  ports := [⟨"clk", .input, [.net 2]⟩,
    ⟨"in_valid", .input, [.net 3]⟩, ⟨"in_ready", .output, [r]⟩, ⟨"in_data", .input, bus 8 5⟩,
    ⟨"out_valid", .output, [.zero]⟩, ⟨"out_ready", .input, [.net 14]⟩,
    ⟨"out_data", .output, bus 8 15⟩]
  cells := []

/-- An execution where every input is offered and every output is taken. -/
theorem const_busy {r} (h : Lowers total.toModule total.matrix (const r) pins) :
    ∃ env Inv, Follows total.toModule total.matrix pins (pins.view (const r) env) Inv ∧
      ∀ t, (pins.view (const r) env t).inValid = 1#1 ∧ (pins.view (const r) env t).outReady = 1#1 := by
  obtain ⟨env, hv, hin⟩ := h.runs fun _ w _ => BitVec.ofNat w 1
  obtain ⟨Inv, hs⟩ := h.cycles env hv
  refine ⟨env, Inv, hs, fun t => ⟨?_, ?_⟩⟩
  · exact hin ⟨"in_valid", .input, [.net 3]⟩ (by simp [const]) t
  · exact hin ⟨"out_ready", .input, [.net 14]⟩ (by simp [const]) t

theorem start_state {s} : total.toModule.init_state s → s = st [] 0 [] := by
  obtain ⟨i, r, o, n₁, n₂, -⟩ := s
  rintro ⟨rfl, rfl, rfl, rfl, rfl, -⟩
  rfl

theorem taking {v : Nat → Wires} (h : ∀ t, (v t).outReady = 1#1) (t : Nat) :
    pins.Taking fun k => v (t + k) := by
  intro k c hc
  obtain rfl := List.mem_singleton.mp hc
  exact h _

theorem dead_rejected : ¬ Lowers total.toModule total.matrix (const .zero) pins := by
  intro h
  obtain ⟨env, Inv, hs, hb⟩ := const_busy h
  obtain ⟨s, hstart, hi⟩ := hs.start
  obtain ⟨k, hk⟩ := hs.inputs 0 s hi _ (List.mem_singleton.mpr rfl)
    (fun x => start_state hstart ▸ ⟨_, does_in x⟩) (taking (fun t => (hb t).2) 0)
    (by intro k c hc; obtain rfl := List.mem_singleton.mp hc; exact (hb _).1)
  simp [Pinout.view, pins, const, YosysModule.portSig, evalBitsW] at hk

abbrev isOut : IOEvent String → Bool
  | .output _ _ => true
  | .input _ _ => false

/-- Every input accepted is still there, or was output. -/
theorem does_length {s tr s'} (h : Does total.toModule s tr s') :
    ∀ i r o, s = st i r o → ∃ i' r' o', s' = st i' r' o' ∧
      i'.length + o'.length + tr.countP isOut = i.length + o.length + tr.countP (! isOut ·) := by
  refine h.ind (Q := fun s tr s' => ∀ i r o, s = st i r o → ∃ i' r' o', s' = st i' r' o' ∧
      i'.length + o'.length + tr.countP isOut = i.length + o.length + tr.countP (! isOut ·))
    ?_ ?_ ?_
  · exact fun s i r o h => ⟨i, r, o, h, rfl⟩
  · rintro (⟨p, v⟩ | ⟨p, v⟩) _ s₁ tr s' h ih i r o rfl
    · obtain ⟨-, x, -, h⟩ := in_does.mp h
      obtain ⟨i', r', o', e, hl⟩ := ih _ _ _ h
      refine ⟨i', r', o', e, ?_⟩
      simp [Ev.toIO] at hl ⊢
      omega
    · obtain ⟨-, y, o₁, -, rfl, h₁⟩ := out_does.mp h
      obtain ⟨i', r', o', e, hl⟩ := ih _ _ _ h₁
      refine ⟨i', r', o', e, ?_⟩
      simp [Ev.toIO] at hl ⊢
      omega
  · rintro a ha _ s₁ tr s' h ih i r o rfl
    simp only [total_internals, List.mem_singleton] at ha
    subst ha
    obtain ⟨x, i₁, rfl, h₁⟩ := step_does.mp h
    obtain ⟨i', r', o', e, hl⟩ := ih _ _ _ h₁
    refine ⟨i', r', o', e, ?_⟩
    simp at hl ⊢
    omega

theorem sink_rejected : ¬ Lowers total.toModule total.matrix (const .one) pins := by
  intro h
  obtain ⟨env, Inv, hs, hb⟩ := const_busy h
  obtain ⟨s, hstart, hi⟩ := hs.start
  obtain ⟨tr, hp, ha⟩ := hs.ordered 0
  obtain ⟨s₁, hd, hi₁⟩ := hs.cycle 0 s tr hi hp ha
  replace hp := hp.map Ev.toIO
  obtain ⟨i, r, o, hs₁, hl⟩ := does_length hd [] 0 [] (start_state hstart)
  have hready : (pins.view (const .one) env 0).inReady = 1#1 := by
    simp [Pinout.view, pins, const, YosysModule.portSig, evalBitsW]
  have hvalid : ∀ t, (pins.view (const .one) env t).outValid = 0#1 := by
    simp [Pinout.view, pins, const, YosysModule.portSig, evalBitsW]
  have hcan : CanOutput total.toModule
      (⟨port "total" "out", Byte, Wires.outValid, Wires.outReady, Wires.outData⟩ : Chan Wires)
      s₁ := by
    have h₀ := hvalid 0
    have h₁ := (hb 0).1
    rw [hp.countP_eq, hp.countP_eq] at hl
    generalize pins.view (const .one) env 0 = v at hl h₀ h₁ hready
    simp [Pinout.handshakes, Ev.toIO, pins, h₀, h₁, hready, isOut] at hl
    rw [hs₁]
    match i, o, hl with
    | _, y :: o, _ => exact ⟨y, _, does_out y⟩
    | x :: i, [], _ => exact ⟨x + r, _, does_step.trans (does_out _)⟩
    | [], [], hl => simp at hl
  obtain ⟨k, hk⟩ := hs.outputs 1 _ hi₁ _ (List.mem_singleton.mpr rfl) hcan (taking (fun t => (hb t).2) 1)
  simp [hvalid] at hk

end Graphiti.AtomicActions.RunningTotalRTL.Cheats

#print axioms Graphiti.AtomicActions.RunningTotalRTL.Cheats.gated_rejected
#print axioms Graphiti.AtomicActions.RunningTotalRTL.Cheats.unclocked_rejected
#print axioms Graphiti.AtomicActions.RunningTotalRTL.Cheats.loop_rejected
#print axioms Graphiti.AtomicActions.RunningTotalRTL.Cheats.dead_rejected
#print axioms Graphiti.AtomicActions.RunningTotalRTL.Cheats.sink_rejected
