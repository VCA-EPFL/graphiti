/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Join
import Graphiti.Projects.AtomicActions.Lowering.Rename
import Graphiti.Projects.AtomicActions.Examples.RunningTotalRTL

/-!
# Example: two running totals in a chain, from one netlist

The output of a running total goes into another one: totals of totals.  The netlist of
`RunningTotalRTL.lean` is used twice, and nothing is proved about its gates again.

1. **What is connected** (`chain`), and the netlist, which is computed (`rtl2`).
2. **It is sound** (`rtl2_sound`): `Sound.join`, from the soundness of the netlist and its
   spec.  All that is left to check is about names, nets and the order of ports.
3. **The result** (`rtl2_correct`): one spec for the chain.  This proof is about the two
   specs only.
4. **A ring** of the same two circuits: the matrices allow it, but the gates do not.
-/

namespace Graphiti.AtomicActions.TwoTotals

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Lowering RunningTotalRTL

/-! ## 1. What is connected -/

/-- The second instance has ports `second.in` and `second.out`. -/
abbrev second := InternalPort.swap "total" "second"

def chain : Joint Wires Wires where
  fst := pins
  snd := pins.rename second
  links := [⟨port "total" "out", port "second" "in"⟩]
  wires := [("clk", "clk"), ("out_valid", "in_valid"), ("out_ready", "in_ready"),
    ("out_data", "in_data")]
  names₁ := [("clk", "clk"), ("in_valid", "in_valid"), ("in_ready", "in_ready"),
    ("in_data", "in_data")]
  names₂ := [("out_valid", "out_valid"), ("out_ready", "out_ready"), ("out_data", "out_data")]

theorem chain_fits : chain.Fits where
  wired := by
    intro r₁ r₂ h
    simp only [Joint.Agree, chain, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [Wired, chain, Pinout.handshakes, Pinout.rename, pins, h, InternalPort.swap]
  stay₁ := by
    intro r r' h
    simp only [Joint.Agree, chain, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [chain, pins, h, Chan.look, Joint.pick, linked, lookup_cons_ite]
  stay₂ := by
    intro r r' h
    simp only [Joint.Agree, chain, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at h
    simp [chain, Pinout.rename, pins, h, Chan.look, Joint.pick, linked, lookup_cons_ite,
      InternalPort.swap]
  single := by decide
  apart := by decide
  across := by decide

/-- Both netlists as one: 22 cells. -/
def rtl2 : YosysModule := yosys_eval% chain.rtl rtl rtl "two_totals"

/-! ## 2. It is sound -/

/-- The netlist, for its spec: from here on, the design is not mentioned. -/
theorem rtl_spec : Sound spec total.matrix rtl pins :=
  rtl_lowers.sound.spec (cm' := .top) (refines_cm_of_refines_no_internals total_correct rfl)

/-- The two specs, and a rule that moves a value from one to the other. -/
abbrev specs := joined spec (spec.mapPorts second)
  (.sum spec.owns total.matrix (total.matrix.rename second)) chain.links

theorem rtl2_sound : Sound specs
    (CM.joined (.sum spec.owns total.matrix (total.matrix.rename second))
      (chain.pins.refs.map ([·]) ++ chain.links.map Place.link)) rtl2 chain.pins :=
  Sound.join (j := chain) rtl_spec (rtl_spec.rename InternalPort.swap_swap)
    ⟨rfl, rfl, by simp [chain, pins], by simp [chain, pins]⟩
    ⟨rfl, rfl, by simp [chain, Pinout.rename, pins], by simp [chain, Pinout.rename, pins]⟩
    chain_fits (by check_order) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

/-! ## 3. The result -/

/-- `x` is added to the first total, and that to the second one, at once. -/
def spec2 : Module String (Byte × Byte × List Byte) :=
  primN
    [(port "total" "in", ⟨Byte, fun s x s' =>
      s' = (x + s.1, x + s.1 + s.2.1, s.2.2 ++ [x + s.1 + s.2.1])⟩)]
    [(port "second" "out", ⟨Byte, fun s y s' => s = (s'.1, s'.2.1, y :: s'.2.2)⟩)]
    (· = (0, 0, []))

instance : MatchInterface specs spec2 := by
  apply MatchInterface_simpler <;> intro p <;> rfl

section

variable {r₁ r₂ : Byte} {o₁ o₂ : List Byte} {p v s'}

theorem specs_in : specs.evStep (.inp p v) ((r₁, o₁), r₂, o₂) s' ↔ p = port "total" "in" ∧
    ∃ x : Byte, v = ⟨_, x⟩ ∧ s' = ((x + r₁, o₁ ++ [x + r₁]), r₂, o₂) := by
  obtain ⟨⟨r₁', o₁'⟩, r₂', o₂'⟩ := s'
  simp [joined, evStep_withActions, evStep_product, evStep_mapPorts InternalPort.swap_swap,
    Ev.rename, Ev.ref, spec, PortList.Fires, chain, PortRef.HiddenBy, Action.inputs,
    InternalPort.swap]
  grind

theorem specs_out : specs.evStep (.out p v) ((r₁, o₁), r₂, o₂) s' ↔ p = port "second" "out" ∧
    ∃ (y : Byte) (o : _), v = ⟨_, y⟩ ∧ o₂ = y :: o ∧ s' = ((r₁, o₁), r₂, o) := by
  obtain ⟨⟨r₁', o₁'⟩, r₂', o₂'⟩ := s'
  simp [joined, evStep_withActions, evStep_product, evStep_mapPorts InternalPort.swap_swap,
    Ev.rename, Ev.ref, spec, PortList.Fires, chain, PortRef.HiddenBy, Action.outputs,
    InternalPort.swap]
  grind

theorem specs_link {r} (hr : r ∈ specs.internals) : r ((r₁, o₁), r₂, o₂) s' ↔
    ∃ (x : Byte) (o : _), o₁ = x :: o ∧ s' = ((r₁, o), x + r₂, o₂ ++ [x + r₂]) := by
  obtain ⟨⟨r₁', o₁'⟩, r₂', o₂'⟩ := s'
  obtain rfl := List.mem_singleton.mp hr
  rw [fire_wire CM.sum_separates (by decide) (by decide)]
  simp [evStep_mapPorts InternalPort.swap_swap, Ev.rename, spec, PortList.Fires,
    InternalPort.swap]
  grind

end

/-- The values between the two are already in the second total of `spec2`. -/
def Rel (d : (Byte × List Byte) × (Byte × List Byte)) (s : Byte × Byte × List Byte) : Prop :=
  s = (d.1.1, (finish d.2.1 d.1.2).1, d.2.2 ++ (finish d.2.1 d.1.2).2)

theorem specs_correct : specs ⊑ spec2 := by
  refine refines_of_refines_cm (cm := CM.top) rfl
    ⟨inferInstance, Rel, refines_cm_of_lockstep ?ports ?rule, ?start⟩
  case ports =>
    rintro (⟨p, v⟩ | ⟨p, v⟩) ⟨⟨r₁, o₁⟩, r₂, o₂⟩ _ ⟨⟨r₁', o₁'⟩, r₂', o₂'⟩ rfl h
    · obtain ⟨rfl, x, rfl, h⟩ := specs_in.mp h
      simp_all [spec2, PortList.Fires, Rel, finish_append]
    · obtain ⟨rfl, y, o, rfl, rfl, h⟩ := specs_out.mp h
      simp_all [spec2, PortList.Fires, Rel]
  case rule =>
    rintro r hr ⟨⟨r₁, o₁⟩, r₂, o₂⟩ _ ⟨⟨r₁', o₁'⟩, r₂', o₂'⟩ rfl h
    obtain ⟨x, o, rfl, h⟩ := (specs_link hr).mp h
    refine ⟨_, .done _, ?_⟩
    simp_all [Rel, finish]
  case start =>
    rintro ⟨⟨r₁, o₁⟩, r₂, o₂⟩ ⟨h₁, h₂⟩
    cases h₁
    cases h₂
    exact ⟨_, rfl, rfl⟩

theorem rtl2_correct : circuit rtl2 chain.pins ⊑_sync downliftRV spec2 :=
  rtl2_sound.refines ⟨rfl, rfl, by decide, by decide⟩ specs_correct

/-! ## 4. A ring -/

/-- The output of the second one also goes back to the first one. -/
def ring : Joint Wires Wires :=
  { chain with
    links := [⟨port "total" "out", port "second" "in"⟩, ⟨port "second" "out", port "total" "in"⟩]
    wires := chain.wires ++ [("in_valid", "out_valid"), ("in_ready", "out_ready"),
      ("in_data", "out_data")]
    names₁ := [("clk", "clk")]
    names₂ := [] }

/-- The matrix of the design leaves `in` and `out` free, so there is an order. -/
theorem ring_order : (CM.sum spec.owns total.matrix (total.matrix.rename second)).OneOrder
    (ring.pins.refs.map ([·]) ++ ring.links.map Place.link) := by check_order

/-- If both circuits needed `out` before `in`, there would be none: each link would have to
come before the other one. -/
theorem ring_no_order : ¬ (CM.sum spec.owns .outputsFirst .outputsFirst).OneOrder
    (ring.pins.refs.map ([·]) ++ ring.links.map Place.link) := by decide +kernel

/-- But these circuits cannot be put in a ring: each `ready` is computed from the other
one, in the same cycle. -/
theorem ring_loop : (ring.rtl rtl rtl "ring").wellFormed = false := by decide +kernel

end Graphiti.AtomicActions.TwoTotals

#print axioms Graphiti.AtomicActions.TwoTotals.rtl2_sound
#print axioms Graphiti.AtomicActions.TwoTotals.rtl2_correct
#print axioms Graphiti.AtomicActions.TwoTotals.ring_order
#print axioms Graphiti.AtomicActions.TwoTotals.ring_no_order
#print axioms Graphiti.AtomicActions.TwoTotals.ring_loop
