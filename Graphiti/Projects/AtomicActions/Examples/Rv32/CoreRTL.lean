/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Checks

/-!
# Example: the RV32I processor as a netlist

- `Core.lean`: the design, and the proof that it implements the instruction set.
- `Rules.lean`: what the rules call, without circuits.
- `RegisterFile.lean` and `Lowering/Parts.lean`: circuits for the parts, each proved alone.
- `Decoder.lean`, `Alu.lean`, `Datapath.lean`: the gates that compute.
- `Netlist.lean`: everything together; `Checks.lean`: it is well formed.

Here: in each cycle, the calls that the wires show are those of the rules that fire
(`cycle`).  So the netlist implements the design (`rtl_sound`), and the design implements
`multicycleRV32I` (`rtl_correct`).
-/

namespace Graphiti.AtomicActions.Rv32.Core

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Datapath

/-! ## A cycle -/

abbrev pcPins := Queue.pins "p" (id : Word → Word)
abbrev ibPins := Client.pins "ib" (id : Word → Word) (id : Word → Word) (id : Word → Word)
abbrev dbPins := Client.pins "db" reqOf pendOf (id : Word → Word)

/-- What the parts offer in a cycle, and what they are asked for. -/
def offers (env : NetEnv) (t : Nat) : List Offer :=
  ((RegisterFile.pins.offers (registers.view RegisterFile.pins env t) ++
    pcPins.offers (counter.view pcPins env t)) ++
    ibPins.offers (ibus.view ibPins env t)) ++
    dbPins.offers (dbus.view dbPins env t)

/-- The nets in `control` are the right ones. -/
theorem nets {env t} : control.Nets env t (offers env t) := rfl

/-- Each part follows its spec, so together they follow `parts`. -/
theorem inside : Inside rtl parts partsCM (((RegisterFile.pins.refs ++ pcPins.refs) ++
    ibPins.refs) ++ dbPins.refs) fun env t => (offers env t).flatMap Offer.shown := by
  simp only [offers, List.flatMap_append, Pinout.offers_shown]
  exact .and (.and (.and
    (Instance.inside fits_x rfl RegisterFile.pins_fit fun _ => RegisterFile.rtl_tracks)
    (Instance.inside fits_p rfl ⟨rfl, rfl, by simp [Queue.pins], by simp [Queue.pins]⟩
      fun _ hv => Queue.rtl_tracks_from (dec := id) (x := some 0#32) hv) (by check_order))
    (Instance.inside fits_ib rfl Client.pins_fit fun _ => Client.rtl_tracks) (by check_order))
    (Instance.inside fits_db rfl Client.pins_fit fun _ => Client.rtl_tracks) (by check_order)

/-! The bits that `request` sends. -/

theorem ask_eq {env t} : reqOf (evalBitsW env t 69 askBits) =
    ⟨evalBitsW env t 32 reqAddr, evalBitsW env t 32 (bus 32 reqData),
      evalBitsW env t 4 (bus 4 reqSel), evalBitsW env t 1 [.net isStore] = 1#1⟩ := by
  simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

theorem note_eq {env t} : pendOf (evalBitsW env t 42 noteBits) =
    ⟨evalBitsW env t 32 (bus 32 pc4), evalBitsW env t 5 (bus 5 rd),
      evalBitsW env t 3 (bus 3 (insn + 12)), evalBitsW env t 2 (bus 2 addr)⟩ := by
  simp only [pendOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
  rfl

section

variable {env : NetEnv} (hv : rtl.valid env) (t : Nat)
include hv

theorem glue_valid : ∀ c ∈ glue.cells, cellValid env c := (PartOf.valid rtl_glue hv).2

theorem datapath_valid : ∀ c ∈ Datapath.cells, cellValid env c :=
  fun c hc => glue_valid hv c (glue_datapath hc)

theorem control_valid : ∀ c ∈ control.gates, cellValid env c :=
  fun c hc => glue_valid hv c (glue_control hc)

/-- What is written: the results of `finish` if it fires, or those of `exec`. -/
theorem written : let net := fun w l => evalBitsW env t w l
    net 5 (bus 5 2130) = (if net 1 [.net 2126] = 1#1 then net 5 (bus 5 (todo + 32)) else
      net 5 (bus 5 rd)) ∧
    net 32 (bus 32 2300) = (if net 1 [.net 2126] = 1#1 then net 32 (bus 32 loaded) else
      net 32 (bus 32 value)) ∧
    net 32 (bus 32 2400) = if net 1 [.net 2126] = 1#1 then net 32 (bus 32 todo) else
      net 32 (bus 32 Datapath.next) := by
  have h := glue_valid hv
  simp only [glue, List.forall_mem_append] at h
  have h := h.2
  gates [] at h
  exact ⟨h.1 t, h.2.1 t, h.2.2 t⟩

/-- `exec` and `finish` do not fire together. -/
theorem not_both (on : On env t (.net 2122)) : ¬ On env t (.net 2126) := fun h =>
  control.exclusive (control_valid hv) (r := control.rules[1]) (q := control.rules[0])
    (by decide) (by decide) (by decide) on h (a := .inp (port "x" "wr")) (by decide) (by decide)

theorem picked : ∀ r ∈ control.rules, On env t (.net r.net) →
    Step parts core.toModule Holds places (pick (offers env t) r.calls) [] := by
  obtain ⟨w₁, w₂, w₃⟩ := written hv t
  dsimp only at w₁ w₂ w₃
  have guard := fun r hr on => control.guarded (control_valid hv) (t := t) (r := r) hr on
  simp only [control, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at guard ⊢
  refine ⟨fun on => ?_, fun on => ?_, fun on => ?_, fun on => ?_⟩
  · -- finish
    let todo' := pendOf (evalBitsW env t 42 (bus 42 todo))
    have l := loaded_eq (fun c hc => datapath_valid hv c (by simp [cells, hc])) t todo' (bus_part 37 (by omega)).symm
      (bus_part 40 (by omega)).symm
    have r : todo'.rd = _ := (bus_part 32 (by omega)).symm
    have n : todo'.next = evalBitsW env t 32 (bus 32 todo) := (bus_part 0 (by omega)).symm
    convert finishes_step (a := (todo', evalBitsW env t 32 (bus 32 answer))) using 1
    simp only [on, ite_true] at w₁ w₂ w₃
    simp only [finishes, finished, writes, ← l, r, n, ← w₁, ← w₂, ← w₃]
    rfl
  · -- exec
    simp only [not_both hv t on, ite_false] at w₁ w₂ w₃
    convert execs_step (Datapath.execs (datapath_valid hv) (guard.2.1 on)) using 1
    rw [← w₁, ← w₂, ← w₃]
    rfl
  · -- request
    convert requests_step (asks (datapath_valid hv) (guard.2.2 on)) using 1
    rw [← ask_eq, ← note_eq]
    rfl
  · exact fetches_step (pc := evalBitsW env t 32 (bus 32 2200))

end

/-- The call for an event on a port of the design. -/
theorem shown_calls {o o' : Offer} (h : (o.can = 1#1 ∧ o.ask = 1#1) ↔ (o'.can = 1#1 ∧ o'.ask = 1#1))
    (he : calls o.ev = [o'.ev]) : o.shown.flatMap calls = o'.shown := by
  simp only [Offer.shown, h]
  split <;> simp [he]

/-- The calls of the ports. -/
theorem ports_calls {env t} : (((offers env t).filter fun o =>
      control.rules.all fun r => decide (o.ev.ref ∉ r.calls)).flatMap Offer.shown).Perm
    ((pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  have ports : pins.view rtl env t =
      let net := fun w l => evalBitsW env t w l
      ⟨net 1 [.net 3], net 1 [.net 4], net 32 (bus 32 700), net 1 [.net 5], net 1 [.net 6],
        net 32 (bus 32 800), net 1 [.net 7], net 1 [.net 8], net 32 (bus 32 900),
        net 32 (bus 32 932), net 4 (bus 4 964), net 1 [.net 968], net 1 [.net 9], net 1 [.net 10],
        net 32 (bus 32 2000)⟩ := by
    rfl
  have req : reqOf (evalBitsW env t 69 (bus 69 900)) = ⟨evalBitsW env t 32 (bus 32 900),
      evalBitsW env t 32 (bus 32 932), evalBitsW env t 4 (bus 4 964),
      evalBitsW env t 1 [.net 968] = 1#1⟩ := by
    simp only [reqOf, extract_bits, Nat.reduceAdd, Nat.reduceLeDiff]
    rfl
  rw [← Pinout.offers_shown, List.flatMap_assoc, ports]
  change (Offer.shown _ ++ (Offer.shown _ ++ (Offer.shown _ ++ (Offer.shown _ ++ [])))).Perm
    ((Offer.shown _).flatMap calls ++ ((Offer.shown _).flatMap calls ++
      ((Offer.shown _).flatMap calls ++ ((Offer.shown _).flatMap calls ++ []))))
  refine ((List.perm_append_comm_assoc _ _ _).append_left _).trans (.of_eq ?_)
  refine congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_) (congrArg₂ _ (Eq.symm ?_)
    (congrArg₂ _ (Eq.symm ?_) rfl))) <;> refine shown_calls .rfl ?_
  · rfl
  · exact congrArg (fun q => [Ev.out (port "db" "req") ⟨DMemReq, q⟩]) req.symm
  · rfl
  · rfl

/-- **One cycle**: the calls to the parts are those of the rules that fire and of the ports. -/
theorem cycle {env} (hv : rtl.valid env) (t : Nat) : ∃ F : List (List (Ev String)),
    (∀ c ∈ F, Step parts core.toModule Holds places c []) ∧ ((offers env t).flatMap Offer.shown).Perm
      (F.flatten ++ (pins.handshakes (pins.view rtl env t)).flatMap calls) := by
  refine ⟨_, ?_, (control.cycle control_ok (control_valid hv) nets).trans
    (.append_left _ ports_calls)⟩
  simp only [List.mem_map, List.mem_filter, decide_eq_true_eq]
  rintro _ ⟨r, ⟨hr, on⟩, rfl⟩
  exact picked hv t r hr on

/-! ## The result -/

/-- The matrix of the processor, computed. -/
abbrev matrix : CM String := partsCM.exposed places callsAt

/-- The netlist never does anything that the design cannot do. -/
theorem rtl_sound : Sound core.toModule matrix rtl pins :=
  ⟨⟨rtl_ports, rtl_clocked, receptive_of_wellFormed rtl_wf⟩,
    inside.rules allowed order init_holds calls_at (fun _ _ => port_step) fun _ => cycle⟩

/-- **The netlist implements RV32I**: it follows the spec that SERV was proved against. -/
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV multicycleRV32I :=
  (rtl_sound.spec (core_refines (cm := .top))).refines_downlift pins_fit

end Graphiti.AtomicActions.Rv32.Core

#print axioms Graphiti.AtomicActions.Rv32.Core.rtl_sound
#print axioms Graphiti.AtomicActions.Rv32.Core.rtl_correct
