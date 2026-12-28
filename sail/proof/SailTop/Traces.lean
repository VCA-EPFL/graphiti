/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Refinement

/-!
# The traces that the devices see

A trace is a list of requests (`mmio_req`) and answers (`mmio_resp`).  `Polite 0 l`: in `l`, each answer comes after a request that has
no answer yet.  For such devices, only a trap of the model leads to `free` (`polite_traces`).
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open Module
open RTLIL.GeneralizedRV32ISpec
open LeanRV32I LeanRV32I.Functions
open Dual (dev)

variable {small : Bool} {cut : Word → Word} {prog data : Mem}

/-- The devices only answer requests; `n` requests have no answer yet. -/
def Polite : Nat → Trace String → Prop
  | _, [] => True
  | n, .output _ _ :: l => Polite (n + 1) l
  | n + 1, .input _ _ :: l => Polite n l
  | 0, .input _ _ :: _ => False

/-- The number of requests without an answer. -/
def Open (n : Nat) : SailState → Prop
  | .run .. => n = 0
  | .wait .. => n = 1
  | .free => True

theorem polite_star {s s' : Module.State String SailState} {l n} (h : @star _ _ (state_transition (sailMachine small cut prog data)) s l s')
    (hm : s.module = sailMachine small cut prog data) (hn : Open n s.state) (hp : Polite n l) :
    @star _ _ (state_transition (sailMachine small cut prog data false)) ⟨s.state, sailMachine small cut prog data false⟩ l ⟨s'.state, sailMachine small cut prog data false⟩ := by
  letI := state_transition (sailMachine small cut prog data false)
  induction h generalizing n with
  | refl => exact .refl _
  | step s₁ s₂ s₃ l₁ l₂ hs _ ih =>
    obtain ⟨t, _⟩ := s₁
    obtain rfl := hm
    dsimp only at hn ⊢
    obtain ⟨hm, ⟨e, rfl, he⟩ | ⟨rfl, r, hr, hi⟩⟩ := step_cases hs
    · obtain ⟨n', hn', hp', he'⟩ : ∃ n', Open n' s₂.state ∧ Polite n' l₂ ∧ (sailMachine small cut prog data false).evStep e t s₂.state := by
        rcases e with ⟨p, v⟩ | ⟨p, v⟩
        · obtain ⟨rfl, w, rfl, h⟩ : p = ↑"mmio_resp" ∧ ∃ w, v = ⟨Word, w⟩ ∧ Answer true t w s₂.state := by simpa [PortList.Fires] using sail_inp.mp he
          simp only [sail_inp, PortList.Fires, if_true, Sigma.mk.injEq, heq_eq_eq, true_and, exists_eq_left']
          cases n with
          | zero => simp [Ev.toIO, Polite] at hp
          | succ n =>
            refine ⟨n, ?_, by simpa [Ev.toIO, Polite] using hp, ?_⟩ <;> cases t <;> simp_all [Answer, Open]
        · obtain ⟨rfl, q, rfl, h⟩ : p = ↑"mmio_req" ∧ ∃ q, v = ⟨DMemReq, q⟩ ∧ Ask t q s₂.state := by simpa [PortList.Fires] using sail_out.mp he
          simp only [sail_out, PortList.Fires, if_true, Sigma.mk.injEq, heq_eq_eq, true_and, exists_eq_left']
          refine ⟨n + 1, ?_, by simpa [Ev.toIO, Polite] using hp, h⟩
          unfold Ask at h
          split at h <;> simp_all [Open]
          obtain ⟨_, _, _, _, _, h⟩ := h
          simp [h]
      exact .step _ _ _ _ _ (step_of_evStep he') (ih hm hn' hp')
    · obtain rfl : r = Step prog cut := by simpa [sailMachine] using hr
      refine .step _ _ _ [] _ (.internal (by simp [sailMachine]) hi) (ih hm ?_ (by simpa using hp))
      revert hi
      generalize s₂.state = t'
      intro hi
      cases hi <;> simp_all [Open]

/-- **For devices that only answer requests, only a trap leads to `free`.** -/
theorem polite_traces {l} (h : spec_behaviour (sailMachine small cut prog data) l) (hp : Polite 0 l) : spec_behaviour (sailMachine small cut prog data false) l := by
  obtain ⟨s, s', ⟨hi, hm⟩, hs⟩ := h
  refine ⟨_, _, ⟨?_, rfl⟩, polite_star hs hm ?_ hp⟩
  · exact hi
  · obtain ⟨_, _, _, h⟩ := hi
    simp [h, Open]

/-- **All that the devices see of our machine, they can see of the official model.** -/
theorem simple_traces (small : Bool) {has : Word → Bool} (hh : ∀ a, may small a (.Load .Data) = true → dev (wordAlign a) = false → has (wordAlign a) = true)
    (cut : Word → Word) (prog data : Mem) {l : Trace String} (h : imp_behaviour (system (simple dev) prog data has cut).toModule l) :
    spec_behaviour (sailMachine small cut prog data) l ∧ (Polite 0 l → spec_behaviour (sailMachine small cut prog data false) l) :=
  have h' := refines_cm_trace_inclusion (simple_sail small hh cut prog data CM.edge) l h
  ⟨h', polite_traces h'⟩

end Graphiti.AtomicActions.Rv32.SailTop

#print axioms Graphiti.AtomicActions.Rv32.SailTop.simple_traces
