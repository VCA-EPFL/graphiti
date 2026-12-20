/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Event
public import Graphiti.Core.Graph.ExprLow

@[expose] public section

/-!
# Atomic actions on modules

An `Action` is a bundle of ordinary `Connection`s that fire together as one
internal step: the generalisation of `Module.connect'` (one connection) to
Bluespec-style rules that call several methods atomically.  Like a Bluespec
rule, an action first reads all the outputs it uses, then writes all its inputs.

`addActions` is built from two simpler operations, each with its own refinement
lemma:
- `addRules`: add internal rules, keeping every port (`refines_φ_addRules`);
- `hide`: remove ports from the interface (`refines_φ_hide`).
-/

open Batteries (AssocList)

namespace Graphiti

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S I : Type _}

theorem find?_foldl_eraseAll {β} (ps : List (InternalPort Ident)) (m : PortMap Ident β) (p) :
    (ps.foldl (fun acc q => acc.eraseAll q) m).find? p = if p ∈ ps then none else m.find? p := by
  induction ps generalizing m with
  | nil => simp
  | cons q qs ih =>
    simp only [List.foldl_cons, ih, List.mem_cons]
    by_cases h : p = q <;> simp [h, AssocList.find?_eraseAll_neq, -AssocList.find?_eq]

/-! ## Hiding ports -/

/-- Remove ports from the interface (what `connect'` does to its two ports). -/
def hide (m : Module Ident S) (ins outs : List (InternalPort Ident)) : Module Ident S :=
  { m with inputs := ins.foldl (fun acc q => acc.eraseAll q) m.inputs,
           outputs := outs.foldl (fun acc q => acc.eraseAll q) m.outputs }

section Hide

variable {m : Module Ident S} {ins outs : List (InternalPort Ident)} {p : InternalPort Ident}

theorem getIO_hide_in_notin (h : p ∉ ins) : (m.hide ins outs).inputs.getIO p = m.inputs.getIO p := by
  simp [hide, PortMap.getIO, find?_foldl_eraseAll, h, -AssocList.find?_eq]

theorem getIO_hide_in_in (h : p ∈ ins) :
    (m.hide ins outs).inputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  simp [hide, PortMap.getIO, find?_foldl_eraseAll, h, -AssocList.find?_eq]

theorem getIO_hide_out_notin (h : p ∉ outs) : (m.hide ins outs).outputs.getIO p = m.outputs.getIO p := by
  simp [hide, PortMap.getIO, find?_foldl_eraseAll, h, -AssocList.find?_eq]

theorem getIO_hide_out_in (h : p ∈ outs) :
    (m.hide ins outs).outputs.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  simp [hide, PortMap.getIO, find?_foldl_eraseAll, h, -AssocList.find?_eq]

end Hide

theorem find?_hide_inputs {m : Module Ident S} {ins outs p} :
    (m.hide ins outs).inputs.find? p = if p ∈ ins then none else m.inputs.find? p :=
  find?_foldl_eraseAll ins m.inputs p

theorem find?_hide_outputs {m : Module Ident S} {ins outs p} :
    (m.hide ins outs).outputs.find? p = if p ∈ outs then none else m.outputs.find? p :=
  find?_foldl_eraseAll outs m.outputs p

theorem find?_fst_hide_inputs {m : Module Ident S} {ins outs p} :
    ((m.hide ins outs).inputs.find? p).map Sigma.fst =
      if p ∈ ins then none else (m.inputs.find? p).map Sigma.fst := by
  rw [find?_hide_inputs]; split <;> rfl

theorem find?_fst_hide_outputs {m : Module Ident S} {ins outs p} :
    ((m.hide ins outs).outputs.find? p).map Sigma.fst =
      if p ∈ outs then none else (m.outputs.find? p).map Sigma.fst := by
  rw [find?_hide_outputs]; split <;> rfl

instance MatchInterface_hide {imod : Module Ident I} {smod : Module Ident S}
    [mm : MatchInterface imod smod] {ins outs} :
    MatchInterface (imod.hide ins outs) (smod.hide ins outs) where
  inputs_present p := by
    by_cases h : p ∈ ins <;> simp [hide, find?_foldl_eraseAll, h, mm.inputs_present p, -AssocList.find?_eq]
  outputs_present p := by
    by_cases h : p ∈ outs <;> simp [hide, find?_foldl_eraseAll, h, mm.outputs_present p, -AssocList.find?_eq]
  input_types p := by
    have := mm.input_types p
    by_cases h : p ∈ ins <;> simp_all [hide, find?_foldl_eraseAll, PortMap.getIO, -AssocList.find?_eq]
  output_types p := by
    have := mm.output_types p
    by_cases h : p ∈ outs <;> simp_all [hide, find?_foldl_eraseAll, PortMap.getIO, -AssocList.find?_eq]

/-- Hiding ports preserves refinement. -/
theorem refines_φ_hide {imod : Module Ident I} {smod : Module Ident S}
    [MatchInterface imod smod] {φ ins outs} :
    imod ⊑_{φ} smod → imod.hide ins outs ⊑_{φ} smod.hide ins outs := by
  intro href i s hφ
  obtain ⟨hin, hout, hint⟩ := href _ _ hφ
  refine ⟨?_, ?_, hint⟩
  · intro p mid v hr
    by_cases h : p ∈ ins
    · rw [PortMap.rw_rule_execution (h := getIO_hide_in_in h)] at hr; simp at hr
    · rw [PortMap.rw_rule_execution (h := getIO_hide_in_notin h)] at hr
      obtain ⟨a, b, hsa, hex, hφ'⟩ := hin _ _ _ hr
      refine ⟨a, b, ?_, hex, hφ'⟩
      rw [PortMap.rw_rule_execution (h := getIO_hide_in_notin h)]
      simpa [cast_cast] using hsa
  · intro p mid v hr
    by_cases h : p ∈ outs
    · rw [PortMap.rw_rule_execution (h := getIO_hide_out_in h)] at hr; simp at hr
    · rw [PortMap.rw_rule_execution (h := getIO_hide_out_notin h)] at hr
      obtain ⟨a, b, hex, hsb, hφ'⟩ := hout _ _ _ hr
      refine ⟨a, b, hex, ?_, hφ'⟩
      rw [PortMap.rw_rule_execution (h := getIO_hide_out_notin h)]
      simpa [cast_cast] using hsb

/-! ## Adding internal rules -/

/-- Add internal rules, keeping every port. -/
def addRules (m : Module Ident S) (rs : List (RelInt S)) : Module Ident S :=
  { m with internals := rs ++ m.internals }

instance MatchInterface_addRules {imod : Module Ident I} {smod : Module Ident S}
    [mm : MatchInterface imod smod] {ris rss} :
    MatchInterface (imod.addRules ris) (smod.addRules rss) where
  inputs_present := mm.inputs_present
  outputs_present := mm.outputs_present
  input_types := mm.input_types
  output_types := mm.output_types

@[simp] theorem addRules_inputs {m : Module Ident S} {rs} : (m.addRules rs).inputs = m.inputs := rfl
@[simp] theorem addRules_outputs {m : Module Ident S} {rs} : (m.addRules rs).outputs = m.outputs := rfl

/-- Adding rules preserves refinement, provided each new implementation rule is
simulated by internal steps of the extended spec. -/
theorem refines_φ_addRules {imod : Module Ident I} {smod : Module Ident S}
    [MatchInterface imod smod] {φ} {ris : List (RelInt I)} {rss : List (RelInt S)}
    (href : imod ⊑_{φ} smod)
    (hsim : ∀ ri ∈ ris, ∀ i s i', φ i s → ri i i' →
      ∃ s', existSR (rss ++ smod.internals) s s' ∧ φ i' s') :
    imod.addRules ris ⊑_{φ} smod.addRules rss := by
  intro i s hφ
  obtain ⟨hin, hout, hint⟩ := href i s hφ
  refine ⟨?_, ?_, ?_⟩
  · intro p mid v hr
    obtain ⟨a, b, hsa, hex, hφ'⟩ := hin p mid v hr
    exact ⟨a, b, hsa, existSR_append_right _ _ _ _ hex, hφ'⟩
  · intro p mid v hr
    obtain ⟨a, b, hex, hsb, hφ'⟩ := hout p mid v hr
    exact ⟨a, b, existSR_append_right _ _ _ _ hex, hsb, hφ'⟩
  · intro rule mid hmem hr
    simp only [addRules, List.mem_append] at hmem
    obtain hmem | hmem := hmem
    · exact hsim rule hmem i s mid hφ hr
    · obtain ⟨m, hex, hφ'⟩ := hint rule mid hmem hr
      exact ⟨m, existSR_append_right _ _ _ _ hex, hφ'⟩

/-- Adding rules does not change what a port does. -/
@[simp] theorem evStep_addRules {m : Module Ident S} {rs : List (RelInt S)} :
    (m.addRules rs).evStep = m.evStep := rfl

@[simp] theorem evFires_addRules {m : Module Ident S} {rs : List (RelInt S)} :
    (m.addRules rs).evFires = m.evFires := evFires_eq_of_evStep evStep_addRules

end Module

/-! ## Actions -/

section Actions

variable {Ident : Type _}


/-- An action: a bundle of ordinary connections fired atomically.  Like a
Bluespec rule, it first reads every output it uses, then writes every input:
each connection carries its value from its output to its input. -/
abbrev Action (Ident : Type _) := List (Connection Ident)

/-- The ports an action touches, in firing order: all outputs, then all inputs. -/
def Action.ports (a : Action Ident) : List (PortRef Ident) :=
  a.map (fun c => .out c.output) ++ a.map (fun c => .inp c.input)

/-- The events of an action, given one value per connection. -/
def Action.events (a : Action Ident) (vs : List (Σ T : Type, T)) : List (Ev Ident) :=
  List.zipWith (fun c v => .out c.output v) a vs ++ List.zipWith (fun c v => .inp c.input v) a vs

theorem zipWith_left {α β γ} (f : α → γ) {a : List α} {vs : List β} (h : vs.length = a.length) :
    List.zipWith (fun x _ => f x) a vs = a.map f := by
  induction a generalizing vs with
  | nil => simp
  | cons c cs ih => cases vs <;> simp_all

theorem Action.events_ref (a : Action Ident) {vs : List (Σ T : Type, T)} (h : vs.length = a.length) :
    (a.events vs).map Ev.ref = a.ports := by
  simp [Action.events, Action.ports, List.map_zipWith, Ev.ref, zipWith_left _ h]

/-- Unfolding the values of a concrete action, one connection at a time. -/
theorem exists_vals_succ {α} {n : Nat} {P : List α → Prop} :
    (∃ vs : List α, vs.length = n + 1 ∧ P vs) ↔ ∃ v vs, vs.length = n ∧ P (v :: vs) := by
  constructor
  · rintro ⟨_ | ⟨v, vs⟩, h, hp⟩
    · simp at h
    · grind
  · rintro ⟨v, vs, h, hp⟩
    grind

/-- The input ports an action consumes. -/
def Action.inputs (a : Action Ident) : List (InternalPort Ident) := a.map (·.input)

/-- The output ports an action consumes. -/
def Action.outputs (a : Action Ident) : List (InternalPort Ident) := a.map (·.output)

end Actions

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S I : Type _}

/-! ## Firing actions -/

/-- The single atomic step of an action: every connection fires, with nothing in between. -/
def fireAction (m : Module Ident S) (a : Action Ident) : RelInt S :=
  fun s s' => ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ m.evFires (a.events vs) s s'

/-- Add actions: one new internal rule each, and every port they use leaves the
interface.  Several actions may share a port: it is hidden only once all rules
are in place. -/
def addActions (m : Module Ident S) (as : List (Action Ident)) : Module Ident S :=
  (m.addRules (as.map m.fireAction)).hide (as.flatMap Action.inputs) (as.flatMap Action.outputs)

/-- Add a single action. -/
def addAction (m : Module Ident S) (a : Action Ident) : Module Ident S := m.addActions [a]

/-! ## Batches on extended and hidden modules -/

/-- Whether a port is removed by `hide ins outs`. -/
def _root_.Graphiti.PortRef.HiddenBy (ins outs : List (InternalPort Ident)) : PortRef Ident → Prop
  | .inp p => p ∈ ins
  | .out p => p ∈ outs

/-- A hidden module fires exactly the events of the visible ports. -/
theorem evStep_hide {m : Module Ident S} {ins outs} {e : Ev Ident} {s s'} :
    (m.hide ins outs).evStep e s s' ↔ ¬ e.ref.HiddenBy ins outs ∧ m.evStep e s s' := by
  cases e with
  | inp p v =>
    by_cases h : p ∈ ins
    · rw [evStep_inp_of_getIO (getIO_hide_in_in h)]; simp [Ev.ref, PortRef.HiddenBy, h]
    · rw [evStep_inp_of_getIO (getIO_hide_in_notin h)]; simp [Ev.ref, PortRef.HiddenBy, h, evStep]
  | out p v =>
    by_cases h : p ∈ outs
    · rw [evStep_out_of_getIO (getIO_hide_out_in h)]; simp [Ev.ref, PortRef.HiddenBy, h]
    · rw [evStep_out_of_getIO (getIO_hide_out_notin h)]; simp [Ev.ref, PortRef.HiddenBy, h, evStep]

theorem evFires_hide {m : Module Ident S} {ins outs} {b : List (Ev Ident)} {s s'} :
    (m.hide ins outs).evFires b s s' ↔ (∀ e ∈ b, ¬ e.ref.HiddenBy ins outs) ∧ m.evFires b s s' := by
  induction b generalizing s with
  | nil => simp
  | cons e es ih => simp only [evFires_cons, evStep_hide, ih, List.mem_cons, forall_eq_or_imp]; grind

instance MatchInterface_addActions {imod : Module Ident I} {smod : Module Ident S}
    [MatchInterface imod smod] {as : List (Action Ident)} :
    MatchInterface (imod.addActions as) (smod.addActions as) :=
  inferInstanceAs (MatchInterface ((imod.addRules _).hide _ _) ((smod.addRules _).hide _ _))

instance MatchInterface_addAction {imod : Module Ident I} {smod : Module Ident S}
    [MatchInterface imod smod] {a : Action Ident} :
    MatchInterface (imod.addAction a) (smod.addAction a) :=
  inferInstanceAs (MatchInterface (imod.addActions [a]) (smod.addActions [a]))

end Module

end Graphiti
