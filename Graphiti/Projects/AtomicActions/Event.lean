/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Core.Graph.ModuleLemmas

@[expose] public section

/-!
# Port events and movers

A uniform view of the input and output firings of a `Module`:

- `PortRef`: a port together with its direction.  Inputs and outputs live in
  separate maps of a `Module`, so the same `InternalPort` may name both.
- `Ev`: a port firing with a value.  Values are packed as `Σ T, T` (as in
  `RTLIL.Stream.portIn`), so one event makes sense on an implementation and on a
  spec without any `MatchInterface` cast.
- `Module.evStep` / `Module.evFires`: the state relation of one event, and of a list
  of events fired back to back with nothing in between.
- `Module.Moves`: "r₁ then r₂ can be redone as r₂ then r₁".  Every entry of a
  conflict or mover matrix is an instance of this one relation.
-/

open Batteries (AssocList)

namespace Graphiti

/-- A port with its direction. -/
inductive PortRef (Ident : Type _) where
  | inp (p : InternalPort Ident)
  | out (p : InternalPort Ident)
deriving DecidableEq, Repr

/-- A port firing with a value. -/
inductive Ev (Ident : Type _) where
  | inp (p : InternalPort Ident) (v : Σ T : Type, T)
  | out (p : InternalPort Ident) (v : Σ T : Type, T)

namespace Ev

variable {Ident : Type _}

def ref : Ev Ident → PortRef Ident
  | .inp p _ => .inp p
  | .out p _ => .out p

def IsInp : Ev Ident → Prop
  | .inp _ _ => True
  | .out _ _ => False

def IsOut : Ev Ident → Prop
  | .inp _ _ => False
  | .out _ _ => True

end Ev

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _}

/-- The state relation of firing one event. -/
def evStep (m : Module Ident S) : Ev Ident → RelInt S
  | .inp p v => fun s s' => ∃ h : (m.inputs.getIO p).1 = v.1, (m.inputs.getIO p).2 s (h.mpr v.2) s'
  | .out p v => fun s s' => ∃ h : (m.outputs.getIO p).1 = v.1, (m.outputs.getIO p).2 s (h.mpr v.2) s'

/-- Firing a list of events one after the other, with nothing in between. -/
def evFires (m : Module Ident S) : List (Ev Ident) → RelInt S
  | [] => fun s s' => s = s'
  | e :: es => fun s s'' => ∃ s', m.evStep e s s' ∧ m.evFires es s' s''

@[simp] theorem evFires_nil {m : Module Ident S} {s s'} : m.evFires [] s s' ↔ s = s' := Iff.rfl

@[simp] theorem evFires_cons {m : Module Ident S} {e es s s''} :
    m.evFires (e :: es) s s'' ↔ ∃ s', m.evStep e s s' ∧ m.evFires es s' s'' := Iff.rfl

theorem evFires_append {m : Module Ident S} {l₁ l₂ : List (Ev Ident)} {s s''} :
    m.evFires (l₁ ++ l₂) s s'' ↔ ∃ s', m.evFires l₁ s s' ∧ m.evFires l₂ s' s'' := by
  induction l₁ generalizing s with
  | nil => simp
  | cons e es ih => simp only [List.cons_append, evFires_cons, ih]; grind

/-- Two modules whose ports behave the same fire the same batches. -/
theorem evFires_eq_of_evStep {m₁ m₂ : Module Ident S} (h : m₁.evStep = m₂.evStep) :
    m₁.evFires = m₂.evFires := by
  funext l
  induction l with
  | nil => rfl
  | cons e es ih => funext s s'; simp [h, ih]

/-- The step of an input event only depends on the rule found at its port. -/
theorem evStep_inp_of_getIO {m : Module Ident S} {p v x} (h : m.inputs.getIO p = x) {s s'} :
    m.evStep (.inp p v) s s' ↔ ∃ hT : x.1 = v.1, x.2 s (hT.mpr v.2) s' := by
  subst h; rfl

/-- The step of an output event only depends on the rule found at its port. -/
theorem evStep_out_of_getIO {m : Module Ident S} {p v x} (h : m.outputs.getIO p = x) {s s'} :
    m.evStep (.out p v) s s' ↔ ∃ hT : x.1 = v.1, x.2 s (hT.mpr v.2) s' := by
  subst h; rfl

/-- Cast-free view of an input event: the port's rule fires on a value of the port's type. -/
theorem evStep_inp_of_find {m : Module Ident S} {p T} {r : S → T → S → Prop}
    (h : m.inputs.find? p = some ⟨T, r⟩) {v s s'} :
    m.evStep (.inp p v) s s' ↔ ∃ x : T, v = ⟨T, x⟩ ∧ r s x s' := by
  obtain ⟨T', x'⟩ := v
  rw [evStep_inp_of_getIO (x := ⟨T, r⟩) (by simp [PortMap.getIO, h, -AssocList.find?_eq])]
  constructor
  · rintro ⟨hT, hr⟩
    change T = T' at hT
    subst hT
    simp_all
  · rintro ⟨x, hv, hr⟩
    cases hv
    simp_all

/-- Cast-free view of an output event. -/
theorem evStep_out_of_find {m : Module Ident S} {p T} {r : S → T → S → Prop}
    (h : m.outputs.find? p = some ⟨T, r⟩) {v s s'} :
    m.evStep (.out p v) s s' ↔ ∃ x : T, v = ⟨T, x⟩ ∧ r s x s' := by
  obtain ⟨T', x'⟩ := v
  rw [evStep_out_of_getIO (x := ⟨T, r⟩) (by simp [PortMap.getIO, h, -AssocList.find?_eq])]
  constructor
  · rintro ⟨hT, hr⟩
    change T = T' at hT
    subst hT
    simp_all
  · rintro ⟨x, hv, hr⟩
    cases hv
    simp_all

/-- A port the module does not have never fires. -/
theorem evStep_inp_of_find_none {m : Module Ident S} {p} (h : m.inputs.find? p = none) {v s s'} :
    ¬ m.evStep (.inp p v) s s' := by
  rw [evStep_inp_of_getIO (x := ⟨PUnit, fun _ _ _ => False⟩) (by simp [PortMap.getIO, h, -AssocList.find?_eq])]
  simp

theorem evStep_out_of_find_none {m : Module Ident S} {p} (h : m.outputs.find? p = none) {v s s'} :
    ¬ m.evStep (.out p v) s s' := by
  rw [evStep_out_of_getIO (x := ⟨PUnit, fun _ _ _ => False⟩) (by simp [PortMap.getIO, h, -AssocList.find?_eq])]
  simp

/-! ## Movers -/

/-- `r₁` moves right past `r₂`: "r₁ then r₂" can be redone as "r₂ then r₁". -/
def Moves (r₁ r₂ : RelInt S) : Prop :=
  ∀ s s₁ s₂, r₁ s s₁ → r₂ s₁ s₂ → ∃ s₁', r₂ s s₁' ∧ r₁ s₁' s₂

/-- From a state where no rule can fire, internal steps go nowhere. -/
theorem existSR_stuck {rules : List (RelInt S)} {P : S → Prop}
    (h : ∀ r ∈ rules, ∀ s s', P s → ¬ r s s') {s s'} (hs : P s) (hex : existSR rules s s') : s = s' := by
  cases hex with
  | done => rfl
  | step _ mid _ r hr hstep _ => exact (h r hr _ _ hs hstep).elim

/-- If every rule moves right past `r`, so does any sequence of those rules. -/
theorem existSR_moves {rules : List (RelInt S)} {r : RelInt S}
    (h : ∀ τ ∈ rules, Moves τ r) :
    ∀ s s₁ s₂, existSR rules s s₁ → r s₁ s₂ → ∃ s₁', r s s₁' ∧ existSR rules s₁' s₂ := by
  intro s s₁ s₂ hex hr
  induction hex generalizing s₂ with
  | done => grind [existSR.done]
  | step init mid fin τ hmem hτ _ ih =>
    obtain ⟨m', hr', hex'⟩ := ih s₂ hr
    obtain ⟨m'', hr'', hτ'⟩ := h τ hmem _ _ _ hτ hr'
    grind [existSR.step]

/-- If `r` moves right past every rule, it moves past any sequence of them. -/
theorem moves_existSR {rules : List (RelInt S)} {r : RelInt S}
    (h : ∀ τ ∈ rules, Moves r τ) :
    ∀ s s₁ s₂, r s s₁ → existSR rules s₁ s₂ → ∃ s₁', existSR rules s s₁' ∧ r s₁' s₂ := by
  intro s s₁ s₂ hr hex
  induction hex generalizing s with
  | done => grind [existSR.done]
  | step init mid fin τ hmem hτ _ ih =>
    obtain ⟨m', hτ', hr'⟩ := h τ hmem _ _ _ hr hτ
    obtain ⟨m'', hex', hr''⟩ := ih _ hr'
    grind [existSR.step]

/-- Internal steps move right past a whole batch if they move past each event. -/
theorem existSR_moves_evFires {m : Module Ident S} {l : List (Ev Ident)}
    (h : ∀ e ∈ l, ∀ τ ∈ m.internals, Moves τ (m.evStep e)) :
    ∀ s s₁ s₂, existSR m.internals s s₁ → m.evFires l s₁ s₂ →
      ∃ s₁', m.evFires l s s₁' ∧ existSR m.internals s₁' s₂ := by
  induction l with
  | nil => simp +contextual
  | cons e es ih =>
    intro s s₁ s₂ hex ⟨t, he, hf⟩
    obtain ⟨t', he', hex'⟩ := existSR_moves (h e (by simp)) _ _ _ hex he
    obtain ⟨u, hf', hex''⟩ := ih (fun e' he' => h e' (by simp [he'])) _ _ _ hex' hf
    grind [evFires_cons]

end Module

end Graphiti
