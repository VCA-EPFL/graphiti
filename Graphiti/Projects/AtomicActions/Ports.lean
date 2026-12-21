/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Design

@[expose] public section

/-!
# Design ports, methods, and the derived matrix

`notes/methods.md` explains the choices.  A design's interface is a set of
ports and a matrix, like any module's.

- **Design ports** (`DPort`).  A port of a design is an action over its body,
  with at most one *open end*: a port of the body that carries the port's
  value.  Without an open end it is a `Unit` input.  `Module.withPorts` builds
  the design: declared ports, plus rules.  A port with an empty action and an
  open end is a port of the body, renamed (`evStep_withPorts_leftover_inp`).
- **The derived matrix** (`CM.derived`).  Port `P` may come before port `Q`
  when every call of `P` may come before every call of `Q`.
- **Methods** (`Methods`).  A grouping of ports that callers fire together.
  A rule whose calls split a method is void (`fireM_void`).  Refinement is
  unchanged.

Main results:
- `evStep_withPorts`: a step of a design port is its bag of calls, fired on the
  body in some allowed order;
- `sim_batch_withPorts`: every batch of design ports allowed by the derived
  matrix carries over from an implementation of the body to its spec;
- `refines_cm_withPorts_of_no_internals`: substitution, when the body's spec
  has no internal rules;
- `Commutes.withPorts`: commutation lifts from the body to the design, under
  the derived matrix.

Substitution needs a spec without internal rules because Graphiti's ordinary
refinement is asymmetric: an input step of the spec must come first (internal
steps only after it), and an output step last (internal steps only before).
A design port's bag can mix inputs and outputs, and then the spec may need
internal steps on both sides.  The batch clause allows that; the single-step
clauses do not.
-/

open Batteries (AssocList)

namespace Graphiti

variable {Ident : Type _} {S : Type _}

/-! ## Methods -/

/-- A grouping of a module's ports into methods: the ports of the method a
port belongs to. -/
abbrev Methods (Ident : Type _) := PortRef Ident → List (PortRef Ident)

/-- Every port is a method on its own. -/
def Methods.single : Methods Ident := fun p => [p]

/-- A list of calls is complete when it calls whole methods. -/
def Methods.Complete (meth : Methods Ident) (cs : List (PortRef Ident)) : Prop :=
  ∀ p ∈ cs, ∀ q ∈ meth p, q ∈ cs

@[simp] theorem Methods.complete_single {cs : List (PortRef Ident)} :
    (Methods.single : Methods Ident).Complete cs := by
  simp [Methods.Complete, Methods.single]

/-! ## Design ports -/

/-- A design port: an action over the body, and the open end that carries the
port's value (`none`: a `Unit` port). -/
structure DPort (Ident : Type _) where
  action : Action Ident
  arg : Option (InternalPort Ident) := none

namespace DPort

/-- The calls a design port makes; `ref` gives its open end a direction. -/
def calls (d : DPort Ident) (ref : InternalPort Ident → PortRef Ident) : List (PortRef Ident) :=
  d.arg.toList.map ref ++ d.action.ports

/-- The bag of calls the port fires with value `v`; `mk` builds the open end's
call. -/
def Bag (d : DPort Ident) (mk : InternalPort Ident → (Σ T : Type, T) → Ev Ident)
    (v : Σ T : Type, T) (E : List (Ev Ident)) : Prop :=
  ∃ vs : List (Σ T : Type, T), vs.length = d.action.length ∧
    match d.arg with
    | some q => E = mk q v :: d.action.events vs
    | none => v = ⟨Unit, ()⟩ ∧ E = d.action.events vs

variable [DecidableEq Ident] in
/-- The rule of an input design port. -/
def relIn (cm : CM Ident) (B : Module Ident S) (d : DPort Ident) : RelIO S :=
  match d.arg with
  | some q => ⟨(B.inputs.getIO q).1, fun s x s' => ∃ vs : List (Σ T : Type, T),
      vs.length = d.action.length ∧ B.fireEv cm (.inp q ⟨_, x⟩ :: d.action.events vs) s s'⟩
  | none => ⟨Unit, fun s _ s' => B.fire cm d.action s s'⟩

variable [DecidableEq Ident] in
/-- The rule of an output design port. -/
def relOut (cm : CM Ident) (B : Module Ident S) (d : DPort Ident) : RelIO S :=
  match d.arg with
  | some q => ⟨(B.outputs.getIO q).1, fun s x s' => ∃ vs : List (Σ T : Type, T),
      vs.length = d.action.length ∧ B.fireEv cm (.out q ⟨_, x⟩ :: d.action.events vs) s s'⟩
  | none => ⟨Unit, fun s _ s' => B.fire cm d.action s s'⟩

theorem Bag_ref {d : DPort Ident} {mk ref} (hmk : ∀ q v, (mk q v).ref = ref q) {v E}
    (h : d.Bag mk v E) : E.map Ev.ref = d.calls ref := by
  obtain ⟨a, arg⟩ := d
  obtain ⟨vs, hl, h⟩ := h
  cases arg <;> simp_all [calls, Action.events_ref _ hl]

end DPort

variable [DecidableEq Ident]

/-- `List.lookup` on a cons, as an `if` (for concrete port lists). -/
theorem lookup_cons_ite {α β : Type _} [DecidableEq α] {a k : α} {b : β} {l : List (α × β)} :
    List.lookup a ((k, b) :: l) = if a = k then some b else List.lookup a l := by
  by_cases h : a = k
  · simp [h]
  · have hb : (a == k) = false := by simp [h]
    simp [List.lookup, h, hb]

/-- A port map from a list of named design ports. -/
def portMap {α : Type _} (f : DPort Ident → α) :
    List (InternalPort Ident × DPort Ident) → PortMap Ident α
  | [] => .nil
  | (k, d) :: l => .cons k (f d) (portMap f l)

theorem find?_portMap {α : Type _} {f : DPort Ident → α} {l : List (InternalPort Ident × DPort Ident)}
    {p : InternalPort Ident} : (portMap f l).find? p = (l.lookup p).map f := by
  induction l with
  | nil => rfl
  | cons kd l ih =>
    obtain ⟨k, d⟩ := kd
    by_cases h : k = p
    · subst h
      simp [portMap, List.lookup]
    · have hb : (p == k) = false := by simp [Ne.symm h]
      rw [portMap, AssocList.find?_cons_neq h, ih]
      simp [List.lookup, hb]

/-- The port names and their design ports. -/
abbrev Ports (Ident : Type _) := List (InternalPort Ident × DPort Ident)

/-- The calls behind a port of the design. -/
def portCalls (ins outs : Ports Ident) : PortRef Ident → List (PortRef Ident)
  | .inp P => ((ins.lookup P).map (·.calls .inp)).getD []
  | .out P => ((outs.lookup P).map (·.calls .out)).getD []

/-- **The derived matrix.**  `P` may come before `Q` when every call of `P` may
come before every call of `Q`. -/
def CM.derived (cm : CM Ident) (ins outs : Ports Ident) : CM Ident :=
  fun x y => ∀ c ∈ portCalls ins outs x, ∀ d ∈ portCalls ins outs y, cm c d

/-- The bags a call of the design expands to. -/
def Expands (ins outs : Ports Ident) : Ev Ident → List (Ev Ident) → Prop
  | .inp P v, E => ∃ d, ins.lookup P = some d ∧ d.Bag .inp v E
  | .out P v, E => ∃ d, outs.lookup P = some d ∧ d.Bag .out v E

theorem Expands_ref {ins outs : Ports Ident} {e E} (h : Expands ins outs e E) :
    E.map Ev.ref = portCalls ins outs e.ref := by
  cases e with
  | inp P v =>
    obtain ⟨d, hl, hb⟩ := h
    simp [portCalls, Ev.ref, hl, DPort.Bag_ref (mk := Ev.inp) (ref := PortRef.inp) (fun _ _ => rfl) hb]
  | out P v =>
    obtain ⟨d, hl, hb⟩ := h
    simp [portCalls, Ev.ref, hl, DPort.Bag_ref (mk := Ev.out) (ref := PortRef.out) (fun _ _ => rfl) hb]

/-- Under the derived matrix, the calls behind two ports may come in that
order. -/
theorem cross_of_derived {cm : CM Ident} {ins outs : Ports Ident} {e f : Ev Ident}
    {E F o o' : List (Ev Ident)}
    (hE : Expands ins outs e E) (hp : o.Perm E) (hF : Expands ins outs f F) (hp' : o'.Perm F)
    (hd : CM.derived cm ins outs e.ref f.ref) : ∀ x ∈ o, ∀ y ∈ o', cm x.ref y.ref := by
  intro x hx y hy
  apply hd
  · rw [← Expands_ref hE]
    simpa using ⟨x, hp.subset hx, rfl⟩
  · rw [← Expands_ref hF]
    simpa using ⟨y, hp'.subset hy, rfl⟩

namespace Module

/-! ## Firing with methods -/

/-- An action under methods `meth`: void if its calls split a method. -/
def fireM (cm : CM Ident) (meth : Methods Ident) (m : Module Ident S) (a : Action Ident) :
    RelInt S :=
  fun s s' => meth.Complete a.ports ∧ m.fire cm a s s'

/-- **An action that splits a method is void.** -/
theorem fireM_void {cm : CM Ident} {meth : Methods Ident} {m : Module Ident S} {a : Action Ident}
    (h : ¬ meth.Complete a.ports) {s s'} : ¬ m.fireM cm meth a s s' := by
  simp [fireM, h]

@[simp] theorem fireM_single {cm : CM Ident} {m : Module Ident S} {a : Action Ident} :
    m.fireM cm Methods.single a = m.fire cm a := by
  funext s s'
  simp [fireM]

/-! ## Designs with ports -/

/-- **A design**: body `B`, rules (actions under methods `meth`), and the
declared ports.  Only the declared ports are visible. -/
def withPorts (cm : CM Ident) (meth : Methods Ident) (B : Module Ident S)
    (rules : List (Action Ident)) (ins outs : Ports Ident) : Module Ident S where
  inputs := portMap (DPort.relIn cm B) ins
  outputs := portMap (DPort.relOut cm B) outs
  internals := rules.map (B.fireM cm meth) ++ B.internals
  init_state := B.init_state

variable {cm : CM Ident} {meth : Methods Ident} {B : Module Ident S} {rules : List (Action Ident)}
variable {ins outs : Ports Ident}

theorem withPorts_internals :
    (B.withPorts cm meth rules ins outs).internals = rules.map (B.fireM cm meth) ++ B.internals :=
  rfl

@[simp] theorem owns_withPorts_inp {p} :
    (B.withPorts cm meth rules ins outs).owns (.inp p) = (ins.lookup p).isSome := by
  simp [owns, withPorts, find?_portMap, -AssocList.find?_eq]

@[simp] theorem owns_withPorts_out {p} :
    (B.withPorts cm meth rules ins outs).owns (.out p) = (outs.lookup p).isSome := by
  simp [owns, withPorts, find?_portMap, -AssocList.find?_eq]

/-- **Conservative**: with every port a method of its own, the rules are
those of `withActions`. -/
theorem withPorts_internals_single :
    (B.withPorts cm Methods.single rules ins outs).internals = (B.withActions cm rules).internals := by
  simp [withPorts_internals, withActions_internals]

theorem fireEv_step_of_mem {m : Module Ident S} {E : List (Ev Ident)} {e s s'}
    (h : m.fireEv cm E s s') (he : e ∈ E) : ∃ t t', m.evStep e t t' := by
  obtain ⟨o, hp, -, hf⟩ := h
  have he' := hp.symm.subset he
  clear hp he
  induction o generalizing s with
  | nil => simp at he'
  | cons x o ih =>
    obtain ⟨t, hx, hf⟩ := hf
    rcases List.mem_cons.mp he' with rfl | h
    · exact ⟨_, _, hx⟩
    · exact ih hf h

/-- **A step of a design port** is its bag of calls, fired on the body in some
allowed order. -/
theorem evStep_withPorts {e : Ev Ident} {s s'} :
    (B.withPorts cm meth rules ins outs).evStep e s s' ↔
      ∃ E, Expands ins outs e E ∧ B.fireEv cm E s s' := by
  cases e with
  | inp P v =>
    cases hl : ins.lookup P with
    | none =>
      have h := evStep_inp_of_find_none (m := B.withPorts cm meth rules ins outs) (p := P) (v := v)
        (s := s) (s' := s') (by simp [withPorts, find?_portMap, hl, -AssocList.find?_eq])
      simp [Expands, hl, h]
    | some d =>
      rw [evStep_inp_of_find (T := (d.relIn cm B).1) (r := (d.relIn cm B).2)
        (by simp [withPorts, find?_portMap, hl, -AssocList.find?_eq])]
      obtain ⟨a, arg⟩ := d
      cases arg with
      | none =>
        simp [Expands, hl, DPort.Bag, DPort.relIn, fire]
        grind
      | some q =>
        simp only [Expands, hl, DPort.Bag, DPort.relIn, Option.some.injEq, exists_eq_left']
        constructor
        · rintro ⟨x, rfl, vs, hl, hf⟩
          exact ⟨_, ⟨vs, hl, rfl⟩, hf⟩
        · rintro ⟨_, ⟨vs, hl, rfl⟩, hf⟩
          obtain ⟨t, t', hT, -⟩ := fireEv_step_of_mem hf List.mem_cons_self
          obtain ⟨T', x⟩ := v
          change _ = T' at hT
          subst hT
          exact ⟨x, rfl, vs, hl, hf⟩
  | out P v =>
    cases hl : outs.lookup P with
    | none =>
      have h := evStep_out_of_find_none (m := B.withPorts cm meth rules ins outs) (p := P) (v := v)
        (s := s) (s' := s') (by simp [withPorts, find?_portMap, hl, -AssocList.find?_eq])
      simp [Expands, hl, h]
    | some d =>
      rw [evStep_out_of_find (T := (d.relOut cm B).1) (r := (d.relOut cm B).2)
        (by simp [withPorts, find?_portMap, hl, -AssocList.find?_eq])]
      obtain ⟨a, arg⟩ := d
      cases arg with
      | none =>
        simp [Expands, hl, DPort.Bag, DPort.relOut, fire]
        grind
      | some q =>
        simp only [Expands, hl, DPort.Bag, DPort.relOut, Option.some.injEq, exists_eq_left']
        constructor
        · rintro ⟨x, rfl, vs, hl, hf⟩
          exact ⟨_, ⟨vs, hl, rfl⟩, hf⟩
        · rintro ⟨_, ⟨vs, hl, rfl⟩, hf⟩
          obtain ⟨t, t', hT, -⟩ := fireEv_step_of_mem hf List.mem_cons_self
          obtain ⟨T', x⟩ := v
          change _ = T' at hT
          subst hT
          exact ⟨x, rfl, vs, hl, hf⟩

/-- A port that is not declared never fires. -/
theorem evStep_withPorts_inp_none {P : InternalPort Ident} (h : ins.lookup P = none) {v s s'} :
    ¬ (B.withPorts cm meth rules ins outs).evStep (.inp P v) s s' := by
  simp [evStep_withPorts, Expands, h]

theorem evStep_withPorts_out_none {P : InternalPort Ident} (h : outs.lookup P = none) {v s s'} :
    ¬ (B.withPorts cm meth rules ins outs).evStep (.out P v) s s' := by
  simp [evStep_withPorts, Expands, h]

/-- An input port with an open end fires its open end and its action. -/
theorem evStep_withPorts_inp {P q : InternalPort Ident} {a : Action Ident}
    (h : ins.lookup P = some ⟨a, some q⟩) {v s s'} :
    (B.withPorts cm meth rules ins outs).evStep (.inp P v) s s' ↔
      ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ B.fireEv cm (.inp q v :: a.events vs) s s' := by
  simp [evStep_withPorts, Expands, h, DPort.Bag]
  grind

theorem evStep_withPorts_out {P q : InternalPort Ident} {a : Action Ident}
    (h : outs.lookup P = some ⟨a, some q⟩) {v s s'} :
    (B.withPorts cm meth rules ins outs).evStep (.out P v) s s' ↔
      ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ B.fireEv cm (.out q v :: a.events vs) s s' := by
  simp [evStep_withPorts, Expands, h, DPort.Bag]
  grind

/-- A `Unit` port fires its action. -/
theorem evStep_withPorts_unit {P : InternalPort Ident} {a : Action Ident}
    (h : ins.lookup P = some ⟨a, none⟩) {v s s'} :
    (B.withPorts cm meth rules ins outs).evStep (.inp P v) s s' ↔
      v = ⟨Unit, ()⟩ ∧ B.fire cm a s s' := by
  simp [evStep_withPorts, Expands, h, DPort.Bag, fire]
  grind

/-- **Conservative**: a port with an empty action is the body's port it opens
on, renamed. -/
theorem evStep_withPorts_leftover_inp {P q : InternalPort Ident} (h : ins.lookup P = some ⟨[], some q⟩)
    {v s s'} : (B.withPorts cm meth rules ins outs).evStep (.inp P v) s s' ↔ B.evStep (.inp q v) s s' := by
  simp [evStep_withPorts, Expands, h, DPort.Bag, Action.events]

theorem evStep_withPorts_leftover_out {P q : InternalPort Ident} (h : outs.lookup P = some ⟨[], some q⟩)
    {v s s'} : (B.withPorts cm meth rules ins outs).evStep (.out P v) s s' ↔ B.evStep (.out q v) s s' := by
  simp [evStep_withPorts, Expands, h, DPort.Bag, Action.events]

/-! ## Batches of design ports -/

/-- `os` holds one allowed order of each bag behind the batch `b`. -/
def Chunks (cm : CM Ident) (ins outs : Ports Ident) (b : List (Ev Ident))
    (os : List (List (Ev Ident))) : Prop :=
  List.Forall₂ (fun e o => ∃ E, Expands ins outs e E ∧ o.Perm E ∧ cm.Admissible o) b os

theorem Forall₂_mem_right {α β} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {y} (hy : y ∈ l₂) : ∃ x ∈ l₁, R x y := by
  induction h with
  | nil => simp at hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hr'⟩ := ih hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hr'⟩

/-- A batch of design ports allowed by the derived matrix is one allowed batch
of the body: the bags behind it, one after the other. -/
theorem evFires_withPorts {b : List (Ev Ident)} {s s'}
    (hb : (CM.derived cm ins outs).Admissible b)
    (h : (B.withPorts cm meth rules ins outs).evFires b s s') :
    ∃ os, Chunks cm ins outs b os ∧ cm.Admissible os.flatten ∧ B.evFires os.flatten s s' := by
  induction b generalizing s with
  | nil =>
    simp only [evFires_nil] at h
    subst h
    exact ⟨[], .nil, by simp [CM.Admissible], rfl⟩
  | cons e b ih =>
    obtain ⟨s₁, he, hf⟩ := h
    rw [CM.Admissible, List.pairwise_cons] at hb
    obtain ⟨E, hE, o, hp, ho, hfo⟩ := evStep_withPorts.mp he
    obtain ⟨os, hc, hos, hfos⟩ := ih hb.2 hf
    refine ⟨o :: os, .cons ⟨E, hE, hp, ho⟩ hc, ?_, evFires_append.mpr ⟨s₁, hfo, hfos⟩⟩
    simp only [List.flatten_cons, CM.Admissible, List.pairwise_append]
    refine ⟨ho, hos, fun x hx y hy => ?_⟩
    obtain ⟨o', ho', hy'⟩ := List.mem_flatten.mp hy
    obtain ⟨f, hf', F, hF, hp', -⟩ := Forall₂_mem_right hc ho'
    exact cross_of_derived hE hp hF hp' (hb.1 f hf') x hx y hy'

/-- Conversely, any body that fires the chunks fires the batch of design
ports. -/
theorem withPorts_evFires_of_chunks {b : List (Ev Ident)} {os s s'}
    (hc : Chunks cm ins outs b os) (h : B.evFires os.flatten s s') :
    (B.withPorts cm meth rules ins outs).evFires b s s' := by
  induction hc generalizing s with
  | nil => simpa using h
  | cons hr _ ih =>
    obtain ⟨E, hE, hp, ho⟩ := hr
    obtain ⟨s₁, hfo, hfos⟩ := evFires_append.mp h
    exact ⟨s₁, evStep_withPorts.mpr ⟨E, hE, _, hp, ho, hfo⟩, ih hfos⟩

/-! ## Substitution -/

section Substitution

variable {I : Type _} {imod : Module Ident I} {smod : Module Ident S}

theorem DPort.relIn_fst [mm : MatchInterface imod smod] (d : DPort Ident) :
    (d.relIn cm imod).1 = (d.relIn cm smod).1 := by
  obtain ⟨a, arg⟩ := d
  cases arg <;> simp [DPort.relIn, mm.input_types]

theorem DPort.relOut_fst [mm : MatchInterface imod smod] (d : DPort Ident) :
    (d.relOut cm imod).1 = (d.relOut cm smod).1 := by
  obtain ⟨a, arg⟩ := d
  cases arg <;> simp [DPort.relOut, mm.output_types]

instance MatchInterface_withPorts [MatchInterface imod smod] :
    MatchInterface (imod.withPorts cm meth rules ins outs) (smod.withPorts cm meth rules ins outs) := by
  apply MatchInterface_simpler <;> intro p <;>
    simp [withPorts, AssocList.find?_mapVal, find?_portMap, Option.map_map, Function.comp_def,
      DPort.relIn_fst (imod := imod) (smod := smod), DPort.relOut_fst (imod := imod) (smod := smod),
      -AssocList.find?_eq]

/-- **Batches carry over.**  Every batch of design ports allowed by the derived
matrix that the implementation's design fires, the spec's design fires too,
with internal steps of the body only around it. -/
theorem sim_batch_withPorts [MatchInterface imod smod] {φ} (h : refines_cm_φ imod smod cm φ)
    {b : List (Ev Ident)} {i s i'} (hφ : φ i s) (hb : (CM.derived cm ins outs).Admissible b)
    (hf : (imod.withPorts cm meth rules ins outs).evFires b i i') :
    ∃ s₁ s₂ s', existSR smod.internals s s₁ ∧ (smod.withPorts cm meth rules ins outs).evFires b s₁ s₂ ∧
      existSR smod.internals s₂ s' ∧ φ i' s' := by
  obtain ⟨os, hc, ho, hfo⟩ := evFires_withPorts hb hf
  obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := (h i s hφ).batch _ _ ho hfo
  exact ⟨s₁, s₂, s', hex₁, withPorts_evFires_of_chunks hc hfs, hex₂, hφ'⟩

/-- Internal steps of the spec's body are internal steps of the spec's design. -/
theorem existSR_withPorts {s s'} (h : existSR smod.internals s s') :
    existSR (smod.withPorts cm meth rules ins outs).internals s s' :=
  existSR_append_right _ _ _ _ h

/-- **Substitution**, when the body's spec has no internal rules: implementing
the body relative to `cm` implements the design relative to the derived
matrix. -/
theorem refines_cm_withPorts_of_no_internals (hs : smod.internals = []) (h : imod ⊑[cm] smod) :
    imod.withPorts cm meth rules ins outs ⊑[CM.derived cm ins outs]
      smod.withPorts cm meth rules ins outs := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  have single : ∀ e i s i', φ i s → (imod.withPorts cm meth rules ins outs).evStep e i i' →
      ∃ s', (smod.withPorts cm meth rules ins outs).evStep e s s' ∧ φ i' s' := by
    intro e i s i' hφ he
    obtain ⟨s₁, s₂, s', hex₁, ⟨_, hs₂, rfl⟩, hex₂, hφ'⟩ :=
      sim_batch_withPorts href hφ (b := [e]) (by simp [CM.Admissible]) ⟨i', he, rfl⟩
    rw [hs] at hex₁ hex₂
    obtain rfl := existSR_norules _ _ hex₁
    obtain rfl := existSR_norules _ _ hex₂
    exact ⟨_, hs₂, hφ'⟩
  refine ⟨inferInstance, φ, fun i s hφ => ⟨refines_φ_of_evStep ?_ ?_ ?_ i s hφ, ?_⟩, hinit⟩
  · intro p v i s i' hφ he
    obtain ⟨s', hs', hφ'⟩ := single _ i s i' hφ he
    exact ⟨s', s', hs', .done _, hφ'⟩
  · intro p v i s i' hφ he
    obtain ⟨s', hs', hφ'⟩ := single _ i s i' hφ he
    exact ⟨s, s', .done _, hs', hφ'⟩
  · intro r hr i s i' hφ hri
    rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
      obtain ⟨hc, hfa⟩ := hri
      obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := sim_fire href hφ hfa
      rw [hs] at hex₁ hex₂
      obtain rfl := existSR_norules _ _ hex₁
      obtain rfl := existSR_norules _ _ hex₂
      exact ⟨s₂, .step _ _ _ _ (List.mem_append_left _ (List.mem_map_of_mem ha)) ⟨hc, hfs⟩ (.done _), hφ'⟩
    · obtain ⟨⟨-, -, hint⟩, -⟩ := href i s hφ
      obtain ⟨s', hex, hφ'⟩ := hint r i' hr hri
      exact ⟨s', existSR_withPorts hex, hφ'⟩
  · intro b i' hb hf
    obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := sim_batch_withPorts href hφ hb hf
    exact ⟨s₁, s₂, s', existSR_withPorts hex₁, hfs, existSR_withPorts hex₂, hφ'⟩

end Substitution

/-! ## Commutation lifts -/

theorem Commutes.withPorts_swap (hc : B.Commutes cm) {e f : Ev Ident}
    (hef : CM.derived cm ins outs e.ref f.ref) (hfe : CM.derived cm ins outs f.ref e.ref) {s s'}
    (h : (B.withPorts cm meth rules ins outs).evFires [e, f] s s') :
    (B.withPorts cm meth rules ins outs).evFires [f, e] s s' := by
  obtain ⟨s₁, he, s₂, hf, rfl⟩ := h
  obtain ⟨E, hE, o₁, hp₁, ho₁, hf₁⟩ := evStep_withPorts.mp he
  obtain ⟨F, hF, o₂, hp₂, ho₂, hf₂⟩ := evStep_withPorts.mp hf
  have h₁₂ : cm.Admissible (o₁ ++ o₂) := by
    simpa [CM.Admissible, List.pairwise_append] using
      ⟨ho₁, ho₂, cross_of_derived hE hp₁ hF hp₂ hef⟩
  have h₂₁ : cm.Admissible (o₂ ++ o₁) := by
    simpa [CM.Admissible, List.pairwise_append] using
      ⟨ho₂, ho₁, cross_of_derived hF hp₂ hE hp₁ hfe⟩
  have hf := evFires_append.mpr ⟨s₁, hf₁, hf₂⟩
  rw [hc.evFires_eq List.perm_append_comm h₁₂ h₂₁] at hf
  obtain ⟨t, hf₂', hf₁'⟩ := evFires_append.mp hf
  exact ⟨t, evStep_withPorts.mpr ⟨F, hF, o₂, hp₂, ho₂, hf₂'⟩,
    _, evStep_withPorts.mpr ⟨E, hE, o₁, hp₁, ho₁, hf₁'⟩, rfl⟩

/-- **Commutation lifts**: if the body's conflict-free calls commute, so do
the design's conflict-free ports, under the derived matrix. -/
theorem Commutes.withPorts (hc : B.Commutes cm) :
    (B.withPorts cm meth rules ins outs).Commutes (CM.derived cm ins outs) := by
  intro e f hef hfe
  funext s s'
  exact propext ⟨hc.withPorts_swap hef hfe, hc.withPorts_swap hfe hef⟩

end Module

end Graphiti

#print axioms Graphiti.Module.evStep_withPorts
#print axioms Graphiti.Module.sim_batch_withPorts
#print axioms Graphiti.Module.refines_cm_withPorts_of_no_internals
#print axioms Graphiti.Module.Commutes.withPorts
