/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Action

@[expose] public section

/-!
# Refinement relative to an interface conflict matrix

A conflict matrix `cm : CM Ident` is part of an interface: `cm x y` says that
ports `x` and `y` may fire in one atomic batch, `x` before `y` (CF = both
orders, SB = one order, C = neither).

`imod ⊑[cm] smod` is a weak simulation of batches: every internal step of the
implementation is matched by internal steps of the spec, and every batch the
matrix allows, fired atomically by the implementation, is fired atomically by
the spec, with internal steps of the spec before and after it.  A single event
is a batch the matrix always allows, so the spec may take internal steps on
both sides of every input and every output: no order between ports and
internal steps is built in.

Graphiti's `⊑` is asymmetric: the spec takes internal steps only after an
input and only before an output, the shape of a graph edge "output, then
input".  A design port may mix inputs and outputs in any allowed order, which
that shape cannot follow (notes/methods.md §7), hence the weak base.

This file holds the definitions and the link with `⊑`:
- `refines_cm_edge`: `⊑` gives `⊑[edge]`, the matrix "an output, then an
  input", hence `⊑[⊥]` (`refines_cm_bot`); the converse fails
  (`Litmus.lazy_not_refines`);
- `refines_cm.mono`: a stricter matrix is easier to satisfy;
- `refines_cm_φ.run`: internal runs of the implementation are simulated.

See `Bridge.lean` for how to prove `⊑[cm]`, and `Congruence.lean` for how it
composes.
-/

open Batteries (AssocList)

namespace Graphiti

/-- `cm x y`: ports `x` and `y` may fire in one atomic batch, `x` before `y`. -/
abbrev CM (Ident : Type _) := PortRef Ident → PortRef Ident → Prop

namespace CM

variable {Ident : Type _}

/-- A batch is admissible when every ordered pair in it is allowed. -/
def Admissible (cm : CM Ident) (b : List (Ev Ident)) : Prop :=
  b.Pairwise (fun x y => cm x.ref y.ref)

/-- The all-conflict matrix: only batches of at most one event. -/
def bot : CM Ident := fun _ _ => False

/-- Reads before writes, at most one write: an output may be followed by
anything, an input by nothing.  This is the matrix of a Bluespec register
(`_read CF _read`, `_read SB _write`, `_write C _write`) and of a FIFO whose
`deq` comes before `enq`. -/
def readsBeforeWrite : CM Ident
  | .out _, _ => True
  | .inp _, _ => False

/-- Outputs before inputs: everything is allowed except an input followed by an
output.  This is the matrix of a pipeline FIFO used without bypass
(`deq SB enq`, several `deq`s or `enq`s per batch). -/
def outputsFirst : CM Ident
  | .inp _, .out _ => False
  | _, _ => True

/-- The matrix of one graph edge: an output may be followed by an input, and
nothing else may be batched. -/
def edge : CM Ident
  | .out _, .inp _ => True
  | _, _ => False

@[simp] theorem edge_inp {p : InternalPort Ident} {y} : ¬ (edge : CM Ident) (.inp p) y := id

@[simp] theorem edge_out_out {p q : InternalPort Ident} : ¬ (edge : CM Ident) (.out p) (.out q) := id

/-- The free matrix: every batch is allowed. -/
def top : CM Ident := fun _ _ => True

/-- If the matrix never lets an input precede an output, every admissible batch
is "outputs, then inputs". -/
theorem Admissible.split {cm : CM Ident} (hno : ∀ p q, ¬ cm (.inp p) (.out q)) :
    ∀ b : List (Ev Ident), cm.Admissible b →
      ∃ os is, b = os ++ is ∧ (∀ e ∈ os, e.IsOut) ∧ (∀ e ∈ is, e.IsInp) := by
  intro b
  induction b with
  | nil => exact fun _ => ⟨[], [], rfl, by simp, by simp⟩
  | cons e es ih =>
    intro hadm
    rw [Admissible, List.pairwise_cons] at hadm
    cases e with
    | out p v =>
      obtain ⟨os, is, rfl, hos, his⟩ := ih hadm.2
      refine ⟨.out p v :: os, is, rfl, ?_, his⟩
      simp_all [Ev.IsOut]
    | inp p v =>
      refine ⟨[], .inp p v :: es, rfl, by simp, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp [Ev.IsInp]
      · cases x with
        | inp => simp [Ev.IsInp]
        | out q w => simpa [Ev.ref] using hno p q (hadm.1 _ hx)

/-- The matrix of a product: each side keeps its own matrix, and ports of
different sides may fire together in either order (they touch disjoint state). -/
def sum (own : PortRef Ident → Bool) (cm₁ cm₂ : CM Ident) : CM Ident :=
  fun x y => if own x then (if own y then cm₁ x y else True) else (if own y then True else cm₂ x y)

theorem Admissible.sum_left {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident} {b : List (Ev Ident)}
    (h : (sum own cm₁ cm₂).Admissible b) : cm₁.Admissible (b.filter (own ·.ref)) := by
  simp only [Admissible, List.pairwise_filter]
  exact h.imp fun hxy hx hy => by simpa [sum, hx, hy] using hxy

theorem Admissible.sum_right {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident} {b : List (Ev Ident)}
    (h : (sum own cm₁ cm₂).Admissible b) : cm₂.Admissible (b.filter (!own ·.ref)) := by
  simp only [Admissible, List.pairwise_filter]
  exact h.imp fun hxy hx hy => by simp_all [sum]

end CM

namespace Module

section RefinementCM

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}
variable (imod : Module Ident I) (smod : Module Ident S)
variable [mm : MatchInterface imod smod]

/-- Weak simulation of batches: every internal step of the implementation is
matched by internal steps of the spec, and every admissible batch the
implementation fires atomically, the spec fires atomically too, with internal
steps around it. -/
structure comp_refines_cm (cm : CM Ident) (φ : I → S → Prop) (init_i : I) (init_s : S) : Prop where
  internals : ∀ rule mid_i, rule ∈ imod.internals → rule init_i mid_i →
    ∃ mid_s, existSR smod.internals init_s mid_s ∧ φ mid_i mid_s
  batch : ∀ b mid_i, cm.Admissible b → imod.evFires b init_i mid_i →
    ∃ s₁ s₂ mid_s, existSR smod.internals init_s s₁ ∧ smod.evFires b s₁ s₂
      ∧ existSR smod.internals s₂ mid_s ∧ φ mid_i mid_s

def refines_cm_φ (cm : CM Ident) (φ : I → S → Prop) :=
  ∀ init_i init_s, φ init_i init_s → comp_refines_cm imod smod cm φ init_i init_s

end RefinementCM

/-- Refinement relative to an interface conflict matrix. -/
def refines_cm {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    (cm : CM Ident) (imod : Module Ident I) (smod : Module Ident S) :=
  ∃ (_ : MatchInterface imod smod) (φ : I → S → Prop),
    refines_cm_φ imod smod cm φ ∧ refines_initial imod smod φ

notation:40 x " ⊑[" cm "] " y:40 => refines_cm cm x y

section Basic

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}
variable {imod : Module Ident I} {smod : Module Ident S}

/-- A stricter matrix is easier to satisfy. -/
theorem refines_cm.mono {cm cm' : CM Ident} (hle : ∀ x y, cm' x y → cm x y) :
    imod ⊑[cm] smod → imod ⊑[cm'] smod := by
  rintro ⟨mm, φ, h, hinit⟩
  refine ⟨mm, φ, fun i s hφ => ⟨(h i s hφ).internals, fun b mid hadm hf => ?_⟩, hinit⟩
  exact (h i s hφ).batch b mid (List.Pairwise.imp (hle _ _) hadm) hf

variable [mm : MatchInterface imod smod] {φ : I → S → Prop}

/-- Internal runs of the implementation are matched by internal runs of the
spec. -/
theorem refines_cm_φ.run {cm : CM Ident} (h : refines_cm_φ imod smod cm φ) {i i' s}
    (hφ : φ i s) (hex : existSR imod.internals i i') :
    ∃ s', existSR smod.internals s s' ∧ φ i' s' := by
  induction hex generalizing s with
  | done => exact ⟨s, .done _, hφ⟩
  | step i m i' r hr hrule _ ih =>
    obtain ⟨s₁, hex₁, hφ₁⟩ := (h i s hφ).internals r m hr hrule
    obtain ⟨s', hex', hφ'⟩ := ih hφ₁
    exact ⟨s', existSR_transitive _ _ _ _ hex₁ hex', hφ'⟩

/-- One event is a batch: the spec fires it with internal steps around. -/
theorem refines_cm_φ.step {cm : CM Ident} (h : refines_cm_φ imod smod cm φ) {e : Ev Ident} {i i' s}
    (hφ : φ i s) (he : imod.evStep e i i') :
    ∃ s₁ s₂ s', existSR smod.internals s s₁ ∧ smod.evStep e s₁ s₂ ∧
      existSR smod.internals s₂ s' ∧ φ i' s' := by
  obtain ⟨s₁, s₂, s', hex₁, ⟨_, hs, rfl⟩, hex₂, hφ'⟩ :=
    (h i s hφ).batch [e] i' (by simp [CM.Admissible]) ⟨i', he, rfl⟩
  exact ⟨s₁, _, s', hex₁, hs, hex₂, hφ'⟩

theorem sim_inp (href : imod ⊑_{φ} smod) {i s i' p v} (hφ : φ i s)
    (he : imod.evStep (.inp p v) i i') :
    ∃ a m, smod.evStep (.inp p v) s a ∧ existSR smod.internals a m ∧ φ i' m := by
  obtain ⟨hT, hr⟩ := he
  obtain ⟨a, m, hs, hex, hφ'⟩ := (href i s hφ).inputs p _ _ hr
  refine ⟨a, m, ⟨(mm.input_types p).symm.trans hT, ?_⟩, hex, hφ'⟩
  simpa [cast_cast] using hs

theorem sim_out (href : imod ⊑_{φ} smod) {i s i' p v} (hφ : φ i s)
    (he : imod.evStep (.out p v) i i') :
    ∃ a m, existSR smod.internals s a ∧ smod.evStep (.out p v) a m ∧ φ i' m := by
  obtain ⟨hT, hr⟩ := he
  obtain ⟨a, m, hex, hs, hφ'⟩ := (href i s hφ).outputs p _ _ hr
  refine ⟨a, m, hex, ⟨(mm.output_types p).symm.trans hT, ?_⟩, hφ'⟩
  simpa [cast_cast] using hs

/-- Event-based proof of ordinary refinement: simulate each input event, each
output event and each internal rule.  Avoids the casts of `comp_refines`. -/
theorem refines_φ_of_evStep
    (hinp : ∀ p v i s i', φ i s → imod.evStep (.inp p v) i i' →
      ∃ a m, smod.evStep (.inp p v) s a ∧ existSR smod.internals a m ∧ φ i' m)
    (hout : ∀ p v i s i', φ i s → imod.evStep (.out p v) i i' →
      ∃ a m, existSR smod.internals s a ∧ smod.evStep (.out p v) a m ∧ φ i' m)
    (hint : ∀ r ∈ imod.internals, ∀ i s i', φ i s → r i i' →
      ∃ m, existSR smod.internals s m ∧ φ i' m) :
    imod ⊑_{φ} smod := by
  intro i s hφ
  refine ⟨fun p mid v hr => ?_, fun p mid v hr => ?_, fun r mid hr h => hint r hr i s mid hφ h⟩
  · obtain ⟨a, m, ⟨_, hs⟩, hex, hφ'⟩ := hinp p ⟨_, v⟩ i s mid hφ ⟨rfl, hr⟩
    exact ⟨a, m, hs, hex, hφ'⟩
  · obtain ⟨a, m, hex, ⟨_, hs⟩, hφ'⟩ := hout p ⟨_, v⟩ i s mid hφ ⟨rfl, hr⟩
    exact ⟨a, m, hex, hs, hφ'⟩

end Basic

/-- **Graphiti's `⊑` is refinement at the matrix of one edge** (this direction
only; `Litmus.lazy_not_refines` refutes the converse).  The spec prepares
before the output and tidies up after the input, so nothing comes between the
two: the asymmetry of `⊑` is the order "output, then input", built in. -/
theorem refines_cm_edge {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    {imod : Module Ident I} {smod : Module Ident S} (h : imod ⊑ smod) :
    imod ⊑[CM.edge] smod := by
  obtain ⟨mm, φ, h, hinit⟩ := h
  refine ⟨mm, φ, fun i s hφ => ⟨(h i s hφ).internals, fun b mid hadm hf => ?_⟩, hinit⟩
  match b, hadm, hf with
  | [], _, hf =>
    simp only [evFires_nil] at hf
    subst hf
    exact ⟨s, s, s, .done _, rfl, .done _, hφ⟩
  | [.inp p v], _, ⟨_, he, rfl⟩ =>
    obtain ⟨a, m, hs, hex, hφ'⟩ := sim_inp h hφ he
    exact ⟨s, a, m, .done _, ⟨a, hs, rfl⟩, hex, hφ'⟩
  | [.out p v], _, ⟨_, he, rfl⟩ =>
    obtain ⟨a, m, hex, hs, hφ'⟩ := sim_out h hφ he
    exact ⟨a, m, m, hex, ⟨m, hs, rfl⟩, .done _, hφ'⟩
  | [.out p v, .inp q w], _, ⟨_, he, _, he', rfl⟩ =>
    obtain ⟨a, m, hex, hs, hφ₁⟩ := sim_out h hφ he
    obtain ⟨a', m', hs', hex', hφ₂⟩ := sim_inp h hφ₁ he'
    exact ⟨a, a', m', hex, ⟨m, hs, a', hs', rfl⟩, hex', hφ₂⟩
  | .inp _ _ :: _ :: _, hadm, _ =>
    simp [CM.Admissible, List.pairwise_cons, Ev.ref] at hadm
    grind
  | .out _ _ :: .out _ _ :: _, hadm, _ => simp [CM.Admissible, List.pairwise_cons, Ev.ref] at hadm
  | .out _ _ :: .inp _ _ :: _ :: _, hadm, _ =>
    simp [CM.Admissible, List.pairwise_cons, Ev.ref] at hadm
    grind

/-- In particular, `⊑` gives refinement relative to the all-conflict matrix. -/
theorem refines_cm_bot {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    {imod : Module Ident I} {smod : Module Ident S} (h : imod ⊑ smod) : imod ⊑[CM.bot] smod :=
  (refines_cm_edge h).mono (fun _ _ => False.elim)

end Module

end Graphiti

#print axioms Graphiti.Module.refines_cm_bot
#print axioms Graphiti.Module.refines_cm_edge
