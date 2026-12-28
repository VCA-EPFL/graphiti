/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Graph.ModuleLemmas

/-!
# Assertions about the tokens of a graph

`Q` describes the tokens that arrive at the inputs of a graph and `P` the tokens that leave its outputs.  If every node
turns tokens in `Q` into tokens in `P`, and `P` implies `Q` for every connection, then the whole graph only outputs tokens
in `P` (`safe_of_build`).  This property is preserved by refinement (`Safe.refines`).
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-- A value on a wire, together with its type. -/
abbrev Token.Data := Σ T : Type, T

abbrev Assertion := InternalPort String → Token.Data → Prop

variable {S S' : Type} {Q P : Assertion}

/-- `inv` is an invariant of the rules of `m`, as long as the inputs satisfy `Q`, and the outputs then satisfy `P`. -/
structure Contract (m : Module String S) (Q P : Assertion) (inv : S → Prop) : Prop where
  init : ∀ s, m.init_state s → inv s
  input : ∀ p ∈ m.inputs.toList, ∀ s v s', inv s → Q p.1 ⟨_, v⟩ → p.2.2 s v s' → inv s'
  output : ∀ p ∈ m.outputs.toList, ∀ s v s', inv s → p.2.2 s v s' → P p.1 ⟨_, v⟩ ∧ inv s'
  internal : ∀ r ∈ m.internals, ∀ s s', inv s → r s s' → inv s'

/-- As long as the inputs satisfy `Q`, the outputs satisfy `P`. -/
def Safe (m : Module String S) (Q P : Assertion) : Prop :=
  ∃ inv : S → Prop, (∀ s, m.init_state s → inv s) ∧
    (∀ p s v s', inv s → Q p ⟨_, v⟩ → (m.inputs.getIO p).2 s v s' → inv s') ∧
    (∀ p s v s', inv s → (m.outputs.getIO p).2 s v s' → P p ⟨_, v⟩ ∧ inv s') ∧
    ∀ r ∈ m.internals, ∀ s s', inv s → r s s' → inv s'

/-- A rule that can be executed is part of the port map. -/
theorem getIO_mem {ports : PortMap String (RelIO S)} {p s v s'} (h : (ports.getIO p).2 s v s') :
    (p, ports.getIO p) ∈ ports.toList := by
  cases hp : ports.find? p with
  | none =>
    have : ports.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by unfold PortMap.getIO; rw [hp]; rfl
    generalize ports.getIO p = r at *
    subst this; contradiction
  | some r =>
    have : ports.getIO p = r := by unfold PortMap.getIO; rw [hp]; rfl
    rw [this]; grind [AssocList.find?_in_toList]

theorem Contract.safe {m : Module String S} {inv} (h : Contract m Q P inv) : Safe m Q P :=
  ⟨inv, h.init, fun _ _ _ _ hs hq hr => h.input _ (getIO_mem hr) _ _ _ hs hq hr,
    fun _ _ _ _ hs hr => h.output _ (getIO_mem hr) _ _ _ hs hr, h.internal⟩

theorem data_mp {A B : Type} (h : A = B) (v : A) : (⟨B, h.mp v⟩ : Token.Data) = ⟨A, v⟩ := by subst h; rfl

theorem existSR_invariant {rules : List (S → S → Prop)} {inv : S → Prop}
    (h : ∀ r ∈ rules, ∀ s s', inv s → r s s' → inv s') {s s'} (hs : inv s) (hr : existSR rules s s') : inv s' := by
  induction hr <;> grind

/-- An implementation satisfies every assertion that its specification satisfies. -/
theorem Safe.refines {m' : Module String S'} {m : Module String S} (h : Safe m Q P) (hr : m' ⊑ m) : Safe m' Q P := by
  obtain ⟨inv, hinit, hin, hout, hint⟩ := h
  obtain ⟨mm, φ, hφ, hi⟩ := hr
  refine ⟨fun s' => ∃ s, φ s' s ∧ inv s, fun s' hs' => (hi s' hs').imp fun s hs => ⟨hs.2, hinit s hs.1⟩, ?_, ?_, ?_⟩
  · intro p s v s' ⟨t, ht, hs⟩ hq hr
    obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := (hφ _ _ ht).inputs _ _ _ hr
    have := existSR_invariant hint (hin _ _ _ _ hs (by rwa [data_mp]) h₁) h₂
    grind
  · intro p s v s' ⟨t, ht, hs⟩ hr
    obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := (hφ _ _ ht).outputs _ _ _ hr
    have := hout _ _ _ _ (existSR_invariant hint hs h₁) h₂
    rw [data_mp] at this
    grind
  · intro r hr s s' ⟨t, ht, hs⟩ h
    obtain ⟨t₁, h₁, h₂⟩ := (hφ _ _ ht).internals _ _ hr h
    have := existSR_invariant hint hs h₁
    grind

/-- The states that are reached from an initial state, if all the inputs satisfy `Q`. -/
inductive Run (m : Module String S) (Q : Assertion) : S → Prop where
| init {s} : m.init_state s → Run m Q s
| input {p s v s'} : Run m Q s → Q p ⟨_, v⟩ → (m.inputs.getIO p).2 s v s' → Run m Q s'
| output {p s v s'} : Run m Q s → (m.outputs.getIO p).2 s v s' → Run m Q s'
| internal {r s s'} : Run m Q s → r ∈ m.internals → r s s' → Run m Q s'

theorem Safe.run {m : Module String S} (h : Safe m Q P) {Q' : Assertion} (hq : ∀ p d, Q' p d → Q p d) {s p v s'}
    (hr : Run m Q' s) (ho : (m.outputs.getIO p).2 s v s') : P p ⟨_, v⟩ := by
  obtain ⟨inv, hinit, hin, hout, hint⟩ := h
  suffices inv s from (hout _ _ _ _ this ho).1
  clear ho
  induction hr <;> grind

/-! ### Composition -/

theorem mem_append {α β} {a b : AssocList α β} {p} : p ∈ (a.append b).toList ↔ p ∈ a.toList ∨ p ∈ b.toList := by
  induction a <;> simp_all [AssocList.append, or_assoc]

theorem Contract.rename {m : Module String S} {inv f g} (h : Contract m (fun p => Q (f p)) (fun p => P (g p)) inv) :
    Contract (m.mapPorts2 f g) Q P inv where
  init := h.init
  input := by
    have := h.input
    simp only [Module.mapPorts2, Module.mapInputPorts, Module.mapOutputPorts, AssocList.toList_mapKey, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩; apply this p hp
  output := by
    have := h.output
    simp only [Module.mapPorts2, Module.mapInputPorts, Module.mapOutputPorts, AssocList.toList_mapKey, List.mem_map]
    rintro _ ⟨p, hp, rfl⟩; apply this p hp
  internal := h.internal

theorem Contract.product {m : Module String S} {m' : Module String S'} {inv inv'} (h : Contract m Q P inv)
    (h' : Contract m' Q P inv') : Contract (m.product m') Q P fun s => inv s.1 ∧ inv' s.2 where
  init := fun s hs => ⟨h.init _ hs.1, h'.init _ hs.2⟩
  input := by
    intro p hp s v s' hs hq hr
    simp only [Module.product, mem_append, AssocList.toList_mapVal, List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · refine ⟨h.input p hp _ _ _ hs.1 hq hr.1, hr.2 ▸ hs.2⟩
    · refine ⟨hr.2 ▸ hs.1, h'.input p hp _ _ _ hs.2 hq hr.1⟩
  output := by
    intro p hp s v s' hs hr
    simp only [Module.product, mem_append, AssocList.toList_mapVal, List.mem_map] at hp
    rcases hp with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · have := h.output p hp _ _ _ hs.1 hr.1
      refine ⟨this.1, this.2, hr.2 ▸ hs.2⟩
    · have := h'.output p hp _ _ _ hs.2 hr.1
      refine ⟨this.1, hr.2 ▸ hs.1, this.2⟩
  internal := by
    intro r hr s s' hs h₁
    simp only [Module.product, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · refine ⟨h.internal r hr _ _ hs.1 h₁.1, h₁.2 ▸ hs.2⟩
    · refine ⟨h₁.2 ▸ hs.1, h'.internal r hr _ _ hs.2 h₁.1⟩

theorem Contract.connect {m : Module String S} {inv o i} (h : Contract m Q P inv) (hc : ∀ x, P o x → Q i x) :
    Contract (m.connect' o i) Q P inv where
  init := h.init
  input := fun p hp => h.input p (AssocList.in_eraseAll_list' hp)
  output := fun p hp => h.output p (AssocList.in_eraseAll_list' hp)
  internal := by
    intro r hr s s' hs hrs
    simp only [Module.connect', List.mem_cons] at hr
    rcases hr with rfl | hr
    · obtain ⟨h₁, h₂⟩ := hrs
      have wf : (m.outputs.getIO o).1 = (m.inputs.getIO i).1 := by grind
      obtain ⟨s₁, v, ho, hi⟩ := h₁ wf
      obtain ⟨hp, hs₁⟩ := h.output _ (getIO_mem ho) _ _ _ hs ho
      have := h.input _ (getIO_mem hi) _ _ _ hs₁ (hc _ (by rwa [data_mp])) hi
      grind
    · grind [h.internal]

end Graphiti.CFG
