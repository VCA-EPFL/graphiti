/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.ConflictMatrix

@[expose] public section

/-!
# `⊑[cm]` is a congruence

Every way of building a design preserves refinement relative to a conflict
matrix, with the *same* matrix (or the combined one for products):

- `refines_cm_refl`, `refines_cm_trans`: it is a preorder;
- `refines_cm_addRules`: adding internal rules simulated by the spec;
- `refines_cm_addActions`: adding actions the matrix allows;
- `refines_cm_hide`: removing ports from the interface;
- `refines_cm_product`: putting two modules side by side, relative to `CM.sum`.

Because the matrix survives `addActions`, several rules may call the same
method, and a design can itself be used as a submodule of a larger design.
-/

open Batteries (AssocList)

namespace Graphiti

namespace Module

/-! ## Preorder -/

section Preorder

variable {Ident : Type _} [DecidableEq Ident] {I J S : Type _}

theorem refines_cm_refl {cm : CM Ident} {m : Module Ident I} : m ⊑[cm] m := by
  refine ⟨inferInstance, Eq, fun i s hφ => ⟨refines_φ_reflexive m i s hφ, ?_⟩, fun i hi => ⟨i, hi, rfl⟩⟩
  intro b mid _ hf
  subst hφ
  grind [existSR.done]

theorem refines_cm_φ_trans {imod : Module Ident I} {jmod : Module Ident J} {smod : Module Ident S}
    [MatchInterface imod jmod] [MatchInterface jmod smod] [MatchInterface imod smod]
    {cm : CM Ident} {φ₁ φ₂}
    (h₁ : refines_cm_φ imod jmod cm φ₁) (h₂ : refines_cm_φ jmod smod cm φ₂) :
    refines_cm_φ imod smod cm (fun a b => ∃ c, φ₁ a c ∧ φ₂ c b) := by
  have r₁ : imod ⊑_{φ₁} jmod := fun i s hφ => (h₁ i s hφ).tocomp_refines
  have r₂ : jmod ⊑_{φ₂} smod := fun i s hφ => (h₂ i s hφ).tocomp_refines
  rintro i s ⟨j, hφ₁, hφ₂⟩
  refine ⟨refines_φ_transitive imod smod jmod r₁ r₂ i s ⟨j, hφ₁, hφ₂⟩, fun b mid hadm hf => ?_⟩
  obtain ⟨j₁, j₂, mj, hexj, hfj, hexj', hφ₁'⟩ := (h₁ i j hφ₁).batch b mid hadm hf
  obtain ⟨s', hex, hφa⟩ := refines_φ_multistep jmod smod φ₂ r₂ _ _ hφ₂ _ hexj
  obtain ⟨s₁, s₂, s₃, hex₁, hfs, hex₂, hφb⟩ := (h₂ _ _ hφa).batch b j₂ hadm hfj
  obtain ⟨s₄, hex₃, hφc⟩ := refines_φ_multistep jmod smod φ₂ r₂ _ _ hφb _ hexj'
  exact ⟨s₁, s₂, s₄, existSR_transitive _ _ _ _ hex hex₁, hfs,
    existSR_transitive _ _ _ _ hex₂ hex₃, mj, hφ₁', hφc⟩

/-- **Transitivity**: refinements relative to the same matrix chain. -/
theorem refines_cm_trans {imod : Module Ident I} {jmod : Module Ident J} {smod : Module Ident S}
    {cm : CM Ident} : imod ⊑[cm] jmod → jmod ⊑[cm] smod → imod ⊑[cm] smod := by
  rintro ⟨mm₁, φ₁, h₁, hi₁⟩ ⟨mm₂, φ₂, h₂, hi₂⟩
  have mm₃ := MatchInterface_transitive jmod mm₁ mm₂
  refine ⟨mm₃, _, refines_cm_φ_trans h₁ h₂, fun i hi => ?_⟩
  obtain ⟨j, hj, hφ₁⟩ := hi₁ i hi
  obtain ⟨s, hs, hφ₂⟩ := hi₂ j hj
  grind

end Preorder

/-! ## Rules, actions and hiding -/

section Actions

variable {Ident : Type _} [DecidableEq Ident] {I S : Type _}
variable {imod : Module Ident I} {smod : Module Ident S}

theorem refines_cm_φ_addRules [MatchInterface imod smod] {cm : CM Ident} {φ}
    {ris : List (RelInt I)} {rss : List (RelInt S)}
    (h : refines_cm_φ imod smod cm φ)
    (hsim : ∀ ri ∈ ris, ∀ i s i', φ i s → ri i i' →
      ∃ s', existSR (rss ++ smod.internals) s s' ∧ φ i' s') :
    refines_cm_φ (imod.addRules ris) (smod.addRules rss) cm φ := by
  intro i s hφ
  refine ⟨refines_φ_addRules (fun i s hφ => (h i s hφ).tocomp_refines) hsim i s hφ,
    fun b mid hadm hf => ?_⟩
  obtain ⟨s₁, s₂, m, hex₁, hfs, hex₂, hφ'⟩ := (h i s hφ).batch b mid hadm (by simpa using hf)
  exact ⟨s₁, s₂, m, existSR_append_right _ _ _ _ hex₁, by simpa using hfs,
    existSR_append_right _ _ _ _ hex₂, hφ'⟩

/-- Adding internal rules preserves `⊑[cm]`, provided each new implementation
rule is simulated by internal steps of the extended spec. -/
theorem refines_cm_addRules {cm : CM Ident} {ris : List (RelInt I)} {rss : List (RelInt S)}
    (h : imod ⊑[cm] smod)
    (hsim : ∀ (_ : MatchInterface imod smod) φ, refines_cm_φ imod smod cm φ →
      ∀ ri ∈ ris, ∀ i s i', φ i s → ri i i' →
        ∃ s', existSR (rss ++ smod.internals) s s' ∧ φ i' s') :
    imod.addRules ris ⊑[cm] smod.addRules rss := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  exact ⟨inferInstance, φ, refines_cm_φ_addRules href (hsim mm φ href), hinit⟩

/-- One allowed action of the implementation is one action of the spec, with
internal steps around it. -/
theorem sim_fireAction [MatchInterface imod smod] {cm : CM Ident} {φ} {a : Action Ident}
    (h : refines_cm_φ imod smod cm φ) (hadm : a.ports.Pairwise cm) {i s i'}
    (hφ : φ i s) (hf : imod.fireAction a i i') :
    ∃ s₁ s₂ s', existSR smod.internals s s₁ ∧ smod.fireAction a s₁ s₂
      ∧ existSR smod.internals s₂ s' ∧ φ i' s' := by
  obtain ⟨vs, hlen, hf⟩ := hf
  have hadm' : cm.Admissible (a.events vs) := by
    simpa [CM.Admissible, ← a.events_ref hlen, List.pairwise_map] using hadm
  obtain ⟨s₁, s₂, m, hex₁, hfs, hex₂, hφ'⟩ := (h i s hφ).batch _ _ hadm' hf
  exact ⟨s₁, s₂, m, hex₁, ⟨vs, hlen, hfs⟩, hex₂, hφ'⟩

theorem refines_cm_φ_addActionRules [MatchInterface imod smod] {cm : CM Ident} {φ}
    {as : List (Action Ident)} (h : refines_cm_φ imod smod cm φ)
    (hadm : ∀ a ∈ as, a.ports.Pairwise cm) :
    refines_cm_φ (imod.addRules (as.map imod.fireAction)) (smod.addRules (as.map smod.fireAction)) cm φ := by
  apply refines_cm_φ_addRules h
  intro ri hri i s i' hφ hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hri
  obtain ⟨s₁, s₂, s', hex₁, hfs, hex₂, hφ'⟩ := sim_fireAction h (hadm a ha) hφ hr
  have hstep := existSR.step (rules := as.map smod.fireAction ++ smod.internals) s₁ s₂ s'
    (smod.fireAction a) (List.mem_append_left _ (List.mem_map_of_mem ha)) hfs (existSR_append_right _ _ _ _ hex₂)
  exact ⟨s', existSR_transitive _ _ _ _ (existSR_append_right _ _ _ _ hex₁) hstep, hφ'⟩

theorem refines_cm_φ_hide [MatchInterface imod smod] {cm : CM Ident} {φ} {ins outs}
    (h : refines_cm_φ imod smod cm φ) :
    refines_cm_φ (imod.hide ins outs) (smod.hide ins outs) cm φ := by
  intro i s hφ
  refine ⟨refines_φ_hide (fun i s hφ => (h i s hφ).tocomp_refines) i s hφ, fun b mid hadm hf => ?_⟩
  rw [evFires_hide] at hf
  obtain ⟨s₁, s₂, m, hex₁, hfs, hex₂, hφ'⟩ := (h i s hφ).batch b mid hadm hf.2
  exact ⟨s₁, s₂, m, hex₁, evFires_hide.mpr ⟨hf.1, hfs⟩, hex₂, hφ'⟩

/-- **Hiding** ports preserves `⊑[cm]`. -/
theorem refines_cm_hide {cm : CM Ident} {ins outs} (h : imod ⊑[cm] smod) :
    imod.hide ins outs ⊑[cm] smod.hide ins outs := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  exact ⟨inferInstance, φ, refines_cm_φ_hide href, hinit⟩

/-- **Actions are free**: actions allowed by the interface matrix preserve
refinement, and the matrix still holds for the remaining ports.  No mover
reasoning is needed at this level. -/
theorem refines_cm_addActions {cm : CM Ident} {as : List (Action Ident)}
    (h : imod ⊑[cm] smod) (hadm : ∀ a ∈ as, a.ports.Pairwise cm) :
    imod.addActions as ⊑[cm] smod.addActions as := by
  obtain ⟨mm, φ, href, hinit⟩ := h
  exact ⟨inferInstance, φ, refines_cm_φ_hide (refines_cm_φ_addActionRules href hadm), hinit⟩

theorem refines_cm_addAction {cm : CM Ident} {a : Action Ident}
    (h : imod ⊑[cm] smod) (hadm : a.ports.Pairwise cm) :
    imod.addAction a ⊑[cm] smod.addAction a :=
  refines_cm_addActions h (by simpa using hadm)

end Actions

/-! ## Product -/

section Product

variable {Ident : Type _} [DecidableEq Ident]

/-- Whether `m` owns a port, i.e. has it in its input or output map. -/
def owns {S} (m : Module Ident S) : PortRef Ident → Bool
  | .inp p => (m.inputs.find? p).isSome
  | .out p => (m.outputs.find? p).isSome

theorem owns_eq {I S} {imod : Module Ident I} {smod : Module Ident S} [mm : MatchInterface imod smod] :
    imod.owns = smod.owns := by
  funext r
  cases r <;> simp [owns, mm.inputs_present, mm.outputs_present, -AssocList.find?_eq]

variable {J K : Type _} {m₁ : Module Ident J} {m₂ : Module Ident K} {p : InternalPort Ident}

theorem getIO_product_inputs_left (h : (m₁.inputs.find? p).isSome) :
    (m₁.product m₂).inputs.getIO p = liftL (m₁.inputs.getIO p) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [product_take_left_in (imod := m₁) (imod₂ := m₂) hx]
  simp [PortMap.getIO, hx, -AssocList.find?_eq]

theorem getIO_product_outputs_left (h : (m₁.outputs.find? p).isSome) :
    (m₁.product m₂).outputs.getIO p = liftL (m₁.outputs.getIO p) := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  rw [product_take_left_out (imod := m₁) (imod₂ := m₂) hx]
  simp [PortMap.getIO, hx, -AssocList.find?_eq]

theorem getIO_product_inputs_right (h : m₁.inputs.find? p = none) :
    (m₁.product m₂).inputs.getIO p = liftR (m₂.inputs.getIO p) :=
  product_take_right_in (imod := m₁) h

theorem getIO_product_outputs_right (h : m₁.outputs.find? p = none) :
    (m₁.product m₂).outputs.getIO p = liftR (m₂.outputs.getIO p) :=
  product_take_right_out (imod := m₁) h

/-- Port types of a product: the left side's, else the right side's. -/
theorem find?_fst_product_inputs :
    ((m₁.product m₂).inputs.find? p).map Sigma.fst =
      ((m₁.inputs.find? p).map Sigma.fst).or ((m₂.inputs.find? p).map Sigma.fst) := by
  simp only [Module.product]
  rw [show ∀ (a b : PortMap Ident (RelIO (J × K))), a.append b = a ++ b from fun _ _ => rfl,
    AssocList.find?_append]
  simp only [AssocList.find?_mapVal]
  cases m₁.inputs.find? p <;> cases m₂.inputs.find? p <;> simp [liftL, liftR]

theorem find?_fst_product_outputs :
    ((m₁.product m₂).outputs.find? p).map Sigma.fst =
      ((m₁.outputs.find? p).map Sigma.fst).or ((m₂.outputs.find? p).map Sigma.fst) := by
  simp only [Module.product]
  rw [show ∀ (a b : PortMap Ident (RelIO (J × K))), a.append b = a ++ b from fun _ _ => rfl,
    AssocList.find?_append]
  simp only [AssocList.find?_mapVal]
  cases m₁.outputs.find? p <;> cases m₂.outputs.find? p <;> simp [liftL, liftR]

/-- A product fires an event on whichever side owns its port. -/
theorem evStep_product {e : Ev Ident} {a c a' c'} :
    (m₁.product m₂).evStep e (a, c) (a', c') ↔
      if m₁.owns e.ref then m₁.evStep e a a' ∧ c = c' else m₂.evStep e c c' ∧ a = a' := by
  cases e with
  | inp p v =>
    by_cases h : (m₁.inputs.find? p).isSome
    · rw [evStep_inp_of_getIO (getIO_product_inputs_left h)]
      simp [owns, Ev.ref, h, evStep, liftL, -AssocList.find?_eq]
    · rw [evStep_inp_of_getIO (getIO_product_inputs_right (by simpa [-AssocList.find?_eq] using h))]
      simp [owns, Ev.ref, h, evStep, liftR, -AssocList.find?_eq]
  | out p v =>
    by_cases h : (m₁.outputs.find? p).isSome
    · rw [evStep_out_of_getIO (getIO_product_outputs_left h)]
      simp [owns, Ev.ref, h, evStep, liftL, -AssocList.find?_eq]
    · rw [evStep_out_of_getIO (getIO_product_outputs_right (by simpa [-AssocList.find?_eq] using h))]
      simp [owns, Ev.ref, h, evStep, liftR, -AssocList.find?_eq]

/-- A batch on a product is a batch on each side: events of different sides commute. -/
theorem evFires_product {b : List (Ev Ident)} {a c a' c'} :
    (m₁.product m₂).evFires b (a, c) (a', c') ↔
      m₁.evFires (b.filter (m₁.owns ·.ref)) a a' ∧ m₂.evFires (b.filter (!m₁.owns ·.ref)) c c' := by
  induction b generalizing a c with
  | nil => simp
  | cons e es ih =>
    by_cases h : m₁.owns e.ref
    · simp only [evFires_cons, Prod.exists, ih, evStep_product, h, List.filter_cons, if_true]
      grind
    · rw [Bool.not_eq_true] at h
      simp only [evFires_cons, Prod.exists, ih, evStep_product, h, List.filter_cons, Bool.not_false,
        if_true, Bool.false_eq_true, if_false]
      grind

end Product

section ProductRefinement

variable {Ident : Type _} [DecidableEq Ident] {I₁ S₁ I₂ S₂ : Type _}
variable {imod₁ : Module Ident I₁} {smod₁ : Module Ident S₁}
variable {imod₂ : Module Ident I₂} {smod₂ : Module Ident S₂}

theorem refines_cm_φ_product [MatchInterface imod₁ smod₁] [MatchInterface imod₂ smod₂]
    {cm₁ cm₂ : CM Ident} {φ₁ φ₂}
    (h₁ : refines_cm_φ imod₁ smod₁ cm₁ φ₁) (h₂ : refines_cm_φ imod₂ smod₂ cm₂ φ₂) :
    refines_cm_φ (imod₁.product imod₂) (smod₁.product smod₂) (CM.sum imod₁.owns cm₁ cm₂)
      (fun a b => φ₁ a.1 b.1 ∧ φ₂ a.2 b.2) := by
  rintro ⟨i₁, i₂⟩ ⟨s₁, s₂⟩ ⟨hφ₁, hφ₂⟩
  refine ⟨refines_φ_product (fun i s hφ => (h₁ i s hφ).tocomp_refines)
    (fun i s hφ => (h₂ i s hφ).tocomp_refines) _ _ ⟨hφ₁, hφ₂⟩, ?_⟩
  rintro b ⟨m₁, m₂⟩ hadm hf
  rw [evFires_product] at hf
  obtain ⟨x₁, y₁, z₁, hex₁, hf₁, hex₁', hφ₁'⟩ := (h₁ _ _ hφ₁).batch _ _ hadm.sum_left hf.1
  obtain ⟨x₂, y₂, z₂, hex₂, hf₂, hex₂', hφ₂'⟩ := (h₂ _ _ hφ₂).batch _ _ hadm.sum_right hf.2
  refine ⟨(x₁, x₂), (y₁, y₂), (z₁, z₂),
    existSR_transitive _ _ _ _ (existSR_product_l hex₁) (existSR_product_r hex₂), ?_,
    existSR_transitive _ _ _ _ (existSR_product_l hex₁') (existSR_product_r hex₂'), hφ₁', hφ₂'⟩
  rw [evFires_product, ← owns_eq (imod := imod₁) (smod := smod₁)]
  grind

/-- **Product congruence.**  Refinements relative to matrices compose under
`product`, relative to the combined matrix. -/
theorem refines_cm_product {cm₁ cm₂ : CM Ident}
    (h₁ : imod₁ ⊑[cm₁] smod₁) (h₂ : imod₂ ⊑[cm₂] smod₂) :
    imod₁.product imod₂ ⊑[CM.sum imod₁.owns cm₁ cm₂] smod₁.product smod₂ := by
  obtain ⟨mm₁, φ₁, href₁, hinit₁⟩ := h₁
  obtain ⟨mm₂, φ₂, href₂, hinit₂⟩ := h₂
  refine ⟨inferInstance, _, refines_cm_φ_product href₁ href₂, ?_⟩
  rintro ⟨i₁, i₂⟩ ⟨hi₁, hi₂⟩
  obtain ⟨s₁, hs₁, hR₁⟩ := hinit₁ _ hi₁
  obtain ⟨s₂, hs₂, hR₂⟩ := hinit₂ _ hi₂
  exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, hR₁, hR₂⟩

end ProductRefinement

end Module

end Graphiti

#print axioms Graphiti.Module.refines_cm_trans
#print axioms Graphiti.Module.refines_cm_addActions
#print axioms Graphiti.Module.refines_cm_addAction
#print axioms Graphiti.Module.refines_cm_hide
#print axioms Graphiti.Module.refines_cm_product
