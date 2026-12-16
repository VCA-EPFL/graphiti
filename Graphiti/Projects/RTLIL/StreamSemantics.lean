/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Graph.Module
import Graphiti.Core.Graph.ModuleLemmas
import Graphiti.Core.Graph.ModuleReduction
import Graphiti.Projects.RTLIL.Cells

/-!
# Layer 1: Whole-Signal Equational Semantics for Single-Clock RTLIL

Discrete-time analogue of `Graphiti.AnalogCircuit`: each wire carries a complete
cycle-indexed signal `Signal α := Nat → α` where `t : Nat` is the clock cycle.

This layer is designed for:
1. Proving functional/invariant properties of circuits by induction on `t : Nat`.
2. Verifying RTLIL optimizations and equivalences (`syncRefines` / `syncEquiv`),
   with compositional congruence theorems for `Module.product` and `Module.connect'`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.Stream

/-- A discrete-time synchronous signal indexed by clock cycle `t : Nat`. -/
abbrev Signal (α : Type) := Nat → α

/-- A `w`-bit synchronous bitvector signal. -/
abbrev BVSignal (w : Nat) := Signal (BitVec w)

/-! ## Validity, Stateless IO, and Compositional Refinement -/

/-- A state of a whole-signal composed module is valid when all cell equations
    (`init_state`) and all connection equality constraints (`internals`) hold. -/
def syncValid {Ident S : Type _} (m : Module Ident S) (s : S) : Prop :=
  m.init_state s ∧ ∀ rule ∈ m.internals, rule s s

/-- Every I/O rule of `m` is observational (does not mutate state). -/
class StatelessIO {Ident : Type _} [DecidableEq Ident] {S : Type _} (m : Module Ident S) : Prop where
  inputs_stateless : ∀ p s v s', (m.inputs.getIO p).2 s v s' → s' = s
  outputs_stateless : ∀ p s v s', (m.outputs.getIO p).2 s v s' → s' = s

/-- Input port `p` observes typed value `v` in state `s`. -/
def portIn {Ident : Type _} [DecidableEq Ident] {S : Type _}
    (m : Module Ident S) (s : S) (p : InternalPort Ident) (v : Σ T : Type, T) : Prop :=
  ∃ h : (m.inputs.getIO p).1 = v.1, (m.inputs.getIO p).2 s (h.mpr v.2) s

/-- Output port `p` observes typed value `v` in state `s`. -/
def portOut {Ident : Type _} [DecidableEq Ident] {S : Type _}
    (m : Module Ident S) (s : S) (p : InternalPort Ident) (v : Σ T : Type, T) : Prop :=
  ∃ h : (m.outputs.getIO p).1 = v.1, (m.outputs.getIO p).2 s (h.mpr v.2) s

/-- Whole-signal refinement: `imp` refines `spec` if they have matching interfaces and
    every valid signal assignment of `imp` is matched on all external I/O ports by a
    valid signal assignment of `spec`. -/
def syncRefines {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    (imp : Module Ident I) (spec : Module Ident S) : Prop :=
  MatchInterface imp spec ∧
  ∀ si, syncValid imp si →
    ∃ ss, syncValid spec ss ∧
      (∀ p v, portIn imp si p v → portIn spec ss p v) ∧
      (∀ p v, portOut imp si p v → portOut spec ss p v)

/-- Bidirectional whole-signal equivalence (sound optimization / rewrite). -/
def syncEquiv {Ident : Type _} [DecidableEq Ident] {I S : Type _}
    (m₁ : Module Ident I) (m₂ : Module Ident S) : Prop :=
  syncRefines m₁ m₂ ∧ syncRefines m₂ m₁

infix:50 " ⊑_sync " => syncRefines
infix:50 " ≃_sync " => syncEquiv

section Congruence

variable {Ident : Type _} [DecidableEq Ident]

theorem syncRefines_refl {S : Type _} (m : Module Ident S) : m ⊑_sync m := by
  refine ⟨inferInstance, fun si h => ⟨si, h, fun _ _ hp => hp, fun _ _ hp => hp⟩⟩

theorem syncRefines_trans {A B C : Type _}
    {m₁ : Module Ident A} {m₂ : Module Ident B} {m₃ : Module Ident C}
    (h₁₂ : m₁ ⊑_sync m₂) (h₂₃ : m₂ ⊑_sync m₃) : m₁ ⊑_sync m₃ := by
  refine ⟨MatchInterface_transitive m₂ h₁₂.1 h₂₃.1, fun s₁ hv₁ => ?_⟩
  obtain ⟨s₂, hv₂, hi₁₂, ho₁₂⟩ := h₁₂.2 s₁ hv₁
  obtain ⟨s₃, hv₃, hi₂₃, ho₂₃⟩ := h₂₃.2 s₂ hv₂
  refine ⟨s₃, hv₃, fun p v hp => hi₂₃ p v (hi₁₂ p v hp), fun p v hp => ho₂₃ p v (ho₁₂ p v hp)⟩

theorem syncEquiv_refl {S : Type _} (m : Module Ident S) : m ≃_sync m :=
  ⟨syncRefines_refl m, syncRefines_refl m⟩

theorem syncEquiv_symm {A B : Type _} {m₁ : Module Ident A} {m₂ : Module Ident B}
    (h : m₁ ≃_sync m₂) : m₂ ≃_sync m₁ :=
  ⟨h.2, h.1⟩

theorem syncEquiv_trans {A B C : Type _}
    {m₁ : Module Ident A} {m₂ : Module Ident B} {m₃ : Module Ident C}
    (h₁₂ : m₁ ≃_sync m₂) (h₂₃ : m₂ ≃_sync m₃) : m₁ ≃_sync m₃ :=
  ⟨syncRefines_trans h₁₂.1 h₂₃.1, syncRefines_trans h₂₃.2 h₁₂.2⟩

private theorem getIO_append_left {S₁ S₂ : Type _}
    (a : PortMap Ident (RelIO S₁)) (b : PortMap Ident (RelIO S₂)) (p : InternalPort Ident)
    (h : a.contains p) :
    PortMap.getIO (a.mapVal (fun _ => Module.liftL) ++ b.mapVal (fun _ => Module.liftR)) p =
      Module.liftL (a.getIO p) := by
  obtain ⟨x, hx⟩ := AssocList.contains_find?_iff.mpr h
  simp [PortMap.getIO, AssocList.append_find_left, AssocList.find?_mapVal, hx,
    -AssocList.find?_eq, -AssocList.find?_map_comm]

private theorem getIO_append_right {S₁ S₂ : Type _}
    (a : PortMap Ident (RelIO S₁)) (b : PortMap Ident (RelIO S₂)) (p : InternalPort Ident)
    (h : ¬ a.contains p) :
    PortMap.getIO (a.mapVal (fun _ => Module.liftL) ++ b.mapVal (fun _ => Module.liftR)) p =
      Module.liftR (b.getIO p) := by
  unfold PortMap.getIO
  rw [AssocList.append_find_right _ _
    (by simp only [AssocList.find?_mapVal, AssocList.contains_none h, Option.map_none])]
  simp only [AssocList.find?_mapVal]
  cases b.find? p <;> simp [Module.liftR]

private theorem getIO_eraseAll_eq {S : Type _} (a : PortMap Ident (RelIO S)) (p : InternalPort Ident) :
    PortMap.getIO (a.eraseAll p) p = ⟨PUnit, fun _ _ _ => False⟩ := by
  simp [PortMap.getIO, AssocList.find?_eraseAll_eq, -AssocList.find?_eq]

private theorem getIO_eraseAll_ne {S : Type _} (a : PortMap Ident (RelIO S))
    {p q : InternalPort Ident} (h : q ≠ p) :
    PortMap.getIO (a.eraseAll p) q = a.getIO q := by
  simp [PortMap.getIO, AssocList.find?_eraseAll_neq h, -AssocList.find?_eq]

private theorem stateless_of_getIO_eq {S : Type _} {m : PortMap Ident (RelIO S)} {p : InternalPort Ident}
    {r : RelIO S} (h : m.getIO p = r) (hr : ∀ s v s', r.2 s v s' → s' = s) :
    ∀ s v s', (m.getIO p).2 s v s' → s' = s := by
  rw [h]; assumption

theorem portIn_of_getIO_eq {S : Type _} {m : Module Ident S} {s : S}
    {p : InternalPort Ident} {r : RelIO S} {v : Σ T : Type, T} (h : m.inputs.getIO p = r) :
    portIn m s p v ↔ ∃ hT : r.1 = v.1, r.2 s (hT.mpr v.2) s := by
  unfold portIn; rw [h]

theorem portOut_of_getIO_eq {S : Type _} {m : Module Ident S} {s : S}
    {p : InternalPort Ident} {r : RelIO S} {v : Σ T : Type, T} (h : m.outputs.getIO p = r) :
    portOut m s p v ↔ ∃ hT : r.1 = v.1, r.2 s (hT.mpr v.2) s := by
  unfold portOut; rw [h]

instance statelessIO_product {S₁ S₂ : Type _} (m₁ : Module Ident S₁) (m₂ : Module Ident S₂)
    [h₁ : StatelessIO m₁] [h₂ : StatelessIO m₂] : StatelessIO (m₁.product m₂) where
  inputs_stateless p := by
    by_cases hc : m₁.inputs.contains p
    · apply stateless_of_getIO_eq (getIO_append_left m₁.inputs m₂.inputs p hc)
      intro s v s' hr
      apply Prod.ext (h₁.inputs_stateless p s.1 v s'.1 hr.1) hr.2.symm
    · apply stateless_of_getIO_eq (getIO_append_right m₁.inputs m₂.inputs p hc)
      intro s v s' hr
      apply Prod.ext hr.2.symm (h₂.inputs_stateless p s.2 v s'.2 hr.1)
  outputs_stateless p := by
    by_cases hc : m₁.outputs.contains p
    · apply stateless_of_getIO_eq (getIO_append_left m₁.outputs m₂.outputs p hc)
      intro s v s' hr
      apply Prod.ext (h₁.outputs_stateless p s.1 v s'.1 hr.1) hr.2.symm
    · apply stateless_of_getIO_eq (getIO_append_right m₁.outputs m₂.outputs p hc)
      intro s v s' hr
      apply Prod.ext hr.2.symm (h₂.outputs_stateless p s.2 v s'.2 hr.1)

instance statelessIO_connect' {S : Type _} (m : Module Ident S) (o i : InternalPort Ident)
    [hm : StatelessIO m] : StatelessIO (m.connect' o i) where
  inputs_stateless p := by
    by_cases hpi : p = i
    · subst hpi
      apply stateless_of_getIO_eq (getIO_eraseAll_eq m.inputs p)
      intro _ _ _ hr; cases hr
    · apply stateless_of_getIO_eq (getIO_eraseAll_ne m.inputs hpi)
      apply hm.inputs_stateless p
  outputs_stateless p := by
    by_cases hpo : p = o
    · subst hpo
      apply stateless_of_getIO_eq (getIO_eraseAll_eq m.outputs p)
      intro _ _ _ hr; cases hr
    · apply stateless_of_getIO_eq (getIO_eraseAll_ne m.outputs hpo)
      apply hm.outputs_stateless p

theorem syncValid_product_iff {S₁ S₂ : Type _} (m₁ : Module Ident S₁) (m₂ : Module Ident S₂)
    (s₁ : S₁) (s₂ : S₂) :
    syncValid (m₁.product m₂) (s₁, s₂) ↔ syncValid m₁ s₁ ∧ syncValid m₂ s₂ := by
  constructor
  · intro ⟨⟨hi1, hi2⟩, hint⟩
    refine ⟨⟨hi1, fun r hr => ?_⟩, ⟨hi2, fun r hr => ?_⟩⟩
    · have := hint (Module.liftL' r) (by simp [Module.product, List.mem_map]; left; refine ⟨r, hr, rfl⟩)
      simp [Module.liftL'] at this; assumption
    · have := hint (Module.liftR' r) (by simp [Module.product, List.mem_map]; right; refine ⟨r, hr, rfl⟩)
      simp [Module.liftR'] at this; assumption
  · intro ⟨⟨hi1, h1⟩, ⟨hi2, h2⟩⟩
    refine ⟨⟨hi1, hi2⟩, fun r hr => ?_⟩
    simp only [Module.product, List.mem_append, List.mem_map] at hr
    rcases hr with ⟨r₁, hr₁, rfl⟩ | ⟨r₂, hr₂, rfl⟩
    · simp [Module.liftL', h1 r₁ hr₁]
    · simp [Module.liftR', h2 r₂ hr₂]

/-- Congruence of `syncRefines` under `Module.product`. -/
theorem syncRefines_product {I₁ I₂ S₁ S₂ : Type _}
    {imp₁ : Module Ident I₁} {spec₁ : Module Ident S₁}
    {imp₂ : Module Ident I₂} {spec₂ : Module Ident S₂}
    (h₁ : imp₁ ⊑_sync spec₁) (h₂ : imp₂ ⊑_sync spec₂) :
    imp₁.product imp₂ ⊑_sync spec₁.product spec₂ := by
  haveI := h₁.1
  haveI := h₂.1
  refine ⟨MatchInterface_product spec₂, fun ⟨si₁, si₂⟩ hv => ?_⟩
  rw [syncValid_product_iff] at hv
  obtain ⟨ss₁, hvs₁, hi₁, ho₁⟩ := h₁.2 si₁ hv.1
  obtain ⟨ss₂, hvs₂, hi₂, ho₂⟩ := h₂.2 si₂ hv.2
  refine ⟨(ss₁, ss₂), (syncValid_product_iff spec₁ spec₂ ss₁ ss₂).mpr ⟨hvs₁, hvs₂⟩, ?_, ?_⟩
  · intro p v hp
    by_cases hc : imp₁.inputs.contains p
    · have hcs : spec₁.inputs.contains p := (match_interface_inputs_contains (imod := imp₁) (smod := spec₁)).mp hc
      rw [portIn_of_getIO_eq (getIO_append_left imp₁.inputs imp₂.inputs p hc)] at hp
      rw [portIn_of_getIO_eq (getIO_append_left spec₁.inputs spec₂.inputs p hcs)]
      obtain ⟨hT, hr, _⟩ := hp
      obtain ⟨hT', hr'⟩ := hi₁ p v ⟨hT, hr⟩
      refine ⟨hT', hr', rfl⟩
    · have hcs : ¬ spec₁.inputs.contains p :=
        mt (match_interface_inputs_contains (imod := imp₁) (smod := spec₁)).mpr hc
      rw [portIn_of_getIO_eq (getIO_append_right imp₁.inputs imp₂.inputs p hc)] at hp
      rw [portIn_of_getIO_eq (getIO_append_right spec₁.inputs spec₂.inputs p hcs)]
      obtain ⟨hT, hr, _⟩ := hp
      obtain ⟨hT', hr'⟩ := hi₂ p v ⟨hT, hr⟩
      refine ⟨hT', hr', rfl⟩
  · intro p v hp
    by_cases hc : imp₁.outputs.contains p
    · have hcs : spec₁.outputs.contains p := (match_interface_outputs_contains (imod := imp₁) (smod := spec₁)).mp hc
      rw [portOut_of_getIO_eq (getIO_append_left imp₁.outputs imp₂.outputs p hc)] at hp
      rw [portOut_of_getIO_eq (getIO_append_left spec₁.outputs spec₂.outputs p hcs)]
      obtain ⟨hT, hr, _⟩ := hp
      obtain ⟨hT', hr'⟩ := ho₁ p v ⟨hT, hr⟩
      refine ⟨hT', hr', rfl⟩
    · have hcs : ¬ spec₁.outputs.contains p :=
        mt (match_interface_outputs_contains (imod := imp₁) (smod := spec₁)).mpr hc
      rw [portOut_of_getIO_eq (getIO_append_right imp₁.outputs imp₂.outputs p hc)] at hp
      rw [portOut_of_getIO_eq (getIO_append_right spec₁.outputs spec₂.outputs p hcs)]
      obtain ⟨hT, hr, _⟩ := hp
      obtain ⟨hT', hr'⟩ := ho₂ p v ⟨hT, hr⟩
      refine ⟨hT', hr', rfl⟩

private theorem eq_mp_mpr {A B C : Type} (h₁ : A = C) (h₂ : B = C) (h₃ : A = B) (x : C) :
    h₃.mp (h₁.mpr x) = h₂.mpr x := by
  subst h₁ h₂
  rfl

/-- Congruence of `syncRefines` under `Module.connect'` for stateless-IO modules. -/
theorem syncRefines_connect' {I S : Type _}
    {imp : Module Ident I} {spec : Module Ident S}
    (o i : InternalPort Ident)
    [hsi : StatelessIO imp]
    (h : imp ⊑_sync spec) :
    imp.connect' o i ⊑_sync spec.connect' o i := by
  haveI := h.1
  refine ⟨inferInstance, fun si hv => ?_⟩
  obtain ⟨hinit, hint⟩ := hv
  have hconn : Module.connect'' (imp.outputs.getIO o).2 (imp.inputs.getIO i).2 si si :=
    hint _ (List.mem_cons_self ..)
  have hvi : syncValid imp si := ⟨hinit, fun r hr => hint r (List.mem_cons_of_mem _ hr)⟩
  obtain ⟨ss, hvs, hi, ho⟩ := h.2 si hvi
  have hTo : (imp.outputs.getIO o).1 = (spec.outputs.getIO o).1 := h.1.output_types o
  have hTi : (imp.inputs.getIO i).1 = (spec.inputs.getIO i).1 := h.1.input_types i
  have hconn_s : Module.connect'' (spec.outputs.getIO o).2 (spec.inputs.getIO i).2 ss ss := by
    refine ⟨fun hwf_s => ?_, fun nwf_s => hconn.2 (by grind)⟩
    have hwf_i : (imp.outputs.getIO o).1 = (imp.inputs.getIO i).1 := by grind
    obtain ⟨mid, out, hO, hI⟩ := hconn.1 hwf_i
    have hmid : mid = si := hsi.outputs_stateless o si out mid hO
    subst hmid
    have hpo : portOut spec ss o ⟨(imp.outputs.getIO o).1, out⟩ := ho o _ ⟨rfl, hO⟩
    have hpi : portIn spec ss i ⟨(imp.outputs.getIO o).1, out⟩ :=
      hi i _ ⟨hwf_i.symm, by simpa using hI⟩
    obtain ⟨hpo_eq, hpo_r⟩ := hpo
    obtain ⟨hpi_eq, hpi_r⟩ := hpi
    refine ⟨ss, hpo_eq.mpr out, hpo_r, ?_⟩
    simpa [eq_mp_mpr hpo_eq hpi_eq hwf_s out] using hpi_r
  refine ⟨ss, ⟨hvs.1, ?_⟩, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · assumption
    · apply hvs.2 r hr'
  · intro p v hp
    by_cases hpi : p = i
    · subst hpi
      rw [portIn_of_getIO_eq (getIO_eraseAll_eq imp.inputs p)] at hp
      obtain ⟨_, hr⟩ := hp; cases hr
    · rw [portIn_of_getIO_eq (getIO_eraseAll_ne imp.inputs hpi)] at hp
      rw [portIn_of_getIO_eq (getIO_eraseAll_ne spec.inputs hpi)]
      apply hi p v hp
  · intro p v hp
    by_cases hpo : p = o
    · subst hpo
      rw [portOut_of_getIO_eq (getIO_eraseAll_eq imp.outputs p)] at hp
      obtain ⟨_, hr⟩ := hp; cases hr
    · rw [portOut_of_getIO_eq (getIO_eraseAll_ne imp.outputs hpo)] at hp
      rw [portOut_of_getIO_eq (getIO_eraseAll_ne spec.outputs hpo)]
      apply ho p v hp

theorem syncEquiv_product {I₁ I₂ S₁ S₂ : Type _}
    {m₁ : Module Ident I₁} {n₁ : Module Ident S₁}
    {m₂ : Module Ident I₂} {n₂ : Module Ident S₂}
    (h₁ : m₁ ≃_sync n₁) (h₂ : m₂ ≃_sync n₂) :
    m₁.product m₂ ≃_sync n₁.product n₂ :=
  ⟨syncRefines_product h₁.1 h₂.1, syncRefines_product h₁.2 h₂.2⟩

theorem syncEquiv_connect' {I S : Type _}
    {m : Module Ident I} {n : Module Ident S}
    (o i : InternalPort Ident)
    [StatelessIO m] [StatelessIO n]
    (h : m ≃_sync n) :
    m.connect' o i ≃_sync n.connect' o i :=
  ⟨syncRefines_connect' o i h.1, syncRefines_connect' o i h.2⟩

end Congruence

/-! ## Generic Cell-to-Module Liftings (Yosys Port Names) -/

/-- Constant driver (`Y = v` every cycle). -/
@[drunfold, drcomponents] def const {Y : Type} (v : Y) : StringModule Unit where
  inputs := ∅
  outputs := [(↑"Y", ⟨Signal Y, fun s tok s' => s' = s ∧ tok = fun _ => v⟩)].toAssocList
  init_state := fun _ => True

/-- Wire identity / buffer (`Y = A`). -/
@[drunfold, drcomponents] def wire {A : Type} : StringModule (Signal A) where
  inputs := [(↑"A", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩)].toAssocList
  outputs := [(↑"Y", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩)].toAssocList
  init_state := fun _ => True

/-- 2-way fanout fork (`Y1 = A`, `Y2 = A`). -/
@[drunfold, drcomponents] def fork2 {A : Type} : StringModule (Signal A) where
  inputs := [(↑"A", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩)].toAssocList
  outputs := [(↑"Y1", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩),
              (↑"Y2", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩)].toAssocList
  init_state := fun _ => True

/-- Sink (discards an unused output). -/
@[drunfold, drcomponents] def sink {A : Type} : StringModule Unit where
  inputs := [(↑"A", ⟨Signal A, fun s _ s' => s' = s⟩)].toAssocList
  outputs := ∅
  init_state := fun _ => True

/-- Unary combinational cell (`A → Y`). -/
@[drunfold, drcomponents] def comb1 {A Y : Type} (f : A → Y) : StringModule (Signal A) where
  inputs := [(↑"A", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s⟩)].toAssocList
  outputs := [(↑"Y", ⟨Signal Y, fun s tok s' => s' = s ∧ tok = fun t => f (s t)⟩)].toAssocList
  init_state := fun _ => True

/-- Binary combinational cell (`A, B → Y`). -/
@[drunfold, drcomponents] def comb2 {A B Y : Type} (f : A → B → Y) : StringModule (Signal A × Signal B) where
  inputs := [(↑"A", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s.1⟩),
             (↑"B", ⟨Signal B, fun s tok s' => s' = s ∧ tok = s.2⟩)].toAssocList
  outputs := [(↑"Y", ⟨Signal Y, fun s tok s' => s' = s ∧ tok = fun t => f (s.1 t) (s.2 t)⟩)].toAssocList
  init_state := fun _ => True

/-- Ternary combinational cell (`A, B, S → Y`, e.g., `$mux`). -/
@[drunfold, drcomponents] def comb3 {A B C Y : Type} (f : A → B → C → Y) :
    StringModule (Signal A × Signal B × Signal C) where
  inputs := [(↑"A", ⟨Signal A, fun s tok s' => s' = s ∧ tok = s.1⟩),
             (↑"B", ⟨Signal B, fun s tok s' => s' = s ∧ tok = s.2.1⟩),
             (↑"S", ⟨Signal C, fun s tok s' => s' = s ∧ tok = s.2.2⟩)].toAssocList
  outputs := [(↑"Y", ⟨Signal Y, fun s tok s' =>
                s' = s ∧ tok = fun t => f (s.1 t) (s.2.1 t) (s.2.2 t)⟩)].toAssocList
  init_state := fun _ => True

/-- 1-input synchronous register (`D → Q`, e.g., `$ff`/`$dff`). -/
@[drunfold, drcomponents] def reg1 {S I O : Type} (spec : RegSpec S I O) : StringModule (Signal S × Signal I) where
  inputs := [(↑"D", ⟨Signal I, fun s tok s' => s' = s ∧ tok = s.2⟩)].toAssocList
  outputs := [(↑"Q", ⟨Signal O, fun s tok s' => s' = s ∧ tok = fun t => spec.out (s.1 t)⟩)].toAssocList
  init_state := fun s => spec.init (s.1 0) ∧ ∀ t, s.1 (t + 1) = spec.next (s.1 t) (s.2 t)

/-- 2-input synchronous register (`D`, `p₂` → `Q`, e.g., `$dffe` or `$sdff`). -/
@[drunfold, drcomponents] def reg2 {S I₁ I₂ O : Type} (p₂ : String) (spec : RegSpec S (I₁ × I₂) O) :
    StringModule (Signal S × Signal I₁ × Signal I₂) where
  inputs := [(↑"D", ⟨Signal I₁, fun s tok s' => s' = s ∧ tok = s.2.1⟩),
             (↑p₂,  ⟨Signal I₂, fun s tok s' => s' = s ∧ tok = s.2.2⟩)].toAssocList
  outputs := [(↑"Q", ⟨Signal O, fun s tok s' => s' = s ∧ tok = fun t => spec.out (s.1 t)⟩)].toAssocList
  init_state := fun s =>
    spec.init (s.1 0) ∧ ∀ t, s.1 (t + 1) = spec.next (s.1 t) (s.2.1 t, s.2.2 t)

/-- 3-input synchronous register (`D`, `EN`, `SRST` → `Q`, e.g., `$sdffe`, `$sdffce`). -/
@[drunfold, drcomponents] def reg3 {S I₁ I₂ I₃ O : Type} (spec : RegSpec S (I₁ × I₂ × I₃) O) :
    StringModule (Signal S × Signal I₁ × Signal I₂ × Signal I₃) where
  inputs := [(↑"D",    ⟨Signal I₁, fun s tok s' => s' = s ∧ tok = s.2.1⟩),
             (↑"EN",   ⟨Signal I₂, fun s tok s' => s' = s ∧ tok = s.2.2.1⟩),
             (↑"SRST", ⟨Signal I₃, fun s tok s' => s' = s ∧ tok = s.2.2.2⟩)].toAssocList
  outputs := [(↑"Q", ⟨Signal O, fun s tok s' => s' = s ∧ tok = fun t => spec.out (s.1 t)⟩)].toAssocList
  init_state := fun s =>
    spec.init (s.1 0) ∧ ∀ t, s.1 (t + 1) = spec.next (s.1 t) (s.2.1 t, s.2.2.1 t, s.2.2.2 t)

/-! ### `StatelessIO` Instances for All Primitives -/

/-- Structural predicate: every port relation in a `PortMap` leaves state unchanged. -/
@[simp] def AssocStateless {S : Type _} : PortMap String (RelIO S) → Prop
  | .nil => True
  | .cons _ r tl => (∀ s tok s', r.2 s tok s' → s' = s) ∧ AssocStateless tl

theorem stateless_of_assoc {S : Type _} (m : PortMap String (RelIO S)) (hm : AssocStateless m) :
    ∀ p s v s', (m.getIO p).2 s v s' → s' = s := by
  induction m with
  | nil =>
    intro p s v s' hr
    simp [PortMap.getIO, AssocList.find?, -AssocList.find?_eq] at hr
  | cons k r tl ih =>
    intro p
    by_cases hkp : k = p
    · have hget : PortMap.getIO (AssocList.cons k r tl) p = r := by
        simp [PortMap.getIO, AssocList.find?, hkp, -AssocList.find?_eq]
      apply stateless_of_getIO_eq hget hm.1
    · have hget : PortMap.getIO (AssocList.cons k r tl) p = PortMap.getIO tl p := by
        simp [PortMap.getIO, AssocList.find?, beq_false_of_ne hkp, -AssocList.find?_eq]
      apply stateless_of_getIO_eq hget (ih hm.2 p)

instance statelessIO_const {Y : Type} (v : Y) : StatelessIO (const v) where
  inputs_stateless := stateless_of_assoc _ (by simp [const])
  outputs_stateless := stateless_of_assoc _ (by simp [const])

instance statelessIO_wire {A : Type} : StatelessIO (wire (A := A)) where
  inputs_stateless := stateless_of_assoc _ (by simp [wire])
  outputs_stateless := stateless_of_assoc _ (by simp [wire])

instance statelessIO_fork2 {A : Type} : StatelessIO (fork2 (A := A)) where
  inputs_stateless := stateless_of_assoc _ (by simp [fork2])
  outputs_stateless := stateless_of_assoc _ (by simp [fork2])

instance statelessIO_sink {A : Type} : StatelessIO (sink (A := A)) where
  inputs_stateless := stateless_of_assoc _ (by simp [sink])
  outputs_stateless := stateless_of_assoc _ (by simp [sink])

instance statelessIO_comb1 {A Y : Type} (f : A → Y) : StatelessIO (comb1 f) where
  inputs_stateless := stateless_of_assoc _ (by simp [comb1])
  outputs_stateless := stateless_of_assoc _ (by simp [comb1])

instance statelessIO_comb2 {A B Y : Type} (f : A → B → Y) : StatelessIO (comb2 f) where
  inputs_stateless := stateless_of_assoc _ (by simp [comb2])
  outputs_stateless := stateless_of_assoc _ (by simp [comb2])

instance statelessIO_comb3 {A B C Y : Type} (f : A → B → C → Y) : StatelessIO (comb3 f) where
  inputs_stateless := stateless_of_assoc _ (by simp [comb3])
  outputs_stateless := stateless_of_assoc _ (by simp [comb3])

instance statelessIO_reg1 {S I O : Type} (spec : RegSpec S I O) : StatelessIO (reg1 spec) where
  inputs_stateless := stateless_of_assoc _ (by simp [reg1])
  outputs_stateless := stateless_of_assoc _ (by simp [reg1])

instance statelessIO_reg2 {S I₁ I₂ O : Type} (p₂ : String) (spec : RegSpec S (I₁ × I₂) O) :
    StatelessIO (reg2 p₂ spec) where
  inputs_stateless := stateless_of_assoc _ (by simp [reg2])
  outputs_stateless := stateless_of_assoc _ (by simp [reg2])

instance statelessIO_reg3 {S I₁ I₂ I₃ O : Type} (spec : RegSpec S (I₁ × I₂ × I₃) O) :
    StatelessIO (reg3 spec) where
  inputs_stateless := stateless_of_assoc _ (by simp [reg3])
  outputs_stateless := stateless_of_assoc _ (by simp [reg3])

/-! ## Concrete Yosys RTLIL Cell Modules (Layer 1) -/

@[drunfold, drcomponents] abbrev not_cell (aSigned : Bool) (wA wY : Nat) := comb1 (evalNot aSigned (wA := wA) wY)
@[drunfold, drcomponents] abbrev neg_cell (aSigned : Bool) (wA wY : Nat) := comb1 (evalNeg aSigned (wA := wA) wY)
@[drunfold, drcomponents] abbrev slice_cell (wA lo wY : Nat) := comb1 (evalSlice (wA := wA) lo wY)

@[drunfold, drcomponents] abbrev and_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalAnd aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev or_cell  (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalOr  aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev xor_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalXor aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev add_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalAdd aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev sub_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalSub aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev mul_cell (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalMul aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev eq_cell  (aS bS : Bool) (wA wB wY : Nat) := comb2 (evalEq  aS bS (wA := wA) (wB := wB) wY)
@[drunfold, drcomponents] abbrev concat_cell (wA wB : Nat) := comb2 (evalConcat (wA := wA) (wB := wB))

@[drunfold, drcomponents] abbrev mux_cell (w : Nat) := comb3 (evalMux (w := w))

@[drunfold, drcomponents] abbrev ff_cell (w : Nat) (init : BitVec w → Prop := fun _ => True) :=
  reg1 (ffSpec w init)

@[drunfold, drcomponents] abbrev dffe_cell (w : Nat) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg2 "EN" (dffeSpec w enPol init)

@[drunfold, drcomponents] abbrev sdff_cell (w : Nat) (srstVal : BitVec w) (srstPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg2 "SRST" (sdffSpec w srstVal srstPol init)

@[drunfold, drcomponents] abbrev sdffe_cell (w : Nat) (srstVal : BitVec w)
    (srstPol : Bool := true) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg3 (sdffeSpec w srstVal srstPol enPol init)

@[drunfold, drcomponents] abbrev sdffce_cell (w : Nat) (srstVal : BitVec w)
    (srstPol : Bool := true) (enPol : Bool := true)
    (init : BitVec w → Prop := fun _ => True) :=
  reg3 (sdffceSpec w srstVal srstPol enPol init)

/-! ## Synchronous Memory Cells (`$mem_v2`) -/

/-- State for a 1-write, 1-async-read memory (`WR_ADDR`, `WR_DATA`, `WR_EN`, `RD_ADDR` → `RD_DATA`). -/
structure RamAsyncRdState (aw w : Nat) where
  mem    : Signal (MemArray w)
  wrAddr : BVSignal aw
  wrData : BVSignal w
  wrMask : BVSignal w
  rdAddr : BVSignal aw

/-- 1W1R memory with synchronous masked write and combinational (asynchronous) read. -/
@[drunfold, drcomponents] def ram_async_rd_cell {aw w : Nat} (spec : MemSpec aw w) :
    StringModule (RamAsyncRdState aw w) where
  inputs := [(↑"WR_ADDR", ⟨BVSignal aw, fun s tok s' => s' = s ∧ tok = s.wrAddr⟩),
             (↑"WR_DATA", ⟨BVSignal w,  fun s tok s' => s' = s ∧ tok = s.wrData⟩),
             (↑"WR_EN",   ⟨BVSignal w,  fun s tok s' => s' = s ∧ tok = s.wrMask⟩),
             (↑"RD_ADDR", ⟨BVSignal aw, fun s tok s' => s' = s ∧ tok = s.rdAddr⟩)].toAssocList
  outputs := [(↑"RD_DATA", ⟨BVSignal w, fun s tok s' =>
                s' = s ∧ tok = fun t => s.mem t (s.rdAddr t).toNat⟩)].toAssocList
  init_state := fun s =>
    spec.init (s.mem 0) ∧
    ∀ t, s.mem (t + 1) = memWritePort spec.offset spec.size (s.mem t) (s.wrAddr t) (s.wrData t) (s.wrMask t)

instance statelessIO_ram_async_rd {aw w : Nat} (spec : MemSpec aw w) :
    StatelessIO (ram_async_rd_cell spec) where
  inputs_stateless := stateless_of_assoc _ (by simp [ram_async_rd_cell])
  outputs_stateless := stateless_of_assoc _ (by simp [ram_async_rd_cell])

/-- State for a 1-write, 1-sync-read memory (`WR_ADDR`, `WR_DATA`, `WR_EN`, `RD_ADDR`, `RD_EN` → `RD_DATA`). -/
structure RamSyncRdState (aw w : Nat) where
  mem    : Signal (MemArray w)
  rdData : BVSignal w
  wrAddr : BVSignal aw
  wrData : BVSignal w
  wrMask : BVSignal w
  rdAddr : BVSignal aw
  rdEn   : BVSignal 1

/-- 1W1R memory with synchronous masked write and registered (synchronous) read.
    Matches Yosys `$mem_v2` with `RD_CLK_ENABLE = 1` and optional write-first transparency. -/
@[drunfold, drcomponents] def ram_sync_rd_cell {aw w : Nat} (spec : MemSpec aw w)
    (transparent : Bool := false) (rdInit : BitVec w → Prop := fun _ => True) :
    StringModule (RamSyncRdState aw w) where
  inputs := [(↑"WR_ADDR", ⟨BVSignal aw, fun s tok s' => s' = s ∧ tok = s.wrAddr⟩),
             (↑"WR_DATA", ⟨BVSignal w,  fun s tok s' => s' = s ∧ tok = s.wrData⟩),
             (↑"WR_EN",   ⟨BVSignal w,  fun s tok s' => s' = s ∧ tok = s.wrMask⟩),
             (↑"RD_ADDR", ⟨BVSignal aw, fun s tok s' => s' = s ∧ tok = s.rdAddr⟩),
             (↑"RD_EN",   ⟨BVSignal 1,  fun s tok s' => s' = s ∧ tok = s.rdEn⟩)].toAssocList
  outputs := [(↑"RD_DATA", ⟨BVSignal w, fun s tok s' => s' = s ∧ tok = s.rdData⟩)].toAssocList
  init_state := fun s =>
    spec.init (s.mem 0) ∧ rdInit (s.rdData 0) ∧
    (∀ t, s.mem (t + 1) =
      memWritePort spec.offset spec.size (s.mem t) (s.wrAddr t) (s.wrData t) (s.wrMask t)) ∧
    (∀ t, s.rdData (t + 1) =
      if s.rdEn t == 1#1 then
        (if transparent then s.mem (t + 1) else s.mem t) (s.rdAddr t).toNat
      else s.rdData t)

instance statelessIO_ram_sync_rd {aw w : Nat} (spec : MemSpec aw w)
    (transparent : Bool := false) (rdInit : BitVec w → Prop := fun _ => True) :
    StatelessIO (ram_sync_rd_cell spec transparent rdInit) where
  inputs_stateless := stateless_of_assoc _ (by simp [ram_sync_rd_cell])
  outputs_stateless := stateless_of_assoc _ (by simp [ram_sync_rd_cell])

end Graphiti.RTLIL.Stream
