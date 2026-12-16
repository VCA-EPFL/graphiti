/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Trace
import Graphiti.Projects.RTLIL.KPNSemantics
import Graphiti.Projects.RTLIL.DownliftRV

/-!
# Layer-2 Causal KPN Ready/Valid Downlift (`downliftRV_KPN`)

Connects Graphiti token-level `Module`s directly to **Layer-2 KPN semantics**
(`KPNSemantics.lean`), where each ready/valid wire carries **one token per clock cycle**
over unbounded FIFO queues — completely **causal** (zero prophetic `Nat → ...` signals!)
and natively using Graphiti's own `Module.refines` (`⊑`):

- Every input port `p : T` of `m` expands to KPN ports:
  - inputs  `p_valid : BitVec 1`, `p_data : T` (always enabled / 100% input-receptive)
  - output  `p_ready : BitVec 1`
- Every output port `p : T` of `m` expands to KPN ports:
  - outputs `p_valid : BitVec 1`, `p_data : T`
  - input   `p_ready : BitVec 1` (always enabled / 100% input-receptive)

Internal AXI-causal protocol (prevents deadlock when wired via 3-wire `rvConnect`):
1. `kpnOfferOut`: proactively offers `(out_valid, out_data)` for the current cycle
   **without waiting for `out_ready`**, guarded by `CanOfferOutputs` (immediately rejecting
   invalid output payloads!).
2. `kpnOfferInReady`: offers `in_ready` for the current cycle without waiting for
   `in_valid`/`in_data`.
3. `kpnCommitCycle`: once all cycle inputs (`in_valid`, `in_data`, `out_ready`) arrive,
   steps `cur → cur'` via a Graphiti micro-trace `tr` satisfying `MatchesCycleStep`.

Main theorems:
- `downliftRV_KPN_monotone`: `m₁ ⊑ m₂ → downliftRV_KPN m₁ ⊑ downliftRV_KPN m₂` (native Graphiti `⊑`).
- `downliftRV_KPN_input_total`: every KPN input wire accepts any token unconditionally.
- `kpn_refines_downliftRV_KPN`: single-channel refinement helper for proving concrete KPN
  hardware modules (like `pipe_adder_kpn`) refine `downliftRV_KPN spec`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.DownliftRV

open Graphiti.RTLIL
open Graphiti.RTLIL.KPN

/-! ## Causal KPN Ready/Valid State & AXI-Causal Transitions -/

/-- Dependent single-port queue update helper. -/
def updDepQ {F : InternalPort String → Type}
    (qs : (q : InternalPort String) → List (F q))
    (p : InternalPort String) (v : List (F p)) :
    (q : InternalPort String) → List (F q) :=
  fun q => if h : q = p then h ▸ v else qs q

/-- Plain single-port queue update helper. -/
def updQ {A : Type} (qs : InternalPort String → List A)
    (p : InternalPort String) (v : List A) : InternalPort String → List A :=
  fun q => if q = p then v else qs q

/-- Causal KPN state of the downlifted ready/valid module for `m`:
    current Graphiti state `cur : S`, per-wire FIFO token queues, and at most one
    in-flight cycle offer `(pendOut, pendInR)`. Zero prophecy! -/
structure KPNRVState {S : Type} (m : StringModule S) where
  cur       : S
  inValidQ  : InternalPort String → List (BitVec 1)
  inDataQ   : (p : InternalPort String) → List (m.inputs.getIO p).1
  outReadyQ : InternalPort String → List (BitVec 1)
  inReadyQ  : InternalPort String → List (BitVec 1)
  outValidQ : InternalPort String → List (BitVec 1)
  outDataQ  : (p : InternalPort String) → List (m.outputs.getIO p).1
  pendOut   : Option ((InternalPort String → BitVec 1) ×
                      ((p : InternalPort String) → (m.outputs.getIO p).1))
  pendInR   : Option (InternalPort String → BitVec 1)

/-- AXI-causal soundness guard for proactively offering `(ov, od)` before `out_ready` arrives:
    for EVERY possible downstream `outR` mask, `m` can already emit the corresponding active
    output subset `{q | ov q = 1 ∧ outR q = 1}` with payload `od q` and zero inputs. -/
def CanOfferOutputs {S : Type} (m : StringModule S) (s : S)
    (ov : InternalPort String → BitVec 1)
    (od : (p : InternalPort String) → (m.outputs.getIO p).1) : Prop :=
  ∀ outR : InternalPort String → BitVec 1,
    ∃ s' tr,
      (∀ p, tr.countP (isInputEvent p) = 0) ∧
      (∀ p, tr.countP (isOutputEvent p) =
            if m.outputs.contains p ∧ ov p = 1#1 ∧ outR p = 1#1 then 1 else 0) ∧
      (∀ p v, .output p v ∈ tr → v = ⟨(m.outputs.getIO p).1, od p⟩) ∧
      @star _ _ (Module.state_transition m) ⟨s, m⟩ tr ⟨s', m⟩

/-- Internal rule 1: offer `(out_valid, out_data)` for the current cycle without waiting
    for `out_ready`, guarded by `CanOfferOutputs`. -/
def kpnOfferOut {S : Type} (m : StringModule S) : RelInt (KPNRVState m) :=
  fun st st' =>
    st.pendOut = none ∧
    ∃ ov od,
      CanOfferOutputs m st.cur ov od ∧
      st' = { st with
        outValidQ := fun q => st.outValidQ q ++ [ov q]
        outDataQ  := fun q => st.outDataQ q ++ [od q]
        pendOut   := some (ov, od) }

/-- Internal rule 2: offer `in_ready` for the current cycle without waiting for `in_valid`/`in_data`. -/
def kpnOfferInReady {S : Type} (m : StringModule S) : RelInt (KPNRVState m) :=
  fun st st' =>
    st.pendInR = none ∧
    ∃ ir,
      st' = { st with
        inReadyQ := fun p => st.inReadyQ p ++ [ir p]
        pendInR  := some ir }

/-- Internal rule 3: commit the current cycle once all active input queues have a token
    and both `pendOut` and `pendInR` have been offered, advancing `cur → cur'` via
    a Graphiti micro-trace matching `MatchesCycleStep`. -/
def kpnCommitCycle {S : Type} (m : StringModule S) : RelInt (KPNRVState m) :=
  fun st st' =>
    ∃ (ov : InternalPort String → BitVec 1)
      (od : (p : InternalPort String) → (m.outputs.getIO p).1)
      (ir : InternalPort String → BitVec 1)
      (iv : InternalPort String → BitVec 1)
      (id : (p : InternalPort String) → (m.inputs.getIO p).1)
      (or_ : InternalPort String → BitVec 1)
      (ivRest : InternalPort String → List (BitVec 1))
      (idRest : (p : InternalPort String) → List (m.inputs.getIO p).1)
      (orRest : InternalPort String → List (BitVec 1))
      (cur' : S) (tr : Trace String),
      st.pendOut = some (ov, od) ∧
      st.pendInR = some ir ∧
      (∀ p, m.inputs.contains p →
        st.inValidQ p = iv p :: ivRest p ∧ st.inDataQ p = id p :: idRest p) ∧
      (∀ q, m.outputs.contains q → st.outReadyQ q = or_ q :: orRest q) ∧
      MatchesCycleStep m iv ir id ov or_ od tr ∧
      @star _ _ (Module.state_transition m) ⟨st.cur, m⟩ tr ⟨cur', m⟩ ∧
      st' = { st with
        cur       := cur'
        inValidQ  := fun p => if m.inputs.contains p then ivRest p else st.inValidQ p
        inDataQ   := fun p => if m.inputs.contains p then idRest p else st.inDataQ p
        outReadyQ := fun q => if m.outputs.contains q then orRest q else st.outReadyQ q
        pendOut   := none
        pendInR   := none }

/-- Downlift any Graphiti `StringModule S` into a causal Layer-2 KPN Ready/Valid
    `StringModule (KPNRVState m)` with per-cycle token queues and native Graphiti `⊑`. -/
def downliftRV_KPN {S : Type} (m : StringModule S) : StringModule (KPNRVState m) where
  inputs :=
    (mapPortEntries rvValidPort
      (fun p => ⟨BitVec 1, fun st v st' =>
        st' = { st with inValidQ := updQ st.inValidQ p (st.inValidQ p ++ [v]) }⟩) m.inputs) ++
    (mapPortEntries rvDataPort
      (fun p => ⟨(m.inputs.getIO p).1, fun st v st' =>
        st' = { st with inDataQ := updDepQ st.inDataQ p (st.inDataQ p ++ [v]) }⟩) m.inputs) ++
    (mapPortEntries rvReadyPort
      (fun p => ⟨BitVec 1, fun st v st' =>
        st' = { st with outReadyQ := updQ st.outReadyQ p (st.outReadyQ p ++ [v]) }⟩) m.outputs)
  outputs :=
    (mapPortEntries rvReadyPort
      (fun p => ⟨BitVec 1, fun st v st' =>
        ∃ rest, st.inReadyQ p = v :: rest ∧
          st' = { st with inReadyQ := updQ st.inReadyQ p rest }⟩) m.inputs) ++
    (mapPortEntries rvValidPort
      (fun p => ⟨BitVec 1, fun st v st' =>
        ∃ rest, st.outValidQ p = v :: rest ∧
          st' = { st with outValidQ := updQ st.outValidQ p rest }⟩) m.outputs) ++
    (mapPortEntries rvDataPort
      (fun p => ⟨(m.outputs.getIO p).1, fun st v st' =>
        ∃ rest, st.outDataQ p = v :: rest ∧
          st' = { st with outDataQ := updDepQ st.outDataQ p rest }⟩) m.outputs)
  internals := [kpnOfferOut m, kpnOfferInReady m, kpnCommitCycle m]
  init_state := fun st =>
    m.init_state st.cur ∧
    (∀ p, st.inValidQ p = [] ∧ st.inDataQ p = [] ∧ st.inReadyQ p = []) ∧
    (∀ q, st.outValidQ q = [] ∧ st.outDataQ q = [] ∧ st.outReadyQ q = []) ∧
    st.pendOut = none ∧ st.pendInR = none

/-! ## Port Lookup Lemmas for `downliftRV_KPN` -/

private theorem append_find?_eq' {α β : Type _} [DecidableEq α]
    (a b : AssocList α β) (k : α) :
    (a ++ b).find? k = (a.find? k).or (b.find? k) := by
  cases ha : a.find? k with
  | some v => rw [AssocList.append_find_left ha]; rfl
  | none => rw [AssocList.append_find_right _ _ ha]; rfl

private theorem option_map_fst_ite' {S : Type} (b : Bool) (T : Type) (r : S → T → S → Prop) :
    Option.map Sigma.fst (if b then some (⟨T, r⟩ : RelIO S) else none) =
      if b then some T else none := by
  cases b <;> rfl

theorem downliftRV_KPN_inputs_find?_valid {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).inputs.find? (rvValidPort p) =
      if m.inputs.contains p then
        some ⟨BitVec 1, fun st v st' =>
          st' = { st with inValidQ := updQ st.inValidQ p (st.inValidQ p ++ [v]) }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_hit rvValidPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort p k h.symm),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort p k h.symm)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_KPN_inputs_find?_data {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).inputs.find? (rvDataPort p) =
      if m.inputs.contains p then
        some ⟨(m.inputs.getIO p).1, fun st v st' =>
          st' = { st with inDataQ := updDepQ st.inDataQ p (st.inDataQ p ++ [v]) }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort k p h),
      find?_mapPortEntries_hit rvDataPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort k p h)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_KPN_inputs_find?_ready {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).inputs.find? (rvReadyPort p) =
      if m.outputs.contains p then
        some ⟨BitVec 1, fun st v st' =>
          st' = { st with outReadyQ := updQ st.outReadyQ p (st.outReadyQ p ++ [v]) }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort p k h.symm),
      find?_mapPortEntries_hit rvReadyPort_inj]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_KPN_inputs_find?_other {S : Type} (m : StringModule S) (q : InternalPort String)
    (hv : ∀ p, rvValidPort p ≠ q) (hd : ∀ p, rvDataPort p ≠ q) (hr : ∀ p, rvReadyPort p ≠ q) :
    (downliftRV_KPN m).inputs.find? q = none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ hv,
      find?_mapPortEntries_disj _ _ _ hd,
      find?_mapPortEntries_disj _ _ _ hr]
  rfl

theorem downliftRV_KPN_outputs_find?_ready {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).outputs.find? (rvReadyPort p) =
      if m.inputs.contains p then
        some ⟨BitVec 1, fun st v st' =>
          ∃ rest, st.inReadyQ p = v :: rest ∧
            st' = { st with inReadyQ := updQ st.inReadyQ p rest }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_hit rvReadyPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort p k h.symm)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_KPN_outputs_find?_valid {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).outputs.find? (rvValidPort p) =
      if m.outputs.contains p then
        some ⟨BitVec 1, fun st v st' =>
          ∃ rest, st.outValidQ p = v :: rest ∧
            st' = { st with outValidQ := updQ st.outValidQ p rest }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort p k h.symm),
      find?_mapPortEntries_hit rvValidPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort p k h.symm)]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_KPN_outputs_find?_data {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV_KPN m).outputs.find? (rvDataPort p) =
      if m.outputs.contains p then
        some ⟨(m.outputs.getIO p).1, fun st v st' =>
          ∃ rest, st.outDataQ p = v :: rest ∧
            st' = { st with outDataQ := updDepQ st.outDataQ p rest }⟩
      else none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort k p h),
      find?_mapPortEntries_hit rvDataPort_inj]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_KPN_outputs_find?_other {S : Type} (m : StringModule S) (q : InternalPort String)
    (hv : ∀ p, rvValidPort p ≠ q) (hd : ∀ p, rvDataPort p ≠ q) (hr : ∀ p, rvReadyPort p ≠ q) :
    (downliftRV_KPN m).outputs.find? q = none := by
  dsimp only [downliftRV_KPN]
  rw [append_find?_eq', append_find?_eq',
      find?_mapPortEntries_disj _ _ _ hr,
      find?_mapPortEntries_disj _ _ _ hv,
      find?_mapPortEntries_disj _ _ _ hd]
  rfl

private theorem kpn_getIO_of_find?_some {S : Type} {pm : PortMap String (RelIO S)}
    {p : InternalPort String} {r : RelIO S} (h : pm.find? p = some r) :
    pm.getIO p = r := by
  rw [PortMap.getIO, h]; rfl

private theorem kpn_getIO_of_find?_none {S : Type} {pm : PortMap String (RelIO S)}
    {p : InternalPort String} (h : pm.find? p = none) :
    pm.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  rw [PortMap.getIO, h]; rfl

/-! ## Theorem 1: Input-Totality (Causal Receptivity) of `downliftRV_KPN` -/

/-- Every input wire of `downliftRV_KPN m` (`p_valid`, `p_data`, `q_ready`) unconditionally
    accepts any token `v` from every state `st`. -/
theorem downliftRV_KPN_input_total {S : Type} (m : StringModule S) (st : KPNRVState m)
    (ident : InternalPort String) (hc : (downliftRV_KPN m).inputs.contains ident)
    (v : ((downliftRV_KPN m).inputs.getIO ident).1) :
    ∃ st', ((downliftRV_KPN m).inputs.getIO ident).2 st v st' := by
  rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
  · have hcp : m.inputs.contains p := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_KPN_inputs_find?_valid] at hc
      cases h : m.inputs.contains p
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hc
      · rfl
    have hg := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_valid, if_pos hcp])
    simp only [PortMap.rw_rule_execution hg]; refine ⟨_, rfl⟩
  · have hcp : m.inputs.contains p := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_KPN_inputs_find?_data] at hc
      cases h : m.inputs.contains p
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hc
      · rfl
    have hg := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_data, if_pos hcp])
    simp only [PortMap.rw_rule_execution hg]; refine ⟨_, rfl⟩
  · have hcp : m.outputs.contains p := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_KPN_inputs_find?_ready] at hc
      cases h : m.outputs.contains p
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Option.isSome_none] at hc
      · rfl
    have hg := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_ready, if_pos hcp])
    simp only [PortMap.rw_rule_execution hg]; refine ⟨_, rfl⟩
  · rw [← AssocList.contains_find?_isSome_iff, downliftRV_KPN_inputs_find?_other _ _ hv hd hr] at hc
    simp at hc

/-! ## Theorem 2: Functoriality / Monotonicity in Native Graphiti `⊑` -/

/-- `downliftRV_KPN` preserves `MatchInterface` unconditionally. -/
instance matchInterface_downliftRV_KPN {S₁ S₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂}
    [mm : MatchInterface m₁ m₂] :
    MatchInterface (downliftRV_KPN m₁) (downliftRV_KPN m₂) := by
  apply MatchInterface_simpler <;> intro ident
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · rw [downliftRV_KPN_inputs_find?_valid, downliftRV_KPN_inputs_find?_valid,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_KPN_inputs_find?_data, downliftRV_KPN_inputs_find?_data,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂)),
          mm.input_types p]
    · rw [downliftRV_KPN_inputs_find?_ready, downliftRV_KPN_inputs_find?_ready,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_KPN_inputs_find?_other _ _ hv hd hr,
          downliftRV_KPN_inputs_find?_other _ _ hv hd hr]; rfl
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · rw [downliftRV_KPN_outputs_find?_valid, downliftRV_KPN_outputs_find?_valid,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_KPN_outputs_find?_data, downliftRV_KPN_outputs_find?_data,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂)),
          mm.output_types p]
    · rw [downliftRV_KPN_outputs_find?_ready, downliftRV_KPN_outputs_find?_ready,
          option_map_fst_ite', option_map_fst_ite',
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_KPN_outputs_find?_other _ _ hv hd hr,
          downliftRV_KPN_outputs_find?_other _ _ hv hd hr]; rfl

private theorem sigma_cast_val {T₁ T₂ : Type} (h : T₁ = T₂) (v : T₁) :
    (⟨T₁, v⟩ : Σ T, T) = ⟨T₂, cast h v⟩ := by
  subst h; rfl

private theorem cast_list_append {T₁ T₂ : Type} (h : T₁ = T₂) (l : List T₁) (v : T₁) :
    cast (congrArg List h) (l ++ [v]) = cast (congrArg List h) l ++ [cast h v] := by
  subst h; rfl

private theorem cast_list_cons {T₁ T₂ : Type} (h : T₁ = T₂) (v : T₁) (tl : List T₁) :
    cast (congrArg List h) (v :: tl) = cast h v :: cast (congrArg List h) tl := by
  subst h; rfl

private theorem cast_list_nil {T₁ T₂ : Type} (h : T₁ = T₂) :
    cast (congrArg List h) ([] : List T₁) = [] := by
  subst h; rfl

private theorem cast_eq_mp_val {T₁ T₂ : Type} (h : T₁ = T₂) (v : T₁) :
    h.mp v = cast h v := rfl

private theorem kpn_in_step_of_eq {S₁ S₂ T₁ T₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {ident : InternalPort String}
    {r₁ : S₁ → T₁ → S₁ → Prop} {r₂ : S₂ → T₂ → S₂ → Prop}
    {s₁ s₁' : S₁} {s₂ s₂' : S₂} {v : (m₁.inputs.getIO ident).1}
    (hg1 : m₁.inputs.getIO ident = ⟨T₁, r₁⟩)
    (hg2 : m₂.inputs.getIO ident = ⟨T₂, r₂⟩)
    (hTy : (m₁.inputs.getIO ident).1 = (m₂.inputs.getIO ident).1)
    (hT : T₁ = T₂)
    (hstep : r₁ s₁ (cast (congrArg Sigma.fst hg1) v) s₁' →
             r₂ s₂ (cast hT (cast (congrArg Sigma.fst hg1) v)) s₂')
    (hr : (m₁.inputs.getIO ident).2 s₁ v s₁') :
    (m₂.inputs.getIO ident).2 s₂ (hTy.mp v) s₂' := by
  rw [PortMap.rw_rule_execution hg1] at hr
  rw [PortMap.rw_rule_execution hg2]
  have h1 : (congrArg Sigma.fst hg1).mp v = cast (congrArg Sigma.fst hg1) v := rfl
  rw [h1] at hr
  have h2 := hstep hr
  have hcast : (congrArg Sigma.fst hg2).mp (hTy.mp v) = cast hT (cast (congrArg Sigma.fst hg1) v) := by
    simp only [eq_mp_eq_cast, cast_cast]
  rw [hcast]; assumption

private theorem kpn_out_step_of_eq {S₁ S₂ T₁ T₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {ident : InternalPort String}
    {r₁ : S₁ → T₁ → S₁ → Prop} {r₂ : S₂ → T₂ → S₂ → Prop}
    {s₁ s₁' : S₁} {s₂ s₂' : S₂} {v : (m₁.outputs.getIO ident).1}
    (hg1 : m₁.outputs.getIO ident = ⟨T₁, r₁⟩)
    (hg2 : m₂.outputs.getIO ident = ⟨T₂, r₂⟩)
    (hTy : (m₁.outputs.getIO ident).1 = (m₂.outputs.getIO ident).1)
    (hT : T₁ = T₂)
    (hstep : r₁ s₁ (cast (congrArg Sigma.fst hg1) v) s₁' →
             r₂ s₂ (cast hT (cast (congrArg Sigma.fst hg1) v)) s₂')
    (hr : (m₁.outputs.getIO ident).2 s₁ v s₁') :
    (m₂.outputs.getIO ident).2 s₂ (hTy.mp v) s₂' := by
  rw [PortMap.rw_rule_execution hg1] at hr
  rw [PortMap.rw_rule_execution hg2]
  have h1 : (congrArg Sigma.fst hg1).mp v = cast (congrArg Sigma.fst hg1) v := rfl
  rw [h1] at hr
  have h2 := hstep hr
  have hcast : (congrArg Sigma.fst hg2).mp (hTy.mp v) = cast hT (cast (congrArg Sigma.fst hg1) v) := by
    simp only [eq_mp_eq_cast, cast_cast]
  rw [hcast]; assumption

/-- **Main Layer-2 Functoriality Theorem (Native Graphiti `⊑`):**
    Any token-level Graphiti refinement `m₁ ⊑ m₂` downlifts automatically to a causal KPN
    ready/valid Graphiti refinement `downliftRV_KPN m₁ ⊑ downliftRV_KPN m₂`. -/
theorem downliftRV_KPN_monotone {S₁ S₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂}
    (hRef : m₁ ⊑ m₂) :
    downliftRV_KPN m₁ ⊑ downliftRV_KPN m₂ := by
  obtain ⟨mm, φ, hφ_step, hφ_init⟩ := hRef
  haveI : MatchInterface (downliftRV_KPN m₁) (downliftRV_KPN m₂) := matchInterface_downliftRV_KPN (mm := mm)
  let castOutF : ((p : InternalPort String) → (m₁.outputs.getIO p).1) →
                 ((p : InternalPort String) → (m₂.outputs.getIO p).1) :=
    fun f p => cast (mm.output_types p) (f p)
  let Ψ : KPNRVState m₁ → KPNRVState m₂ → Prop := fun st₁ st₂ =>
    φ st₁.cur st₂.cur ∧
    st₂.inValidQ  = st₁.inValidQ ∧
    (∀ p, st₂.inDataQ p = cast (congrArg List (mm.input_types p)) (st₁.inDataQ p)) ∧
    st₂.outReadyQ = st₁.outReadyQ ∧
    st₂.inReadyQ  = st₁.inReadyQ ∧
    st₂.outValidQ = st₁.outValidQ ∧
    (∀ p, st₂.outDataQ p = cast (congrArg List (mm.output_types p)) (st₁.outDataQ p)) ∧
    st₂.pendOut   = st₁.pendOut.map (fun kv => (kv.1, castOutF kv.2)) ∧
    st₂.pendInR   = st₁.pendInR
  have hInC  : ∀ p, m₁.inputs.contains p  = m₂.inputs.contains p :=
    fun p => Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))
  have hOutC : ∀ p, m₁.outputs.contains p = m₂.outputs.contains p :=
    fun p => Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))
  refine ⟨matchInterface_downliftRV_KPN (mm := mm), Ψ, ?_, ?_⟩
  · intro st₁ st₂ hΨ
    obtain ⟨hφ, hIV, hID, hOR, hIR, hOV, hOD, hPO, hPI⟩ := hΨ
    refine ⟨?_, ?_, ?_⟩
    -- 1. Input rules: 0 internal steps on `downliftRV_KPN m₂`
    · intro ident st₁' v hr
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hrr⟩
      · by_cases hc : m₁.inputs.contains p
        · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
          have hg1 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_valid, if_pos hc])
          have hg2 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_valid, if_pos hc₂])
          let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
          have hst₁' : st₁' = { st₁ with inValidQ := updQ st₁.inValidQ p (st₁.inValidQ p ++ [v0]) } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          let st₂' : KPNRVState m₂ := { st₂ with inValidQ := updQ st₂.inValidQ p (st₂.inValidQ p ++ [v0]) }
          refine ⟨st₂', st₂', ?_, .done _, ?_⟩
          · apply kpn_in_step_of_eq hg1 hg2 _ rfl (fun _ => rfl) hr
          · subst hst₁'; refine ⟨hφ, by simp [st₂', hIV], hID, hOR, hIR, hOV, hOD, hPO, hPI⟩
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_inputs_find?_valid, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · by_cases hc : m₁.inputs.contains p
        · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
          have hg1 : (downliftRV_KPN m₁).inputs.getIO (rvDataPort p) =
              ⟨(m₁.inputs.getIO p).1, fun st v st' =>
                st' = { st with inDataQ := updDepQ st.inDataQ p (st.inDataQ p ++ [v]) }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_data, if_pos hc])
          have hg2 : (downliftRV_KPN m₂).inputs.getIO (rvDataPort p) =
              ⟨(m₂.inputs.getIO p).1, fun st v st' =>
                st' = { st with inDataQ := updDepQ st.inDataQ p (st.inDataQ p ++ [v]) }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_data, if_pos hc₂])
          have hg1Ty : ((downliftRV_KPN m₁).inputs.getIO (rvDataPort p)).1 = (m₁.inputs.getIO p).1 :=
            congrArg Sigma.fst hg1
          let v0 : (m₁.inputs.getIO p).1 := cast hg1Ty v
          have hst₁' : st₁' = { st₁ with inDataQ := updDepQ st₁.inDataQ p (st₁.inDataQ p ++ [v0]) } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          let st₂' : KPNRVState m₂ :=
            { st₂ with inDataQ := updDepQ st₂.inDataQ p (st₂.inDataQ p ++ [cast (mm.input_types p) v0]) }
          refine ⟨st₂', st₂', ?_, .done _, ?_⟩
          · apply kpn_in_step_of_eq hg1 hg2 _ (mm.input_types p) (fun _ => rfl) hr
          · subst hst₁'
            refine ⟨hφ, hIV, ?_, hOR, hIR, hOV, hOD, hPO, hPI⟩
            intro q
            by_cases hqp : q = p
            · subst hqp
              simp only [st₂', updDepQ, ↓reduceDIte, hID q]
              rw [cast_list_append]
            · simp only [st₂', updDepQ, dif_neg hqp, hID q]
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_inputs_find?_data, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · by_cases hc : m₁.outputs.contains p
        · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
          have hg1 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_ready, if_pos hc])
          have hg2 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_ready, if_pos hc₂])
          let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
          have hst₁' : st₁' = { st₁ with outReadyQ := updQ st₁.outReadyQ p (st₁.outReadyQ p ++ [v0]) } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          let st₂' : KPNRVState m₂ := { st₂ with outReadyQ := updQ st₂.outReadyQ p (st₂.outReadyQ p ++ [v0]) }
          refine ⟨st₂', st₂', ?_, .done _, ?_⟩
          · apply kpn_in_step_of_eq hg1 hg2 _ rfl (fun _ => rfl) hr
          · subst hst₁'; refine ⟨hφ, hIV, hID, by simp [st₂', hOR], hIR, hOV, hOD, hPO, hPI⟩
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_inputs_find?_ready, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · exfalso
        have hg1 := kpn_getIO_of_find?_none (downliftRV_KPN_inputs_find?_other m₁ ident hv hd hrr)
        rw [PortMap.rw_rule_execution hg1] at hr; cases hr
    -- 2. Output rules: 0 internal steps on `downliftRV_KPN m₂`
    · intro ident st₁' v hr
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hrr⟩
      · by_cases hc : m₁.outputs.contains p
        · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
          have hg1 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_valid, if_pos hc])
          have hg2 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_valid, if_pos hc₂])
          let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
          have hst₁' : ∃ rest, st₁.outValidQ p = v0 :: rest ∧
              st₁' = { st₁ with outValidQ := updQ st₁.outValidQ p rest } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          obtain ⟨rest, hq, rfl⟩ := hst₁'
          let st₂' : KPNRVState m₂ := { st₂ with outValidQ := updQ st₂.outValidQ p rest }
          refine ⟨st₂, st₂', .done _, ?_, ?_⟩
          · apply kpn_out_step_of_eq hg1 hg2 _ rfl (fun _ => ⟨rest, by simpa [hOV] using hq, rfl⟩) hr
          · refine ⟨hφ, hIV, hID, hOR, hIR, by simp [st₂', hOV], hOD, hPO, hPI⟩
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_outputs_find?_valid, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · by_cases hc : m₁.outputs.contains p
        · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
          have hg1 : (downliftRV_KPN m₁).outputs.getIO (rvDataPort p) =
              ⟨(m₁.outputs.getIO p).1, fun st v st' =>
                ∃ rest, st.outDataQ p = v :: rest ∧
                  st' = { st with outDataQ := updDepQ st.outDataQ p rest }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_data, if_pos hc])
          have hg2 : (downliftRV_KPN m₂).outputs.getIO (rvDataPort p) =
              ⟨(m₂.outputs.getIO p).1, fun st v st' =>
                ∃ rest, st.outDataQ p = v :: rest ∧
                  st' = { st with outDataQ := updDepQ st.outDataQ p rest }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_data, if_pos hc₂])
          have hg1Ty : ((downliftRV_KPN m₁).outputs.getIO (rvDataPort p)).1 = (m₁.outputs.getIO p).1 :=
            congrArg Sigma.fst hg1
          let v0 : (m₁.outputs.getIO p).1 := cast hg1Ty v
          have hst₁' : ∃ rest, st₁.outDataQ p = v0 :: rest ∧
              st₁' = { st₁ with outDataQ := updDepQ st₁.outDataQ p rest } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          obtain ⟨rest, hq, rfl⟩ := hst₁'
          let rest₂ : List (m₂.outputs.getIO p).1 := cast (congrArg List (mm.output_types p)) rest
          let st₂' : KPNRVState m₂ := { st₂ with outDataQ := updDepQ st₂.outDataQ p rest₂ }
          refine ⟨st₂, st₂', .done _, ?_, ?_⟩
          · apply kpn_out_step_of_eq hg1 hg2 _ (mm.output_types p)
              (fun _ => ⟨rest₂, by rw [hOD p, hq, cast_list_cons], rfl⟩) hr
          · refine ⟨hφ, hIV, hID, hOR, hIR, hOV, ?_, hPO, hPI⟩
            intro q
            by_cases hqp : q = p
            · subst hqp; simp [st₂', rest₂, updDepQ]
            · simp [st₂', updDepQ, dif_neg hqp, hOD q]
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_outputs_find?_data, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · by_cases hc : m₁.inputs.contains p
        · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
          have hg1 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_ready, if_pos hc])
          have hg2 := kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_ready, if_pos hc₂])
          let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
          have hst₁' : ∃ rest, st₁.inReadyQ p = v0 :: rest ∧
              st₁' = { st₁ with inReadyQ := updQ st₁.inReadyQ p rest } := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          obtain ⟨rest, hq, rfl⟩ := hst₁'
          let st₂' : KPNRVState m₂ := { st₂ with inReadyQ := updQ st₂.inReadyQ p rest }
          refine ⟨st₂, st₂', .done _, ?_, ?_⟩
          · apply kpn_out_step_of_eq hg1 hg2 _ rfl (fun _ => ⟨rest, by simpa [hIR] using hq, rfl⟩) hr
          · refine ⟨hφ, hIV, hID, hOR, by simp [st₂', hIR], hOV, hOD, hPO, hPI⟩
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (by rw [downliftRV_KPN_outputs_find?_ready, if_neg hc])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
      · exfalso
        have hg1 := kpn_getIO_of_find?_none (downliftRV_KPN_outputs_find?_other m₁ ident hv hd hrr)
        rw [PortMap.rw_rule_execution hg1] at hr; cases hr
    -- 3. Internal rules: 1-to-1 matching (`offerOut`, `offerInReady`, `commitCycle`)
    · intro rule st₁' hmem hrule
      simp only [downliftRV_KPN, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · -- `kpnOfferOut`
        obtain ⟨hpNone, ov, od, hCan, rfl⟩ := hrule
        have hCan₂ : CanOfferOutputs m₂ st₂.cur ov (castOutF od) := by
          intro outR
          obtain ⟨s₁', tr, hCIn, hCOut, hVOut, hStar₁⟩ := hCan outR
          obtain ⟨⟨s₂', m₂'⟩, hStar₂, _⟩ :=
            Module.refines_implies_star_preservation m₁ m₂ hφ_step ⟨st₁.cur, m₁⟩ st₂.cur
              ⟨s₁', m₁⟩ tr hStar₁ rfl hφ
          have hmEq : m₂' = m₂ := Module.steps_preserve_mod m₂ hStar₂
          subst m₂'
          refine ⟨s₂', tr, hCIn, ?_, ?_, hStar₂⟩
          · intro p; rw [hCOut p]; simp only [hOutC p]
          · intro p v hIn; rw [hVOut p v hIn]; apply sigma_cast_val (mm.output_types p) (od p)
        let st₂' : KPNRVState m₂ := { st₂ with
          outValidQ := fun q => st₂.outValidQ q ++ [ov q]
          outDataQ  := fun q => st₂.outDataQ q ++ [castOutF od q]
          pendOut   := some (ov, castOutF od) }
        refine ⟨st₂', ?_, hφ, hIV, hID, hOR, hIR, by simp [st₂', hOV], ?_, rfl, hPI⟩
        · apply existSR_single_step (downliftRV_KPN m₂).internals _ _ (kpnOfferOut m₂)
            (by simp [downliftRV_KPN])
          refine ⟨by simp [hPO, hpNone], ov, castOutF od, hCan₂, rfl⟩
        · intro p; simp only [st₂', hOD p, castOutF]; rw [cast_list_append]
      · -- `kpnOfferInReady`
        obtain ⟨hpNone, ir, rfl⟩ := hrule
        let st₂' : KPNRVState m₂ := { st₂ with
          inReadyQ := fun p => st₂.inReadyQ p ++ [ir p]
          pendInR  := some ir }
        refine ⟨st₂', ?_, hφ, hIV, hID, hOR, by simp [st₂', hIR], hOV, hOD, hPO, rfl⟩
        apply existSR_single_step (downliftRV_KPN m₂).internals _ _ (kpnOfferInReady m₂)
          (by simp [downliftRV_KPN])
        refine ⟨by simp [hPI, hpNone], ir, rfl⟩
      · -- `kpnCommitCycle`
        obtain ⟨ov, od, ir, iv, id, or_, ivRest, idRest, orRest, cur₁', tr,
                hPO1, hPI1, hInQ, hOutQ, hMatch, hStar₁, rfl⟩ := hrule
        obtain ⟨⟨cur₂', m₂'⟩, hStar₂, hφ'⟩ :=
          Module.refines_implies_star_preservation m₁ m₂ hφ_step ⟨st₁.cur, m₁⟩ st₂.cur
            ⟨cur₁', m₁⟩ tr hStar₁ rfl hφ
        have hmEq : m₂' = m₂ := Module.steps_preserve_mod m₂ hStar₂
        subst m₂'
        let id₂ : (p : InternalPort String) → (m₂.inputs.getIO p).1 :=
          fun p => cast (mm.input_types p) (id p)
        let idRest₂ : (p : InternalPort String) → List (m₂.inputs.getIO p).1 :=
          fun p => cast (congrArg List (mm.input_types p)) (idRest p)
        let st₂' : KPNRVState m₂ := { st₂ with
          cur       := cur₂'
          inValidQ  := fun p => if m₂.inputs.contains p then ivRest p else st₂.inValidQ p
          inDataQ   := fun p => if m₂.inputs.contains p then idRest₂ p else st₂.inDataQ p
          outReadyQ := fun q => if m₂.outputs.contains q then orRest q else st₂.outReadyQ q
          pendOut   := none
          pendInR   := none }
        refine ⟨st₂', ?_, hφ', ?_, ?_, ?_, hIR, hOV, hOD, rfl, rfl⟩
        · apply existSR_single_step (downliftRV_KPN m₂).internals _ _ (kpnCommitCycle m₂)
            (by simp [downliftRV_KPN])
          refine ⟨ov, castOutF od, ir, iv, id₂, or_, ivRest, idRest₂, orRest, cur₂', tr,
                  by simp [hPO, hPO1], by simp [hPI, hPI1], ?_, ?_, ?_, hStar₂, rfl⟩
          · intro p hcp₂
            have hcp₁ : m₁.inputs.contains p := hInC p ▸ hcp₂
            obtain ⟨hvq, hdq⟩ := hInQ p hcp₁
            refine ⟨by simpa [hIV] using hvq, ?_⟩
            rw [hID p, hdq, cast_list_cons]
          · intro q hcq₂
            have hcq₁ : m₁.outputs.contains q := hOutC q ▸ hcq₂
            simpa [hOR] using hOutQ q hcq₁
          · obtain ⟨hCIn, hCOut, hVIn, hVOut⟩ := hMatch
            refine ⟨?_, ?_, ?_, ?_⟩
            · intro p; rw [hCIn p]; simp only [hInC p]
            · intro p; rw [hCOut p]; simp only [hOutC p]
            · intro p v hIn; rw [hVIn p v hIn]; apply sigma_cast_val (mm.input_types p) (id p)
            · intro p v hIn; rw [hVOut p v hIn]; apply sigma_cast_val (mm.output_types p) (od p)
        · funext p; simp only [st₂', hInC p, hIV]
        · intro p; simp only [st₂', idRest₂, hInC p, hID p]; cases m₂.inputs.contains p <;> rfl
        · funext q; simp only [st₂', hOutC q, hOR]
  -- 4. Initial states
  · intro st₁ ⟨hInit₁, hQIn, hQOut, hPO, hPI⟩
    obtain ⟨s₂, hInit₂, hφ₀⟩ := hφ_init st₁.cur hInit₁
    let st₂ : KPNRVState m₂ := {
      cur       := s₂
      inValidQ  := fun _ => []
      inDataQ   := fun _ => []
      outReadyQ := fun _ => []
      inReadyQ  := fun _ => []
      outValidQ := fun _ => []
      outDataQ  := fun _ => []
      pendOut   := none
      pendInR   := none
    }
    refine ⟨st₂, ⟨hInit₂, by simp [st₂], by simp [st₂], rfl, rfl⟩,
            hφ₀, ?_, ?_, ?_, ?_, ?_, ?_, by simp [st₂, hPO], by simp [st₂, hPI]⟩
    · funext p; simp [st₂, (hQIn p).1]
    · intro p; dsimp only [st₂]; rw [(hQIn p).2.1, cast_list_nil (mm.input_types p)]
    · funext q; simp [st₂, (hQOut q).2.2]
    · funext p; simp [st₂, (hQIn p).2.2]
    · funext q; simp [st₂, (hQOut q).1]
    · intro p; dsimp only [st₂]; rw [(hQOut p).2.1, cast_list_nil (mm.output_types p)]

/-! ## Single-Channel KPN Refinement Helper (`kpn_refines_downliftRV_KPN`) -/

private theorem assoc_find?_cons' {α β : Type _} [BEq α] (k q : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).find? q = if k == q then some v else tl.find? q := by
  cases h : (k == q) <;> simp [AssocList.find?, h, -AssocList.find?_eq]

private theorem assoc_contains_cons' {α β : Type _} [BEq α] (k p : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).contains p = ((k == p) || tl.contains p) := by
  simp [AssocList.contains, AssocList.any]

private theorem find?_three' {α β : Type _} [DecidableEq α]
    (k₁ k₂ k₃ q : α) (v₁ v₂ v₃ : β) :
    ([(k₁, v₁), (k₂, v₂), (k₃, v₃)].toAssocList).find? q =
      if k₁ = q then some v₁
      else if k₂ = q then some v₂
      else if k₃ = q then some v₃
      else none := by
  dsimp only [List.toAssocList]
  rw [assoc_find?_cons']
  by_cases h1 : k₁ = q
  · subst h1; simp
  · rw [beq_false_of_ne h1, if_neg h1, if_neg (by decide), assoc_find?_cons']
    by_cases h2 : k₂ = q
    · subst h2; simp
    · rw [beq_false_of_ne h2, if_neg h2, if_neg (by decide), assoc_find?_cons']
      by_cases h3 : k₃ = q
      · subst h3; simp
      · rw [beq_false_of_ne h3, if_neg h3, if_neg (by decide)]; rfl

/-- Single-channel helper for proving `CanOfferOutputs` on a 1-output Graphiti spec:
    if `ov outName = 1#1` implies `spec` can immediately emit `od outName` on `outName`
    (with zero inputs), then `CanOfferOutputs` holds for every downstream `outR`. -/
theorem kpn_single_canOfferOutputs {OutT S : Type}
    (spec : StringModule S) {outName : InternalPort String} {outRel : S → OutT → S → Prop}
    (hSpecOut : spec.outputs = [(outName, ⟨OutT, outRel⟩)].toAssocList)
    (cur : S) (ov : InternalPort String → BitVec 1)
    (od : (p : InternalPort String) → (spec.outputs.getIO p).1)
    (hEmit : ov outName = 1#1 →
      ∃ s', (spec.outputs.getIO outName).2 cur (od outName) s') :
    CanOfferOutputs spec cur ov od := by
  have hOutContains : ∀ p, spec.outputs.contains p = (p == outName) := by
    intro p; rw [hSpecOut]; dsimp only [List.toAssocList]; rw [assoc_contains_cons']
    have hNil : (AssocList.nil : AssocList (InternalPort String) (RelIO S)).contains p = false := rfl
    rw [hNil, Bool.or_false]; by_cases h : p = outName <;> simp [h, beq_false_of_ne, Ne.symm]
  intro outR
  by_cases hFire : ov outName = 1#1 ∧ outR outName = 1#1
  · obtain ⟨s', hRule⟩ := hEmit hFire.1
    refine ⟨s', [.output outName ⟨(spec.outputs.getIO outName).1, od outName⟩], ?_, ?_, ?_, ?_⟩
    · intro p; simp
    · intro p
      rw [hOutContains]
      by_cases hp : p = outName
      · subst hp; simp [hFire.1, hFire.2]
      · simp [beq_false_of_ne hp, beq_false_of_ne (Ne.symm hp)]
    · intro p v hmem
      simp only [List.mem_singleton] at hmem
      obtain ⟨rfl, rfl⟩ := IOEvent.output.inj hmem; rfl
    · apply @star.plus_one _ _ (Module.state_transition spec)
      apply Module.step.output hRule rfl
  · refine ⟨cur, [], ?_, ?_, ?_, @star.refl _ _ (Module.state_transition spec) _⟩
    · intro p; simp
    · intro p
      rw [hOutContains]
      by_cases hp : p = outName
      · subst hp; simp [hFire]
      · simp [beq_false_of_ne hp]
    · intro p v hmem; cases hmem

/-- Single-channel helper for proving `impl ⊑ downliftRV_KPN spec` in native Graphiti `⊑`,
    eliminating all `MatchInterface` and `PortMap.getIO` boilerplate on the 6 RV KPN wires. -/
theorem kpn_refines_downliftRV_KPN {ImpS SpecS InT OutT : Type}
    (impl : StringModule ImpS) (spec : StringModule SpecS)
    {inName outName : InternalPort String}
    {inRel : SpecS → InT → SpecS → Prop} {outRel : SpecS → OutT → SpecS → Prop}
    {rInV rOutR : ImpS → BitVec 1 → ImpS → Prop} {rInD : ImpS → InT → ImpS → Prop}
    {rInR rOutV : ImpS → BitVec 1 → ImpS → Prop} {rOutD : ImpS → OutT → ImpS → Prop}
    (hSpecIn  : spec.inputs  = [(inName,  ⟨InT,  inRel⟩)].toAssocList)
    (hSpecOut : spec.outputs = [(outName, ⟨OutT, outRel⟩)].toAssocList)
    (hImpIn : impl.inputs = [
      (rvValidPort inName,  ⟨BitVec 1, rInV⟩),
      (rvDataPort  inName,  ⟨InT,      rInD⟩),
      (rvReadyPort outName, ⟨BitVec 1, rOutR⟩)
    ].toAssocList)
    (hImpOut : impl.outputs = [
      (rvReadyPort inName,  ⟨BitVec 1, rInR⟩),
      (rvValidPort outName, ⟨BitVec 1, rOutV⟩),
      (rvDataPort  outName, ⟨OutT,     rOutD⟩)
    ].toAssocList)
    (R : ImpS → KPNRVState spec → Prop)
    (hInit : ∀ s₁, impl.init_state s₁ → ∃ s₂, (downliftRV_KPN spec).init_state s₂ ∧ R s₁ s₂)
    (hInV : ∀ s₁ s₁' s₂ v, R s₁ s₂ → rInV s₁ v s₁' →
      R s₁' { s₂ with inValidQ := updQ s₂.inValidQ inName (s₂.inValidQ inName ++ [v]) })
    (hInD : ∀ s₁ s₁' s₂ (v : InT) (hTy : InT = (spec.inputs.getIO inName).1), R s₁ s₂ → rInD s₁ v s₁' →
      R s₁' { s₂ with inDataQ := updDepQ s₂.inDataQ inName (s₂.inDataQ inName ++ [cast hTy v]) })
    (hOutR : ∀ s₁ s₁' s₂ v, R s₁ s₂ → rOutR s₁ v s₁' →
      R s₁' { s₂ with outReadyQ := updQ s₂.outReadyQ outName (s₂.outReadyQ outName ++ [v]) })
    (hInR : ∀ s₁ s₁' s₂ v, R s₁ s₂ → rInR s₁ v s₁' →
      ∃ s₂m rest, existSR (downliftRV_KPN spec).internals s₂ s₂m ∧
        s₂m.inReadyQ inName = v :: rest ∧
        R s₁' { s₂m with inReadyQ := updQ s₂m.inReadyQ inName rest })
    (hOutV : ∀ s₁ s₁' s₂ v, R s₁ s₂ → rOutV s₁ v s₁' →
      ∃ s₂m rest, existSR (downliftRV_KPN spec).internals s₂ s₂m ∧
        s₂m.outValidQ outName = v :: rest ∧
        R s₁' { s₂m with outValidQ := updQ s₂m.outValidQ outName rest })
    (hOutD : ∀ s₁ s₁' s₂ (v : OutT) (hTy : OutT = (spec.outputs.getIO outName).1), R s₁ s₂ → rOutD s₁ v s₁' →
      ∃ s₂m rest, existSR (downliftRV_KPN spec).internals s₂ s₂m ∧
        s₂m.outDataQ outName = cast hTy v :: rest ∧
        R s₁' { s₂m with outDataQ := updDepQ s₂m.outDataQ outName rest })
    (hInt : ∀ r s₁ s₁' s₂, r ∈ impl.internals → r s₁ s₁' → R s₁ s₂ →
      ∃ s₂', existSR (downliftRV_KPN spec).internals s₂ s₂' ∧ R s₁' s₂') :
    impl ⊑ downliftRV_KPN spec := by
  have hInGet : spec.inputs.getIO inName = ⟨InT, inRel⟩ := by
    rw [PortMap.getIO, hSpecIn]; dsimp only [List.toAssocList]; rw [assoc_find?_cons']; simp
  have hOutGet : spec.outputs.getIO outName = ⟨OutT, outRel⟩ := by
    rw [PortMap.getIO, hSpecOut]; dsimp only [List.toAssocList]; rw [assoc_find?_cons']; simp
  have hInContains : ∀ p, spec.inputs.contains p = (p == inName) := by
    intro p; rw [hSpecIn]; dsimp only [List.toAssocList]; rw [assoc_contains_cons']
    have hNil : (AssocList.nil : AssocList (InternalPort String) (RelIO SpecS)).contains p = false := rfl
    rw [hNil, Bool.or_false]; by_cases h : p = inName <;> simp [h, beq_false_of_ne, Ne.symm]
  have hOutContains : ∀ p, spec.outputs.contains p = (p == outName) := by
    intro p; rw [hSpecOut]; dsimp only [List.toAssocList]; rw [assoc_contains_cons']
    have hNil : (AssocList.nil : AssocList (InternalPort String) (RelIO SpecS)).contains p = false := rfl
    rw [hNil, Bool.or_false]; by_cases h : p = outName <;> simp [h, beq_false_of_ne, Ne.symm]
  have hInTy  : InT  = (spec.inputs.getIO inName).1   := (congrArg Sigma.fst hInGet).symm
  have hOutTy : OutT = (spec.outputs.getIO outName).1 := (congrArg Sigma.fst hOutGet).symm
  have hInC  : spec.inputs.contains inName = true := by rw [hInContains]; simp
  have hOutC : spec.outputs.contains outName = true := by rw [hOutContains]; simp
  have hMI : MatchInterface impl (downliftRV_KPN spec) := by
    apply MatchInterface_simpler <;> intro ident
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal, hImpIn, find?_three']
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · rw [downliftRV_KPN_inputs_find?_valid, hInContains, option_map_fst_ite']
        by_cases h : p = inName
        · subst h; simp
        · have h1 : rvValidPort inName ≠ rvValidPort p := fun heq => h (rvValidPort_inj heq).symm
          have h2 : rvDataPort inName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvDataPort p inName heq.symm
          have h3 : rvReadyPort outName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvReadyPort p outName heq.symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_inputs_find?_data, hInContains, option_map_fst_ite']
        have h1 : rvValidPort inName ≠ rvDataPort p := rvValidPort_ne_rvDataPort _ _
        have h3 : rvReadyPort outName ≠ rvDataPort p := rvReadyPort_ne_rvDataPort _ _
        by_cases h : p = inName
        · subst h; simp [h1, hInTy]
        · have h2 : rvDataPort inName ≠ rvDataPort p := fun heq => h (rvDataPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_inputs_find?_ready, hOutContains, option_map_fst_ite']
        have h1 : rvValidPort inName ≠ rvReadyPort p := rvValidPort_ne_rvReadyPort _ _
        have h2 : rvDataPort inName ≠ rvReadyPort p := fun heq => rvReadyPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = outName
        · subst h; simp [h1, h2]
        · have h3 : rvReadyPort outName ≠ rvReadyPort p := fun heq => h (rvReadyPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_inputs_find?_other _ _ hv hd hr, if_neg (hv inName), if_neg (hd inName), if_neg (hr outName)]; rfl
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal, hImpOut, find?_three']
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · rw [downliftRV_KPN_outputs_find?_valid, hOutContains, option_map_fst_ite']
        have h1 : rvReadyPort inName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvReadyPort _ _ heq.symm
        have h3 : rvDataPort outName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = outName
        · subst h; simp [h1]
        · have h2 : rvValidPort outName ≠ rvValidPort p := fun heq => h (rvValidPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_outputs_find?_data, hOutContains, option_map_fst_ite']
        have h1 : rvReadyPort inName ≠ rvDataPort p := rvReadyPort_ne_rvDataPort _ _
        have h2 : rvValidPort outName ≠ rvDataPort p := rvValidPort_ne_rvDataPort _ _
        by_cases h : p = outName
        · subst h; simp [h1, h2, hOutTy]
        · have h3 : rvDataPort outName ≠ rvDataPort p := fun heq => h (rvDataPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_outputs_find?_ready, hInContains, option_map_fst_ite']
        have h2 : rvValidPort outName ≠ rvReadyPort p := rvValidPort_ne_rvReadyPort _ _
        have h3 : rvDataPort outName ≠ rvReadyPort p := fun heq => rvReadyPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = inName
        · subst h; simp
        · have h1 : rvReadyPort inName ≠ rvReadyPort p := fun heq => h (rvReadyPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_KPN_outputs_find?_other _ _ hv hd hr, if_neg (hr inName), if_neg (hv outName), if_neg (hd outName)]; rfl
  refine ⟨hMI, R, ?_, hInit⟩
  intro s₁ s₂ hR
  refine ⟨?_, ?_, ?_⟩
  · -- Input rules
    intro ident s₁' v hr
    by_cases h1 : rvValidPort inName = ident
    · subst h1
      have hg1 : impl.inputs.getIO (rvValidPort inName) = ⟨BitVec 1, rInV⟩ :=
        kpn_getIO_of_find?_some (by rw [hImpIn, find?_three', if_pos rfl])
      have hg2 : (downliftRV_KPN spec).inputs.getIO (rvValidPort inName) =
          ⟨BitVec 1, fun st w st' => st' = { st with inValidQ := updQ st.inValidQ inName (st.inValidQ inName ++ [w]) }⟩ :=
        kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_valid, if_pos hInC])
      let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
      have hStep : rInV s₁ v0 s₁' := by
        rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
      let s₂' : KPNRVState spec := { s₂ with inValidQ := updQ s₂.inValidQ inName (s₂.inValidQ inName ++ [v0]) }
      refine ⟨s₂', s₂', ?_, .done _, hInV s₁ s₁' s₂ v0 hR hStep⟩
      apply kpn_in_step_of_eq hg1 hg2 _ rfl (fun _ => rfl) hr
    · by_cases h2 : rvDataPort inName = ident
      · subst h2
        have hg1 : impl.inputs.getIO (rvDataPort inName) = ⟨InT, rInD⟩ :=
          kpn_getIO_of_find?_some (by rw [hImpIn, find?_three', if_neg h1, if_pos rfl])
        have hg2 : (downliftRV_KPN spec).inputs.getIO (rvDataPort inName) =
            ⟨(spec.inputs.getIO inName).1, fun st w st' =>
              st' = { st with inDataQ := updDepQ st.inDataQ inName (st.inDataQ inName ++ [w]) }⟩ :=
          kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_data, if_pos hInC])
        let v0 : InT := cast (congrArg Sigma.fst hg1) v
        have hStep : rInD s₁ v0 s₁' := by
          rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
        let s₂' : KPNRVState spec :=
          { s₂ with inDataQ := updDepQ s₂.inDataQ inName (s₂.inDataQ inName ++ [cast hInTy v0]) }
        refine ⟨s₂', s₂', ?_, .done _, hInD s₁ s₁' s₂ v0 hInTy hR hStep⟩
        apply kpn_in_step_of_eq hg1 hg2 _ hInTy (fun _ => rfl) hr
      · by_cases h3 : rvReadyPort outName = ident
        · subst h3
          have hg1 : impl.inputs.getIO (rvReadyPort outName) = ⟨BitVec 1, rOutR⟩ :=
            kpn_getIO_of_find?_some (by rw [hImpIn, find?_three', if_neg h1, if_neg h2, if_pos rfl])
          have hg2 : (downliftRV_KPN spec).inputs.getIO (rvReadyPort outName) =
              ⟨BitVec 1, fun st w st' => st' = { st with outReadyQ := updQ st.outReadyQ outName (st.outReadyQ outName ++ [w]) }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_inputs_find?_ready, if_pos hOutC])
          let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
          have hStep : rOutR s₁ v0 s₁' := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          let s₂' : KPNRVState spec := { s₂ with outReadyQ := updQ s₂.outReadyQ outName (s₂.outReadyQ outName ++ [v0]) }
          refine ⟨s₂', s₂', ?_, .done _, hOutR s₁ s₁' s₂ v0 hR hStep⟩
          apply kpn_in_step_of_eq hg1 hg2 _ rfl (fun _ => rfl) hr
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (pm := impl.inputs) (p := ident)
            (by rw [hImpIn, find?_three', if_neg h1, if_neg h2, if_neg h3])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
  · -- Output rules
    intro ident s₁' v hr
    by_cases h1 : rvReadyPort inName = ident
    · subst h1
      have hg1 : impl.outputs.getIO (rvReadyPort inName) = ⟨BitVec 1, rInR⟩ :=
        kpn_getIO_of_find?_some (by rw [hImpOut, find?_three', if_pos rfl])
      have hg2 : (downliftRV_KPN spec).outputs.getIO (rvReadyPort inName) =
          ⟨BitVec 1, fun st w st' => ∃ rest, st.inReadyQ inName = w :: rest ∧
            st' = { st with inReadyQ := updQ st.inReadyQ inName rest }⟩ :=
        kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_ready, if_pos hInC])
      let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
      have hStep : rInR s₁ v0 s₁' := by
        rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
      obtain ⟨s₂m, rest, hSR, hQ, hR'⟩ := hInR s₁ s₁' s₂ v0 hR hStep
      let s₂' : KPNRVState spec := { s₂m with inReadyQ := updQ s₂m.inReadyQ inName rest }
      refine ⟨s₂m, s₂', hSR, ?_, hR'⟩
      apply kpn_out_step_of_eq hg1 hg2 _ rfl (fun _ => ⟨rest, hQ, rfl⟩) hr
    · by_cases h2 : rvValidPort outName = ident
      · subst h2
        have hg1 : impl.outputs.getIO (rvValidPort outName) = ⟨BitVec 1, rOutV⟩ :=
          kpn_getIO_of_find?_some (by rw [hImpOut, find?_three', if_neg h1, if_pos rfl])
        have hg2 : (downliftRV_KPN spec).outputs.getIO (rvValidPort outName) =
            ⟨BitVec 1, fun st w st' => ∃ rest, st.outValidQ outName = w :: rest ∧
              st' = { st with outValidQ := updQ st.outValidQ outName rest }⟩ :=
          kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_valid, if_pos hOutC])
        let v0 : BitVec 1 := cast (congrArg Sigma.fst hg1) v
        have hStep : rOutV s₁ v0 s₁' := by
          rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
        obtain ⟨s₂m, rest, hSR, hQ, hR'⟩ := hOutV s₁ s₁' s₂ v0 hR hStep
        let s₂' : KPNRVState spec := { s₂m with outValidQ := updQ s₂m.outValidQ outName rest }
        refine ⟨s₂m, s₂', hSR, ?_, hR'⟩
        apply kpn_out_step_of_eq hg1 hg2 _ rfl (fun _ => ⟨rest, hQ, rfl⟩) hr
      · by_cases h3 : rvDataPort outName = ident
        · subst h3
          have hg1 : impl.outputs.getIO (rvDataPort outName) = ⟨OutT, rOutD⟩ :=
            kpn_getIO_of_find?_some (by rw [hImpOut, find?_three', if_neg h1, if_neg h2, if_pos rfl])
          have hg2 : (downliftRV_KPN spec).outputs.getIO (rvDataPort outName) =
              ⟨(spec.outputs.getIO outName).1, fun st w st' => ∃ rest, st.outDataQ outName = w :: rest ∧
                st' = { st with outDataQ := updDepQ st.outDataQ outName rest }⟩ :=
            kpn_getIO_of_find?_some (by rw [downliftRV_KPN_outputs_find?_data, if_pos hOutC])
          let v0 : OutT := cast (congrArg Sigma.fst hg1) v
          have hStep : rOutD s₁ v0 s₁' := by
            rw [PortMap.rw_rule_execution hg1] at hr; simpa [v0, eq_mp_eq_cast] using hr
          obtain ⟨s₂m, rest, hSR, hQ, hR'⟩ := hOutD s₁ s₁' s₂ v0 hOutTy hR hStep
          let s₂' : KPNRVState spec := { s₂m with outDataQ := updDepQ s₂m.outDataQ outName rest }
          refine ⟨s₂m, s₂', hSR, ?_, hR'⟩
          apply kpn_out_step_of_eq hg1 hg2 _ hOutTy (fun _ => ⟨rest, hQ, rfl⟩) hr
        · exfalso
          have hg1 := kpn_getIO_of_find?_none (pm := impl.outputs) (p := ident)
            (by rw [hImpOut, find?_three', if_neg h1, if_neg h2, if_neg h3])
          rw [PortMap.rw_rule_execution hg1] at hr; cases hr
  · -- Internal rules
    intro r s₁' hmem hrule
    apply hInt r s₁ s₁' s₂ hmem hrule hR

end Graphiti.RTLIL.DownliftRV
