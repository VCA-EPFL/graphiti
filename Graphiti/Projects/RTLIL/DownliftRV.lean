/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Trace
import Graphiti.Projects.RTLIL.StreamSemantics
import Graphiti.Projects.RTLIL.JsonSemantics
import Graphiti.Projects.RTLIL.RVBridge

/-!
# Downlifting Graphiti `Module`s to Cycle-Accurate Ready/Valid Stream Modules

Implements the **downlift** functor `downliftRV` from token-level Graphiti `StringModule`s
(with Graphiti refinement `⊑`, `product`, and `connect'`) down to Layer-1 cycle-accurate
ready/valid `StringModule`s (with `⊑_sync`, `product`, and 3-wire `rvConnect`):

- Every input port `p : T` of `m` expands to:
  - inputs  `p_valid : BVSignal 1`, `p_data : Signal T`
  - output  `p_ready : BVSignal 1`
- Every output port `p : T` of `m` expands to:
  - outputs `p_valid : BVSignal 1`, `p_data : Signal T`
  - input   `p_ready : BVSignal 1`

Main theorems:
- `downliftRV_monotone`: `m₁ ⊑ m₂ → downliftRV m₁ ⊑_sync downliftRV m₂`
- `syncRefines_rvConnect`: 3-wire ready/valid composition is a congruence for `⊑_sync`.
- `downliftRV_connect_refines`:
  `rvConnect (downliftRV m₁) (downliftRV m₂) o i ⊑_sync downliftRV ((m₁.product m₂).connect' o i)`
- `toRVStreamModule`, `syncRefines_toRVStreamModule`, and `toRVStreamModule_refines_downliftRV`:
  bridges real imported `YosysModule`s directly to `downliftRV spec`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.DownliftRV

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json
open Graphiti.RTLIL.RV

/-! ## Canonical Ready/Valid Port Naming (Unconditionally Injective & Disjoint) -/

def rvValidPort (p : InternalPort String) : InternalPort String :=
  { p with name := p.name ++ "_valid" }

def rvReadyPort (p : InternalPort String) : InternalPort String :=
  { p with name := p.name ++ "_ready" }

def rvDataPort (p : InternalPort String) : InternalPort String :=
  { p with name := p.name ++ "_data" }

private theorem string_append_right_cancel {a b c : String} (h : a ++ c = b ++ c) : a = b := by
  have hL : a.toList ++ c.toList = b.toList ++ c.toList := by
    have := congrArg String.toList h
    simpa [String.toList_append] using this
  have hEq : a.toList = b.toList := List.append_cancel_right hL
  rw [← String.ofList_toList (s := a), ← String.ofList_toList (s := b), hEq]

private theorem string_last_ne_of_append {a b s₁ s₂ : String}
    (hs₁ : s₁.toList ≠ []) (hs₂ : s₂.toList ≠ [])
    (hlast : s₁.toList.getLast? ≠ s₂.toList.getLast?) :
    a ++ s₁ ≠ b ++ s₂ := by
  intro h
  have hL := congrArg (fun s => s.toList.getLast?) h
  simp only [String.toList_append, List.getLast?_append_of_ne_nil _ hs₁,
    List.getLast?_append_of_ne_nil _ hs₂] at hL
  grind

theorem rvValidPort_inj {p₁ p₂ : InternalPort String}
    (h : rvValidPort p₁ = rvValidPort p₂) : p₁ = p₂ := by
  cases p₁; cases p₂
  simp only [rvValidPort, InternalPort.mk.injEq] at h
  simp [h.1, string_append_right_cancel h.2]

theorem rvReadyPort_inj {p₁ p₂ : InternalPort String}
    (h : rvReadyPort p₁ = rvReadyPort p₂) : p₁ = p₂ := by
  cases p₁; cases p₂
  simp only [rvReadyPort, InternalPort.mk.injEq] at h
  simp [h.1, string_append_right_cancel h.2]

theorem rvDataPort_inj {p₁ p₂ : InternalPort String}
    (h : rvDataPort p₁ = rvDataPort p₂) : p₁ = p₂ := by
  cases p₁; cases p₂
  simp only [rvDataPort, InternalPort.mk.injEq] at h
  simp [h.1, string_append_right_cancel h.2]

theorem rvValidPort_ne_rvReadyPort (p₁ p₂ : InternalPort String) :
    rvValidPort p₁ ≠ rvReadyPort p₂ := by
  intro h
  apply string_last_ne_of_append (by decide) (by decide) (by decide) (congrArg InternalPort.name h)

theorem rvValidPort_ne_rvDataPort (p₁ p₂ : InternalPort String) :
    rvValidPort p₁ ≠ rvDataPort p₂ := by
  intro h
  apply string_last_ne_of_append (by decide) (by decide) (by decide) (congrArg InternalPort.name h)

theorem rvReadyPort_ne_rvDataPort (p₁ p₂ : InternalPort String) :
    rvReadyPort p₁ ≠ rvDataPort p₂ := by
  intro h
  apply string_last_ne_of_append (by decide) (by decide) (by decide) (congrArg InternalPort.name h)

theorem classify_rv_port (q : InternalPort String) :
    (∃ p, rvValidPort p = q) ∨ (∃ p, rvDataPort p = q) ∨ (∃ p, rvReadyPort p = q) ∨
    ((∀ p, rvValidPort p ≠ q) ∧ (∀ p, rvDataPort p ≠ q) ∧ (∀ p, rvReadyPort p ≠ q)) := by
  by_cases h1 : ∃ p, rvValidPort p = q
  · grind
  · by_cases h2 : ∃ p, rvDataPort p = q
    · grind
    · by_cases h3 : ∃ p, rvReadyPort p = q
      · grind
      · grind

/-! ## `mapPortEntries` & `AssocList` Lookup Helpers -/

def mapPortEntries {S T : Type}
    (fKey : InternalPort String → InternalPort String)
    (fVal : InternalPort String → RelIO T) :
    PortMap String (RelIO S) → PortMap String (RelIO T)
  | .nil => .nil
  | .cons k _ tl => .cons (fKey k) (fVal k) (mapPortEntries fKey fVal tl)

private theorem assoc_find?_cons {α β : Type _} [BEq α] (k q : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).find? q = if k == q then some v else tl.find? q := by
  cases h : (k == q) <;> simp [AssocList.find?, h, -AssocList.find?_eq]

private theorem assoc_contains_cons {α β : Type _} [BEq α] (k p : α) (v : β) (tl : AssocList α β) :
    (AssocList.cons k v tl).contains p = ((k == p) || tl.contains p) := by
  simp [AssocList.contains, AssocList.any]

theorem find?_mapPortEntries_hit {S T : Type}
    {fKey : InternalPort String → InternalPort String}
    (hInj : ∀ {a b}, fKey a = fKey b → a = b)
    (fVal : InternalPort String → RelIO T)
    (pm : PortMap String (RelIO S)) (p : InternalPort String) :
    (mapPortEntries fKey fVal pm).find? (fKey p) =
      if pm.contains p then some (fVal p) else none := by
  induction pm with
  | nil => rfl
  | cons k v tl ih =>
    dsimp only [mapPortEntries]
    rw [assoc_find?_cons, assoc_contains_cons]
    by_cases hkp : k = p
    · subst hkp; simp
    · have hfk : (fKey k == fKey p) = false := beq_false_of_ne (fun h => hkp (hInj h))
      have hk : (k == p) = false := beq_false_of_ne hkp
      rw [hfk, hk]
      simpa only [Bool.false_eq_true, ↓reduceIte, Bool.false_or] using ih

theorem find?_mapPortEntries_disj {S T : Type}
    {fKey : InternalPort String → InternalPort String}
    (fVal : InternalPort String → RelIO T)
    (pm : PortMap String (RelIO S)) (q : InternalPort String)
    (hDisj : ∀ k, fKey k ≠ q) :
    (mapPortEntries fKey fVal pm).find? q = none := by
  induction pm with
  | nil => rfl
  | cons k _ tl ih =>
    dsimp only [mapPortEntries]
    rw [assoc_find?_cons, beq_false_of_ne (hDisj k)]
    simpa using ih

theorem assocStateless_mapPortEntries {S T : Type}
    (fKey : InternalPort String → InternalPort String)
    (fVal : InternalPort String → RelIO T)
    (pm : PortMap String (RelIO S))
    (hStateless : ∀ k s v s', (fVal k).2 s v s' → s' = s) :
    AssocStateless (mapPortEntries fKey fVal pm) := by
  induction pm with
  | nil => trivial
  | cons k _ tl ih => refine ⟨hStateless k, ih⟩

theorem assocStateless_append {T : Type}
    {a b : PortMap String (RelIO T)}
    (ha : AssocStateless a) (hb : AssocStateless b) :
    AssocStateless (a ++ b) := by
  induction a with
  | nil => simpa [AssocList.append] using hb
  | cons k v tl ih =>
    simpa [AssocList.append, AssocStateless] using ⟨ha.1, ih ha.2⟩

private theorem append_find?_eq {α β : Type _} [DecidableEq α]
    (a b : AssocList α β) (k : α) :
    (a ++ b).find? k = (a.find? k).or (b.find? k) := by
  cases ha : a.find? k with
  | some v => rw [AssocList.append_find_left ha]; rfl
  | none => rw [AssocList.append_find_right _ _ ha]; rfl

private theorem option_map_fst_ite {S : Type} (b : Bool) (T : Type) (r : S → T → S → Prop) :
    Option.map Sigma.fst (if b then some (⟨T, r⟩ : RelIO S) else none) =
      if b then some T else none := by
  cases b <;> rfl

private theorem option_map_or {α β : Type _} (f : α → β) (x y : Option α) :
    Option.map f (x.or y) = (Option.map f x).or (Option.map f y) := by
  cases x <;> rfl

private theorem option_map_fst_liftL {S₁ S₂ : Type} (o : Option (RelIO S₁)) :
    Option.map Sigma.fst (Option.map (Module.liftL (S' := S₂)) o) = Option.map Sigma.fst o := by
  cases o <;> rfl

private theorem option_map_fst_liftR {S₁ S₂ : Type} (o : Option (RelIO S₂)) :
    Option.map Sigma.fst (Option.map (Module.liftR (S := S₁)) o) = Option.map Sigma.fst o := by
  cases o <;> rfl

/-! ## `downliftRV`: Graphiti `StringModule` → Layer-1 Ready/Valid `StringModule` -/

/-- State of the downlifted ready/valid Layer-1 module for a Graphiti module `m`:
    carries the cycle-indexed state sequence `stateSeq : Nat → S` together with
    all cycle-indexed ready/valid/data wire signals. -/
structure RVStreamState {S : Type} (m : StringModule S) where
  stateSeq : Nat → S
  inValid  : InternalPort String → BVSignal 1
  inReady  : InternalPort String → BVSignal 1
  inData   : (p : InternalPort String) → Signal (m.inputs.getIO p).1
  outValid : InternalPort String → BVSignal 1
  outReady : InternalPort String → BVSignal 1
  outData  : (p : InternalPort String) → Signal (m.outputs.getIO p).1

/-- Reusable predicate testing whether a trace event is an input on port `p`. -/
def isInputEvent (p : InternalPort String) : IOEvent String → Bool
  | .input q _ => q == p
  | .output _ _ => false

/-- Reusable predicate testing whether a trace event is an output on port `p`. -/
def isOutputEvent (p : InternalPort String) : IOEvent String → Bool
  | .output q _ => q == p
  | .input _ _ => false

@[simp] theorem isInputEvent_input (p q : InternalPort String) (v : Σ T : Type, T) :
    isInputEvent p (.input q v) = (q == p) := rfl
@[simp] theorem isInputEvent_output (p q : InternalPort String) (v : Σ T : Type, T) :
    isInputEvent p (.output q v) = false := rfl
@[simp] theorem isOutputEvent_output (p q : InternalPort String) (v : Σ T : Type, T) :
    isOutputEvent p (.output q v) = (q == p) := rfl
@[simp] theorem isOutputEvent_input (p q : InternalPort String) (v : Σ T : Type, T) :
    isOutputEvent p (.input q v) = false := rfl

/-- A single-cycle handshake predicate parameterized by instantaneous wire valuations
    (shared between Layer-1 `downliftRV` and Layer-2 `downliftRV_KPN`). -/
def MatchesCycleStep {S : Type} (m : StringModule S)
    (inV inR : InternalPort String → BitVec 1)
    (inD : (p : InternalPort String) → (m.inputs.getIO p).1)
    (outV outR : InternalPort String → BitVec 1)
    (outD : (p : InternalPort String) → (m.outputs.getIO p).1)
    (tr : Trace String) : Prop :=
  (∀ p, tr.countP (isInputEvent p) =
        if m.inputs.contains p ∧ inV p = 1#1 ∧ inR p = 1#1 then 1 else 0) ∧
  (∀ p, tr.countP (isOutputEvent p) =
        if m.outputs.contains p ∧ outV p = 1#1 ∧ outR p = 1#1 then 1 else 0) ∧
  (∀ p v, .input p v ∈ tr → v = ⟨(m.inputs.getIO p).1, inD p⟩) ∧
  (∀ p v, .output p v ∈ tr → v = ⟨(m.outputs.getIO p).1, outD p⟩)

/-- A Graphiti trace `tr` matches the active ready/valid handshakes of `m` at cycle `t`. -/
abbrev MatchesCycleEvents {S : Type} (m : StringModule S) (st : RVStreamState m)
    (t : Nat) (tr : Trace String) : Prop :=
  MatchesCycleStep m
    (fun p => st.inValid p t) (fun p => st.inReady p t) (fun p => st.inData p t)
    (fun p => st.outValid p t) (fun p => st.outReady p t) (fun p => st.outData p t) tr

/-- Downlift any Graphiti `StringModule S` into a cycle-accurate Layer-1 Ready/Valid
    `StringModule (RVStreamState m)`. -/
def downliftRV {S : Type} (m : StringModule S) : StringModule (RVStreamState m) where
  inputs :=
    (mapPortEntries rvValidPort
      (fun p => ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩) m.inputs) ++
    (mapPortEntries rvDataPort
      (fun p => ⟨Signal (m.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩) m.inputs) ++
    (mapPortEntries rvReadyPort
      (fun p => ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩) m.outputs)
  outputs :=
    (mapPortEntries rvReadyPort
      (fun p => ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩) m.inputs) ++
    (mapPortEntries rvValidPort
      (fun p => ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩) m.outputs) ++
    (mapPortEntries rvDataPort
      (fun p => ⟨Signal (m.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩) m.outputs)
  init_state := fun st =>
    m.init_state (st.stateSeq 0) ∧
    ∀ t : Nat, ∃ tr : Trace String,
      MatchesCycleEvents m st t tr ∧
      @star _ _ (Module.state_transition m) ⟨st.stateSeq t, m⟩ tr ⟨st.stateSeq (t + 1), m⟩

instance statelessIO_downliftRV {S : Type} (m : StringModule S) : StatelessIO (downliftRV m) where
  inputs_stateless := stateless_of_assoc _ <|
    assocStateless_append
      (assocStateless_append
        (assocStateless_mapPortEntries _ _ _ (by grind))
        (assocStateless_mapPortEntries _ _ _ (by grind)))
      (assocStateless_mapPortEntries _ _ _ (by grind))
  outputs_stateless := stateless_of_assoc _ <|
    assocStateless_append
      (assocStateless_append
        (assocStateless_mapPortEntries _ _ _ (by grind))
        (assocStateless_mapPortEntries _ _ _ (by grind)))
      (assocStateless_mapPortEntries _ _ _ (by grind))

/-! ## Port Lookup Lemmas for `downliftRV` -/

theorem downliftRV_inputs_find?_valid {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).inputs.find? (rvValidPort p) =
      if m.inputs.contains p then
        some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_hit rvValidPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort p k h.symm),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort p k h.symm)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_inputs_find?_data {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).inputs.find? (rvDataPort p) =
      if m.inputs.contains p then
        some ⟨Signal (m.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort k p h),
      find?_mapPortEntries_hit rvDataPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort k p h)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_inputs_find?_ready {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).inputs.find? (rvReadyPort p) =
      if m.outputs.contains p then
        some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort p k h.symm),
      find?_mapPortEntries_hit rvReadyPort_inj]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_inputs_find?_other {S : Type} (m : StringModule S) (q : InternalPort String)
    (hv : ∀ p, rvValidPort p ≠ q) (hd : ∀ p, rvDataPort p ≠ q) (hr : ∀ p, rvReadyPort p ≠ q) :
    (downliftRV m).inputs.find? q = none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ hv,
      find?_mapPortEntries_disj _ _ _ hd,
      find?_mapPortEntries_disj _ _ _ hr]
  rfl

theorem downliftRV_outputs_find?_ready {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).outputs.find? (rvReadyPort p) =
      if m.inputs.contains p then
        some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_hit rvReadyPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort p k h.symm)]
  cases m.inputs.contains p <;> rfl

theorem downliftRV_outputs_find?_valid {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).outputs.find? (rvValidPort p) =
      if m.outputs.contains p then
        some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvReadyPort p k h.symm),
      find?_mapPortEntries_hit rvValidPort_inj,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort p k h.symm)]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_outputs_find?_data {S : Type} (m : StringModule S) (p : InternalPort String) :
    (downliftRV m).outputs.find? (rvDataPort p) =
      if m.outputs.contains p then
        some ⟨Signal (m.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩
      else none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ (fun k h => rvReadyPort_ne_rvDataPort k p h),
      find?_mapPortEntries_disj _ _ _ (fun k h => rvValidPort_ne_rvDataPort k p h),
      find?_mapPortEntries_hit rvDataPort_inj]
  cases m.outputs.contains p <;> rfl

theorem downliftRV_outputs_find?_other {S : Type} (m : StringModule S) (q : InternalPort String)
    (hv : ∀ p, rvValidPort p ≠ q) (hd : ∀ p, rvDataPort p ≠ q) (hr : ∀ p, rvReadyPort p ≠ q) :
    (downliftRV m).outputs.find? q = none := by
  dsimp only [downliftRV]
  rw [append_find?_eq, append_find?_eq,
      find?_mapPortEntries_disj _ _ _ hr,
      find?_mapPortEntries_disj _ _ _ hv,
      find?_mapPortEntries_disj _ _ _ hd]
  rfl

private theorem getIO_of_find?_some {S : Type} {pm : PortMap String (RelIO S)}
    {p : InternalPort String} {r : RelIO S} (h : pm.find? p = some r) :
    pm.getIO p = r := by
  rw [PortMap.getIO, h]; rfl

private theorem getIO_of_find?_none {S : Type} {pm : PortMap String (RelIO S)}
    {p : InternalPort String} (h : pm.find? p = none) :
    pm.getIO p = ⟨PUnit, fun _ _ _ => False⟩ := by
  rw [PortMap.getIO, h]; rfl

/-! ## Theorem 1: Functoriality / Monotonicity of `downliftRV` -/

/-- `downliftRV` preserves `MatchInterface` unconditionally. -/
instance matchInterface_downliftRV {S₁ S₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂}
    [mm : MatchInterface m₁ m₂] :
    MatchInterface (downliftRV m₁) (downliftRV m₂) := by
  apply MatchInterface_simpler <;> intro ident
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · rw [downliftRV_inputs_find?_valid, downliftRV_inputs_find?_valid,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_inputs_find?_data, downliftRV_inputs_find?_data,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂)),
          mm.input_types p]
    · rw [downliftRV_inputs_find?_ready, downliftRV_inputs_find?_ready,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_inputs_find?_other _ _ hv hd hr, downliftRV_inputs_find?_other _ _ hv hd hr]; rfl
  · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · rw [downliftRV_outputs_find?_valid, downliftRV_outputs_find?_valid,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_outputs_find?_data, downliftRV_outputs_find?_data,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂)),
          mm.output_types p]
    · rw [downliftRV_outputs_find?_ready, downliftRV_outputs_find?_ready,
          option_map_fst_ite, option_map_fst_ite,
          Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))]
    · rw [downliftRV_outputs_find?_other _ _ hv hd hr, downliftRV_outputs_find?_other _ _ hv hd hr]; rfl

theorem sigma_cast_signal {T₁ T₂ : Type} (h : T₁ = T₂) (f : Signal T₁) (t : Nat) :
    (⟨T₁, f t⟩ : Σ T, T) = ⟨T₂, (cast (congrArg Signal h) f) t⟩ := by
  subst h; rfl

private theorem portIn_transfer_cast {S₁ S₂ T₁ T₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → Signal T₁} {f₂ : S₂ → Signal T₂}
    (hg1 : m₁.inputs.find? ident = some ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.inputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₁ s₁) = f₂ s₂)
    (hp : portIn m₁ s₁ ident v) :
    portIn m₂ s₂ ident v := by
  subst hT
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg2)]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

private theorem portOut_transfer_cast {S₁ S₂ T₁ T₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → Signal T₁} {f₂ : S₂ → Signal T₂}
    (hg1 : m₁.outputs.find? ident = some ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.outputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₁ s₁) = f₂ s₂)
    (hp : portOut m₁ s₁ ident v) :
    portOut m₂ s₂ ident v := by
  subst hT
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg2)]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

private theorem portIn_transfer_sig {S₁ S₂ T : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.inputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.inputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₁ s₁ = f₂ s₂)
    (hp : portIn m₁ s₁ ident v) :
    portIn m₂ s₂ ident v := by
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg2)]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portOut_transfer_sig {S₁ S₂ T : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂} {s₁ : S₁} {s₂ : S₂}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → T} {f₂ : S₂ → T}
    (hg1 : m₁.outputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩)
    (hg2 : m₂.outputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩)
    (hf : f₁ s₁ = f₂ s₂)
    (hp : portOut m₁ s₁ ident v) :
    portOut m₂ s₂ ident v := by
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg2)]
  obtain ⟨hEq, _, htok⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portIn_transfer_liftL_sig {S₁ S₂ S₃ T : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → T} {f₃ : S₃ → T}
    (hg1 : m₁.inputs.find? ident = some (Module.liftL (S' := S₂) ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩))
    (hg3 : m₃.inputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hf : f₁ s₁ = f₃ s₃)
    (hp : portIn m₁ (s₁, s₂) ident v) :
    portIn m₃ s₃ ident v := by
  dsimp only [Module.liftL] at hg1
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portIn_transfer_liftR_sig {S₁ S₂ S₃ T : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₂ : S₂ → T} {f₃ : S₃ → T}
    (hg1 : m₁.inputs.find? ident = some (Module.liftR (S := S₁) ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩))
    (hg3 : m₃.inputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hf : f₂ s₂ = f₃ s₃)
    (hp : portIn m₁ (s₁, s₂) ident v) :
    portIn m₃ s₃ ident v := by
  dsimp only [Module.liftR] at hg1
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portOut_transfer_liftL_sig {S₁ S₂ S₃ T : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → T} {f₃ : S₃ → T}
    (hg1 : m₁.outputs.find? ident = some (Module.liftL (S' := S₂) ⟨T, fun s tok s' => s' = s ∧ tok = f₁ s⟩))
    (hg3 : m₃.outputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hf : f₁ s₁ = f₃ s₃)
    (hp : portOut m₁ (s₁, s₂) ident v) :
    portOut m₃ s₃ ident v := by
  dsimp only [Module.liftL] at hg1
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portOut_transfer_liftR_sig {S₁ S₂ S₃ T : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃} {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₂ : S₂ → T} {f₃ : S₃ → T}
    (hg1 : m₁.outputs.find? ident = some (Module.liftR (S := S₁) ⟨T, fun s tok s' => s' = s ∧ tok = f₂ s⟩))
    (hg3 : m₃.outputs.find? ident = some ⟨T, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hf : f₂ s₂ = f₃ s₃)
    (hp : portOut m₁ (s₁, s₂) ident v) :
    portOut m₃ s₃ ident v := by
  dsimp only [Module.liftR] at hg1
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by rw [htok, hf]⟩

private theorem portIn_false_of_none {S : Type} {m : StringModule S} {s : S}
    {ident : InternalPort String} {v : Σ T : Type, T}
    (hn : m.inputs.find? ident = none) (hp : portIn m s ident v) : False := by
  rw [portIn_of_getIO_eq (getIO_of_find?_none hn)] at hp; cases hp.2

private theorem portOut_false_of_none {S : Type} {m : StringModule S} {s : S}
    {ident : InternalPort String} {v : Σ T : Type, T}
    (hn : m.outputs.find? ident = none) (hp : portOut m s ident v) : False := by
  rw [portOut_of_getIO_eq (getIO_of_find?_none hn)] at hp; cases hp.2

/-- **Main Monotonicity / Functoriality Theorem:**
    Any Graphiti token-level refinement `m₁ ⊑ m₂` downlifts automatically to a Layer-1
    cycle-accurate ready/valid refinement `downliftRV m₁ ⊑_sync downliftRV m₂`. -/
theorem downliftRV_monotone {S₁ S₂ : Type}
    {m₁ : StringModule S₁} {m₂ : StringModule S₂}
    (hRef : m₁ ⊑ m₂) :
    downliftRV m₁ ⊑_sync downliftRV m₂ := by
  obtain ⟨mm, φ, hφ_step, hφ_init⟩ := hRef
  refine ⟨matchInterface_downliftRV (mm := mm), fun st₁ hv₁ => ?_⟩
  simp only [syncValid, downliftRV, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hv₁
  obtain ⟨hInit₁, hSteps₁⟩ := hv₁
  have hStepEx : ∀ t (s₂ : S₂), φ (st₁.stateSeq t) s₂ →
      ∃ s₂', φ (st₁.stateSeq (t + 1)) s₂' ∧
        ∃ tr, MatchesCycleEvents m₁ st₁ t tr ∧
          @star _ _ (Module.state_transition m₂) ⟨s₂, m₂⟩ tr ⟨s₂', m₂⟩ := by
    intro t s₂ hφt
    obtain ⟨tr, hMatch, hStar₁⟩ := hSteps₁ t
    obtain ⟨⟨s₂', m₂'⟩, hStar₂, hφ'⟩ :=
      Module.refines_implies_star_preservation m₁ m₂ hφ_step ⟨st₁.stateSeq t, m₁⟩ s₂
        ⟨st₁.stateSeq (t + 1), m₁⟩ tr hStar₁ rfl hφt
    have hmEq : m₂' = m₂ := Module.steps_preserve_mod m₂ hStar₂
    subst hmEq
    refine ⟨s₂', hφ', tr, hMatch, hStar₂⟩
  let s0Pair : { s : S₂ // m₂.init_state s ∧ φ (st₁.stateSeq 0) s } :=
    ⟨Classical.choose (hφ_init (st₁.stateSeq 0) hInit₁),
     Classical.choose_spec (hφ_init (st₁.stateSeq 0) hInit₁)⟩
  let seqPair : ∀ t : Nat, { s : S₂ // φ (st₁.stateSeq t) s } :=
    Nat.rec ⟨s0Pair.1, s0Pair.2.2⟩ fun t ih =>
      ⟨Classical.choose (hStepEx t ih.1 ih.2),
       (Classical.choose_spec (hStepEx t ih.1 ih.2)).1⟩
  let st₂ : RVStreamState m₂ := {
    stateSeq := fun t => (seqPair t).1
    inValid  := st₁.inValid
    inReady  := st₁.inReady
    inData   := fun p => cast (congrArg Signal (mm.input_types p)) (st₁.inData p)
    outValid := st₁.outValid
    outReady := st₁.outReady
    outData  := fun p => cast (congrArg Signal (mm.output_types p)) (st₁.outData p)
  }
  have hInC  : ∀ p, m₁.inputs.contains p  = m₂.inputs.contains p :=
    fun p => Bool.eq_iff_iff.mpr (match_interface_inputs_contains (imod := m₁) (smod := m₂))
  have hOutC : ∀ p, m₁.outputs.contains p = m₂.outputs.contains p :=
    fun p => Bool.eq_iff_iff.mpr (match_interface_outputs_contains (imod := m₁) (smod := m₂))
  refine ⟨st₂, ?_, ?_, ?_⟩
  · simp only [syncValid, downliftRV, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨s0Pair.2.1, fun t => ?_⟩
    obtain ⟨tr, hMatch, hStar₂⟩ := (Classical.choose_spec (hStepEx t (seqPair t).1 (seqPair t).2)).2
    refine ⟨tr, ?_, hStar₂⟩
    obtain ⟨hCIn, hCOut, hVIn, hVOut⟩ := hMatch
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro p; rw [hCIn p]; dsimp only [st₂]; simp only [hInC p]
    · intro p; rw [hCOut p]; dsimp only [st₂]; simp only [hOutC p]
    · intro p v hmem; rw [hVIn p v hmem]; apply sigma_cast_signal (mm.input_types p) (st₁.inData p) t
    · intro p v hmem; rw [hVOut p v hmem]; apply sigma_cast_signal (mm.output_types p) (st₁.outData p) t
  · intro ident v hp
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · by_cases hc : m₁.inputs.contains p
      · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
        refine portIn_transfer_sig
          (by rw [downliftRV_inputs_find?_valid, if_pos hc])
          (by rw [downliftRV_inputs_find?_valid, if_pos hc₂]) (by rfl) hp
      · exfalso; apply portIn_false_of_none (by rw [downliftRV_inputs_find?_valid, if_neg hc]) hp
    · by_cases hc : m₁.inputs.contains p
      · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
        refine portIn_transfer_cast
          (by rw [downliftRV_inputs_find?_data, if_pos hc])
          (by rw [downliftRV_inputs_find?_data, if_pos hc₂])
          (mm.input_types p) (by rfl) hp
      · exfalso; apply portIn_false_of_none (by rw [downliftRV_inputs_find?_data, if_neg hc]) hp
    · by_cases hc : m₁.outputs.contains p
      · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
        refine portIn_transfer_sig
          (by rw [downliftRV_inputs_find?_ready, if_pos hc])
          (by rw [downliftRV_inputs_find?_ready, if_pos hc₂]) (by rfl) hp
      · exfalso; apply portIn_false_of_none (by rw [downliftRV_inputs_find?_ready, if_neg hc]) hp
    · exfalso; apply portIn_false_of_none (downliftRV_inputs_find?_other _ _ hv hd hr) hp
  · intro ident v hp
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · by_cases hc : m₁.outputs.contains p
      · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
        refine portOut_transfer_sig
          (by rw [downliftRV_outputs_find?_valid, if_pos hc])
          (by rw [downliftRV_outputs_find?_valid, if_pos hc₂]) (by rfl) hp
      · exfalso; apply portOut_false_of_none (by rw [downliftRV_outputs_find?_valid, if_neg hc]) hp
    · by_cases hc : m₁.outputs.contains p
      · have hc₂ : m₂.outputs.contains p := hOutC p ▸ hc
        refine portOut_transfer_cast
          (by rw [downliftRV_outputs_find?_data, if_pos hc])
          (by rw [downliftRV_outputs_find?_data, if_pos hc₂])
          (mm.output_types p) (by rfl) hp
      · exfalso; apply portOut_false_of_none (by rw [downliftRV_outputs_find?_data, if_neg hc]) hp
    · by_cases hc : m₁.inputs.contains p
      · have hc₂ : m₂.inputs.contains p := hInC p ▸ hc
        refine portOut_transfer_sig
          (by rw [downliftRV_outputs_find?_ready, if_pos hc])
          (by rw [downliftRV_outputs_find?_ready, if_pos hc₂]) (by rfl) hp
      · exfalso; apply portOut_false_of_none (by rw [downliftRV_outputs_find?_ready, if_neg hc]) hp
    · exfalso; apply portOut_false_of_none (downliftRV_outputs_find?_other _ _ hv hd hr) hp

/-! ## Theorem 2: 3-Wire Ready/Valid Compositionality (`rvConnect`) -/

/-- Connect output ready/valid channel `o` of `m₁` to input ready/valid channel `i` of `m₂`
    using 3 Layer-1 `Module.connect'` wire connections (`o_valid → i_valid`, `o_data → i_data`,
    `i_ready → o_ready`). -/
def rvConnect {S₁ S₂ : Type} (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (o i : InternalPort String) : StringModule (S₁ × S₂) :=
  (((m₁.product m₂).connect' (rvValidPort o) (rvValidPort i))
    |>.connect' (rvDataPort o) (rvDataPort i))
    |>.connect' (rvReadyPort i) (rvReadyPort o)

/-- 3-wire ready/valid composition is a congruence for Layer-1 `⊑_sync`. -/
theorem syncRefines_rvConnect {I₁ S₁ I₂ S₂ : Type}
    {imp₁ : StringModule I₁} {spec₁ : StringModule S₁}
    {imp₂ : StringModule I₂} {spec₂ : StringModule S₂}
    [StatelessIO imp₁] [StatelessIO spec₁] [StatelessIO imp₂] [StatelessIO spec₂]
    (h₁ : imp₁ ⊑_sync spec₁) (h₂ : imp₂ ⊑_sync spec₂)
    (o i : InternalPort String) :
    rvConnect imp₁ imp₂ o i ⊑_sync rvConnect spec₁ spec₂ o i := by
  unfold rvConnect
  apply syncRefines_connect'
  apply syncRefines_connect'
  apply syncRefines_connect'
  apply syncRefines_product h₁ h₂

/-! ### Trace-Splicing Helpers for `downliftRV_connect_refines` -/

private theorem not_contains_of_disjoint {α β γ : Type _} [DecidableEq α]
    {a : AssocList α β} {b : AssocList α γ} {k : α}
    (h : a.disjoint_keys b) (ha : a.contains k) : ¬ b.contains k := by
  obtain ⟨x, hx⟩ := AssocList.contains_find?_iff.mpr ha
  simp [← AssocList.contains_find?_isSome_iff, AssocList.disjoint_keys_find_some h hx,
    -AssocList.contains_eq, -AssocList.find?_eq]

private theorem product_inputs_getIO_left {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) {p : InternalPort String}
    (h : m₁.inputs.contains p) :
    (m₁.product m₂).inputs.getIO p = Module.liftL (m₁.inputs.getIO p) := by
  obtain ⟨x, hx⟩ := AssocList.contains_find?_iff.mpr h
  unfold PortMap.getIO
  dsimp only [Module.product]
  rw [AssocList.lift_append, append_find?_eq, AssocList.find?_mapVal, hx]
  rfl

private theorem product_inputs_getIO_right {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) {p : InternalPort String}
    (h : ¬ m₁.inputs.contains p) :
    (m₁.product m₂).inputs.getIO p = Module.liftR (m₂.inputs.getIO p) := by
  unfold PortMap.getIO
  dsimp only [Module.product]
  rw [AssocList.lift_append, append_find?_eq, AssocList.find?_mapVal, AssocList.contains_none h,
      Option.map_none, Option.none_or, AssocList.find?_mapVal]
  cases m₂.inputs.find? p <;> simp [Module.liftR]

private theorem product_outputs_getIO_left {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) {p : InternalPort String}
    (h : m₁.outputs.contains p) :
    (m₁.product m₂).outputs.getIO p = Module.liftL (m₁.outputs.getIO p) := by
  obtain ⟨x, hx⟩ := AssocList.contains_find?_iff.mpr h
  unfold PortMap.getIO
  dsimp only [Module.product]
  rw [AssocList.lift_append, append_find?_eq, AssocList.find?_mapVal, hx]
  rfl

private theorem product_outputs_getIO_right {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂) {p : InternalPort String}
    (h : ¬ m₁.outputs.contains p) :
    (m₁.product m₂).outputs.getIO p = Module.liftR (m₂.outputs.getIO p) := by
  unfold PortMap.getIO
  dsimp only [Module.product]
  rw [AssocList.lift_append, append_find?_eq, AssocList.find?_mapVal, AssocList.contains_none h,
      Option.map_none, Option.none_or, AssocList.find?_mapVal]
  cases m₂.outputs.find? p <;> simp [Module.liftR]

private theorem eraseAll_getIO_ne {S : Type} (pm : PortMap String (RelIO S))
    {k p : InternalPort String} (hne : p ≠ k) :
    PortMap.getIO (pm.eraseAll k) p = pm.getIO p := by
  unfold PortMap.getIO
  rw [AssocList.find?_eraseAll_neq hne]

private theorem sigma_cast_symm {A B : Type} (h : A = B) (v : B) :
    (⟨B, v⟩ : Σ T : Type, T) = ⟨A, cast h.symm v⟩ := by
  subst h; rfl

private theorem mp_cast_eq {A B : Type} (h₁ : A = B) (h₂ : B = A) (v : B) :
    h₁.mp (cast h₂ v) = v := by
  subst h₁; rfl

private theorem mp_self_eq {A : Type} (h : A = A) (v : A) : h.mp v = v := rfl

private theorem mp_eq_cast {A B : Type} (h₁ h₂ : A = B) (v : A) : h₁.mp v = cast h₂ v := by
  subst h₁; rfl

private theorem mp_eq_of_cast_signal {T₁ T₂ : Type} {h : T₁ = T₂}
    {s₁ : Signal T₁} {s₂ : Signal T₂}
    (hs : cast (congrArg Signal h) s₁ = s₂) (t : Nat) :
    h.mp (s₁ t) = s₂ t := by
  subst h; simpa using congrFun hs t

private theorem star_liftL_connect {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (hDisj : Disjoint m₁ m₂) (o i : InternalPort String)
    (hi : m₂.inputs.contains i)
    {s₁ s₁' : S₁} {tr : Trace String} (s₂ : S₂)
    (hNoO : ∀ v, .output o v ∉ tr)
    (hStar : @star _ _ (Module.state_transition m₁) ⟨s₁, m₁⟩ tr ⟨s₁', m₁⟩) :
    @star _ _ (Module.state_transition ((m₁.product m₂).connect' o i))
      ⟨(s₁, s₂), (m₁.product m₂).connect' o i⟩ tr ⟨(s₁', s₂), (m₁.product m₂).connect' o i⟩ := by
  generalize hA : (⟨s₁, m₁⟩ : Module.State String S₁) = stA at hStar
  generalize hB : (⟨s₁', m₁⟩ : Module.State String S₁) = stB at hStar
  induction hStar generalizing s₁ s₁' with
  | refl =>
    subst hA; cases hB; apply @star.refl _ _ (Module.state_transition _)
  | step st1 st2 st3 e1 e2 hstep hrest ih =>
    subst hA
    obtain ⟨mid, mMid⟩ := st2
    have hmEq : mMid = m₁ := Module.step_preserve_mod m₁ hstep
    subst mMid
    have hNoO1 : ∀ v, .output o v ∉ e1 := fun v hv => hNoO v (List.mem_append_left e2 hv)
    have hNoO2 : ∀ v, .output o v ∉ e2 := fun v hv => hNoO v (List.mem_append_right e1 hv)
    have ih' := ih hNoO2 rfl hB
    apply @star.step _ _ (Module.state_transition _) _ ⟨(mid, s₂), (m₁.product m₂).connect' o i⟩ _ _ _ _ ih'
    cases hstep with
    | @input ident _ v _ hrule hv =>
      dsimp only at hrule
      have hc1 : m₁.inputs.contains ident := by
        by_contra hnc
        have := PortMap.getIO_none _ _ (AssocList.contains_none hnc)
        rw [PortMap.rw_rule_execution this] at hrule; cases hrule
      have hneI : ident ≠ i := fun heq => not_contains_of_disjoint hDisj.1 hc1 (heq ▸ hi)
      have hget : ((m₁.product m₂).connect' o i).inputs.getIO ident = Module.liftL (m₁.inputs.getIO ident) := by
        dsimp only [Module.connect']
        rw [eraseAll_getIO_ne _ hneI, product_inputs_getIO_left m₁ m₂ hc1]
      dsimp only [Module.liftL] at hget
      apply Module.step.input (v := cast (congrArg Sigma.fst hget).symm v)
      · rw [PortMap.rw_rule_execution hget]
        refine ⟨?_, rfl⟩
        rw [mp_cast_eq]; assumption
      · subst hv; apply sigma_cast_symm (congrArg Sigma.fst hget) v
    | @output ident _ v _ hrule hv =>
      dsimp only at hrule
      have hneO : ident ≠ o := fun heq => by subst heq; apply hNoO1 _ (List.mem_singleton.mpr rfl)
      have hc1 : m₁.outputs.contains ident := by
        by_contra hnc
        have := PortMap.getIO_none _ _ (AssocList.contains_none hnc)
        rw [PortMap.rw_rule_execution this] at hrule; cases hrule
      have hget : ((m₁.product m₂).connect' o i).outputs.getIO ident = Module.liftL (m₁.outputs.getIO ident) := by
        dsimp only [Module.connect']
        rw [eraseAll_getIO_ne _ hneO, product_outputs_getIO_left m₁ m₂ hc1]
      dsimp only [Module.liftL] at hget
      apply Module.step.output (v := cast (congrArg Sigma.fst hget).symm v)
      · rw [PortMap.rw_rule_execution hget]
        refine ⟨?_, rfl⟩
        rw [mp_cast_eq]; assumption
      · subst hv; apply sigma_cast_symm (congrArg Sigma.fst hget) v
    | @internal r _ hmem hrule =>
      apply Module.step.internal (r := Module.liftL' r)
      · simp [Module.connect', Module.product, List.mem_map_of_mem hmem]
      · refine ⟨hrule, rfl⟩

private theorem star_liftR_connect {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (hDisj : Disjoint m₁ m₂) (o i : InternalPort String)
    (ho : m₁.outputs.contains o)
    {s₂ s₂' : S₂} {tr : Trace String} (s₁ : S₁)
    (hNoI : ∀ v, .input i v ∉ tr)
    (hStar : @star _ _ (Module.state_transition m₂) ⟨s₂, m₂⟩ tr ⟨s₂', m₂⟩) :
    @star _ _ (Module.state_transition ((m₁.product m₂).connect' o i))
      ⟨(s₁, s₂), (m₁.product m₂).connect' o i⟩ tr ⟨(s₁, s₂'), (m₁.product m₂).connect' o i⟩ := by
  generalize hA : (⟨s₂, m₂⟩ : Module.State String S₂) = stA at hStar
  generalize hB : (⟨s₂', m₂⟩ : Module.State String S₂) = stB at hStar
  induction hStar generalizing s₂ s₂' with
  | refl =>
    subst hA; cases hB; apply @star.refl _ _ (Module.state_transition _)
  | step st1 st2 st3 e1 e2 hstep hrest ih =>
    subst hA
    obtain ⟨mid, mMid⟩ := st2
    have hmEq : mMid = m₂ := Module.step_preserve_mod m₂ hstep
    subst mMid
    have hNoI1 : ∀ v, .input i v ∉ e1 := fun v hv => hNoI v (List.mem_append_left e2 hv)
    have hNoI2 : ∀ v, .input i v ∉ e2 := fun v hv => hNoI v (List.mem_append_right e1 hv)
    have ih' := ih hNoI2 rfl hB
    apply @star.step _ _ (Module.state_transition _) _ ⟨(s₁, mid), (m₁.product m₂).connect' o i⟩ _ _ _ _ ih'
    cases hstep with
    | @input ident _ v _ hrule hv =>
      dsimp only at hrule
      have hneI : ident ≠ i := fun heq => by subst heq; apply hNoI1 _ (List.mem_singleton.mpr rfl)
      have hc2 : m₂.inputs.contains ident := by
        by_contra hnc
        have := PortMap.getIO_none _ _ (AssocList.contains_none hnc)
        rw [PortMap.rw_rule_execution this] at hrule; cases hrule
      have hnc1 : ¬ m₁.inputs.contains ident := fun hc1 => not_contains_of_disjoint hDisj.1 hc1 hc2
      have hget : ((m₁.product m₂).connect' o i).inputs.getIO ident = Module.liftR (m₂.inputs.getIO ident) := by
        dsimp only [Module.connect']
        rw [eraseAll_getIO_ne _ hneI, product_inputs_getIO_right m₁ m₂ hnc1]
      dsimp only [Module.liftR] at hget
      apply Module.step.input (v := cast (congrArg Sigma.fst hget).symm v)
      · rw [PortMap.rw_rule_execution hget]
        refine ⟨?_, rfl⟩
        rw [mp_cast_eq]; assumption
      · subst hv; apply sigma_cast_symm (congrArg Sigma.fst hget) v
    | @output ident _ v _ hrule hv =>
      dsimp only at hrule
      have hc2 : m₂.outputs.contains ident := by
        by_contra hnc
        have := PortMap.getIO_none _ _ (AssocList.contains_none hnc)
        rw [PortMap.rw_rule_execution this] at hrule; cases hrule
      have hnc1 : ¬ m₁.outputs.contains ident := fun hc1 => not_contains_of_disjoint hDisj.2 hc1 hc2
      have hneO : ident ≠ o := fun heq => hnc1 (heq ▸ ho)
      have hget : ((m₁.product m₂).connect' o i).outputs.getIO ident = Module.liftR (m₂.outputs.getIO ident) := by
        dsimp only [Module.connect']
        rw [eraseAll_getIO_ne _ hneO, product_outputs_getIO_right m₁ m₂ hnc1]
      dsimp only [Module.liftR] at hget
      apply Module.step.output (v := cast (congrArg Sigma.fst hget).symm v)
      · rw [PortMap.rw_rule_execution hget]
        refine ⟨?_, rfl⟩
        rw [mp_cast_eq]; assumption
      · subst hv; apply sigma_cast_symm (congrArg Sigma.fst hget) v
    | @internal r _ hmem hrule =>
      apply Module.step.internal (r := Module.liftR' r)
      · simp [Module.connect', Module.product, List.mem_map_of_mem hmem]
      · refine ⟨hrule, rfl⟩

private theorem star_split_unique_output {S : Type} (m : StringModule S)
    (o : InternalPort String) {s s' : S} {tr : Trace String}
    (hCnt : tr.countP (isOutputEvent o) = 1)
    (hStar : @star _ _ (Module.state_transition m) ⟨s, m⟩ tr ⟨s', m⟩) :
    ∃ a b v pre post,
      tr = pre ++ [.output o ⟨(m.outputs.getIO o).1, v⟩] ++ post ∧
      (∀ w, .output o w ∉ pre) ∧
      (∀ w, .output o w ∉ post) ∧
      @star _ _ (Module.state_transition m) ⟨s, m⟩ pre ⟨a, m⟩ ∧
      (m.outputs.getIO o).2 a v b ∧
      @star _ _ (Module.state_transition m) ⟨b, m⟩ post ⟨s', m⟩ := by
  generalize hA : (⟨s, m⟩ : Module.State String S) = stA at hStar
  generalize hB : (⟨s', m⟩ : Module.State String S) = stB at hStar
  induction hStar generalizing s s' with
  | refl => simp at hCnt
  | step st1 st2 st3 e1 e2 hstep hrest ih =>
    subst hA
    obtain ⟨mid, mMid⟩ := st2
    have hmEq : mMid = m := Module.step_preserve_mod m hstep
    subst mMid
    rw [List.countP_append] at hCnt
    cases hstep with
    | @output ident _ v _ hrule hv =>
      by_cases hio : ident = o
      · subst hio; subst hv
        simp only [List.countP_cons, isOutputEvent_output, beq_self_eq_true, ↓reduceIte,
          List.countP_nil, Nat.zero_add] at hCnt
        have hCnt2 : e2.countP (isOutputEvent ident) = 0 := by omega
        have hNo2 : ∀ w, .output ident w ∉ e2 := by
          intro w hmem
          have := List.countP_eq_zero.mp hCnt2 (.output ident w) hmem
          simp at this
        refine ⟨s, mid, v, [], e2, rfl, by simp, hNo2, @star.refl _ _ (Module.state_transition m) _, hrule, hB ▸ hrest⟩
      · have hbeq : (ident == o) = false := beq_false_of_ne hio
        simp only [List.countP_cons, isOutputEvent_output, hbeq, Bool.false_eq_true, ↓reduceIte,
          List.countP_nil, Nat.zero_add] at hCnt
        obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
        refine ⟨a, b, v0, [.output ident _] ++ pre, post, by simp [htr], ?_, hNoPost,
                @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.output hrule hv) hPre, hRule, hPost⟩
        intro w hmem; grind
    | @input ident _ v _ hrule hv =>
      simp only [List.countP_cons, isOutputEvent_input, Bool.false_eq_true, ↓reduceIte,
        List.countP_nil, Nat.zero_add] at hCnt
      obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
      refine ⟨a, b, v0, [.input ident _] ++ pre, post, by simp [htr], ?_, hNoPost,
              @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.input hrule hv) hPre, hRule, hPost⟩
      intro w hmem; grind
    | @internal r _ hmem hrule =>
      simp only [List.countP_nil, Nat.zero_add] at hCnt
      obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
      refine ⟨a, b, v0, pre, post, by simpa using htr, hNoPre, hNoPost,
              by simpa using @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.internal hmem hrule) hPre, hRule, hPost⟩

private theorem star_split_unique_input {S : Type} (m : StringModule S)
    (i : InternalPort String) {s s' : S} {tr : Trace String}
    (hCnt : tr.countP (isInputEvent i) = 1)
    (hStar : @star _ _ (Module.state_transition m) ⟨s, m⟩ tr ⟨s', m⟩) :
    ∃ a b v pre post,
      tr = pre ++ [.input i ⟨(m.inputs.getIO i).1, v⟩] ++ post ∧
      (∀ w, .input i w ∉ pre) ∧
      (∀ w, .input i w ∉ post) ∧
      @star _ _ (Module.state_transition m) ⟨s, m⟩ pre ⟨a, m⟩ ∧
      (m.inputs.getIO i).2 a v b ∧
      @star _ _ (Module.state_transition m) ⟨b, m⟩ post ⟨s', m⟩ := by
  generalize hA : (⟨s, m⟩ : Module.State String S) = stA at hStar
  generalize hB : (⟨s', m⟩ : Module.State String S) = stB at hStar
  induction hStar generalizing s s' with
  | refl => simp at hCnt
  | step st1 st2 st3 e1 e2 hstep hrest ih =>
    subst hA
    obtain ⟨mid, mMid⟩ := st2
    have hmEq : mMid = m := Module.step_preserve_mod m hstep
    subst mMid
    rw [List.countP_append] at hCnt
    cases hstep with
    | @input ident _ v _ hrule hv =>
      by_cases hii : ident = i
      · subst hii; subst hv
        simp only [List.countP_cons, isInputEvent_input, beq_self_eq_true, ↓reduceIte,
          List.countP_nil, Nat.zero_add] at hCnt
        have hCnt2 : e2.countP (isInputEvent ident) = 0 := by omega
        have hNo2 : ∀ w, .input ident w ∉ e2 := by
          intro w hmem
          have := List.countP_eq_zero.mp hCnt2 (.input ident w) hmem
          simp at this
        refine ⟨s, mid, v, [], e2, rfl, by simp, hNo2, @star.refl _ _ (Module.state_transition m) _, hrule, hB ▸ hrest⟩
      · have hbeq : (ident == i) = false := beq_false_of_ne hii
        simp only [List.countP_cons, isInputEvent_input, hbeq, Bool.false_eq_true, ↓reduceIte,
          List.countP_nil, Nat.zero_add] at hCnt
        obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
        refine ⟨a, b, v0, [.input ident _] ++ pre, post, by simp [htr], ?_, hNoPost,
                @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.input hrule hv) hPre, hRule, hPost⟩
        intro w hmem; grind
    | @output ident _ v _ hrule hv =>
      simp only [List.countP_cons, isInputEvent_output, Bool.false_eq_true, ↓reduceIte,
        List.countP_nil, Nat.zero_add] at hCnt
      obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
      refine ⟨a, b, v0, [.output ident _] ++ pre, post, by simp [htr], ?_, hNoPost,
              @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.output hrule hv) hPre, hRule, hPost⟩
      intro w hmem; grind
    | @internal r _ hmem hrule =>
      simp only [List.countP_nil, Nat.zero_add] at hCnt
      obtain ⟨a, b, v0, pre, post, htr, hNoPre, hNoPost, hPre, hRule, hPost⟩ := ih hCnt rfl hB
      refine ⟨a, b, v0, pre, post, by simpa using htr, hNoPre, hNoPost,
              by simpa using @star.step _ _ (Module.state_transition m) _ _ _ _ _ (Module.step.internal hmem hrule) hPre, hRule, hPost⟩

private theorem contains_eraseAll_iff {α β : Type _} [DecidableEq α]
    (m : AssocList α β) (k p : α) :
    (m.eraseAll k).contains p = (decide (p ≠ k) && m.contains p) := by
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, ← AssocList.contains_find?_isSome_iff, ← AssocList.contains_find?_isSome_iff]
  by_cases h : p = k
  · subst h
    rw [AssocList.find?_eraseAll_eq]; simp
  · rw [AssocList.find?_eraseAll_neq h]; simp [h]

private theorem contains_product_inputs {S₁ S₂ : Type} (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (p : InternalPort String) :
    (m₁.product m₂).inputs.contains p = (m₁.inputs.contains p || m₂.inputs.contains p) := by
  simp only [Module.product, AssocList.lift_append, AssocList.contains_append, AssocList.contains_mapval]

private theorem contains_product_outputs {S₁ S₂ : Type} (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (p : InternalPort String) :
    (m₁.product m₂).outputs.contains p = (m₁.outputs.contains p || m₂.outputs.contains p) := by
  simp only [Module.product, AssocList.lift_append, AssocList.contains_append, AssocList.contains_mapval]

private theorem portIn_liftL_cast {S₁ S₂ S₃ T₁ T₂ : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃}
    {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → Signal T₁} {f₃ : S₃ → Signal T₂}
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₁ s₁) = f₃ s₃)
    (hg1 : m₁.inputs.find? ident = some (Module.liftL (S' := S₂) ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₁ s⟩))
    (hg3 : m₃.inputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hp : portIn m₁ (s₁, s₂) ident v) :
    portIn m₃ s₃ ident v := by
  subst hT
  dsimp only [Module.liftL] at hg1
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

private theorem portIn_liftR_cast {S₁ S₂ S₃ T₁ T₂ : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃}
    {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₂ : S₂ → Signal T₁} {f₃ : S₃ → Signal T₂}
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₂ s₂) = f₃ s₃)
    (hg1 : m₁.inputs.find? ident = some (Module.liftR (S := S₁) ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₂ s⟩))
    (hg3 : m₃.inputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hp : portIn m₁ (s₁, s₂) ident v) :
    portIn m₃ s₃ ident v := by
  subst hT
  dsimp only [Module.liftR] at hg1
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portIn_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

private theorem portOut_liftL_cast {S₁ S₂ S₃ T₁ T₂ : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃}
    {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₁ : S₁ → Signal T₁} {f₃ : S₃ → Signal T₂}
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₁ s₁) = f₃ s₃)
    (hg1 : m₁.outputs.find? ident = some (Module.liftL (S' := S₂) ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₁ s⟩))
    (hg3 : m₃.outputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hp : portOut m₁ (s₁, s₂) ident v) :
    portOut m₃ s₃ ident v := by
  subst hT
  dsimp only [Module.liftL] at hg1
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

private theorem portOut_liftR_cast {S₁ S₂ S₃ T₁ T₂ : Type}
    {m₁ : StringModule (S₁ × S₂)} {m₃ : StringModule S₃}
    {s₁ : S₁} {s₂ : S₂} {s₃ : S₃}
    {ident : InternalPort String} {v : Σ T : Type, T}
    {f₂ : S₂ → Signal T₁} {f₃ : S₃ → Signal T₂}
    (hT : T₁ = T₂) (hf : cast (congrArg Signal hT) (f₂ s₂) = f₃ s₃)
    (hg1 : m₁.outputs.find? ident = some (Module.liftR (S := S₁) ⟨Signal T₁, fun s tok s' => s' = s ∧ tok = f₂ s⟩))
    (hg3 : m₃.outputs.find? ident = some ⟨Signal T₂, fun s tok s' => s' = s ∧ tok = f₃ s⟩)
    (hp : portOut m₁ (s₁, s₂) ident v) :
    portOut m₃ s₃ ident v := by
  subst hT
  dsimp only [Module.liftR] at hg1
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg1)] at hp
  rw [portOut_of_getIO_eq (getIO_of_find?_some hg3)]
  obtain ⟨hEq, ⟨_, htok⟩, _⟩ := hp
  refine ⟨hEq, rfl, by simpa [← hf] using htok⟩

/-- **Main Compositionality Theorem:**
    Wiring output RV channel `o` of `downliftRV m₁` to input RV channel `i` of `downliftRV m₂`
    via 3-wire `rvConnect` refines `downliftRV ((m₁.product m₂).connect' o i)`. -/
theorem downliftRV_connect_refines {S₁ S₂ : Type}
    (m₁ : StringModule S₁) (m₂ : StringModule S₂)
    (hDisj : Disjoint m₁ m₂)
    (o i : InternalPort String)
    (ho : m₁.outputs.contains o) (hi : m₂.inputs.contains i)
    (hTy : (m₁.outputs.getIO o).1 = (m₂.inputs.getIO i).1) :
    rvConnect (downliftRV m₁) (downliftRV m₂) o i
    ⊑_sync
    downliftRV ((m₁.product m₂).connect' o i) := by
  let mc := (m₁.product m₂).connect' o i
  let lhs := rvConnect (downliftRV m₁) (downliftRV m₂) o i
  have hLhsIn : ∀ ident,
      lhs.inputs.find? ident =
        if ident = rvValidPort i ∨ ident = rvDataPort i ∨ ident = rvReadyPort o then none
        else ((downliftRV m₁).inputs.mapVal (fun _ => Module.liftL) ++
              (downliftRV m₂).inputs.mapVal (fun _ => Module.liftR)).find? ident := by
    intro ident
    dsimp only [lhs, rvConnect, Module.connect', Module.product]
    rw [AssocList.lift_append]
    by_cases h3 : ident = rvReadyPort o
    · subst h3; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
    · rw [AssocList.find?_eraseAll_neq h3]
      by_cases h2 : ident = rvDataPort i
      · subst h2; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
      · rw [AssocList.find?_eraseAll_neq h2]
        by_cases h1 : ident = rvValidPort i
        · subst h1; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
        · rw [AssocList.find?_eraseAll_neq h1, if_neg (by grind)]
  have hLhsOut : ∀ ident,
      lhs.outputs.find? ident =
        if ident = rvValidPort o ∨ ident = rvDataPort o ∨ ident = rvReadyPort i then none
        else ((downliftRV m₁).outputs.mapVal (fun _ => Module.liftL) ++
              (downliftRV m₂).outputs.mapVal (fun _ => Module.liftR)).find? ident := by
    intro ident
    dsimp only [lhs, rvConnect, Module.connect', Module.product]
    rw [AssocList.lift_append]
    by_cases h3 : ident = rvReadyPort i
    · subst h3; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
    · rw [AssocList.find?_eraseAll_neq h3]
      by_cases h2 : ident = rvDataPort o
      · subst h2; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
      · rw [AssocList.find?_eraseAll_neq h2]
        by_cases h1 : ident = rvValidPort o
        · subst h1; rw [AssocList.find?_eraseAll_eq, if_pos (by grind)]
        · rw [AssocList.find?_eraseAll_neq h1, if_neg (by grind)]
  have hInDataTyL : ∀ p, p ≠ i → m₁.inputs.contains p → (m₁.inputs.getIO p).1 = (mc.inputs.getIO p).1 := by
    intro p hpi hc1
    dsimp only [mc, Module.connect']
    rw [eraseAll_getIO_ne _ hpi, product_inputs_getIO_left m₁ m₂ hc1]; rfl
  have hInDataTyR : ∀ p, p ≠ i → ¬ m₁.inputs.contains p → (m₂.inputs.getIO p).1 = (mc.inputs.getIO p).1 := by
    intro p hpi hnc1
    dsimp only [mc, Module.connect']
    rw [eraseAll_getIO_ne _ hpi, product_inputs_getIO_right m₁ m₂ hnc1]; rfl
  have hOutDataTyL : ∀ p, p ≠ o → m₁.outputs.contains p → (m₁.outputs.getIO p).1 = (mc.outputs.getIO p).1 := by
    intro p hpo hc1
    dsimp only [mc, Module.connect']
    rw [eraseAll_getIO_ne _ hpo, product_outputs_getIO_left m₁ m₂ hc1]; rfl
  have hOutDataTyR : ∀ p, p ≠ o → ¬ m₁.outputs.contains p → (m₂.outputs.getIO p).1 = (mc.outputs.getIO p).1 := by
    intro p hpo hnc1
    dsimp only [mc, Module.connect']
    rw [eraseAll_getIO_ne _ hpo, product_outputs_getIO_right m₁ m₂ hnc1]; rfl
  have hMI : MatchInterface lhs (downliftRV mc) := by
    apply MatchInterface_simpler <;> intro ident
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal, hLhsIn]
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · have hne2 : rvValidPort p ≠ rvDataPort i := rvValidPort_ne_rvDataPort p i
        have hne3 : rvValidPort p ≠ rvReadyPort o := rvValidPort_ne_rvReadyPort p o
        by_cases hpi : p = i
        · subst hpi
          rw [if_pos (Or.inl rfl), downliftRV_inputs_find?_valid, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne1 : rvValidPort p ≠ rvValidPort i := fun h => hpi (rvValidPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_inputs_find?_valid, downliftRV_inputs_find?_valid,
              downliftRV_inputs_find?_valid, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
            contains_product_inputs]
          cases m₁.inputs.contains p <;> cases m₂.inputs.contains p <;> rfl
      · have hne1 : rvDataPort p ≠ rvValidPort i := fun h => rvValidPort_ne_rvDataPort i p h.symm
        have hne3 : rvDataPort p ≠ rvReadyPort o := fun h => rvReadyPort_ne_rvDataPort o p h.symm
        by_cases hpi : p = i
        · subst hpi
          rw [if_pos (Or.inr (Or.inl rfl)), downliftRV_inputs_find?_data, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne2 : rvDataPort p ≠ rvDataPort i := fun h => hpi (rvDataPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_inputs_find?_data, downliftRV_inputs_find?_data,
              downliftRV_inputs_find?_data, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
            contains_product_inputs]
          by_cases hc1 : m₁.inputs.contains p
          · rw [if_pos hc1, Option.some_or, hc1, Bool.true_or, if_pos rfl, hInDataTyL p hpi hc1]; rfl
          · rw [if_neg hc1, Option.none_or, Bool.eq_false_iff.mpr hc1, Bool.false_or]
            by_cases hc2 : m₂.inputs.contains p
            · rw [if_pos hc2, if_pos hc2, hInDataTyR p hpi hc1]; rfl
            · rw [if_neg hc2, if_neg hc2]
      · have hne1 : rvReadyPort p ≠ rvValidPort i := fun h => rvValidPort_ne_rvReadyPort i p h.symm
        have hne2 : rvReadyPort p ≠ rvDataPort i := rvReadyPort_ne_rvDataPort p i
        by_cases hpo : p = o
        · subst hpo
          rw [if_pos (Or.inr (Or.inr rfl)), downliftRV_inputs_find?_ready, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne3 : rvReadyPort p ≠ rvReadyPort o := fun h => hpo (rvReadyPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_inputs_find?_ready, downliftRV_inputs_find?_ready,
              downliftRV_inputs_find?_ready, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
            contains_product_outputs]
          cases m₁.outputs.contains p <;> cases m₂.outputs.contains p <;> rfl
      · have hne : ¬ (ident = rvValidPort i ∨ ident = rvDataPort i ∨ ident = rvReadyPort o) := by
          grind
        rw [if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
            downliftRV_inputs_find?_other _ _ hv hd hr, downliftRV_inputs_find?_other _ _ hv hd hr,
            downliftRV_inputs_find?_other _ _ hv hd hr]
        rfl
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal, hLhsOut]
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · have hne2 : rvValidPort p ≠ rvDataPort o := rvValidPort_ne_rvDataPort p o
        have hne3 : rvValidPort p ≠ rvReadyPort i := rvValidPort_ne_rvReadyPort p i
        by_cases hpo : p = o
        · subst hpo
          rw [if_pos (Or.inl rfl), downliftRV_outputs_find?_valid, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne1 : rvValidPort p ≠ rvValidPort o := fun h => hpo (rvValidPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_outputs_find?_valid, downliftRV_outputs_find?_valid,
              downliftRV_outputs_find?_valid, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
            contains_product_outputs]
          cases m₁.outputs.contains p <;> cases m₂.outputs.contains p <;> rfl
      · have hne1 : rvDataPort p ≠ rvValidPort o := fun h => rvValidPort_ne_rvDataPort o p h.symm
        have hne3 : rvDataPort p ≠ rvReadyPort i := fun h => rvReadyPort_ne_rvDataPort i p h.symm
        by_cases hpo : p = o
        · subst hpo
          rw [if_pos (Or.inr (Or.inl rfl)), downliftRV_outputs_find?_data, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne2 : rvDataPort p ≠ rvDataPort o := fun h => hpo (rvDataPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_outputs_find?_data, downliftRV_outputs_find?_data,
              downliftRV_outputs_find?_data, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
            contains_product_outputs]
          by_cases hc1 : m₁.outputs.contains p
          · rw [if_pos hc1, Option.some_or, hc1, Bool.true_or, if_pos rfl, hOutDataTyL p hpo hc1]; rfl
          · rw [if_neg hc1, Option.none_or, Bool.eq_false_iff.mpr hc1, Bool.false_or]
            by_cases hc2 : m₂.outputs.contains p
            · rw [if_pos hc2, if_pos hc2, hOutDataTyR p hpo hc1]; rfl
            · rw [if_neg hc2, if_neg hc2]
      · have hne1 : rvReadyPort p ≠ rvValidPort o := fun h => rvValidPort_ne_rvReadyPort o p h.symm
        have hne2 : rvReadyPort p ≠ rvDataPort o := rvReadyPort_ne_rvDataPort p o
        by_cases hpi : p = i
        · subst hpi
          rw [if_pos (Or.inr (Or.inr rfl)), downliftRV_outputs_find?_ready, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]; rfl
        · have hne3 : rvReadyPort p ≠ rvReadyPort i := fun h => hpi (rvReadyPort_inj h)
          rw [if_neg (by grind), append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
              downliftRV_outputs_find?_ready, downliftRV_outputs_find?_ready,
              downliftRV_outputs_find?_ready, option_map_or, option_map_fst_liftL,
              option_map_fst_liftR, option_map_fst_ite, option_map_fst_ite, option_map_fst_ite]
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
            contains_product_inputs]
          cases m₁.inputs.contains p <;> cases m₂.inputs.contains p <;> rfl
      · have hne : ¬ (ident = rvValidPort o ∨ ident = rvDataPort o ∨ ident = rvReadyPort i) := by
          grind
        rw [if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
            downliftRV_outputs_find?_other _ _ hv hd hr, downliftRV_outputs_find?_other _ _ hv hd hr,
            downliftRV_outputs_find?_other _ _ hv hd hr]
        rfl
  refine ⟨hMI, fun ⟨st₁, st₂⟩ hValid => ?_⟩
  obtain ⟨⟨hInit₁, hInit₂⟩, hInts⟩ := hValid
  simp only [lhs, rvConnect, Module.connect', Module.product, List.mem_cons,
    forall_eq_or_imp] at hInts
  obtain ⟨hConnReady, hConnData, hConnValid, _⟩ := hInts
  have hncIn1_i : ¬ m₁.inputs.contains i := fun hc => not_contains_of_disjoint hDisj.1 hc hi
  -- Extract the 3 wire equalities (`outValid o = inValid i`, `outData o = inData i`, `inReady i = outReady o`)
  have hOutVal_get : ((downliftRV m₁).product (downliftRV m₂)).outputs.getIO (rvValidPort o) =
      Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid o⟩ := by
    have hc : (downliftRV m₁).outputs.contains (rvValidPort o) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_outputs_find?_valid, if_pos ho]; rfl
    rw [product_outputs_getIO_left _ _ hc, getIO_of_find?_some (by rw [downliftRV_outputs_find?_valid, if_pos ho])]
  have hInVal_get : ((downliftRV m₁).product (downliftRV m₂)).inputs.getIO (rvValidPort i) =
      Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid i⟩ := by
    have hnc : ¬ (downliftRV m₁).inputs.contains (rvValidPort i) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_inputs_find?_valid, if_neg hncIn1_i]; simp
    rw [product_inputs_getIO_right _ _ hnc, getIO_of_find?_some (by rw [downliftRV_inputs_find?_valid, if_pos hi])]
  have hValidEq : st₁.outValid o = st₂.inValid i := by
    rw [Module.connect''_dep_rw
      (x' := Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid o⟩)
      (y' := Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid i⟩)
      hOutVal_get.symm hInVal_get.symm] at hConnValid
    dsimp only [Module.liftL, Module.liftR] at hConnValid
    obtain ⟨⟨mid₁, mid₂⟩, v, ⟨⟨hm1, hv1⟩, hm2⟩, ⟨⟨_, hv2⟩, _⟩⟩ := hConnValid.1 rfl
    dsimp only at hm1 hm2 hv1 hv2
    subst hm1; subst hm2; rw [mp_self_eq, hv1] at hv2; assumption
  have hOutDat_get : (((downliftRV m₁).product (downliftRV m₂)).connect' (rvValidPort o) (rvValidPort i)).outputs.getIO (rvDataPort o) =
      Module.liftL ⟨Signal (m₁.outputs.getIO o).1, fun st tok st' => st' = st ∧ tok = st.outData o⟩ := by
    dsimp only [Module.connect']
    rw [eraseAll_getIO_ne _ (fun h => rvValidPort_ne_rvDataPort o o h.symm)]
    have hc : (downliftRV m₁).outputs.contains (rvDataPort o) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_outputs_find?_data, if_pos ho]; rfl
    rw [product_outputs_getIO_left _ _ hc, getIO_of_find?_some (by rw [downliftRV_outputs_find?_data, if_pos ho])]
  have hInDat_get : (((downliftRV m₁).product (downliftRV m₂)).connect' (rvValidPort o) (rvValidPort i)).inputs.getIO (rvDataPort i) =
      Module.liftR ⟨Signal (m₂.inputs.getIO i).1, fun st tok st' => st' = st ∧ tok = st.inData i⟩ := by
    dsimp only [Module.connect']
    rw [eraseAll_getIO_ne _ (fun h => rvValidPort_ne_rvDataPort i i h.symm)]
    have hnc : ¬ (downliftRV m₁).inputs.contains (rvDataPort i) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_inputs_find?_data, if_neg hncIn1_i]; simp
    rw [product_inputs_getIO_right _ _ hnc, getIO_of_find?_some (by rw [downliftRV_inputs_find?_data, if_pos hi])]
  have hDataEq : cast (congrArg Signal hTy) (st₁.outData o) = st₂.inData i := by
    rw [Module.connect''_dep_rw
      (x' := Module.liftL ⟨Signal (m₁.outputs.getIO o).1, fun st tok st' => st' = st ∧ tok = st.outData o⟩)
      (y' := Module.liftR ⟨Signal (m₂.inputs.getIO i).1, fun st tok st' => st' = st ∧ tok = st.inData i⟩)
      hOutDat_get.symm hInDat_get.symm] at hConnData
    dsimp only [Module.liftL, Module.liftR] at hConnData
    obtain ⟨⟨mid₁, mid₂⟩, v, ⟨⟨hm1, hv1⟩, hm2⟩, ⟨⟨_, hv2⟩, _⟩⟩ := hConnData.1 (congrArg Signal hTy)
    dsimp only at hm1 hm2 hv1 hv2
    subst hm1; subst hm2
    rw [hv1, mp_eq_cast _ (congrArg Signal hTy)] at hv2
    assumption
  have hOutRdy_get : ((((downliftRV m₁).product (downliftRV m₂)).connect' (rvValidPort o) (rvValidPort i)).connect' (rvDataPort o) (rvDataPort i)).outputs.getIO (rvReadyPort i) =
      Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady i⟩ := by
    dsimp only [Module.connect']
    rw [eraseAll_getIO_ne _ (rvReadyPort_ne_rvDataPort i o),
        eraseAll_getIO_ne _ (fun h => rvValidPort_ne_rvReadyPort o i h.symm)]
    have hnc : ¬ (downliftRV m₁).outputs.contains (rvReadyPort i) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_outputs_find?_ready, if_neg hncIn1_i]; simp
    rw [product_outputs_getIO_right _ _ hnc, getIO_of_find?_some (by rw [downliftRV_outputs_find?_ready, if_pos hi])]
  have hInRdy_get : ((((downliftRV m₁).product (downliftRV m₂)).connect' (rvValidPort o) (rvValidPort i)).connect' (rvDataPort o) (rvDataPort i)).inputs.getIO (rvReadyPort o) =
      Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady o⟩ := by
    dsimp only [Module.connect']
    rw [eraseAll_getIO_ne _ (rvReadyPort_ne_rvDataPort o i),
        eraseAll_getIO_ne _ (fun h => rvValidPort_ne_rvReadyPort i o h.symm)]
    have hc : (downliftRV m₁).inputs.contains (rvReadyPort o) := by
      rw [← AssocList.contains_find?_isSome_iff, downliftRV_inputs_find?_ready, if_pos ho]; rfl
    rw [product_inputs_getIO_left _ _ hc, getIO_of_find?_some (by rw [downliftRV_inputs_find?_ready, if_pos ho])]
  have hReadyEq : st₂.inReady i = st₁.outReady o := by
    rw [Module.connect''_dep_rw
      (x' := Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady i⟩)
      (y' := Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady o⟩)
      hOutRdy_get.symm hInRdy_get.symm] at hConnReady
    dsimp only [Module.liftL, Module.liftR] at hConnReady
    obtain ⟨⟨mid₁, mid₂⟩, v, ⟨⟨hm2, hv1⟩, hm1⟩, ⟨⟨_, hv2⟩, _⟩⟩ := hConnReady.1 rfl
    dsimp only at hm1 hm2 hv1 hv2
    subst hm1; subst hm2; rw [mp_self_eq, hv1] at hv2; assumption
  have hInDummy : ∀ p, p = i → (mc.inputs.getIO p).1 = PUnit := by
    intro p hpi; subst hpi
    unfold mc Module.connect' PortMap.getIO
    rw [AssocList.find?_eraseAll_eq]; rfl
  have hOutDummy : ∀ p, p = o → (mc.outputs.getIO p).1 = PUnit := by
    intro p hpo; subst hpo
    unfold mc Module.connect' PortMap.getIO
    rw [AssocList.find?_eraseAll_eq]; rfl
  let stC : RVStreamState mc := {
    stateSeq := fun t => (st₁.stateSeq t, st₂.stateSeq t)
    inValid  := fun p => if m₁.inputs.contains p then st₁.inValid p else st₂.inValid p
    inReady  := fun p => if m₁.inputs.contains p then st₁.inReady p else st₂.inReady p
    inData   := fun p =>
      if hpi : p = i then cast (congrArg Signal (hInDummy p hpi).symm) (fun _ => PUnit.unit)
      else if hc1 : m₁.inputs.contains p then cast (congrArg Signal (hInDataTyL p hpi hc1)) (st₁.inData p)
      else cast (congrArg Signal (hInDataTyR p hpi hc1)) (st₂.inData p)
    outValid := fun p => if m₁.outputs.contains p then st₁.outValid p else st₂.outValid p
    outReady := fun p => if m₁.outputs.contains p then st₁.outReady p else st₂.outReady p
    outData  := fun p =>
      if hpo : p = o then cast (congrArg Signal (hOutDummy p hpo).symm) (fun _ => PUnit.unit)
      else if hc1 : m₁.outputs.contains p then cast (congrArg Signal (hOutDataTyL p hpo hc1)) (st₁.outData p)
      else cast (congrArg Signal (hOutDataTyR p hpo hc1)) (st₂.outData p)
  }
  have hMcIn1 : ∀ p, p ≠ i → m₁.inputs.contains p → mc.inputs.contains p := by
    intro p hpi hc1
    simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
      contains_product_inputs, hc1, Bool.true_or]
  have hMcIn2 : ∀ p, p ≠ i → m₂.inputs.contains p → mc.inputs.contains p := by
    intro p hpi hc2
    simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
      contains_product_inputs, hc2, Bool.or_true]
  have hMcOut1 : ∀ p, p ≠ o → m₁.outputs.contains p → mc.outputs.contains p := by
    intro p hpo hc1
    simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
      contains_product_outputs, hc1, Bool.true_or]
  have hMcOut2 : ∀ p, p ≠ o → m₂.outputs.contains p → mc.outputs.contains p := by
    intro p hpo hc2
    simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
      contains_product_outputs, hc2, Bool.or_true]
  obtain ⟨hI1, hS1⟩ := hInit₁
  obtain ⟨hI2, hS2⟩ := hInit₂
  refine ⟨stC, ?_, ?_, ?_⟩
  -- 1. Prove `syncValid (downliftRV mc) stC` via 5-segment trace splice
  · simp only [syncValid, downliftRV, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨hI1, hI2⟩, fun t => ?_⟩
    obtain ⟨tr₁, hM1, hStar1⟩ := hS1 t
    obtain ⟨tr₂, hM2, hStar2⟩ := hS2 t
    have hFireIff : (st₁.outValid o t = 1#1 ∧ st₁.outReady o t = 1#1) ↔
                    (st₂.inValid i t = 1#1 ∧ st₂.inReady i t = 1#1) := by
      rw [hValidEq, hReadyEq]
    by_cases hFire : st₁.outValid o t = 1#1 ∧ st₁.outReady o t = 1#1
    · have hFire2 : st₂.inValid i t = 1#1 ∧ st₂.inReady i t = 1#1 := hFireIff.mp hFire
      have hCntO : tr₁.countP (isOutputEvent o) = 1 := by
        simpa only [ho, hFire.1, hFire.2, and_self, ↓reduceIte] using hM1.2.1 o
      have hCntI : tr₂.countP (isInputEvent i) = 1 := by
        simpa only [hi, hFire2.1, hFire2.2, and_self, ↓reduceIte] using hM2.1 i
      obtain ⟨a₁, b₁, v₁, pre₁, post₁, htr1, hNoO_pre1, hNoO_post1, hPre1, hRuleO, hPost1⟩ :=
        star_split_unique_output m₁ o hCntO hStar1
      obtain ⟨a₂, b₂, v₂, pre₂, post₂, htr2, hNoI_pre2, hNoI_post2, hPre2, hRuleI, hPost2⟩ :=
        star_split_unique_input m₂ i hCntI hStar2
      have hv1_eq : (⟨(m₁.outputs.getIO o).1, v₁⟩ : Σ T, T) = ⟨(m₁.outputs.getIO o).1, st₁.outData o t⟩ :=
        hM1.2.2.2 o _ (htr1 ▸ by simp)
      have hv2_eq : (⟨(m₂.inputs.getIO i).1, v₂⟩ : Σ T, T) = ⟨(m₂.inputs.getIO i).1, st₂.inData i t⟩ :=
        hM2.2.2.1 i _ (htr2 ▸ by simp)
      have hv1 : v₁ = st₁.outData o t := eq_of_heq (Sigma.mk.inj hv1_eq).2
      have hv2 : v₂ = st₂.inData i t := eq_of_heq (Sigma.mk.inj hv2_eq).2
      have hConnStep : @star _ _ (Module.state_transition mc)
          ⟨(a₁, a₂), mc⟩ [] ⟨(b₁, b₂), mc⟩ := by
        apply @star.plus_one _ _ (Module.state_transition mc)
        apply Module.step.internal (r := Module.connect'' ((m₁.product m₂).outputs.getIO o).2 ((m₁.product m₂).inputs.getIO i).2)
        · simp [mc, Module.connect']
        · have hgO := product_outputs_getIO_left m₁ m₂ ho
          have hgI := product_inputs_getIO_right m₁ m₂ hncIn1_i
          rw [Module.connect''_dep_rw (x' := Module.liftL (m₁.outputs.getIO o))
            (y' := Module.liftR (m₂.inputs.getIO i)) hgO.symm hgI.symm]
          refine ⟨fun wf => ⟨(b₁, a₂), v₁, ⟨hRuleO, rfl⟩, ?_, rfl⟩, fun hne => hne hTy⟩
          have hCastV : wf.mp v₁ = v₂ := by rw [hv1, hv2]; apply mp_eq_of_cast_signal hDataEq t
          simpa [hCastV] using hRuleI
      have hS1_pre  := star_liftL_connect m₁ m₂ hDisj o i hi (st₂.stateSeq t) hNoO_pre1 hPre1
      have hS2_pre  := star_liftR_connect m₁ m₂ hDisj o i ho a₁ hNoI_pre2 hPre2
      have hS1_post := star_liftL_connect m₁ m₂ hDisj o i hi b₂ hNoO_post1 hPost1
      have hS2_post := star_liftR_connect m₁ m₂ hDisj o i ho (st₁.stateSeq (t + 1)) hNoI_post2 hPost2
      have hChain : @star _ _ (Module.state_transition mc)
          ⟨(st₁.stateSeq t, st₂.stateSeq t), mc⟩ (pre₁ ++ pre₂ ++ post₁ ++ post₂)
          ⟨(st₁.stateSeq (t + 1), st₂.stateSeq (t + 1)), mc⟩ := by
        have h12 := @star.trans_star _ _ (Module.state_transition mc) _ _ _ _ _ hS1_pre hS2_pre
        have h123 := @star.trans_star _ _ (Module.state_transition mc) _ _ _ _ _ h12 hConnStep
        have h1234 := @star.trans_star _ _ (Module.state_transition mc) _ _ _ _ _ h123 hS1_post
        simpa [List.append_assoc] using @star.trans_star _ _ (Module.state_transition mc) _ _ _ _ _ h1234 hS2_post
      refine ⟨pre₁ ++ pre₂ ++ post₁ ++ post₂, ⟨?_, ?_, ?_, ?_⟩, hChain⟩
      · intro p
        have h1p := hM1.1 p; rw [htr1] at h1p
        have h2p := hM2.1 p; rw [htr2] at h2p
        simp only [List.countP_append, List.countP_cons, List.countP_nil,
          isInputEvent_input, isInputEvent_output, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1p h2p ⊢
        by_cases hpi : p = i
        · subst hpi
          simp only [hncIn1_i, Bool.false_eq_true, false_and, ↓reduceIte, hi, hFire2.1, hFire2.2,
            true_and, beq_self_eq_true, mc, Module.connect', contains_eraseAll_iff, ne_eq,
            not_true_eq_false, decide_false, Bool.false_and] at h1p h2p ⊢
          omega
        · have hbeq : (i == p) = false := beq_false_of_ne (Ne.symm hpi)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1p h2p
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
            contains_product_inputs, stC]
          by_cases hc1 : m₁.inputs.contains p
          · have hnc2 : ¬ m₂.inputs.contains p := not_contains_of_disjoint hDisj.1 hc1
            simp only [hc1, hnc2, Bool.false_eq_true, Bool.true_or, ↓reduceIte, false_and, true_and] at h1p h2p ⊢; omega
          · simp only [hc1, Bool.false_eq_true, Bool.false_or, ↓reduceIte, false_and] at h1p h2p ⊢; omega
      · intro p
        have h1p := hM1.2.1 p; rw [htr1] at h1p
        have h2p := hM2.2.1 p; rw [htr2] at h2p
        simp only [List.countP_append, List.countP_cons, List.countP_nil,
          isOutputEvent_output, isOutputEvent_input, Bool.false_eq_true, ↓reduceIte, Nat.zero_add] at h1p h2p ⊢
        by_cases hpo : p = o
        · subst hpo
          have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 ho
          simp only [ho, hFire.1, hFire.2, true_and, hnc2, Bool.false_eq_true, false_and, ↓reduceIte,
            beq_self_eq_true, mc, Module.connect', contains_eraseAll_iff, ne_eq,
            not_true_eq_false, decide_false, Bool.false_and] at h1p h2p ⊢
          omega
        · have hbeq : (o == p) = false := beq_false_of_ne (Ne.symm hpo)
          simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero] at h1p h2p
          simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
            contains_product_outputs, stC]
          by_cases hc1 : m₁.outputs.contains p
          · have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 hc1
            simp only [hc1, hnc2, Bool.false_eq_true, Bool.true_or, ↓reduceIte, false_and, true_and] at h1p h2p ⊢; omega
          · simp only [hc1, Bool.false_eq_true, Bool.false_or, ↓reduceIte, false_and] at h1p h2p ⊢; omega
      · intro p v hmem
        simp only [List.mem_append] at hmem
        have hIn1Or2 : .input p v ∈ tr₁ ∨ .input p v ∈ tr₂ := by
          rw [htr1, htr2]; simp only [List.mem_append]; grind
        have hpi : p ≠ i := by
          intro heq; subst heq
          rcases hmem with ((h | h) | h) | h
          · have h0 : tr₁.countP (isInputEvent p) = 0 := by
              rw [hM1.1 p]; simp only [hncIn1_i, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) (htr1 ▸ by simp [h]); simp at this
          · apply hNoI_pre2 v h
          · have h0 : tr₁.countP (isInputEvent p) = 0 := by
              rw [hM1.1 p]; simp only [hncIn1_i, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) (htr1 ▸ by simp [h]); simp at this
          · apply hNoI_post2 v h
        rcases hIn1Or2 with hIn1 | hIn2
        · have hc1 : m₁.inputs.contains p := by
            by_contra hnc
            have h0 : tr₁.countP (isInputEvent p) = 0 := by
              rw [hM1.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) hIn1; simp at this
          rw [hM1.2.2.1 p v hIn1]; dsimp only [stC]; rw [dif_neg hpi, dif_pos hc1]
          apply sigma_cast_signal (hInDataTyL p hpi hc1) (st₁.inData p) t
        · have hc2 : m₂.inputs.contains p := by
            by_contra hnc
            have h0 : tr₂.countP (isInputEvent p) = 0 := by
              rw [hM2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) hIn2; simp at this
          have hnc1 : ¬ m₁.inputs.contains p := fun hc1 => not_contains_of_disjoint hDisj.1 hc1 hc2
          rw [hM2.2.2.1 p v hIn2]; dsimp only [stC]; rw [dif_neg hpi, dif_neg hnc1]
          apply sigma_cast_signal (hInDataTyR p hpi hnc1) (st₂.inData p) t
      · intro p v hmem
        simp only [List.mem_append] at hmem
        have hOut1Or2 : .output p v ∈ tr₁ ∨ .output p v ∈ tr₂ := by
          rw [htr1, htr2]; simp only [List.mem_append]; grind
        have hpo : p ≠ o := by
          intro heq; subst heq
          rcases hmem with ((h | h) | h) | h
          · apply hNoO_pre1 v h
          · have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 ho
            have h0 : tr₂.countP (isOutputEvent p) = 0 := by
              rw [hM2.2.1 p]; simp only [hnc2, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) (htr2 ▸ by simp [h]); simp at this
          · apply hNoO_post1 v h
          · have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 ho
            have h0 : tr₂.countP (isOutputEvent p) = 0 := by
              rw [hM2.2.1 p]; simp only [hnc2, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) (htr2 ▸ by simp [h]); simp at this
        rcases hOut1Or2 with hOut1 | hOut2
        · have hc1 : m₁.outputs.contains p := by
            by_contra hnc
            have h0 : tr₁.countP (isOutputEvent p) = 0 := by
              rw [hM1.2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) hOut1; simp at this
          rw [hM1.2.2.2 p v hOut1]; dsimp only [stC]; rw [dif_neg hpo, dif_pos hc1]
          apply sigma_cast_signal (hOutDataTyL p hpo hc1) (st₁.outData p) t
        · have hc2 : m₂.outputs.contains p := by
            by_contra hnc
            have h0 : tr₂.countP (isOutputEvent p) = 0 := by
              rw [hM2.2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) hOut2; simp at this
          have hnc1 : ¬ m₁.outputs.contains p := fun hc1 => not_contains_of_disjoint hDisj.2 hc1 hc2
          rw [hM2.2.2.2 p v hOut2]; dsimp only [stC]; rw [dif_neg hpo, dif_neg hnc1]
          apply sigma_cast_signal (hOutDataTyR p hpo hnc1) (st₂.outData p) t
    · have hNotFire2 : ¬ (st₂.inValid i t = 1#1 ∧ st₂.inReady i t = 1#1) := fun h => hFire (hFireIff.mpr h)
      have hNoO : ∀ v, .output o v ∉ tr₁ := by
        intro v hmem
        have h0 : tr₁.countP (isOutputEvent o) = 0 := by
          rw [hM1.2.1 o]; simp only [hFire, and_false, ↓reduceIte]
        have := List.countP_eq_zero.mp h0 (.output o v) hmem; simp at this
      have hNoI : ∀ v, .input i v ∉ tr₂ := by
        intro v hmem
        have h0 : tr₂.countP (isInputEvent i) = 0 := by
          rw [hM2.1 i]; simp only [hNotFire2, and_false, ↓reduceIte]
        have := List.countP_eq_zero.mp h0 (.input i v) hmem; simp at this
      have hL := star_liftL_connect m₁ m₂ hDisj o i hi (st₂.stateSeq t) hNoO hStar1
      have hR := star_liftR_connect m₁ m₂ hDisj o i ho (st₁.stateSeq (t + 1)) hNoI hStar2
      refine ⟨tr₁ ++ tr₂, ⟨?_, ?_, ?_, ?_⟩, @star.trans_star _ _ (Module.state_transition mc) _ _ _ _ _ hL hR⟩
      · intro p
        rw [List.countP_append, hM1.1 p, hM2.1 p]
        by_cases hpi : p = i
        · subst hpi
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte,
            hncIn1_i, hNotFire2, and_false]
        · simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpi, Bool.true_and,
            contains_product_inputs, stC]
          by_cases hc1 : m₁.inputs.contains p
          · have hnc2 : ¬ m₂.inputs.contains p := not_contains_of_disjoint hDisj.1 hc1
            simp only [hc1, hnc2, Bool.false_eq_true, Bool.true_or, ↓reduceIte, false_and, true_and, Nat.add_zero]
          · simp only [hc1, Bool.false_eq_true, Bool.false_or, ↓reduceIte, false_and, Nat.zero_add]
      · intro p
        rw [List.countP_append, hM1.2.1 p, hM2.2.1 p]
        by_cases hpo : p = o
        · subst hpo
          have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 ho
          simp only [mc, Module.connect', contains_eraseAll_iff, ne_eq, not_true_eq_false,
            decide_false, Bool.false_and, Bool.false_eq_true, false_and, ↓reduceIte,
            hnc2, hFire, and_false]
        · simp only [mc, Module.connect', contains_eraseAll_iff, decide_eq_true hpo, Bool.true_and,
            contains_product_outputs, stC]
          by_cases hc1 : m₁.outputs.contains p
          · have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 hc1
            simp only [hc1, hnc2, Bool.false_eq_true, Bool.true_or, ↓reduceIte, false_and, true_and, Nat.add_zero]
          · simp only [hc1, Bool.false_eq_true, Bool.false_or, ↓reduceIte, false_and, Nat.zero_add]
      · intro p v hmem
        rw [List.mem_append] at hmem
        have hpi : p ≠ i := by
          intro heq; subst heq
          rcases hmem with h1 | h2
          · have h0 : tr₁.countP (isInputEvent p) = 0 := by
              rw [hM1.1 p]; simp only [hncIn1_i, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) h1; simp at this
          · apply hNoI v h2
        rcases hmem with h1 | h2
        · have hc1 : m₁.inputs.contains p := by
            by_contra hnc
            have h0 : tr₁.countP (isInputEvent p) = 0 := by
              rw [hM1.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) h1; simp at this
          rw [hM1.2.2.1 p v h1]; dsimp only [stC]; rw [dif_neg hpi, dif_pos hc1]
          apply sigma_cast_signal (hInDataTyL p hpi hc1) (st₁.inData p) t
        · have hc2 : m₂.inputs.contains p := by
            by_contra hnc
            have h0 : tr₂.countP (isInputEvent p) = 0 := by
              rw [hM2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.input p v) h2; simp at this
          have hnc1 : ¬ m₁.inputs.contains p := fun hc1 => not_contains_of_disjoint hDisj.1 hc1 hc2
          rw [hM2.2.2.1 p v h2]; dsimp only [stC]; rw [dif_neg hpi, dif_neg hnc1]
          apply sigma_cast_signal (hInDataTyR p hpi hnc1) (st₂.inData p) t
      · intro p v hmem
        rw [List.mem_append] at hmem
        have hpo : p ≠ o := by
          intro heq; subst heq
          rcases hmem with h1 | h2
          · apply hNoO v h1
          · have hnc2 : ¬ m₂.outputs.contains p := not_contains_of_disjoint hDisj.2 ho
            have h0 : tr₂.countP (isOutputEvent p) = 0 := by
              rw [hM2.2.1 p]; simp only [hnc2, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) h2; simp at this
        rcases hmem with h1 | h2
        · have hc1 : m₁.outputs.contains p := by
            by_contra hnc
            have h0 : tr₁.countP (isOutputEvent p) = 0 := by
              rw [hM1.2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) h1; simp at this
          rw [hM1.2.2.2 p v h1]; dsimp only [stC]; rw [dif_neg hpo, dif_pos hc1]
          apply sigma_cast_signal (hOutDataTyL p hpo hc1) (st₁.outData p) t
        · have hc2 : m₂.outputs.contains p := by
            by_contra hnc
            have h0 : tr₂.countP (isOutputEvent p) = 0 := by
              rw [hM2.2.1 p]; simp only [hnc, Bool.false_eq_true, false_and, ↓reduceIte]
            have := List.countP_eq_zero.mp h0 (.output p v) h2; simp at this
          have hnc1 : ¬ m₁.outputs.contains p := fun hc1 => not_contains_of_disjoint hDisj.2 hc1 hc2
          rw [hM2.2.2.2 p v h2]; dsimp only [stC]; rw [dif_neg hpo, dif_neg hnc1]
          apply sigma_cast_signal (hOutDataTyR p hpo hnc1) (st₂.outData p) t
  -- 2. Transfer `portIn`
  · intro ident v hp
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · by_cases hpi : p = i
      · subst hpi; exfalso; apply portIn_false_of_none (by rw [hLhsIn, if_pos (Or.inl rfl)]) hp
      · have hne : ¬ (rvValidPort p = rvValidPort i ∨ rvValidPort p = rvDataPort i ∨ rvValidPort p = rvReadyPort o) := by
          have h1 : rvValidPort p ≠ rvValidPort i := fun h => hpi (rvValidPort_inj h)
          have h2 := rvValidPort_ne_rvDataPort p i
          have h3 := rvValidPort_ne_rvReadyPort p o
          grind
        by_cases hc1 : m₁.inputs.contains p
        · have hf1 : lhs.inputs.find? (rvValidPort p) =
              some (Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩) := by
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_inputs_find?_valid, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).inputs.find? (rvValidPort p) =
              some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩ := by
            rw [downliftRV_inputs_find?_valid, if_pos (hMcIn1 p hpi hc1)]
          refine portIn_transfer_liftL_sig hf1 hf2 (by dsimp only [stC]; rw [if_pos hc1]) hp
        · by_cases hc2 : m₂.inputs.contains p
          · have hf1 : lhs.inputs.find? (rvValidPort p) =
                some (Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩) := by
              rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_inputs_find?_valid, if_neg hc1, downliftRV_inputs_find?_valid, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).inputs.find? (rvValidPort p) =
                some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inValid p⟩ := by
              rw [downliftRV_inputs_find?_valid, if_pos (hMcIn2 p hpi hc2)]
            refine portIn_transfer_liftR_sig hf1 hf2 (by dsimp only [stC]; rw [if_neg hc1]) hp
          · exfalso; apply portIn_false_of_none ?_ hp
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_inputs_find?_valid, if_neg hc1, downliftRV_inputs_find?_valid, if_neg hc2]; rfl
    · by_cases hpi : p = i
      · subst hpi; exfalso; apply portIn_false_of_none (by rw [hLhsIn, if_pos (Or.inr (Or.inl rfl))]) hp
      · have hne : ¬ (rvDataPort p = rvValidPort i ∨ rvDataPort p = rvDataPort i ∨ rvDataPort p = rvReadyPort o) := by
          have h1 : rvDataPort p ≠ rvValidPort i := fun h => rvValidPort_ne_rvDataPort i p h.symm
          have h2 : rvDataPort p ≠ rvDataPort i := fun h => hpi (rvDataPort_inj h)
          have h3 : rvDataPort p ≠ rvReadyPort o := fun h => rvReadyPort_ne_rvDataPort o p h.symm
          grind
        by_cases hc1 : m₁.inputs.contains p
        · have hf1 : lhs.inputs.find? (rvDataPort p) =
              some (Module.liftL ⟨Signal (m₁.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩) := by
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_inputs_find?_data, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).inputs.find? (rvDataPort p) =
              some ⟨Signal (mc.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩ := by
            rw [downliftRV_inputs_find?_data, if_pos (hMcIn1 p hpi hc1)]
          have hDat : cast (congrArg Signal (hInDataTyL p hpi hc1)) (st₁.inData p) = stC.inData p := by
            dsimp only [stC]; rw [dif_neg hpi, dif_pos hc1]
          refine portIn_liftL_cast (hInDataTyL p hpi hc1) hDat hf1 hf2 hp
        · by_cases hc2 : m₂.inputs.contains p
          · have hf1 : lhs.inputs.find? (rvDataPort p) =
                some (Module.liftR ⟨Signal (m₂.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩) := by
              rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_inputs_find?_data, if_neg hc1, downliftRV_inputs_find?_data, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).inputs.find? (rvDataPort p) =
                some ⟨Signal (mc.inputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.inData p⟩ := by
              rw [downliftRV_inputs_find?_data, if_pos (hMcIn2 p hpi hc2)]
            have hDat : cast (congrArg Signal (hInDataTyR p hpi hc1)) (st₂.inData p) = stC.inData p := by
              dsimp only [stC]; rw [dif_neg hpi, dif_neg hc1]
            refine portIn_liftR_cast (hInDataTyR p hpi hc1) hDat hf1 hf2 hp
          · exfalso; apply portIn_false_of_none ?_ hp
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_inputs_find?_data, if_neg hc1, downliftRV_inputs_find?_data, if_neg hc2]; rfl
    · by_cases hpo : p = o
      · subst hpo; exfalso; apply portIn_false_of_none (by rw [hLhsIn, if_pos (Or.inr (Or.inr rfl))]) hp
      · have hne : ¬ (rvReadyPort p = rvValidPort i ∨ rvReadyPort p = rvDataPort i ∨ rvReadyPort p = rvReadyPort o) := by
          have h1 : rvReadyPort p ≠ rvValidPort i := fun h => rvValidPort_ne_rvReadyPort i p h.symm
          have h2 := rvReadyPort_ne_rvDataPort p i
          have h3 : rvReadyPort p ≠ rvReadyPort o := fun h => hpo (rvReadyPort_inj h)
          grind
        by_cases hc1 : m₁.outputs.contains p
        · have hf1 : lhs.inputs.find? (rvReadyPort p) =
              some (Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩) := by
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_inputs_find?_ready, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).inputs.find? (rvReadyPort p) =
              some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩ := by
            rw [downliftRV_inputs_find?_ready, if_pos (hMcOut1 p hpo hc1)]
          refine portIn_transfer_liftL_sig hf1 hf2 (by dsimp only [stC]; rw [if_pos hc1]) hp
        · by_cases hc2 : m₂.outputs.contains p
          · have hf1 : lhs.inputs.find? (rvReadyPort p) =
                some (Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩) := by
              rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_inputs_find?_ready, if_neg hc1, downliftRV_inputs_find?_ready, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).inputs.find? (rvReadyPort p) =
                some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outReady p⟩ := by
              rw [downliftRV_inputs_find?_ready, if_pos (hMcOut2 p hpo hc2)]
            refine portIn_transfer_liftR_sig hf1 hf2 (by dsimp only [stC]; rw [if_neg hc1]) hp
          · exfalso; apply portIn_false_of_none ?_ hp
            rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_inputs_find?_ready, if_neg hc1, downliftRV_inputs_find?_ready, if_neg hc2]; rfl
    · have hne : ¬ (ident = rvValidPort i ∨ ident = rvDataPort i ∨ ident = rvReadyPort o) := by
        grind
      exfalso; apply portIn_false_of_none ?_ hp
      rw [hLhsIn, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
          downliftRV_inputs_find?_other _ _ hv hd hr, downliftRV_inputs_find?_other _ _ hv hd hr]; rfl
  -- 3. Transfer `portOut`
  · intro ident v hp
    rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
    · by_cases hpo : p = o
      · subst hpo; exfalso; apply portOut_false_of_none (by rw [hLhsOut, if_pos (Or.inl rfl)]) hp
      · have hne : ¬ (rvValidPort p = rvValidPort o ∨ rvValidPort p = rvDataPort o ∨ rvValidPort p = rvReadyPort i) := by
          have h1 : rvValidPort p ≠ rvValidPort o := fun h => hpo (rvValidPort_inj h)
          have h2 := rvValidPort_ne_rvDataPort p o
          have h3 := rvValidPort_ne_rvReadyPort p i
          grind
        by_cases hc1 : m₁.outputs.contains p
        · have hf1 : lhs.outputs.find? (rvValidPort p) =
              some (Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩) := by
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_outputs_find?_valid, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).outputs.find? (rvValidPort p) =
              some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩ := by
            rw [downliftRV_outputs_find?_valid, if_pos (hMcOut1 p hpo hc1)]
          refine portOut_transfer_liftL_sig hf1 hf2 (by dsimp only [stC]; rw [if_pos hc1]) hp
        · by_cases hc2 : m₂.outputs.contains p
          · have hf1 : lhs.outputs.find? (rvValidPort p) =
                some (Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩) := by
              rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_outputs_find?_valid, if_neg hc1, downliftRV_outputs_find?_valid, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).outputs.find? (rvValidPort p) =
                some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.outValid p⟩ := by
              rw [downliftRV_outputs_find?_valid, if_pos (hMcOut2 p hpo hc2)]
            refine portOut_transfer_liftR_sig hf1 hf2 (by dsimp only [stC]; rw [if_neg hc1]) hp
          · exfalso; apply portOut_false_of_none ?_ hp
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_outputs_find?_valid, if_neg hc1, downliftRV_outputs_find?_valid, if_neg hc2]; rfl
    · by_cases hpo : p = o
      · subst hpo; exfalso; apply portOut_false_of_none (by rw [hLhsOut, if_pos (Or.inr (Or.inl rfl))]) hp
      · have hne : ¬ (rvDataPort p = rvValidPort o ∨ rvDataPort p = rvDataPort o ∨ rvDataPort p = rvReadyPort i) := by
          have h1 : rvDataPort p ≠ rvValidPort o := fun h => rvValidPort_ne_rvDataPort o p h.symm
          have h2 : rvDataPort p ≠ rvDataPort o := fun h => hpo (rvDataPort_inj h)
          have h3 : rvDataPort p ≠ rvReadyPort i := fun h => rvReadyPort_ne_rvDataPort i p h.symm
          grind
        by_cases hc1 : m₁.outputs.contains p
        · have hf1 : lhs.outputs.find? (rvDataPort p) =
              some (Module.liftL ⟨Signal (m₁.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩) := by
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_outputs_find?_data, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).outputs.find? (rvDataPort p) =
              some ⟨Signal (mc.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩ := by
            rw [downliftRV_outputs_find?_data, if_pos (hMcOut1 p hpo hc1)]
          have hDat : cast (congrArg Signal (hOutDataTyL p hpo hc1)) (st₁.outData p) = stC.outData p := by
            dsimp only [stC]; rw [dif_neg hpo, dif_pos hc1]
          refine portOut_liftL_cast (hOutDataTyL p hpo hc1) hDat hf1 hf2 hp
        · by_cases hc2 : m₂.outputs.contains p
          · have hf1 : lhs.outputs.find? (rvDataPort p) =
                some (Module.liftR ⟨Signal (m₂.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩) := by
              rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_outputs_find?_data, if_neg hc1, downliftRV_outputs_find?_data, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).outputs.find? (rvDataPort p) =
                some ⟨Signal (mc.outputs.getIO p).1, fun st tok st' => st' = st ∧ tok = st.outData p⟩ := by
              rw [downliftRV_outputs_find?_data, if_pos (hMcOut2 p hpo hc2)]
            have hDat : cast (congrArg Signal (hOutDataTyR p hpo hc1)) (st₂.outData p) = stC.outData p := by
              dsimp only [stC]; rw [dif_neg hpo, dif_neg hc1]
            refine portOut_liftR_cast (hOutDataTyR p hpo hc1) hDat hf1 hf2 hp
          · exfalso; apply portOut_false_of_none ?_ hp
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_outputs_find?_data, if_neg hc1, downliftRV_outputs_find?_data, if_neg hc2]; rfl
    · by_cases hpi : p = i
      · subst hpi; exfalso; apply portOut_false_of_none (by rw [hLhsOut, if_pos (Or.inr (Or.inr rfl))]) hp
      · have hne : ¬ (rvReadyPort p = rvValidPort o ∨ rvReadyPort p = rvDataPort o ∨ rvReadyPort p = rvReadyPort i) := by
          have h1 : rvReadyPort p ≠ rvValidPort o := fun h => rvValidPort_ne_rvReadyPort o p h.symm
          have h2 := rvReadyPort_ne_rvDataPort p o
          have h3 : rvReadyPort p ≠ rvReadyPort i := fun h => hpi (rvReadyPort_inj h)
          grind
        by_cases hc1 : m₁.inputs.contains p
        · have hf1 : lhs.outputs.find? (rvReadyPort p) =
              some (Module.liftL ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩) := by
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal,
                downliftRV_outputs_find?_ready, if_pos hc1]; rfl
          have hf2 : (downliftRV mc).outputs.find? (rvReadyPort p) =
              some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩ := by
            rw [downliftRV_outputs_find?_ready, if_pos (hMcIn1 p hpi hc1)]
          refine portOut_transfer_liftL_sig hf1 hf2 (by dsimp only [stC]; rw [if_pos hc1]) hp
        · by_cases hc2 : m₂.inputs.contains p
          · have hf1 : lhs.outputs.find? (rvReadyPort p) =
                some (Module.liftR ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩) := by
              rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                  downliftRV_outputs_find?_ready, if_neg hc1, downliftRV_outputs_find?_ready, if_pos hc2]; rfl
            have hf2 : (downliftRV mc).outputs.find? (rvReadyPort p) =
                some ⟨BVSignal 1, fun st tok st' => st' = st ∧ tok = st.inReady p⟩ := by
              rw [downliftRV_outputs_find?_ready, if_pos (hMcIn2 p hpi hc2)]
            refine portOut_transfer_liftR_sig hf1 hf2 (by dsimp only [stC]; rw [if_neg hc1]) hp
          · exfalso; apply portOut_false_of_none ?_ hp
            rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
                downliftRV_outputs_find?_ready, if_neg hc1, downliftRV_outputs_find?_ready, if_neg hc2]; rfl
    · have hne : ¬ (ident = rvValidPort o ∨ ident = rvDataPort o ∨ ident = rvReadyPort i) := by
        grind
      exfalso; apply portOut_false_of_none ?_ hp
      rw [hLhsOut, if_neg hne, append_find?_eq, AssocList.find?_mapVal, AssocList.find?_mapVal,
          downliftRV_outputs_find?_other _ _ hv hd hr, downliftRV_outputs_find?_other _ _ hv hd hr]; rfl

/-! ## Connecting `YosysModule` Directly to `downliftRV` (`toRVStreamModule`) -/

/-- Expose a ready/valid `YosysModule` as a Layer-1 `StringModule NetEnv` with canonical
    ready/valid port names matching `downliftRV spec`. -/
def toRVStreamModule {InT OutT : Type}
    (m : YosysModule) (iface : RVChannelSpec InT OutT)
    (inName : InternalPort String := ↑"in")
    (outName : InternalPort String := ↑"out") : StringModule NetEnv where
  inputs := [
    (rvValidPort inName,  ⟨BVSignal 1,  fun env tok env' => env' = env ∧ tok = m.portSig env iface.inValidPort 1⟩),
    (rvDataPort  inName,  ⟨Signal InT,  fun env tok env' => env' = env ∧ tok = fun t => iface.readIn (m.portSig env) t⟩),
    (rvReadyPort outName, ⟨BVSignal 1,  fun env tok env' => env' = env ∧ tok = m.portSig env iface.outReadyPort 1⟩)
  ].toAssocList
  outputs := [
    (rvReadyPort inName,  ⟨BVSignal 1,  fun env tok env' => env' = env ∧ tok = m.portSig env iface.inReadyPort 1⟩),
    (rvValidPort outName, ⟨BVSignal 1,  fun env tok env' => env' = env ∧ tok = m.portSig env iface.outValidPort 1⟩),
    (rvDataPort  outName, ⟨Signal OutT, fun env tok env' => env' = env ∧ tok = fun t => iface.readOut (m.portSig env) t⟩)
  ].toAssocList
  init_state := fun env => m.valid env

instance statelessIO_toRVStreamModule {InT OutT : Type}
    (m : YosysModule) (iface : RVChannelSpec InT OutT)
    (inName outName : InternalPort String) :
    StatelessIO (toRVStreamModule m iface inName outName) where
  inputs_stateless := stateless_of_assoc _ (by simp [toRVStreamModule, List.toAssocList, AssocStateless])
  outputs_stateless := stateless_of_assoc _ (by simp [toRVStreamModule, List.toAssocList, AssocStateless])

private theorem find?_three {α β : Type _} [DecidableEq α]
    (k₁ k₂ k₃ q : α) (v₁ v₂ v₃ : β) :
    ([(k₁, v₁), (k₂, v₂), (k₃, v₃)].toAssocList).find? q =
      if k₁ = q then some v₁
      else if k₂ = q then some v₂
      else if k₃ = q then some v₃
      else none := by
  dsimp only [List.toAssocList]
  rw [assoc_find?_cons]
  by_cases h1 : k₁ = q
  · subst h1; simp
  · rw [beq_false_of_ne h1, if_neg h1, if_neg (by decide), assoc_find?_cons]
    by_cases h2 : k₂ = q
    · subst h2; simp
    · rw [beq_false_of_ne h2, if_neg h2, if_neg (by decide), assoc_find?_cons]
      by_cases h3 : k₃ = q
      · subst h3; simp
      · rw [beq_false_of_ne h3, if_neg h3, if_neg (by decide)]; rfl

/-- Any Layer-1 RTLIL refinement (`m₁.toStreamModule ⊑_sync m₂.toStreamModule`) transfers
    directly to their canonical ready/valid Layer-1 interfaces `toRVStreamModule`. -/
theorem syncRefines_toRVStreamModule {InT OutT : Type}
    (iface : RVChannelSpec InT OutT)
    {m₁ m₂ : YosysModule}
    (inName : InternalPort String := ↑"in")
    (outName : InternalPort String := ↑"out")
    (hRef : m₁.toStreamModule ⊑_sync m₂.toStreamModule)
    (hIface : m₁.sameInterface m₂ = true := by decide)
    (hC₁ : hasCleanPorts m₁ = true := by decide)
    (hC₂ : hasCleanPorts m₂ = true := by decide) :
    toRVStreamModule m₁ iface inName outName ⊑_sync toRVStreamModule m₂ iface inName outName := by
  have hMI : MatchInterface (toRVStreamModule m₁ iface inName outName)
                            (toRVStreamModule m₂ iface inName outName) := by
    apply MatchInterface_simpler <;> intro ident <;> rfl
  refine ⟨hMI, fun env₁ hv₁ => ?_⟩
  simp only [syncValid, toRVStreamModule, List.not_mem_nil, IsEmpty.forall_iff, implies_true,
    and_true] at hv₁
  obtain ⟨env₂, hv₂, hSigs⟩ := portSig_eq_of_syncRefines hRef hIface hC₁ hC₂ env₁ hv₁
  refine ⟨env₂, by simp [syncValid, toRVStreamModule, hv₂], ?_, ?_⟩
  · intro ident v hp
    by_cases h1 : rvValidPort inName = ident
    · subst h1
      apply portIn_transfer_sig
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by simp [hSigs]) hp
    · by_cases h2 : rvDataPort inName = ident
      · subst h2
        apply portIn_transfer_sig
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by simp [hSigs]) hp
      · by_cases h3 : rvReadyPort outName = ident
        · subst h3
          apply portIn_transfer_sig
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by simp [hSigs]) hp
        · exfalso; apply portIn_false_of_none
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_neg h3]) hp
  · intro ident v hp
    by_cases h1 : rvReadyPort inName = ident
    · subst h1
      apply portOut_transfer_sig
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by simp [hSigs]) hp
    · by_cases h2 : rvValidPort outName = ident
      · subst h2
        apply portOut_transfer_sig
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by simp [hSigs]) hp
      · by_cases h3 : rvDataPort outName = ident
        · subst h3
          apply portOut_transfer_sig
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by simp [hSigs]) hp
        · exfalso; apply portOut_false_of_none
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_neg h3]) hp

/-- High-level proof helper for proving `toRVStreamModule m iface ⊑_sync downliftRV spec`
    on a single-input (`inName : InT`), single-output (`outName : OutT`) Graphiti spec. -/
theorem toRVStreamModule_refines_downliftRV {InT OutT S : Type}
    (m : YosysModule) (iface : RVChannelSpec InT OutT) (spec : StringModule S)
    {inName outName : InternalPort String}
    {inRel : S → InT → S → Prop} {outRel : S → OutT → S → Prop}
    (hSpecIn  : spec.inputs  = [(inName,  ⟨InT,  inRel⟩)].toAssocList)
    (hSpecOut : spec.outputs = [(outName, ⟨OutT, outRel⟩)].toAssocList)
    (stateOf : NetEnv → Nat → S)
    (hInit : ∀ env, m.valid env → spec.init_state (stateOf env 0))
    (hStep : ∀ env t, m.valid env →
      ∃ tr : Trace String,
        (tr.countP (isInputEvent inName) =
          if m.portSig env iface.inValidPort 1 t = 1#1 ∧ m.portSig env iface.inReadyPort 1 t = 1#1 then 1 else 0) ∧
        (tr.countP (isOutputEvent outName) =
          if m.portSig env iface.outValidPort 1 t = 1#1 ∧ m.portSig env iface.outReadyPort 1 t = 1#1 then 1 else 0) ∧
        (∀ p v, .input p v ∈ tr → p = inName ∧ v = ⟨InT, iface.readIn (m.portSig env) t⟩) ∧
        (∀ p v, .output p v ∈ tr → p = outName ∧ v = ⟨OutT, iface.readOut (m.portSig env) t⟩) ∧
        @star _ _ (Module.state_transition spec) ⟨stateOf env t, spec⟩ tr ⟨stateOf env (t + 1), spec⟩) :
    toRVStreamModule m iface inName outName ⊑_sync downliftRV spec := by
  have hInGet : spec.inputs.getIO inName = ⟨InT, inRel⟩ := by
    rw [PortMap.getIO, hSpecIn]; dsimp only [List.toAssocList]; rw [assoc_find?_cons]; simp
  have hOutGet : spec.outputs.getIO outName = ⟨OutT, outRel⟩ := by
    rw [PortMap.getIO, hSpecOut]; dsimp only [List.toAssocList]; rw [assoc_find?_cons]; simp
  have hInContains : ∀ p, spec.inputs.contains p = (p == inName) := by
    intro p; rw [hSpecIn]; dsimp only [List.toAssocList]; rw [assoc_contains_cons]
    have hNil : (AssocList.nil : AssocList (InternalPort String) (RelIO S)).contains p = false := rfl
    rw [hNil, Bool.or_false]; by_cases h : p = inName <;> simp [h, beq_false_of_ne, Ne.symm]
  have hOutContains : ∀ p, spec.outputs.contains p = (p == outName) := by
    intro p; rw [hSpecOut]; dsimp only [List.toAssocList]; rw [assoc_contains_cons]
    have hNil : (AssocList.nil : AssocList (InternalPort String) (RelIO S)).contains p = false := rfl
    rw [hNil, Bool.or_false]; by_cases h : p = outName <;> simp [h, beq_false_of_ne, Ne.symm]
  have hInTy : (spec.inputs.getIO inName).1 = InT := congrArg Sigma.fst hInGet
  have hOutTy : (spec.outputs.getIO outName).1 = OutT := congrArg Sigma.fst hOutGet
  have hInOtherTy : ∀ p, p ≠ inName → (spec.inputs.getIO p).1 = PUnit := by
    intro p hne
    rw [PortMap.getIO, hSpecIn]; dsimp only [List.toAssocList]
    rw [assoc_find?_cons, beq_false_of_ne (Ne.symm hne)]; rfl
  have hOutOtherTy : ∀ p, p ≠ outName → (spec.outputs.getIO p).1 = PUnit := by
    intro p hne
    rw [PortMap.getIO, hSpecOut]; dsimp only [List.toAssocList]
    rw [assoc_find?_cons, beq_false_of_ne (Ne.symm hne)]; rfl
  have hMI : MatchInterface (toRVStreamModule m iface inName outName) (downliftRV spec) := by
    apply MatchInterface_simpler <;> intro ident
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
      dsimp only [toRVStreamModule]; rw [find?_three]
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · rw [downliftRV_inputs_find?_valid, hInContains, option_map_fst_ite]
        by_cases h : p = inName
        · subst h; simp
        · have h1 : rvValidPort inName ≠ rvValidPort p := fun heq => h (rvValidPort_inj heq).symm
          have h2 : rvDataPort inName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvDataPort p inName heq.symm
          have h3 : rvReadyPort outName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvReadyPort p outName heq.symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_inputs_find?_data, hInContains, option_map_fst_ite]
        have h1 : rvValidPort inName ≠ rvDataPort p := rvValidPort_ne_rvDataPort _ _
        have h3 : rvReadyPort outName ≠ rvDataPort p := rvReadyPort_ne_rvDataPort _ _
        by_cases h : p = inName
        · subst h; simp [h1, hInTy]
        · have h2 : rvDataPort inName ≠ rvDataPort p := fun heq => h (rvDataPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_inputs_find?_ready, hOutContains, option_map_fst_ite]
        have h1 : rvValidPort inName ≠ rvReadyPort p := rvValidPort_ne_rvReadyPort _ _
        have h2 : rvDataPort inName ≠ rvReadyPort p := fun heq => rvReadyPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = outName
        · subst h; simp [h1, h2]
        · have h3 : rvReadyPort outName ≠ rvReadyPort p := fun heq => h (rvReadyPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_inputs_find?_other _ _ hv hd hr, if_neg (hv inName), if_neg (hd inName), if_neg (hr outName)]; rfl
    · rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
      dsimp only [toRVStreamModule]; rw [find?_three]
      rcases classify_rv_port ident with ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨p, rfl⟩ | ⟨hv, hd, hr⟩
      · rw [downliftRV_outputs_find?_valid, hOutContains, option_map_fst_ite]
        have h1 : rvReadyPort inName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvReadyPort _ _ heq.symm
        have h3 : rvDataPort outName ≠ rvValidPort p := fun heq => rvValidPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = outName
        · subst h; simp [h1]
        · have h2 : rvValidPort outName ≠ rvValidPort p := fun heq => h (rvValidPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_outputs_find?_data, hOutContains, option_map_fst_ite]
        have h1 : rvReadyPort inName ≠ rvDataPort p := rvReadyPort_ne_rvDataPort _ _
        have h2 : rvValidPort outName ≠ rvDataPort p := rvValidPort_ne_rvDataPort _ _
        by_cases h : p = outName
        · subst h; simp [h1, h2, hOutTy]
        · have h3 : rvDataPort outName ≠ rvDataPort p := fun heq => h (rvDataPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_outputs_find?_ready, hInContains, option_map_fst_ite]
        have h2 : rvValidPort outName ≠ rvReadyPort p := rvValidPort_ne_rvReadyPort _ _
        have h3 : rvDataPort outName ≠ rvReadyPort p := fun heq => rvReadyPort_ne_rvDataPort _ _ heq.symm
        by_cases h : p = inName
        · subst h; simp
        · have h1 : rvReadyPort inName ≠ rvReadyPort p := fun heq => h (rvReadyPort_inj heq).symm
          simp [h1, h2, h3, beq_false_of_ne h]
      · rw [downliftRV_outputs_find?_other _ _ hv hd hr, if_neg (hr inName), if_neg (hv outName), if_neg (hd outName)]; rfl
  refine ⟨hMI, fun env hv => ?_⟩
  simp only [syncValid, toRVStreamModule, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at hv
  let st : RVStreamState spec := {
    stateSeq := stateOf env
    inValid  := fun _ => m.portSig env iface.inValidPort 1
    inReady  := fun _ => m.portSig env iface.inReadyPort 1
    inData   := fun p =>
      if h : p = inName then cast (congrArg Signal (h ▸ hInTy).symm) (fun t => iface.readIn (m.portSig env) t)
      else cast (congrArg Signal (hInOtherTy p h).symm) (fun _ => PUnit.unit)
    outValid := fun _ => m.portSig env iface.outValidPort 1
    outReady := fun _ => m.portSig env iface.outReadyPort 1
    outData  := fun p =>
      if h : p = outName then cast (congrArg Signal (h ▸ hOutTy).symm) (fun t => iface.readOut (m.portSig env) t)
      else cast (congrArg Signal (hOutOtherTy p h).symm) (fun _ => PUnit.unit)
  }
  refine ⟨st, ?_, ?_, ?_⟩
  · simp only [syncValid, downliftRV, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨hInit env hv, fun t => ?_⟩
    obtain ⟨tr, hCIn, hCOut, hVIn, hVOut, hStar⟩ := hStep env t hv
    refine ⟨tr, ⟨?_, ?_, ?_, ?_⟩, hStar⟩
    · intro p
      by_cases h : p = inName
      · subst h
        have hc : spec.inputs.contains p = true := by rw [hInContains]; simp
        simpa only [hc, true_and, st] using hCIn
      · simp only [hInContains, beq_false_of_ne h, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro e he
        cases e with
        | input q v => simp [(hVIn q v he).1, beq_false_of_ne (Ne.symm h)]
        | output _ _ => simp
    · intro p
      by_cases h : p = outName
      · subst h
        have hc : spec.outputs.contains p = true := by rw [hOutContains]; simp
        simpa only [hc, true_and, st] using hCOut
      · simp only [hOutContains, beq_false_of_ne h, Bool.false_eq_true, false_and, ↓reduceIte]
        rw [List.countP_eq_zero]
        intro e he
        cases e with
        | output q v => simp [(hVOut q v he).1, beq_false_of_ne (Ne.symm h)]
        | input _ _ => simp
    · intro p v he
      obtain ⟨rfl, rfl⟩ := hVIn p v he
      dsimp only [st]; rw [dif_pos rfl]
      apply sigma_cast_signal hInTy.symm (fun t => iface.readIn (m.portSig env) t) t
    · intro p v he
      obtain ⟨rfl, rfl⟩ := hVOut p v he
      dsimp only [st]; rw [dif_pos rfl]
      apply sigma_cast_signal hOutTy.symm (fun t => iface.readOut (m.portSig env) t) t
  · intro ident v hp
    have hInC : spec.inputs.contains inName = true := by rw [hInContains]; simp
    have hOutC : spec.outputs.contains outName = true := by rw [hOutContains]; simp
    by_cases h1 : rvValidPort inName = ident
    · subst h1
      refine portIn_transfer_sig
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by rw [downliftRV_inputs_find?_valid, if_pos hInC]) (by rfl) hp
    · by_cases h2 : rvDataPort inName = ident
      · subst h2
        have hDat : cast (congrArg Signal hInTy.symm) (fun t => iface.readIn (m.portSig env) t) = st.inData inName := by
          dsimp only [st]; rw [dif_pos rfl]
        refine portIn_transfer_cast
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by rw [downliftRV_inputs_find?_data, if_pos hInC]) hInTy.symm hDat hp
      · by_cases h3 : rvReadyPort outName = ident
        · subst h3
          refine portIn_transfer_sig
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by rw [downliftRV_inputs_find?_ready, if_pos hOutC]) (by rfl) hp
        · exfalso; apply portIn_false_of_none
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_neg h3]) hp
  · intro ident v hp
    have hInC : spec.inputs.contains inName = true := by rw [hInContains]; simp
    have hOutC : spec.outputs.contains outName = true := by rw [hOutContains]; simp
    by_cases h1 : rvReadyPort inName = ident
    · subst h1
      refine portOut_transfer_sig
        (by dsimp only [toRVStreamModule]; rw [find?_three, if_pos rfl])
        (by rw [downliftRV_outputs_find?_ready, if_pos hInC]) (by rfl) hp
    · by_cases h2 : rvValidPort outName = ident
      · subst h2
        refine portOut_transfer_sig
          (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_pos rfl])
          (by rw [downliftRV_outputs_find?_valid, if_pos hOutC]) (by rfl) hp
      · by_cases h3 : rvDataPort outName = ident
        · subst h3
          have hDat : cast (congrArg Signal hOutTy.symm) (fun t => iface.readOut (m.portSig env) t) = st.outData outName := by
            dsimp only [st]; rw [dif_pos rfl]
          refine portOut_transfer_cast
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_pos rfl])
            (by rw [downliftRV_outputs_find?_data, if_pos hOutC]) hOutTy.symm hDat hp
        · exfalso; apply portOut_false_of_none
            (by dsimp only [toRVStreamModule]; rw [find?_three, if_neg h1, if_neg h2, if_neg h3]) hp

end Graphiti.RTLIL.DownliftRV
