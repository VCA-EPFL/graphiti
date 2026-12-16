/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Core.Graph.ModuleLemmas
import Graphiti.Projects.RTLIL.JsonSemantics

/-!
# Ready/Valid Protocol Bridge: RTLIL `YosysModule` → Graphiti `Module` (`⊑`)

Lifts any single-clock-domain `YosysModule` equipped with ready/valid input and output
channels into a native Graphiti `StringModule` (`rvToGraphiti`) with ports `"in"` and `"out"`.

Key theorems:
- `syncRefines_to_rvRefines`: any Layer-1 RTLIL refinement
  `m₁.toStreamModule ⊑_sync m₂.toStreamModule` automatically induces Graphiti module
  refinement `rvToGraphiti m₁ iface ⊑ rvToGraphiti m₂ iface`. Combined with Graphiti's
  `Module.refines_transitive`, verified RTLIL optimizations preserve high-level specs
  for free.
- `rvToGraphiti_refines_of_sim`: eliminates all `MatchInterface` and `PortMap.getIO`
  boilerplate when proving `rvToGraphiti m iface ⊑ spec` against a nondeterministic
  Graphiti specification `spec`.
-/

open Batteries (AssocList)

namespace Graphiti.RTLIL.RV

open Graphiti.RTLIL
open Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json

/-! ## Ready/Valid Interface & Micro-Stepping Graphiti Lifting -/

/-- Describes how a single-input, single-output ready/valid interface maps onto
    the ports of a `YosysModule`. `readIn` and `readOut` read payload values from
    the module's port signals (`m.portSig env : String → (w : Nat) → BVSignal w`). -/
structure RVChannelSpec (InT OutT : Type) where
  inValidPort  : String
  inReadyPort  : String
  outValidPort : String
  outReadyPort : String
  readIn       : (String → (w : Nat) → BVSignal w) → Nat → InT
  readOut      : (String → (w : Nat) → BVSignal w) → Nat → OutT

/-- Decidable check that all 4 ready/valid control ports exist in `m`, have width 1,
    and have the expected input/output directions (prevents silent typos). -/
def RVChannelSpec.validFor {InT OutT : Type} (iface : RVChannelSpec InT OutT)
    (m : YosysModule) : Bool :=
  let checkPort (name : String) (dir : Direction) : Bool :=
    match m.findPort? name with
    | some p => p.direction == dir && p.bits.length == 1
    | none   => false
  checkPort iface.inValidPort  .input  &&
  checkPort iface.inReadyPort  .output &&
  checkPort iface.outValidPort .output &&
  checkPort iface.outReadyPort .input

/-- State of the ready/valid micro-stepping adapter:
    `(env, t, inDone, outDone)` tracks a valid RTLIL execution `env`, the current
    clock cycle `t`, and whether cycle `t`'s input / output handshakes have been
    observed by the Graphiti interface. -/
abbrev RVState := NetEnv × Nat × Bool × Bool

/-- Input handshake fires at cycle `t` iff `in_valid = 1 ∧ in_ready = 1`. -/
@[simp] def inFire {InT OutT : Type} (m : YosysModule) (iface : RVChannelSpec InT OutT)
    (env : NetEnv) (t : Nat) : Prop :=
  m.portSig env iface.inValidPort 1 t = 1#1 ∧
  m.portSig env iface.inReadyPort 1 t = 1#1

/-- Output handshake fires at cycle `t` iff `out_valid = 1 ∧ out_ready = 1`. -/
@[simp] def outFire {InT OutT : Type} (m : YosysModule) (iface : RVChannelSpec InT OutT)
    (env : NetEnv) (t : Nat) : Prop :=
  m.portSig env iface.outValidPort 1 t = 1#1 ∧
  m.portSig env iface.outReadyPort 1 t = 1#1

/-- Lift a ready/valid `YosysModule` into a native Graphiti `StringModule RVState`
    with input port `"in" : InT`, output port `"out" : OutT`, and internal clock-tick
    rule advancing `t → t + 1` once all active handshakes at cycle `t` have been observed. -/
def rvToGraphiti {InT OutT : Type} (m : YosysModule) (iface : RVChannelSpec InT OutT) :
    StringModule RVState where
  inputs := [
    (↑"in", ⟨InT, fun (env, t, inDone, outDone) v (env', t', inDone', outDone') =>
      env' = env ∧ t' = t ∧ inDone = false ∧ inDone' = true ∧ outDone' = outDone ∧
      inFire m iface env t ∧ v = iface.readIn (m.portSig env) t⟩)
  ].toAssocList
  outputs := [
    (↑"out", ⟨OutT, fun (env, t, inDone, outDone) v (env', t', inDone', outDone') =>
      env' = env ∧ t' = t ∧ outDone = false ∧ outDone' = true ∧ inDone' = inDone ∧
      outFire m iface env t ∧ v = iface.readOut (m.portSig env) t⟩)
  ].toAssocList
  internals := [
    fun (env, t, inDone, outDone) (env', t', inDone', outDone') =>
      env' = env ∧ t' = t + 1 ∧ inDone' = false ∧ outDone' = false ∧
      (inFire m iface env t → inDone = true) ∧
      (outFire m iface env t → outDone = true)
  ]
  init_state := fun (env, t, inDone, outDone) =>
    m.valid env ∧ t = 0 ∧ inDone = false ∧ outDone = false

/-! ## Extracting Pointwise Port-Signal Equality from `syncRefines` -/

/-- Decidable check that `m` has only `.input`/`.output` ports and distinct port names
    (always true for Yosys JSON modules without `inout` ports). -/
def hasCleanPorts (m : YosysModule) : Bool :=
  m.ports.all (fun p => match p.direction with | .inout => false | _ => true) &&
  (m.ports.map Port.name).Nodup

private theorem find?_portMap_of_find?_ports :
    ∀ (ps : List Port) (name : String) (p : Port),
      ps.find? (fun q => q.name == name) = some p →
      ((ps.map fun q =>
        ((↑q.name : InternalPort String),
          (⟨BVSignal q.bits.length, fun env tok env' =>
            env' = env ∧ tok = fun t => evalBits env t q.bits⟩ : RelIO NetEnv))).toAssocList).find? ↑name =
      some ⟨BVSignal p.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p.bits⟩
  | [], _, _, h => by simp at h
  | q :: qs, name, p, h => by
    simp only [List.find?_cons] at h
    by_cases hq : (q.name == name) = true
    · simp only [hq] at h
      have hqp : q = p := Option.some.inj h
      subst hqp
      have hname : q.name = name := beq_iff_eq.mp hq
      have hbeq : ((↑q.name : InternalPort String) == ↑name) = true := by
        simp [hname]
      simp [List.map_cons, List.toAssocList, AssocList.find?, hbeq]
    · have hqf : (q.name == name) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf] at h
      have hne : q.name ≠ name := fun heq => hq (beq_iff_eq.mpr heq)
      have hbeq : ((↑q.name : InternalPort String) == ↑name) = false := by
        apply beq_false_of_ne
        intro heq
        apply hne
        simpa using congrArg InternalPort.name heq
      simp only [List.map_cons, List.toAssocList, AssocList.find?, hbeq]
      apply find?_portMap_of_find?_ports qs name p h

private theorem find?_filter_eq_some_of_nodup :
    ∀ (ps : List Port) (pred : Port → Bool) (name : String) (p : Port),
      (ps.map Port.name).Nodup →
      ps.find? (fun q => q.name == name) = some p →
      pred p = true →
      (ps.filter pred).find? (fun q => q.name == name) = some p
  | [], _, _, _, _, h, _ => by simp at h
  | q :: qs, pred, name, p, hnd, h, hpred => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [List.find?_cons] at h
    by_cases hq : (q.name == name) = true
    · simp only [hq] at h
      have hqp : q = p := Option.some.inj h
      subst hqp
      simp [List.filter_cons, hpred, hq]
    · have hqf : (q.name == name) = false := Bool.eq_false_iff.mpr hq
      simp only [hqf] at h
      cases hpq : pred q with
      | false =>
        simp only [List.filter_cons, hpq, Bool.false_eq_true, ↓reduceIte]
        apply find?_filter_eq_some_of_nodup qs pred name p hnd.2 h hpred
      | true =>
        simp only [List.filter_cons, hpq, ↓reduceIte, List.find?_cons, hqf]
        apply find?_filter_eq_some_of_nodup qs pred name p hnd.2 h hpred

private theorem port_sig_eq_of_find?_eq {ps₁ ps₂ : List Port} {name : String} {p₁ : Port}
    (hSig : (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.name, p.bits.length)))
    (h1 : ps₁.find? (fun q => q.name == name) = some p₁) :
    ∃ p₂, ps₂.find? (fun q => q.name == name) = some p₂ ∧ p₁.bits.length = p₂.bits.length := by
  induction ps₁ generalizing ps₂ with
  | nil => simp at h1
  | cons q₁ qs₁ ih =>
    cases ps₂ with
    | nil => simp at hSig
    | cons q₂ qs₂ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hSig
      obtain ⟨⟨hname, hlen⟩, htl⟩ := hSig
      simp only [List.find?_cons] at h1 ⊢
      rw [← hname]
      cases hq : (q₁.name == name) with
      | true =>
        simp only [hq] at h1
        have hqp : q₁ = p₁ := Option.some.inj h1
        subst hqp
        refine ⟨q₂, rfl, hlen⟩
      | false =>
        simp only [hq] at h1
        apply ih htl h1

private theorem find?_none_of_sig_eq {ps₁ ps₂ : List Port} {name : String}
    (hSig : (ps₁.map fun p => (p.name, p.bits.length)) = (ps₂.map fun p => (p.name, p.bits.length)))
    (h1 : ps₁.find? (fun q => q.name == name) = none) :
    ps₂.find? (fun q => q.name == name) = none := by
  induction ps₁ generalizing ps₂ with
  | nil =>
    cases ps₂ with
    | nil => rfl
    | cons _ _ => simp at hSig
  | cons q₁ qs₁ ih =>
    cases ps₂ with
    | nil => simp at hSig
    | cons q₂ qs₂ =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hSig
      obtain ⟨⟨hname, _⟩, htl⟩ := hSig
      simp only [List.find?_cons] at h1 ⊢
      rw [← hname]
      cases hq : (q₁.name == name) with
      | true => simp [hq] at h1
      | false =>
        simp only [hq] at h1
        apply ih htl h1

private theorem find?_none_of_clean_none (m : YosysModule) (name : String)
    (hNoInout : ∀ p ∈ m.ports, (match p.direction with | .inout => false | _ => true) = true)
    (hIn  : m.inputPorts.find?  (fun q => q.name == name) = none)
    (hOut : m.outputPorts.find? (fun q => q.name == name) = none) :
    m.findPort? name = none := by
  by_contra hne
  cases hf : m.findPort? name with
  | none => contradiction
  | some p =>
    simp only [YosysModule.findPort?] at hf
    have hmem : p ∈ m.ports := List.mem_of_find?_eq_some hf
    have hname : (p.name == name) = true := List.find?_some (p := fun (q : Port) => q.name == name) hf
    have hdir := hNoInout p hmem
    cases hd : p.direction with
    | inout => simp [hd] at hdir
    | input =>
      have hin : p ∈ m.inputPorts := List.mem_filter.mpr ⟨hmem, by simp [hd]⟩
      have hfalse := List.find?_eq_none.mp hIn p hin
      simp [hname] at hfalse
    | output =>
      have hout : p ∈ m.outputPorts := List.mem_filter.mpr ⟨hmem, by simp [hd]⟩
      have hfalse := List.find?_eq_none.mp hOut p hout
      simp [hname] at hfalse

private theorem evalBitsW_eq_of_evalBits_eq {env₁ env₂ : NetEnv} {b₁ b₂ : List Bit} {w : Nat}
    (hlen : b₁.length = b₂.length)
    (heq : ∀ t, evalBits env₁ t b₁ = (evalBits env₂ t b₂).cast hlen.symm) :
    ∀ t, evalBitsW env₁ t w b₁ = evalBitsW env₂ t w b₂ := by
  intro t
  apply BitVec.eq_of_getElem_eq
  intro i hi
  rw [← BitVec.getLsbD_eq_getElem hi, ← BitVec.getLsbD_eq_getElem hi,
      evalBitsW_getLsbD, evalBitsW_getLsbD]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < b₁.length
  · have hlt2 : i < b₂.length := by omega
    rw [dif_pos hlt, dif_pos hlt2]
    have h1 := congrArg (fun x => x.getLsbD i) (heq t)
    rw [BitVec.getLsbD_cast, evalBits_getLsbD, evalBits_getLsbD] at h1
    simpa [hlt, hlt2] using h1
  · have hlt2 : ¬ i < b₂.length := by omega
    rw [dif_neg hlt, dif_neg hlt2]

private theorem cast_bvSignal_to_evalBits {w₁ w₂ : Nat} (hw : w₁ = w₂)
    (s₁ : BVSignal w₁) (s₂ : BVSignal w₂)
    (hT : BVSignal w₂ = BVSignal w₁)
    (htok : cast hT.symm s₁ = s₂) :
    ∀ t, s₁ t = (s₂ t).cast hw.symm := by
  subst hw
  intro t
  have := congrFun htok t
  simpa using this

private theorem extract_evalBits_of_portIn {m₁ m₂ : YosysModule} {env₁ env₂ : NetEnv}
    {name : String} {p₁ p₂ : Port}
    (h1 : m₁.inputPorts.find? (fun q => q.name == name) = some p₁)
    (h2 : m₂.inputPorts.find? (fun q => q.name == name) = some p₂)
    (hlen : p₁.bits.length = p₂.bits.length)
    (hPort : ∀ p v, portIn m₁.toStreamModule env₁ p v → portIn m₂.toStreamModule env₂ p v) :
    ∀ t, evalBits env₁ t p₁.bits = (evalBits env₂ t p₂.bits).cast hlen.symm := by
  have hg1 : m₁.toStreamModule.inputs.getIO ↑name =
      ⟨BVSignal p₁.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p₁.bits⟩ := by
    simp only [YosysModule.toStreamModule, PortMap.getIO, find?_portMap_of_find?_ports _ _ _ h1,
      Option.getD_some]
  have hg2 : m₂.toStreamModule.inputs.getIO ↑name =
      ⟨BVSignal p₂.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p₂.bits⟩ := by
    simp only [YosysModule.toStreamModule, PortMap.getIO, find?_portMap_of_find?_ports _ _ _ h2,
      Option.getD_some]
  have hp1 : portIn m₁.toStreamModule env₁ ↑name
      ⟨BVSignal p₁.bits.length, fun t => evalBits env₁ t p₁.bits⟩ := by
    rw [portIn_of_getIO_eq hg1]
    refine ⟨rfl, rfl, rfl⟩
  have hp2 := hPort ↑name ⟨BVSignal p₁.bits.length, fun t => evalBits env₁ t p₁.bits⟩ hp1
  rw [portIn_of_getIO_eq hg2] at hp2
  obtain ⟨hT, _, htok⟩ := hp2
  apply cast_bvSignal_to_evalBits hlen _ _ hT htok

private theorem extract_evalBits_of_portOut {m₁ m₂ : YosysModule} {env₁ env₂ : NetEnv}
    {name : String} {p₁ p₂ : Port}
    (h1 : m₁.outputPorts.find? (fun q => q.name == name) = some p₁)
    (h2 : m₂.outputPorts.find? (fun q => q.name == name) = some p₂)
    (hlen : p₁.bits.length = p₂.bits.length)
    (hPort : ∀ p v, portOut m₁.toStreamModule env₁ p v → portOut m₂.toStreamModule env₂ p v) :
    ∀ t, evalBits env₁ t p₁.bits = (evalBits env₂ t p₂.bits).cast hlen.symm := by
  have hg1 : m₁.toStreamModule.outputs.getIO ↑name =
      ⟨BVSignal p₁.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p₁.bits⟩ := by
    simp only [YosysModule.toStreamModule, PortMap.getIO, find?_portMap_of_find?_ports _ _ _ h1,
      Option.getD_some]
  have hg2 : m₂.toStreamModule.outputs.getIO ↑name =
      ⟨BVSignal p₂.bits.length, fun env tok env' =>
        env' = env ∧ tok = fun t => evalBits env t p₂.bits⟩ := by
    simp only [YosysModule.toStreamModule, PortMap.getIO, find?_portMap_of_find?_ports _ _ _ h2,
      Option.getD_some]
  have hp1 : portOut m₁.toStreamModule env₁ ↑name
      ⟨BVSignal p₁.bits.length, fun t => evalBits env₁ t p₁.bits⟩ := by
    rw [portOut_of_getIO_eq hg1]
    refine ⟨rfl, rfl, rfl⟩
  have hp2 := hPort ↑name ⟨BVSignal p₁.bits.length, fun t => evalBits env₁ t p₁.bits⟩ hp1
  rw [portOut_of_getIO_eq hg2] at hp2
  obtain ⟨hT, _, htok⟩ := hp2
  apply cast_bvSignal_to_evalBits hlen _ _ hT htok

private theorem find?_ports_of_find?_filter_nodup :
    ∀ (ps : List Port) (pred : Port → Bool) (name : String) (p : Port),
      (ps.map Port.name).Nodup →
      (ps.filter pred).find? (fun q => q.name == name) = some p →
      ps.find? (fun q => q.name == name) = some p
  | [], _, _, _, _, h => by simp at h
  | q :: qs, pred, name, p, hnd, h => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    cases hpq : pred q with
    | true =>
      simp only [List.filter_cons, hpq, ↓reduceIte, List.find?_cons] at h ⊢
      cases hq : (q.name == name) with
      | true => simpa [hq] using h
      | false =>
        simp only [hq] at h
        apply find?_ports_of_find?_filter_nodup qs pred name p hnd.2 h
    | false =>
      simp only [List.filter_cons, hpq, Bool.false_eq_true, ↓reduceIte] at h
      have hmem : p ∈ qs := (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1
      have hpn : p.name = name := beq_iff_eq.mp (List.find?_some (p := fun (q : Port) => q.name == name) h)
      have hqne : q.name ≠ name := by
        intro heq
        apply hnd.1
        rw [heq, ← hpn]
        apply List.mem_map_of_mem hmem
      have hqf : (q.name == name) = false := beq_false_of_ne hqne
      simp only [List.find?_cons, hqf]
      apply find?_ports_of_find?_filter_nodup qs pred name p hnd.2 h

/-- Core port-preservation lemma: Layer-1 `syncRefines` between two clean Yosys modules
    guarantees that for every valid `env₁` of `m₁`, there is a valid `env₂` of `m₂` with
    identical `portSig` across every port name and width. -/
theorem portSig_eq_of_syncRefines {m₁ m₂ : YosysModule}
    (hRef : m₁.toStreamModule ⊑_sync m₂.toStreamModule)
    (hIface : m₁.sameInterface m₂ = true := by decide)
    (hC₁ : hasCleanPorts m₁ = true := by decide)
    (hC₂ : hasCleanPorts m₂ = true := by decide)
    (env₁ : NetEnv) (hv₁ : m₁.valid env₁) :
    ∃ env₂, m₂.valid env₂ ∧ m₁.portSig env₁ = m₂.portSig env₂ := by
  obtain ⟨_, hSim⟩ := hRef
  obtain ⟨env₂, hv₂, hIn, hOut⟩ := hSim env₁ (syncValid_toStreamModule.mpr hv₁)
  rw [syncValid_toStreamModule] at hv₂
  simp only [YosysModule.sameInterface, Bool.and_eq_true, beq_iff_eq] at hIface
  simp only [hasCleanPorts, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hC₁ hC₂
  refine ⟨env₂, hv₂, ?_⟩
  funext name w t
  dsimp only [YosysModule.portSig, YosysModule.portBits]
  cases hf1 : m₁.findPort? name with
  | none =>
    have hIn1 : m₁.inputPorts.find? (fun q => q.name == name) = none := by
      by_contra hne
      cases hx : m₁.inputPorts.find? (fun q => q.name == name) with
      | none => contradiction
      | some p =>
        have hfp := find?_ports_of_find?_filter_nodup _ _ _ _ hC₁.2 hx
        simp [YosysModule.findPort?, hfp] at hf1
    have hOut1 : m₁.outputPorts.find? (fun q => q.name == name) = none := by
      by_contra hne
      cases hx : m₁.outputPorts.find? (fun q => q.name == name) with
      | none => contradiction
      | some p =>
        have hfp := find?_ports_of_find?_filter_nodup _ _ _ _ hC₁.2 hx
        simp [YosysModule.findPort?, hfp] at hf1
    have hIn2  := find?_none_of_sig_eq hIface.1 hIn1
    have hOut2 := find?_none_of_sig_eq hIface.2 hOut1
    have hf2   := find?_none_of_clean_none m₂ name hC₂.1 hIn2 hOut2
    rw [hf2]; rfl
  | some p₁ =>
    have hmem1 : p₁ ∈ m₁.ports := List.mem_of_find?_eq_some hf1
    have hdir1 := hC₁.1 p₁ hmem1
    cases hd : p₁.direction with
    | inout => simp [hd] at hdir1
    | input =>
      have hin1 : m₁.inputPorts.find? (fun q => q.name == name) = some p₁ :=
        find?_filter_eq_some_of_nodup m₁.ports _ name p₁ hC₁.2 hf1 (by simp [hd])
      obtain ⟨p₂, hin2, hlen⟩ := port_sig_eq_of_find?_eq hIface.1 hin1
      have hf2 : m₂.findPort? name = some p₂ :=
        find?_ports_of_find?_filter_nodup m₂.ports _ name p₂ hC₂.2 hin2
      have hev := extract_evalBits_of_portIn hin1 hin2 hlen hIn
      rw [hf2]
      dsimp only [Option.map_some, Option.getD_some]
      apply evalBitsW_eq_of_evalBits_eq hlen hev t
    | output =>
      have hout1 : m₁.outputPorts.find? (fun q => q.name == name) = some p₁ :=
        find?_filter_eq_some_of_nodup m₁.ports _ name p₁ hC₁.2 hf1 (by simp [hd])
      obtain ⟨p₂, hout2, hlen⟩ := port_sig_eq_of_find?_eq hIface.2 hout1
      have hf2 : m₂.findPort? name = some p₂ :=
        find?_ports_of_find?_filter_nodup m₂.ports _ name p₂ hC₂.2 hout2
      have hev := extract_evalBits_of_portOut hout1 hout2 hlen hOut
      rw [hf2]
      dsimp only [Option.map_some, Option.getD_some]
      apply evalBitsW_eq_of_evalBits_eq hlen hev t

/-! ## Generic `MatchInterface` & `syncRefines → Graphiti ⊑` Bridge -/

/-- Any two `rvToGraphiti` modules sharing the same `InT` and `OutT` automatically have
    matching Graphiti interfaces. -/
instance matchInterface_rvToGraphiti {InT OutT : Type}
    (m₁ m₂ : YosysModule) (iface₁ iface₂ : RVChannelSpec InT OutT) :
    MatchInterface (rvToGraphiti m₁ iface₁) (rvToGraphiti m₂ iface₂) := by
  apply MatchInterface_simpler <;> intro ident <;> rfl

/-- Helper for single-input (`"in" : InT`), single-output (`"out" : OutT`) Graphiti specs:
    eliminates all `MatchInterface` and `PortMap.getIO` boilerplate when proving
    `rvToGraphiti m iface ⊑ spec`. -/
theorem rvToGraphiti_refines_of_sim {InT OutT S : Type}
    (m : YosysModule) (iface : RVChannelSpec InT OutT) (spec : StringModule S)
    {inRel : S → InT → S → Prop} {outRel : S → OutT → S → Prop}
    (hSpecIn  : spec.inputs  = [(↑"in",  ⟨InT,  inRel⟩)].toAssocList)
    (hSpecOut : spec.outputs = [(↑"out", ⟨OutT, outRel⟩)].toAssocList)
    (φ : RVState → S → Prop)
    (hInit : ∀ env, m.valid env → ∃ s, spec.init_state s ∧ φ (env, 0, false, false) s)
    (hIn : ∀ env t outDone s,
      φ (env, t, false, outDone) s →
      inFire m iface env t →
      ∃ s₁ s₂,
        inRel s (iface.readIn (m.portSig env) t) s₁ ∧
        existSR spec.internals s₁ s₂ ∧
        φ (env, t, true, outDone) s₂)
    (hOut : ∀ env t inDone s,
      φ (env, t, inDone, false) s →
      outFire m iface env t →
      ∃ s₁ s₂,
        existSR spec.internals s s₁ ∧
        outRel s₁ (iface.readOut (m.portSig env) t) s₂ ∧
        φ (env, t, inDone, true) s₂)
    (hTick : ∀ env t inDone outDone s,
      φ (env, t, inDone, outDone) s →
      (inFire m iface env t → inDone = true) →
      (outFire m iface env t → outDone = true) →
      ∃ s', existSR spec.internals s s' ∧ φ (env, t + 1, false, false) s') :
    rvToGraphiti m iface ⊑ spec := by
  have mm : MatchInterface (rvToGraphiti m iface) spec := by
    apply MatchInterface_simpler <;> intro ident
    · rw [hSpecIn]; rfl
    · rw [hSpecOut]; rfl
  refine ⟨mm, φ, ?_, ?_⟩
  · intro ⟨env, t, inDone, outDone⟩ s hφ
    refine ⟨?_, ?_, ?_⟩
    · intro ident ⟨env', t', inDone', outDone'⟩ v hrule
      by_cases hid : (↑"in" : InternalPort String) = ident
      · subst hid
        have hgetI : (rvToGraphiti m iface).inputs.getIO ↑"in" =
            ⟨InT, fun (env, t, inDone, outDone) v (env', t', inDone', outDone') =>
              env' = env ∧ t' = t ∧ inDone = false ∧ inDone' = true ∧ outDone' = outDone ∧
              inFire m iface env t ∧ v = iface.readIn (m.portSig env) t⟩ := by
          simp [rvToGraphiti, List.toAssocList, PortMap.getIO, AssocList.find?]
        have hgetS : spec.inputs.getIO ↑"in" = ⟨InT, inRel⟩ := by
          simp [hSpecIn, List.toAssocList, PortMap.getIO, AssocList.find?]
        have hrule' := (PortMap.rw_rule_execution hgetI).mp hrule
        dsimp only at hrule'
        obtain ⟨henv, ht, hinD, hinD', houtD', hfire, hv⟩ := hrule'
        subst env' t' inDone inDone' outDone'
        obtain ⟨s₁, s₂, hrel, hex, hφ'⟩ := hIn env t outDone s hφ hfire
        refine ⟨s₁, s₂, ?_, hex, hφ'⟩
        rw [PortMap.rw_rule_execution hgetS]
        simp only [eq_mp_eq_cast, cast_cast] at hv ⊢
        rw [hv]
        assumption
      · have hbeq : ((↑"in" : InternalPort String) == ident) = false := beq_false_of_ne hid
        have hgetI : (rvToGraphiti m iface).inputs.getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [rvToGraphiti, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq]
        have hrule' := (PortMap.rw_rule_execution hgetI).mp hrule
        cases hrule'
    · intro ident ⟨env', t', inDone', outDone'⟩ v hrule
      by_cases hid : (↑"out" : InternalPort String) = ident
      · subst hid
        have hgetI : (rvToGraphiti m iface).outputs.getIO ↑"out" =
            ⟨OutT, fun (env, t, inDone, outDone) v (env', t', inDone', outDone') =>
              env' = env ∧ t' = t ∧ outDone = false ∧ outDone' = true ∧ inDone' = inDone ∧
              outFire m iface env t ∧ v = iface.readOut (m.portSig env) t⟩ := by
          simp [rvToGraphiti, List.toAssocList, PortMap.getIO, AssocList.find?]
        have hgetS : spec.outputs.getIO ↑"out" = ⟨OutT, outRel⟩ := by
          simp [hSpecOut, List.toAssocList, PortMap.getIO, AssocList.find?]
        have hrule' := (PortMap.rw_rule_execution hgetI).mp hrule
        dsimp only at hrule'
        obtain ⟨henv, ht, houtD, houtD', hinD', hfire, hv⟩ := hrule'
        subst env' t' outDone outDone' inDone'
        obtain ⟨s₁, s₂, hex, hrel, hφ'⟩ := hOut env t inDone s hφ hfire
        refine ⟨s₁, s₂, hex, ?_, hφ'⟩
        rw [PortMap.rw_rule_execution hgetS]
        simp only [eq_mp_eq_cast, cast_cast] at hv ⊢
        rw [hv]
        assumption
      · have hbeq : ((↑"out" : InternalPort String) == ident) = false := beq_false_of_ne hid
        have hgetI : (rvToGraphiti m iface).outputs.getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by
          simp [rvToGraphiti, List.toAssocList, PortMap.getIO, AssocList.find?, hbeq]
        have hrule' := (PortMap.rw_rule_execution hgetI).mp hrule
        cases hrule'
    · intro rule ⟨env', t', inDone', outDone'⟩ hmem hrule
      simp only [rvToGraphiti, List.mem_singleton] at hmem
      subst hmem
      dsimp only at hrule
      obtain ⟨henv, ht, hinD', houtD', hInDone, hOutDone⟩ := hrule
      subst env' t' inDone' outDone'
      apply hTick env t inDone outDone s hφ hInDone hOutDone
  · intro ⟨env, t, inDone, outDone⟩ ⟨hv, ht, hinD, houtD⟩
    subst ht hinD houtD
    apply hInit env hv

/-- **Main Bridge Theorem:** Any Layer-1 RTLIL refinement (`⊑_sync`) between two Yosys modules
    automatically induces Graphiti module refinement (`⊑`) on their ready/valid interfaces. -/
theorem syncRefines_to_rvRefines {InT OutT : Type}
    (iface : RVChannelSpec InT OutT)
    {m₁ m₂ : YosysModule}
    (hRef : m₁.toStreamModule ⊑_sync m₂.toStreamModule)
    (hIface : m₁.sameInterface m₂ = true := by decide)
    (hC₁ : hasCleanPorts m₁ = true := by decide)
    (hC₂ : hasCleanPorts m₂ = true := by decide) :
    rvToGraphiti m₁ iface ⊑ rvToGraphiti m₂ iface := by
  let φ : RVState → RVState → Prop := fun (env₁, t₁, inD₁, outD₁) (env₂, t₂, inD₂, outD₂) =>
    t₁ = t₂ ∧ inD₁ = inD₂ ∧ outD₁ = outD₂ ∧ m₁.portSig env₁ = m₂.portSig env₂
  apply rvToGraphiti_refines_of_sim m₁ iface (rvToGraphiti m₂ iface) rfl rfl φ
  · intro env₁ hv₁
    obtain ⟨env₂, hv₂, hSigs⟩ := portSig_eq_of_syncRefines hRef hIface hC₁ hC₂ env₁ hv₁
    refine ⟨(env₂, 0, false, false), ⟨hv₂, rfl, rfl, rfl⟩, rfl, rfl, rfl, hSigs⟩
  · intro env₁ t outDone ⟨env₂, t₂, inD₂, outD₂⟩ ⟨rfl, rfl, rfl, hSigs⟩ hfire
    refine ⟨(env₂, t, true, outDone), (env₂, t, true, outDone), ?_, .done _, rfl, rfl, rfl, hSigs⟩
    simp [inFire, hSigs] at hfire ⊢
    assumption
  · intro env₁ t inDone ⟨env₂, t₂, inD₂, outD₂⟩ ⟨rfl, rfl, rfl, hSigs⟩ hfire
    refine ⟨(env₂, t, inDone, false), (env₂, t, inDone, true), .done _, ?_, rfl, rfl, rfl, hSigs⟩
    simp [outFire, hSigs] at hfire ⊢
    assumption
  · intro env₁ t inDone outDone ⟨env₂, t₂, inD₂, outD₂⟩ ⟨rfl, rfl, rfl, hSigs⟩ hInD hOutD
    refine ⟨(env₂, t + 1, false, false), ?_, rfl, rfl, rfl, hSigs⟩
    apply existSR_single_step (rvToGraphiti m₂ iface).internals _ _ _ (List.mem_singleton.mpr rfl)
    simp [inFire, outFire, hSigs] at hInD hOutD ⊢
    refine ⟨hInD, hOutD⟩

end Graphiti.RTLIL.RV
