/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Contract
import Graphiti.Projects.AtomicActions.Check

/-!
# Lowering in two proofs

A `Machine` is one clock cycle written as a function on registers.  It splits
the proof of `Lowers` in two:

- `Machine.Implements`: each cycle of the machine is a sequence of rules and
  port calls of the module.  This is about the design; it mentions no netlist.
- `Computes`: the netlist computes the machine.  This is about gates; it
  mentions no design.

`Machine.lowers` puts them together.  `Does.inp`, `Does.out` and `Does.fire`
turn what a port or a rule does into one step of a cycle.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Module

/-! ## Steps of a cycle -/

section

variable {S : Type} {m : StringModule S} {s s' s'' : S} {tr tr' : Trace String}

theorem Does.refl : Does m s [] s := @star.refl _ _ (state_transition m) _

theorem Does.trans (h : Does m s tr s') (h' : Does m s' tr' s'') : Does m s (tr ++ tr') s'' :=
  @star.trans_star _ _ (state_transition m) _ _ _ _ _ h h'

theorem Does.inp {p v} (h : m.evStep (.inp p v) s s') : Does m s [.input p v] s' :=
  @star.plus_one _ _ (state_transition m) _ _ _ (step_of_evStep h)

theorem Does.out {p v} (h : m.evStep (.out p v) s s') : Does m s [.output p v] s' :=
  @star.plus_one _ _ (state_transition m) _ _ _ (step_of_evStep h)

theorem Does.rule {r} (hr : r ∈ m.internals) (h : r s s') : Does m s [] s' :=
  @star.plus_one _ _ (state_transition m) _ _ _ (.internal hr h)

/-- A rule of a design fires. -/
theorem Does.fire {D : Design String S} {a} (ha : a ∈ D.rules) (h : D.body.fire D.cm a s s') :
    Does D.toModule s [] s' :=
  .rule (List.mem_append_left _ (List.mem_map_of_mem ha)) ⟨D.rules_meth a ha, h⟩

/-- Induction on a run, first step first. -/
theorem Does.ind {Q : S → Trace String → S → Prop} (h : Does m s tr s')
    (refl : ∀ s, Q s [] s)
    (event : ∀ e s s₁ tr s', m.evStep e s s₁ → Q s₁ tr s' → Q s (e.toIO :: tr) s')
    (rule : ∀ r ∈ m.internals, ∀ s s₁ tr s', r s s₁ → Q s₁ tr s' → Q s tr s') : Q s tr s' := by
  suffices ∀ x x' : State String S, @star _ _ (state_transition m) x tr x' → x.module = m →
      Q x.state tr x'.state from this _ _ h rfl
  clear h
  intro x x' h
  induction h with
  | refl => exact fun _ => refl _
  | step x _ _ _ _ h _ ih =>
    obtain ⟨x, _⟩ := x
    rintro rfl
    obtain ⟨hm, ⟨e, rfl, he⟩ | ⟨rfl, r, hr, he⟩⟩ := step_cases h
    · exact event e _ _ _ _ he (ih hm)
    · exact rule r hr _ _ _ _ he (ih hm)

/-- Port events, one after the other. -/
theorem Does.batch {b : List (Ev String)} (h : m.evFires b s s') : Does m s (b.map Ev.toIO) s' := by
  induction b generalizing s with
  | nil => exact h ▸ .refl
  | cons e b ih =>
    obtain ⟨s₁, he, h⟩ := h
    exact @star.step _ _ (state_transition m) _ _ _ [_] _ (step_of_evStep he) (ih h)

/-- On the states `P`, the ports `ps` can be used in any order.  Then the matrix
does not matter for them. -/
structure PortsCommute (m : StringModule S) (ps : List (PortRef String)) (P : S → Prop) : Prop where
  stays : ∀ e, e.ref ∈ ps → ∀ s s', P s → m.evStep e s s' → P s'
  swap : ∀ e f, e.ref ∈ ps → f.ref ∈ ps → e.ref ≠ f.ref → ∀ s s', P s →
    m.evFires [e, f] s s' → m.evFires [f, e] s s'

theorem PortsCommute.perm {ps} {P : S → Prop} (h : PortsCommute m ps P) {b b' : List (Ev String)}
    (hp : b.Perm b') (hb : ∀ e ∈ b, e.ref ∈ ps) (hn : (b.map Ev.ref).Nodup) (hs : P s)
    (hf : m.evFires b s s') : m.evFires b' s s' := by
  induction hp generalizing s with
  | nil => exact hf
  | cons e _ ih =>
    obtain ⟨s₁, he, hf⟩ := hf
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.nodup_cons] at hb hn
    exact ⟨s₁, he, ih hb.2 hn.2 (h.stays e hb.1 _ _ hs he) hf⟩
  | swap e f l =>
    obtain ⟨s₁, he, s₂, hf, hl⟩ := hf
    simp only [List.mem_cons, forall_eq_or_imp, List.map_cons, List.nodup_cons, not_or] at hb hn
    obtain ⟨s₃, he', s₄, hf', rfl⟩ := h.swap f e hb.1 hb.2.1 hn.1.1 _ _ hs ⟨s₁, he, s₂, hf, rfl⟩
    exact ⟨s₃, he', s₄, hf', hl⟩
  | trans hp _ ih ih' =>
    exact ih' (fun e he => hb e (hp.mem_iff.mpr he)) ((hp.map _).nodup_iff.mp hn) hs (ih hb hn hs hf)

/-- A cycle that starts with its handshakes and then fires rules, when the ports
can be used in any order. -/
theorem PortsCommute.cycle {ps} {P : S → Prop} (h : PortsCommute m ps P) {b tr : List (Ev String)}
    (hb : ∀ e ∈ b, e.ref ∈ ps) (hn : (b.map Ev.ref).Nodup) (hs : P s) (hf : m.evFires b s s')
    (hr : Does m s' [] s'') (hp : tr.Perm b) : Does m s (tr.map Ev.toIO) s'' := by
  simpa using (Does.batch (h.perm hp.symm hb hn hs hf)).trans hr

/-- A module that can output something now or later can do something now: output,
or take an internal step.  Used to show that a state has nothing to output. -/
theorem CanOutput.now {V : Type} {c : Chan V} (h : CanOutput m c s) :
    (∃ v s', m.evStep (.out c.name v) s s') ∨ ∃ r ∈ m.internals, ∃ s', r s s' := by
  obtain ⟨x, s', h⟩ := h
  generalize htr : [IOEvent.output c.name (⟨c.T, x⟩ : Σ T : Type, T)] = tr at h
  cases h with
  | refl => simp at htr
  | step _ s₂ _ l₁ l₂ h _ =>
    obtain ⟨-, ⟨e, rfl, he⟩ | ⟨rfl, r, hr, h⟩⟩ := step_cases h
    · cases e <;> simp [Ev.toIO] at htr
      obtain ⟨⟨rfl, rfl⟩, -⟩ := htr
      exact .inl ⟨_, _, he⟩
    · exact .inr ⟨r, hr, _, h⟩

end

/-! ## The ports of a pinout -/

section

variable {V : Type} (i : Pinout V)

/-- The ports, as calls. -/
def Pinout.refs : List (PortRef String) :=
  i.outs.map (.out ·.name) ++ i.ins.map (.inp ·.name)

variable {i}

theorem Pinout.handshakes_refs (v : V) : ((i.handshakes v).map Ev.ref).Sublist i.refs := by
  simp only [Pinout.handshakes, Pinout.refs, List.map_append, List.map_map]
  exact .append (List.filter_sublist.map _) (List.filter_sublist.map _)

theorem Pinout.mem_refs {v : V} {e} (h : e ∈ i.handshakes v) : e.ref ∈ i.refs :=
  (i.handshakes_refs v).subset (List.mem_map_of_mem h)

/-- If the matrix allows some order of all ports, the handshakes of a cycle have one. -/
theorem Pinout.ordered {cm : CM String} (h : cm.HasOrder i.refs) (v : V) :
    ∃ tr : List (Ev String), tr.Perm (i.handshakes v) ∧ cm.Admissible tr := by
  obtain ⟨o, hp, ho⟩ := h
  obtain ⟨o', hp', hs⟩ := List.exists_perm_sublist (i.handshakes_refs v) hp.symm
  obtain ⟨tr, htr, rfl⟩ := exists_perm_of_map_perm (f := Ev.ref) hp'
  exact ⟨tr, htr, by simpa [CM.Admissible, List.pairwise_map] using ho.sublist hs⟩

end

section

variable {V S : Type}

/-- The ports of `m` are the channels of the pinout. -/
theorem Pinout.Fits.owns {i : Pinout V} {m : StringModule S} (h : i.Fits m) (r : PortRef String) :
    m.owns r = decide (r ∈ i.refs) := by
  have key : ∀ {pm : PortMap String (RelIO S)} {cs : List (Chan V)},
      pm.mapVal (fun _ => Sigma.fst) = (cs.map fun c => (c.name, c.T)).toAssocList →
      ∀ p, (pm.find? p).isSome = decide (∃ c ∈ cs, c.name = p) := by
    intro pm cs h p
    have := congrArg Option.isSome (types_find h p)
    rw [Option.isSome_map, Option.isSome_map] at this
    rw [this, Bool.eq_iff_iff]
    simp [Chan.sig?]
  cases r with
  | inp p => simpa [refs, Module.owns, -Batteries.AssocList.find?_eq] using key h.ins p
  | out p => simpa [refs, Module.owns, -Batteries.AssocList.find?_eq] using key h.outs p

theorem Pinout.Fits.nodup {i : Pinout V} {m : StringModule S} (h : i.Fits m) : i.refs.Nodup := by
  have hi := h.ins_nodup.map (f := PortRef.inp) (fun _ _ => by simp)
  have ho := h.outs_nodup.map (f := PortRef.out) (fun _ _ => by simp)
  rw [List.map_map] at hi ho
  exact List.nodup_append.mpr ⟨ho, hi, by simp⟩

end

/-! ## Control bits -/

theorem bit_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

@[simp] theorem bit_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide

@[simp] theorem bit_and_one (x : BitVec 1) : x &&& 1#1 = x := by revert x; decide

@[simp] theorem bit_one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide

@[simp] theorem bit_not_eq_one (x : BitVec 1) : ~~~x = 1#1 ↔ x = 0#1 := by revert x; decide

@[simp] theorem bit_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide

theorem ofBool_eq_one {b : Bool} : BitVec.ofBool b = 1#1 ↔ b = true := by cases b <;> simp

theorem bit_and_eq_one {x y : BitVec 1} : x &&& y = 1#1 ↔ x = 1#1 ∧ y = 1#1 := by
  revert x y; decide

/-- Some bits of a value are the values of those nets. -/
theorem extract_bits {env : NetEnv} {t w k n : Nat} {l : List Bit} (h : k + n ≤ w) :
    (evalBitsW env t w l).extractLsb' k n = evalBitsW env t n ((l.drop k).take n) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_extractLsb', evalBitsW_getLsbD, List.length_take, List.length_drop,
    List.getElem_take, List.getElem_drop]
  have : k + i < w := by omega
  by_cases hl : k + i < l.length
  · have : i < min n (l.length - k) := by omega
    simp_all
  · simp [hl, show ¬ i < l.length - k by omega]

/-- The content of a queue of one place: a "full" bit and a register. -/
def held {T : Type} (full : BitVec 1) (x : T) : List T := if full = 1#1 then [x] else []

/-- `w` nets from `lo` on. -/
def bus (w lo : Nat) : List Bit := (List.range w).map fun k => .net (lo + k)

/-- An `eq` gate extends its inputs to the width `max w w`.  For `yosys_simp`. -/
theorem beq_extended {w : Nat} (a b : BitVec w) :
    (a.setWidth (max w w) == b.setWidth (max w w)) = (a == b) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

theorem beq_extended_const {w n : Nat} (a : BitVec w) :
    (a.setWidth (max w w) == BitVec.ofNat (max w w) n) = (a == BitVec.ofNat w n) := by
  rw [Bool.eq_iff_iff]
  simp [← BitVec.toNat_inj]

/-- A register that holds a pair is two registers. -/
theorem pair_ite {S T : Type} {p : Prop} [Decidable p] {a b : S × T} :
    (if p then a else b) = (if p then a.1 else b.1, if p then a.2 else b.2) := by
  split <;> rfl

/-! ## Machines -/

/-- Registers `R`, wires `V`. -/
structure Machine (V R : Type) where
  start : R → Prop
  /-- What the registers say about the wires: the output wires. -/
  wires : R → V → Prop
  next : R → V → R

section

variable {V R S : Type}

/-- The registers `r` and the wires `v`, from some cycle on. -/
def Machine.Run (mach : Machine V R) (r : Nat → R) (v : Nat → V) : Prop :=
  ∀ t, mach.wires (r t) (v t) ∧ r (t + 1) = mach.next (r t) (v t)

/-- Every cycle of the machine is a run of `m`, for each order of the handshakes
that `cm` allows.  `Rel` relates the registers to the state of `m`. -/
structure Machine.Obeys (mach : Machine V R) (m : StringModule S) (cm : CM String)
    (i : Pinout V) (Rel : R → S → Prop) : Prop where
  start : ∀ r, mach.start r → ∃ s, m.init_state s ∧ Rel r s
  ordered : ∀ v, ∃ tr : List (Ev String), tr.Perm (i.handshakes v) ∧ cm.Admissible tr
  cycle : ∀ r v s (tr : List (Ev String)), mach.wires r v → Rel r s → tr.Perm (i.handshakes v) → cm.Admissible tr →
    ∃ s', Does m s (tr.map Ev.toIO) s' ∧ Rel (mach.next r v) s'

/-- And it makes progress. -/
structure Machine.Implements (mach : Machine V R) (m : StringModule S) (cm : CM String)
    (i : Pinout V) (Rel : R → S → Prop) : Prop extends mach.Obeys m cm i Rel where
  outputs : ∀ r v s, mach.Run r v → Rel (r 0) s → ∀ c ∈ i.outs, CanOutput m c s →
    i.Taking v → ∃ k, c.valid (v k) = 1#1
  inputs : ∀ r v s, mach.Run r v → Rel (r 0) s → ∀ c ∈ i.ins, CanInput m c s →
    i.Taking v → i.Offering v → ∃ k, c.ready (v k) = 1#1

/-- The netlist computes the machine: the wires are those of a run, for some values
of the registers.  "Some", because the contents of a memory are on no wire. -/
def Computes (rtl : YosysModule) (i : Pinout V) (mach : Machine V R) : Prop :=
  ∀ env, rtl.valid env → ∃ r : Nat → R, mach.start (r 0) ∧ mach.Run r (i.view rtl env)

theorem Machine.Obeys.tracks {mach : Machine V R} {m : StringModule S} {cm : CM String}
    {i : Pinout V} {Rel} (h : mach.Obeys m cm i Rel) {r v} (hs : mach.start (r 0))
    (hrun : mach.Run r v) : Tracks m cm (fun t => i.handshakes (v t)) fun t => Rel (r t) :=
  ⟨h.start _ hs, fun _ => h.ordered _, fun t s tr hs hp ha =>
    (hrun t).2 ▸ h.cycle (r t) _ s tr (hrun t).1 hs hp ha⟩

theorem Machine.lowers {mach : Machine V R} {m : StringModule S} {cm : CM String} {i : Pinout V}
    {Rel} {rtl : YosysModule}
    (hports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = i.ports)
    (hclk : ClockedBy rtl i.clock = true) (hwf : rtl.wellFormed = true) (hcomp : Computes rtl i mach)
    (himp : mach.Implements m cm i Rel) : Lowers m cm rtl i := by
  refine ⟨⟨hports, hclk, receptive_of_wellFormed hwf⟩, fun env hv => ?_⟩
  obtain ⟨r, hstart, hrun⟩ := hcomp env hv
  have later : ∀ t, mach.Run (fun k => r (t + k)) (fun k => i.view rtl env (t + k)) :=
    fun t k => hrun (t + k)
  exact ⟨_, himp.tracks hstart hrun,
    fun t s hs => himp.outputs _ _ s (later t) hs, fun t s hs => himp.inputs _ _ s (later t) hs⟩

/-- If the matrix leaves one order for the handshakes, one run is enough.  Rules may fire
anywhere in it, also several times. -/
theorem Machine.Obeys.of_run {mach : Machine V R} {m : StringModule S} {cm : CM String}
    {i : Pinout V} {Rel : R → S → Prop} (order : V → List (Ev String))
    (start : ∀ r, mach.start r → ∃ s, m.init_state s ∧ Rel r s)
    (perm : ∀ v, (order v).Perm (i.handshakes v)) (adm : ∀ v, cm.Admissible (order v))
    (anti : ∀ x ∈ i.refs, ∀ y ∈ i.refs, cm x y → cm y x → x = y) (nodup : i.refs.Nodup)
    (cycle : ∀ r v s, mach.wires r v → Rel r s →
      ∃ s', Does m s ((order v).map Ev.toIO) s' ∧ Rel (mach.next r v) s') : mach.Obeys m cm i Rel where
  start := start
  ordered v := ⟨_, perm v, adm v⟩
  cycle r v s tr hw hr hp ha := by
    have : tr = order v := by
      refine List.Perm.eq_of_pairwise (fun a b hx hy h h' => ?_) ha (adm v) (hp.trans (perm v).symm)
      have hx := hp.mem_iff.mp hx
      have hy := (perm v).mem_iff.mp hy
      exact List.inj_on_of_nodup_map (nodup.sublist (Pinout.handshakes_refs v)) hx hy
        (anti _ (Pinout.mem_refs hx) _ (Pinout.mem_refs hy) h h')
    exact this ▸ cycle r v s hw hr

/-- The same without rules. -/
theorem Machine.Obeys.of_one {mach : Machine V R} {m : StringModule S} {cm : CM String}
    {i : Pinout V} {Rel : R → S → Prop} (order : V → List (Ev String))
    (start : ∀ r, mach.start r → ∃ s, m.init_state s ∧ Rel r s)
    (perm : ∀ v, (order v).Perm (i.handshakes v)) (adm : ∀ v, cm.Admissible (order v))
    (anti : ∀ x ∈ i.refs, ∀ y ∈ i.refs, cm x y → cm y x → x = y) (nodup : i.refs.Nodup)
    (cycle : ∀ r v s, mach.wires r v → Rel r s →
      ∃ s', m.evFires (order v) s s' ∧ Rel (mach.next r v) s') : mach.Obeys m cm i Rel :=
  .of_run order start perm adm anti nodup fun r v s hw hr =>
    (cycle r v s hw hr).imp fun _ h => ⟨.batch h.1, h.2⟩

end

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.PortsCommute.cycle
#print axioms Graphiti.AtomicActions.Lowering.Machine.lowers
