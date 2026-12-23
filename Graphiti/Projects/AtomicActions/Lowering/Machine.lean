/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Contract
import Graphiti.Projects.AtomicActions.Traces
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

/-- A step taken only when `b` holds. -/
theorem Does.when {b : Prop} [Decidable b] (h : b → Does m s tr s') :
    Does m s (if b then tr else []) (if b then s' else s) := by
  split
  · exact h ‹_›
  · exact .refl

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

/-! ## Control bits -/

theorem bit_cases (x : BitVec 1) : x = 0#1 ∨ x = 1#1 := by revert x; decide

@[simp] theorem bit_or_one (x : BitVec 1) : x ||| 1#1 = 1#1 := by revert x; decide

@[simp] theorem bit_and_one (x : BitVec 1) : x &&& 1#1 = x := by revert x; decide

@[simp] theorem bit_one_and (x : BitVec 1) : 1#1 &&& x = x := by revert x; decide

@[simp] theorem bit_not_eq_one (x : BitVec 1) : ~~~x = 1#1 ↔ x = 0#1 := by revert x; decide

@[simp] theorem bit_one_or (x : BitVec 1) : 1#1 ||| x = 1#1 := by revert x; decide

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

/-- Every cycle of the machine is a run of `m`.  `Rel` relates the registers to
the state of `m`. -/
structure Machine.Implements (mach : Machine V R) (m : StringModule S) (i : Pinout V)
    (Rel : R → S → Prop) : Prop where
  start : ∀ r, mach.start r → ∃ s, m.init_state s ∧ Rel r s
  cycle : ∀ r v s, mach.wires r v → Rel r s →
    ∃ tr s', tr.Perm (i.handshakes v) ∧ Does m s tr s' ∧ Rel (mach.next r v) s'
  outputs : ∀ r v s, mach.Run r v → Rel (r 0) s → ∀ c ∈ i.outs, CanOutput m c s →
    i.Taking v → ∃ k, c.valid (v k) = 1#1
  inputs : ∀ r v s, mach.Run r v → Rel (r 0) s → ∀ c ∈ i.ins, CanInput m c s →
    i.Taking v → i.Offering v → ∃ k, c.ready (v k) = 1#1

/-- The netlist computes the machine: the wires are those of a run, for some values
of the registers.  "Some", because the contents of a memory are on no wire. -/
def Computes (rtl : YosysModule) (i : Pinout V) (mach : Machine V R) : Prop :=
  ∀ env, rtl.valid env → ∃ r : Nat → R, mach.start (r 0) ∧ mach.Run r (i.view rtl env)

theorem Machine.lowers {mach : Machine V R} {m : StringModule S} {i : Pinout V} {Rel}
    {rtl : YosysModule}
    (hports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = i.ports)
    (hclk : ClockedBy rtl i.clock = true) (hwf : rtl.wellFormed = true) (hcomp : Computes rtl i mach)
    (himp : mach.Implements m i Rel) : Lowers m rtl i := by
  refine ⟨hports, hclk, receptive_of_wellFormed hwf, fun env hv => ?_⟩
  obtain ⟨r, hstart, hrun⟩ := hcomp env hv
  obtain ⟨s₀, hs₀, hrel₀⟩ := himp.start _ hstart
  have : Nonempty S := ⟨s₀⟩
  choose! tr next hperm hdoes hnext using
    fun t s => himp.cycle (r t) (i.view rtl env t) s (hrun t).1
  let s : Nat → S := fun t => t.rec s₀ next
  have hrel : ∀ t, Rel (r t) (s t) := by
    intro t
    induction t with
    | zero => exact hrel₀
    | succ t ih => exact (hrun t).2 ▸ hnext t _ ih
  have later : ∀ t, mach.Run (fun k => r (t + k)) (fun k => i.view rtl env (t + k)) :=
    fun t k => hrun (t + k)
  exact ⟨s, hs₀, fun t => ⟨_, hperm t _ (hrel t), hdoes t _ (hrel t)⟩,
    fun t => himp.outputs _ _ _ (later t) (hrel t), fun t => himp.inputs _ _ _ (later t) (hrel t)⟩

end

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Machine.lowers
