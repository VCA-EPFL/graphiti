/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine

/-!
# One netlist, two instances

To use a circuit twice, its ports need two names.  `Sound.rename`: a netlist that is
sound for `m` is sound for `m` with other port names.  The names of its wires do not
change (`Joint` renames those).

The renaming `f` is its own inverse, such as `swap "total" "second"`, which exchanges
two instance names.
-/

namespace Graphiti

/-- Exchange the instance names `a` and `b`. -/
def InternalPort.swap (a b : String) : InternalPort String → InternalPort String
  | ⟨.internal n, m⟩ => ⟨.internal (if n = a then b else if n = b then a else n), m⟩
  | p => p

theorem InternalPort.swap_swap {a b : String} : Function.Involutive (InternalPort.swap a b) := by
  rintro ⟨_ | n, m⟩ <;> simp only [swap]
  grind

def PortRef.rename (f : InternalPort String → InternalPort String) : PortRef String → PortRef String
  | .inp p => .inp (f p)
  | .out p => .out (f p)

def Ev.rename (f : InternalPort String → InternalPort String) : Ev String → Ev String
  | .inp p v => .inp (f p) v
  | .out p v => .out (f p) v

namespace AtomicActions.Lowering

open Graphiti.RTLIL.Json Module

variable {V S : Type} {f : InternalPort String → InternalPort String}

/-- The same channels, with other names. -/
def Pinout.rename (i : Pinout V) (f : InternalPort String → InternalPort String) : Pinout V :=
  { i with
    ins := i.ins.map fun c => { c with name := f c.name }
    outs := i.outs.map fun c => { c with name := f c.name } }

theorem Pinout.handshakes_rename {i : Pinout V} {v : V} :
    (i.rename f).handshakes v = (i.handshakes v).map (Ev.rename f) := by
  simp [handshakes, rename, List.filter_map, Function.comp_def, Ev.rename]

/-- The matrix for the new names. -/
def _root_.Graphiti.CM.rename (cm : CM String) (f : InternalPort String → InternalPort String) :
    CM String := fun x y => cm (x.rename f) (y.rename f)

instance {cm : CM String} [DecidableRel cm] : DecidableRel (cm.rename f) := fun _ _ =>
  inferInstanceAs (Decidable (cm _ _))

theorem evStep_rename {m : StringModule S} (hf : Function.Involutive f) {e : Ev String} {s s'} :
    (m.mapPorts f).evStep (e.rename f) s s' ↔ m.evStep e s s' := by
  cases e with
  | inp p v =>
    rw [Ev.rename, evStep_inp_of_getIO (x := m.inputs.getIO p)]
    · rfl
    · simp only [mapPorts, mapInputPorts, mapOutputPorts, PortMap.getIO,
        Batteries.AssocList.mapKey_find? hf.injective]
  | out p v =>
    rw [Ev.rename, evStep_out_of_getIO (x := m.outputs.getIO p)]
    · rfl
    · simp only [mapPorts, mapInputPorts, mapOutputPorts, PortMap.getIO,
        Batteries.AssocList.mapKey_find? hf.injective]

/-- An event of the renamed module, whatever its port. -/
theorem evStep_mapPorts {m : StringModule S} (hf : Function.Involutive f) {e : Ev String} {s s'} :
    (m.mapPorts f).evStep e s s' ↔ m.evStep (e.rename f) s s' := by
  have := evStep_rename (m := m) hf (e := e.rename f) (s := s) (s' := s')
  cases e <;> simpa [Ev.rename, hf _] using this

theorem Does.rename {m : StringModule S} (hf : Function.Involutive f) {b : List (Ev String)}
    {s s'} (h : Does m s (b.map Ev.toIO) s') :
    Does (m.mapPorts f) s ((b.map (Ev.rename f)).map Ev.toIO) s' := by
  refine h.ind (Q := fun s l s' => ∀ b : List (Ev String), l = b.map Ev.toIO →
    Does (m.mapPorts f) s ((b.map (Ev.rename f)).map Ev.toIO) s') ?_ ?_ ?_ b rfl
  · rintro s b hb
    obtain rfl : b = [] := by simpa using hb.symm
    exact .refl
  · rintro e s s₁ tr s' he ih (_ | ⟨e', b⟩) hb
    · simp at hb
    · obtain ⟨h, rfl⟩ := List.cons.inj hb
      obtain rfl : e = e' := by cases e <;> cases e' <;> simp_all [Ev.toIO]
      exact (Does.batch (b := [_]) ⟨_, (evStep_rename hf).mpr he, rfl⟩).trans (ih b rfl)
  · exact fun r hr s s₁ tr s' hs ih b hb => 
      (Does.rule (m := m.mapPorts f) hr hs).trans (ih b hb)

theorem Sound.rename {m : StringModule S} {cm : CM String} {rtl : YosysModule} {i : Pinout V}
    (h : Sound m cm rtl i) (hf : Function.Involutive f) :
    Sound (m.mapPorts f) (cm.rename f) rtl (i.rename f) := by
  have back : ∀ b : List (Ev String), (b.map (Ev.rename f)).map (Ev.rename f) = b := fun b => by
    have : Ev.rename f ∘ Ev.rename f = id := by
      funext e
      cases e <;> simp [Ev.rename, hf _]
    simp [this]
  have adm : ∀ b : List (Ev String), (cm.rename f).Admissible b ↔
      cm.Admissible (b.map (Ev.rename f)) := fun b => by
    rw [CM.Admissible, CM.Admissible, List.pairwise_map]
    refine List.Pairwise.iff fun x y => ?_
    cases x <;> cases y <;> rfl
  refine ⟨⟨h.ports, h.clocked, h.runs⟩, fun env hv => ?_⟩
  obtain ⟨Inv, h⟩ := h.cycles env hv
  refine ⟨Inv, h.start, fun t => ?_, fun t s tr hi hp ha => ?_⟩
  · obtain ⟨tr, hp, ha⟩ := h.ordered t
    exact ⟨_, Pinout.handshakes_rename ▸ hp.map _, (adm _).mpr (by rwa [back])⟩
  · obtain ⟨s', hd, hi⟩ := h.cycle t s (tr.map (Ev.rename f)) hi
      (back (i.handshakes _) ▸ (Pinout.handshakes_rename (i := i) ▸ hp).map _) ((adm _).mp ha)
    exact ⟨s', by simpa only [back] using hd.rename hf, hi⟩

end AtomicActions.Lowering

end Graphiti

#print axioms Graphiti.AtomicActions.Lowering.Sound.rename
