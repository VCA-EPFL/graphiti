/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Schedule

/-!
# Circuits that do their methods in one order

`CM.line l` is the matrix that puts the methods in the order of the list `l`.  Many circuits
have such a matrix: the method that frees a place comes before the one that takes it.  Then a
cycle has only one order to follow: `Machine.Obeys.of_line`.
-/

namespace Graphiti

/-- In the order of the list `l`. -/
def CM.line (l : List (PortRef String)) : CM String := fun x y => l.idxOf x ≤ l.idxOf y

instance {l} : DecidableRel (CM.line l) := fun _ _ => by
  unfold CM.line
  infer_instance

theorem CM.line_pairwise {l : List (PortRef String)} (h : l.Nodup) : l.Pairwise (CM.line l) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp only [CM.line, h.idxOf_getElem]
  omega

namespace AtomicActions.Lowering

open Module

theorem Offer.shown_refs (l : List Offer) :
    ((l.flatMap Offer.shown).map Ev.ref).Sublist (l.map (·.ev.ref)) := by
  induction l with
  | nil => simp
  | cons o l ih =>
    simp only [List.flatMap_cons, List.map_append, List.map_cons, Offer.shown]
    split
    · simpa using ih
    · simpa using ih.cons _

section

variable {V R S : Type} {mach : Machine V R} {m : StringModule S} {i : Pinout V} {Rel : R → S → Prop} {l : List (PortRef String)}
  (os : V → List Offer) (refs : ∀ v, (os v).map (·.ev.ref) = l) (nodup : l.Nodup) (perm : ∀ v, (os v).Perm (i.offers v))
  (own : i.refs.Perm l) (start : ∀ r, mach.start r → ∃ s, m.init_state s ∧ Rel r s)
include refs nodup

theorem line_admissible (v : V) : (CM.line l).Admissible ((os v).flatMap Offer.shown) := by
  have := (CM.line_pairwise nodup).sublist (refs v ▸ Offer.shown_refs (os v))
  simpa [CM.Admissible, List.pairwise_map] using this

include perm own start

/-- `os v` are the methods in the order `l`.  One run is enough. -/
theorem Machine.Obeys.of_line_run (cycle : ∀ r v s, mach.wires r v → Rel r s →
      ∃ s', Does m s (((os v).flatMap Offer.shown).map Ev.toIO) s' ∧ Rel (mach.next r v) s') : mach.Obeys m (.line l) i Rel :=
  .of_run (fun v => (os v).flatMap Offer.shown) start (fun v => Pinout.offers_shown ▸ (perm v).flatMap_right _)
    (line_admissible os refs nodup) (fun x hx y _ h h' => (List.idxOf_inj (own.mem_iff.mp hx)).mp (Nat.le_antisymm h h'))
    (own.nodup_iff.mpr nodup) cycle

/-- The same without rules. -/
theorem Machine.Obeys.of_line (cycle : ∀ r v s, mach.wires r v → Rel r s →
      ∃ s', m.evFires ((os v).flatMap Offer.shown) s s' ∧ Rel (mach.next r v) s') : mach.Obeys m (.line l) i Rel :=
  .of_one (fun v => (os v).flatMap Offer.shown) start (fun v => Pinout.offers_shown ▸ (perm v).flatMap_right _)
    (line_admissible os refs nodup) (fun x hx y _ h h' => (List.idxOf_inj (own.mem_iff.mp hx)).mp (Nat.le_antisymm h h'))
    (own.nodup_iff.mpr nodup) cycle

end

end AtomicActions.Lowering

end Graphiti

#print axioms Graphiti.AtomicActions.Lowering.Machine.Obeys.of_line
