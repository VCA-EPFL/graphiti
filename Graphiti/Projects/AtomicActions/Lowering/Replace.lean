/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Lines

/-!
# Other gates for some lines of a netlist

To make a circuit faster, some of its equations are computed in another way.  A proof about the old equations stays
valid if the new equations imply the old ones.  `of_without` says that only the lines that changed need a proof.
-/

namespace Graphiti.AtomicActions.Lowering.Line

/-- The first net that a line drives. -/
def key : Line → Nat
  | wire (.net n _) _ => n
  | reg (.net n _) .. => n
  | _ => 0

/-- The lines that do not drive the nets `ns`. -/
def without (ns : List Nat) (ls : List Line) : List Line := ls.filter fun l => !ns.contains l.key

theorem of_without {ns : List Nat} {ls : List Line} {P : Line → Prop} (h : ∀ l ∈ without ns ls, P l)
    (o : ∀ l ∈ ls.filter fun l => ns.contains l.key, P l) : ∀ l ∈ ls, P l := by
  simp only [without] at h
  grind

theorem stays {ns : List Nat} {ls : List Line} {P : Line → Prop} (h : ∀ l ∈ without ns ls, P l) {l : Line} (hl : l ∈ ls)
    (k : ns.contains l.key = false) : P l := by
  simp only [without] at h
  grind

end Graphiti.AtomicActions.Lowering.Line

#print axioms Graphiti.AtomicActions.Lowering.Line.of_without
