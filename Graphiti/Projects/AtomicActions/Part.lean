/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Check
public import Graphiti.Projects.AtomicActions.Primitives.Register
public import Graphiti.Projects.AtomicActions.Primitives.Nodes
public import Graphiti.Projects.AtomicActions.Primitives.Queue

@[expose] public section

/-!
# Parts: a module with its matrix

A design used to spell out the matrix of its body, submodule by submodule.  A
`Part` carries its own, and `p ∥ q` combines both, so the matrix of a design
comes from its parts.

**The default is `CM.readsBeforeWrite`**: a rule makes any number of reads and
at most one action on each part (the discipline of `PerMethod.lean`).  A part
that supports more says so: `{ mod := fifo T n, cm := .outputsFirst }`.
Nodes have no state between rules, so theirs is `CM.top`.
-/

namespace Graphiti

/-- A module and the matrix its callers must follow. -/
structure Part (Ident S : Type _) where
  mod : Module Ident S
  cm : CM Ident := CM.readsBeforeWrite
  dec : DecidableRel cm := by infer_instance

namespace Part

variable {Ident : Type _} {S S' : Type _}

instance {p : Part Ident S} : DecidableRel p.cm := p.dec

variable [DecidableEq Ident]

/-- Two parts side by side; each keeps its matrix. -/
abbrev par (p : Part Ident S) (q : Part Ident S') : Part Ident (S × S') where
  mod := p.mod.product q.mod
  cm := CM.sum p.mod.owns p.cm q.cm

@[inherit_doc] infixr:60 " ∥ " => par

/-- Substitution inside `∥`. -/
theorem par_refines {I I' : Type _} {p : Part Ident S} {q : Part Ident S'}
    {i : Module Ident I} {j : Module Ident I'} (h : i ⊑[p.cm] p.mod) (h' : j ⊑[q.cm] q.mod) :
    i.product j ⊑[(p ∥ q).cm] (p ∥ q).mod := by
  obtain ⟨mm, -⟩ := id h
  simpa [par, Module.owns_eq (imod := i) (smod := p.mod)] using Module.refines_cm_product h h'

end Part

namespace Part

open AtomicActions (register joinNode funNode fork2Node)

/-! ## The primitives as parts -/

abbrev reg (T : Type) (n : String) (init : T) : Part String T := { mod := register T n init }

abbrev queue (T : Type) (n : String) : Part String (List T) := { mod := AtomicActions.queue T n }

abbrev join {A B C : Type} (r : A → B → C → Prop) (n : String) : Part String (Option A × Option B) :=
  { mod := joinNode r n, cm := .top }

abbrev func {A B : Type} (f : A → B) (n : String) : Part String (Option A) :=
  { mod := funNode f n, cm := .top }

abbrev fork (T : Type) (n : String) : Part String (List T × List T) :=
  { mod := fork2Node T n, cm := .top }

abbrev tick (n : String) : Part String Unit := { mod := AtomicActions.tick n, cm := .top }

end Part

end Graphiti

#print axioms Graphiti.Part.par_refines
