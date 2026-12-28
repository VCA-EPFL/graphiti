/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Maï-Linh Cordonnier
-/

module

public import Graphiti.Core.Graph.Module
public import Graphiti.Core.TreeMap.Lemmas

@[expose] public section

namespace Graphiti.NatModule

-- g ∘ f. state = (f(in), g(f(in)))
@[drunfold, drcomponents] def gcompf (T : Type)(f g : T -> T) : NatModule ((List T) × (List T)) :=
  {
    inputs := .ofList [(0, ⟨ T, λ s tt s' => s' = (s.fst.concat (f tt), s.snd) ⟩)],
    internals := [λ s s' => s' = (∅, s.snd ++ s.fst.map g)],
    outputs := .ofList [(0, ⟨ T, λ s tt s' => s = (s'.fst, tt :: s'.snd) ⟩)],
    init_state := λ s => s = ([], []),
  }

-- def gfmodule : NatModule (List Nat) := gcompf Nat (fun a => a + 1) (fun a => a + 1)

end Graphiti.NatModule
