/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.RewriterLemmas

@[expose] public section

namespace Graphiti.RewriterLemmas.Test

/--
info: 'Graphiti.run'_refines' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms run'_refines

end Graphiti.RewriterLemmas.Test
