/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Trace

@[expose] public section

namespace Graphiti.Module

/--
info: 'Graphiti.Module.refines_implies_trace_inclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms refines_implies_trace_inclusion

end Graphiti.Module
