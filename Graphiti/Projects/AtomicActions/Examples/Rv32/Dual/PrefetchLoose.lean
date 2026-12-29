/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchNet
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickLoose

/-!
# The cells of `prefetch`, of memories that always answer, and the copies of registers

As in `QuickLoose.lean`.  The data memory of this chip has a pin for each byte that is written, and a pin that is 1 for the addresses of the devices.  So the
bytes to write are computed before it is known whether the address is one of the memory (`puts`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Lowering
open Ecp5 hiding Cell
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-- The bytes that a store writes, if its address is one of the memory. -/
def puts : Exp 4 := .net (spare + 60) 4

def putLine : Line := puts ::= Exp.rep 4 store &&& dreqS

/-- The handshakes and the bytes. -/
def more : YosysModule :=
  let puts := netlist "puts" [] [putLine] (spare + 200)
  { shakes with cells := puts.cells ++ shakes.cells, inits := puts.inits ++ shakes.inits }

def loose : YosysModule := looseOf more prefetchNet

set_option maxRecDepth 100000 in
yosys_literal looseNet of loose

attribute [implemented_by loose] looseNet

theorem unordered_eq : looseNet.cells = unordered more prefetchNet := by rw [looseNet.same]; rfl

theorem loose_inits : looseNet.inits = more.inits ++ prefetchNet.inits := by rw [looseNet.same]; rfl

end Graphiti.AtomicActions.Rv32.Dual.Prefetch
