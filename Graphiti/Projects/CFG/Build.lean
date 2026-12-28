/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.IR

/-!
# Constructing CFG graphs

Builds an `ExprHigh String DFGandCFG` from CompCert RTL code (`codeToCCCFG`).
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

def connectCCCFG (graph : CCCFG) (out inp : Port) : CCCFG :=
  match isInputConnected? graph inp with
  | some cur_out =>
    let m := s!"merge_{graph.modules.length}"
    ⟨ graph.modules.cons m (PortMapping.generate m 2 1, .dfg .merge),
      graph.connections.filter (· != ⟨cur_out, inp⟩)
      |>.cons ⟨⟨.internal m, "out1"⟩, inp⟩
      |>.cons ⟨out, ⟨.internal m, "in1"⟩⟩
      |>.cons ⟨cur_out, ⟨.internal m, "in2"⟩⟩
     ⟩
  | none =>
    {graph with connections := ⟨out, inp⟩ :: graph.connections}

def instrToCCCFG (g : CCCFG) (label : String) : Instruction → CCCFG
| op@(.Inop next) =>
  connectCCCFG {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 1, .cfg op)}
  ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{next}", "in1"⟩
| op@(.Iop operation regs dest next) =>
  connectCCCFG {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 1, .cfg op)}
  ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{next}", "in1"⟩
| op@(.Icond cond regs true_next false_next) =>
  {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 2, .cfg op)}
  |> (connectCCCFG · ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{true_next}", "in1"⟩)
  |> (connectCCCFG · ⟨.internal s!"{label}", "out2"⟩ ⟨.internal s!"{false_next}", "in1"⟩)
| op@(.Ireturn (.some reg)) =>
  {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 0, .cfg op)}
| op@(.Ireturn .none) =>
  {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 0, .cfg op)}
| _ => panic! "<not implemented>"

def codeToCCCFG (code : Code) : ExprHigh String DFGandCFG :=
  code.foldl instrToCCCFG ⟨∅, ∅⟩

end Graphiti.CFG
