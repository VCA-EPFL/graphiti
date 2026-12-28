/-
Copyright (c) 2025-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.IR

/-!
# Constructing and checking CFG graphs

Builds an `ExprHigh String DFGandCFG` from CompCert RTL code (`codeToCCCFG`), and defines the executable well-typedness
check (`check`) and program-counter label checker (`Labels.ofGraph`, `Labels.check`).  Keeping these executable checks
separate from `Semantics/` allows the frontend and CLI to compile without importing proof modules.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-! ### Graph construction -/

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

def instrToCCCFG (g : CCCFG) (label : String) : Instruction → Except String CCCFG
| op@(.Inop next) =>
  return connectCCCFG {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 1, .cfg op)}
    ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{next}", "in1"⟩
| op@(.Iop _ _ _ next) =>
  return connectCCCFG {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 1, .cfg op)}
    ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{next}", "in1"⟩
| op@(.Icond _ _ true_next false_next) =>
  return {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 2, .cfg op)}
    |> (connectCCCFG · ⟨.internal s!"{label}", "out1"⟩ ⟨.internal s!"{true_next}", "in1"⟩)
    |> (connectCCCFG · ⟨.internal s!"{label}", "out2"⟩ ⟨.internal s!"{false_next}", "in1"⟩)
| op@(.Ireturn _) =>
  -- The output carries the result of the function.
  return {g with modules := g.modules.cons s!"{label}" (PortMapping.generate s!"{label}" 1 1, .cfg op)}
| op => throw s!"node {label}: unsupported instruction: {repr op}"

def codeToCCCFG (code : Code) : Except String CCCFG :=
  code.foldlM instrToCCCFG ⟨∅, ∅⟩

/-! ### Executable type check for CFG graphs -/

/-- The types of the tokens in a CFG. -/
inductive TokenTy where
/-- The state of the function. -/
| state
/-- The value and the memory that are returned. -/
| result
deriving DecidableEq, Repr

/-- The ports with the given names, which all have the type `t`. -/
def typedPorts (names : List String) (t : TokenTy) : PortMap String TokenTy :=
  (names.map fun name => (⟨.top, name⟩, t)).toAssocList

/-- The types of the ports of a node of a CFG. -/
def DFGandCFG.portTypes : DFGandCFG → Option (PortMap String TokenTy × PortMap String TokenTy)
  | .cfg i =>
    if i.wellFormed then
      match i with
      | .Icond .. => some (typedPorts ["in1"] .state, typedPorts ["out1", "out2"] .state)
      | .Ijumptable .. => none
      | .Ireturn _ => some (typedPorts ["in1"] .state, typedPorts ["out1"] .result)
      | _ => some (typedPorts ["in1"] .state, typedPorts ["out1"] .state)
    else none
  | .dfg (.merge .state) => some (typedPorts ["in1", "in2"] .state, typedPorts ["out1"] .state)
  | _ => none

/-- Compute the types of the open ports of a graph, if all its connections have the right type. -/
def ExprLow.check : ExprLow String DFGandCFG → Option (PortMap String TokenTy × PortMap String TokenTy)
  | .base m t => do
    let (i, o) ← t.portTypes
    if m.input.keysList.Perm i.keysList ∧ m.output.keysList.Perm o.keysList ∧ m.input.invertible ∧ m.output.invertible
    then some (i.mapKey m.input.bijectivePortRenaming, o.mapKey m.output.bijectivePortRenaming)
    else none
  | .product a b => do
    let (i, o) ← check a
    let (i', o') ← check b
    some (i ++ i', o ++ o')
  | .connect c e => do
    let (i, o) ← check e
    if (i.find? c.input).isSome ∧ i.find? c.input = o.find? c.output then
      some (i.eraseAll c.input, o.eraseAll c.output)
    else none

def check (g : ExprHigh String DFGandCFG) : Bool := (g.lower.bind ExprLow.check).isSome

/-! ### Program-counter labels for CFG graphs -/

/-- The program counter of the tokens on every port.  An output without a program counter carries a result. -/
structure Labels where
  ins : InternalPort String → Node
  outs : InternalPort String → Option Node

namespace Labels

variable (L : Labels)

/-- A node, whose ports are renamed by `i` and `o`, agrees with the code of the function. -/
def node (f : Function) (i o : InternalPort String → InternalPort String) : DFGandCFG → Bool
  | .cfg instr => f.instr (L.ins (i ⟨.top, "in1"⟩)) = some instr &&
    match instr with
    | .Icond _ _ n₁ n₂ => L.outs (o ⟨.top, "out1"⟩) = some n₁ && L.outs (o ⟨.top, "out2"⟩) = some n₂
    | .Ijumptable .. => false
    | .Ireturn _ => L.outs (o ⟨.top, "out1"⟩) = none
    | .Inop n | .Iop _ _ _ n | .Iload _ _ _ _ n | .Istore _ _ _ _ n | .Icall _ _ _ n => L.outs (o ⟨.top, "out1"⟩) = some n
  | .dfg (.merge .state) =>
    L.outs (o ⟨.top, "out1"⟩) = some (L.ins (i ⟨.top, "in1"⟩)) && L.outs (o ⟨.top, "out1"⟩) = some (L.ins (i ⟨.top, "in2"⟩))
  | _ => false

/-- The nodes and connections of a graph agree with the code of the function. -/
def follows (f : Function) : ExprLow String DFGandCFG → Bool
  | .base m t => L.node f m.input.bijectivePortRenaming m.output.bijectivePortRenaming t
  | .product a b => follows f a && follows f b
  | .connect c e => L.outs c.output = some (L.ins c.input) && follows f e

def check (f : Function) (g : ExprHigh String DFGandCFG) : Bool := g.lower.any (L.follows f)

/-- The program counter of an input or an output, where `entry` is the one of the inputs of the graph. -/
def infer (g : ExprHigh String DFGandCFG) (entry : Node) : Nat → InternalPort String ⊕ InternalPort String → Option Node
  | 0, _ => none
  | n + 1, .inl p => (g.connections.find? (·.input = p)).elim (some entry) fun c => infer g entry n (.inr c.output)
  | n + 1, .inr p => do
    let (_, m, t) ← g.modules.toList.find? fun (_, m, _) => (m.output.findEntryP? fun _ q => q = p).isSome
    let (port, _) ← m.output.findEntryP? fun _ q => q = p
    match t with
    | .cfg i => i.successors[if port.name = "out1" then 0 else 1]?
    | _ => infer g entry n (.inl (← m.input.find? ⟨.top, "in1"⟩))

/-- The labels of a graph whose inputs have the program counter `entry`. -/
def ofGraph (g : ExprHigh String DFGandCFG) (entry : Node) : Labels where
  ins p := (infer g entry (2 * g.modules.toList.length + 2) (.inl p)).getD 0
  outs p := infer g entry (2 * g.modules.toList.length + 2) (.inr p)

end Labels

end Graphiti.CFG
