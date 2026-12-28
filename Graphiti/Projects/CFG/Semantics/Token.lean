/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Tuple
public import Graphiti.Core.Dataflow.Component

/-!
# Token semantics

`sem` gives every node of a graph its meaning as a `StringModule`.  The tokens of the control-flow graph are whole
program states.  A node of the control-flow graph takes a state, performs the RTL step of its instruction, and sends the
resulting state to one of its successors.  Which node holds the token therefore plays the role of the program counter.

`reads` and `writes` connect both worlds: `reads` takes a state apart into the values of some registers, and `writes`
updates some registers of a state.  The components of the dataflow graph have the semantics of
`Graphiti.Core.Dataflow.Component`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

/-! ### Nodes of the control-flow graph -/

namespace Token

/-- The ports `k, …, k + n - 1`. -/
@[drcomponents] def ports {S : Type} (f : Nat → RelIO S) : Nat → Nat → PortMap Nat (RelIO S)
  | _, 0 => .nil
  | k, n + 1 => .cons ↑k (f k) (ports f (k + 1) n)

/-- A node with a single output: a token `a` becomes some token `b` with `R a b`. -/
@[drunfold, drcomponents] def node {α β : Type} (R : α → β → Prop) : NatModule (List β) :=
  { inputs := [(0, ⟨α, fun q a q' => ∃ b, R a b ∧ q' = q ++ [b]⟩)].toAssocList
    outputs := [(0, ⟨β, fun q b q' => q = b :: q'⟩)].toAssocList
    init_state := fun q => q = [] }

/-- A node with `n` outputs: a token `a` leaves as `b` on output `k` for some `R a k b`. -/
@[drunfold, drcomponents] def switch {α β : Type} (n : Nat) (R : α → Nat → β → Prop) : NatModule (Nat → List β) :=
  { inputs := [(0, ⟨α, fun q a q' => ∃ k b, k < n ∧ R a k b ∧ q' = Function.update q k (q k ++ [b])⟩)].toAssocList
    outputs := ports (fun k => ⟨β, fun q b q' => ∃ bs, q k = b :: bs ∧ q' = Function.update q k bs⟩) 0 n
    init_state := fun q => q = fun _ => [] }

/-! ### Registers -/

/-- Output `k` carries the values of the `k`-th register.  The outputs do not wait for each other. -/
@[drunfold, drcomponents] def reads (l : List Reg) : NatModule (Nat → List Val) :=
  { inputs := [(0, ⟨State, fun q s q' => q' = fun k => q k ++ (l[k]?.map s.regs).toList⟩)].toAssocList
    outputs := ports (fun k => ⟨Val, fun q v q' => ∃ vs, q k = v :: vs ∧ q' = Function.update q k vs⟩) 0 l.length
    init_state := fun q => q = fun _ => [] }

/--
The first input carries states, and input `k + 1` the values for the `k`-th register.  If a register occurs more than
once, then the last value wins.
-/
@[drunfold, drcomponents] def writes (l : List Reg) : NatModule (List State × (Nat → List Val)) :=
  { inputs := .cons 0 ⟨State, fun q s q' => q' = (q.1 ++ [s], q.2)⟩ <|
      ports (fun k => ⟨Val, fun q v q' => q' = (q.1, Function.update q.2 (k - 1) (q.2 (k - 1) ++ [v]))⟩) 1 l.length
    outputs := [(0, ⟨State, fun q t q' => ∃ s vs, q.1 = s :: q'.1 ∧ vs.length = l.length ∧
      (∀ k < l.length, (q.2 k).head? = vs[k]?) ∧
      q'.2 = (fun k => if k < l.length then (q.2 k).tail else q.2 k) ∧ t = s.sets l vs⟩)].toAssocList
    init_state := fun q => q = ([], fun _ => []) }

end Token

/-! ### The meaning of a node -/

/-- The meaning of the nodes of the control-flow graph. -/
@[drunfold_defs] def Instruction.sem (ge : Genv) (i : Instruction) : Option (TModule1 String) :=
  if i.wellFormed then
    match i with
    | .Inop _ | .Iop .. | .Iload .. | .Istore .. | .Icall .. =>
      some ⟨_, (Token.node fun s t => i.Emits ge s (.goto 0 t)).stringify⟩
    | .Icond .. | .Ijumptable .. =>
      some ⟨_, (Token.switch i.successors.length fun s k t => i.Emits ge s (.goto k t)).stringify⟩
    | .Ireturn _ => some ⟨_, (Token.node fun s (r : Val × Mem) => i.Emits ge s (.ret r.1 r.2)).stringify⟩
  else none

/-- The meaning of the nodes of the dataflow graph. -/
@[drunfold_defs] def Component.sem : Component → Option (TModule1 String)
  | .merge t => some ⟨_, StringModule.merge t.denote 2⟩
  | .branch t => some ⟨_, StringModule.branch t.denote⟩
  | .fork t => some ⟨_, StringModule.fork2 t.denote⟩
  | .join a b => some ⟨_, StringModule.join a.denote b.denote⟩
  | .split a b => some ⟨_, StringModule.split a.denote b.denote⟩
  | .queue t => some ⟨_, StringModule.queue t.denote⟩
  | .sink t => some ⟨_, StringModule.sink t.denote 1⟩
  | .op o =>
    match o.arity with
    | 1 => some ⟨_, StringModule.unary_op fun v => o.unit [v]⟩
    | 2 => some ⟨_, StringModule.binary_op fun v w => o.unit [v, w]⟩
    | _ => none
  | .cond c =>
    match c.arity with
    | 1 => some ⟨_, StringModule.unary_op fun v => c.unit [v]⟩
    | 2 => some ⟨_, StringModule.binary_op fun v w => c.unit [v, w]⟩
    | _ => none
  | .pure a b f => (f.denote a).bind fun f => if f.1 = b then some ⟨_, StringModule.pure f.2⟩ else none
  | .tuple t =>
    match t with
    | .take n size => some ⟨_, StringModule.unary_op (Tup.take n size)⟩
    | .drop n size => some ⟨_, StringModule.unary_op (Tup.drop n size (size - n))⟩
    | .at n size => some ⟨_, StringModule.unary_op (Tup.get size · n)⟩
    | .set n size => some ⟨_, StringModule.binary_op (Tup.set n size)⟩
    | .append m n => some ⟨_, StringModule.binary_op (Tup.append m n)⟩
  | .mux t => some ⟨_, StringModule.mux t.denote⟩
  | .init => some ⟨_, StringModule.init Bool false⟩

@[drunfold_defs] def RW.sem : RW → Option (TModule1 String)
  | .reads l => some ⟨_, (Token.reads l).stringify⟩
  | .writes l => some ⟨_, (Token.writes l).stringify⟩
  | .readsN l => some ⟨_, StringModule.unary_op (Tup.regs l l.length)⟩
  | .writesN l => some ⟨_, StringModule.binary_op fun (s : State) x => s.sets l (Tup.toList l.length x)⟩

/-- The meaning of every node, given the global environment. -/
def sem (ge : Genv) : DFGandCFG → Option (TModule1 String)
  | .cfg i => i.sem ge
  | .dfg c => c.sem
  | .rw r => r.sem

/-! The sizes of tuples are often only equal by a theorem.  The following equations change the size in the types. -/

theorem sem_readsN {ge l n} (h : l.length = n) :
    sem ge (.rw (.readsN l)) = some ⟨_, StringModule.unary_op (Tup.regs l n)⟩ := by subst h; rfl

theorem sem_writesN {ge} {l : List Reg} {n} (h : l.length = n) :
    sem ge (.rw (.writesN l)) =
      some ⟨_, StringModule.binary_op fun (s : State) (x : (Ty.tup n).denote) => s.sets l (Tup.toList n x)⟩ := by
  subst h; rfl

theorem sem_drop {ge n size rest} (h : size - n = rest) :
    sem ge (.dfg (.tuple (.drop n size))) = some ⟨_, StringModule.unary_op (Tup.drop n size rest)⟩ := by subst h; rfl

theorem sem_assign {ge l} :
    sem ge (.dfg (.pure .state .state (.assign l))) = some ⟨_, StringModule.pure (State.assign l)⟩ := rfl

theorem sem_test {ge c args} :
    sem ge (.dfg (.pure .state .bool (.test c args))) =
      some ⟨_, StringModule.pure fun s : State => c.unit (args.map (·.eval s.regs))⟩ := rfl

theorem sem_observe {ge es n} (h : es.length = n) :
    sem ge (.dfg (.pure .state (.prod (.tup n) .mem) (.observe es))) =
      some ⟨_, StringModule.pure fun s : State => (Tup.exprs n es s.regs, s.finalMem)⟩ := by
  subst h; simp [sem, Component.sem, Fn.denote]

theorem sem_exprs {ge es m n} (h : es.length = m) :
    sem ge (.dfg (.pure (.tup n) (.tup m) (.exprs n es))) =
      some ⟨_, StringModule.pure fun x => Tup.exprs m es (Tup.get n x)⟩ := by
  subst h; simp [sem, Component.sem, Fn.denote]

theorem Instruction.wellFormed_of_isSome {ge} {i : Instruction} (h : (CFG.sem ge (.cfg i)).isSome) :
    i.wellFormed := by
  simp only [CFG.sem, Instruction.sem] at h; grind

end Graphiti.CFG
