/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Op
public import Graphiti.Projects.CFG.Semantics.Memory

/-!
# RTL semantics

The small-step semantics of a control-flow graph, following `backend/RTL.v` of CompCert.  `Step` describes a single
instruction and names a successor by its position, so that the same relation gives the meaning of a node in a graph,
where the successor is an output port.  `Function.Step` adds the program counter.

A call is a single step, whose effect is given by the environment.  `Program.call` ties the knot.
-/

@[expose] public section

namespace Graphiti.CFG

/-- The state of a function, without the program counter.  This is the token of the control-flow graph. -/
structure State where
  /-- The stack pointer. -/
  sp : Val
  regs : Reg → Val
  mem : Mem
deriving Inhabited

namespace State

def set (s : State) (r : Reg) (v : Val) : State := { s with regs := Function.update s.regs r v }

@[simp, grind =] theorem regs_set (s : State) (r r' : Reg) (v : Val) :
    (s.set r v).regs r' = if r' = r then v else s.regs r' := by
  simp [set, Function.update_apply]

/-- Write the values `vs` to the registers `l` from left to right. -/
def sets (s : State) (l : List Reg) (vs : List Val) : State := (l.zip vs).foldl (fun s p => s.set p.1 p.2) s

@[simp, grind =] theorem sets_nil (s : State) (vs : List Val) : s.sets [] vs = s := rfl

@[simp, grind =] theorem sets_cons (s : State) (r : Reg) (l : List Reg) (v : Val) (vs : List Val) :
    s.sets (r :: l) (v :: vs) = (s.set r v).sets l vs := rfl

/-- `t` refines the undefined values of `s`. -/
structure Lessdef (s t : State) : Prop where
  sp : s.sp = t.sp
  regs : ∀ r, (s.regs r).Lessdef (t.regs r)
  mem : s.mem = t.mem

@[simp, grind .] theorem Lessdef.refl (s : State) : s.Lessdef s := ⟨rfl, by simp, rfl⟩

@[grind .] theorem Lessdef.set {s : State} {r : Reg} {v w : Val} (h : v.Lessdef w) : (s.set r v).Lessdef (s.set r w) :=
  ⟨rfl, by grind, rfl⟩

end State

structure Genv extends Symbols where
  /-- The result and the memory after a call. -/
  call : Val ⊕ String → List Val → Mem → Val → Mem → Prop

/-- What an instruction does with a state. -/
inductive Outcome where
/-- Continue at the `k`-th successor. -/
| goto (k : Nat) (s : State)
/-- Return from the function. -/
| ret (v : Val) (m : Mem)

inductive Outcome.Lessdef : Outcome → Outcome → Prop where
| goto {k s t} : s.Lessdef t → Lessdef (.goto k s) (.goto k t)
| ret {v w m} : v.Lessdef w → Lessdef (.ret v m) (.ret w m)

namespace Instruction

/-- One step of `RTL.step`. -/
inductive Step (ge : Genv) : Instruction → State → Outcome → Prop where
| nop {n s} : Step ge (.Inop n) s (.goto 0 s)
| op {o args dst n s v} :
  evalOperation ge.toSymbols s.sp s.mem.valid o (args.map s.regs) = some v →
  Step ge (.Iop o args dst n) s (.goto 0 (s.set dst v))
| load {chunk addr args dst n s a v} :
  evalAddressing ge.toSymbols s.sp addr (args.map s.regs) = some a →
  s.mem.loadv chunk a = some v →
  Step ge (.Iload chunk addr args dst n) s (.goto 0 (s.set dst v))
| store {chunk addr args src n s a m} :
  evalAddressing ge.toSymbols s.sp addr (args.map s.regs) = some a →
  s.mem.storev chunk a (s.regs src) = some m →
  Step ge (.Istore chunk addr args src n) s (.goto 0 { s with mem := m })
| call {dst f args n s v m} :
  ge.call (f.map s.regs id) (args.map s.regs) s.mem v m →
  Step ge (.Icall dst f args n) s (.goto 0 ({ s with mem := m }.set dst v))
| cond {c args n₁ n₂ s b} :
  evalCondition s.mem.valid c (args.map s.regs) = some b →
  Step ge (.Icond c args n₁ n₂) s (.goto (if b then 0 else 1) s)
| jumptable {r tbl s i} :
  s.regs r = .int i → i.toNat < tbl.length →
  Step ge (.Ijumptable r tbl) s (.goto i.toNat s)
| ret {r s b} :
  s.sp = .ptr b 0 →
  Step ge (.Ireturn r) s (.ret (r.elim .undef s.regs) (s.mem.free b))

/--
What a node may do with a token: it refines the undefined values of a result of `Step`.  If the instruction is stuck,
then the program has undefined behaviour and any token may follow.
-/
def Emits (ge : Genv) (i : Instruction) (s : State) (o : Outcome) : Prop :=
  (∃ o', Step ge i s o' ∧ o'.Lessdef o) ∨ ∀ o', ¬ Step ge i s o'

theorem Step.emits {ge i s o} (h : Step ge i s o) : Emits ge i s o := by
  refine .inl ⟨o, h, ?_⟩
  cases o <;> constructor <;> simp

/-- A functional unit computes a result that the instruction may have. -/
theorem Emits.op {ge o args d n s} (h : args ≠ []) :
    Emits ge (.Iop o args d n) s (.goto 0 (s.set d (o.unit (args.map s.regs)))) := by
  cases he : evalOperation ge.toSymbols s.sp s.mem.valid o (args.map s.regs) with
  | none => exact .inr fun o' h' => by cases h'; simp_all
  | some v => exact .inl ⟨_, .op he, .goto (State.Lessdef.set (Operation.unit_eq he (by simpa)))⟩

theorem Emits.cond {ge c args n₁ n₂ s} :
    Emits ge (.Icond c args n₁ n₂) s (.goto (if c.unit (args.map s.regs) then 0 else 1) s) := by
  cases he : evalCondition s.mem.valid c (args.map s.regs) with
  | none => exact .inr fun o' h' => by cases h'; simp_all
  | some b => rw [Condition.unit_eq he]; exact Step.emits (.cond he)

end Instruction

/-- A step from one program counter to another, or a return. -/
inductive Function.Step (ge : Genv) (f : Function) : Node × State → (Node × State) ⊕ (Val × Mem) → Prop where
| goto {pc s i k t pc'} :
  f.instr pc = some i → i.Step ge s (.goto k t) → i.successors[k]? = some pc' →
  Function.Step ge f (pc, s) (.inl (pc', t))
| ret {pc s i v m} :
  f.instr pc = some i → i.Step ge s (.ret v m) →
  Function.Step ge f (pc, s) (.inr (v, m))

/-- A run of the body of a function from a program counter to a return. -/
inductive Function.Exec (ge : Genv) (f : Function) : Node × State → Val × Mem → Prop where
| ret {s r} : f.Step ge s (.inr r) → Function.Exec ge f s r
| step {s t r} : f.Step ge s (.inl t) → Function.Exec ge f t r → Function.Exec ge f s r

/-- `init_regs` -/
def initRegs : List Val → List Reg → Reg → Val
  | v :: vs, r :: rs => Function.update (initRegs vs rs) r v
  | _, _ => fun _ => .undef

/-- The state at the entry of `f`, after its stack frame has been allocated. -/
def Function.init (f : Function) (args : List Val) (m : Mem) : State :=
  { sp := .ptr (m.alloc 0 f.stacksize).2 0, regs := initRegs args f.params, mem := (m.alloc 0 f.stacksize).1 }

/-- A call of a function of `p`, whose nested calls are at most `n` deep. -/
def Program.callN (p : Program) (ge : Symbols) (names : Block → Option String) :
    Nat → Val ⊕ String → List Val → Mem → Val → Mem → Prop
  | 0, _, _, _, _, _ => False
  | n + 1, f, args, m, v, m' => ∃ name fn,
    (match f with | .inr name => some name | .inl (.ptr b 0) => names b | _ => none) = some name ∧
    Std.TreeMap.get? p name = some fn ∧
    fn.Exec ⟨ge, p.callN ge names n⟩ (fn.entrypoint, fn.init args m) (v, m')

/-- The environment in which the functions of `p` run. -/
def Program.genv (p : Program) (ge : Symbols) (names : Block → Option String) : Genv :=
  ⟨ge, fun f args m v m' => ∃ n, p.callN ge names n f args m v m'⟩

end Graphiti.CFG
