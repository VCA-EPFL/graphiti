/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Check
public import Graphiti.Projects.AtomicActions.Examples.Litmus
public import Graphiti.Projects.AtomicActions.Examples.Pipeline

@[expose] public section

/-!
# Litmus cases for design ports and methods

The cases of `notes/methods.md` §3.

- **M3, counter.**  `get` (the register's `read`) and `inc` (a `Unit` port
  firing `r <= f r`).  The derived matrix is Bluespec's: `get` before `inc`,
  `inc` conflicts with itself (`counter_matrix`), and it follows from the
  register's matrix alone.
- **M6, argument and result.**  `exch(x)` returns the old value and stores
  `x`: two ports, `exch_out` and `exch_in`, both opening on the register.
  - The order between them is derived (`exch_order`).
  - A caller firing both in one batch gets the old value and stores `x`
    (`exch_call`).
  - Commutation lifts from the register (`exch_commutes`).
  - Substitution: `exch` on a register that counts its writes refines `exch`,
    relative to the derived matrix (`exch_subst`).
- **Methods.**  `exch_out` and `exch_in` form one method.  A rule of an outer
  design that calls only `exch_in` is void (`split_void`).  A rule that calls
  both swaps the register with another one, through the method
  (`swap_via_exch`).
- **A spec with internal rules.**  `rot` is a `Unit` port that takes the oldest
  value of a queue and puts it back at the end: `deq` wired to `enq`, in the
  order the queue's matrix allows (`rot_queue`).  Built on the two-FIFO
  pipeline, `rot` may need the pipeline's `move` before it can fire
  (`rot_pipe_blocked`): an internal step of the spec *before* an input port.
  Substitution is one line (`rot_subst`).
- **Why the base is weak.**  Substitution for design ports fails for
  Graphiti's `⊑`: `armed_refines` holds for the body, and
  `armed_design_not_refines` refutes it for a design around it.  It holds for
  `⊑[cm]` (`armed_design_refines_cm`).
- **The order check.**  Three calls whose pairs are all orderable, in a cycle:
  the pairwise lint accepts the action (`cycle_orderable`), but it is void
  (`cycle_void`).  `CM.HasOrder` rejects it.
-/

namespace Graphiti

namespace AtomicActions

namespace MethodCases

open Module

variable {T : Type}

/-! ## M3: counter -/

section Counter

variable {f : T → T} {init : T}

/-- `inc`: a `Unit` port firing the counter's step. -/
def counterIns : Ports String := [(port "x" "inc", ⟨Litmus.step, none⟩)]

/-- `get`: the register's `read`, renamed. -/
def counterOuts : Ports String := [(port "x" "get", ⟨[], some (port "r" "read")⟩)]

variable (T f init) in
def counter : Module String (T × List T) :=
  (Litmus.counterBody T f init).withPorts (Litmus.counterCM T init) Methods.single [] counterIns
    counterOuts

variable (T init) in
def counterDCM : CM String := CM.derived (Litmus.counterCM T init) counterIns counterOuts

/-- The derived matrix: `get` before `inc`, `inc C inc`, `get CF get`. -/
theorem counter_matrix :
    counterDCM T init (.out (port "x" "get")) (.inp (port "x" "inc")) ∧
      ¬ counterDCM T init (.inp (port "x" "inc")) (.out (port "x" "get")) ∧
      ¬ counterDCM T init (.inp (port "x" "inc")) (.inp (port "x" "inc")) ∧
      counterDCM T init (.out (port "x" "get")) (.out (port "x" "get")) := by
  simp [counterDCM, CM.derived, portCalls, counterIns, counterOuts, DPort.calls, Action.ports,
    Litmus.step, Litmus.counterCM]

/-- `inc` applies `f`. -/
theorem counter_inc {x x' : T} {q' : List T} :
    (counter T f init).evStep (.inp (port "x" "inc") ⟨Unit, ()⟩) (x, []) (x', q') ↔
      x' = f x ∧ q' = [] := by
  rw [counter, evStep_withPorts_unit (a := Litmus.step) (by simp [counterIns])]
  simp [Litmus.counter]

end Counter

/-! ## M6: argument and result in one call -/

section Exch

variable {init : T}

def exchIns : Ports String := [(port "x" "exch_in", ⟨[], some (port "r" "write")⟩)]

def exchOuts : Ports String := [(port "x" "exch_out", ⟨[], some (port "r" "read")⟩)]

variable (T init) in
/-- `exch(x)`: return the register's value and store `x`. -/
def exch : Module String T :=
  (register T "r" init).withPorts CM.readsBeforeWrite Methods.single [] exchIns exchOuts

/-- The derived matrix of `exch`. -/
def exchCM : CM String := CM.derived CM.readsBeforeWrite exchIns exchOuts

@[simp] theorem exch_inp {p v s s'} :
    (exch T init).evStep (.inp p v) s s' ↔ p = port "x" "exch_in" ∧ v = ⟨T, s'⟩ := by
  by_cases hp : p = port "x" "exch_in"
  · subst hp
    rw [exch, evStep_withPorts_leftover_inp (ins := exchIns) (q := port "r" "write") (by simp [exchIns])]
    simp
  · have h : exchIns.lookup p = none := by simp [exchIns, lookup_cons_ite, hp]
    simp [exch, evStep_withPorts_inp_none h, hp]

@[simp] theorem exch_out {p v s s'} :
    (exch T init).evStep (.out p v) s s' ↔ p = port "x" "exch_out" ∧ v = ⟨T, s⟩ ∧ s' = s := by
  by_cases hp : p = port "x" "exch_out"
  · subst hp
    rw [exch, evStep_withPorts_leftover_out (outs := exchOuts) (q := port "r" "read") (by simp [exchOuts])]
    simp
  · have h : exchOuts.lookup p = none := by simp [exchOuts, lookup_cons_ite, hp]
    simp [exch, evStep_withPorts_out_none h, hp]

@[simp] theorem exch_owns_inp {p} : (exch T init).owns (.inp p) = decide (p = port "x" "exch_in") := by
  simp [exch, exchIns, lookup_cons_ite, apply_ite]

@[simp] theorem exch_owns_out {p} : (exch T init).owns (.out p) = decide (p = port "x" "exch_out") := by
  simp [exch, exchOuts, lookup_cons_ite, apply_ite]

/-- The order inside the method is derived from the register's: `exch_out`
before `exch_in`, not the reverse. -/
theorem exch_order :
    exchCM (.out (port "x" "exch_out")) (.inp (port "x" "exch_in")) ∧
      ¬ exchCM (.inp (port "x" "exch_in")) (.out (port "x" "exch_out")) := by
  simp [exchCM, CM.derived, portCalls, exchIns, exchOuts, DPort.calls, Action.ports,
    CM.readsBeforeWrite]

/-- **M6.**  A caller firing both ports in the derived order gets the old value
and stores `x`. -/
theorem exch_call {x y r r' : T} :
    (exch T init).evFires [.out (port "x" "exch_out") ⟨T, y⟩, .inp (port "x" "exch_in") ⟨T, x⟩] r r' ↔
      y = r ∧ r' = x := by
  simp
  grind

/-- Commutation lifts from the register to `exch`. -/
theorem exch_commutes : (exch T init).Commutes exchCM :=
  Commutes.withPorts Litmus.register_commutes

/-- Substitution: `exch` built on a register that counts its writes refines
`exch`, relative to the derived matrix. -/
theorem exch_subst :
    (Swap.countedRegister T "r" init).withPorts CM.readsBeforeWrite Methods.single [] exchIns exchOuts
      ⊑[exchCM] exch T init :=
  refines_cm_withPorts Swap.countedRegister_refines

/-- `exch_out` and `exch_in` form one method. -/
def exchMethods : Methods String := fun p =>
  if p = .out (port "x" "exch_out") ∨ p = .inp (port "x" "exch_in") then
    [.out (port "x" "exch_out"), .inp (port "x" "exch_in")]
  else [p]

variable {c₀ : T}

/-- The outer body: `exch` and a register `c`. -/
abbrev outer (T : Type) (init c₀ : T) : Module String (T × T) :=
  (exch T init).product (register T "c" c₀)

/-- The outer matrix: `exch`'s derived matrix, and `c`'s. -/
def outerCM (T : Type) (init : T) : CM String :=
  CM.sum (exch T init).owns exchCM CM.readsBeforeWrite

/-- A rule that calls only `exch_in` splits the method: void. -/
theorem split_void {s s'} :
    ¬ (outer T init c₀).fireM (outerCM T init) exchMethods
      [⟨port "c" "read", port "x" "exch_in"⟩] s s' :=
  fireM_void (by simp [Methods.Complete, exchMethods, Action.ports])

/-- A rule that calls the whole method swaps `r` and `c`, atomically. -/
theorem swap_via_exch {r c r' c' : T} :
    (outer T init c₀).fireM (outerCM T init) exchMethods
      [⟨port "x" "exch_out", port "c" "write"⟩, ⟨port "c" "read", port "x" "exch_in"⟩]
      (r, c) (r', c') ↔ r' = c ∧ c' = r := by
  simp [fireM, Methods.Complete, exchMethods, Action.ports, fire, Action.events, exists_vals_succ,
    outerCM, Ev.ref]
  simp [fireEv, List.perm_pair_iff, Ev.ref, exchCM, CM.derived, portCalls, exchIns, exchOuts,
    List.lookup, DPort.calls, Action.ports, CM.readsBeforeWrite]
  grind

end Exch

/-! ## A spec with internal rules: rotating a queue -/

section Rotate

open Pipeline

/-- `rot`: a `Unit` port wiring the queue's `deq` to its `enq`; `enq` stays. -/
def rotIns : Ports String :=
  [(port "q" "rot", ⟨[⟨port "f2" "deq", port "f1" "enq"⟩], none⟩),
    (port "q" "enq", ⟨[], some (port "f1" "enq")⟩)]

/-- `deq` stays. -/
def rotOuts : Ports String := [(port "q" "deq", ⟨[], some (port "f2" "deq")⟩)]

/-- The rotating queue, on any body with the queue's ports. -/
def rotQ {S : Type} (m : Module String S) : Module String S :=
  m.withPorts CM.outputsFirst Methods.single [] rotIns rotOuts

/-- On one queue, `rot` moves the oldest value to the end. -/
theorem rot_queue {q q' : List T} :
    (rotQ (bigQueue T)).evStep (.inp (port "q" "rot") ⟨Unit, ()⟩) q q' ↔
      ∃ x r, q = x :: r ∧ q' = r ++ [x] := by
  rw [rotQ, evStep_withPorts_unit (a := [⟨port "f2" "deq", port "f1" "enq"⟩]) (by simp [rotIns])]
  simp [fire, Action.events, exists_vals_succ]
  simp [fireEv, List.perm_pair_iff, Ev.ref, CM.outputsFirst]
  grind

/-- On the pipeline, `rot` cannot fire while the second FIFO is empty: the
spec needs its internal `move` first. -/
theorem rot_pipe_blocked {x : T} {s'} :
    ¬ (rotQ (pipe T)).evStep (.inp (port "q" "rot") ⟨Unit, ()⟩) ([x], []) s' := by
  rw [rotQ, evStep_withPorts_unit (a := [⟨port "f2" "deq", port "f1" "enq"⟩]) (by simp [rotIns])]
  simp [fire, Action.events, exists_vals_succ]
  simp [fireEv, List.perm_pair_iff, Ev.ref, CM.outputsFirst, pipe_deq]

/-- **Substitution with a spec that has internal rules.**  The queue
implements the pipeline relative to `CM.outputsFirst`, so the rotating queue
implements the rotating pipeline relative to the derived matrix. -/
theorem rot_subst :
    rotQ (bigQueue T) ⊑[CM.derived CM.outputsFirst rotIns rotOuts] rotQ (pipe T) :=
  refines_cm_withPorts queue_refines_pipe

end Rotate

/-! ## Why the base is weak: substitution fails for `⊑` -/

section Armed

/-- `go` fires at once; `take` accepts anything. -/
def armedImpl : Module String Unit :=
  (prim1 Unit (port "l" "take") (port "l" "go") (fun _ _ _ => True) (fun _ _ _ => True)
    (fun _ => True)).addRules []

/-- `go` fires once armed; an internal rule arms it. -/
def armedSpec : Module String Bool :=
  (prim1 Unit (port "l" "take") (port "l" "go") (fun b _ b' => b' = b)
    (fun b _ b' => b = true ∧ b' = true) (· = false)).addRules [fun b b' => b = false ∧ b' = true]

instance : MatchInterface armedImpl armedSpec := by
  unfold armedImpl armedSpec
  infer_instance

/-- The body refines its spec, for Graphiti's `⊑`: the spec arms before the
output. -/
theorem armed_refines : armedImpl ⊑ armedSpec := by
  refine ⟨inferInstance, fun _ _ => True, refines_φ_of_evStep ?_ ?_ ?_, fun _ _ => ⟨false, rfl, trivial⟩⟩
  · intro p v i s i' _ he
    refine ⟨s, s, ?_, .done _, trivial⟩
    simp_all [armedImpl, armedSpec, prim1_inp]
  · intro p v i s i' _ he
    refine ⟨true, true, ?_, by simp_all [armedImpl, armedSpec, prim1_out], trivial⟩
    cases s
    · exact .step _ true _ (fun b b' => b = false ∧ b' = true) (by simp [armedSpec, addRules])
        ⟨rfl, rfl⟩ (.done _)
    · exact .done _
  · simp [armedImpl, addRules]

/-- `p`: a `Unit` input port that wires `go` to `take`. -/
def armedIns : Ports String := [(port "x" "p", ⟨[⟨port "l" "go", port "l" "take"⟩], none⟩)]

def armedDesign {S : Type} (m : Module String S) : Module String S :=
  m.withPorts CM.edge Methods.single [] armedIns []

/-- The same design around both does not: `p` is an input, so `⊑` wants the
spec to fire it first, and the spec is not armed yet. -/
theorem armed_design_not_refines : ¬ armedDesign armedImpl ⊑ armedDesign armedSpec := by
  rintro ⟨mm, φ, h, hinit⟩
  obtain ⟨s, hs, hφ⟩ := hinit () trivial
  obtain rfl : s = false := hs
  have he : (armedDesign armedImpl).evStep (.inp (port "x" "p") ⟨Unit, ()⟩) () () := by
    rw [armedDesign, evStep_withPorts_unit (a := [⟨port "l" "go", port "l" "take"⟩])
      (by simp [armedIns])]
    simp [fire_single, armedImpl, prim1_inp, prim1_out, CM.edge]
    exact ⟨⟨Unit, ()⟩, (), rfl⟩
  obtain ⟨a, m, hsa, -, -⟩ := sim_inp h hφ he
  rw [armedDesign, evStep_withPorts_unit (a := [⟨port "l" "go", port "l" "take"⟩])
    (by simp [armedIns])] at hsa
  simp [fire_single, armedSpec, prim1_inp, prim1_out, CM.edge] at hsa

/-- For `⊑[cm]` it holds, from the same fact about the body. -/
theorem armed_design_refines_cm :
    armedDesign armedImpl ⊑[CM.derived CM.edge armedIns []] armedDesign armedSpec :=
  refines_cm_withPorts (refines_cm_edge armed_refines)

end Armed

/-! ## Pairwise is not enough: a cycle -/

section Cycle

/-- `a` before `b` before `c` before `a`, and nothing else. -/
def cycleCM : CM String := fun x y =>
  (x = .out (port "l" "a") ∧ y = .inp (port "l" "b")) ∨
  (x = .inp (port "l" "b") ∧ y = .out (port "l" "c")) ∨
  (x = .out (port "l" "c") ∧ y = .out (port "l" "a")) ∨
  y = .inp (port "l" "d")

instance : DecidableRel cycleCM := fun _ _ => by
  unfold cycleCM
  infer_instance

/-- Wires `a → b` and `c → d`; `d` comes last. -/
def cycle : Action String :=
  [⟨port "l" "a", port "l" "b"⟩, ⟨port "l" "c", port "l" "d"⟩]

/-- Every pair of calls can be ordered. -/
theorem cycle_orderable : cycle.Orderable cycleCM := by
  simp [Action.Orderable, cycle, Action.ports, cycleCM]

/-- The four calls together cannot. -/
theorem cycle_not_schedulable : ¬ cycle.Schedulable cycleCM := by
  unfold Action.Schedulable
  decide

theorem cycle_void {S : Type} {m : Module String S} {s s'} : ¬ m.fire cycleCM cycle s s' :=
  fire_void_of_not_schedulable cycle_not_schedulable

end Cycle

/-! ## Loops: where directed and undirected wires differ -/

/-- `r <= r` on a register that reads first is loop-free. -/
theorem copy_loopFree : Litmus.copy.LoopFree CM.readsBeforeWrite := by check_order

/-- There the two readings of a wire agree. -/
theorem copy_directed_eq {init : T} :
    (register T "r" init).fire (CM.readsBeforeWrite.directed Litmus.copy) Litmus.copy =
      (register T "r" init).fire CM.readsBeforeWrite Litmus.copy :=
  fire_directed_eq Litmus.register_commutes copy_loopFree

/-- On a register that writes first it is a loop.  Undirected wires let it
store any value (`Litmus.copy_bypass`); a `Design` refuses the rule. -/
theorem copy_loop : ¬ Litmus.copy.LoopFree CM.writesBeforeReads := by
  unfold Action.LoopFree Action.Schedulable
  decide

end MethodCases

end AtomicActions

end Graphiti

#print axioms Graphiti.AtomicActions.MethodCases.counter_matrix
#print axioms Graphiti.AtomicActions.MethodCases.counter_inc
#print axioms Graphiti.AtomicActions.MethodCases.exch_order
#print axioms Graphiti.AtomicActions.MethodCases.exch_call
#print axioms Graphiti.AtomicActions.MethodCases.exch_commutes
#print axioms Graphiti.AtomicActions.MethodCases.exch_subst
#print axioms Graphiti.AtomicActions.MethodCases.split_void
#print axioms Graphiti.AtomicActions.MethodCases.swap_via_exch
#print axioms Graphiti.AtomicActions.MethodCases.rot_queue
#print axioms Graphiti.AtomicActions.MethodCases.rot_pipe_blocked
#print axioms Graphiti.AtomicActions.MethodCases.rot_subst
#print axioms Graphiti.AtomicActions.MethodCases.armed_refines
#print axioms Graphiti.AtomicActions.MethodCases.armed_design_not_refines
#print axioms Graphiti.AtomicActions.MethodCases.armed_design_refines_cm
#print axioms Graphiti.AtomicActions.MethodCases.cycle_orderable
#print axioms Graphiti.AtomicActions.MethodCases.cycle_void
#print axioms Graphiti.AtomicActions.MethodCases.copy_directed_eq
#print axioms Graphiti.AtomicActions.MethodCases.copy_loop
