/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.OrderFree.Semantics
public import Graphiti.Projects.AtomicActions.Primitives.Register
public import Graphiti.Projects.AtomicActions.Primitives.Fifo
public import Graphiti.Projects.AtomicActions.Examples.Swap

@[expose] public section

/-!
# Litmus cases for the order-free semantics

Each case of `notes/action-order.md` (§4) as a theorem about `Module.fire`.
The same module with two different matrices gives two different meanings: the
matrix, not a fixed order, decides.

| case | theorem |
|---|---|
| L2  `r <= r`, register (read < write) | `copy_register`: nothing changes |
| L2/L9 `r <= r`, bypass register (write < read) | `copy_bypass`: any value (a loop, `x = x`) |
| L4  two writes in one action | `twoWrites_void` |
| L8  rotate a FIFO, pipeline (deq < enq) | `rotate_pipeline` |
| L8  rotate a FIFO, bypass (enq < deq) | `rotate_bypass`: also fires on an empty queue |
| L1  register reads commute | `register_commutes` |
| L6  FIFO `enq`/`deq` do not commute | `fifo_not_commutes` |
| L3  swap, normal registers | `swap_register`: swaps, in every allowed order |
| L9  swap, bypass registers | `swap_bypass`: a loop, both end up equal and arbitrary |
| L10 counter `r <= r + 1` through a `pure` node | `counter` |
-/

namespace Graphiti

namespace AtomicActions

namespace Litmus

variable {T : Type}

/-! ## One register -/

/-- `r <= r` -/
def copy : Action String := [⟨port "r" "read", port "r" "write"⟩]

/-- L2. With a normal register (read before write), `r <= r` changes nothing. -/
theorem copy_register {init s s' : T} :
    (register T "r" init).fire CM.readsBeforeWrite copy s s' ↔ s' = s := by
  simp [copy, Module.fire_single, CM.readsBeforeWrite]
  grind

/-- L2/L9. With a bypass register (write before read), `r <= r` is the loop
`x = x`: any value can be stored. -/
theorem copy_bypass {init s s' : T} :
    (register T "r" init).fire CM.writesBeforeReads copy s s' := by
  simp [copy, Module.fire_single, CM.writesBeforeReads]

/-- `r <= r; r <= r` -/
def twoWrites : Action String :=
  [⟨port "r" "read", port "r" "write"⟩, ⟨port "r" "read", port "r" "write"⟩]

/-- L4. Two writes to one register conflict: the action never fires. -/
theorem twoWrites_void {init s s' : T} :
    ¬ (register T "r" init).fire CM.readsBeforeWrite twoWrites s s' := by
  refine Module.fire_void fun vs hl => ?_
  match vs, hl with
  | [_, _], _ => simp [CM.Orderable, twoWrites, Action.events, CM.readsBeforeWrite, Ev.ref]

/-! ## One FIFO -/

/-- `q.enq(q.deq)` -/
def rotate : Action String := [⟨port "q" "deq", port "q" "enq"⟩]

/-- L8. Pipeline FIFO (deq before enq): a rotate, which needs a non-empty queue. -/
theorem rotate_pipeline {q q' : List T} :
    (fifo T "q").fire CM.readsBeforeWrite rotate q q' ↔ ∃ x r, q = x :: r ∧ q' = r ++ [x] := by
  simp [rotate, Module.fire_single, CM.readsBeforeWrite]
  grind

/-- L8. Bypass FIFO (enq before deq): a rotate as well, but it also fires on an
empty queue, where the value on the wire is arbitrary and nothing observes it
(there must be some value, hence `Inhabited T`). -/
theorem rotate_bypass [Inhabited T] {q q' : List T} :
    (fifo T "q").fire CM.writesBeforeReads rotate q q' ↔
      (q = [] ∧ q' = []) ∨ ∃ x r, q = x :: r ∧ q' = r ++ [x] := by
  simp [rotate, Module.fire_single, CM.writesBeforeReads]
  cases q with
  | nil =>
    constructor
    · grind
    · rintro (⟨-, rfl⟩ | ⟨_, _, h, -⟩)
      · refine ⟨⟨T, default⟩, ?_⟩
        simp
      · simp at h
  | cons => simp; grind

/-! ## Commutation (optional property) -/

/-- L1. Under the register matrix, the only conflict-free pairs are two reads,
and they commute. -/
theorem register_commutes {init : T} :
    (register T "r" init).Commutes CM.readsBeforeWrite := by
  intro e f h₁ h₂
  cases e <;> cases f <;> simp_all [CM.readsBeforeWrite, Ev.ref]
  funext s s'
  simp
  grind

/-- L6. If `enq` and `deq` were declared conflict-free, they would not commute:
on an empty queue only `enq; deq` succeeds. -/
theorem fifo_not_commutes (x : T) : ¬ (fifo T "q").Commutes CM.top := by
  intro h
  have := congrFun (congrFun (h (.inp (port "q" "enq") ⟨T, x⟩) (.out (port "q" "deq") ⟨T, x⟩)
    trivial trivial) []) []
  simp at this

/-! ## Two registers: swap -/

section Swap

variable {a b : T}

/-- L3. Normal registers: in every order the matrix allows, the action swaps. -/
theorem swap_register {x y x' y' : T} :
    (Swap.regs T a b).fire (Swap.regsCM T a) Swap.swapRule (x, y) (x', y') ↔ x' = y ∧ y' = x := by
  constructor
  · intro h
    obtain ⟨vs, hl, o₁, o₂, hp₁, ha₁, h₁, hp₂, ha₂, h₂⟩ := Module.fire_product_sides h
    match vs, hl with
    | [v₁, v₂], _ =>
      simp [Swap.swapRule, Action.events, Ev.ref, List.perm_pair_iff] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        simp_all [CM.Admissible, Swap.regsCM, CM.sum, CM.readsBeforeWrite, Ev.ref] <;> grind
  · rintro ⟨rfl, rfl⟩
    refine ⟨[⟨T, y'⟩, ⟨T, x'⟩], rfl, _, List.Perm.refl _, ?_, ?_⟩
    · simp [CM.Admissible, Swap.swapRule, Action.events, Swap.regsCM, CM.sum, CM.readsBeforeWrite,
        Ev.ref]
    · simp [Swap.regs, Module.evStep_product, Swap.swapRule, Action.events, Ev.ref, and_assoc]

variable (T a) in
/-- The same two registers, used as bypass registers (write before read). -/
def bypassCM : CM String := CM.sum (register T "r1" a).owns CM.writesBeforeReads CM.writesBeforeReads

/-- L9. Bypass registers: the swap is a combinational loop.  Each register reads
what the other just wrote, so both end up holding the same, arbitrary, value. -/
theorem swap_bypass {x y x' y' : T} :
    (Swap.regs T a b).fire (bypassCM T a) Swap.swapRule (x, y) (x', y') ↔ x' = y' := by
  constructor
  · intro h
    obtain ⟨vs, hl, o₁, o₂, hp₁, ha₁, h₁, hp₂, ha₂, h₂⟩ := Module.fire_product_sides h
    match vs, hl with
    | [v₁, v₂], _ =>
      simp [Swap.swapRule, Action.events, Ev.ref, List.perm_pair_iff] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        simp_all [CM.Admissible, bypassCM, CM.sum, CM.writesBeforeReads, Ev.ref] <;> grind
  · rintro rfl
    refine ⟨[⟨T, x'⟩, ⟨T, x'⟩], rfl, _, List.perm_append_comm, ?_, ?_⟩
    · simp [CM.Admissible, Swap.swapRule, Action.events, bypassCM, CM.sum, CM.writesBeforeReads,
        Ev.ref]
    · simp [Swap.regs, Module.evStep_product, Swap.swapRule, Action.events, Ev.ref, and_assoc]

end Swap

/-! ## A counter through a `pure` node -/

section Counter

variable (T) in
/-- A `pure f` node, as in Graphiti's dataflow library: a queue that applies `f`
on the way in. -/
def pureNode (f : T → T) (n : String) : Module String (List T) :=
  prim1 T (port n "in") (port n "out") (fun q x q' => q' = q ++ [f x]) (fun q y q' => q = y :: q')
    (· = [])

variable {f : T → T} {n : String}

@[simp] theorem pureNode_in {p v q q'} :
    (pureNode T f n).evStep (.inp p v) q q' ↔ p = port n "in" ∧ ∃ x : T, v = ⟨T, x⟩ ∧ q' = q ++ [f x] := by
  simp [pureNode, prim1_inp]

@[simp] theorem pureNode_out {p v q q'} :
    (pureNode T f n).evStep (.out p v) q q' ↔ p = port n "out" ∧ ∃ y : T, v = ⟨T, y⟩ ∧ q = y :: q' := by
  simp [pureNode, prim1_out]

variable {init : T}

variable (T f init) in
/-- A register next to a `pure f` node. -/
def counterBody : Module String (T × List T) := (register T "r" init).product (pureNode T f "p")

/-- `r <= f r`, through the node: `r.read → p.in`, `p.out → r.write`. -/
def step : Action String := [⟨port "r" "read", port "p" "in"⟩, ⟨port "p" "out", port "r" "write"⟩]

variable (T init) in
/-- Register: read before write.  Node: in before out. -/
def counterCM : CM String := CM.sum (register T "r" init).owns CM.readsBeforeWrite CM.writesBeforeReads

/-- L10. From an empty node, the action applies `f` to the register and drains
the node: `r <= f r`, with the computation as a separate node. -/
theorem counter {x x' : T} {q' : List T} :
    (counterBody T f init).fire (counterCM T init) step (x, []) (x', q') ↔ x' = f x ∧ q' = [] := by
  constructor
  · intro h
    obtain ⟨vs, hl, o₁, o₂, hp₁, ha₁, h₁, hp₂, ha₂, h₂⟩ := Module.fire_product_sides h
    match vs, hl with
    | [v₁, v₂], _ =>
      simp [step, Action.events, Ev.ref, List.perm_pair_iff] at hp₁ hp₂
      rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl <;>
        simp_all [CM.Admissible, counterCM, CM.sum, CM.readsBeforeWrite, CM.writesBeforeReads,
          Ev.ref] <;> grind
  · rintro ⟨rfl, rfl⟩
    refine ⟨[⟨T, x⟩, ⟨T, f x⟩], rfl, _, List.Perm.cons _ (List.Perm.swap _ _ _), ?_, ?_⟩
    · simp [CM.Admissible, step, Action.events, counterCM, CM.sum, CM.readsBeforeWrite,
        CM.writesBeforeReads, Ev.ref]
    · simp [counterBody, Module.evStep_product, step, Action.events, Ev.ref]

end Counter

#print axioms copy_register
#print axioms copy_bypass
#print axioms twoWrites_void
#print axioms rotate_pipeline
#print axioms rotate_bypass
#print axioms register_commutes
#print axioms fifo_not_commutes
#print axioms swap_register
#print axioms swap_bypass
#print axioms counter

end Litmus

end AtomicActions

end Graphiti
