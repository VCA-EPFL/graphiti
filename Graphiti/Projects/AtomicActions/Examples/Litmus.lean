/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Nodes
public import Graphiti.Projects.AtomicActions.Theory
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
| L11 fan-out: one `deq`, two consumers, through `fork2` | `fanOut_fire`: one `deq`, both get the head |
| L12 `dup`: one value into `enq` twice, `enq`/`enq` conflict | `dup_void` |
| L12 `dup`, `enq`/`enq` conflict-free | `dup_top`: enqueues the value twice |
| L13 broadcast: `r` read three times | `broadcast_fire`, computed in one order (`Commutes`) |
| L14 two `deq`s, no fork, `deq`/`deq` CF | `twoDeqs_fire`: nondeterministic, no `Commutes` |
| L2/L9 with directed wires (D) | `copy_register_directed`, `copy_bypass_directed`: the loop is void |
| weak base: the spec prepares before an input | `lazy_refines` (every matrix), `lazy_not_refines` (not `⊑`) |

The cases with `pure` and `fork2` nodes are proved through the nodes'
datasheets (`Nodes.lean`) and the separation theorem `Module.fireEv_product`:
the node disappears into a constraint on values, and the proofs are `simp` plus
`grind`.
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
    (Swap.regs T a b).fire (Swap.regsCM T a) Swap.swapRule (x, y) (x', y') ↔ x' = y ∧ y' = x :=
  Swap.swap_rule

variable (T a) in
/-- The same two registers, used as bypass registers (write before read). -/
def bypassCM : CM String :=
  CM.sum (register T "r1" a).owns CM.writesBeforeReads CM.writesBeforeReads

/-- L9. Bypass registers: the swap is a combinational loop.  Each register reads
what the other just wrote, so both end up holding the same, arbitrary, value. -/
theorem swap_bypass {x y x' y' : T} :
    (Swap.regs T a b).fire (bypassCM T a) Swap.swapRule (x, y) (x', y') ↔ x' = y' := by
  simp [Module.fire, Swap.regs, Swap.swapRule, Action.events, exists_vals_succ,
    Module.fireEv_product, bypassCM, Ev.ref, List.filter_cons]
  simp [Module.fireEv, List.perm_pair_iff, CM.Admissible, Ev.ref, CM.writesBeforeReads]
  grind

end Swap

/-! ## A counter through a `pure` node -/

section Counter

variable {f : T → T} {init : T}

variable (T f init) in
/-- A register next to a `pure f` node. -/
def counterBody : Module String (T × List T) := (register T "r" init).product (pureNode T f "p")

/-- `r <= f r`, through the node: `r.read → p.in`, `p.out → r.write`. -/
def step : Action String := [⟨port "r" "read", port "p" "in"⟩, ⟨port "p" "out", port "r" "write"⟩]

variable (T init) in
/-- Register: read before write.  Node: in before out. -/
def counterCM : CM String :=
  CM.sum (register T "r" init).owns CM.readsBeforeWrite CM.writesBeforeReads

/-- L10. From an empty node, the action applies `f` to the register and drains
the node: `r <= f r`, with the computation as a separate node. -/
theorem counter {x x' : T} {q' : List T} :
    (counterBody T f init).fire (counterCM T init) step (x, []) (x', q') ↔ x' = f x ∧ q' = [] := by
  simp [Module.fire, counterBody, step, Action.events, exists_vals_succ, Module.fireEv_product,
    counterCM, Ev.ref, List.filter_cons, CM.writesBeforeReads]
  simp [Module.fireEv, List.perm_pair_iff, CM.Admissible, Ev.ref, CM.readsBeforeWrite]
  grind

end Counter

/-! ## Fan-out through `fork2` -/

section FanOut

variable {i₁ i₂ : T}

variable (T i₁ i₂) in
/-- A FIFO and two registers, next to a `fork2` node. -/
def fanBody : Module String ((List T × T × T) × (List T × List T)) :=
  ((fifo T "q").product ((register T "r1" i₁).product (register T "r2" i₂))).product
    (fork2Node T "f")

/-- One `deq`, two consumers: `q.deq → f.in`, `f.out0 → r1.write`,
`f.out1 → r2.write`. -/
def fanOut : Action String :=
  [⟨port "q" "deq", port "f" "in"⟩, ⟨port "f" "out0", port "r1" "write"⟩,
    ⟨port "f" "out1", port "r2" "write"⟩]

/-- L11. The queue is dequeued once, and both registers get its head; the fork
is empty again. -/
theorem fanOut_fire {q q' : List T} {x₁ x₂ x₁' x₂' : T} {s'} :
    (fanBody T i₁ i₂).fire CM.top fanOut ((q, x₁, x₂), ([], [])) ((q', x₁', x₂'), s') ↔
      s' = ([], []) ∧ ∃ v, q = v :: q' ∧ x₁' = v ∧ x₂' = v := by
  simp [Module.fire, fanBody, fanOut, Action.events, exists_vals_succ, Module.fireEv_product,
    Ev.ref, List.filter_cons]
  grind

end FanOut

/-! ## `dup`: one value into `enq` twice -/

section Dup

variable {init : T}

variable (T init) in
/-- A register and a FIFO, next to a `fork2` node. -/
def dupBody : Module String ((T × List T) × (List T × List T)) :=
  ((register T "r" init).product (fifo T "q")).product (fork2Node T "f")

/-- Enqueue the register twice: `r.read → f.in`, `f.out0 → q.enq`,
`f.out1 → q.enq`. -/
def dup : Action String :=
  [⟨port "r" "read", port "f" "in"⟩, ⟨port "f" "out0", port "q" "enq"⟩,
    ⟨port "f" "out1", port "q" "enq"⟩]

/-- `enq` conflicts with itself; every other pair may come in either order. -/
def enqOnce : CM String := fun p q => ¬ (p = .inp (port "q" "enq") ∧ q = .inp (port "q" "enq"))

/-- L12. If `enq` conflicts with itself, `dup` is void. -/
theorem dup_void {s s'} : ¬ (dupBody T init).fire enqOnce dup s s' := by
  refine Module.fire_void fun vs hl => ?_
  match vs, hl with
  | [_, _, _], _ => simp [CM.Orderable, dup, Action.events, enqOnce, Ev.ref]

/-- L12. If `enq`/`enq` is conflict-free instead, `dup` enqueues the register
twice.  Both orders agree here because the fork gives both calls the same
value, although `enq` does not commute in general (`fifo_not_commutes`). -/
theorem dup_top {x x' : T} {q q' : List T} {s'} :
    (dupBody T init).fire CM.top dup ((x, q), ([], [])) ((x', q'), s') ↔
      s' = ([], []) ∧ x' = x ∧ q' = q ++ [x, x] := by
  simp [Module.fire, dupBody, dup, Action.events, exists_vals_succ, Module.fireEv_product,
    Ev.ref, List.filter_cons]
  simp [Module.fireEv, List.perm_pair_iff, CM.Admissible]
  grind

end Dup

/-! ## Using commutation: one order is enough -/

section Broadcast

variable {x₀ y₀ z₀ w₀ : T}

variable (T x₀ y₀ z₀ w₀) in
/-- A register `r` next to three registers `a`, `b`, `c`. -/
def bcBody : Module String (T × T × T × T) :=
  (register T "r" x₀).product
    ((register T "a" y₀).product ((register T "b" z₀).product (register T "c" w₀)))

/-- `a <= r; b <= r; c <= r`: three reads of `r`. -/
def broadcast : Action String :=
  [⟨port "r" "read", port "a" "write"⟩, ⟨port "r" "read", port "b" "write"⟩,
    ⟨port "r" "read", port "c" "write"⟩]

variable (T x₀ y₀ z₀) in
/-- Each register reads before it writes; different registers are independent. -/
def bcCM : CM String :=
  CM.sum (register T "r" x₀).owns CM.readsBeforeWrite
    (CM.sum (register T "a" y₀).owns CM.readsBeforeWrite
      (CM.sum (register T "b" z₀).owns CM.readsBeforeWrite CM.readsBeforeWrite))

/-- L13. The three reads of `r` are conflict-free and commute, so instead of
enumerating their six orders, the action is computed in the order it is
written (`Commutes.fireEv_self`, from `register_commutes`). -/
theorem broadcast_fire {x a b c x' a' b' c' : T} :
    (bcBody T x₀ y₀ z₀ w₀).fire (bcCM T x₀ y₀ z₀) broadcast (x, a, b, c) (x', a', b', c') ↔
      x' = x ∧ a' = x ∧ b' = x ∧ c' = x := by
  simp [Module.fire, bcBody, broadcast, Action.events, exists_vals_succ,
    bcCM, Ev.ref, List.filter_cons,
    (register_commutes (T := T) (init := x₀)).fireEv_self]
  grind

end Broadcast

/-! ## Without commutation: the order is a choice -/

section TwoDeqs

variable {y₀ z₀ : T}

variable (T y₀ z₀) in
/-- A FIFO next to two registers. -/
def tdBody : Module String (List T × T × T) :=
  (fifo T "q").product ((register T "a" y₀).product (register T "b" z₀))

/-- `a <= q.deq; b <= q.deq`, without a fork: two `deq`s. -/
def twoDeqs : Action String :=
  [⟨port "q" "deq", port "a" "write"⟩, ⟨port "q" "deq", port "b" "write"⟩]

variable (T y₀) in
/-- The FIFO allows several `deq`s (`outputsFirst`: `deq`/`deq` CF). -/
def tdCM : CM String :=
  CM.sum (fifo T "q").owns CM.outputsFirst
    (CM.sum (register T "a" y₀).owns CM.readsBeforeWrite CM.readsBeforeWrite)

/-- L14 (L11 without the fork).  The queue is dequeued twice, and which
register gets the head is not determined: `deq`/`deq` is declared
conflict-free but does not commute, so the two allowed orders differ. -/
theorem twoDeqs_fire {q q' : List T} {a b a' b' : T} :
    (tdBody T y₀ z₀).fire (tdCM T y₀) twoDeqs (q, a, b) (q', a', b') ↔
      ∃ x y, q = x :: y :: q' ∧ ((a' = x ∧ b' = y) ∨ (a' = y ∧ b' = x)) := by
  simp [Module.fire, tdBody, twoDeqs, Action.events, exists_vals_succ,
    tdCM, Ev.ref, List.filter_cons]
  simp [Module.fireEv, List.perm_pair_iff, CM.outputsFirst, Ev.ref]
  grind

end TwoDeqs

/-! ## Directed wires (D) -/

/-- With a normal register the matrix already orients the wire: (D) and (W)
agree (`Module.directed_eq`). -/
theorem copy_register_directed {init s s' : T} :
    (register T "r" init).fire (CM.readsBeforeWrite.directed copy) copy s s' ↔ s' = s := by
  rw [Module.directed_eq (by simp [copy, CM.readsBeforeWrite]), copy_register]

/-- L2/L9 with directed wires: with a bypass register, (W) gives the loop
`x = x` (`copy_bypass`); (D) forbids the only allowed order, so the action is
void. -/
theorem copy_bypass_directed {init s s' : T} :
    ¬ (register T "r" init).fire (CM.writesBeforeReads.directed copy) copy s s' := by
  refine Module.fire_void fun vs hl => ?_
  match vs, hl with
  | [_], _ => simp [CM.Orderable, copy, Action.events, CM.directed, CM.writesBeforeReads, Ev.ref]

/-! ## The weak base: the spec may prepare before an input

`lazySpec` accepts `go` only once an internal rule has armed it; `lazyImpl`
accepts `go` at once.  Relative to every matrix the implementation refines the
spec, because `⊑[cm]` lets the spec take internal steps before an input.
Graphiti's `⊑` does not: the spec must take the input first.  So `⊑[⊥]` is
strictly weaker than `⊑`. -/

section Lazy

/-- Accepts `go` at once. -/
def lazyImpl : Module String Unit :=
  (prim1 Unit (port "l" "go") (port "l" "out") (fun _ _ _ => True) (fun _ _ _ => False)
    (fun _ => True)).addRules []

/-- Accepts `go` once armed; an internal rule arms it. -/
def lazySpec : Module String Bool :=
  (prim1 Unit (port "l" "go") (port "l" "out") (fun b _ b' => b = true ∧ b' = true)
    (fun _ _ _ => False) (· = false)).addRules [fun b b' => b = false ∧ b' = true]

instance : MatchInterface lazyImpl lazySpec := by
  unfold lazyImpl lazySpec
  infer_instance

theorem lazy_fires {b : List (Ev String)} {mid} (hf : lazyImpl.evFires b () mid) :
    lazySpec.evFires b true true := by
  induction b with
  | nil => simp
  | cons e es ih =>
    obtain ⟨t, he, hf⟩ := hf
    cases e <;> simp_all [lazyImpl, lazySpec, prim1_inp, prim1_out]

theorem lazy_refines {cm : CM String} : lazyImpl ⊑[cm] lazySpec := by
  refine ⟨inferInstance, fun _ _ => True, fun _ s _ => ⟨?_, fun b mid _ hf => ?_⟩, ?_⟩
  · simp [lazyImpl, Module.addRules]
  · have hex : existSR lazySpec.internals s true := by
      cases s
      · exact .step _ true _ (fun b b' => b = false ∧ b' = true) (by simp [lazySpec, Module.addRules])
          ⟨rfl, rfl⟩ (.done _)
      · exact .done _
    exact ⟨true, true, true, hex, lazy_fires hf, .done _, trivial⟩
  · intro _ _
    exact ⟨false, rfl, trivial⟩

theorem lazy_not_refines : ¬ lazyImpl ⊑ lazySpec := by
  rintro ⟨mm, φ, h, hinit⟩
  obtain ⟨s, hs, hφ⟩ := hinit () trivial
  have he : lazyImpl.evStep (.inp (port "l" "go") ⟨Unit, ()⟩) () () := by
    simp [lazyImpl, prim1_inp]
  obtain ⟨a, m, hsa, -, -⟩ := Module.sim_inp h hφ he
  simp [lazySpec, Module.addRules] at hs
  simp [lazySpec, prim1_inp, hs] at hsa

end Lazy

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
#print axioms fanOut_fire
#print axioms dup_void
#print axioms dup_top
#print axioms broadcast_fire
#print axioms twoDeqs_fire
#print axioms copy_register_directed
#print axioms copy_bypass_directed
#print axioms lazy_refines
#print axioms lazy_not_refines

end Litmus

end AtomicActions

end Graphiti
