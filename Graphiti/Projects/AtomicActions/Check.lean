/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Ports

@[expose] public section

/-!
# Checked designs

An action that contradicts the matrix is void, silently, and refinement does
not notice: a design whose rules never fire refines a lot of specs.  So a
`Design` carries a proof that none of its rules and ports is void by its
matrix.

- `CM.HasOrder cm l`: the calls `l` have an order that `cm` allows.  This is
  stronger than `Action.Orderable`, which looks at pairs only and accepts a
  cycle `a < b < c < a` (`MethodCases.cycle_orderable`, `MethodCases.cycle_void`).
- `CM.hasOrder_iff`: it is decided by a greedy search, "take a call that may
  come before all the others".  `by check_order` runs it.
- `Action.LoopFree`: the order also puts every wire's output before its input.
  Then the undirected wires of the semantics behave as directed ones
  (`fire_directed_eq`), if the body commutes.
- `Design.refines`: substitution.  The checks do not mention the body, so they
  are proved once, for the spec and all its implementations.

The check is about the matrix only.  A rule that passes it can still be blocked
by the state (an empty queue), or by the values.
-/

namespace Graphiti

variable {Ident : Type _}

namespace CM

/-- The calls `l` have an order that `cm` allows. -/
def HasOrder (cm : CM Ident) (l : List (PortRef Ident)) : Prop :=
  ∃ o : List (PortRef Ident), o.Perm l ∧ o.Pairwise cm

variable [DecidableEq Ident]

/-- Greedy search: take a call that may come before all the others. -/
def findOrder (cm : CM Ident) [DecidableRel cm] : Nat → List (PortRef Ident) → Bool
  | _, [] => true
  | 0, _ :: _ => false
  | n + 1, l@(_ :: _) =>
    match l.find? (fun x => (l.erase x).all (fun y => decide (cm x y))) with
    | none => false
    | some x => findOrder cm n (l.erase x)

theorem hasOrder_iff {cm : CM Ident} [DecidableRel cm] {l : List (PortRef Ident)} :
    cm.HasOrder l ↔ cm.findOrder l.length l = true := by
  generalize hn : l.length = n
  induction n generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hn
    simp [HasOrder, findOrder]
  | succ n ih =>
    obtain ⟨a, l', rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    generalize hl : a :: l' = l at *
    have hlen : ∀ x ∈ l, (l.erase x).length = n := by
      intro x hx
      simp [List.length_erase_of_mem hx, hn]
    have hstep : cm.findOrder (n + 1) l =
        match l.find? (fun x => (l.erase x).all (fun y => decide (cm x y))) with
        | none => false
        | some x => cm.findOrder n (l.erase x) := by subst hl; rfl
    rw [hstep]
    constructor
    · rintro ⟨o, hp, ho⟩
      cases hf : l.find? (fun x => (l.erase x).all (fun y => decide (cm x y))) with
      | none =>
        obtain ⟨z, o', rfl⟩ : ∃ z o', o = z :: o' := by
          cases o <;> simp_all
        have hz := List.find?_eq_none.mp hf z (hp.subset List.mem_cons_self)
        have hp' : o'.Perm (l.erase z) := by simpa using hp.erase z
        simp only [List.pairwise_cons] at ho
        simp only [List.all_eq_true, decide_eq_true_eq] at hz
        exact (hz fun y hy => ho.1 y (hp'.symm.subset hy)).elim
      | some x =>
        exact (ih (hlen x (List.mem_of_find?_eq_some hf))).mp
          ⟨o.erase x, hp.erase x, ho.sublist List.erase_sublist⟩
    · cases hf : l.find? (fun x => (l.erase x).all (fun y => decide (cm x y))) with
      | none => simp
      | some x =>
        intro h
        have hx := List.mem_of_find?_eq_some hf
        obtain ⟨o, hp, ho⟩ := (ih (hlen x hx)).mpr h
        have hall := List.find?_some hf
        simp only [List.all_eq_true, decide_eq_true_eq] at hall
        exact ⟨x :: o, (hp.cons x).trans (List.perm_cons_erase hx).symm,
          List.pairwise_cons.mpr ⟨fun y hy => hall y (hp.subset hy), ho⟩⟩

instance {cm : CM Ident} [DecidableRel cm] {l} : Decidable (cm.HasOrder l) :=
  decidable_of_iff _ hasOrder_iff.symm

instance : DecidableRel (readsBeforeWrite : CM Ident) := fun x _ =>
  match x with
  | .out _ => isTrue trivial
  | .inp _ => isFalse id

instance : DecidableRel (outputsFirst : CM Ident) := fun x y =>
  match x, y with
  | .inp _, .out _ => isFalse id
  | .inp _, .inp _ => isTrue trivial
  | .out _, .inp _ => isTrue trivial
  | .out _, .out _ => isTrue trivial

instance : DecidableRel (writesBeforeReads : CM Ident) := fun x y =>
  match x, y with
  | .inp _, .out _ => isTrue trivial
  | .inp _, .inp _ => isFalse id
  | .out _, .inp _ => isFalse id
  | .out _, .out _ => isFalse id

instance : DecidableRel (top : CM Ident) := fun _ _ => isTrue trivial

instance {cm : CM Ident} [DecidableRel cm] {a : Action Ident} : DecidableRel (cm.directed a) :=
  fun _ _ => by
    unfold directed
    infer_instance

instance {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident} [DecidableRel cm₁] [DecidableRel cm₂] :
    DecidableRel (sum own cm₁ cm₂) := fun x y => by
  unfold sum
  infer_instance

instance {cm : CM Ident} [DecidableRel cm] {ins outs : Ports Ident} :
    DecidableRel (derived cm ins outs) := fun x y => by
  unfold derived
  infer_instance

/-- The same with explicit arguments, for sums too long for instance search. -/
@[reducible] def decidableSum {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident}
    (_ : DecidableRel cm₁) (_ : DecidableRel cm₂) : DecidableRel (sum own cm₁ cm₂) :=
  inferInstance

end CM

/-- Evaluate the order check.  Not `decide`, which refuses goals that mention
type variables, even when they do not matter. -/
macro "check_order" : tactic => `(tactic| first
  | exact of_decide_eq_true rfl
  | fail "check_order: the matrix allows no order for some action here.\nLook for two calls that conflict (a register written twice), or a wire that loops back.")

/-- The action has an order that `cm` allows. -/
def Action.Schedulable (cm : CM Ident) (a : Action Ident) : Prop := cm.HasOrder a.ports

instance [DecidableEq Ident] {cm : CM Ident} [DecidableRel cm] {a : Action Ident} :
    Decidable (a.Schedulable cm) :=
  inferInstanceAs (Decidable (cm.HasOrder a.ports))

/-- **Loop-free**: the action has an allowed order in which every wire's output
comes before its input, so every value is computed before it is used. -/
def Action.LoopFree (cm : CM Ident) (a : Action Ident) : Prop := a.Schedulable (cm.directed a)

instance [DecidableEq Ident] {cm : CM Ident} [DecidableRel cm] {a : Action Ident} :
    Decidable (a.LoopFree cm) :=
  inferInstanceAs (Decidable (a.Schedulable (cm.directed a)))

theorem Action.LoopFree.schedulable {cm : CM Ident} {a : Action Ident} (h : a.LoopFree cm) :
    a.Schedulable cm := by
  obtain ⟨o, hp, ho⟩ := h
  exact ⟨o, hp, ho.imp fun h => h.1⟩

/-- An order of the images comes from an order of the list. -/
theorem exists_perm_of_map_perm {α β : Type _} {f : α → β} {l : List α} {o : List β}
    (h : o.Perm (l.map f)) : ∃ l' : List α, l'.Perm l ∧ l'.map f = o := by
  generalize hk : l.map f = k at h
  induction h generalizing l with
  | nil => exact ⟨l, .refl _, hk⟩
  | cons x _ ih =>
    obtain ⟨a, l, rfl, rfl, hl⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨l', hp, rfl⟩ := ih hl
    exact ⟨a :: l', hp.cons a, rfl⟩
  | swap x y =>
    obtain ⟨a, l, rfl, rfl, hl⟩ := List.map_eq_cons_iff.mp hk
    obtain ⟨b, l, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp hl
    exact ⟨b :: a :: l, .swap _ _ _, rfl⟩
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨l₂, hp₂, h₂⟩ := ih₂ hk
    obtain ⟨l₁, hp₁, h₁⟩ := ih₁ h₂
    exact ⟨l₁, hp₁.trans hp₂, h₁⟩

namespace Module

variable [DecidableEq Ident] {S : Type _} {cm : CM Ident} {m : Module Ident S}

/-- **Directed and undirected wires agree** on loop-free actions, when the
module commutes: some allowed order fires every output before the input wired
to it, and all allowed orders have the same effect. -/
theorem fire_directed_eq (hc : m.Commutes cm) {a : Action Ident} (h : a.LoopFree cm) :
    m.fire (cm.directed a) a = m.fire cm a := by
  funext s s'
  refine propext ⟨fire_of_directed, ?_⟩
  rintro ⟨vs, hl, o, hp, ho, hf⟩
  obtain ⟨r, hr, hor⟩ := h
  obtain ⟨o', hp', rfl⟩ := exists_perm_of_map_perm (f := Ev.ref) (l := a.events vs) (o := r)
    (by rwa [a.events_ref hl])
  have ho' : (cm.directed a).Admissible o' := by simpa [CM.Admissible, List.pairwise_map] using hor
  refine ⟨vs, hl, o', hp', ho', ?_⟩
  rwa [hc.evFires_eq (hp'.trans hp.symm) (ho'.imp fun h => h.1) ho]

/-- **An action without an allowed order is void.** -/
theorem fire_void_of_not_schedulable {a : Action Ident} (h : ¬ a.Schedulable cm) {s s'} :
    ¬ m.fire cm a s s' := by
  rintro ⟨vs, hl, o, hp, ho, -⟩
  refine h ⟨o.map Ev.ref, ?_, by simpa [CM.Admissible, List.pairwise_map] using ho⟩
  simpa [a.events_ref hl] using hp.map Ev.ref

end Module

/-! ## Checked designs -/

/-- A body with rules and ports, none of them void by the matrix.  Rules are
loop-free and do not split methods. -/
structure Design (Ident S : Type _) where
  body : Module Ident S
  cm : CM Ident
  meth : Methods Ident := Methods.single
  rules : List (Action Ident)
  ins : Ports Ident
  outs : Ports Ident
  rules_order : ∀ a ∈ rules, a.LoopFree cm
  rules_meth : ∀ a ∈ rules, meth.Complete a.ports := by simp
  ins_order : ∀ p ∈ ins, cm.HasOrder (p.2.calls .inp)
  outs_order : ∀ p ∈ outs, cm.HasOrder (p.2.calls .out)

namespace Design

variable [DecidableEq Ident] {I S : Type _}

/-- The module a design stands for. -/
def toModule (D : Design Ident S) : Module Ident S :=
  D.body.withPorts D.cm D.meth D.rules D.ins D.outs

/-- The design's own matrix. -/
def matrix (D : Design Ident S) : CM Ident := CM.derived D.cm D.ins D.outs

/-- The same design on another body.  The checks carry over: they only look at
the matrix and the ports. -/
def withBody (D : Design Ident S) (imod : Module Ident I) : Design Ident I :=
  { D with body := imod }

/-- **Substitution** in a checked design. -/
theorem refines {D : Design Ident S} {imod : Module Ident I} (h : imod ⊑[D.cm] D.body) :
    (D.withBody imod).toModule ⊑[D.matrix] D.toModule :=
  Module.refines_cm_withPorts h

end Design

end Graphiti

#print axioms Graphiti.CM.hasOrder_iff
#print axioms Graphiti.Module.fire_void_of_not_schedulable
#print axioms Graphiti.Module.fire_directed_eq
#print axioms Graphiti.Design.refines
