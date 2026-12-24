/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Primitives.Nodes

@[expose] public section

/-!
# Primitives with any number of ports

`primN ins outs init`: one entry per port, with its own type and relation.
`primN_inp` and `primN_out` are the datasheets, as a chain of `if`s that `simp`
evaluates on concrete ports.

`funNode f n`: `pure f` with different input and output types.

`joinNode r n`: a transient node with inputs `in0 : A`, `in1 : B` and output
`out : C`, constrained by `r a b c` (`joinNode_fireEv_events`).  With
`r a b c := c = f a b` it is a binary `pure`; a partial `r` is a guard.
-/

open Batteries (AssocList)

namespace Graphiti

namespace AtomicActions

/-- A list of ports with their relations. -/
abbrev PortList (S : Type) := List (InternalPort String × Σ T : Type, S → T → S → Prop)

variable {S : Type}

/-- What the ports of `l` do. -/
def PortList.Fires (p : InternalPort String) (v : Σ T : Type, T) (s s' : S) : PortList S → Prop
  | [] => False
  | (k, ⟨T, r⟩) :: l => if p = k then ∃ x : T, v = ⟨T, x⟩ ∧ r s x s' else Fires p v s s' l

def PortList.toMap : PortList S → PortMap String (RelIO S)
  | [] => .nil
  | (k, r) :: l => .cons k r (toMap l)

/-- A module without internal rules, from its list of ports. -/
def primN (ins outs : PortList S) (init : S → Prop) : Module String S where
  inputs := ins.toMap
  outputs := outs.toMap
  init_state := init

variable {ins outs : PortList S} {init : S → Prop}

@[simp] theorem primN_inp {p v s s'} :
    (primN ins outs init).evStep (.inp p v) s s' ↔ PortList.Fires p v s s' ins := by
  induction ins with
  | nil => simpa [PortList.Fires] using
      Module.evStep_inp_of_find_none (m := primN [] outs init) (p := p) (by rfl)
  | cons kr l ih =>
    obtain ⟨k, T, r⟩ := kr
    by_cases h : p = k
    · subst h
      rw [Module.evStep_inp_of_find (T := T) (r := r)
        (by simp [primN, PortList.toMap, -AssocList.find?_eq])]
      simp [PortList.Fires]
    · rw [PortList.Fires, if_neg h, ← ih]
      rw [Module.evStep_inp_of_getIO (x := (primN l outs init).inputs.getIO p)
        (by simp only [primN, PortList.toMap, PortMap.getIO, AssocList.find?_cons_neq (Ne.symm h)])]
      rfl

@[simp] theorem primN_out {p v s s'} :
    (primN ins outs init).evStep (.out p v) s s' ↔ PortList.Fires p v s s' outs := by
  induction outs with
  | nil => simpa [PortList.Fires] using
      Module.evStep_out_of_find_none (m := primN ins [] init) (p := p) (by rfl)
  | cons kr l ih =>
    obtain ⟨k, T, r⟩ := kr
    by_cases h : p = k
    · subst h
      rw [Module.evStep_out_of_find (T := T) (r := r)
        (by simp [primN, PortList.toMap, -AssocList.find?_eq])]
      simp [PortList.Fires]
    · rw [PortList.Fires, if_neg h, ← ih]
      rw [Module.evStep_out_of_getIO (x := (primN ins l init).outputs.getIO p)
        (by simp only [primN, PortList.toMap, PortMap.getIO, AssocList.find?_cons_neq (Ne.symm h)])]
      rfl

theorem PortList.find?_toMap {l : PortList S} {p} :
    (l.toMap.find? p).isSome = decide (p ∈ l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons kr l ih =>
    obtain ⟨k, r⟩ := kr
    by_cases h : k = p
    · subst h
      simp [PortList.toMap, -AssocList.find?_eq]
    · rw [PortList.toMap, AssocList.find?_cons_neq h, ih]
      simp [Ne.symm h]

@[simp] theorem primN_owns_inp {p} :
    (primN ins outs init).owns (.inp p) = decide (p ∈ ins.map Prod.fst) :=
  PortList.find?_toMap

@[simp] theorem primN_owns_out {p} :
    (primN ins outs init).owns (.out p) = decide (p ∈ outs.map Prod.fst) :=
  PortList.find?_toMap

@[simp] theorem primN_internals : (primN ins outs init).internals = [] := rfl

/-! ## A node with two inputs -/

section Join

variable {A B C : Type}

/-- Waits for `a` and `b`, then outputs some `c` with `r a b c`. -/
def joinNode (r : A → B → C → Prop) (n : String) : Module String (Option A × Option B) :=
  primN
    [(port n "in0", ⟨A, fun s a s' => s.1 = none ∧ s' = (some a, s.2)⟩),
      (port n "in1", ⟨B, fun s b s' => s.2 = none ∧ s' = (s.1, some b)⟩)]
    [(port n "out", ⟨C, fun s c s' => ∃ a b, s = (some a, some b) ∧ r a b c ∧ s' = (none, none)⟩)]
    (· = (none, none))

variable {r : A → B → C → Prop} {n : String}

@[simp] theorem joinNode_owns_inp {p} :
    (joinNode r n).owns (.inp p) = decide (p = port n "in0" ∨ p = port n "in1") := by
  simp [joinNode]

@[simp] theorem joinNode_owns_out {p} : (joinNode r n).owns (.out p) = decide (p = port n "out") := by
  simp [joinNode]

/-- **Datasheet of `join`.**  On an empty node, both inputs and the output fire
exactly when their values satisfy `r`, and the node is empty again. -/
@[simp] theorem joinNode_fireEv_events {cm : CM String}
    (hcm : cm (.inp (port n "in0")) (.out (port n "out")) ∧
      cm (.inp (port n "in1")) (.out (port n "out")) ∧
      cm (.inp (port n "in0")) (.inp (port n "in1"))) {a b c s'} :
    (joinNode r n).fireEv cm [.out (port n "out") c, .inp (port n "in0") a, .inp (port n "in1") b]
        (none, none) s' ↔
      s' = (none, none) ∧ ∃ x y z, a = ⟨A, x⟩ ∧ b = ⟨B, y⟩ ∧ c = ⟨C, z⟩ ∧ r x y z := by
  simp [Module.fireEv, List.perm_triple_iff, Ev.ref, hcm, joinNode, PortList.Fires]
  grind

end Join

/-! ## A node with one input, of any types -/

section Fun

variable {A B : Type}

/-- `pureNode` with different input and output types. -/
def funNode (f : A → B) (n : String) : Module String (Option A) :=
  primN [(port n "in", ⟨A, fun s a s' => s = none ∧ s' = some a⟩)]
    [(port n "out", ⟨B, fun s b s' => ∃ a, s = some a ∧ b = f a ∧ s' = none⟩)] (· = none)

variable {f : A → B} {n : String}

@[simp] theorem funNode_owns_inp {p} : (funNode f n).owns (.inp p) = decide (p = port n "in") := by
  simp [funNode]

@[simp] theorem funNode_owns_out {p} : (funNode f n).owns (.out p) = decide (p = port n "out") := by
  simp [funNode]

@[simp] theorem funNode_fireEv_events {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "out"))) {a b s'} :
    (funNode f n).fireEv cm [.out (port n "out") b, .inp (port n "in") a] none s' ↔
      s' = none ∧ ∃ x, a = ⟨A, x⟩ ∧ b = ⟨B, f x⟩ := by
  simp [Module.fireEv, List.perm_pair_iff, Ev.ref, hcm, funNode, PortList.Fires]
  grind

end Fun

/-! ## Nodes with one input, constrained by a relation

`relNode r n` outputs some `b` with `r a b`; `forkNode r n` outputs some `b` and `c` with
`r a b c`.  If there is none, the rule does not fire. -/

section Rel

variable {A B C : Type}

def relNode (r : A → B → Prop) (n : String) : Module String (Option A) :=
  primN [(port n "in", ⟨A, fun s a s' => s = none ∧ s' = some a⟩)]
    [(port n "out", ⟨B, fun s b s' => ∃ a, s = some a ∧ r a b ∧ s' = none⟩)] (· = none)

/-- It holds what it still has to output. -/
def forkNode (r : A → B → C → Prop) (n : String) : Module String (Option B × Option C) :=
  primN [(port n "in", ⟨A, fun s a s' => s = (none, none) ∧ ∃ b c, r a b c ∧ s' = (some b, some c)⟩)]
    [(port n "fst", ⟨B, fun s b s' => s.1 = some b ∧ s' = (none, s.2)⟩),
      (port n "snd", ⟨C, fun s c s' => s.2 = some c ∧ s' = (s.1, none)⟩)] (· = (none, none))

variable {n : String}

@[simp] theorem relNode_owns_inp {r : A → B → Prop} {p} :
    (relNode r n).owns (.inp p) = decide (p = port n "in") := by
  simp [relNode]

@[simp] theorem relNode_owns_out {r : A → B → Prop} {p} :
    (relNode r n).owns (.out p) = decide (p = port n "out") := by
  simp [relNode]

@[simp] theorem relNode_fireEv_events {r : A → B → Prop} {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "out"))) {a b s'} :
    (relNode r n).fireEv cm [.out (port n "out") b, .inp (port n "in") a] none s' ↔
      s' = none ∧ ∃ x y, a = ⟨A, x⟩ ∧ b = ⟨B, y⟩ ∧ r x y := by
  simp [Module.fireEv, List.perm_pair_iff, Ev.ref, hcm, relNode, PortList.Fires]
  grind

@[simp] theorem forkNode_owns_inp {r : A → B → C → Prop} {p} :
    (forkNode r n).owns (.inp p) = decide (p = port n "in") := by
  simp [forkNode]

@[simp] theorem forkNode_owns_out {r : A → B → C → Prop} {p} :
    (forkNode r n).owns (.out p) = decide (p = port n "fst" ∨ p = port n "snd") := by
  simp [forkNode]

@[simp] theorem forkNode_fireEv_events {r : A → B → C → Prop} {cm : CM String}
    (hcm : cm (.inp (port n "in")) (.out (port n "fst")) ∧
      cm (.inp (port n "in")) (.out (port n "snd")) ∧
      cm (.out (port n "fst")) (.out (port n "snd"))) {a b c s'} :
    (forkNode r n).fireEv cm [.out (port n "fst") b, .out (port n "snd") c, .inp (port n "in") a]
        (none, none) s' ↔
      s' = (none, none) ∧ ∃ x y z, a = ⟨A, x⟩ ∧ b = ⟨B, y⟩ ∧ c = ⟨C, z⟩ ∧ r x y z := by
  simp [Module.fireEv, List.perm_triple_iff, Ev.ref, hcm, forkNode, PortList.Fires]
  grind

/-- Nodes side by side, that ask for no order. -/
@[simp] theorem fireEv_top {I S : Type} {m₁ : Module String I} {m₂ : Module String S}
    {l : List (Ev String)} {x y x' y'} :
    (m₁.product m₂).fireEv .top l (x, y) (x', y') ↔
      m₁.fireEv .top (l.filter (m₁.owns ·.ref)) x x' ∧
        m₂.fireEv .top (l.filter (!m₁.owns ·.ref)) y y' :=
  Module.fireEv_product fun _ _ _ _ => ⟨trivial, trivial⟩

end Rel

end AtomicActions

end Graphiti
