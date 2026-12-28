/-
Copyright (c) 2024 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean

public import Graphiti.Core.TreeMap.Lemmas
public import Graphiti.Core.Simp
public import Graphiti.Core.Types

@[expose] public section

namespace Graphiti

namespace PortMap

variable {Ident} [Key Ident]

theorem cast_first {β : Type _ → Type _} {a b : (Σ α, β α)} (h : a = b) : a.fst = b.fst := by
  subst_vars; rfl

theorem rw_rule_execution {S : Type _} {a b : Σ (T : Type _), S → T → S → Prop}
{s s'} {v : a.fst} (h : a = b := by simp [drunfold]; rfl) :
  a.snd s v s' ↔ b.snd s ((cast_first h).mp v) s' := by subst_vars; rfl

section GetIO

variable {S : Type _} {m m' : PortMap Ident ((T : Type _) × (S → T → S → Prop))} {i j : InternalPort Ident}

theorem getIO_none (m : PortMap Ident ((T : Type _) × (S → T → S → Prop))) (i) (h : m[i]? = none) :
    m.getIO i = ⟨ PUnit, λ _ _ _ => False ⟩ := by simp [getIO, h]

theorem getIO_some (m : PortMap Ident ((T : Type _) × (S → T → S → Prop))) (i t) (h : m[i]? = some t) :
    m.getIO i = t := by simp [getIO, h]

theorem getIO_of_not_contains (h : ¬m.contains i) : m.getIO i = ⟨ PUnit, λ _ _ _ => False ⟩ :=
  getIO_none _ _ (by simpa using h)

theorem rule_contains {s v s'} (h : (m.getIO i).2 s v s') : m.contains i := by
  by_contra hn
  rw [rw_rule_execution (getIO_of_not_contains hn)] at h
  exact h

theorem getIO_not_contained_false {s v s'} (h : (m.getIO i).2 s v s') (hn : ¬m.contains i) : False := hn (rule_contains h)

theorem getIO_not_contained_false' {s v s'} (h : (m.getIO i).2 s v s') (hn : m.contains i = false) : False := by
  simp [rule_contains h] at hn

theorem getIO_erase_neq [DecidableEq Ident] (h : i ≠ j) : getIO (m.erase j) i = m.getIO i := by
  simp only [getIO, Std.ExtTreeMap.getElem?_erase_of_ne h.symm]

theorem getIO_union_left (h : ¬m'.contains i) : getIO (m ∪ m') i = m.getIO i := by
  simp only [getIO, Std.ExtTreeMap.getElem?_union, Std.ExtTreeMap.getElem?_eq_none (by simpa using h), Option.none_or]

theorem getIO_union_right (h : m'.contains i) : getIO (m ∪ m') i = m'.getIO i := by
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (Std.ExtTreeMap.contains_eq_isSome_getElem? (t := m') ▸ h)
  simp only [getIO, Std.ExtTreeMap.getElem?_union, hx, Option.some_or]

end GetIO

end PortMap

theorem sigma_rw {f : Type _ → Type _} {s s' : Σ T, f T} (heq : s = s') : Sigma.mk s.fst s.snd = Sigma.mk s'.fst s'.snd := by grind

end Graphiti

namespace List

@[simp]
public def remove {α : Type _} (as : List α) (i : Fin as.length) : List α := as.eraseIdx i

public theorem perm_erase {α : Type _} [DecidableEq α] (l₁ l₂ : List α) i:
  l₁.Perm l₂ →
  (l₁.erase i).Perm (l₂.erase i) := by
  intro H; grind [List.Perm.erase]

end List
