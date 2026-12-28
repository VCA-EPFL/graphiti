/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Token
public import Graphiti.Core.Graph.ModuleReduction
public import Graphiti.Core.RewriteTree

/-!
# Soundness of rewrites under a fixed semantics

The type of a node determines its meaning, so there is a single environment `sem` for all graphs.  A rewrite is
`Sound` if its right-hand side refines its left-hand side under `sem`.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

variable {ge : Genv}

/-! ### Finite parts of the semantics -/

/-- The part of the semantics that gives a meaning to the node types `l`. -/
def semOn (ge : Genv) (l : List DFGandCFG) : FinEnv String DFGandCFG :=
  (l.filterMap fun t => (sem ge t).map (t, ·)).toAssocList

theorem semOn_find (l : List DFGandCFG) (t : DFGandCFG) :
    (semOn ge l).toEnv t = if t ∈ l then sem ge t else none := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [semOn, FinEnv.toEnv, List.filterMap_cons] at ih ⊢
    cases h : sem ge a <;> by_cases a = t <;> simp_all <;> grind

theorem semOn_subset (l : List DFGandCFG) : (semOn ge l).toEnv.subsetOf (sem ge) := by
  intro t m h
  grind [semOn_find]

/-- The meaning of an expression only depends on the node types that occur in it. -/
theorem build_module_interface_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) : e.build_module_interface ε = e.build_module_interface ε' := by
  induction e <;> simp_all [ExprLow.build_module_interface, ExprLow.ident_list]

theorem well_formed_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) (hwf : e.well_formed ε) : e.well_formed ε' := by
  induction e <;> simp_all [ExprLow.well_formed, ExprLow.ident_list]

theorem well_typed_congr {ε ε' : Env String DFGandCFG} {e : ExprLow String DFGandCFG}
    (h : ∀ t ∈ e.ident_list, ε t = ε' t) (hwt : e.well_typed ε) : e.well_typed ε' := by
  induction e <;> simp_all [ExprLow.well_typed, ExprLow.ident_list] <;> grind [build_module_interface_congr]

/-- Every node of a well-formed expression has a meaning. -/
theorem isSome_of_well_formed {ε : Env String DFGandCFG} {e : ExprLow String DFGandCFG} (h : e.well_formed ε) :
    ∀ t ∈ e.ident_list, (ε t).isSome := by
  induction e <;> simp_all [ExprLow.well_formed, ExprLow.ident_list] <;> grind

/-- Two parts of the semantics agree with each other. -/
theorem subset_union_of_subset_sem {ε₁ ε₂ : FinEnv String DFGandCFG} (h₁ : ε₁.toEnv.subsetOf (sem ge))
    (h₂ : ε₂.toEnv.subsetOf (sem ge)) : ε₂.toEnv.subsetOf (ε₁ ++ ε₂).toEnv := by
  intro t m h
  have := h₁ t
  have := h₂ t
  rw [FinEnv.union_eq]
  simp only [Env.union]
  cases h' : ε₁.toEnv t <;> grind

theorem union_subset_sem {ε₁ ε₂ : FinEnv String DFGandCFG} (h₁ : ε₁.toEnv.subsetOf (sem ge))
    (h₂ : ε₂.toEnv.subsetOf (sem ge)) : (ε₁ ++ ε₂).toEnv.subsetOf (sem ge) := by
  intro t m h
  have := h₁ t
  have := h₂ t
  rw [FinEnv.union_eq] at h
  simp only [Env.union] at h
  cases h' : ε₁.toEnv t <;> grind

/-! ### Sound rewrites -/

namespace RewriteHigh'

variable (rw : RewriteHigh String DFGandCFG)

def lhsLow (l : Vector DFGandCFG rw.params) (n : DFGandCFG) : ExprLow String DFGandCFG :=
  (rw.lhs l n).lower.getD default

def rhsLow (l : Vector DFGandCFG rw.params) (n : DFGandCFG) : ExprLow String DFGandCFG :=
  (rw.rhs l n).lower.getD default

end RewriteHigh'

open RewriteHigh'

/--
A rewrite is sound if its right-hand side refines its left-hand side, whenever the predicate of the rewrite holds and the
left-hand side has a meaning.
-/
structure Sound (ge : Genv) (rw : RewriteHigh String DFGandCFG) : Prop where
  locally_wf l n : (lhsLow rw l n).locally_wf
  sound (v : Vector (Graphiti.Node String DFGandCFG) rw.params) (n : DFGandCFG) :
    rw.predicate v →
    (lhsLow rw (v.map (·.type)) n).well_formed (sem ge) →
    (rhsLow rw (v.map (·.type)) n).well_formed (sem ge) ∧
    (rhsLow rw (v.map (·.type)) n).well_typed (sem ge) ∧
    [e| rhsLow rw (v.map (·.type)) n, sem ge ] ⊑ [e| lhsLow rw (v.map (·.type)) n, sem ge ]

/-- A sound rewrite can be applied to fewer nodes. -/
theorem Sound.restrict {rw : RewriteHigh String DFGandCFG} (h : Sound ge rw) (p) : Sound ge (rw.restrict p) where
  locally_wf := h.locally_wf
  sound v n hp := h.sound v n (Bool.and_elim_right hp)

/-- Soundness does not depend on the name of the rewrite. -/
theorem Sound.rename {rw : RewriteHigh String DFGandCFG} (h : Sound ge rw) (name) : Sound ge { rw with name := name } where
  locally_wf := h.locally_wf
  sound := h.sound

/-! ### Graphs -/

/-- Every node of the graph has a meaning and the ports of its connections agree. -/
def Meaningful (ge : Genv) (g : ExprHigh String DFGandCFG) : Prop :=
  ∃ e, g.lower = some e ∧ e.well_formed (sem ge) ∧ e.well_typed (sem ge)

/-- The graph `g'` implements the graph `g`. -/
structure Implements (ge : Genv) (g' g : ExprHigh String DFGandCFG) : Prop where
  meaningful : Meaningful ge g'
  refines : [Ge| g', sem ge ] ⊑ [Ge| g, sem ge ]

theorem Implements.refl {g} (h : Meaningful ge g) : Implements ge g g := ⟨h, Module.refines_reflexive⟩

theorem Implements.trans {g₁ g₂ g₃} (h₁ : Implements ge g₁ g₂) (h₂ : Implements ge g₂ g₃) : Implements ge g₁ g₃ :=
  ⟨h₁.1, Module.refines_transitive _ h₁.2 h₂.2⟩

/-- `e` is well-typed and has the inputs `ins` and the outputs `outs`. -/
structure Typed (ε : Env String DFGandCFG) (e : ExprLow String DFGandCFG) (ins outs : PortMap String Type) : Prop where
  well_typed : e.well_typed ε
  interface : e.build_module_interface ε = some ⟨ins, outs⟩

/-- A connection only needs the types of its two ports, so the interface is computed once for the whole graph. -/
theorem Typed.connect {ε e ins outs ins' outs' c T} (h : Typed ε e ins outs) (hi : ins.find? c.input = some T)
    (ho : outs.find? c.output = some T) (hi' : ins.eraseAll c.input = ins') (ho' : outs.eraseAll c.output = outs') :
    Typed ε (.connect c e) ins' outs' where
  well_typed := ⟨h.well_typed, _, T, h.interface, hi, ho⟩
  interface := by simp [ExprLow.build_module_interface, h.interface, hi', ho']

end Graphiti.CFG
