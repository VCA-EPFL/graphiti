/-
Copyright (c) 2025 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean

public import Mathlib.Tactic.FinCases

public import Graphiti.Core.Tactic
public import Graphiti.Core.TreeMap.Reduce
public import Graphiti.Core.Graph.Module
public import Graphiti.Core.Graph.ExprHighLemmas

@[expose] public section

open Lean.Elab
open Lean.Elab.Command
open Lean.Elab.Term

namespace Graphiti.Module

variable {Ident : Type _} [Key Ident]

def product' {S : Type _} (m1 m2 : Module Ident S) : Module Ident S :=
  {
    inputs := m2.inputs ∪ m1.inputs,
    outputs := m2.outputs ∪ m1.outputs,
    internals := m1.internals ++ m2.internals,
    init_state := λ s => m1.init_state s ∧ m2.init_state s,
  }

def liftLM {S S' : Type _} (m1 : Module Ident S) : Module Ident (S × S') :=
  {
    inputs := m1.inputs.map (λ _ => Module.liftL)
    outputs := m1.outputs.map (λ _ => Module.liftL)
    internals := m1.internals.map Module.liftL'
    init_state := λ (s1, s2) => m1.init_state s1
  }

def liftRM {S S' : Type _} (m1 : Module Ident S) : Module Ident (S' × S) :=
  {
    inputs := m1.inputs.map (λ _ => Module.liftR)
    outputs := m1.outputs.map (λ _ => Module.liftR)
    internals := m1.internals.map Module.liftR'
    init_state := λ (s1, s2) => m1.init_state s2
  }

def liftRLM {S S' S'' : Type _} (m1 : Module Ident S) := (m1.liftRM (S' := S')).liftLM (S' := S'')

@[drnorm] theorem liftRLM_eq {S S' S'' : Type _} {m1 : Module Ident S} : (m1.liftRM (S' := S')).liftLM (S' := S'') = m1.liftRLM := rfl

def liftRRM {S S' S'' : Type _} (m1 : Module Ident S) := (m1.liftRM (S' := S')).liftRM (S' := S'')

theorem liftRRM_eq {S S' S'' : Type _} {m1 : Module Ident S} : (m1.liftRM (S' := S')).liftRM (S' := S'') = m1.liftRRM := rfl

def liftRRLM {S S1 S2 S3 : Type _} (m1 : Module Ident S) := ((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftLM (S' := S3)

@[drnorm] theorem liftRRLM_eq {S S1 S2 S3 : Type _} {m1 : Module Ident S} : ((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftLM (S' := S3) = m1.liftRRLM := rfl

def liftRRRM {S S1 S2 S3 : Type _} (m1 : Module Ident S) := ((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)

theorem liftRRRM_eq {S S1 S2 S3 : Type _} {m1 : Module Ident S} : ((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3) = m1.liftRRRM := rfl

def liftRRRLM {S S1 S2 S3 S4 : Type _} (m1 : Module Ident S) := (((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftLM (S' := S4)

@[drnorm] theorem liftRRRLM_eq {S S1 S2 S3 S4 : Type _} {m1 : Module Ident S} : (((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftLM (S' := S4) = m1.liftRRRLM := rfl

def liftRRRRM {S S1 S2 S3 S4 : Type _} (m1 : Module Ident S) := (((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4)

theorem liftRRRRM_eq {S S1 S2 S3 S4 : Type _} {m1 : Module Ident S} : (((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4) = m1.liftRRRRM := rfl

def liftRRRRLM {S S1 S2 S3 S4 S5 : Type _} (m1 : Module Ident S) := ((((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4)).liftLM (S' := S5)

@[drnorm] theorem liftRRRRLM_eq {S S1 S2 S3 S4 S5 : Type _} {m1 : Module Ident S} : ((((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4)).liftLM (S' := S5) = m1.liftRRRRLM := rfl

def liftRRRRRM {S S1 S2 S3 S4 S5 : Type _} (m1 : Module Ident S) := ((((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4)).liftRM (S' := S5)

theorem liftRRRRRM_eq {S S1 S2 S3 S4 S5 : Type _} {m1 : Module Ident S} : ((((m1.liftRM (S' := S1)).liftRM (S' := S2)).liftRM (S' := S3)).liftRM (S' := S4)).liftRM (S' := S5) = m1.liftRRRRRM := rfl

def liftRL {S S' S'' : Type _} m1 := Module.liftL (S' := S'') (Module.liftR (S := S) (S' := S') m1)

@[drnorm] theorem liftRL_eq {S S' S'' : Type _} {m1} : Module.liftL (S' := S'') (Module.liftR (S := S) (S' := S') m1) = Module.liftRL m1 := rfl

def liftRR {S S' S'' : Type _} m1 := Module.liftR (S := S'') (Module.liftR (S := S) (S' := S') m1)

theorem liftRR_eq {S S' S'' : Type _} {m1} : Module.liftR (S := S'') (Module.liftR (S := S) (S' := S') m1) = Module.liftRR m1 := rfl

def liftRRL {S S1 S2 S3 : Type _} m1 := Module.liftL (S' := S3) (Module.liftR (S := S2) (Module.liftR (S := S) (S' := S1) m1))

@[drnorm] theorem liftRRL_eq {S S1 S2 S3 : Type _} {m1} : Module.liftL (S' := S3) (Module.liftR (S := S2) (Module.liftR (S := S) (S' := S1) m1)) = Module.liftRRL m1 := rfl

def liftRRR {S S1 S2 S3 : Type _} m1 := Module.liftR (S := S3) (Module.liftR (S := S2) (Module.liftR (S := S) (S' := S1) m1))

theorem liftRRR_eq {S S1 S2 S3 : Type _} {m1} : Module.liftR (S := S3) (Module.liftR (S := S2) (Module.liftR (S := S) (S' := S1) m1)) = Module.liftRRR m1 := rfl

def cons_internals {S : Type _} (m1 : Module Ident S) (r : S → S → Prop) : Module Ident S :=
  { m1 with internals := r :: m1.internals }

@[drnorm] theorem product_product' {S S' : Type _} {m1 : Module Ident S} {m2 : Module Ident S'} :
  m1.product m2 = m1.liftLM.product' m2.liftRM := rfl

@[drnorm] theorem product_liftLM_comm {S S' : Type _} {m1 m2 : Module Ident S} :
  (m1.product' m2).liftLM (S' := S') = m1.liftLM.product' m2.liftLM := by
  simp only [product', liftLM, Std.ExtTreeMap.map_union, List.map_append]

@[drnorm] theorem product_liftRM_comm {S S' : Type _} {m1 m2 : Module Ident S} :
  (m1.product' m2).liftRM (S' := S') = m1.liftRM.product' m2.liftRM := by
  simp only [product', liftRM, Std.ExtTreeMap.map_union, List.map_append]

variable [DecidableEq Ident]

def erase_input {S : Type _} (m1 : Module Ident S) (i : InternalPort Ident) : Module Ident S :=
  { m1 with inputs := m1.inputs.erase i }

def erase_output {S : Type _} (m1 : Module Ident S) (o : InternalPort Ident) : Module Ident S :=
  { m1 with outputs := m1.outputs.erase o }

@[drnorm] theorem renamePorts_liftLM_comm {S S' : Type _} {m1 : Module Ident S} {p} :
  (m1.renamePorts p).liftLM (S' := S') = m1.liftLM.renamePorts p := by
  simp only [renamePorts, liftLM, mapPorts2, mapInputPorts, mapOutputPorts, Std.ExtTreeMap.map_mapKey Std.ExtTreeMap.bijectivePortRenaming_injective]

@[drnorm] theorem renamePorts_liftRM_comm {S S' : Type _} {m1 : Module Ident S} {p} :
  (m1.renamePorts p).liftRM (S' := S') = m1.liftRM.renamePorts p := by
  simp only [renamePorts, liftRM, mapPorts2, mapInputPorts, mapOutputPorts, Std.ExtTreeMap.map_mapKey Std.ExtTreeMap.bijectivePortRenaming_injective]

theorem connect'_norm {S : Type _} {m : Module Ident S} {o i} :
  m.connect' o i
  = ((m.erase_output o).erase_input i).cons_internals (connect'' (m.outputs.getIO o).2 (m.inputs.getIO i).2) := rfl

@[drnorm] theorem cons_internals_erase_input {S : Type _} {m : Module Ident S} {i l} :
  (m.cons_internals l).erase_input i = (m.erase_input i).cons_internals l := rfl

@[drnorm] theorem cons_internals_erase_output {S : Type _} {m : Module Ident S} {o l} :
  (m.cons_internals l).erase_output o = (m.erase_output o).cons_internals l := rfl

@[drnorm] theorem erase_input_output {S : Type _} {m : Module Ident S} {o i} :
  (m.erase_input i).erase_output o = (m.erase_output o).erase_input i := rfl

def SigmaSnd {a b} := @Sigma.snd a b

@[drnorm] theorem cons_internals_getIO_inputs {S : Type _} {m : Module Ident S} {i p} :
  (m.cons_internals p).inputs.getIO i = m.inputs.getIO i := rfl

@[drnorm] theorem cons_internals_getIO_outputs {S : Type _} {m : Module Ident S} {i p} :
  (m.cons_internals p).outputs.getIO i = m.outputs.getIO i := rfl

end Graphiti.Module

namespace Graphiti

open Lean Meta Simp Qq

/-- Evaluate a term with the kernel, because `Meta.whnf` is too slow for terms that contain maps. -/
meta def reduceWithKernel : DSimproc := fun e => return .done (← kernelWhnf e)

/-- Evaluate the rule of a port in a concrete map.  `Module.liftL` and `Module.liftR` are left folded. -/
meta def reducePortMapgetIOImp : DSimproc := fun e => do
  let e' ← deltaExpand e (· == ``PortMap.getIO)
  let_expr Option.getD _ m default := e'.headBeta | return .continue
  let some r ← evalFind? m | return .continue
  match_expr r with
  | Option.some _ v => return .visit v
  | _ => return .visit default

attribute [drcompute] reduceFind reduceContains
dsimproc [drcompute] reducePortMapgetIO (PortMap.getIO _ _) := reducePortMapgetIOImp
dsimproc [] reduceListPartition (Prod.fst (List.partition _ _)) := reduceWithKernel
dsimproc [] reduceExprHighLower (ExprHigh.lower_TR _) := reduceWithKernel
dsimproc [] reduceExprHighLowerConnTR (ExprHigh.lower'_conn_TR _ _) := reduceWithKernel
dsimproc [] reduceExprHighLowerProdTR (ExprHigh.lower'_prod_TR _ _) := reduceWithKernel

open Lean Meta in
/--
Reduce `Option.get (some a) h` to `a` without checking the type of `h`.  After unfolding definitions such as `lhs` in
`(lhs T).extract [...] |>.get rfl`, the type of the proof only matches by unfolding `lhs`, so `Option.get_some` does not
apply.
-/
dsimproc [simp] reduceOptionGetSome (Option.get (some _) _) := fun e => do
  let_expr Option.get _ x _ := e | return .continue
  let_expr some _ a := x | return .continue
  return .visit a

/--
Remove a cast between types that are syntactically equal after their maps have been evaluated.  `Meta.isDefEq` would
evaluate the maps again, because they still occur in the type of the proof.
-/
dsimproc_decl reduceEqMp (Eq.mp _ _) := fun e => do
  let_expr Eq.mp α β _ a := e | return .continue
  if α == β then return .visit a else return .continue

/--
Reduce a module `[e| e, ε ]` or its state type `[T| e, ε ]` that has been wrapped into an `Opaque` goal by
`precomputeTac`.  This is the reduction used by `def_module` when no `reduction_by` is given.

The graph is first lowered and built, then the components are looked up in the environment using the
`drenv` lemmas.  Afterwards the port renamings, products and connections are computed, and finally the
components (`drcomponents`) are unfolded.  `Module.liftL` and `Module.liftR` are left folded.

It also reduces the right-hand side of a goal `⟨_, m⟩ = ⟨_, [e| e, ε ]⟩`, so that a module `m` defined by
`def_module` can be related back to the graph it was reduced from by finishing with `rfl`.
-/
macro "dr_reduce_module" : tactic =>
  `(tactic|
     (dsimp -failIfUnchanged [drunfold_defs, toString, reduceFind, reduceListPartition]
      dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR]
      dsimp -failIfUnchanged [ExprHigh.uncurry, ExprLow.build_module_expr, ExprLow.build_module_type, ExprLow.build_module, ExprLow.build_module', toString]
      first
        | rw [rw_opaque (by simp only [drenv]; rfl)]
        | simp only [drenv]
        | rw [sigma_rw (by simp only [drenv]; rfl)]
      dsimp -failIfUnchanged
      dsimp -failIfUnchanged [Module.renamePorts, Module.mapPorts2, Module.mapOutputPorts, Module.mapInputPorts, Module.product]
      dsimp -failIfUnchanged only [Module.connect', reducePortMapgetIO]
      reduce_maps
      dsimp -failIfUnchanged [drcomponents]
      try unfold Module.connect''
      dsimp -failIfUnchanged [toString, drcomponents]))

/--
Define a module by reducing it beforehand with a custom tactic.
-/
elab mods:declModifiers "def_module " name:ident l:optDeclSig " := " t:term "reduction_by " tac:tacticSeq : command => do
  elabCommand <|← `($mods:declModifiers def $name $l := by precomputeTac $t by $tac)

/--
Define a module by reducing it beforehand with `dr_reduce_module`.
-/
elab mods:declModifiers "def_module " name:ident l:optDeclSig " := " t:term : command => do
  elabCommand <|← `($mods:declModifiers def_module $name $l := $t reduction_by dr_reduce_module)

/--
Define a module by reducing it beforehand.
-/
elab mods:declModifiers "defmodule " name:ident binders:bracketedBinder* " := " t:term "reduction_by " tac:tacticSeq : command => do
  -- let mvar ← Lean.Meta.mkFreshExprMVar
  elabCommand <|← `($mods:declModifiers def $name:ident $binders:bracketedBinder* := by precomputeTacEq $t by $tac)

elab mods:declModifiers "defmodule " name:ident binders:bracketedBinder* " := " t:term : command => do
  elabCommand <|← `($mods:declModifiers def_module $name $binders:bracketedBinder* := $t reduction_by dr_reduce_module)

macro "solve_match_interface" : tactic =>
  `(tactic| (rw [MatchInterface_iff]; constructor <;> (reduce_maps; try rfl)))

end Graphiti
