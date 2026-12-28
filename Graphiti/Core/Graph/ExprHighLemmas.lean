/-
Copyright (c) 2024 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Graph.Module
public import Graphiti.Core.Graph.ExprHigh
public import Graphiti.Core.Graph.ExprLowLemmas
public import Graphiti.Core.Graph.ExprHighElaborator

@[expose] public section

namespace Graphiti

namespace Module

variable {Ident Typ : Type _} [Key Ident]

def liftGraph {S} (m : Module Ident S) (p : PortMapping Ident) (inst : Ident) (typ : Typ) : ExprHigh Ident Typ :=
  { modules := [(inst, p, typ)]
    connections := []
  }

end Module

namespace ExprHigh

section Semantics

variable {Ident Typ}
variable [Key Ident] [DecidableEq Ident]

variable (ε : Env Ident Typ)

@[drunfold] def build_module' (e : ExprHigh Ident Typ) : Option (TModule Ident) :=
  e.lower.bind (·.build_module ε)

@[drunfold] def build_moduleP (e : ExprHigh Ident Typ)
    (h : (build_module' ε e).isSome = true := by rfl)
    : Σ T, Module Ident T :=
  e.build_module' ε |>.get h

@[drunfold] def build_module (e : ExprHigh Ident Typ) : Σ T, Module Ident T :=
  e.build_module' ε |>.getD ⟨ Unit, Module.empty _ ⟩

@[drunfold] abbrev build_module_expr (e : ExprHigh Ident Typ)
    : Module Ident (e.build_module ε).1 := (e.build_module ε).2

@[drunfold] abbrev build_module_type (e : ExprHigh Ident Typ)
    : Type _ := (e.build_module ε).1

notation:max "[Ge| " e ", " ε " ]" => build_module_expr ε e
notation:max "[GT| " e ", " ε " ]" => build_module_type ε e

end Semantics

end ExprHigh

end Graphiti
