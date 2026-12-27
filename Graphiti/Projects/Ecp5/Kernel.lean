/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Lean

/-!
# Definitions that the kernel computes faster

The kernel computes `Nat.div a b` directly, but for `a / b` it first unfolds several instances, each time.  `kernel_copy f` makes a copy `f.raw` of `f`, and of all
definitions of this project that `f` uses, with the functions on numbers in place of the notation.  `f.raw_eq : f.raw = f` is true by definition.
-/

namespace Graphiti.Ecp5

open Lean Elab Command

private def functions : List (Name × Name) := [(``HAdd.hAdd, ``Nat.add), (``HSub.hSub, ``Nat.sub), (``HMul.hMul, ``Nat.mul), (``HDiv.hDiv, ``Nat.div),
  (``HMod.hMod, ``Nat.mod), (``HPow.hPow, ``Nat.pow), (``HAnd.hAnd, ``Nat.land), (``HOr.hOr, ``Nat.lor), (``HXor.hXor, ``Nat.xor),
  (``HShiftLeft.hShiftLeft, ``Nat.shiftLeft), (``HShiftRight.hShiftRight, ``Nat.shiftRight)]

/-- Remove the notation, and use the copies of other definitions. -/
partial def rawTerm (copied : NameSet) (e : Expr) : Expr :=
  e.replace fun e => match e with
    | .const n us => if copied.contains n then some (.const (n ++ `raw) us) else none
    | .app .. =>
      if e.isAppOfArity ``OfNat.ofNat 3 && e.getArg! 0 == mkConst ``Nat && (e.getArg! 1).isRawNatLit then some (e.getArg! 1)
      else if e.getAppNumArgs == 6 && [0, 1, 2].all (e.getArg! · == mkConst ``Nat) then
        (functions.lookup e.getAppFn.constName).map fun f => mkApp2 (mkConst f) (rawTerm copied (e.getArg! 4)) (rawTerm copied (e.getArg! 5))
      else none
    | _ => none

/-- `f.raw = f`, from the same for the definitions that `f` uses: only the notation is left for the check by definition. -/
def proof (copied : NameSet) (n : Name) (us : List Level) (raw : Expr) : MetaM Expr := do
  let used := (raw.getUsedConstantsAsSet.toList.filter fun m => m.getString! == "raw" && copied.contains m.getPrefix)
  let consts := (raw.foldConsts #[] fun m a => if used.contains m then a.push m else a)
  let mut vals : Array Expr := #[]
  for m in consts do
    let some (.const _ vs) := raw.find? (·.isConstOf m) | throwError "no constant"
    vals := vals.push (.const m vs)
  let types ← vals.mapM Meta.inferType
  let F := (vals.zip types).foldr (init := raw) fun (c, t) b => .lam `x t (b.replace (fun e => if e == c then some (.fvar ⟨`here⟩) else none) |>.abstract #[.fvar ⟨`here⟩]) .default
  let mut pf ← Meta.mkEqRefl F
  for c in vals do
    let .const m vs := c | throwError "no constant"
    pf ← Meta.mkCongr pf (.const (.str m.getPrefix "raw_eq") vs)
  let ty ← Meta.mkEq (.const (n ++ `raw) us) (.const n us)
  Meta.mkExpectedTypeHint pf ty

partial def copyDef (inside : Name → Bool) (n : Name) : StateT NameSet CommandElabM Unit := do
  if (← get).contains n || !inside n || (← liftCoreM (Meta.isMatcher n)) then return
  let some (.defnInfo d) := (← getEnv).find? n | return
  if ← liftCoreM <| Meta.MetaM.run' <| Meta.forallTelescopeReducing d.type fun _ t => return t.isSort || (← Meta.isProp t) then return
  if (← getEnv).contains (n ++ `raw) then modify (·.insert n); return
  for m in d.value.getUsedConstants do copyDef inside m
  let us := d.levelParams.map mkLevelParam
  let copied ← get
  let value := rawTerm copied d.value
  modify (·.insert n)
  liftCoreM <| addDecl <| .defnDecl { d with name := n ++ `raw, value, all := [n ++ `raw] }
  let add (pf : Expr) : CommandElabM Unit := do
    let ty ← liftCoreM <| Meta.MetaM.run' <| Meta.mkEq (.const (n ++ `raw) us) (.const n us)
    match (← getEnv).toKernelEnv.addDecl (← getOptions) (.thmDecl { name := n ++ `raw_eq, levelParams := d.levelParams, type := ty, value := pf }) with
    | .ok _ => liftCoreM <| addDecl <| .thmDecl { name := n ++ `raw_eq, levelParams := d.levelParams, type := ty, value := pf }
    | .error _ => throwError "this is not a proof"
  -- when a proof inside speaks about one of the definitions, its copy cannot be replaced alone
  try add (← liftCoreM <| Meta.MetaM.run' <| proof copied n us value)
  catch _ => add (← liftCoreM <| Meta.MetaM.run' <| Meta.mkEqRefl (.const n us))

elab "kernel_copy " f:ident : command => do
  let f ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo f
  discard <| (copyDef (fun n => (`Graphiti).isPrefixOf (privateToUserName n)) f).run {}

/-- `kernel_parts f a b` proves `f i = true` for each `a ≤ i < b` alone, as `f.part{i}`.  When different files do this, Lean checks them at the same time. -/
elab "kernel_parts " f:ident a:num b:num : command => do
  for i in [a.getNat:b.getNat] do elabCommand (← `(theorem $(mkIdent (f.getId ++ .mkSimple s!"part{i}")) : $f $(quote i) = true := by decide +kernel))

/-- `kernel_all f n` puts them together: `f.all : ∀ i < n, f i = true`. -/
elab "kernel_all " f:ident n:num : command => do
  let mut all ← `(fun _ h => absurd h (Nat.not_lt_zero _))
  for i in [0:n.getNat] do all ← `(Nat.forall_lt_succ_right.mpr ⟨$all, $(mkIdent (f.getId ++ .mkSimple s!"part{i}"))⟩)
  elabCommand (← `(theorem $(mkIdent (f.getId ++ `all)) : ∀ i < $n, $f i = true := $all))

end Graphiti.Ecp5
