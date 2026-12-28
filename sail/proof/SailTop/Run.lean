/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Machine

/-!
# Run the model up to its next load or store

`run prog t r` follows the tree `t` of the model from the registers `r`.  It gives all answers itself, except those to loads and stores.
`Step` is the definition of what the machine does; `run` is a function, so a proof can compute with it (`run_steps`).
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {A B : Type} {prog : Mem} {r : RegFile}

/-- Where a computation of the model stops. -/
inductive Stop (A : Type) where
  | done (a : A) (r : RegFile)
  | ask (q : DMemReq) (k : Word → SailM A) (r : RegFile)
  | trap
  | stuck

def run (prog : Mem) : SailM A → RegFile → Stop A
  | .pure a, r => .done a r
  | .impure (.error _) _, _ => .stuck
  | .impure (.ok o) k, r => match o, k with
    | .regRead x, k => run prog (k (r x)) r
    | .regWrite x v, k => if x = .mcause then .trap else run prog (k ()) (Function.update r x v)
    | .memRead n s q, k => match access (.memRead n s q) with
      | some a => if a.fetch then run prog (k (a.answer (prog a.req.addr))) r else .ask a.req (fun w => k (a.answer w)) r
      | none => .stuck
    | .memWrite n s q, k => match access (.memWrite n s q) with
      | some a => if a.fetch then run prog (k (a.answer (prog a.req.addr))) r else .ask a.req (fun w => k (a.answer w)) r
      | none => .stuck
    | _, _ => .stuck

/-! ## One computation after the other -/

def Stop.andThen : Stop A → (A → SailM B) → Mem → Stop B
  | .done a r, f, prog => run prog (f a) r
  | .ask q k r, f, _ => .ask q (fun w => (k w).bind f) r
  | .trap, _, _ => .trap
  | .stuck, _, _ => .stuck

theorem run_bind {t : SailM A} {f : A → SailM B} : run prog (t >>= f) r = (run prog t r).andThen f prog := by
  change run prog (t.bind f) r = _
  induction t generalizing r with
  | pure a => rfl
  | impure o k ih =>
    rcases o with e | o
    · rfl
    · cases o <;> simp only [FreeM.bind, run] <;> grind [Stop.andThen]

/-! ## To compute with `run`

`simp [followed]` follows a computation of the model: a step is finished before the next one is looked at. -/

theorem Stop.andThen_congr {s s' : Stop A} {f : A → SailM B} (h : s = s') : s.andThen f prog = s'.andThen f prog := by rw [h]

theorem Stop.andThen_ite {c : Prop} [Decidable c] {s t : Stop A} {f : A → SailM B} :
    (if c then s else t).andThen f prog = if c then s.andThen f prog else t.andThen f prog := by
  split <;> rfl

theorem run_congr {t : SailM A} {r r' : RegFile} (h : r = r') : run prog t r = run prog t r' := by rw [h]

theorem run_assert {b : Bool} {m : String} (h : b = true) : run prog (PreSail.assert b m : SailM Unit) r = .done () r := by
  subst h
  rfl

/-- The answer to an access: at once for a fetch, else the computation waits. -/
def serve (prog : Mem) (r : RegFile) : Option (Access A) → Stop A
  | some a => if a.fetch then .done (a.answer (prog a.req.addr)) r else .ask a.req (fun w => pure (a.answer w)) r
  | none => .stuck

theorem run_memRead {n s q} : run prog (PreSail.sail_mem_read (n := n) (vasize := s) q : SailM _) r = serve prog r (access (.memRead n s q)) := by
  change run prog (.impure (.ok (.memRead n s q)) fun x => .pure x) r = _
  simp only [run, serve]
  cases access (.memRead n s q) <;> rfl

theorem run_memWrite {n s q} : run prog (PreSail.sail_mem_write (n := n) (vasize := s) q : SailM _) r = serve prog r (access (.memWrite n s q)) := by
  change run prog (.impure (.ok (.memWrite n s q)) fun x => .pure x) r = _
  simp only [run, serve]
  cases access (.memWrite n s q) <;> rfl

theorem run_ite {c : Prop} [Decidable c] {t u : SailM A} : run prog (if c then t else u) r = if c then run prog t r else run prog u r := by
  split <;> rfl

variable {E : Type}

/-- After a step of a computation with early return. -/
def orReturn (f : A → SailME E B) : Except (Error exception ⊕ E) A → SailM (Except (Error exception ⊕ E) B)
  | .ok a => ExceptT.run (f a)
  | .error e => pure (.error e)

theorem run_bindE {t : SailME E A} {f : A → SailME E B} :
    run prog (ExceptT.run (t >>= f)) r = (run prog (ExceptT.run t) r).andThen (orReturn f) prog := by
  change run prog ((ExceptT.run t).bind _) r = _
  rw [← run_bind]
  congr
  funext x
  cases x <;> rfl

theorem run_iteE {c : Prop} [Decidable c] {t u : SailME E A} : run prog (ExceptT.run (if c then t else u)) r =
    if c then run prog (ExceptT.run t) r else run prog (ExceptT.run u) r := by
  split <;> rfl

theorem run_liftE {t : SailM A} : run prog (ExceptT.run (monadLift t : SailME E A)) r = (run prog t r).andThen (fun a => pure (.ok a)) prog := by
  rw [← run_bind]
  rfl

open Lean Meta Meta.Simp

/-- The names that are unfolded.  A lemma about one of them is used first, when it is a rule of `simp` before (`↓`). -/
def isModel (n : Name) : Bool := (`LeanRV32I).isPrefixOf n || n == ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.run || n == ``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw || n == ``instruction || n == ``untilFuelM || n == ``untilFuelM.go

/-- Small values that are computed before they are put into the rest: `if` with a known condition, and numbers that go from `Nat` to `Int` and back. -/
def tidy (t : Expr) : MetaM Expr := do
  let small (e : Expr) : Option Expr := match e.getAppFnArgs with
    | (``ite, #[_, c, _, a, b]) =>
      if c.isAppOfArity ``Eq 3 && c.appArg!.isConstOf ``true then
        if c.appFn!.appArg!.isConstOf ``true then some a else if c.appFn!.appArg!.isConstOf ``false then some b else none
      else none
    | (``Int.toNat, #[e]) => match e.getAppFnArgs with
      | (``Nat.cast, #[_, _, n]) | (``IntCast.intCast, #[_, _, n]) | (``Int.ofNat, #[n]) => some n
      | _ => none
    | (``bits_of_virtaddr, #[a]) | (``bits_of_physaddr, #[a]) => if a.isApp && (a.isAppOf ``virtaddr.Virtaddr || a.isAppOf ``physaddr.Physaddr) then some a.appArg! else none
    | _ => none
  Core.transform t (post := fun e => return match small e with | some e' => .visit e' | none => .done e)

/-- The next thing that a term does, when only `let`, `fun`, `match` and names of the model stand in front.  With the proof that it is the same, if it is not by definition. -/
def expose (t : Expr) : SimpM (Option (Expr × Option Expr)) := do
  let t := t.consumeMData.headBeta
  if let .letE _ _ v b _ := t then return some (← tidy (b.instantiate1 v), none)
  if let some m ← matchMatcherApp? t then
    if let .reduced t' ← reduceMatcher? t then return some (t', none)
    for h : i in [0:m.discrs.size] do
      let d := m.discrs[i]
      let r ← simp d
      if r.expr != d then
        let f ← withLocalDeclD `d (← inferType d) fun x => mkLambdaFVars #[x] { m with discrs := m.discrs.set! i x }.toExpr
        return some ((f.beta #[r.expr]), ← r.proof?.mapM fun h => Meta.mkCongrArg f h)
    if m.discrs.all (!·.hasFVar) then
      if let .reduced t' ← withDefault <| reduceMatcher? t then return some (t', none)
    return none
  if let .const n _ := t.getAppFn then
    if isModel n then return (← withDefault <| unfoldDefinition? t).map (·, none)
  return none

def follow (prog r t A : Expr) : SimpM Simp.Step := do
  let t := t.consumeMData.headBeta
  let rfl' (e : Expr) : SimpM Simp.Step := return .visit { expr := e }
  let runOf (t : Expr) (A : Expr := A) := mkApp4 (mkConst ``run) A prog t r
  let by' (n : Name) (xs : Array (Option Expr)) : SimpM Simp.Step := do
    let p ← mkAppOptM n xs
    let some (_, _, e) := (← inferType p).eq? | return .continue
    return .visit { expr := e, proof? := p }
  match t.getAppFnArgs with
  | (``Bind.bind, #[_, _, X, _, x, f]) => by' ``run_bind #[X, A, prog, r, x, f]
  | (``FreeM.bind, #[_, X, _, _, x, f]) => by' ``run_bind #[X, A, prog, r, x, f]
  | (``Pure.pure, #[_, _, _, a]) => rfl' (mkApp3 (mkConst ``Stop.done) A a r)
  | (``FreeM.pure, #[_, _, _, a]) => rfl' (mkApp3 (mkConst ``Stop.done) A a r)
  | (``Sail.ConcurrencyInterfaceV1.PreSail.readReg, #[_, _, _, _, _, x]) => rfl' (mkApp3 (mkConst ``Stop.done) A (.app r x) r)
  | (``Sail.ConcurrencyInterfaceV1.PreSail.writeReg, #[_, _, _, _, _, x, v]) =>
    if x.isConstOf ``Register.mcause then rfl' (mkApp (mkConst ``Stop.trap) A)
    else rfl' (mkApp3 (mkConst ``Stop.done) A (mkConst ``PUnit.unit [1]) (← mkAppM ``Function.update #[r, x, v]))
  | (``Sail.ConcurrencyInterfaceV1.PreSail.assert, #[_, _, _, _, _, b, _]) =>
    let b' ← simp b
    if b'.expr.isConstOf ``Bool.true then
      return .visit { expr := mkApp3 (mkConst ``Stop.done) A (mkConst ``PUnit.unit [1]) r, proof? := mkAppN (mkConst ``run_assert) #[prog, r, b, t.appArg!, ← b'.getProof] }
    else return .continue
  | (``ite, #[_, c, d, a, b]) => by' ``run_ite #[A, prog, r, c, d, a, b]
  | (``ExceptT.run, #[ε, _, _, t']) =>
    let t' := t'.consumeMData.headBeta
    match t'.getAppFnArgs with
    | (``Bind.bind, #[_, _, _, _, x, f]) => by' ``run_bindE #[none, none, prog, r, none, x, f]
    | (``ite, #[_, c, d, a, b]) => by' ``run_iteE #[none, prog, r, none, c, d, a, b]
    | (``MonadLift.monadLift, #[_, _, _, _, x]) | (``MonadLiftT.monadLift, #[_, _, _, _, x]) | (``liftM, #[_, _, _, _, x]) =>
      by' ``run_liftE #[none, prog, r, ε.appArg!, x]
    | (``Pure.pure, #[_, _, _, a]) =>
      let some (E, _) := A.app2? ``Except | return .continue
      rfl' (mkApp3 (mkConst ``Stop.done) A (← mkAppOptM ``Except.ok #[E, none, a]) r)
    | (``Sail.ConcurrencyInterfaceV1.PreSail.PreSailME.throw, args) =>
      let some (E, X) := A.app2? ``Except | return .continue
      let e ← mkAppOptM ``Sum.inr #[mkApp (mkConst ``Error) (mkConst ``LeanRV32I.exception), none, args.back!]
      rfl' (mkApp3 (mkConst ``Stop.done) A (← mkAppOptM ``Except.error #[E, X, e]) r)
    | _ =>
      let some (t'', h) ← expose t' | return .continue
      return .visit { expr := runOf (.app t.appFn! t''), proof? := ← h.mapM fun h => do Meta.mkCongrArg (.lam `t (← inferType t') (runOf (.app t.appFn! (.bvar 0))) .default) h }
  | (``orReturn, #[_, _, _, f, x]) =>
    match x.consumeMData.getAppFnArgs with
    | (``Except.ok, #[_, _, a]) =>
      let some (_, B) := A.app2? ``Except | return .continue
      rfl' (runOf (← mkAppOptM ``ExceptT.run #[none, none, B, ← tidy (Expr.app f a).headBeta]))
    | (``Except.error, #[E, _, e]) =>
      let some (_, B) := A.app2? ``Except | return .continue
      rfl' (mkApp3 (mkConst ``Stop.done) A (← mkAppOptM ``Except.error #[E, B, e]) r)
    | _ => return .continue
  | _ =>
    let some (t', h) ← expose t | return .continue
    return .visit { expr := runOf t', proof? := ← h.mapM fun h => do Meta.mkCongrArg (.lam `t (← inferType t) (runOf (.bvar 0)) .default) h }

/-- `simp` never looks into the rest of a computation: when nothing more can be done, the result is final. -/
simproc_decl followed (run _ _ _) := fun e => do
  let_expr run A prog t r := e | return .continue
  match ← follow prog r t A with
  | .continue _ =>
    let r' ← simp r
    if r'.expr == r then return .done { expr := e }
    return .visit { expr := mkApp4 (mkConst ``run) A prog t r'.expr, proof? := r'.proof?.map fun h => mkAppN (mkConst ``run_congr) #[A, prog, t, r, r'.expr, h] }
  | s => return s

simproc_decl after (Stop.andThen _ _ _) := fun e => do
  let_expr Stop.andThen A B s f prog := e | return .continue
  let s' ← simp s
  let next (s : Expr) := mkApp5 (mkConst ``Stop.andThen) A B s f prog
  let p ← match s'.proof? with
    | some h => pure <| mkAppN (mkConst ``Stop.andThen_congr) #[A, B, prog, s, s'.expr, f, h]
    | none => mkEqRefl e
  match_expr s'.expr with
  | Stop.done _ a r => return .visit { expr := mkApp4 (mkConst ``run) B prog (← tidy (f.beta #[a])) r, proof? := p }
  | Stop.trap _ => return .done { expr := mkApp (mkConst ``Stop.trap) B, proof? := p }
  | Stop.stuck _ => return .done { expr := mkApp (mkConst ``Stop.stuck) B, proof? := p }
  | Stop.ask _ q k r =>
    let k' ← withLocalDeclD `w (mkConst ``Word) fun w => do mkLambdaFVars #[w] (← mkAppM ``FreeM.bind #[k.beta #[w], f])
    return .visit { expr := mkApp4 (mkConst ``Stop.ask) B q k' r, proof? := p }
  | ite _ c d a b =>
    let h ← mkAppOptM ``Stop.andThen_ite #[A, B, prog, c, d, a, b, f]
    return .visit { expr := ← mkAppOptM ``ite #[none, c, d, next a, next b], proof? := ← mkEqTrans p h }
  | _ => return .done { expr := next s'.expr, proof? := p }

theorem ask_congr {q q' : DMemReq} {k : Word → SailM A} {r r' : RegFile} (hq : q = q') (hr : r = r') : Stop.ask q k r = Stop.ask q' k r' := by rw [hq, hr]

/-- The rest of a computation that waits is not simplified. -/
simproc_decl waits (Stop.ask _ _ _) := fun e => do
  let_expr Stop.ask A q k r := e | return .continue
  let q' ← simp q
  let r' ← simp r
  return .done { expr := mkApp4 (mkConst ``Stop.ask) A q'.expr k r'.expr, proof? := mkAppN (mkConst ``ask_congr) #[A, q, q'.expr, k, r, r'.expr, ← q'.getProof, ← r'.getProof] }

def evaluate (e : Expr) : SimpM Simp.Step := do
  if e.hasFVar || e.hasMVar then return .continue
  let v ← withDefault <| whnf e
  if v.isConstOf ``true || v.isConstOf ``false then return .done { expr := v } else return .continue

/-- Compare two constants. -/
simproc_decl constants (_ == _) := evaluate
simproc_decl constants' (_ != _) := evaluate

/-- Follow a computation of the model, with these facts. -/
macro "follow" "[" l:(Lean.Parser.Tactic.simpStar <|> Lean.Parser.Tactic.simpLemma),* "]" at':(Lean.Parser.Tactic.location)? : tactic => do
  let l : Syntax.TSepArray [``Parser.Tactic.simpStar, ``Parser.Tactic.simpErase, ``Parser.Tactic.simpLemma] "," := ⟨l.elemsAndSeps⟩
  `(tactic| simp [↓followed, ↓after, ↓waits, ↓constants, ↓constants', orReturn, ↓run_memRead, ↓run_memWrite, serve, access, $l,*] $[$at']?)

end Graphiti.AtomicActions.Rv32.SailTop
