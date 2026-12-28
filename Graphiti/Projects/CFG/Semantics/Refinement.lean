/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Correct

/-!
# Simulation proofs for concrete modules

`refines_of_simulation` states a refinement as one obligation for each port and each internal rule of the
implementation.  The types of the ports are matched syntactically, so that there are no casts.  `simulation φ` applies
it to two modules whose ports and rules are given explicitly.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

open RewriteHigh'

/-! ### Evaluating the two sides -/

theorem refines_of_build {ε ε' : Env String DFGandCFG} {e e' S S'} {m : Module String S} {m' : Module String S'}
    (h : ExprLow.build_module' ε e = some ⟨S, m⟩) (h' : ExprLow.build_module' ε' e' = some ⟨S', m'⟩) (hr : m ⊑ m') :
    [e| e, ε ] ⊑ [e| e', ε' ] := by
  have : ExprLow.build_module ε e = ⟨S, m⟩ := by simp [ExprLow.build_module, h]
  have : ExprLow.build_module ε' e' = ⟨S', m'⟩ := by simp [ExprLow.build_module, h']
  simp only [ExprLow.build_module_expr]
  grind

theorem refines_built {ε ε' : Env String DFGandCFG} {e e' S S'} {m : Module String S} {m' : Module String S'}
    (h : ExprLow.build_module' ε e = some ⟨S, m⟩) (h' : ExprLow.build_module' ε' e' = some ⟨S', m'⟩)
    (hr : [e| e, ε ] ⊑ [e| e', ε' ]) : m ⊑ m' := by
  have : ExprLow.build_module ε e = ⟨S, m⟩ := by simp [ExprLow.build_module, h]
  have : ExprLow.build_module ε' e' = ⟨S', m'⟩ := by simp [ExprLow.build_module, h']
  simp only [ExprLow.build_module_expr] at hr
  grind

/-- Soundness from the modules that the two sides evaluate to. -/
theorem Sound.of_build {ge} {rw : RewriteHigh String DFGandCFG} (hl : ∀ l n, (lhsLow rw l n).locally_wf)
    (h : ∀ v n, rw.predicate v → (lhsLow rw (v.map (·.type)) n).well_formed (sem ge) →
      (rhsLow rw (v.map (·.type)) n).well_formed (sem ge) ∧ (rhsLow rw (v.map (·.type)) n).well_typed (sem ge) ∧
      ∃ (I S : Type) (imod : Module String I) (smod : Module String S),
        (rhsLow rw (v.map (·.type)) n).build_module' (sem ge) = some ⟨I, imod⟩ ∧
        (lhsLow rw (v.map (·.type)) n).build_module' (sem ge) = some ⟨S, smod⟩ ∧ imod ⊑ smod) : Sound ge rw where
  locally_wf := hl
  sound v n hp hwf := by
    obtain ⟨h₁, h₂, I, S, imod, smod, hi, hs, hr⟩ := h v n hp hwf
    exact ⟨h₁, h₂, refines_of_build hi hs hr⟩

/-- The modules that the two sides of a sound rewrite evaluate to refine each other. -/
theorem Sound.built {ge} {rw : RewriteHigh String DFGandCFG} (h : Sound ge rw) v n {I S : Type} {imod : Module String I}
    {smod : Module String S} (hp : rw.predicate v) (hwf : (lhsLow rw (v.map (·.type)) n).well_formed (sem ge))
    (hi : (rhsLow rw (v.map (·.type)) n).build_module' (sem ge) = some ⟨I, imod⟩)
    (hs : (lhsLow rw (v.map (·.type)) n).build_module' (sem ge) = some ⟨S, smod⟩) : imod ⊑ smod :=
  refines_built hi hs (h.sound v n hp hwf).2.2

/-- Evaluate the lowering of a literal graph. -/
macro "cfg_lower" ds:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  (dsimp -failIfUnchanged [lhsLow, rhsLow, drunfold_defs, toString, reduceAssocListfind?, reduceListPartition] $[$ds]?
   simp only [← ExprHigh.lower_TR_eq_lower, Vector.getElem_map] $[$ds]?
   dsimp -failIfUnchanged [reduceExprHighLower, reduceExprHighLowerProdTR, reduceExprHighLowerConnTR] $[$ds]?
   dsimp -failIfUnchanged [ExprHigh.uncurry] $[$ds]?))

/-- Look up the meaning of the nodes.  The arguments are facts about the nodes, which are used first. -/
macro "cfg_sem" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" ds:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  (simp -failIfUnchanged only [$hs,*] $[$ds]?
   simp -failIfUnchanged only [sem, Component.sem, RW.sem, Instruction.sem, Instruction.wellFormed,
     Instruction.successors, $hs,*, decide_true, ite_true] $[$ds]?))

/-- Compute the ports of the renamed modules. -/
macro "cfg_ports" : tactic => `(tactic|
  (dsimp -failIfUnchanged [drcomponents]
   dsimp -failIfUnchanged [Module.renamePorts, Module.mapPorts2, Module.mapOutputPorts, Module.mapInputPorts,
     Module.toModuleInterface]
   simp -failIfUnchanged (disch := decide) only [AssocList.bijectivePortRenaming_invert]
   dsimp -failIfUnchanged [reduceAssocListfind?, Ty.denote, toString]))

theorem build_connect {ε : Env String DFGandCFG} {e c S} {m m' : Module String S}
    (h : ExprLow.build_module' ε e = some ⟨S, m⟩) (h' : m.connect' c.output c.input = m') :
    ExprLow.build_module' ε (.connect c e) = some ⟨S, m'⟩ := by
  simp [ExprLow.build_module', h, h']

/-- Evaluate a graph to a module.  The connections are added one after the other to a module that is already reduced. -/
macro "cfg_build" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (repeat (refine build_connect (m := ?_) ?_ ?_; rotate_left)
   next =>
     dsimp -failIfUnchanged [ExprLow.build_module', toString]
     cfg_sem [$hs,*]
     dsimp -failIfUnchanged
     dsimp -failIfUnchanged [Module.renamePorts, Module.mapPorts2, Module.mapOutputPorts, Module.mapInputPorts, reduceAssocListfind?]
     simp -failIfUnchanged (disch := decide) only [AssocList.bijectivePortRenaming_invert]
     dsimp -failIfUnchanged [Module.product]
     dsimp -failIfUnchanged
     dsimp -failIfUnchanged [drcomponents]
     dsimp -failIfUnchanged [PortMap.getIO, reduceAssocListfind?]
     dsimp -failIfUnchanged [toString, drcomponents, Ty.denote, NatModule.Named]
     rfl
   all_goals
     try
       dsimp only [Module.connect']
       dsimp -failIfUnchanged only [reduceEraseAll, AssocList.append]
       dsimp -failIfUnchanged [PortMap.getIO, reduceAssocListfind?]
       try unfold Module.connect''
       dsimp -failIfUnchanged
       rfl))

macro "cfg_well_formed" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (dsimp [ExprLow.well_formed]
   cfg_sem [$hs,*]
   simp [drcomponents, AssocList.keysList]
   try decide))

macro "cfg_well_typed" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  first
  | trivial
  | (refine Typed.well_typed (ins := ?_) (outs := ?_) ?_
     rotate_left 2
     repeat (refine Typed.connect (ins := ?_) (outs := ?_) (T := ?_) ?_ ?_ ?_ ?_ ?_; rotate_left 3)
     refine Typed.mk ?_ ?_
     next => simp [ExprLow.well_typed]
     next =>
       dsimp only [ExprLow.build_module_interface]
       cfg_sem [$hs,*]
       cfg_ports
       try rfl
     -- Each goal determines ports that occur in the next goals, so they are evaluated one after the other.
     all_goals
       try dsimp only [reduceAssocListfind?, reduceEraseAll, AssocList.append]
       try rfl))

set_option hygiene false in
/-- Start the soundness proof of the rewrite `rw` with `n` parameters.  `hp` is the predicate of the rewrite and `hwf` states
that the left-hand side is well-formed. -/
macro "cfg_rewrite" rw:ident n:term:max : tactic => `(tactic|
  (refine .of_build (fun _ _ => rfl) ?_
   intro (v : Vector _ $n) n hp hwf
   dsimp only [$rw:ident] at hp hwf ⊢
   cfg_lower at hp hwf ⊢))

/-- Evaluate both sides of a rewrite, which leaves the refinement of the resulting modules. -/
macro "cfg_eval" "[" hs:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic|
  (refine ⟨?wf, ?wt, ?I, ?S, ?im, ?sm, ?hi, ?hs, ?_⟩
   case hi => cfg_build [List.length_cons, List.length_nil, $hs,*]
   case hs => cfg_build [List.length_cons, List.length_nil, $hs,*]
   case wf => cfg_well_formed [List.length_cons, List.length_nil, $hs,*]
   case wt => cfg_well_typed [List.length_cons, List.length_nil, $hs,*]))

/-! ### Simulations -/

section Simulation

variable {I S : Type} {imod : Module String I} {smod : Module String S}

/-- A port of the implementation is simulated by the port of the specification with the same name. -/
def SimulatesPort (ports : PortMap String (RelIO S)) (step : (S → S → Prop) → S → S → Prop) (φ : I → S → Prop)
    (p : InternalPort String × RelIO I) : Prop :=
  ∃ r, ports.find? p.1 = some ⟨p.2.1, r⟩ ∧ ∀ s t v s', φ s t → p.2.2 s v s' → ∃ t', step (r · v ·) t t' ∧ φ s' t'

theorem SimulatesPort.types {iports : PortMap String (RelIO I)} {sports : PortMap String (RelIO S)} {step φ}
    (h : ∀ p ∈ iports.toList, SimulatesPort sports step φ p) (hk : sports.keysList ⊆ iports.keysList) (ident) :
    (iports.mapVal fun _ => Sigma.fst).find? ident = (sports.mapVal fun _ => Sigma.fst).find? ident := by
  rw [AssocList.find?_mapVal, AssocList.find?_mapVal]
  cases hi : iports.find? ident with
  | some r =>
    obtain ⟨r', h', -⟩ := h _ (AssocList.find?_in_toList hi)
    rw [h']; rfl
  | none =>
    cases hs : sports.find? ident with
    | none => rfl
    | some r => grind [AssocList.keysList_find?_isSome_iff]

/-- A step of the port of the implementation is simulated by the specification, up to the cast of the value. -/
theorem SimulatesPort.getIO {iports : PortMap String (RelIO I)} {sports : PortMap String (RelIO S)} {step φ}
    (h : ∀ p ∈ iports.toList, SimulatesPort sports step φ p) {ident s t v s'}
    (e : (iports.getIO ident).1 = (sports.getIO ident).1) (hφ : φ s t) (hs : (iports.getIO ident).2 s v s') :
    ∃ t', step ((sports.getIO ident).2 · (e.mp v) ·) t t' ∧ φ s' t' := by
  cases hi : iports.find? ident with
  | none =>
    have : iports.getIO ident = ⟨PUnit, fun _ _ _ => False⟩ := by unfold PortMap.getIO; rw [hi]; rfl
    generalize iports.getIO ident = R at *
    subst this; contradiction
  | some r =>
    obtain ⟨r', h', h⟩ := h _ (AssocList.find?_in_toList hi)
    have h₁ : iports.getIO ident = r := by unfold PortMap.getIO; rw [hi]; rfl
    have h₂ : sports.getIO ident = ⟨r.1, r'⟩ := by unfold PortMap.getIO; rw [h']; rfl
    generalize iports.getIO ident = R at *
    generalize sports.getIO ident = R' at *
    subst h₁ h₂
    exact h _ _ _ _ hφ hs

/-- Run the rules of a specification in the order given by the indices `ks`. -/
def Runs {S : Type} (rules : List (S → S → Prop)) : List Nat → S → S → Prop
  | [], s, t => s = t
  | k :: ks, s, t => ∃ m, (rules[k]?.getD fun _ _ => False) s m ∧ Runs rules ks m t

theorem Runs.existSR {S : Type} {rules : List (S → S → Prop)} {ks} {s t : S} (h : Runs rules ks s t) :
    existSR rules s t := by
  induction ks generalizing s with
  | nil => exact h ▸ .done _
  | cons k ks ih =>
    obtain ⟨m, h, h'⟩ := h
    cases hk : rules[k]? <;> simp only [hk, Option.getD_none, Option.getD_some] at h
    exact .step _ m _ _ (List.mem_of_getElem? hk) h (ih h')

theorem existSR_of_run {St : Type} {rules : List (St → St → Prop)} {q q'} (ks)
    (h : ∃ m, Runs rules ks q m ∧ m = q') : existSR rules q q' := by grind [Runs.existSR]

/-- The `i`-th rule of the implementation is simulated by the `i`-th schedule. -/
def SimulatesRules (srules : List (S → S → Prop)) (φ : I → S → Prop) : List (I → I → Prop) → List (List Nat) → Prop
  | [], _ => True
  | rule :: rules, ks =>
    (∀ s t s', φ s t → rule s s' → ∃ t', Runs srules (ks.headD []) t t' ∧ φ s' t') ∧ SimulatesRules srules φ rules ks.tail

theorem SimulatesRules.step {srules : List (S → S → Prop)} {φ : I → S → Prop} {rules ks}
    (h : SimulatesRules srules φ rules ks) :
    ∀ rule ∈ rules, ∀ s t s', φ s t → rule s s' → ∃ t', existSR srules t t' ∧ φ s' t' := by
  induction rules generalizing ks with
  | nil => simp
  | cons rule rules ih =>
    simp only [List.forall_mem_cons]
    exact ⟨fun s t s' hφ hs => (h.1 s t s' hφ hs).imp fun _ h => ⟨h.1.existSR, h.2⟩, ih h.2⟩

theorem SimulatesPort.mono {ports : PortMap String (RelIO S)} {step step' : (S → S → Prop) → S → S → Prop}
    {φ : I → S → Prop} {p} (h : SimulatesPort ports step φ p) (hs : ∀ r t t', step r t t' → step' r t t') :
    SimulatesPort ports step' φ p := by
  obtain ⟨r, hr, h⟩ := h
  exact ⟨r, hr, by grind⟩

/-- A forward simulation where the specification can take any number of steps after an input and before an output. -/
theorem refines_of_existSR (φ : I → S → Prop) (hinit : ∀ s, imod.init_state s → ∃ t, smod.init_state t ∧ φ s t)
    (hins : smod.inputs.keysList ⊆ imod.inputs.keysList) (houts : smod.outputs.keysList ⊆ imod.outputs.keysList)
    (hin : ∀ p ∈ imod.inputs.toList,
      SimulatesPort smod.inputs (fun r t t' => ∃ m, r t m ∧ existSR smod.internals m t') φ p)
    (hout : ∀ p ∈ imod.outputs.toList,
      SimulatesPort smod.outputs (fun r t t' => ∃ m, existSR smod.internals t m ∧ r m t') φ p)
    (hint : ∀ rule ∈ imod.internals, ∀ s t s', φ s t → rule s s' → ∃ t', existSR smod.internals t t' ∧ φ s' t') :
    imod ⊑ smod := by
  have : MatchInterface imod smod :=
    MatchInterface_simpler_iff.mpr fun ident => ⟨SimulatesPort.types hin hins ident, SimulatesPort.types hout houts ident⟩
  refine ⟨this, φ, fun s t hφ => ⟨fun ident s' v h => ?_, fun ident s' v h => ?_,
    fun rule s' hr h => hint _ hr _ _ _ hφ h⟩, hinit⟩
  · obtain ⟨t', ⟨m, h₁, h₂⟩, h₃⟩ := SimulatesPort.getIO hin (this.input_types ident) hφ h
    exact ⟨m, t', h₁, h₂, h₃⟩
  · obtain ⟨t', ⟨m, h₁, h₂⟩, h₃⟩ := SimulatesPort.getIO hout (this.output_types ident) hφ h
    exact ⟨m, t', h₁, h₂, h₃⟩

/-- A simulation where the specification only runs its rules before an output.  `R` describes these runs. -/
theorem refines_of_lazy (φ : I → S → Prop) (R : S → S → Prop) (hR : ∀ q q', R q q' → existSR smod.internals q q')
    (hinit : ∀ s, imod.init_state s → ∃ q, smod.init_state q ∧ φ s q)
    (hins : smod.inputs.keysList ⊆ imod.inputs.keysList) (houts : smod.outputs.keysList ⊆ imod.outputs.keysList)
    (hin : ∀ p ∈ imod.inputs.toList, SimulatesPort smod.inputs (fun r => r) φ p)
    (hout : ∀ p ∈ imod.outputs.toList, SimulatesPort smod.outputs (fun r q q' => ∃ m, R q m ∧ r m q') φ p)
    (hint : ∀ rule ∈ imod.internals, ∀ s q s', φ s q → rule s s' → φ s' q) : imod ⊑ smod :=
  refines_of_existSR φ hinit hins houts (fun p hp => (hin p hp).mono fun _ _ q' h => ⟨q', h, .done _⟩)
    (fun p hp => (hout p hp).mono (by grind)) fun rule hr s q s' hφ h => ⟨q, .done _, hint rule hr s q s' hφ h⟩

/--
A forward simulation.  The specification runs the rules `after m` after each input that leads to the state `m`, the rules
`before t` before each output in the state `t`, and the `i`-th element of `inner` when the implementation takes the
`i`-th internal rule.
-/
theorem refines_of_simulation (φ : I → S → Prop) (after before : S → List Nat) (inner : List (List Nat))
    (hinit : ∀ s, imod.init_state s → ∃ t, smod.init_state t ∧ φ s t)
    (hins : smod.inputs.keysList ⊆ imod.inputs.keysList) (houts : smod.outputs.keysList ⊆ imod.outputs.keysList)
    (hin : ∀ p ∈ imod.inputs.toList,
      SimulatesPort smod.inputs (fun r t t' => ∃ m, r t m ∧ Runs smod.internals (after m) m t') φ p)
    (hout : ∀ p ∈ imod.outputs.toList,
      SimulatesPort smod.outputs (fun r t t' => ∃ m, Runs smod.internals (before t) t m ∧ r m t') φ p)
    (hint : SimulatesRules smod.internals φ imod.internals inner) : imod ⊑ smod :=
  refines_of_existSR φ hinit hins houts (fun p hp => (hin p hp).mono (by grind [Runs.existSR]))
    (fun p hp => (hout p hp).mono (by grind [Runs.existSR])) hint.step

/--
The implementation does not refine the specification if it can produce an output `o` after an input `i`, but an
invariant of the specification rules this out.
-/
theorem not_refines_of_invariant (P : S → Prop) {i o : InternalPort String} {ks} {s₀ s₁ s₂ s₃ : I} {v w}
    (hinit : ∀ t, smod.init_state t → P t) (hin : ∀ t v t', P t → (smod.inputs.getIO i).2 t v t' → P t')
    (hint : ∀ rule ∈ smod.internals, ∀ t t', P t → rule t t' → P t')
    (hout : ∀ t v t', P t → ¬ (smod.outputs.getIO o).2 t v t')
    (h₀ : imod.init_state s₀) (h₁ : (imod.inputs.getIO i).2 s₀ v s₁) (h₂ : Runs imod.internals ks s₁ s₂)
    (h₃ : (imod.outputs.getIO o).2 s₂ w s₃) : ¬ imod ⊑ smod := by
  rintro ⟨mm, φ, href, hi⟩
  have hsr {t t'} (h : existSR smod.internals t t') (hP : P t) : P t' := by induction h <;> grind
  obtain ⟨t₀, ht₀, hφ₀⟩ := hi _ h₀
  obtain ⟨m, t₁, hm, hsr₁, hφ₁⟩ := (href _ _ hφ₀).inputs _ _ _ h₁
  have hP₁ := hsr hsr₁ (hin _ _ _ (hinit _ ht₀) hm)
  obtain ⟨t₂, hφ₂, hP₂⟩ : ∃ t₂, φ s₂ t₂ ∧ P t₂ := by
    clear h₁ hφ₀ hm hsr₁
    induction ks generalizing s₁ t₁ with
    | nil => exact ⟨t₁, h₂ ▸ hφ₁, hP₁⟩
    | cons k ks ih =>
      obtain ⟨m, h, h'⟩ := h₂
      cases hk : imod.internals[k]? <;> simp only [hk, Option.getD_none, Option.getD_some] at h
      obtain ⟨t', ht', hφ'⟩ := (href _ _ hφ₁).internals _ _ (List.mem_of_getElem? hk) h
      exact ih h' _ hφ' (hsr ht' hP₁)
  obtain ⟨_, _, hsr₂, ho, -⟩ := (href _ _ hφ₂).outputs _ _ _ h₃
  exact hout _ _ _ (hsr hsr₂ hP₂) ho

end Simulation

theorem forall_lt_succ {n : Nat} {p : Nat → Prop} : (∀ k < n + 1, p k) ↔ p n ∧ ∀ k < n, p k := by grind

/-- The two sides have the same ports. -/
macro "simulation_ports" : tactic => `(tactic| first | (simp [AssocList.keysList]; done) | exact fun _ h => h)

/-!
The specification runs one rule at a time.  The rest of the run is hidden in the predicate `Q` while `simp` computes the
state after the rule, so the cost is linear in the length of the schedule.
-/

section Run

variable {S : Type} {rules : List (S → S → Prop)} {P : S → Prop}

/-- `Q` holds if `P` holds after the rest of the run.  This is a structure, so that `simp` does not look into it. -/
structure Rest (P Q : S → Prop) : Prop where
  intro : ∀ m, P m → Q m

theorem run_input {r : S → Prop} {after : S → List Nat}
    (h : ∀ Q : S → Prop, Rest (fun m => ∃ t, Runs rules (after m) m t ∧ P t) Q → ∃ m, r m ∧ Q m) :
    ∃ t, (∃ m, r m ∧ Runs rules (after m) m t) ∧ P t := by
  obtain ⟨m, hr, t, h₁, h₂⟩ := h _ ⟨fun _ h => h⟩
  exact ⟨t, ⟨m, hr, h₁⟩, h₂⟩

theorem run_output {r : S → S → Prop} {ks s} (h : ∃ m, Runs rules ks s m ∧ ∃ t, r m t ∧ P t) :
    ∃ t, (∃ m, Runs rules ks s m ∧ r m t) ∧ P t := by grind

theorem run_cons {k ks s}
    (h : ∀ Q : S → Prop, Rest (fun m => ∃ t, Runs rules ks m t ∧ P t) Q →
      ∃ m, (rules[k]?.getD fun _ _ => False) s m ∧ Q m) : ∃ t, Runs rules (k :: ks) s t ∧ P t := by
  obtain ⟨m, hr, t, h₁, h₂⟩ := h _ ⟨fun _ h => h⟩
  exact ⟨t, ⟨m, hr, h₁⟩, h₂⟩

theorem run_nil {s} (h : P s) : ∃ t, Runs rules [] s t ∧ P t := ⟨s, rfl, h⟩

end Run

/-- Compute the next state of the specification.  This is much faster than `simp` for a state with many queues. -/
macro "simulation_next" : tactic => `(tactic|
  simp only [*, Option.some.injEq, Prod.mk.injEq, Prod.exists, exists_and_left, exists_and_right, exists_eq_left,
    exists_eq_right, exists_eq_left', exists_eq_right', and_assoc, List.cons.injEq, List.concat_eq_append, List.nil_append,
    List.cons_append])

/-- Run the schedule of the specification, as long as every rule has a single result. -/
macro "simulation_run" : tactic => `(tactic|
  (try
     with_reducible refine run_input fun Q hQ => ?_
     first
     | simulation_next; refine hQ.intro _ ?_
     | simp; refine hQ.intro _ ?_
     | simp [*]; refine hQ.intro _ ?_
     clear hQ Q
   try with_reducible refine run_output ?_
   repeat
     refine run_cons fun Q hQ => ?_
     dsimp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
     first
     | simulation_next; refine hQ.intro _ ?_
     | simp; refine hQ.intro _ ?_
     | simp [*]; refine hQ.intro _ ?_
     clear hQ Q
   try refine run_nil ?_))

/-- Unfold the relation and the step, and compute what the specification does.  The arguments are the states. -/
macro "simulation_step" "(" xs:ident* ")" : tactic => `(tactic|
  (dsimp -failIfUnchanged only [List.headD_cons, List.headD_nil, List.tail_cons, List.tail_nil, Module.liftL,
     Module.liftR]
   simp -failIfUnchanged only [forall_true_left, cast_eq, not_true_eq_false, false_imp_iff, and_true]
   intro $[$xs]* hφ
   try intro h
   try casesm* _ × _
   try simp at hφ
   try simp [List.length_eq_one_iff, List.length_eq_two, List.length_eq_three, List.head?_eq_some_iff,
     forall_lt_succ] at h
   try casesm* _ ∧ _, ∃ _, _
   subst_vars
   simulation_run
   try simp [Runs, List.length_eq_one_iff, List.length_eq_two, List.length_eq_three, List.head?_eq_some_iff,
     forall_lt_succ]))

/--
Prove `imod ⊑ smod` with the simulation relation `φ`.  This leaves one goal for the initial state, one for each input,
one for each output and one for each internal rule of `imod`.  If `φ` is a `simp` lemma, then it is unfolded.  The
optional arguments are the schedules of `refines_of_simulation`, which are empty by default.
-/
syntax "simulation" term:max (" after " term:max)? (" before " term:max)? (" inner " term:max)? : tactic

macro_rules
  | `(tactic| simulation $φ $[after $a]? $[before $b]? $[inner $c]?) => do
    let a := a.getD (← `(fun _ => []))
    let b := b.getD (← `(fun _ => []))
    let c := c.getD (← `([]))
    `(tactic|
      (refine refines_of_simulation $φ $a $b $c ?init (by simulation_ports) (by simulation_ports) ?hin ?hout ?hint
       case' init => try simp
       case' hin =>
         dsimp only [AssocList.toList]
         repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.mpr ⟨⟨_, rfl, ?_⟩, ?_⟩
         all_goals simulation_step (s t v s')
       case' hout =>
         dsimp only [AssocList.toList]
         repeat' first | exact List.forall_mem_nil _ | refine List.forall_mem_cons.mpr ⟨⟨_, rfl, ?_⟩, ?_⟩
         all_goals simulation_step (s t v s')
       case' hint =>
         dsimp -failIfUnchanged only [List.map_nil, List.append_nil]
         repeat' first | exact trivial | refine And.intro ?_ ?_
         all_goals simulation_step (s t s')))

/-- Close the goals of a simulation about queues. -/
macro "simulation_simp" "[" hs:Lean.Parser.Tactic.grindParam,* "]" : tactic => `(tactic|
  ((try simp_all [← List.append_assoc]) <;> grind [$hs,*]))

open NatModule in
/-- The `branch` removes the oldest value with the condition `b`, if the conditions `cs` belong to the values `vs`. -/
theorem branchPop_flatMap {α β γ} {t : α → Bool} {f' : α → β} {e : α → γ} {b vs cs x vs' cs' ds ws}
    (h : branchPop b vs cs = some (x, vs', cs')) (hc : cs ++ ds = vs.map t ++ ws) :
    cs' ++ ds = vs'.map t ++ ws ∧
    vs.flatMap (fun x => if t x then [f' x] else []) =
      (if b then [f' x] else []) ++ vs'.flatMap (fun x => if t x then [f' x] else []) ∧
    vs.flatMap (fun x => if t x then [] else [e x]) =
      (if b then [] else [e x]) ++ vs'.flatMap (fun x => if t x then [] else [e x]) := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> grind [Option.map_eq_some_iff]

open NatModule in
/-- `branchPop` on conditions that are computed from the values themselves removes the oldest value with condition `b`. -/
theorem branchPop_sorted {T} {p : T → Bool} {b : Bool} {vs vs' ws : List T} {cs cs' ds : List Bool} {x : T}
    (h : branchPop b vs cs = some (x, vs', cs')) (hc : cs ++ ds = vs.map p ++ ws.map p) :
    cs' ++ ds = vs'.map p ++ ws.map p ∧
    (b = true → vs.filter p ++ ws.filter p = x :: (vs'.filter p ++ ws.filter p) ∧
      vs.filter (!p ·) = vs'.filter (!p ·)) ∧
    (b = false → vs.filter (!p ·) ++ ws.filter (!p ·) = x :: (vs'.filter (!p ·) ++ ws.filter (!p ·)) ∧
      vs.filter p = vs'.filter p) := by
  fun_induction branchPop b vs cs generalizing vs' cs' <;> grind [Option.map_eq_some_iff]

end Graphiti.CFG
