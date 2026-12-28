/-
Copyright (c) 2024-2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Lean
public import Qq

public import Graphiti.Core.Simp
public import Graphiti.Core.TreeMap.Lemmas
public import Graphiti.Core.Tactic
public import Graphiti.Core.BasicLemmas

@[expose] public section

namespace Graphiti

/--
State that there exists zero or more internal rule executions to reach a final
state from an initial state.
-/
inductive existSR {S : Type _} (rules : List (S → S → Prop)) : S → S → Prop where
| done : ∀ init, existSR rules init init
| step : ∀ init mid final rule,
    rule ∈ rules →
    rule init mid →
    existSR rules mid final →
    existSR rules init final

/-- Input/Output relation --/
@[simp] abbrev RelIO (S : Type _) := Σ T : Type, S → T → S → Prop

/-- Internal relation --/
@[simp] abbrev RelInt (S : Type _) := S → S → Prop

/--
`Module` definition, which is our definition of circuit semantics.  It can have inputs and outputs, which are maps from
`Ident` to transition rules accept or return a value.

One might think to merge inputs and outputs into a single field, because they essentially have the same form.  In most
cases, they are symmetric too, so this would make proofs much simpler.  However, they are actually asymmetric in the
definition of refinement, where inputs can be followed by internal steps, but outputs cannot.  This makes it possible to
connect an output to an input, because it is guaranteed that there won't be any intermediate internal steps that have to
be executed in between the output rule and input rule execution.
-/
@[ext]
structure Module (Ident : Type _) [Key Ident] (S : Type _) where
  inputs : PortMap Ident (RelIO S)
  outputs : PortMap Ident (RelIO S)
  internals : List (RelInt S) := []
  init_state : S → Prop
deriving Inhabited

-- mklenses Module
-- open Module.l

namespace Module

/--
The empty module, which should also be the `default` module.
-/
@[drunfold] def empty {Ident : Type _} [Key Ident] S : Module Ident S :=
  {
    inputs := ∅,
    outputs := ∅,
    internals:= ∅,
    init_state := λ _ => True,
  }

theorem empty_is_default {Ident S} [Key Ident] : @empty Ident _ S = default := Eq.refl _

section

universe i

variable {Ident : Type i}
variable [Key Ident] [DecidableEq Ident]

@[drunfold] def liftL {S S' : Type _} (x : RelIO S) : RelIO (S × S') :=
  ⟨ x.1, λ (a,b) ret (a',b') => x.2 a ret a' ∧ b = b' ⟩

@[drunfold] def liftR {S S'} (x : RelIO S') : RelIO (S × S') :=
  ⟨ x.1, λ (a,b) ret (a',b') => x.2 b ret b' ∧ a = a' ⟩

@[drunfold] def liftL' {S S'} (x : RelInt S) : RelInt (S × S') :=
  λ (a,b) (a',b') => x a a' ∧ b = b'

@[drunfold] def liftR' {S S'} (x : RelInt S') : RelInt (S × S'):=
  λ (a,b) (a',b') => x b b' ∧ a = a'

def EqExt {S} (m₁ m₂ : Module Ident S) : Prop :=
  m₁.inputs = m₂.inputs
  ∧ m₁.outputs = m₂.outputs
  ∧ m₁.internals.Perm m₂.internals
  ∧ (∀ i, m₁.init_state i ↔ m₂.init_state i)

theorem EqExt.symm {S} (m₁ m₂ : Module Ident S) :
  m₁.EqExt m₂ → m₂.EqExt m₁ := by
  unfold EqExt; intros; simp [*, List.Perm.symm]

def connect'' {Ti To S} (ruleO : S → To → S → Prop) (ruleI : S → Ti → S → Prop) : RelInt S :=
  (λ st st' =>
     (∀ wf : To = Ti,
       ∃ consumed_output output, ruleO st output consumed_output
         -- ∧ int consumed_output consumed_input
         ∧ ruleI consumed_output (wf.mp output) st')
     ∧ (∀ nwf : To ≠ Ti, False))

/--
`connect'` will produce a new rule that fuses an input with an output, with a
precondition that the input and output type must match.
-/
@[drunfold] def connect' {S : Type _} (mod : Module Ident S) (o i : InternalPort Ident) : Module Ident S :=
  {
    inputs := mod.inputs.erase i,
    outputs :=  mod.outputs.erase o,
    internals := connect'' (mod.outputs.getIO o).2 (mod.inputs.getIO i).2 :: mod.internals,
    init_state := mod.init_state,
  }

theorem connect''_congr {C : Type _} {o i o' i' : RelIO C} (ho : o = o') (hi : i = i') :
    connect'' o.2 i.2 = connect'' o'.2 i'.2 := by subst ho hi; rfl

theorem connect''_dep_rw {C : Type} {x y x' y' : RelIO C} (h : x' = x := by simp; rfl) (h' : y' = y := by simp; rfl) :
    @Module.connect'' y.1 x.1 C x.2 y.2 = @Module.connect'' y'.1 x'.1 C x'.2 y'.2 := by
  intros; subst_vars; rfl

/-- The two modules side by side.  If both have a port with the same name, then it belongs to `mod1`. -/
@[drunfold]
def product {S S'} (mod1 : Module Ident S) (mod2: Module Ident S') : Module Ident (S × S') :=
  {
    inputs := mod2.inputs.map (λ _ => liftR) ∪ mod1.inputs.map (λ _ => liftL),
    outputs := mod2.outputs.map (λ _ => liftR) ∪ mod1.outputs.map (λ _ => liftL),
    internals := mod1.internals.map liftL' ++ mod2.internals.map liftR',
    init_state := λ (s, s') => mod1.init_state s ∧ mod2.init_state s',
  }

def NamedProduct (s : String) T₁ T₂ := T₁ × T₂

@[drunfold]
def named_product {S S'} (mod1 : Module Ident S) (mod2: Module Ident S') (str : String := "") : Module Ident (NamedProduct str S S') :=
  {
    inputs := mod2.inputs.map (λ _ => liftR) ∪ mod1.inputs.map (λ _ => liftL),
    outputs := mod2.outputs.map (λ _ => liftR) ∪ mod1.outputs.map (λ _ => liftL),
    internals := mod1.internals.map liftL' ++ mod2.internals.map liftR',
    init_state := λ (s, s') => mod1.init_state s ∧ mod2.init_state s',
  }

@[drunfold]
def mapInputPorts {S} (mod : Module Ident S) (f : InternalPort Ident → InternalPort Ident) : Module Ident S :=
  { mod with inputs := mod.inputs.mapKey f }

@[drunfold]
def mapOutputPorts {S} (mod : Module Ident S) (f : InternalPort Ident → InternalPort Ident) : Module Ident S :=
  { mod with outputs := mod.outputs.mapKey f }

@[drunfold]
def mapPorts {S} (mod : Module Ident S) (f : InternalPort Ident → InternalPort Ident) : Module Ident S :=
  mod.mapInputPorts f |>.mapOutputPorts f

@[drunfold]
def mapPorts2 {S} (mod : Module Ident S) (f g : InternalPort Ident → InternalPort Ident) : Module Ident S :=
  mod.mapInputPorts f |>.mapOutputPorts g

def renamePorts {S} (m : Module Ident S) (p : PortMapping Ident) : Module Ident S :=
  m.mapPorts2 p.input.bijectivePortRenaming p.output.bijectivePortRenaming

theorem sigma_cast {α} {f : α → Type _} {x y : Sigma f} (h : x = y) :
  f x.fst = f y.fst := by subst x; rfl

theorem sigma_cast' {α} {f : α → Type _} {x y : Sigma f} (h : x = y) :
  x.fst = y.fst := by subst x; rfl

theorem sigma_rw {α} {f : α → Type _} {x y : Sigma f} (h : x = y) :
  x.snd = (sigma_cast h).mpr y.snd := by subst x; rfl

theorem liftR_connect {S I} {a b : Σ T, S → T → S → Prop}:
  liftR' (S := I) (connect'' a.snd b.snd) = connect'' (liftR a).snd (liftR b).snd := by
  unfold liftR' connect'' liftR
  dsimp; ext s1 s2
  constructor <;> intro h
  · and_intros
    · intro hwf; have h' := h.1.1 hwf
      obtain ⟨consumed_output, output, ha, hb⟩ := h'
      exists (s2.fst, consumed_output), output
      simp [*]
    · grind
  · grind

theorem getIO_map {S S'} {m : PortMap Ident (RelIO S)} {ident} {f : RelIO S → RelIO S'}
    (hf : f ⟨PUnit, fun _ _ _ => False⟩ = ⟨PUnit, fun _ _ _ => False⟩) :
    PortMap.getIO (m.map fun _ => f) ident = f (m.getIO ident) := by
  simp only [PortMap.getIO, Std.ExtTreeMap.getElem?_map]
  cases m[ident]? <;> simp [hf]

theorem getIO_map_liftL {S S'} {m : PortMap Ident (RelIO S)} {ident} :
    PortMap.getIO (m.map fun _ => liftL (S' := S')) ident = liftL (m.getIO ident) := getIO_map (by simp [liftL])

theorem getIO_map_liftR {S S'} {m : PortMap Ident (RelIO S')} {ident} :
    PortMap.getIO (m.map fun _ => liftR (S := S)) ident = liftR (m.getIO ident) := getIO_map (by simp [liftR])

theorem getIO_product_liftL {S S'} {a : PortMap Ident (RelIO S)} {b : PortMap Ident (RelIO S')} {ident} (h : a.contains ident) :
    PortMap.getIO (b.map (fun _ => liftR) ∪ a.map (fun _ => liftL)) ident = liftL (a.getIO ident) := by
  rw [PortMap.getIO_union_right (by simpa using h), getIO_map_liftL]

theorem getIO_product_liftR {S S'} {a : PortMap Ident (RelIO S)} {b : PortMap Ident (RelIO S')} {ident} (h : ¬a.contains ident) :
    PortMap.getIO (b.map (fun _ => liftR) ∪ a.map (fun _ => liftL)) ident = liftR (b.getIO ident) := by
  rw [PortMap.getIO_union_left (by simpa using h), getIO_map_liftR]

theorem comm_conn_product_EqExt {I S} {m₁ : Module Ident I} {m₂ : Module Ident S} {o i}:
  ¬ (m₁.outputs.contains o) → ¬ (m₁.inputs.contains i) →
  (m₁.product (m₂.connect' o i)).EqExt ((m₁.product m₂).connect' o i) := by
  intro ho hi
  refine ⟨?_, ?_, ?_, fun _ => Iff.rfl⟩
  · simp only [connect', product, Std.ExtTreeMap.map_erase, Std.ExtTreeMap.erase_union]
    rw [Std.ExtTreeMap.erase_eq_self (m := m₁.inputs.map _) (by simpa using hi)]
  · simp only [connect', product, Std.ExtTreeMap.map_erase, Std.ExtTreeMap.erase_union]
    rw [Std.ExtTreeMap.erase_eq_self (m := m₁.outputs.map _) (by simpa using ho)]
  · simp only [connect', product]
    rw [getIO_product_liftR ho, getIO_product_liftR hi, ← liftR_connect]
    simp only [List.map_cons, List.perm_middle]

theorem comm_conn_conn_EqExt {I} {m : Module Ident I} {o i o' i'}:
  o ≠ o' → i ≠ i' →
  ((m.connect' o' i').connect' o i).EqExt ((m.connect' o i).connect' o' i') := by
  intro ho hi
  refine ⟨Std.ExtTreeMap.erase_comm, Std.ExtTreeMap.erase_comm, ?_, fun _ => Iff.rfl⟩
  dsimp only [connect']
  rw [connect''_congr (PortMap.getIO_erase_neq (m := m.outputs) ho) (PortMap.getIO_erase_neq (m := m.inputs) hi),
    connect''_congr (PortMap.getIO_erase_neq (m := m.outputs) ho.symm) (PortMap.getIO_erase_neq (m := m.inputs) hi.symm)]
  apply List.Perm.swap

end

section

variable {Ident} [Key Ident]
variable {S}

def toInterface (m : Module Ident S): Interface Ident :=
  ⟨m.inputs.keys, m.outputs.keys⟩

def toPortMapping (m : Module Ident S) (i : Ident) : PortMapping Ident :=
  m.toInterface.toPortMapping i

theorem mapInputPorts_id {m : Module Ident S} :
  m.mapInputPorts id = m := by
  simp [mapInputPorts]

theorem mapOutputPorts_id {m : Module Ident S} :
  m.mapOutputPorts id = m := by
  simp [mapOutputPorts]

variable [DecidableEq Ident]

theorem renamePorts_empty {m : Module Ident S} :
  m.renamePorts ∅ = m := by
  simp [renamePorts, mapPorts2, mapInputPorts_id, mapOutputPorts_id, show (∅ : PortMapping Ident).input = ∅ from rfl,
    show (∅ : PortMapping Ident).output = ∅ from rfl]

@[drcomponents]
def mapIdent {Ident Ident' T} [Key Ident] [Key Ident'] (inpR outR: Ident → Ident') (m : Module Ident T)
 : Module Ident' T :=
  {
    inputs := m.inputs.mapKey (InternalPort.map inpR),
    outputs := m.outputs.mapKey (InternalPort.map outR),
    internals := m.internals
    init_state := m.init_state
  }

end

end Module

instance {n} : OfNat (InstIdent Nat) n where
  ofNat := .internal n

instance {n} : OfNat (InternalPort Nat) n where
  ofNat := ⟨ .top, n ⟩

attribute [drnat] instOfNatInstIdentNat instOfNatInternalPortNat

abbrev NatModule := Module Nat

abbrev StringModule := Module String

/--
Port names of the first 20 ports are hard-coded, because `toString` on `Nat` does not reduce in modules (`Nat.repr` is
not exposed).  This allows the port names to be computed by `rfl` and `whnf`.
-/
@[drcomponents]
def NatModule.stringify_input : Nat → String
  | 0 => "in1" | 1 => "in2" | 2 => "in3" | 3 => "in4" | 4 => "in5"
  | 5 => "in6" | 6 => "in7" | 7 => "in8" | 8 => "in9" | 9 => "in10"
  | 10 => "in11" | 11 => "in12" | 12 => "in13" | 13 => "in14" | 14 => "in15"
  | 15 => "in16" | 16 => "in17" | 17 => "in18" | 18 => "in19" | 19 => "in20"
  | n => s!"in{n + 1}"

/--
See `NatModule.stringify_input`.
-/
@[drcomponents]
def NatModule.stringify_output : Nat → String
  | 0 => "out1" | 1 => "out2" | 2 => "out3" | 3 => "out4" | 4 => "out5"
  | 5 => "out6" | 6 => "out7" | 7 => "out8" | 8 => "out9" | 9 => "out10"
  | 10 => "out11" | 11 => "out12" | 12 => "out13" | 13 => "out14" | 14 => "out15"
  | 15 => "out16" | 16 => "out17" | 17 => "out18" | 18 => "out19" | 19 => "out20"
  | n => s!"out{n + 1}"

@[drunfold, drcomponents]
def NatModule.stringify {T} (m : NatModule T) : StringModule T :=
  m |>.mapIdent stringify_input stringify_output

abbrev TModule Ident [Key Ident] := Σ T, Module Ident T
abbrev TModule1 Ident [Key Ident] := Σ T : Type, Module Ident T

end Graphiti
