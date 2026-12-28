/-
Copyright (c) 2026 VCA Lab, EPFL.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Graphiti.Core.TreeMap.Lemmas

@[expose] public section

namespace Graphiti

/--
An instance may refer to an internal instance by name, or it may refer to the
current (top-level) module.
-/
inductive InstIdent (Ident : Type _) where
| top : InstIdent Ident
| internal : Ident → InstIdent Ident
deriving Inhabited, Ord, Hashable, Repr, DecidableEq

instance {Ident} [ToString Ident] : ToString (InstIdent Ident) where
  toString
  | .top => "io"
  | .internal i => toString i

namespace InstIdent

def elem {Ident} [BEq Ident] (instances : List Ident) : InstIdent Ident → Bool
| .top => false
| .internal i => instances.contains i

def isTop {Ident} : InstIdent Ident → Bool
| .top => true
| _ => false

def isInternal {Ident} : InstIdent Ident → Bool
| .internal .. => true
| _ => false

end InstIdent

/--
Internal port parametrised by the `Ident` identifier type.  A port consist of an
instance `inst` it belongs to and a port `name` of that instance.
-/
structure InternalPort (Ident : Type _) where
  inst : InstIdent Ident
  name : Ident
deriving Repr, Hashable, Ord, Inhabited

attribute [drcompute] InternalPort.mk.injEq

/-- Ports are compared all the time, so this is inlined to compare the identifiers directly. -/
@[inline] def InternalPort.decEq {Ident} [DecidableEq Ident] : (a b : InternalPort Ident) → Decidable (a = b)
| ⟨.top, n⟩, ⟨.top, n'⟩ => decidable_of_iff (n = n') (by simp)
| ⟨.internal i, n⟩, ⟨.internal i', n'⟩ => decidable_of_iff (i = i' ∧ n = n') (by simp)
| ⟨.top, _⟩, ⟨.internal _, _⟩ | ⟨.internal _, _⟩, ⟨.top, _⟩ => isFalse (by simp)

@[inline] instance {Ident} [DecidableEq Ident] : DecidableEq (InternalPort Ident) := InternalPort.decEq

instance {Ident} [Key Ident] : Key (InstIdent Ident) where
  trans := {
    eq_swap {a b} := by
      cases a <;> cases b <;> simp [compare, instOrdInstIdent.ord]
      exact Std.OrientedCmp.eq_swap
    isLE_trans {a b c} := by
      cases a <;> cases b <;> cases c <;> simp [compare, instOrdInstIdent.ord]
      exact Std.TransCmp.isLE_trans }
  lawful := {
    compare_self {a} := by cases a <;> simp [compare, instOrdInstIdent.ord]
    eq_of_compare {a b} := by cases a <;> cases b <;> simp [compare, instOrdInstIdent.ord] }

theorem InternalPort.compare_eq {Ident} [Ord Ident] :
    (compare : InternalPort Ident → InternalPort Ident → Ordering) = compareLex (compareOn (·.inst)) (compareOn (·.name)) := by
  funext a b; simp [compare, instOrdInternalPort.ord, compareLex, compareOn]

instance {Ident} [Key Ident] : Key (InternalPort Ident) where
  trans := by unfold Std.TransOrd; rw [InternalPort.compare_eq]; infer_instance
  lawful := {
    compare_self {a} := by rw [InternalPort.compare_eq]; exact Std.ReflCmp.compare_self
    eq_of_compare {a b} h := by
      cases a; cases b
      simpa [InternalPort.compare_eq, compareLex, compareOn, Ordering.then_eq_eq] using h }

@[drcomponents]
def InternalPort.map {α β} (f : α → β) : InternalPort α → InternalPort β
| ⟨ .top, a ⟩ => ⟨ .top, f a ⟩
| ⟨ .internal b, a ⟩ => ⟨ .internal (f b), f a ⟩

def InternalPort.asDot {Ident} [ToString Ident] : InternalPort Ident → String
| ⟨.internal a, b⟩ => toString a ++ "." ++ toString b
| ⟨.top, b⟩ => toString b

def InternalPort.fromDot? {Ident} [FromString Ident] (s : String) : Except String (InternalPort Ident) := do
  match s.splitOn "." with
  | [portName] =>
    let portName ← FromString.fromString? portName
    return ⟨.top, portName⟩
  | [inst, portName] =>
    let portName ← FromString.fromString? portName
    let inst ← FromString.fromString? inst
    return ⟨.internal inst, portName⟩
  | _ =>
    throw s!"could not parse {s} into InternalPort"

instance {Ident} [ToString Ident] : ToString (InternalPort Ident) where
  toString := InternalPort.asDot

instance {Ident} [FromString Ident] : FromString (InternalPort Ident) where
  fromString? := InternalPort.fromDot?

instance {Ident} [ToString Ident] : Lean.ToJson (InternalPort Ident) where
  toJson a := Lean.Json.str <| InternalPort.asDot a

instance {Ident} [FromString Ident] : Lean.FromJson (InternalPort Ident) where
  fromJson? a := a.getStr? >>= InternalPort.fromDot?

/--
If only an identifier is provided, it can be coerced into an `InternalPort
Ident` by using `InstIdent.top` as the instance name, creating a port for the
top-level module.
-/
instance {Ident} [Inhabited Ident] : Coe Ident (InternalPort Ident) where
  coe a := ⟨InstIdent.top, a⟩

/--
Mapping from the ports of a node or of a module to any type `α`.  The order of ports is not relevant, so two maps with the
same ports are equal.  The proofs evaluate concrete maps with the kernel, see `Graphiti.Core.TreeMap.Reduce`, because
`Meta.whnf` is exponential in the number of nested operations.
-/
abbrev PortMap Ident [Key Ident] α := Std.ExtTreeMap (InternalPort Ident) α compare

namespace PortMap

variable {Ident} [Key Ident]

/-- The map with these entries.  If a port occurs more than once, then the last entry is used. -/
abbrev ofList {α} (l : List (InternalPort Ident × α)) : PortMap Ident α := Std.ExtTreeMap.ofList l compare

/--
Get an IO port using external IO ports, i.e. `InternalPort Ident` with the
instance set to `top`.
-/
@[drunfold] def getIO.{u₁, u₂} {S : Type u₁}
    (l : PortMap Ident (Σ T : Type u₂, (S → T → S → Prop)))
    (n : InternalPort Ident)
    : Σ T : Type u₂, (S → T → S → Prop) :=
  l[n]?.getD (⟨ PUnit, λ _ _ _ => False ⟩)

end PortMap

structure PortMapping (Ident) [Key Ident] where
  input : PortMap Ident (InternalPort Ident)
  output : PortMap Ident (InternalPort Ident)
deriving Repr, Inhabited, DecidableEq, Hashable

instance {Ident} [Key Ident] [ToString Ident] : Lean.ToJson (PortMapping Ident) where
  toJson a :=
    Lean.Json.mkObj [("input", Lean.toJson a.input), ("output", Lean.toJson a.output)]

instance {Ident} [Key Ident] [FromString Ident] : Lean.FromJson (PortMapping Ident) where
  fromJson? a := do
    let i ← a.getObjVal? "input" >>= Lean.fromJson?
    let o ← a.getObjVal? "output" >>= Lean.fromJson?
    return PortMapping.mk i o

instance (Ident) [Key Ident] [Repr Ident] : ToString (PortMapping Ident) where
  toString i := repr i |>.pretty

namespace PortMapping

variable {Ident} [Key Ident]

instance : EmptyCollection (PortMapping Ident) := ⟨⟨∅, ∅⟩⟩

/-- Combine two mappings.  The ports of `a` have precedence over those of `b`. -/
def append (a b : PortMapping Ident) :=
  PortMapping.mk (b.input ∪ a.input) (b.output ∪ a.output)

instance : Append (PortMapping Ident) := ⟨append⟩

@[simp, drcompute] theorem append_elements (a b c d : PortMap Ident (InternalPort Ident))
        : PortMapping.mk a b ++ ⟨c, d⟩ = ⟨c ∪ a, d ∪ b⟩ := rfl
@[simp, drcompute] theorem lift_append (as bs : PortMapping Ident) : as.append bs = as ++ bs := rfl

/-- The name of a node with these ports.  It contains the whole hash, because two nodes must not get the same name. -/
def hashPortMapping [Hashable Ident] (i : PortMapping Ident) : String :=
  hash i |>.toBitVec |>.toHex

/-- Rename the ports in `p1` to the ports with the same name in `p2`. -/
def generateRenamingPortMap (p1 p2 : PortMap Ident (InternalPort Ident)) : Option (PortMap Ident (InternalPort Ident)) :=
  p1.foldlM (λ pm k v => return pm.insert v (← p2[k]?)) ∅

def generateRenamingPortMapping (p1 p2 : PortMapping Ident) : Option (PortMapping Ident) := do
  let inp ← generateRenamingPortMap p1.input p2.input
  let out ← generateRenamingPortMap p1.output p2.output
  .some ⟨inp, out⟩

def combinePortMapping (p : List (PortMapping Ident)) : PortMapping Ident := p.foldl (· ++ ·) ∅

def filter (f : InternalPort Ident → InternalPort Ident → Bool) (a : PortMapping Ident) :=
  PortMapping.mk (a.input.filter f) (a.output.filter f)

def mapPairs (f : InternalPort Ident → InternalPort Ident → InternalPort Ident) : PortMapping Ident → PortMapping Ident
| ⟨ a, b ⟩ => ⟨a.map f, b.map f⟩

def inverse (p : PortMapping Ident) : PortMapping Ident := ⟨p.input.inverse, p.output.inverse⟩

def filterId [DecidableEq Ident] (p : PortMapping Ident) : PortMapping Ident :=
  ⟨p.input.filterId, p.output.filterId⟩

end PortMapping

structure Interface (Ident) where
  input : List (InternalPort Ident)
  output : List (InternalPort Ident)
deriving Repr

namespace Interface

variable {Ident} [Key Ident]

def allInst (f : InstIdent Ident → Bool) (i : Interface Ident) : Bool :=
  i.input.all (·.inst |> f) && i.output.all (·.inst |> f)

def isBaseModule (i : Interface Ident) : Bool := i.allInst (·.isTop)

def toIdentityPortMapping (i : Interface Ident) : PortMapping Ident :=
  ⟨.ofList (i.input.map (λ a => (a, a))),
   .ofList (i.output.map (λ a => (a, a)))⟩

/--
Need to be careful with the renaming now.
-/
def toIdentityPortMapping' (i : Interface String) : PortMapping String :=
  ⟨.ofList (i.input.map (λ a => (⟨.top, s!"{a.name}"⟩, a))),
   .ofList (i.output.map (λ a => (⟨.top, s!"{a.name}"⟩, a)))⟩

def toIdentityPortMapping'' (ident : Ident) (i : Interface Ident) : PortMapping Ident :=
  ⟨.ofList (i.input.map (λ a => (⟨.internal ident, a.name⟩, a))),
   .ofList (i.output.map (λ a => (⟨.internal ident, a.name⟩, a)))⟩

def toPortMapping (i : Interface Ident) (ident : Ident) : PortMapping Ident :=
  if i.isBaseModule
  then ⟨.ofList (i.input.map (λ a => (a, InternalPort.mk (.internal ident) a.name))),
        .ofList (i.output.map (λ a => (a, InternalPort.mk (.internal ident) a.name)))⟩
  else i.toIdentityPortMapping

end Interface

def PortMapping.toInterface {Ident} [Key Ident] (p : PortMapping Ident) : Interface Ident :=
  ⟨p.input.keys, p.output.keys⟩

def PortMapping.toInterface' {Ident} [Key Ident] (p : PortMapping Ident) : Interface Ident :=
  ⟨p.input.values, p.output.values⟩

theorem reverse_cases {α} l : l = [] ∨ ∃ (l' : List α) (a : α), l = l'.concat a := by
  induction l
  · simp
  · rename_i head tail htail
    cases htail
    · subst_vars
      right; exists [], head
    · rename_i h
      obtain ⟨l', a, ht⟩ := h
      subst_vars
      right; exists (head :: l'), a

noncomputable def _root_.List.concat_induction {α : Sort _}
  {motive : List α → Prop}
  (l : List α)
  (empty : motive [])
  (step : ∀ a l, motive l → motive (l.concat a))
  : motive l := by
  cases reverse_cases l <;> subst_vars
  case inl => assumption
  case inr h =>
    rcases h with ⟨l', a', h⟩
    subst_vars
    apply step
    apply List.concat_induction; assumption; assumption
termination_by l.length
decreasing_by
  subst l; rw [List.length_concat]; simp

end Graphiti
