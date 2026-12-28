/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.Semantics.Assertion
public import Graphiti.Projects.CFG.Semantics.Check

/-!
# The token semantics follows the RTL semantics

The position of the token in the graph is the program counter.  `Labels` assigns a program counter to every port, and
`follows` checks that the nodes and connections of a graph agree with the code of a function.  Every token in such a
graph is then a state that the function reaches (`safe_of_follows`), so the graph only returns results of the function.

A run uses `Instruction.Emits`, which means that an instruction may refine undefined values, and that anything may be
passed to a successor once the program has undefined behaviour.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG

variable {ge : Genv} {f : Function}

/-- The states and results that are reached from `x`. -/
inductive Function.Reaches (ge : Genv) (f : Function) (x : Node × State) : (Node × State) ⊕ (Val × Mem) → Prop where
| refl : f.Reaches ge x (.inl x)
| goto {pc s i k t pc'} :
  f.Reaches ge x (.inl (pc, s)) → f.instr pc = some i → i.Emits ge s (.goto k t) → i.successors[k]? = some pc' →
  f.Reaches ge x (.inl (pc', t))
| ret {pc s i r} :
  f.Reaches ge x (.inl (pc, s)) → f.instr pc = some i → i.Emits ge s (.ret r.1 r.2) → f.Reaches ge x (.inr r)

/-- Every result of the RTL semantics is reached. -/
theorem Function.Exec.reaches {x y r} (h : f.Exec ge y r) (hx : f.Reaches ge x (.inl y)) : f.Reaches ge x (.inr r) := by
  induction h with
  | ret h => cases h with | ret hi h => grind [Function.Reaches.ret, Instruction.Step.emits]
  | step h _ ih => cases h with | goto hi h hk => grind [Function.Reaches.goto, Instruction.Step.emits]

/-- info: 'Graphiti.CFG.Function.Exec.reaches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Function.Exec.reaches

namespace Labels

variable (L : Labels)

/-- The tokens at an input are states that are reached at the program counter of the input. -/
def input (ge : Genv) (f : Function) (x : Node × State) : Assertion := fun p d =>
  ∃ t : State, d = ⟨State, t⟩ ∧ f.Reaches ge x (.inl (L.ins p, t))

def output (ge : Genv) (f : Function) (x : Node × State) : Assertion := fun p d =>
  match L.outs p with
  | some pc => ∃ t : State, d = ⟨State, t⟩ ∧ f.Reaches ge x (.inl (pc, t))
  | none => ∃ r : Val × Mem, d = ⟨Val × Mem, r⟩ ∧ f.Reaches ge x (.inr r)

end Labels

variable {L : Labels} {x : Node × State}

theorem node_contract {β : Type} {R : State → β → Prop} {Q P : Assertion}
    (h : ∀ s b, Q ⟨.top, "in1"⟩ ⟨_, s⟩ → R s b → P ⟨.top, "out1"⟩ ⟨_, b⟩) :
    Contract (Token.node R).stringify Q P fun q => ∀ b ∈ q, P ⟨.top, "out1"⟩ ⟨_, b⟩ := by
  constructor <;> simp [drcomponents, NatModule.stringify, Module.mapIdent, AssocList.mapKey] <;> grind

theorem switch_contract {R : State → Nat → State → Prop} {Q P : Assertion}
    (h₀ : ∀ s b, Q ⟨.top, "in1"⟩ ⟨_, s⟩ → R s 0 b → P ⟨.top, "out1"⟩ ⟨_, b⟩)
    (h₁ : ∀ s b, Q ⟨.top, "in1"⟩ ⟨_, s⟩ → R s 1 b → P ⟨.top, "out2"⟩ ⟨_, b⟩) :
    Contract (Token.switch 2 R).stringify Q P fun q =>
      (∀ b ∈ q 0, P ⟨.top, "out1"⟩ ⟨_, b⟩) ∧ ∀ b ∈ q 1, P ⟨.top, "out2"⟩ ⟨_, b⟩ := by
  constructor <;> simp [drcomponents, NatModule.stringify, Module.mapIdent, AssocList.mapKey]
  · intro q s k b h₂ h₃ hq hk hr
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals simp; grind
  · grind

theorem merge_contract {T : Type} {Q P : Assertion} (h₁ : ∀ s : T, Q ⟨.top, "in1"⟩ ⟨_, s⟩ → P ⟨.top, "out1"⟩ ⟨_, s⟩)
    (h₂ : ∀ s : T, Q ⟨.top, "in2"⟩ ⟨_, s⟩ → P ⟨.top, "out1"⟩ ⟨_, s⟩) :
    Contract (StringModule.merge T 2) Q P fun q => ∀ b ∈ (q : List T), P ⟨.top, "out1"⟩ ⟨_, b⟩ := by
  constructor <;> simp [drcomponents, NatModule.stringify, Module.mapIdent, AssocList.mapKey]
  · intro k hk
    obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
    all_goals grind
  · grind [List.mem_of_mem_eraseIdx, List.getElem_mem]

theorem node_sound {i o t m} (h : L.node f i o t) (hm : sem ge t = some m) :
    ∃ inv, Contract m.2 (fun p => L.input ge f x (i p)) (fun p => L.output ge f x (o p)) inv := by
  rcases t with instr | c | _
  · simp only [Labels.node, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hi, h⟩ := h
    simp only [sem, Instruction.sem, Option.ite_none_right_eq_some] at hm
    obtain ⟨-, hm⟩ := hm
    cases instr <;> simp at h hm <;> subst hm
    all_goals first
      | exact ⟨_, node_contract (by
          rintro s b ⟨t, ht, hr⟩ he
          cases ht
          simp only [Labels.output, h]
          first | exact ⟨_, rfl, hr.goto hi he rfl⟩ | exact ⟨_, rfl, hr.ret hi he⟩)⟩
      | exact ⟨_, switch_contract (by
            rintro s b ⟨t, ht, hr⟩ he
            cases ht
            simp only [Labels.output, h.1]
            exact ⟨_, rfl, hr.goto hi he rfl⟩) (by
            rintro s b ⟨t, ht, hr⟩ he
            cases ht
            simp only [Labels.output, h.2]
            exact ⟨_, rfl, hr.goto hi he rfl⟩)⟩
  · unfold Labels.node at h
    split at h
    · contradiction
    · rename_i heq
      cases heq
      cases hm
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨_, merge_contract (fun s hs => by simpa [Labels.output, Labels.input, h.1] using hs)
        (fun s hs => by simpa [Labels.output, Labels.input, h.2] using hs)⟩
    · contradiction
  · simp [Labels.node] at h

theorem contract_of_follows {e : ExprLow String DFGandCFG} {S m} (hb : e.build_module' (sem ge) = some ⟨S, m⟩)
    (h : L.follows f e) : ∃ inv, Contract m (L.input ge f x) (L.output ge f x) inv := by
  induction e generalizing S m with
  | base inst t =>
    simp only [ExprLow.build_module', Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨m', hm, hb⟩ := hb
    cases hb
    obtain ⟨inv, hc⟩ := node_sound (x := x) h hm
    refine ⟨inv, hc.rename⟩
  | product a b iha ihb =>
    simp only [Labels.follows, Bool.and_eq_true] at h
    simp only [ExprLow.build_module', Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨⟨S₁, m₁⟩, h₁, ⟨S₂, m₂⟩, h₂, hb⟩ := hb
    cases hb
    obtain ⟨_, c₁⟩ := iha h₁ h.1
    obtain ⟨_, c₂⟩ := ihb h₂ h.2
    refine ⟨_, c₁.product c₂⟩
  | connect c e ih =>
    simp only [Labels.follows, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [ExprLow.build_module', Option.bind_eq_bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hb
    obtain ⟨⟨S₁, m₁⟩, h₁, hb⟩ := hb
    cases hb
    obtain ⟨inv, c₁⟩ := ih h₁ h.2
    refine ⟨inv, c₁.connect fun d hd => by simpa [Labels.output, Labels.input, h.1] using hd⟩

/-- If a graph follows the code of a function, and the inputs are states that the function reaches from `x`, then so are
the outputs. -/
theorem safe_of_follows {g : ExprHigh String DFGandCFG} (h : L.check f g) :
    Safe [Ge| g, sem ge ] (L.input ge f x) (L.output ge f x) := by
  obtain ⟨e, hl, h⟩ : ∃ e, g.lower = some e ∧ L.follows f e := by
    simpa [Labels.check, Option.any_eq_true] using h
  dsimp only [ExprHigh.build_module_expr]
  cases hb : ExprLow.build_module' (sem ge) e with
  | none =>
    have : ExprHigh.build_module (sem ge) g = ⟨Unit, Module.empty _⟩ := by
      simp [ExprHigh.build_module, ExprHigh.build_module', ExprLow.build_module, hl, hb]
    rw [this]
    refine Contract.safe (inv := fun _ => True) (by constructor <;> simp [Module.empty])
  | some m =>
    have : ExprHigh.build_module (sem ge) g = m := by
      simp [ExprHigh.build_module, ExprHigh.build_module', ExprLow.build_module, hl, hb]
    rw [this]
    obtain ⟨_, hc⟩ := contract_of_follows hb h
    apply hc.safe

/--
A graph that implements a graph for the code of `f` computes this function.  Its inputs are states `s` at the input `p`,
whose program counter is `L.ins p`.  Then every value that it returns is a result that the RTL semantics reaches from
`(L.ins p, s)`.
-/
theorem Implements.returns {g g' : ExprHigh String DFGandCFG} {s : State} {p q σ v σ'} (h : Implements ge g' g)
    (hf : L.check f g) (hq : L.outs q = none)
    (hr : Run [Ge| g', sem ge ] (fun p' d => p' = p ∧ d = ⟨State, s⟩) σ)
    (ho : ([Ge| g', sem ge ].outputs.getIO q).2 σ v σ') :
    ∃ r : Val × Mem, (⟨_, v⟩ : Token.Data) = ⟨Val × Mem, r⟩ ∧ f.Reaches ge (L.ins p, s) (.inr r) := by
  have hs := (safe_of_follows (ge := ge) (x := (L.ins p, s)) hf).refines h.refines
  have := hs.run (by rintro _ _ ⟨rfl, rfl⟩; refine ⟨s, rfl, .refl⟩) hr ho
  simpa [Labels.output, hq] using this

end Graphiti.CFG
