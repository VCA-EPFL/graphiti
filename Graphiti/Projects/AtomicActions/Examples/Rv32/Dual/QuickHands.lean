/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickWaits
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickReads

/-!
# The 200 MHz processor: what the pair has in its hands

- `Fronts`: what the circuit chooses for the pair in front of the queue: the registers, or the number of the instruction;
- `Hands`: the five operands of the pair in the execute stage;
- `reads'`: if the pair does not stay, they are the registers after the finish stage.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Datapath (funct3)

variable {σ σ' σ'' : Nat → Bool} {x y : Item} {H L H' L' : Half} {Y Y' : BitVec 5 → Word} {G : Groups} {Q : List Item}

set_option maxRecDepth 100000

/-- What is chosen for the operand `n`: `r` says that it is the value `v`. -/
def Shows (σ : Nat → Bool) (n : Nat) (u : Bool) (v : Word) : Prop := u → (fronts n).eval σ = if (Quick.take n).on σ then late' σ else v

structure Fronts (σ : Nat → Bool) (Y : BitVec 5 → Word) : Prop where
  a₀ : Shows σ opA0 ((more 0 .u1).on σ) (Y (rs1 (insn0.eval σ)))
  b₀ : Shows σ opB0 ((more 0 .uB).on σ && (more 0 .u2).on σ) (Y (rs2 (insn0.eval σ)))
  n₀ : Shows σ opB0 (!(more 0 .uB).on σ) ((number 0).eval σ)
  c₀ : Shows σ opC0 ((more 0 .u2).on σ) (Y (rs2 (insn0.eval σ)))
  a₁ : Shows σ opA1 ((more 1 .u1).on σ) (Y (rs1 (insn1.eval σ)))
  b₁ : Shows σ opB1 ((more 1 .uB).on σ && (more 1 .u2).on σ) (Y (rs2 (insn1.eval σ)))
  n₁ : Shows σ opB1 (!(more 1 .uB).on σ) ((number 1).eval σ)
  /-- The loaded word comes first. -/
  late : ∀ n ∈ [opA0, opB0, opC0, opA1, opB1], (Quick.take n).on σ → (fronts n).eval σ = late' σ

theorem fronts_step (h : ∀ l ∈ lines, l.At σ σ') (h' : ∀ l ∈ lines, l.At σ' σ'') (s : Store σ) (z : Sized σ) (hi : HighStep σ H H') (lo : LowStep σ L L')
    (b : BankReads' σ' H' L') : Fronts σ' (reg' σ' H' L') := by
  have p := picks_step h
  have q := ports (mirror' h) b
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h'
  have code := fun r u => code_cases σ r u
  constructor
  · intro u
    rw [fronts_eq o₁ q.1 p.a₀ (code _ _), u, look_reg h h' s z hi lo]
  · intro u
    rw [Bool.and_eq_true] at u
    rw [fronts_eq o₂ q.2.1 p.b₀ (by rw [u.1]; exact code _ _), u.1, u.2, ite_eq_left rfl, look_reg h h' s z hi lo]
  · intro u
    rw [Bool.not_eq_true'] at u
    rw [fronts_eq o₂ q.2.1 p.b₀ (by rw [u]; simp), u]
    simp [look]
  · intro u
    rw [fronts_eq o₃ q.2.1 p.c₀ (code _ _), u, look_reg h h' s z hi lo]
  · intro u
    rw [fronts_eq o₄ q.2.2.1 p.a₁ (code _ _), u, look_reg h h' s z hi lo]
  · intro u
    rw [Bool.and_eq_true] at u
    rw [fronts_eq o₅ q.2.2.2 p.b₁ (by rw [u.1]; exact code _ _), u.1, u.2, ite_eq_left rfl, look_reg h h' s z hi lo]
  · intro u
    rw [Bool.not_eq_true'] at u
    rw [fronts_eq o₅ q.2.2.2 p.b₁ (by rw [u]; simp), u]
    simp [look]
  · have c : ∀ {b : Bool} {r u}, (if b then codeOf σ r u else 3#4) = 0#4 ∨ (if b then codeOf σ r u else 3#4) = 2#4 ∨ (if b then codeOf σ r u else 3#4) = 3#4 ∨
        (if b then codeOf σ r u else 3#4) = 4#4 ∨ (if b then codeOf σ r u else 3#4) = 6#4 ∨ (if b then codeOf σ r u else 3#4) = 7#4 ∨ (if b then codeOf σ r u else 3#4) = 13#4 := by
      intro b r u
      cases b
      · simp
      · exact code r u
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
    · rw [fronts_eq o₁ q.1 p.a₀ (code _ _), t, ite_eq_left rfl]
    · rw [fronts_eq o₂ q.2.1 p.b₀ c, t, ite_eq_left rfl]
    · rw [fronts_eq o₃ q.2.1 p.c₀ (code _ _), t, ite_eq_left rfl]
    · rw [fronts_eq o₄ q.2.2.1 p.a₁ (code _ _), t, ite_eq_left rfl]
    · rw [fronts_eq o₅ q.2.2.2 p.b₁ c, t, ite_eq_left rfl]

/-- The number of the instruction. -/
theorem number_eq {k : Nat} {u g : Bool} {w : Word} (n : Knows (fun f => (more k f).on σ) u w g) (e : (queue k .insn).eval σ = w) : (number k).eval σ = Dual.of imm w := by
  have a := n.fU
  have b := n.fS
  have F := (flags_on (σ := σ) (queue k .insn)).2.2.2.2.2.2.2.2.2.1
  rw [e] at F
  rw [← F]
  simp only [number, imm, Exp.eval_mux, Exp.eval_cat, Exp.on_and, Exp.on_not, Exp.on_part, e, a, b]

/-! ## The loaded word -/

/-- An operand that takes the loaded word, a cycle after it comes, does so while its pair stays. -/
structure Takes (σ : Nat → Bool) : Prop where
  a₀ : (Quick.take opA0).on σ → stay.on σ
  b₀ : (Quick.take opB0).on σ → stay.on σ
  c₀ : (Quick.take opC0).on σ → stay.on σ
  a₁ : (Quick.take opA1).on σ → stay.on σ
  b₁ : (Quick.take opB1).on σ → stay.on σ

theorem takes_step (h : ∀ l ∈ lines, l.At σ σ') (k : leave.on σ → mayGo.on σ → Matches σ ∧ ∃ x g, Knows (fun f => (more 0 f).on σ) ((queue 0 .unit).on σ) x g) :
    Takes σ' := by
  have s := stays h
  have lo := (wires h).loads
  have le : leave.on σ → moves.on σ := by grind [(wires h).moves, (wires h).leave]
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h
  have st := s.late
  have key : ∀ {n i}, Operates σ σ' n i → (leave.on σ → mayGo.on σ → (i = 0 ∨ both.on σ) → lateBit σ n → stay.on σ') → (Quick.take n).on σ' → stay.on σ' := by
    intro n i o q t
    have e := o.take
    simp only [lateBit] at q
    by_cases l : leave.on σ = true
    · simp only [l, ite_true] at e
      grind
    · grind
  have now : leave.on σ → mayGo.on σ → stay.on σ' = ((more 0 .illA).on σ || (more 0 .illB).on σ || (lateBit σ opA0 || lateBit σ opC0) || both.on σ && (lateBit σ opA1 || lateBit σ opB1)) := by
    intro l m
    rw [st, l, m]
    simp
  constructor
  · exact key (operates o₁) fun l m _ e => by simp [now l m, e]
  · refine key (operates o₂) fun l m _ e => ?_
    obtain ⟨m', x, g, n⟩ := k l m
    rw [now l m]
    rw [show ((more 0 .illA).on σ || (more 0 .illB).on σ) = _ from n.bad]
    cases c : is isLegal x
    · simp
    · have := (match_back m'.b₀ m'.c₀ (by have a := n.uB c; have b := n.u2; grind)).2
      grind
  · exact key (operates o₃) fun l m _ e => by simp [now l m, e]
  · exact key (operates o₄) fun l m b e => by simp [now l m, e, show both.on σ = true by grind]
  · exact key (operates o₅) fun l m b e => by simp [now l m, e, show both.on σ = true by grind]

/-! ## The operands of the pair -/

/-- The operand is a number. -/
structure Number (σ : Nat → Bool) (n : Nat) (v : Word) : Prop extends Free σ n where
  value : (keep n).eval σ = v

/-- The five operands of the pair `x`, `y`, if there are the registers `Y` before the finish stage. -/
structure Hands (σ : Nat → Bool) (Y : BitVec 5 → Word) (x y : Item) : Prop where
  a₀ : is uses₁ x.insn → Operand' σ Y opA0 (rs1 x.insn)
  b₀ : is isLegal x.insn → is uses₂ x.insn && !is isSt x.insn → Operand' σ Y opB0 (rs2 x.insn)
  n₀ : is isLegal x.insn → (is uses₂ x.insn && !is isSt x.insn) = false → Number σ opB0 (Dual.of imm x.insn)
  c₀ : is uses₂ x.insn → Operand' σ Y opC0 (rs2 x.insn)
  a₁ : run1.on σ → is uses₁ y.insn → Operand' σ Y opA1 (rs1 y.insn)
  b₁ : run1.on σ → is isLegal x.insn → is uses₂ y.insn → Operand' σ Y opB1 (rs2 y.insn)
  n₁ : run1.on σ → is isLegal x.insn → is uses₂ y.insn = false → Number σ opB1 (Dual.of imm y.insn)

theorem hands_new (h : ∀ l ∈ lines, l.At σ σ') (f : Passes σ σ' Y Y') (F : Fronts σ Y) (n : Next' σ σ' x y) (t : Takes σ) (m : Matches σ) : Hands σ' Y' x y := by
  obtain ⟨hl, one, ⟨g₁, g₂, g₃⟩, ⟨i₀, -⟩, ⟨i₁, -⟩, k₀, k₁, join⟩ := n
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h
  have s : stay.on σ = false := by grind [(wires h).leave]
  have go : mayGo.on σ = true := by simp [(stays h).mayGo, g₁, g₂, g₃]
  have no : ∀ {n}, ((Quick.take n).on σ → stay.on σ) → (Quick.take n).on σ = false := by grind
  have key : ∀ {n i a : Nat} {w : Word} {b : Bool}, Operates σ σ' n i → Match σ n a w b → ((Quick.take n).on σ → stay.on σ) → (i = 0 ∨ both.on σ) → b = true →
      (fronts n).eval σ = Y (regAt a w) → Operand' σ' Y' n (regAt a w) := by
    intro n i a w b o m t i' b' e
    refine operand_step' (r := 0) o f (fun l => by simp [hl] at l) (fun l => by simp [hl] at l) (fun _ => ⟨no t, e, ⟨go, i'⟩, ?_⟩) (fun e => by simp [no t] at e)
    obtain ⟨m₁, m₂, m₃, m₄⟩ := m
    simp only [near, result', b', Bool.true_and] at m₁ m₂ m₃ m₄
    exact ⟨m₁, m₂, m₃, m₄⟩
  have num : ∀ {n i a : Nat} {w v : Word} {b : Bool}, Operates σ σ' n i → Match σ n a w b → ((Quick.take n).on σ → stay.on σ) → b = false →
      (fronts n).eval σ = v → Number σ' n v := by
    intro n i a w v b o m t b' e
    obtain ⟨m₁, m₂, m₃, m₄⟩ := m
    simp only [near, b', Bool.false_and, Bool.and_false] at m₁ m₂ m₃ m₄
    obtain ⟨w, -, s, t, k⟩ := o
    simp only [hl, ite_true, m₁, m₂, m₃, m₄, Bool.false_and, Bool.and_false, Bool.not_false, Bool.true_and, Bool.false_eq_true, ite_false] at w s t k
    exact ⟨⟨w, s, t⟩, k.trans e⟩
  have T : ∀ {n u v}, Shows σ n u v → ((Quick.take n).on σ → stay.on σ) → u = true → (fronts n).eval σ = v := by
    intro n u v a t e
    rw [a e, no t]
    simp
  obtain ⟨a₀, b₀, n₀, c₀, a₁, b₁, n₁, -⟩ := F
  obtain ⟨m₁, m₂, m₃, m₄, m₅⟩ := m
  rw [i₀] at a₀ b₀ c₀ m₁ m₂ m₃
  rw [i₁] at a₁ b₁ m₄ m₅
  have K := fun b => k₁ b
  constructor
  · intro u
    have e := k₀.u1
    exact key (operates o₁) m₁ t.a₀ (.inl rfl) (by simpa [u] using e) (T a₀ t.a₀ (by simpa [u] using e))
  · intro g u
    have e := k₀.uB g
    have e' := k₀.u2
    simp only [u] at e
    exact key (operates o₂) m₂ t.b₀ (.inl rfl) e (T b₀ t.b₀ (by grind))
  · intro g u
    have e := k₀.uB g
    simp only [u] at e
    exact num (operates o₂) m₂ t.b₀ e (by rw [T n₀ t.b₀ (by simp [e]), number_eq k₀ i₀])
  · intro u
    have e := k₀.u2
    exact key (operates o₃) m₃ t.c₀ (.inl rfl) (by simpa [u] using e) (T c₀ t.c₀ (by simpa [u] using e))
  · intro r u
    rw [one] at r
    have e := (K r).u1
    exact key (operates o₄) m₄ t.a₁ (.inr r) (by simpa [u] using e) (T a₁ t.a₁ (by simpa [u] using e))
  · intro r g u
    rw [one] at r
    have j := together_eq (join r g)
    have e := (K r).uB j.1
    have e' := (K r).u2
    simp only [u, j.2.2.2.2.2.1] at e
    exact key (operates o₅) m₅ t.b₁ (.inr r) (by simpa using e) (T b₁ t.b₁ (by grind))
  · intro r g u
    rw [one] at r
    have j := together_eq (join r g)
    have e := (K r).uB j.1
    simp only [u, Bool.false_and] at e
    exact num (operates o₅) m₅ t.b₁ e (by rw [T n₁ t.b₁ (by simp [e]), number_eq (K r) i₁])

theorem hands_old (h : ∀ l ∈ lines, l.At σ σ') (f : Passes σ σ' Y Y') (F : Fronts σ Y) (w : Waits σ) (hl : leave.on σ = false) (hr : run0.on σ')
    (p : Hands σ Y x y) : Hands σ' Y' x y := by
  obtain ⟨o₁, o₂, o₃, o₄, o₅, -⟩ := fives h
  have s := steps h
  have r₀ := s.run0
  have r₁ := s.run1
  simp only [hr, hl, Bool.false_eq_true, ite_false] at r₀ r₁
  have r : run0.on σ = true := by grind
  have r₁ : run1.on σ' = run1.on σ := by grind
  have sl := (stays h).isS
  have key : ∀ {n i r}, Operates σ σ' n i → n ∈ [opA0, opB0, opC0, opA1, opB1] → ((Quick.slow n).on σ → illegal.on σ || long.on σ) → Operand' σ Y n r → Operand' σ' Y' n r := by
    intro n i r o m g p
    refine operand_step' o f (fun _ => ⟨p, rfl⟩) (fun _ s mo => ?_) (fun l => by simp [hl] at l) (F.late n m)
    have := g s
    grind
  have num : ∀ {n i v}, Operates σ σ' n i → Number σ n v → Number σ' n v := by
    rintro n i v ⟨w, -, s, t, k⟩ ⟨⟨a, b, c⟩, e⟩
    simp only [hl, a, b, c, Bool.false_eq_true, ite_false, Bool.false_and, Bool.or_false] at w s t k
    exact ⟨⟨w, s, t⟩, k.trans e⟩
  have s₀ := w.slow₀ r
  have s₁ := w.slow₁
  constructor
  · exact fun u => key (operates o₁) (by simp) (fun s => s₀ (by simp [s])) (p.a₀ u)
  · exact fun g u => key (operates o₂) (by simp) (fun s => s₀ (by simp [s])) (p.b₀ g u)
  · exact fun g u => num (operates o₂) (p.n₀ g u)
  · exact fun u => key (operates o₃) (by simp) (fun s => s₀ (by simp [s])) (p.c₀ u)
  · exact fun q u => key (operates o₄) (by simp) (fun s => s₁ (r₁ ▸ q) (by simp [s])) (p.a₁ (r₁ ▸ q) u)
  · exact fun q g u => key (operates o₅) (by simp) (fun s => s₁ (r₁ ▸ q) (by simp [s])) (p.b₁ (r₁ ▸ q) g u)
  · exact fun q g u => num (operates o₅) (p.n₁ (r₁ ▸ q) g u)

/-! ## They are read -/

/-- **The operands are the registers after the finish stage**, if the pair does not stay. -/
structure Reads' (σ : Nat → Bool) (Z : BitVec 5 → Word) (x y : Item) : Prop where
  legal : is isLegal x.insn
  a₀ : is uses₁ x.insn → (keep opA0).eval σ = Z (rs1 x.insn)
  c₀ : is uses₂ x.insn → (keep opC0).eval σ = Z (rs2 x.insn)
  b₀ : (keep opB0).eval σ = Insn.arg x.insn (Z (rs2 x.insn))
  a₁ : run1.on σ → is uses₁ y.insn → (keep opA1).eval σ = Z (rs1 y.insn)
  b₁ : run1.on σ → (keep opB1).eval σ = Insn.arg y.insn (Z (rs2 y.insn))

theorem reads' (p : Hands σ Y x y) (w : Waits σ) (k : Kinds' σ x y) (r : run0.on σ) (s : stay.on σ = false) : Reads' σ (after' σ Y (first' σ)) x y := by
  obtain ⟨il, f₁, f₂, f₃⟩ := w.free₀ r s
  have f₄ := fun r => w.free₁ r s
  have legal : is isLegal x.insn := by simpa [k.illegal] using il
  have now : ∀ {n r}, Operand' σ Y n r → Free σ n → (keep n).eval σ = after' σ Y (first' σ) r := fun o f => (o.now f.wait f.slow f.take).1
  have j := fun r => together_eq (k.join r legal)
  refine ⟨legal, fun u => now (p.a₀ u) f₁, fun u => now (p.c₀ u) f₃, ?_, fun q u => now (p.a₁ q u) (f₄ q).1, fun q => ?_⟩
  · cases u : is uses₂ x.insn && !is isSt x.insn
    · rw [(p.n₀ legal u).value]
      simp [Insn.arg, u]
    · rw [now (p.b₀ legal u) f₂]
      simp only [Insn.arg, u, ite_true]
  · have st := (j q).2.2.2.2.2.1
    cases u : is uses₂ y.insn
    · rw [(p.n₁ q legal u).value]
      simp [Insn.arg, u]
    · rw [now (p.b₁ q legal u) (f₄ q).2]
      simp [Insn.arg, u, st]

end Graphiti.AtomicActions.Rv32.Dual.Quick
