/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickQueue

/-!
# The 200 MHz processor: the instructions before the execute stage

The memory of the instructions is a block memory: it always answers in the next cycle.  So there is always a request on its way,
and a new goal takes one cycle.  As for `Dual`, the queue, the group that arrived and the last request are a chain of program
counters (`Front'`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool} {G G' : Groups} {Q : List Item} {ik : List (Word × Word)} {s : BitVec 30}

set_option maxRecDepth 100000

/-- The registers before the queue. -/
structure Fetching (σ σ' : Nat → Bool) : Prop where
  sends : sent.on σ = (goal.on σ || (!here.on σ || room.on σ))
  valid : ireqV.on σ = sent.on σ ∧ irespR.on σ = sent.on σ ∧ back.on σ = sent.on σ
  addr : ireqA.eval σ = (asks' σ).extractLsb' 1 29 ++ 0#3
  waits : asked.on σ' = true
  arrives : here.on σ' = (asked.on σ && !goal.on σ)
  words : let f := !here.on σ || room.on σ
    word0.eval σ' = (if f then (irespD.eval σ).extractLsb' 0 32 else word0.eval σ) ∧
    word1.eval σ' = (if f then (irespD.eval σ).extractLsb' 32 32 else word1.eval σ) ∧
    hereK0.on σ' = (if f then askK0.on σ else hereK0.on σ) ∧ hereK1.on σ' = (if f then askK1.on σ else hereK1.on σ) ∧
    hereG0.on σ' = (if f then askG0.on σ else hereG0.on σ) ∧ hereG1.on σ' = (if f then askG1.on σ else hereG1.on σ) ∧
    hereId.eval σ' = if f then gid.eval σ else hereId.eval σ
  next : gid.eval σ' = if sent.on σ && !goal.on σ then gid.eval σ + 1#3 else gid.eval σ
  line : askL.eval σ' = if sent.on σ then (asks' σ).extractLsb' 1 29 else askL.eval σ
  /-- The words that will be wanted, and the place after them. -/
  group : (goal.on σ → Goal σ) → sent.on σ → ∃ j₀ j₁ : Bool, askK0.on σ' = !(asks' σ).getLsbD 0 ∧ askK1.on σ' = !j₀ ∧ askG0.on σ' = j₀ ∧
    askG1.on σ' = j₁ ∧ (j₀ → (asks' σ).getLsbD 0 = false) ∧
    (j₀ = false → j₁ = false → pc.eval σ' = ((asks' σ).extractLsb' 1 29 + 1#29) ++ 0#1)
  same : sent.on σ = false → askK0.on σ' = askK0.on σ ∧ askK1.on σ' = askK1.on σ ∧ askG0.on σ' = askG0.on σ ∧
    askG1.on σ' = askG1.on σ ∧ pc.eval σ' = pc.eval σ
  goals : Goal σ'
  newGoal : newPc.eval σ' = if early.on σ then goalM.eval σ else elsewhere.eval σ

theorem fetching (h : ∀ l ∈ lines, l.At σ σ') : Fetching σ σ' := by
  have p := (parts h).2.2.2.2.2.2.2.2.2.2.2.2
  keep a : arrive [arrive] without [1183, 1184, 1100, 1179, 1180, 1181] from h
  keep f : front [front, Predict.look] without [6, 761, 5, 3, 760, 762, 806, 807, 808, 809, 810, 811, 812, 730, 400, 460, 577, 461, 462] from h
  read [loop, Exp.eval_part, Exp.eval_cat, Exp.eval_mux, Exp.eval_num, after_eq] at p
  read [Exp.eval_add, Exp.eval_num] at a
  read [Exp.eval_add, Exp.eval_num] at f
  obtain ⟨-, -, -, -, -, e₁, ad, r₁, nw, w₁, -, h₁, b₁, s₁, v₁, rn, pc', ev, ca, j₀, j₁, -, -, -, -, c₀, c₁, o₁, -, -, n₁, h₂, h₃⟩ := p
  obtain ⟨-, w0, w1, k₀, k₁, g₀, g₁, -, -, hid, gd, -⟩ := a
  obtain ⟨ap, ia, fr, u₀, u₁, cd, -, np, gt, -, gn, gg₀, gg₁, -, -, -, k₂, k₃, g₂, g₃, -, -, al⟩ := f
  rw [← asks'] at ap
  simp only [rn, ap, fr] at *
  refine ⟨by simp only [s₁, ad, e₁], by simp only [v₁, r₁, b₁, s₁, and_self], ia, by simp [w₁], h₁, ⟨w0, w1, k₀, k₁, g₀, g₁, hid⟩, ?_, al, fun hg hs => ?_, fun hs => ?_, ?_, ?_⟩
  · simp only [gd, nw, s₁, ad, e₁]
    grind
  · refine ⟨if goal.on σ then goG0.on σ else jumps0.on σ, if goal.on σ then goG1.on σ else jumps1.on σ, ?_⟩
    have ha : adv.on σ = true := by rw [← s₁, hs]
    simp only [asks', k₂, k₃, g₂, g₃, hs, ha, ite_true, pc', n₁, j₀, j₁, o₁, ev, ca, u₀, u₁, h₂, h₃]
    clear * - hg
    cases hgo : goal.on σ
    · simp
      grind
    · obtain ⟨x₁, x₂, x₃⟩ := hg hgo
      simp [x₃]
      grind
  · have ha : adv.on σ = false := by rw [← s₁, hs]
    simp [k₂, k₃, g₂, g₃, hs, ha, pc']
  · constructor <;> simp only [np, gt, gn, gg₀, gg₁, cd, c₀, c₁, Exp.eval_part] <;> clear * - <;> grind
  · simp [np, cd]

/-! ## What the queue knows of an instruction -/

/-- `f` are the bits that go with the instruction `w`, and `u` is the one that says whether it uses the unit. -/
structure Knows (f : More → Bool) (u : Bool) (w : Word) (g : Bool) : Prop where
  bad : (f .illA || f .illB) = !is isLegal w
  u1 : f .u1 = is uses₁ w
  u2 : f .u2 = is uses₂ w
  wr : f .wr = is writes w
  fU : f .fU = (w.getLsbD 2 && w.getLsbD 4)
  fS : f .fS = (w.getLsbD 5 && !w.getLsbD 2)
  uB : is isLegal w → f .uB = (is uses₂ w && !is isSt w)
  unit : is isLegal w → u = withGuess usesUnit w g

/-- `x` may be followed in the same cycle by `y`, if `x` is legal. -/
def Joins (x y : Item) : Prop := is isLegal x.insn → together x.insn x.guess y.insn y.guess

theorem knows₀ (h : ∀ l ∈ lines, l.At σ σ') : Knows (fun f => (of W0 f).on σ) ((unitOf' W0).on σ) (word0.eval σ) (hereG0.on σ) := by
  have a := (parts h).2.2.2.1
  simp only [arrive', List.forall_mem_append] at a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := about_eq a.1.1.1.1
  have := @unit_legal σ word0 hereG0
  constructor <;> simp_all [of]

theorem knows₁ (h : ∀ l ∈ lines, l.At σ σ') : Knows (fun f => (of W1 f).on σ) ((unitOf' W1).on σ) (word1.eval σ) (hereG1.on σ) := by
  have a := (parts h).2.2.2.1
  simp only [arrive', List.forall_mem_append] at a
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := about_eq a.1.1.1.2
  have := @unit_legal σ word1 hereG1
  constructor <;> simp_all [of, W0, W1]

/-- The registers about the last instruction that entered. -/
structure Lasts (σ : Nat → Bool) (x : Item) : Prop where
  rd : lastRd.eval σ = Insn.rd x.insn
  wr : lastW.on σ = is writes x.insn
  unit : is isLegal x.insn → lastU.on σ = withGuess usesUnit x.insn x.guess
  last : is isLegal x.insn → lastL.on σ = withGuess isLast x.insn x.guess

/-- The two words that arrived, as instructions. -/
def new₀ (σ : Nat → Bool) (G : Groups) : Item := ⟨G.base (hereId.eval σ) ++ 0#1, word0.eval σ, hereG0.on σ, G.after (hereId.eval σ)⟩
def new₁ (σ : Nat → Bool) (G : Groups) : Item := ⟨G.base (hereId.eval σ) ++ 1#1, word1.eval σ, hereG1.on σ, G.after (hereId.eval σ)⟩

theorem lasts_step (h : ∀ l ∈ lines, l.At σ σ') : (enter.on σ → Lasts σ' (if hereK1.on σ then new₁ σ G else new₀ σ G)) ∧
    (enter.on σ = false → lastRd.eval σ' = lastRd.eval σ ∧ lastW.on σ' = lastW.on σ ∧ lastU.on σ' = lastU.on σ ∧ lastL.on σ' = lastL.on σ) := by
  have k₀ := knows₀ h
  have k₁ := knows₁ h
  have a := (parts h).2.2.2.1
  keep b : arrive [arrive] without [1183, 1184, 1100, 1179, 1180, 1181] from h
  have l₀ := @unit_legal σ word0 hereG0
  have l₁ := @unit_legal σ word1 hereG1
  simp only [arrive', List.forall_mem_append] at a
  replace a := a.2
  read [Exp.eval_part] at a
  have w₀ := k₀.wr
  have w₁ := k₁.wr
  simp only [of] at w₀ w₁
  clear h k₀ k₁
  replace b := b.2
  constructor <;> intro e
  · cases k : hereK1.on σ <;> simp only [ite_true, ite_false, Bool.false_eq_true] <;> constructor <;>
      simp only [a, b, e, k, w₀, w₁, new₀, new₁, Insn.rd, ite_true, ite_false, Bool.false_eq_true] <;> grind
  · simp [a, b, e]

/-- **What the circuit says about the first and the second word**: may they join the instruction before them? -/
theorem joins_new (h : ∀ l ∈ lines, l.At σ σ') :
    (∀ x, hereK0.on σ → Lasts σ x → (of W0 .jR).on σ → (of W0 .jK).on σ → Joins x (new₀ σ G)) ∧
    (hereK0.on σ → (of W1 .jR).on σ → (of W1 .jK).on σ → Joins (new₀ σ G) (new₁ σ G)) ∧
    (∀ x, hereK0.on σ = false → Lasts σ x → (of W1 .jR).on σ → (of W1 .jK).on σ → Joins x (new₁ σ G)) := by
  have k₀ := knows₀ h
  have l₀ := @unit_legal σ word0 hereG0
  have a := (parts h).2.2.2.1
  simp only [arrive', List.forall_mem_append] at a
  have m₀ := meets_eq a.1.1.2 rfl Exp.eval_mux
  have m₁ := meets_eq a.1.2 (r := Insn.rd (word0.eval σ)) rfl rfl
  have b := a.1.1.1.1
  replace a := a.2
  read [Exp.eval_part, Exp.eval_mux] at a
  have w₀ := k₀.wr
  simp only [about, List.forall_mem_cons, Line.at_wire_bit] at b
  have b : (wr' W0).on σ = ((rdSome W0).on σ && (wr3 W0).on σ) := by simp only [b, Exp.on_and]
  simp only [of, b] at w₀
  refine ⟨fun x g l r k e => ?_, fun g r k e => ?_, fun x g l r k e => ?_⟩
  · have := l.unit e
    have := l.last e
    simp only [of, a, m₀, g, ite_true] at r k
    have := fits_joins k (r := lastRd.eval σ) (x := lastW.on σ) (by simpa only [Exp.on_not, Bool.not_eq_true'] using r)
    simp_all [together, new₀, l.rd, l.wr]
  · simp only [of, a, m₁, g, ite_true] at r k
    have := fits_joins k (r := Insn.rd (word0.eval σ)) (x := is writes (word0.eval σ)) (by
      rw [← w₀, Insn.rd]
      cases hr : (rdSome W0).on σ <;> simp only [hr, Bool.false_and, Bool.true_and, Bool.and_true, Bool.not_eq_true'] at r ⊢
      simpa [Exp.eval_part] using r)
    simp_all [together, new₀, new₁]
  · have := l.unit e
    have := l.last e
    simp only [of, a, m₀, g, ite_false, Bool.false_eq_true] at r k
    have := fits_joins k (r := lastRd.eval σ) (x := lastW.on σ) (by simpa only [Exp.on_not, Bool.not_eq_true'] using r)
    simp_all [together, new₁, l.rd, l.wr]

/-! ## The queue in a cycle -/

/-- `Q` is in the queue. -/
structure Queue' (σ : Nat → Bool) (G : Groups) (Q : List Item) : Prop where
  full : full.eval σ = bar Q.length
  size : Q.length ≤ 4
  items : ∀ i (h : i < Q.length), Q[i] = itemAt σ G i ∧ Knows (fun f => (more i f).on σ) ((queue i .unit).on σ) Q[i].insn Q[i].guess
  joins : ∀ i (h : i + 1 < Q.length), (more (i + 1) .jR).on σ → (more (i + 1) .jK).on σ → Joins Q[i] Q[i + 1]
  last : ∀ x ∈ Q.getLast?, Lasts σ x
  /-- The numbers of the groups are not used again too early. -/
  near : ∀ i < Q.length, 0 < (gid.eval σ - (queue i .gid).eval σ).toNat ∧
    (gid.eval σ - (queue i .gid).eval σ).toNat ≤ Q.length - i + (here.on σ).toNat

/-- The table of the groups in the next cycle. -/
def noted (σ : Nat → Bool) (G : Groups) : Groups := fun i => if sent.on σ ∧ i = gid.eval σ then askL.eval σ ++ pc.eval σ else G i

/-- What the queue holds after this cycle comes from the queue, or it is one of the two words that arrived. -/
theorem queued_get' (hn : enter.on σ → here.on σ) {i : Nat} (hi : i < (queued σ G Q).length) :
    (∃ h : i + leaves σ < Q.length, (queued σ G Q)[i] = Q[i + leaves σ]) ∨
    enter.on σ ∧ Q.length - leaves σ ≤ i ∧ (queued σ G Q)[i] = if i = Q.length - leaves σ ∧ hereK0.on σ then new₀ σ G else new₁ σ G := by
  have len := hi
  simp only [queued, List.getElem_append, List.length_drop, List.getElem_drop]
  split
  · exact .inl ⟨by omega, by simp [Nat.add_comm]⟩
  · right
    simp only [queued, List.length_append, List.length_drop] at len
    by_cases he : enter.on σ
    · simp only [he, ite_true] at len ⊢
      rw [arrived_get (hn he)]
      grind [new₀, new₁]
    · simp [he] at len
      omega

theorem queued_length' (hn : enter.on σ → here.on σ) : (queued σ G Q).length = Q.length - leaves σ + enters σ := by
  simp only [queued, List.length_append, List.length_drop, enters]
  split
  · rw [arrived_length (hn ‹_›)]
  · rfl

/-- What a place of the queue gets, seen from the list. -/
theorem got_eq (h : ∀ l ∈ lines, l.At σ σ') (hq : Queue' σ G Q) (hn : enter.on σ → here.on σ) (four : (queued σ G Q).length ≤ 4)
    {i : Nat} (hi : i < (queued σ G Q).length) :
    (∃ h : i + leaves σ < Q.length, (queued σ G Q)[i] = Q[i + leaves σ] ∧
      ∀ {α : Type} (v : Nat → α) e₀ e₁, next' σ i v e₀ e₁ = v (i + leaves σ)) ∨
    enter.on σ ∧ i = Q.length - leaves σ ∧ hereK0.on σ ∧ (queued σ G Q)[i] = new₀ σ G ∧
      (∀ {α : Type} (v : Nat → α) e₀ e₁, next' σ i v e₀ e₁ = e₀) ∨
    enter.on σ ∧ Q.length - leaves σ ≤ i ∧ (hereK0.on σ → i = Q.length - leaves σ + 1) ∧ (queued σ G Q)[i] = new₁ σ G ∧
      ∀ {α : Type} (v : Nat → α) e₀ e₁, next' σ i v e₀ e₁ = e₁ := by
  have m := fun {α : Type} (v : Nat → α) e₀ e₁ => moves_eq h hq.size hq.full (v := v) (e₀ := e₀) (e₁ := e₁) (i := i) (by omega)
  have len := queued_length' (G := G) (Q := Q) hn
  rcases queued_get' hn hi with ⟨h, e⟩ | ⟨he, hl, e⟩
  · refine .inl ⟨h, e, fun v e₀ e₁ => ?_⟩
    rw [m, ite_eq_left (by omega)]
  · right
    by_cases k : i = Q.length - leaves σ ∧ hereK0.on σ = true
    · refine .inl ⟨he, k.1, k.2, by rw [e, ite_eq_left k], fun v e₀ e₁ => ?_⟩
      rw [m, ite_eq_right (by omega), ite_eq_left k]
    · refine .inr ⟨he, hl, by grind [enters], by rw [e, ite_eq_right k], fun v e₀ e₁ => ?_⟩
      rw [m, ite_eq_right (by omega), ite_eq_right k]

theorem more_near (g k : BitVec 3) (h : (g - k).toNat < 7) : (g + 1#3 - k).toNat = (g - k).toNat + 1 := by
  simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
  omega

/-- **The queue in a cycle without a new goal.** -/
theorem queue_step' (h : ∀ l ∈ lines, l.At σ σ') (hq : Queue' σ G Q) (stays : goal.on σ = false)
    (hk : here.on σ → gid.eval σ - hereId.eval σ = 1#3 ∧ (hereK0.on σ ∨ hereK1.on σ)) (hw : asked.on σ = false → Q = [] ∧ here.on σ = false) :
    Queue' σ' (noted σ G) (queued σ G Q) := by
  have m := moves' h
  have f := fetching h
  have hn : enter.on σ → here.on σ := by simp +contextual [m.enter]
  have len := queued_length' (G := G) (Q := Q) hn
  have full' := full_step m hq.size hq.full (fun e => (hk (hn e)).2)
  have size := hq.size
  have four : (queued σ G Q).length ≤ 4 := by
    have r := m.room
    have e := m.enter
    rw [hq.full] at r
    clear m f full'
    generalize Q.length = n at *
    interval_cases n <;> simp [bar] at r <;> grind [enters]
  have get := fun i hi => got_eq (i := i) h hq hn four hi
  have near : ∀ i < (queued σ G Q).length, (0 < (gid.eval σ' - (queue i .gid).eval σ').toNat ∧
      (gid.eval σ' - (queue i .gid).eval σ').toNat ≤ (queued σ G Q).length - i + (here.on σ').toNat) ∧
      (queue i .gid).eval σ' ≠ gid.eval σ := by
    intro i hi
    have near := hq.near (i + leaves σ)
    have g := get i hi
    have last : ((queue i .gid).eval σ' = (queue (i + leaves σ) .gid).eval σ ∧ i + leaves σ < Q.length) ∨
        enter.on σ ∧ (queue i .gid).eval σ' = hereId.eval σ := by
      have := m.fields i (by omega) .gid (by simp)
      simp only [ent0, ent1, entry0, entry1] at this
      grind
    have grows : enter.on σ → 0 < enters σ := by grind [enters]
    have wait : here.on σ = false → asked.on σ = false → False := by
      intro e a
      simp [hw a, queued, show enter.on σ = false by grind] at hi
    have e := m.enter
    rw [f.next, f.sends, f.arrives, stays]
    simp only [stays, Bool.not_false, Bool.and_true, Bool.false_or] at e ⊢
    clear get full' m f hq
    have ha : asked.on σ = false → here.on σ = false := fun a => (hw a).2
    rcases last with ⟨e', h⟩ | ⟨h, e'⟩
    · have near := near h
      refine ⟨?_, by rw [e']; intro h; simp [h] at near⟩
      have := (here.on σ).toNat_le
      have more := more_near _ _ (show (gid.eval σ - (queue (i + leaves σ) .gid).eval σ).toNat < 7 by omega)
      rw [e']
      cases hs : asked.on σ <;> cases hh : here.on σ <;> cases hr : room.on σ <;>
        simp [hs, hh, hr, e, more, -BitVec.toNat_sub, -BitVec.toNat_add] at near wait ha grows ⊢ <;>
        generalize (gid.eval σ - (queue (i + leaves σ) .gid).eval σ).toNat = d at * <;> omega
    · have one := (hk (hn h)).1
      refine ⟨?_, by rw [e']; intro h; simp [h] at one⟩
      have more := more_near (gid.eval σ) (hereId.eval σ) (by simp [one])
      rw [e']
      rw [one] at more
      have : room.on σ = true := by grind
      have : asked.on σ = true := by grind
      simp only [*, ite_true, Bool.or_true, Bool.toNat_true, BitVec.toNat_ofNat]
      omega
  refine ⟨by simpa [stays, len] using full', four, fun i hi => ?_, fun i hi j₁ j₂ => ?_, fun x hx => ?_, fun i hi => (near i hi).1⟩
  · have near := (near i hi).2
    have same : (noted σ G).base ((queue i .gid).eval σ') = G.base ((queue i .gid).eval σ') ∧
        (noted σ G).after ((queue i .gid).eval σ') = G.after ((queue i .gid).eval σ') := by simp [noted, near, Groups.base, Groups.after]
    have m₁ := m.fields i (by omega)
    have m₂ := m.bits i (by omega)
    have k₀ := knows₀ h
    have k₁ := knows₁ h
    clear near f full'
    simp only [itemAt, same]
    rcases get i hi with ⟨h, e, l⟩ | ⟨h, l, g, e, l⟩ | ⟨h, l, g, e, l⟩ <;> simp only [l] at m₁ m₂ <;>
      have m₃ := Exp.bit_inj.mp (m₁ .unit (by simp)) <;> have m₄ := Exp.bit_inj.mp (m₁ .guess (by simp)) <;>
      simp only [Exp.bit_inj] at m₂ <;> rw [e] <;> simp only [m₂, m₃]
    · obtain ⟨i₁, i₂⟩ := hq.items _ h
      simpa [i₁, itemAt, m₁, m₄] using i₂
    · simpa [new₀, m₁, m₄, ent0, entry0] using k₀
    · simpa [new₁, m₁, m₄, ent1, entry1] using k₁
  · have m₁ := m.bits (i + 1) (by omega)
    obtain ⟨p₀, p₁, p₂⟩ := joins_new (G := G) h
    have l := hq.last
    have g := get i (by omega)
    rw [List.getLast?_eq_getElem?] at l
    clear near f full'
    rcases get (i + 1) hi with ⟨h, e, l'⟩ | ⟨h, l', k, e, l'⟩ | ⟨h, l', k, e, l'⟩ <;> simp only [l', Exp.bit_inj] at m₁ <;> rw [m₁] at j₁ j₂ <;> rw [e]
    · have := hq.joins (i + leaves σ) (by omega) (by simpa [Nat.add_right_comm] using j₁) (by simpa [Nat.add_right_comm] using j₂)
      grind
    · grind
    · by_cases k : hereK0.on σ = true
      · grind
      · have : i + 1 = Q.length - leaves σ := by grind [enters]
        grind
  · obtain ⟨n, y⟩ := lasts_step (G := G) h
    rw [List.getLast?_eq_getElem?] at hx
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    have l := hq.last
    rw [List.getLast?_eq_getElem?] at l
    have g := get _ hb
    by_cases e : enter.on σ = true
    · have := (hk (hn e)).2
      replace n := n e
      have : (queued σ G Q)[(queued σ G Q).length - 1] = if hereK1.on σ then new₁ σ G else new₀ σ G := by grind [enters]
      rwa [this]
    · have none : enters σ = 0 := by simp [enters, e]
      have : (queued σ G Q)[(queued σ G Q).length - 1] = Q[Q.length - 1]'(by omega) := by grind
      rw [this]
      obtain ⟨a, b, c, d⟩ := l (Q[Q.length - 1]'(by omega)) (by grind)
      constructor <;> simp_all

/-! ## The front in a cycle -/

/-- **The first half of the processor**: from `s`, there are the instructions `Q`, then those that arrived, and those of the last
request.  `ik` are the words that the memory has answered. -/
structure Front' (σ : Nat → Bool) (G : Groups) (ik : List (Word × Word)) (s : BitVec 30) (Q : List Item) : Prop where
  queue : Queue' σ G Q
  chain : ∃ m, Chain s (Q ++ arrived σ G) m ∧ Asked σ m
  kept : ∀ x ∈ Q ++ arrived σ G, (x.addr ++ 0#2, x.insn) ∈ ik
  here : here.on σ → gid.eval σ - hereId.eval σ = 1#3 ∧ (hereK0.on σ ∨ hereK1.on σ)
  /-- Before the first request. -/
  first : asked.on σ = false → Q = [] ∧ Dual.here.on σ = false

/-- The answer of the instruction memory: two more words that are known. -/
def answered' (σ : Nat → Bool) (ik : List (Word × Word)) : List (Word × Word) :=
  if asked.on σ ∧ sent.on σ then ((askL.eval σ ++ 1#1) ++ 0#2, irespD.eval σ |>.extractLsb' 32 32) ::
    ((askL.eval σ ++ 0#1) ++ 0#2, irespD.eval σ |>.extractLsb' 0 32) :: ik else ik

theorem asked_new' (a : Fetching σ σ') (hg : goal.on σ → Goal σ) (hs : sent.on σ) : Asked σ' (asks' σ) := by
  obtain ⟨j₀, j₁, k₀, k₁, g₀, g₁, h₀, h₁⟩ := a.group hg hs
  simp only [Asked, a.waits, a.line, hs, ite_true, k₀, k₁, g₀, g₁]
  refine ⟨by grind, fun _ _ => ?_⟩
  simpa using items_chain h₀ h₁

/-- **The front in a cycle without a new goal**: some instructions leave the queue, and the chain goes on. -/
theorem front_step' (h : ∀ l ∈ lines, l.At σ σ') (i : Front' σ G ik s Q) (stays : goal.on σ = false) :
    ∃ s', Chain s (Q.take (leaves σ)) s' ∧ Front' σ' (noted σ G) (answered' σ ik) s' (queued σ G Q) := by
  have a := fetching h
  have q := queue_step' h i.queue stays i.here i.first
  have he := (moves' h).enter
  obtain ⟨w0, w1, k₀, k₁, g₀, g₁, hid⟩ := a.words
  have sends := a.sends
  simp only [stays, Bool.false_or, Bool.not_false, Bool.and_true] at sends he
  obtain ⟨m, chain, asks⟩ := i.chain
  rw [← List.take_append_drop (leaves σ) Q, List.append_assoc, chain_append] at chain
  obtain ⟨s', c₁, c₂⟩ := chain
  have first := i.first
  -- the words that arrive now
  let E := if asked.on σ ∧ sent.on σ then items (askL.eval σ) (askK0.on σ) (askK1.on σ) (askG0.on σ) (askG1.on σ) ((irespD.eval σ).extractLsb' 0 32)
    ((irespD.eval σ).extractLsb' 32 32) (pc.eval σ) else []
  have list : queued σ G Q ++ arrived σ' (noted σ G) = Q.drop (leaves σ) ++ (arrived σ G ++ E) := by
    simp only [queued, List.append_assoc, he]
    have base : ∀ {x : BitVec 29} {y : BitVec 30}, (x ++ y).extractLsb' 30 29 = x ∧ (x ++ y).extractLsb' 0 30 = y := ⟨by by_bits, by by_bits⟩
    by_cases hs : sent.on σ = true
    · have new : noted σ G (gid.eval σ) = askL.eval σ ++ pc.eval σ := by simp [noted, hs]
      simp only [arrived, a.arrives, stays, w0, w1, k₀, k₁, g₀, g₁, hid, ← sends, hs, Groups.base, Groups.after, E, new, base, ite_true, and_true]
      cases ha : asked.on σ <;> cases hh : here.on σ <;> cases hr : room.on σ <;> simp [hs, hh, hr, ha] at sends first ⊢
    · have : noted σ G = G := by funext; simp [noted, hs]
      simp only [arrived, a.arrives, stays, w0, w1, k₀, k₁, g₀, g₁, hid, ← sends, hs, this, E]
      cases ha : asked.on σ <;> cases hh : here.on σ <;> cases hr : room.on σ <;> simp [hs, hh, hr, ha] at sends first ⊢
  refine ⟨s', c₁, q, ?_, ?_, ?_, by simp [a.waits]⟩
  · rw [list, ← List.append_assoc]
    simp only [chain_append (l' := E)]
    have new := asked_new' a (by simp [stays])
    rw [asks', stays] at new
    by_cases hs : sent.on σ = true
    · refine ⟨pc.eval σ, ⟨m, c₂, ?_⟩, by simpa using new hs⟩
      by_cases ha : asked.on σ = true
      · simp only [Asked, ha, ite_true] at asks
        simpa only [E, ha, hs, and_self, ite_true] using asks.2 _ _
      · simpa [Asked, ha, E, Chain] using asks
    · have ha : asked.on σ = true := by
        by_contra ha
        simp [first (by simpa using ha), hs] at sends
      obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := a.same (by simpa using hs)
      refine ⟨m, ⟨m, c₂, by simp [E, hs, Chain]⟩, ?_⟩
      simpa [Asked, a.waits, hs, ha, e₁, e₂, e₃, e₄, e₅, a.line] using asks
  · intro x hx
    rw [list, ← List.append_assoc, List.mem_append] at hx
    rcases hx with hx | hx
    · have := i.kept x (by grind [List.mem_of_mem_drop])
      simp only [answered']
      split <;> simp [this]
    · by_cases hn : asked.on σ = true ∧ sent.on σ = true
      · simp only [E, hn, and_self, ite_true, items] at hx
        simp only [answered', hn, and_self, ite_true]
        grind
      · simp [E, hn] at hx
  · intro h'
    rw [a.next, hid, k₀, k₁]
    simp only [a.arrives, stays, Bool.not_false, Bool.and_true] at h'
    by_cases hs : sent.on σ = true
    · simp only [Asked, h', ite_true] at asks
      simp only [← sends, hs, stays, Bool.not_false, Bool.and_self, ite_true, asks.1, and_true]
      grind
    · simp only [← sends, hs, Bool.false_eq_true, ite_false, Bool.false_and]
      refine i.here ?_
      grind

/-- **The front when there is a new goal.** -/
theorem front_starts' (h : ∀ l ∈ lines, l.At σ σ') (hg : Goal σ) (starts : goal.on σ) : Front' σ' (noted σ G) ik (newPc.eval σ) [] := by
  have a := fetching h
  have none : here.on σ' = false := by simp [a.arrives, starts]
  have empty : full.eval σ' = 0#4 := by simp [(moves' h).full, starts]
  have new := asked_new' a (fun _ => hg) (by simp [a.sends, starts])
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨newPc.eval σ, by simp [arrived, none, Chain], by simpa [asks', starts] using new⟩, ?_, ?_, ?_⟩ <;>
    simp [arrived, none, empty, bar, a.waits]

end Graphiti.AtomicActions.Rv32.Dual.Quick

#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.front_step'
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.front_starts'
