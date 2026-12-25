/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Front

/-!
# The instructions that were fetched

The instructions from the queue to the last request make a chain: each one is where the circuit
guesses that the one before it goes.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering

/-- An instruction, with its address, and the guess "it jumps to `after`". -/
structure Item where
  addr : BitVec 30
  insn : Word
  guess : Bool
  after : BitVec 30

/-- Where the circuit goes on. -/
def Item.next (x : Item) : BitVec 30 := if x.guess then x.after else x.addr + 1#30

def Chain : BitVec 30 → List Item → BitVec 30 → Prop
  | s, [], e => s = e
  | s, x :: l, e => x.addr = s ∧ Chain x.next l e

theorem chain_append {s e : BitVec 30} {l l' : List Item} : Chain s (l ++ l') e ↔ ∃ m, Chain s l m ∧ Chain m l' e := by
  induction l generalizing s with
  | nil => simp [Chain]
  | cons x l ih => simp [Chain, ih, and_assoc]

/-- The program wants those of the two words at `L` that have `k₀` and `k₁`. -/
def items (L : BitVec 29) (k₀ k₁ g₀ g₁ : Bool) (w₀ w₁ : Word) (a : BitVec 30) : List Item :=
  (if k₀ then [⟨L ++ 0#1, w₀, g₀, a⟩] else []) ++ if k₁ then [⟨L ++ 1#1, w₁, g₁, a⟩] else []

/-- A group that starts at `p`: only its last instruction may jump. -/
theorem items_chain {p a : BitVec 30} {j₀ j₁ : Bool} {w₀ w₁ : Word} (h₀ : j₀ → p.getLsbD 0 = false)
    (h : j₀ = false → j₁ = false → a = (p.extractLsb' 1 29 + 1#29) ++ 0#1) :
    Chain p (items (p.extractLsb' 1 29) (!p.getLsbD 0) (!j₀) j₀ j₁ w₀ w₁ a) a := by
  have hp : p = p.extractLsb' 1 29 ++ BitVec.ofBool (p.getLsbD 0) := by by_bits
  generalize p.extractLsb' 1 29 = L, p.getLsbD 0 = b at *
  subst hp
  cases b <;> cases j₀ <;> cases j₁ <;> simp_all [items, Chain, Item.next, step₀, step₁]

/-! ## The nets -/

/-- For each group: its address, and what was fetched after it. -/
abbrev Groups := BitVec 3 → BitVec 59

def Groups.base (G : Groups) (k : BitVec 3) : BitVec 29 := (G k).extractLsb' 30 29
def Groups.after (G : Groups) (k : BitVec 3) : BitVec 30 := (G k).extractLsb' 0 30

section

variable (σ : Nat → Bool) (G : Groups)

/-- The place `i` of the queue. -/
def itemAt (i : Nat) : Item :=
  ⟨G.base ((queue i .gid).eval σ) ++ (queue i .slot).eval σ, (queue i .insn).eval σ, (queue i .guess).on σ,
    G.after ((queue i .gid).eval σ)⟩

/-- The group that arrived. -/
def arrived : List Item :=
  if here.on σ then items (G.base (hereId.eval σ)) (hereK0.on σ) (hereK1.on σ) (hereG0.on σ) (hereG1.on σ)
    (word0.eval σ) (word1.eval σ) (G.after (hereId.eval σ)) else []

/-- From `m`, the words of the last request go to `pc`. -/
def Asked (m : BitVec 30) : Prop :=
  if asked.on σ then (askK0.on σ ∨ askK1.on σ) ∧ ∀ w₀ w₁, Chain m (items (askL.eval σ) (askK0.on σ) (askK1.on σ) (askG0.on σ) (askG1.on σ) w₀ w₁ (pc.eval σ))
    (pc.eval σ) else m = pc.eval σ

/-- `Q` is in the queue. -/
structure Queue (Q : List Item) : Prop where
  full : full.eval σ = bar Q.length
  size : Q.length ≤ 4
  room : room.on σ → Q.length ≤ 2
  items : ∀ i (h : i < Q.length), Q[i] = itemAt σ G i ∧ (queue i .unit).on σ = withGuess usesUnit Q[i].insn Q[i].guess
  joins : ∀ i (h : i + 1 < Q.length), (queue (i + 1) .joins).on σ → together Q[i].insn Q[i].guess Q[i + 1].insn Q[i + 1].guess
  last : ∀ x ∈ Q.getLast?, lastRd.eval σ = Insn.rd x.insn ∧ lastW.on σ = is writes x.insn ∧
    lastU.on σ = withGuess usesUnit x.insn x.guess ∧ lastL.on σ = withGuess isLast x.insn x.guess
  /-- The numbers of the groups are not used again too early. -/
  near : ∀ i < Q.length, 0 < (gid.eval σ - (queue i .gid).eval σ).toNat ∧
    (gid.eval σ - (queue i .gid).eval σ).toNat ≤ Q.length - i + (here.on σ).toNat

/-- **The first half of the processor**: from `s`, there are the instructions `Q`, then those that arrived, and those of the last
request. -/
structure Front (ik : List (Word × Word)) (s : BitVec 30) (Q : List Item) : Prop where
  queue : Queue σ G Q
  chain : ∃ m, Chain s (Q ++ arrived σ G) m ∧ Asked σ m
  kept : ∀ x ∈ Q ++ arrived σ G, (x.addr ++ 0#2, x.insn) ∈ ik
  here : here.on σ → gid.eval σ - hereId.eval σ = 1#3 ∧ (hereK0.on σ ∨ hereK1.on σ)

/-- Where the circuit goes after a wrong guess, and what it guesses for this address. -/
structure Goal : Prop where
  even : goG0.on σ → (newPc.eval σ).getLsbD 0 = false
  table : goTable.on σ = (goG0.on σ || goG1.on σ)
  next : goNext.eval σ = (newPc.eval σ).extractLsb' 1 29 + 1#29

end

/-! ## A cycle -/

variable {σ σ' : Nat → Bool} {G : Groups} {Q : List Item}

/-- The queue after this cycle. -/
def queued (σ : Nat → Bool) (G : Groups) (Q : List Item) : List Item := Q.drop (leaves σ) ++ if enter.on σ then arrived σ G else []

theorem arrive_enters (ha : ∀ l ∈ arrive, l.At σ σ') (h : enter.on σ) : here.on σ ∧ room.on σ ∧ goal.on σ = false := by
  simp only [arrive, List.forall_mem_cons, Line.at_wire_bit, Exp.on_and, Exp.on_not] at ha
  simpa [h, and_assoc] using ha.1

theorem arrived_length (h : here.on σ) : (arrived σ G).length = (if hereK0.on σ then 1 else 0) + (if hereK1.on σ then 1 else 0) := by
  simp only [arrived, h, items, ite_true, List.length_append]
  split <;> split <;> rfl

theorem arrived_get (h : here.on σ) {i : Nat} (hi : i < (arrived σ G).length) : (arrived σ G)[i] =
    if i = 0 ∧ hereK0.on σ then ⟨G.base (hereId.eval σ) ++ 0#1, word0.eval σ, hereG0.on σ, G.after (hereId.eval σ)⟩
    else ⟨G.base (hereId.eval σ) ++ 1#1, word1.eval σ, hereG1.on σ, G.after (hereId.eval σ)⟩ := by
  have := arrived_length (G := G) h
  simp only [arrived, h, items, ite_true] at hi this ⊢
  by_cases h₀ : hereK0.on σ = true <;> by_cases h₁ : hereK1.on σ = true <;> simp [h₀, h₁] at hi ⊢ <;>
    rcases i with _ | _ | i <;> (simp at hi ⊢; try omega)

theorem queued_length (ha : ∀ l ∈ arrive, l.At σ σ') : (queued σ G Q).length = Q.length - leaves σ + enters σ := by
  simp only [queued, List.length_append, List.length_drop, enters]
  split
  · rw [arrived_length (arrive_enters ha ‹_›).1]
  · rfl

/-- One more place of the queue. -/
theorem queued_get (ha : ∀ l ∈ arrive, l.At σ σ') {i : Nat} (hi : i < (queued σ G Q).length) :
    (∃ h : i + leaves σ < Q.length, (queued σ G Q)[i] = Q[i + leaves σ]) ∨
    enter.on σ ∧ Q.length - leaves σ ≤ i ∧ (queued σ G Q)[i] = if i = Q.length - leaves σ ∧ hereK0.on σ then
        ⟨G.base (hereId.eval σ) ++ 0#1, word0.eval σ, hereG0.on σ, G.after (hereId.eval σ)⟩
      else ⟨G.base (hereId.eval σ) ++ 1#1, word1.eval σ, hereG1.on σ, G.after (hereId.eval σ)⟩ := by
  have len := hi
  simp only [queued, List.getElem_append, List.length_drop, List.getElem_drop]
  split
  · exact .inl ⟨by omega, by simp [Nat.add_comm]⟩
  · right
    simp only [queued, List.length_append, List.length_drop] at len
    by_cases he : enter.on σ
    · simp only [he, ite_true] at len ⊢
      rw [arrived_get (arrive_enters ha he).1]
      grind
    · simp [he] at len
      omega

theorem queue_step (ha : ∀ l ∈ arrive, l.At σ σ') (hh : ∀ l ∈ held, l.At σ σ') (hq : Queue σ G Q) (stays : goal.on σ = false)
    (hk : here.on σ → hereK0.on σ ∨ hereK1.on σ) :
    full.eval σ' = bar (queued σ G Q).length ∧ (queued σ G Q).length ≤ 4 ∧ (room.on σ' → (queued σ G Q).length ≤ 2) ∧
    ∀ i (h : i < (queued σ G Q).length), (queued σ G Q)[i] = itemAt σ' G i ∧
      (queue i .unit).on σ' = withGuess usesUnit (queued σ G Q)[i].insn (queued σ G Q)[i].guess := by
  obtain ⟨hf, hm⟩ := queue_moves hh hq.size hq.full (fun h => hq.room (arrive_enters ha h).2.1) (fun h => hk (arrive_enters ha h).1)
  have four : (queued σ G Q).length ≤ 4 := by
    have := hq.size
    have := hq.room
    have := arrive_enters ha
    rw [queued_length ha]
    grind [enters]
  simp only [stays, Bool.false_eq_true, ite_false, ← queued_length (G := G) (Q := Q) ha] at hf
  refine ⟨hf, four, ?_, fun i hi => ?_⟩
  · simp only [held, List.forall_mem_append, List.forall_mem_cons] at hh
    obtain ⟨-, -, h₁, h₂, -⟩ := hh
    rw [Line.at_reg] at h₁
    rw [Line.at_reg_bit, Exp.on_not, Exp.on_part, ← h₁, hf] at h₂
    rw [h₂]
    clear hf h₁ hm
    generalize (queued σ G Q).length = n at four ⊢
    interval_cases n <;> decide
  · have m := hm i (by omega)
    rcases queued_get ha hi with ⟨h, e⟩ | ⟨he, hl, e⟩
    · obtain ⟨h₁, h₂⟩ := hq.items _ h
      have m := fun f => (m f).trans (ite_eq_left (by omega))
      rw [e, ← h₂]
      exact ⟨by simp only [h₁, itemAt, m, Exp.bit_inj.mp (m .guess)], Exp.bit_inj.mp (m .unit)⟩
    · have m := fun f => (m f).trans (ite_eq_right (by omega))
      rw [e]
      by_cases hc : i = Q.length - leaves σ ∧ hereK0.on σ = true <;> simp only [hc, and_self, ite_true, ite_false] at m ⊢ <;>
        exact ⟨by simp [itemAt, m, entry0, entry1, Exp.bit_inj.mp (m .guess)], by
          simp [Exp.bit_inj.mp (m .unit), entry0, entry1, usesUnit_on]⟩

theorem joins_step (ha : ∀ l ∈ arrive, l.At σ σ') (hh : ∀ l ∈ held, l.At σ σ') (hq : Queue σ G Q)
    (hk : here.on σ → hereK0.on σ ∨ hereK1.on σ) (four : (queued σ G Q).length ≤ 4) :
    (∀ i (h : i + 1 < (queued σ G Q).length), (queue (i + 1) .joins).on σ' →
      together (queued σ G Q)[i].insn (queued σ G Q)[i].guess (queued σ G Q)[i + 1].insn (queued σ G Q)[i + 1].guess) ∧
    ∀ x ∈ (queued σ G Q).getLast?, lastRd.eval σ' = Insn.rd x.insn ∧ lastW.on σ' = is writes x.insn ∧
      lastU.on σ' = withGuess usesUnit x.insn x.guess ∧ lastL.on σ' = withGuess isLast x.insn x.guess := by
  obtain ⟨-, hm⟩ := queue_moves hh hq.size hq.full (fun h => hq.room (arrive_enters ha h).2.1) (fun h => hk (arrive_enters ha h).1)
  have enters' := @arrive_enters _ _ ha
  have size := hq.size
  have len := queued_length (G := G) (Q := Q) ha
  have get := @queued_get _ _ G Q ha
  simp only [arrive, List.forall_mem_cons, Line.at_wire_bit, ↓Line.at_load_bit, Line.at_load, pairs_on, Exp.eval_mux, Exp.on_mux,
    usesUnit_on, isLast_on, Exp.eval_part] at ha
  obtain ⟨-, j₀, j₁, -, -, -, -, -, -, -, -, -, -, -, l₁, l₂, l₃, l₄, -⟩ := ha
  rw [writes_on] at j₁
  rw [writes_on, writes_on] at l₂
  have last : ∀ i (h : i < Q.length), i + 1 = Q.length → _ := fun i h e => hq.last Q[i] (by simp [List.getLast?_eq_getElem?, ← e])
  constructor
  · intro i hi hj
    have m := hm (i + 1) (by omega) .joins
    rw [← apply_ite (Exp.eval σ), ← apply_ite (Exp.eval σ), Exp.bit_inj, hj] at m
    rcases get hi with ⟨h, e⟩ | ⟨he, hl, e⟩
    · obtain ⟨h', e'⟩ | ⟨-, hl', -⟩ := get (i := i) (by omega)
      · rw [e, e']
        have := hq.joins (i + leaves σ) (by omega)
        grind
      · omega
    · obtain ⟨h', e'⟩ | ⟨-, hl', e'⟩ := get (i := i) (by omega)
      · obtain ⟨p₁, p₂, p₃, p₄⟩ := last (i + leaves σ) h' (by omega)
        rw [e, e']
        simp only [p₁, p₂, p₃, p₄] at j₀ j₁
        have : i + 1 = Q.length - leaves σ := by omega
        by_cases hc : hereK0.on σ = true <;> simp [hc, this, together, entry0, entry1] at m j₀ j₁ ⊢ <;> grind
      · rw [e, e']
        have : i = Q.length - leaves σ := by grind [enters]
        have hc : hereK0.on σ = true := by grind [enters]
        simp [hc, this, together, entry1] at m j₁ ⊢
        grind
  · intro x hx
    rw [List.getLast?_eq_getElem?] at hx
    obtain ⟨hb, rfl⟩ := List.getElem?_eq_some_iff.mp hx
    rcases get hb with ⟨h, e⟩ | ⟨he, hl, e⟩
    · have : enter.on σ = false := by grind [enters]
      have := last _ h (by grind [enters])
      simp_all
    · rw [e]
      have : hereK1.on σ = true ∧ (hereK0.on σ = true → (queued σ G Q).length - 1 ≠ Q.length - leaves σ) ∨
          hereK1.on σ = false ∧ hereK0.on σ = true ∧ (queued σ G Q).length - 1 = Q.length - leaves σ := by
        have := hk (enters' he).1
        grind [enters]
      rcases this with ⟨h₁, h₀⟩ | ⟨h₁, h₀, h⟩
      · rw [ite_eq_right (by grind)]
        simp [*]
      · rw [ite_eq_left ⟨h, h₀⟩]
        simp [*]

/-- The answer of the instruction memory: two more words that are known. -/
def answered (σ : Nat → Bool) (ik : List (Word × Word)) : List (Word × Word) :=
  if back.on σ then ((askL.eval σ ++ 1#1) ++ 0#2, irespD.eval σ |>.extractLsb' 32 32) ::
    ((askL.eval σ ++ 0#1) ++ 0#2, irespD.eval σ |>.extractLsb' 0 32) :: ik else ik

/-- The table of the groups in the next cycle. -/
def Noted (σ : Nat → Bool) (G G' : Groups) : Prop :=
  G' = fun i => if back.on σ ∧ i = gid.eval σ then askL.eval σ ++ pc.eval σ else G i

/-- A new group: nothing in the queue has its number. -/
theorem near_step (ha : ∀ l ∈ arrive, l.At σ σ') (hh : ∀ l ∈ held, l.At σ σ') (hq : Queue σ G Q)
    (hk : here.on σ → gid.eval σ - hereId.eval σ = 1#3 ∧ (hereK0.on σ ∨ hereK1.on σ)) (four : (queued σ G Q).length ≤ 4)
    (hfree : free.on σ = (!here.on σ || room.on σ)) (hnews : news.on σ → free.on σ) (stays : goal.on σ = false) :
    ∀ i < (queued σ G Q).length, (0 < (gid.eval σ' - (queue i .gid).eval σ').toNat ∧
      (gid.eval σ' - (queue i .gid).eval σ').toNat ≤ (queued σ G Q).length - i + (here.on σ').toNat) ∧
      (queue i .gid).eval σ' ≠ gid.eval σ := by
  obtain ⟨-, hm⟩ := queue_moves hh hq.size hq.full (fun h => hq.room (arrive_enters ha h).2.1) (fun h => (hk (arrive_enters ha h).1).2)
  have enters' := @arrive_enters _ _ ha
  have size := hq.size
  have len := queued_length (G := G) (Q := Q) ha
  simp only [arrive, List.forall_mem_cons, Line.at_wire_bit, Line.at_reg_bit, Line.at_load, Exp.on_or, Exp.on_and, Exp.on_not, Exp.eval_add,
    Exp.eval_num] at ha
  obtain ⟨he, -, -, h₁, -, -, -, -, -, -, -, -, -, h₂, -⟩ := ha
  intro i hi
  have m := hm i (by omega) .gid
  have near := hq.near (i + leaves σ)
  have more (g k : BitVec 3) (h : (g - k).toNat < 7) : (g + 1#3 - k).toNat = (g - k).toNat + 1 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h ⊢
    omega
  have last : ((queue i .gid).eval σ' = (queue (i + leaves σ) .gid).eval σ ∧ i + leaves σ < Q.length) ∨
      enter.on σ ∧ (queue i .gid).eval σ' = hereId.eval σ := by
    grind [enters, entry0, entry1]
  have grows : enter.on σ → 0 < enters σ := by grind [enters]
  rw [hfree] at hnews
  rw [h₂, h₁, hfree, stays]
  simp only [stays, Bool.not_false, Bool.and_true] at he
  rcases last with ⟨e, h⟩ | ⟨h, e⟩
  · have near := near h
    refine ⟨?_, by rw [e]; intro h; simp [h] at near⟩
    have := (here.on σ).toNat_le
    have more := more _ _ (show (gid.eval σ - (queue (i + leaves σ) .gid).eval σ).toNat < 7 by omega)
    rw [e]
    cases hn : news.on σ <;> cases hh : here.on σ <;> cases hr : room.on σ <;>
      simp [hn, hh, hr, he, more, -BitVec.toNat_sub, -BitVec.toNat_add] at near hnews grows ⊢ <;>
      generalize (gid.eval σ - (queue (i + leaves σ) .gid).eval σ).toNat = d at * <;> omega
  · have one := (hk (enters' h).1).1
    refine ⟨?_, by rw [e]; intro h; simp [h] at one⟩
    have more := more (gid.eval σ) (hereId.eval σ) (by simp [one])
    rw [e]
    rw [one] at more
    cases hn : news.on σ <;> simp only [one, more, ite_true, ite_false, Bool.false_eq_true, Bool.toNat_true, Bool.true_or, BitVec.toNat_ofNat] <;>
      omega

/-! ## The front in a cycle -/

/-- Where the processor fetches in this cycle. -/
def asks' (σ : Nat → Bool) : BitVec 30 := if goal.on σ then newPc.eval σ else pc.eval σ

/-- What the lines of `front` say about the requests. -/
structure Asking (σ σ' : Nat → Bool) : Prop where
  addr : ireqA.eval σ = (asks' σ).extractLsb' 1 29 ++ 0#3
  isFree : free.on σ = (!here.on σ || room.on σ)
  takes : irespR.on σ = (asked.on σ && (free.on σ || askOld.on σ || goal.on σ))
  answer : back.on σ = (irespV.on σ && irespR.on σ)
  valid : ireqV.on σ = (!asked.on σ || back.on σ)
  sends : sent.on σ = (ireqV.on σ && ireqR.on σ)
  isNew : news.on σ = (back.on σ && !askOld.on σ && !goal.on σ)
  waits : asked.on σ' = (sent.on σ || asked.on σ && !back.on σ)
  old : askOld.on σ' = (!sent.on σ && (goal.on σ || askOld.on σ))
  line : askL.eval σ' = if sent.on σ then (asks' σ).extractLsb' 1 29 else askL.eval σ
  /-- The words that will be wanted, and the place after them. -/
  group : (goal.on σ → Goal σ) → sent.on σ → ∃ j₀ j₁ : Bool, askK0.on σ' = !(asks' σ).getLsbD 0 ∧ askK1.on σ' = !j₀ ∧ askG0.on σ' = j₀ ∧
    askG1.on σ' = j₁ ∧ (j₀ → (asks' σ).getLsbD 0 = false) ∧
    (j₀ = false → j₁ = false → pc.eval σ' = ((asks' σ).extractLsb' 1 29 + 1#29) ++ 0#1)
  same : sent.on σ = false → askK0.on σ' = askK0.on σ ∧ askK1.on σ' = askK1.on σ ∧ askG0.on σ' = askG0.on σ ∧
    askG1.on σ' = askG1.on σ ∧ (goal.on σ = false → pc.eval σ' = pc.eval σ)
  goals : (goal.on σ → Goal σ) → goal.on σ' → Goal σ'
  /-- When there is a new goal. -/
  turn : goal.on σ' = (leave.on σ && run0.on σ && !goal.on σ && wrong.on σ && !bad.on σ || moves.on σ && bad.on σ ||
    goal.on σ && !sent.on σ)
  newGoal : (goal.on σ = false ∨ sent.on σ ∨ early.on σ) → newPc.eval σ' = if early.on σ then goalM.eval σ else elsewhere.eval σ
  oldGoal : goal.on σ → sent.on σ = false → early.on σ = false → newPc.eval σ' = newPc.eval σ

theorem after_eq : Exp.eval (w := 30) σ (pc.part 1 29 + 1 ++ (0 : Exp 1)) = ((pc.eval σ).extractLsb' 1 29 + 1#29) ++ 0#1 := by
  rfl

theorem asking (h : ∀ l ∈ front, l.At σ σ') : Asking σ σ' := by
  simp only [front, Predict.look, List.cons_append, List.nil_append, List.forall_mem_cons, ↓Line.at_wire_bit, Line.at_wire, ↓Line.at_reg_bit,
    ↓Line.at_load_bit, Line.at_load, Exp.mux8, Exp.mux4, Exp.eval_mux, Exp.on_and, Exp.on_or, Exp.on_not, Exp.on_mux, Exp.on_part, Exp.eval_cat, Exp.eval_part,
    Exp.eval_num, Exp.eval_add, after_eq] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, a₁, a₂, a₃, a₄, b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄, d₁, d₂, d₃, d₄, -, d₅, d₆, d₇, -, -, -, -,
    e₁, e₂, k₀, k₁, g₀, g₁, -, -, l, -⟩ := h
  rw [← asks'] at h₁
  rw [h₁] at h₂ k₀ l
  refine ⟨h₂, h₃, h₄, h₅, h₆, h₇, h₈, e₁, e₂, l, fun hg hs => ?_, fun hs => ?_, fun hg _ => ?_, d₃, fun h => ?_, fun h h' h'' => ?_⟩
  · refine ⟨if goal.on σ then goG0.on σ else jumps0.on σ, if goal.on σ then goG1.on σ else jumps1.on σ, ?_⟩
    simp only [asks', k₀, k₁, g₀, g₁, hs, ite_true, d₁, c₄, c₃, a₃, a₄, a₁, Bool.or_true]
    cases hgo : goal.on σ
    · simp
      grind
    · obtain ⟨g₁, g₂, g₃⟩ := hg hgo
      simp [g₂, g₃]
      grind
  · simp_all
  · by_cases hr : renew.on σ = true
    · simp only [hr, ite_true] at d₂ d₄ d₅ d₆ d₇
      constructor <;> simp only [d₂, d₄, d₅, d₆, d₇, c₁, b₃, b₁] <;> grind
    · obtain ⟨g₁, g₂, g₃⟩ := hg (by simp_all)
      simp only [hr] at d₂ d₄ d₅ d₆ d₇
      constructor <;> simp_all
  · grind
  · grind

/-- The request of this cycle. -/
theorem asked_new (a : Asking σ σ') (hg : goal.on σ → Goal σ) (hs : sent.on σ) : Asked σ' (asks' σ) := by
  obtain ⟨j₀, j₁, k₀, k₁, g₀, g₁, h₀, h₁⟩ := a.group hg hs
  simp only [Asked, a.waits, a.line, hs, Bool.true_or, ite_true, k₀, k₁, g₀, g₁]
  exact ⟨by grind, fun _ _ => items_chain h₀ h₁⟩

/-- **The front in a cycle without a new goal**: some instructions leave the queue, and the chain goes on. -/
theorem front_step {G' : Groups} {ik : List (Word × Word)} {s : BitVec 30} (hf : ∀ l ∈ front, l.At σ σ') (ha : ∀ l ∈ arrive, l.At σ σ')
    (hh : ∀ l ∈ held, l.At σ σ') (hG : Noted σ G G') (i : Front σ G ik s Q) (stays : goal.on σ = false) (old : askOld.on σ = false) :
    ∃ s', Chain s (Q.take (leaves σ)) s' ∧ Front σ' G' (answered σ ik) s' (queued σ G Q) := by
  have a := asking hf
  have ha' := ha
  simp only [arrive, List.forall_mem_cons, Line.at_wire_bit, Line.at_reg_bit, ↓Line.at_load_bit, Line.at_load, Exp.on_or, Exp.on_and, Exp.on_not, Exp.eval_add,
    Exp.eval_num, Exp.eval_part] at ha'
  obtain ⟨he, -, -, h₁, w₀, w₁, k₀, k₁, g₀, g₁, -, -, hid, h₂, -⟩ := ha'
  have hback : news.on σ = back.on σ := by simp [a.isNew, stays, old]
  have hfree : news.on σ → free.on σ ∧ asked.on σ := by simp [a.isNew, a.answer, a.takes, stays, old]; grind
  obtain ⟨full', size, room', its⟩ := queue_step ha hh i.queue stays (fun h => (i.here h).2)
  obtain ⟨joins, last⟩ := joins_step ha hh i.queue (fun h => (i.here h).2) size
  have near := near_step ha hh i.queue i.here size a.isFree (fun h => (hfree h).1) stays
  obtain ⟨m, chain, asks⟩ := i.chain
  rw [← List.take_append_drop (leaves σ) Q, List.append_assoc, chain_append] at chain
  obtain ⟨s', c₁, c₂⟩ := chain
  -- the words that arrive now
  let E := if news.on σ then items (askL.eval σ) (askK0.on σ) (askK1.on σ) (askG0.on σ) (askG1.on σ) ((irespD.eval σ).extractLsb' 0 32)
    ((irespD.eval σ).extractLsb' 32 32) (pc.eval σ) else []
  have list : queued σ G Q ++ arrived σ' G' = Q.drop (leaves σ) ++ (arrived σ G ++ E) := by
    simp only [queued, List.append_assoc, he, stays]
    have base : ∀ {x : BitVec 29} {y : BitVec 30}, (x ++ y).extractLsb' 30 29 = x ∧ (x ++ y).extractLsb' 0 30 = y := ⟨by by_bits, by by_bits⟩
    by_cases hn : news.on σ = true
    · have := hfree hn
      rw [a.isFree] at this
      have new : G' (gid.eval σ) = askL.eval σ ++ pc.eval σ := by
        rw [hG]
        simp [← hback, hn]
      simp only [arrived, h₁, hn, w₀, w₁, k₀, k₁, g₀, g₁, hid, Groups.base, Groups.after, hfree hn, E, new, base, ite_true,
        Bool.true_or]
      cases hh : here.on σ <;> cases hr : room.on σ <;> simp [hh, hr] at this ⊢
    · have : G' = G := by
        rw [hG]
        simp [← hback, hn]
      simp only [arrived, h₁, hn, w₀, w₁, k₀, k₁, g₀, g₁, hid, this, a.isFree, stays, E]
      cases hh : here.on σ <;> cases hr : room.on σ <;> simp
  refine ⟨s', c₁, ⟨full', size, room', fun i h => ?_, joins, last, fun i h => (near i h).1⟩, ?_, ?_, ?_⟩
  · have same : G' ((queue i .gid).eval σ') = G ((queue i .gid).eval σ') := by
      rw [hG]
      simp [(near i h).2]
    rw [(its i h).2, (its i h).1]
    simp [itemAt, Groups.base, Groups.after, same]
  · rw [list, ← List.append_assoc]
    simp only [chain_append (l' := E)]
    have new := asked_new a (by simp [stays])
    rw [asks', stays] at new
    by_cases hn : news.on σ = true
    · refine ⟨pc.eval σ, ⟨m, c₂, ?_⟩, ?_⟩
      · simp only [Asked, hfree hn, ite_true] at asks
        simpa only [E, hn, ite_true] using asks.2 _ _
      · by_cases hs : sent.on σ = true
        · exact new hs
        · simp [Asked, a.waits, hs, ← hback, hn, (a.same (by simpa using hs)).2.2.2.2 stays]
    · refine ⟨m, ⟨m, c₂, by simp [E, hn, Chain]⟩, ?_⟩
      have hv := a.valid
      have hs := a.sends
      rw [← hback] at hv
      by_cases hd : asked.on σ = true
      · have hs : sent.on σ = false := by simp [hs, hv, hd, hn]
        obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := a.same hs
        simpa [Asked, a.waits, hs, ← hback, hn, hd, e₁, e₂, e₃, e₄, e₅ stays, a.line] using asks
      · obtain rfl : m = pc.eval σ := by simpa [Asked, hd] using asks
        by_cases hs : sent.on σ = true
        · exact new hs
        · simp [Asked, a.waits, hs, hd, (a.same (by simpa using hs)).2.2.2.2 stays]
  · intro x hx
    rw [list, ← List.append_assoc, List.mem_append] at hx
    rcases hx with hx | hx
    · have := i.kept x (by grind [List.mem_of_mem_drop])
      simp only [answered]
      split <;> simp [this]
    · by_cases hn : news.on σ = true
      · simp only [E, hn, ite_true, items] at hx
        simp only [answered, ← hback, hn, ite_true]
        grind
      · simp [E, hn] at hx
  · intro h
    rw [h₂, hid, k₀, k₁]
    by_cases hn : news.on σ = true
    · simp only [Asked, hfree hn, ite_true] at asks
      simp only [hn, hfree hn, ite_true, asks.1, and_true]
      grind
    · simp only [h₁, hn, stays] at h
      have hf : free.on σ = false := by grind
      simp only [hn, hf, Bool.false_eq_true, ite_false]
      exact i.here (by grind)

/-- **The front when there is a new goal**, and the request for it goes out. -/
theorem front_starts {G' : Groups} {ik : List (Word × Word)} (hf : ∀ l ∈ front, l.At σ σ') (ha : ∀ l ∈ arrive, l.At σ σ')
    (hh : ∀ l ∈ held, l.At σ σ') (hg : Goal σ) (starts : goal.on σ) (hs : sent.on σ) :
    Front σ' G' ik (newPc.eval σ) [] := by
  have a := asking hf
  obtain ⟨j₀, j₁, k₀, k₁, g₀, g₁, h₀, h₁⟩ := a.group (fun _ => hg) hs
  have none : here.on σ' = false := by
    simp only [arrive, List.forall_mem_cons, Line.at_reg_bit, Exp.on_or, Exp.on_and, Exp.on_not] at ha
    simp [ha, a.isNew, starts]
  have empty : full.eval σ' = 0#4 := by
    simp only [held, List.forall_mem_append, List.forall_mem_cons, Line.at_wire, Line.at_reg, Exp.eval_and, Exp.eval_rep, Exp.on_not] at hh
    simp [hh, starts]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨newPc.eval σ, by simp [arrived, none, Chain], by simpa [asks', starts] using asked_new a (fun _ => hg) hs⟩, ?_, ?_⟩ <;>
    simp [arrived, none, empty, bar]

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.front_step
#print axioms Graphiti.AtomicActions.Rv32.Dual.front_starts
