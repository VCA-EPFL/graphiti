/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine
import Graphiti.Projects.AtomicActions.Primitives.Multi

/-!
# Two calls of a method in one step

A circuit that does two instructions per cycle gets two of them from its memory at once.  Its
port has one handshake for two values, so one step of the port calls the method of the design
twice.

The two calls need an order, and orders only come from the matrix.  A matrix cannot tell two
calls of one method apart, so the method gets two names, as in Bluespec: `0.in` and `1.in` do the
same thing, and the matrix says that `0.in` comes first (`firstSecond`).

`wide m`: port `i` of `m` takes a pair, and port `o` gives one value for two (`both`).  The
other ports stay as they are.

- `wide_inp`, `wide_out`: what the two ports do;
- `wide_refines`: a wide implementation follows the wide spec.

A *rule* that fires twice in a cycle needs nothing new: a cycle is any sequence of rules
(`Machine.Obeys`).
-/

namespace Graphiti.AtomicActions.Lowering

open Module

/-- A port of the body, under the name `n`. -/
abbrev named (n q : InternalPort String) : InternalPort String × DPort String := (n, ⟨[], some q⟩)

/-- Of two calls of one method, `0` comes before `1`. -/
def firstSecond : CM String := fun x y =>
  ¬ (x = .inp (port "1" "in") ∧ y = .inp (port "0" "in")) ∧
    ¬ (x = .out (port "1" "out") ∧ y = .out (port "0" "out"))

variable {S : Type} (m : StringModule S) (A : Type) {B C : Type} (both : B → B → C → Prop)
  (i o : InternalPort String) (is os : List (InternalPort String))

/-- `m`, with two names for `i` and for `o`. -/
def twoNames : StringModule S := m.withPorts .top .single []
  (named (port "0" "in") i :: named (port "1" "in") i :: is.map fun p => named p p)
  (named (port "0" "out") o :: named (port "1" "out") o :: os.map fun p => named p p)

abbrev WideState (S A B : Type) := S × (Option A × Option A) × (Option B × Option B)

def wideCM : CM String :=
  .sum (twoNames m i o is os).owns firstSecond .top

def wide : StringModule (WideState S A B) :=
  ((twoNames m i o is os).product ((forkNode (fun (p : A × A) x y => p = (x, y)) "split").product
    (joinNode both "join"))).withPorts (wideCM m i o is os) .single []
    ((i, ⟨[⟨port "split" "fst", port "0" "in"⟩, ⟨port "split" "snd", port "1" "in"⟩],
      some (port "split" "in")⟩) :: is.map fun p => named p p)
    ((o, ⟨[⟨port "0" "out", port "join" "in0"⟩, ⟨port "1" "out", port "join" "in1"⟩],
      some (port "join" "out")⟩) :: os.map fun p => named p p)

/-- Nothing is left in the nodes. -/
abbrev wst (s : S) : WideState S A B := (s, (none, none), (none, none))

variable {m A both i o is os}

/-- The other ports are not ports of the nodes. -/
def Apart (is os : List (InternalPort String)) : Prop :=
  (∀ p ∈ is, p.inst ≠ .internal "split" ∧ p.inst ≠ .internal "join") ∧
    ∀ p ∈ os, p.inst ≠ .internal "split" ∧ p.inst ≠ .internal "join"

theorem lookup_named {p : InternalPort String} {l : List (InternalPort String)} :
    (l.map fun p => named p p).lookup p = if p ∈ l then some ⟨[], some p⟩ else none := by
  induction l <;> simp_all [lookup_cons_ite]
  grind

theorem twoNames_owns (r : PortRef String) :
    (twoNames m i o is os).owns r = decide (r = .inp (port "0" "in") ∨ r = .inp (port "1" "in") ∨
      r = .out (port "0" "out") ∨ r = .out (port "1" "out") ∨ (∃ p ∈ is, r = .inp p) ∨ ∃ p ∈ os, r = .out p) := by
  cases r <;> simp [twoNames, lookup_cons_ite, lookup_named] <;> grind

/-- Send each call to its part. -/
macro "to_parts" : tactic => `(tactic| (
  have own := fun r => twoNames_owns (m := m) (i := i) (o := o) (is := is) (os := os) r
  have o₁ := own (.inp (port "0" "in"))
  have o₂ := own (.inp (port "1" "in"))
  have o₃ := own (.out (port "0" "out"))
  have o₄ := own (.out (port "1" "out"))
  have o₅ : (twoNames m i o is os).owns (.inp (port "split" "in")) = false := by grind [Apart]
  have o₆ : (twoNames m i o is os).owns (.out (port "split" "fst")) = false := by grind [Apart]
  have o₇ : (twoNames m i o is os).owns (.out (port "split" "snd")) = false := by grind [Apart]
  have o₈ : (twoNames m i o is os).owns (.inp (port "join" "in0")) = false := by grind [Apart]
  have o₉ : (twoNames m i o is os).owns (.inp (port "join" "in1")) = false := by grind [Apart]
  have o₁₀ : (twoNames m i o is os).owns (.out (port "join" "out")) = false := by grind [Apart]
  simp only [true_or, or_true, decide_true] at o₁ o₂ o₃ o₄
  simp only [Action.events, exists_vals_succ, List.length_cons, List.length_nil, List.length_eq_zero_iff,
    exists_eq_left, Nat.zero_add, List.zipWith_cons_cons, List.zipWith_nil_right, List.cons_append,
    List.nil_append, wideCM, fireEv_sum, fireEv_top, List.filter_cons, List.filter_nil, Ev.ref, o₁, o₂, o₃,
    o₄, o₅, o₆, o₇, o₈, o₉, o₁₀, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_true, ite_false]))

theorem wide_inp (h : Apart is os) {v} {s : S} {s' : WideState S A B} :
    (wide m A both i o is os).evStep (.inp i v) (wst A s) s' ↔
      ∃ x y t t', v = ⟨A × A, (x, y)⟩ ∧ m.evStep (.inp i ⟨A, x⟩) s t ∧ m.evStep (.inp i ⟨A, y⟩) t t' ∧
        s' = wst A t' := by
  have m₀ : ∀ {v s s'}, (twoNames m i o is os).evStep (.inp (port "0" "in") v) s s' ↔ m.evStep (.inp i v) s s' :=
    evStep_withPorts_leftover_inp (by simp)
  have m₁ : ∀ {v s s'}, (twoNames m i o is os).evStep (.inp (port "1" "in") v) s s' ↔ m.evStep (.inp i v) s s' :=
    evStep_withPorts_leftover_inp (by simp [lookup_cons_ite])
  rw [wide, evStep_withPorts_inp (q := port "split" "in")
    (a := [⟨port "split" "fst", port "0" "in"⟩, ⟨port "split" "snd", port "1" "in"⟩]) (by simp)]
  obtain ⟨s', n₁, n₂⟩ := s'
  to_parts
  simp [fireEv, List.perm_pair_iff, List.perm_triple_iff, firstSecond, Ev.ref, m₀, m₁, forkNode, PortList.Fires]
  constructor
  · rintro ⟨_, _, _, _, ⟨t, h₁, h₂⟩, ⟨x, y, rfl, ⟨rfl, h⟩, ⟨rfl, h'⟩, rfl⟩ | ⟨x, y, rfl, ⟨rfl, h'⟩, ⟨rfl, h⟩, rfl⟩, rfl⟩ <;>
      cases h <;> cases h' <;> grind
  · rintro ⟨x, y, rfl, t, h₁, h₂, rfl, rfl⟩
    exact ⟨A, x, A, y, ⟨t, h₁, h₂⟩, .inl ⟨x, y, by simp⟩, rfl⟩

theorem wide_out (h : Apart is os) {v} {s : S} {s' : WideState S A B} :
    (wide m A both i o is os).evStep (.out o v) (wst A s) s' ↔
      ∃ x y z t t', v = ⟨C, z⟩ ∧ both x y z ∧ m.evStep (.out o ⟨B, x⟩) s t ∧
        m.evStep (.out o ⟨B, y⟩) t t' ∧ s' = wst A t' := by
  have m₀ : ∀ {v s s'}, (twoNames m i o is os).evStep (.out (port "0" "out") v) s s' ↔ m.evStep (.out o v) s s' :=
    evStep_withPorts_leftover_out (by simp)
  have m₁ : ∀ {v s s'}, (twoNames m i o is os).evStep (.out (port "1" "out") v) s s' ↔ m.evStep (.out o v) s s' :=
    evStep_withPorts_leftover_out (by simp [lookup_cons_ite])
  rw [wide, evStep_withPorts_out (q := port "join" "out")
    (a := [⟨port "0" "out", port "join" "in0"⟩, ⟨port "1" "out", port "join" "in1"⟩]) (by simp)]
  obtain ⟨s', n₁, n₂⟩ := s'
  to_parts
  simp [fireEv, List.perm_pair_iff, List.perm_triple_iff, firstSecond, Ev.ref, m₀, m₁, joinNode, PortList.Fires]
  constructor
  · rintro ⟨_, _, _, _, ⟨t, h₁, h₂⟩, rfl, ⟨x, ⟨rfl, h⟩, y, ⟨rfl, h'⟩, z, rfl, hb, rfl⟩ |
      ⟨x, ⟨rfl, h'⟩, y, ⟨rfl, h⟩, z, rfl, hb, rfl⟩⟩ <;> cases h <;> cases h' <;> grind
  · rintro ⟨x, y, z, rfl, hb, t, h₁, h₂, rfl, rfl⟩
    exact ⟨B, x, B, y, ⟨t, h₁, h₂⟩, rfl, .inl ⟨x, by simp, y, by simp, z, by simp [hb]⟩⟩

/-- The other ports stay as they are. -/
theorem wide_inp_other {p} (hp : p ∈ is) (hi : p ≠ i) (h : p.inst ≠ .internal "0" ∧ p.inst ≠ .internal "1")
    {v} {s : S} {s' : WideState S A B} : (wide m A both i o is os).evStep (.inp p v) (wst A s) s' ↔
      ∃ t, m.evStep (.inp p v) s t ∧ s' = wst A t := by
  have own : (twoNames m i o is os).owns (.inp p) := by grind [twoNames_owns]
  have m₀ : ∀ {s s'}, (twoNames m i o is os).evStep (.inp p v) s s' ↔ m.evStep (.inp p v) s s' :=
    evStep_withPorts_leftover_inp (by simp [lookup_cons_ite, lookup_named]; grind)
  rw [wide, evStep_withPorts_leftover_inp (q := p) (by simp [lookup_cons_ite, lookup_named, hi, hp])]
  obtain ⟨s', n₁, n₂⟩ := s'
  simp [evStep_product, Ev.ref, own, m₀]
  grind

theorem wide_out_other {p} (hp : p ∈ os) (ho : p ≠ o) (h : p.inst ≠ .internal "0" ∧ p.inst ≠ .internal "1")
    {v} {s : S} {s' : WideState S A B} : (wide m A both i o is os).evStep (.out p v) (wst A s) s' ↔
      ∃ t, m.evStep (.out p v) s t ∧ s' = wst A t := by
  have own : (twoNames m i o is os).owns (.out p) := by grind [twoNames_owns]
  have m₀ : ∀ {s s'}, (twoNames m i o is os).evStep (.out p v) s s' ↔ m.evStep (.out p v) s s' :=
    evStep_withPorts_leftover_out (by simp [lookup_cons_ite, lookup_named]; grind)
  rw [wide, evStep_withPorts_leftover_out (q := p) (by simp [lookup_cons_ite, lookup_named, ho, hp])]
  obtain ⟨s', n₁, n₂⟩ := s'
  simp [evStep_product, Ev.ref, own, m₀]
  grind

/-- The rules are those of `m`. -/
theorem wide_does {s s' : S} (h : Does m s [] s') :
    Does (wide m A both i o is os) (wst A s) [] (wst A s') := by
  refine h.ind (Q := fun s l s' => l = [] → Does (wide m A both i o is os) (wst A s) [] (wst A s'))
    (fun _ _ => .refl) (by simp) (fun r hr s s₁ _ s' hs ih h => ?_) rfl
  have : Does (wide m A both i o is os) (wst A s) [] (wst A s₁) := .rule (r := liftL' r)
    (by simp [wide, withPorts_internals, twoNames, product]; exact .inl ⟨r, hr, rfl⟩) ⟨hs, rfl⟩
  exact this.trans (ih h)

theorem wide_init {s : S} (h : m.init_state s) : (wide m A both i o is os).init_state (wst A s) :=
  ⟨h, rfl, rfl⟩

/-- A run of `wide m` is a run of `m`, if each event is one: `narrow` gives the calls of an event. -/
theorem wide_run {narrow : Ev String → List (Ev String)} (h : ∀ e (s : S) (s' : WideState S A B),
      (wide m A both i o is os).evStep e (wst A s) s' → ∃ t, s' = wst A t ∧ Does m s ((narrow e).map Ev.toIO) t)
    {b : List (Ev String)} {s : S} {s' : WideState S A B} (hd : Does (wide m A both i o is os) (wst A s) (b.map Ev.toIO) s') :
    ∃ t, s' = wst A t ∧ Does m s ((b.flatMap narrow).map Ev.toIO) t := by
  refine hd.ind (Q := fun x l s' => ∀ b s, l = b.map Ev.toIO → x = wst A s →
    ∃ t, s' = wst A t ∧ Does m s ((b.flatMap narrow).map Ev.toIO) t) ?_ ?_ ?_ b s rfl rfl
  · intro x b s hb hx
    obtain rfl := List.map_eq_nil_iff.mp hb.symm
    exact ⟨s, hx, .refl⟩
  · rintro e _ x l s' he ih (_ | ⟨e', b⟩) s hb rfl
    · simp at hb
    obtain ⟨h₁, rfl⟩ := List.cons.inj hb
    obtain rfl : e = e' := by cases e <;> cases e' <;> simp_all [Ev.toIO]
    obtain ⟨t, rfl, g⟩ := h _ _ _ he
    obtain ⟨t', rfl, g'⟩ := ih b t rfl rfl
    exact ⟨t', rfl, by simpa using g.trans g'⟩
  · rintro r hr _ x l s' hs ih b s hb rfl
    have own : ∃ r' ∈ m.internals, r = liftL' r' := by
      simpa [wide, withPorts_internals, twoNames, product, forkNode, joinNode, primN, eq_comm] using hr
    obtain ⟨r, own, rfl⟩ := own
    obtain ⟨x, n⟩ := x
    obtain ⟨hs, ⟨⟩⟩ := hs
    obtain ⟨t', rfl, g⟩ := ih b x hb rfl
    exact ⟨t', rfl, (Does.rule own hs).trans g⟩

/-- **A wide implementation follows the wide spec.** -/
theorem wide_refines {S' : Type} {spec : StringModule S'} (h : m ⊑[.top] spec) :
    wide m A both i o is os ⊑[CM.derived (wideCM m i o is os)
      ((i, ⟨[⟨port "split" "fst", port "0" "in"⟩, ⟨port "split" "snd", port "1" "in"⟩],
        some (port "split" "in")⟩) :: is.map fun p => named p p)
      ((o, ⟨[⟨port "0" "out", port "join" "in0"⟩, ⟨port "1" "out", port "join" "in1"⟩],
        some (port "join" "out")⟩) :: os.map fun p => named p p)] wide spec A both i o is os := by
  have h : twoNames m i o is os ⊑[firstSecond] twoNames spec i o is os :=
    refines_cm.mono (cm := .derived .top _ _) (fun _ _ _ _ _ _ _ => trivial) (refines_cm_withPorts h)
  have own : (twoNames m i o is os).owns = (twoNames spec i o is os).owns := by
    funext r
    simp [twoNames_owns]
  have := refines_cm_withPorts (meth := .single) (rules := [])
    (ins := (i, ⟨[⟨port "split" "fst", port "0" "in"⟩, ⟨port "split" "snd", port "1" "in"⟩],
      some (port "split" "in")⟩) :: is.map fun p => named p p)
    (outs := (o, ⟨[⟨port "0" "out", port "join" "in0"⟩, ⟨port "1" "out", port "join" "in1"⟩],
      some (port "join" "out")⟩) :: os.map fun p => named p p)
    (refines_cm_product h (refines_cm_refl (cm := .top) (m := (forkNode (fun (p : A × A) x y => p = (x, y)) "split").product
      (joinNode both "join"))))
  simpa [wide, wideCM, own] using this

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.wide_inp
#print axioms Graphiti.AtomicActions.Lowering.wide_out
#print axioms Graphiti.AtomicActions.Lowering.wide_refines
#print axioms Graphiti.AtomicActions.Lowering.wide_run
