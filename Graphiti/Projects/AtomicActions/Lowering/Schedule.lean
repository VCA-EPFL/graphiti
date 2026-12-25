/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Instance

/-!
# The gates that fire the rules, generated

A `Schedule` lists the methods of the parts and the rules that call them, the most urgent
rule first.  `Schedule.gates` computes the control of the netlist:

- a rule fires when all its calls can happen, its guard holds, and no more urgent rule that
  shares a call with it fires;
- a method is asked for when one of the rules that call it fires.

A method that no rule calls is a port of the design, and gets no gate.

Who is more urgent and who comes first are two questions.  The list of rules says which of
two rules fires when only one can.  The matrices of the parts say in which order the rules
that fire are read (`CM.OneOrder`).

`Schedule.cycle` is the proof, once for all designs: the calls that the wires show in a
cycle are those of the rules that fire, and those of the ports.  What is left to a design
is its data: the gates that compute the values, and what they compute.

A design that must be fast can have its own control.  `Schedule.Fired` is what this must ensure,
and `Fired.cycle` gives the same result.
-/

namespace Graphiti.AtomicActions.Lowering

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

/-! ## The calls of a cycle -/

/-- A method in one cycle: the part can do it, somebody asks for it, and the call that
happens if both hold. -/
structure Offer where
  can : BitVec 1
  ask : BitVec 1
  ev : Ev String

def Offer.shown (o : Offer) : List (Ev String) := if o.can = 1#1 ∧ o.ask = 1#1 then [o.ev] else []

/-- The call for an event `e` on a port of the design. -/
theorem Offer.shown_eq {o : Offer} {p : Prop} [Decidable p] {e : Ev String}
    {calls : Ev String → List (Ev String)} (hp : p ↔ o.can = 1#1 ∧ o.ask = 1#1)
    (he : calls e = [o.ev]) : o.shown = (if p then [e] else []).flatMap calls := by
  simp only [Offer.shown, ← hp]
  split <;> simp [he]

/-- A part drives `valid` of its outputs and `ready` of its inputs. -/
def Pinout.offers {V : Type} (i : Pinout V) (v : V) : List Offer :=
  i.outs.map (fun c => ⟨c.valid v, c.ready v, .out c.name ⟨c.T, c.data v⟩⟩) ++
    i.ins.map fun c => ⟨c.ready v, c.valid v, .inp c.name ⟨c.T, c.data v⟩⟩

theorem Pinout.offers_shown {V : Type} {i : Pinout V} {v : V} :
    (i.offers v).flatMap Offer.shown = i.handshakes v := by
  have h : ∀ {α β : Type 1} (p : α → Prop) [DecidablePred p] (f : α → β) (l : List α),
      l.flatMap (fun a => if p a then [f a] else []) = (l.filter p).map f := by
    intro α β p _ f l
    induction l <;> grind
  simp only [offers, handshakes, List.flatMap_append, List.flatMap_map, Offer.shown,
    and_comm (a := Chan.ready _ _ = _)]
  rw [h (fun c : Chan V => c.fires v), h (fun c : Chan V => c.fires v)]

/-- The calls at the places `p`, in that order. -/
def pick (os : List Offer) (p : Place) : List (Ev String) :=
  p.filterMap fun r => (os.find? (·.ev.ref = r)).map Offer.ev

section

variable {os : List Offer} {p : Place}

theorem mem_pick (hn : (os.map (·.ev.ref)).Nodup) {e} :
    e ∈ pick os p ↔ e.ref ∈ p ∧ ∃ o ∈ os, o.ev = e := by
  have uniq : ∀ a ∈ os, ∀ b ∈ os, a.ev.ref = b.ev.ref → a = b := List.inj_on_of_nodup_map hn
  simp only [pick, List.mem_filterMap, Option.map_eq_some_iff]
  constructor
  · rintro ⟨r, hr, o, ho, rfl⟩
    have := List.find?_some ho
    have := List.mem_of_find?_eq_some ho
    grind
  · rintro ⟨hr, o, ho, rfl⟩
    refine ⟨_, hr, o, ?_, rfl⟩
    cases h : os.find? (·.ev.ref = o.ev.ref) with
    | none => simpa using List.find?_eq_none.mp h o ho
    | some o' =>
      have := List.find?_some h
      have := List.mem_of_find?_eq_some h
      grind

theorem pick_refs (hp : ∀ r ∈ p, r ∈ os.map (·.ev.ref)) : (pick os p).map Ev.ref = p := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    have ih := ih (by grind)
    obtain ⟨o, ho, hr⟩ := List.mem_map.mp (hp r (by simp))
    cases h : os.find? (·.ev.ref = r) with
    | none => simpa [hr] using List.find?_eq_none.mp h o ho
    | some o' =>
      have := List.find?_some h
      simp_all [pick]

/-- If the places `ps` that are used have no call in common, and a method is used exactly
when one of them, or a port, calls it, then the calls can be sorted by place. -/
theorem offers_sorted {ps : List Place} {free : Offer → Bool} (hn : (os.map (·.ev.ref)).Nodup)
    (sub : ∀ p ∈ ps, ∀ r ∈ p, r ∈ os.map (·.ev.ref)) (once : ps.flatten.Nodup)
    (used : ∀ o ∈ os, free o = false →
      ((o.can = 1#1 ∧ o.ask = 1#1) ↔ ∃ p ∈ ps, o.ev.ref ∈ p))
    (unused : ∀ o ∈ os, free o → ∀ p ∈ ps, o.ev.ref ∉ p) :
    (os.flatMap Offer.shown).Perm
      ((ps.map (pick os)).flatten ++ (os.filter free).flatMap Offer.shown) := by
  have shown : ∀ {l : List Offer} {e}, e ∈ l.flatMap Offer.shown ↔
      ∃ o ∈ l, (o.can = 1#1 ∧ o.ask = 1#1) ∧ o.ev = e := by
    intro l e
    simp only [List.mem_flatMap, Offer.shown]
    grind
  have refs : ∀ {l : List Offer}, ((l.flatMap Offer.shown).map Ev.ref).Sublist (l.map (·.ev.ref)) := by
    intro l
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.flatMap_cons, List.map_append, List.map_cons, Offer.shown]
      split
      · simpa using ih
      · simpa using ih.cons _
  have rules : ((ps.map (pick os)).flatten).map Ev.ref = ps.flatten := by
    rw [List.map_flatten, List.map_map]
    exact congrArg _ ((List.map_congr_left fun p hp => pick_refs (sub p hp)).trans (List.map_id' ps))
  refine (List.perm_ext_iff_of_nodup ((refs.nodup hn).of_map _) ?_).mpr fun e => ?_
  · refine List.Nodup.of_map Ev.ref ?_
    rw [List.map_append, rules]
    refine once.append ((refs.trans (List.filter_sublist.map _)).nodup hn) fun r hr hr' => ?_
    obtain ⟨p, hp, hr⟩ := List.mem_flatten.mp hr
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr'
    obtain ⟨o, ho, -, rfl⟩ := shown.mp he
    have := List.mem_filter.mp ho
    exact unused o this.1 this.2 p hp hr
  · simp only [List.mem_append, shown, List.mem_flatten, List.mem_map, List.mem_filter]
    constructor
    · rintro ⟨o, ho, hs, rfl⟩
      cases hf : free o with
      | true => exact .inr ⟨o, ⟨ho, hf⟩, hs, rfl⟩
      | false =>
        obtain ⟨p, hp, hr⟩ := (used o ho hf).mp hs
        exact .inl ⟨_, ⟨p, hp, rfl⟩, (mem_pick hn).mpr ⟨hr, o, ho, rfl⟩⟩
    · rintro (⟨_, ⟨p, hp, rfl⟩, he⟩ | ⟨o, ⟨ho, -⟩, hs, rfl⟩)
      · obtain ⟨hr, o, ho, rfl⟩ := (mem_pick hn).mp he
        refine ⟨o, ho, (used o ho ?_).mpr ⟨p, hp, hr⟩, rfl⟩
        by_contra hf
        exact unused o ho (by simpa using hf) p hp hr
      · exact ⟨o, ho, hs, rfl⟩

end

/-! ## Schedules -/

/-- A method of a part: the net that says that the part can do it, and the net that asks
for it. -/
structure Method where
  ref : PortRef String
  can : Bit
  ask : Bit

/-- A rule and its calls.  `net` says that it fires.  If it shares a call with a more urgent
rule, `net + 1` says that none of these fires.  A clash with other nets is found by
`wellFormed`.  A rule that depends on data, such as the kind of an instruction, also waits
for the nets in `guard`. -/
structure Rule where
  name : String
  net : Nat
  calls : Place
  guard : List Bit := []
  deriving DecidableEq

structure Schedule where
  methods : List Method
  /-- The most urgent first. -/
  rules : List Rule

namespace Schedule

variable (s : Schedule)

/-- The more urgent rules that share a call with `r`. -/
def rivals (r : Rule) : List Rule :=
  (s.rules.takeWhile (· ≠ r)).filter fun q => !q.calls.apart r.calls

/-- The rules that call `m`. -/
def callers (m : Method) : List Rule := s.rules.filter fun r => decide (m.ref ∈ r.calls)

/-- What a rule waits for. -/
def needs (r : Rule) : List Bit :=
  ((s.methods.filter fun m => decide (m.ref ∈ r.calls)).map (·.can)) ++ r.guard ++
    if s.rivals r = [] then [] else [.net (r.net + 1)]

def ruleGates (r : Rule) : List Cell :=
  ⟨r.name, .unary .reduceAnd false (s.needs r).length 1 (s.needs r) [.net r.net]⟩ ::
    if s.rivals r = [] then [] else
      [⟨r.name ++ ".first", .unary .logicNot false (s.rivals r).length 1
        ((s.rivals r).map fun q => .net q.net) [.net (r.net + 1)]⟩]

/-- No gate if only one rule calls `m`, and its net already asks for `m`. -/
def methodGates (m : Method) : List Cell :=
  let l : List Bit := (s.callers m).map fun q => .net q.net
  if l = [] ∨ l = [m.ask] then [] else
    [⟨match m.ask with
      | .net n => s!"ask{n}"
      | _ => "ask", .unary .reduceOr false l.length 1 l [m.ask]⟩]

/-- **The control of the netlist.** -/
def gates : List Cell := s.rules.flatMap s.ruleGates ++ s.methods.flatMap s.methodGates

/-- What the rules and the ports call. -/
def places : List Place :=
  s.rules.map (·.calls) ++ (s.methods.filter (s.callers · = [])).map ([·.ref])

/-- Each name is used once, and the rules only call methods that exist. -/
structure Ok : Prop where
  methods : (s.methods.map (·.ref)).Nodup
  rules : s.rules.Nodup
  calls : ∀ r ∈ s.rules, r.calls.Nodup ∧ ∀ c ∈ r.calls, c ∈ s.methods.map (·.ref)

instance : Decidable s.Ok :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.methods, h.rules, h.calls⟩⟩

end Schedule

/-! ## What the gates compute -/

section

variable {env : NetEnv} {t : Nat}

/-- The bit is 1 in cycle `t`. -/
abbrev On (env : NetEnv) (t : Nat) (b : Bit) : Prop := evalBitsW env t 1 [b] = 1#1

theorem on_iff {b : Bit} : On env t b ↔ evalBit env t b = true := by
  rw [On, evalBitsW_singleton]
  cases evalBit env t b <;> simp

theorem all_on {n : Nat} {l : List Bit} (hn : n = l.length) :
    evalBitsW env t n l = BitVec.allOnes n ↔ ∀ b ∈ l, On env t b := by
  simp only [BitVec.eq_of_getLsbD_eq_iff, evalBitsW_getLsbD, List.forall_mem_iff_getElem]
  grind [on_iff]

theorem all_off {n : Nat} {l : List Bit} (hn : n = l.length) :
    evalBitsW env t n l = 0#n ↔ ∀ b ∈ l, ¬ On env t b := by
  simp only [BitVec.eq_of_getLsbD_eq_iff, evalBitsW_getLsbD, List.forall_mem_iff_getElem]
  grind [on_iff]

theorem bit_ext {x y : BitVec 1} (h : x = 1#1 ↔ y = 1#1) : x = y := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;> simp_all

/-- `$reduce_and` and `$reduce_or`, one bit after the other. -/
theorem all_cons {n : Nat} {b : Bit} {l : List Bit} (hn : n = l.length) : evalReduceAnd 1 (evalBitsW env t (n + 1) (b :: l)) =
    evalBitsW env t 1 [b] &&& evalReduceAnd 1 (evalBitsW env t n l) := by
  apply bit_ext
  simp [bit_and_eq_one, ofBool_eq_one, all_on, hn]

theorem any_cons {n : Nat} {b : Bit} {l : List Bit} (hn : n = l.length) : evalReduceOr 1 (evalBitsW env t (n + 1) (b :: l)) =
    evalBitsW env t 1 [b] ||| evalReduceOr 1 (evalBitsW env t n l) := by
  apply bit_ext
  have : ∀ x y : BitVec 1, x ||| y = 1#1 ↔ x = 1#1 ∨ y = 1#1 := by decide
  simp only [this]
  simp [ofBool_eq_one, all_off, hn]
  grind

theorem all_nil {x : BitVec 0} : evalReduceAnd 1 x = 1#1 := by simp [BitVec.eq_nil x]
theorem any_nil {x : BitVec 0} : evalReduceOr 1 x = 0#1 := by simp [BitVec.eq_nil x]

end

namespace Schedule

variable {s : Schedule} {env : NetEnv} {t : Nat}

/-- A rule fires when nothing that it waits for is missing. -/
theorem fires (h : ∀ c ∈ s.gates, cellValid env c) {r} (hr : r ∈ s.rules) :
    On env t (.net r.net) ↔ ∀ b ∈ s.needs r, On env t b := by
  have := h _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, List.mem_cons_self⟩)) t
  rw [← all_on rfl, On, this]
  simp [ofBool_eq_one]

theorem guarded (h : ∀ c ∈ s.gates, cellValid env c) {r} (hr : r ∈ s.rules)
    (on : On env t (.net r.net)) : ∀ b ∈ r.guard, On env t b :=
  fun b hb => (fires h hr).mp on b (by simp [needs, hb])

theorem first (h : ∀ c ∈ s.gates, cellValid env c) {r} (hr : r ∈ s.rules) (hq : s.rivals r ≠ []) :
    On env t (.net (r.net + 1)) ↔ ∀ q ∈ s.rivals r, ¬ On env t (.net q.net) := by
  have := h ⟨r.name ++ ".first", .unary .logicNot false (s.rivals r).length 1
    ((s.rivals r).map fun q => .net q.net) [.net (r.net + 1)]⟩
    (List.mem_append_left _ (List.mem_flatMap.mpr ⟨r, hr, by simp [ruleGates, hq]⟩)) t
  rw [← List.forall_mem_map (f := fun q : Rule => Bit.net q.net) (P := fun b => ¬ On env t b),
    ← all_off (n := (s.rivals r).length) (by simp), On, this]
  simp [ofBool_eq_one]

/-- A method is asked for when a rule that calls it fires. -/
theorem asked (h : ∀ c ∈ s.gates, cellValid env c) {m} (hm : m ∈ s.methods)
    (hc : s.callers m ≠ []) : On env t m.ask ↔ ∃ r ∈ s.callers m, On env t (.net r.net) := by
  rw [show (∃ r ∈ s.callers m, On env t (.net r.net)) ↔
    ∃ b ∈ (s.callers m).map (fun q => Bit.net q.net), On env t b by simp]
  by_cases hl : (s.callers m).map (fun q => Bit.net q.net) = [m.ask]
  · simp [hl]
  · have := h ⟨_, .unary .reduceOr false (s.callers m).length 1
      ((s.callers m).map fun q => .net q.net) [m.ask]⟩
      (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, hm, by
        simp only [methodGates, List.map_eq_nil_iff, hc, hl, or_self, ite_false, List.length_map]
        exact List.mem_singleton_self _⟩)) t
    have off := all_off (env := env) (t := t) (n := (s.callers m).length)
      (l := (s.callers m).map fun q => .net q.net) (by simp)
    rw [On, this]
    simp only [evalUnaryOp, evalReduceOr, BitVec.zeroExtend_eq_setWidth, BitVec.setWidth_eq,
      ofBool_eq_one, bne_iff_ne, ne_eq, off]
    simp

/-- **Two rules that fire in the same cycle have no call in common.** -/
theorem exclusive (h : ∀ c ∈ s.gates, cellValid env c) {r q} (hr : r ∈ s.rules) (hq : q ∈ s.rules)
    (hne : q ≠ r) (hfr : On env t (.net r.net)) (hfq : On env t (.net q.net)) :
    q.calls.Disjoint r.calls := by
  have one : ∀ {a b : Rule}, b ∈ s.rules → a ∈ s.rules.takeWhile (· ≠ b) → On env t (.net a.net) →
      On env t (.net b.net) → a.calls.Disjoint b.calls := by
    intro a b hb ha hfa hfb x hxa hxb
    have hriv : a ∈ s.rivals b := by
      simp only [rivals, List.mem_filter, ha, true_and, Place.apart, Bool.not_eq_true',
        List.all_eq_false]
      exact ⟨x, hxa, by simpa using hxb⟩
    have hne := List.ne_nil_of_mem hriv
    exact (first h hb hne).mp ((fires h hb).mp hfb _ (by simp [needs, hne])) a hriv hfa
  have : ∀ l : List Rule, q ∈ l → r ∈ l → q ∈ l.takeWhile (· ≠ r) ∨ r ∈ l.takeWhile (· ≠ q) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.takeWhile_cons]
      grind
  rcases this _ hq hr with h' | h'
  · exact one hr h' hfq hfr
  · exact fun x hx hx' => one hq h' hfr hfq hx' hx

/-- The nets of the schedule are those of the parts. -/
abbrev Nets (s : Schedule) (env : NetEnv) (t : Nat) (os : List Offer) : Prop :=
  os.map (fun o => (o.can, o.ask, o.ev.ref)) =
    s.methods.map fun m => (evalBitsW env t 1 [m.can], evalBitsW env t 1 [m.ask], m.ref)

theorem Nets.refs {os} (nets : s.Nets env t os) : os.map (·.ev.ref) = s.methods.map (·.ref) := by
  simpa [Function.comp_def] using congrArg (List.map fun x => x.2.2) nets

theorem place (ok : s.Ok) {os} (nets : s.Nets env t os) {r} (hr : r ∈ s.rules) :
    (pick os r.calls).map Ev.ref ∈ s.places := by
  rw [pick_refs (nets.refs ▸ (ok.calls r hr).2)]
  exact List.mem_append_left _ (List.mem_map_of_mem hr)

/-- What the control of a netlist must ensure in a cycle.  The generated gates do, but a design
can also have its own gates: for example, when two rules never fire together for a reason that
only the design knows, none of them has to wait for the other. -/
structure Fired (s : Schedule) (env : NetEnv) (t : Nat) : Prop where
  can : ∀ r ∈ s.rules, On env t (.net r.net) → ∀ m ∈ s.methods, m.ref ∈ r.calls → On env t m.can
  apart : ∀ r ∈ s.rules, ∀ q ∈ s.rules, q ≠ r → On env t (.net r.net) → On env t (.net q.net) →
    q.calls.Disjoint r.calls
  asked : ∀ m ∈ s.methods, s.callers m ≠ [] →
    (On env t m.ask ↔ ∃ r ∈ s.callers m, On env t (.net r.net))

theorem gates_fired (h : ∀ c ∈ s.gates, cellValid env c) : s.Fired env t where
  can r hr on m hm hc := (fires h hr).mp on _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, by simpa using hc⟩))))
  apart _ hr _ hq := exclusive h hr hq
  asked _ hm := asked h hm

/-- The net is 1 when the rule fires. -/
abbrev _root_.Graphiti.AtomicActions.Lowering.Rule.Has (r : Rule) (n : Nat) : Prop := ∃ b ∈ .net r.net :: r.guard, b = .net n

/-- What a design with its own gates has to check about its schedule.  Here the `guard` of a rule
lists the nets that are 1 when it fires.  `opposites` are pairs of nets that are never 1 together,
and `asks` says which nets are the "or" of others. -/
structure Covers (s : Schedule) (opposites : List (Nat × Nat)) (asks : List (Nat × List Nat)) : Prop where
  can : ∀ r ∈ s.rules, ∀ m ∈ s.methods, m.ref ∈ r.calls → m.can = .one ∨ ∃ b ∈ r.guard, b = m.can
  apart : ∀ r ∈ s.rules, ∀ q ∈ s.rules, q = r ∨ q.calls.apart r.calls = true ∨ ∃ p ∈ opposites,
    r.Has p.1 ∧ q.Has p.2 ∨ q.Has p.1 ∧ r.Has p.2
  asks : ∀ m ∈ s.methods, s.callers m = [] ∨ (s.callers m).map (fun r => .net r.net) = [m.ask] ∨
    ∃ p ∈ asks, m.ask = .net p.1 ∧ (s.callers m).map (·.net) = p.2

instance {opposites asks} : Decidable (s.Covers opposites asks) :=
  decidable_of_iff (_ ∧ _ ∧ _) ⟨fun h => ⟨h.1, h.2.1, h.2.2⟩, fun h => ⟨h.can, h.apart, h.asks⟩⟩

/-- The rest is about the gates. -/
theorem Covers.fired {opposites asks} (h : s.Covers opposites asks)
    (guards : ∀ r ∈ s.rules, On env t (.net r.net) → ∀ b ∈ r.guard, On env t b)
    (never : ∀ p ∈ opposites, On env t (.net p.1) → ¬ On env t (.net p.2))
    (ors : ∀ p ∈ asks, On env t (.net p.1) ↔ ∃ n ∈ p.2, On env t (.net n)) : s.Fired env t where
  can r hr on m hm hc := by
    rcases h.can r hr m hm hc with e | ⟨b, hb, e⟩
    · simp [on_iff, e, evalBit]
    · exact e ▸ guards r hr on b hb
  apart r hr q hq hne on on' := by
    have all : ∀ r ∈ s.rules, On env t (.net r.net) → ∀ b ∈ .net r.net :: r.guard, On env t b := by
      intro r hr on b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact on
      · exact guards r hr on b hb
    rcases h.apart r hr q hq with e | e | ⟨p, hp, e⟩
    · exact absurd e hne
    · intro c hc hc'
      simp only [Place.apart, List.all_eq_true] at e
      have := e c hc
      simp at this
      exact this c hc' rfl
    · have := never p hp
      grind
  asked m hm hc := by
    rcases h.asks m hm with e | e | ⟨p, hp, e, e'⟩
    · exact absurd e hc
    · have : (∃ r ∈ s.callers m, On env t (.net r.net)) ↔
          ∃ b ∈ (s.callers m).map (fun r => Bit.net r.net), On env t b := by simp
      simp [this, e]
    · rw [e, ors p hp, ← e']
      simp

/-- **The calls of a cycle** that the wires show are those of the rules that fire, and those of
the ports. -/
theorem Fired.cycle (ok : s.Ok) (h : s.Fired env t) {os : List Offer} (nets : s.Nets env t os) :
    (os.flatMap Offer.shown).Perm
      (((s.rules.filter fun r => On env t (.net r.net)).map fun r => pick os r.calls).flatten ++
        (os.filter fun o => s.rules.all fun r => decide (o.ev.ref ∉ r.calls)).flatMap Offer.shown) := by
  have refs := nets.refs
  have fired : ∀ p ∈ (s.rules.filter fun r => On env t (.net r.net)).map (·.calls),
      p.Nodup ∧ ∀ c ∈ p, c ∈ os.map (·.ev.ref) := by
    intro p hp
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hp
    rw [refs]
    exact ok.calls r (List.mem_filter.mp hr).1
  have := offers_sorted (os := os) (ps := (s.rules.filter fun r => On env t (.net r.net)).map (·.calls))
    (free := fun o => s.rules.all fun r => decide (o.ev.ref ∉ r.calls)) (refs ▸ ok.methods)
    (fun p hp => (fired p hp).2) ?_ ?_ (by grind)
  · simpa [Function.comp_def] using this
  · refine List.nodup_flatten.mpr ⟨fun p hp => (fired p hp).1, List.pairwise_map.mpr ?_⟩
    refine (ok.rules.filter _).imp_of_mem fun {a b} ha hb hne => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at ha hb
    exact h.apart b hb.1 a ha.1 hne hb.2 ha.2
  · intro o ho hf
    obtain ⟨m, hm, he⟩ := List.mem_map.mp (nets ▸ List.mem_map_of_mem ho)
    simp only [Prod.mk.injEq] at he
    have hc : s.callers m ≠ [] := by
      simp only [callers, ne_eq, List.filter_eq_nil_iff]
      grind
    rw [← he.1, ← he.2.1, ← he.2.2, show evalBitsW env t 1 [m.ask] = 1#1 ↔ _ from h.asked m hm hc]
    simp only [callers, List.mem_filter, List.mem_map, decide_eq_true_eq]
    constructor
    · rintro ⟨-, r, ⟨hr, hmr⟩, hon⟩
      exact ⟨_, ⟨r, ⟨hr, hon⟩, rfl⟩, hmr⟩
    · rintro ⟨_, ⟨r, ⟨hr, hon⟩, rfl⟩, hmr⟩
      exact ⟨h.can r hr hon m hm hmr, r, ⟨hr, hmr⟩, hon⟩

/-- **The gates are right.** -/
theorem cycle (ok : s.Ok) (h : ∀ c ∈ s.gates, cellValid env c) {os : List Offer}
    (nets : s.Nets env t os) :
    (os.flatMap Offer.shown).Perm
      (((s.rules.filter fun r => On env t (.net r.net)).map fun r => pick os r.calls).flatten ++
        (os.filter fun o => s.rules.all fun r => decide (o.ev.ref ∉ r.calls)).flatMap Offer.shown) :=
  (gates_fired h).cycle ok nets

end Schedule

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.Schedule.cycle
