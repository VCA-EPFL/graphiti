/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Machine
import Graphiti.Projects.AtomicActions.Design
import Mathlib.Data.List.Flatten

/-!
# Joining two circuits: one order for a cycle

Two circuits run side by side, and some outputs of one are wired to inputs of the
other (`links`, in both directions).  In the module, a link is a rule that fires both
ends at once: `joined`.  In the circuit, all handshakes of a cycle happen at once.

So a cycle has to be read as a sequence: the ports and the links in some order, a link
being one step for both sides.  Each side has its matrix, and the order must suit both.

- `forced`: an order that the matrix leaves no choice about, between two *places*.  A
  place is all the calls of one step: a port, the two ends of a link, or the calls of
  a rule (`Rules.lean`);
- `CM.before`: the same, through any number of places;
- `CM.OneOrder`: `before` has no cycle.  This is the only condition on the matrices,
  and `check_order` decides it.  It fails if one side needs link `c` before link `e`,
  and the other side `e` before `c`;
- `CM.joined`: the matrix of the result.  A port may come before another unless it is
  forced to come after it.

`Tracks.join`: under `OneOrder`, if both sides follow their modules, together they
follow the joined module, under the joined matrix.
-/

namespace Graphiti

open AtomicActions.Lowering

/-- The ports that one step uses. -/
abbrev Place := List (PortRef String)

/-- A link uses its two ends. -/
def Place.link (c : Connection String) : Place := [.out c.output, .inp c.input]

theorem Place.link_injective : Function.Injective Place.link := by
  rintro ⟨_, _⟩ ⟨_, _⟩ h
  simpa [link] using h

namespace CM

/-- The matrix lets `a` come before `b`, but not after. -/
def forced (cm : CM String) [DecidableRel cm] (a b : Place) : Bool :=
  !decide (a = b) && a.any fun x => b.any fun y => !decide (cm y x)

/-- `forced`, through at most `n` places of `ps`. -/
def reach (cm : CM String) [DecidableRel cm] (ps : List Place) : Nat → Place → Place → Bool
  | 0, a, b => cm.forced a b
  | n + 1, a, b => cm.forced a b || ps.any fun c => cm.forced a c && reach cm ps n c b

/-- `a` has to come before `b`. -/
def before (cm : CM String) [DecidableRel cm] (ps : List Place) (a b : Place) : Bool :=
  cm.reach ps ps.length a b

/-- The places `ps` can be put in one order, whichever of them are used. -/
structure OneOrder (cm : CM String) [DecidableRel cm] (ps : List Place) : Prop where
  trans : ∀ a ∈ ps, ∀ b ∈ ps, ∀ c ∈ ps, cm.before ps a b → cm.before ps b c → cm.before ps a c
  irrefl : ∀ a ∈ ps, ¬ cm.before ps a a

instance {cm : CM String} [DecidableRel cm] {ps} : Decidable (cm.OneOrder ps) :=
  decidable_of_iff (_ ∧ _) ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.trans, h.irrefl⟩⟩

/-- The matrix of the joined circuit. -/
def joined (cm : CM String) [DecidableRel cm] (ps : List Place) : CM String :=
  fun x y => ¬ cm.before ps [y] [x]

instance {cm : CM String} [DecidableRel cm] {ps} : DecidableRel (cm.joined ps) := fun _ _ => by
  unfold joined
  infer_instance

theorem before_of_forced {cm : CM String} [DecidableRel cm] {ps a b} (h : cm.forced a b) :
    cm.before ps a b := by
  unfold before
  cases ps.length <;> simp [reach, h]

end CM

/-! ## Putting things in an order -/

section Insert

variable {α : Type _} {R : α → α → Prop}

/-- `x` fits somewhere in an ordered list. -/
theorem exists_insert (x : α) {l : List α} (trans : ∀ a ∈ l, ∀ b ∈ l, R a x → R x b → R a b)
    (irrefl : ∀ a ∈ l, ¬ R a a) (h : l.Pairwise fun a b => ¬ R b a) :
    ∃ l', l'.Perm (x :: l) ∧ l.Sublist l' ∧ l'.Pairwise fun a b => ¬ R b a := by
  induction l with
  | nil => exact ⟨[x], .refl _, by simp, by simp⟩
  | cons a l ih =>
    rw [List.pairwise_cons] at h
    by_cases hx : R x a
    · refine ⟨x :: a :: l, .refl _, by simp, List.pairwise_cons.mpr ⟨fun e he hex => ?_,
        List.pairwise_cons.mpr h⟩⟩
      have := trans e he a (by simp) hex hx
      grind
    · obtain ⟨l', hp, hs, hl⟩ := ih (by grind) (by grind) h.2
      refine ⟨a :: l', (hp.cons a).trans (.swap _ _ _), hs.cons_cons a,
        List.pairwise_cons.mpr ⟨fun e he => ?_, hl⟩⟩
      grind [hp.mem_iff]

theorem exists_insert_all {P : α → Prop} (xs : List α) {l : List α}
    (trans : ∀ a b c, P a → P b → P c → R a b → R b c → R a c) (irrefl : ∀ a, P a → ¬ R a a)
    (hxs : ∀ x ∈ xs, P x) (hl : ∀ x ∈ l, P x) (h : l.Pairwise fun a b => ¬ R b a) :
    ∃ l', l'.Perm (xs ++ l) ∧ l.Sublist l' ∧ l'.Pairwise fun a b => ¬ R b a := by
  induction xs with
  | nil => exact ⟨l, .refl _, .refl _, h⟩
  | cons x xs ih =>
    obtain ⟨l₁, hp₁, hs₁, h₁⟩ := ih (by grind)
    have hP : ∀ a ∈ l₁, P a := by grind [hp₁.mem_iff]
    obtain ⟨l₂, hp₂, hs₂, h₂⟩ := exists_insert x
      (fun a ha b hb => trans a x b (hP a ha) (hxs x (by simp)) (hP b hb))
      (fun a ha => irrefl a (hP a ha)) h₁
    exact ⟨l₂, hp₂.trans (hp₁.cons x), hs₁.trans hs₂, h₂⟩

end Insert

namespace AtomicActions.Lowering

open Module

/-! ## The joined module -/

section

variable {S₁ S₂ : Type}

/-- `m₁` and `m₂` side by side; each link is a rule that fires its two ends. -/
def joined (m₁ : StringModule S₁) (m₂ : StringModule S₂) (cm : CM String)
    (links : List (Connection String)) : StringModule (S₁ × S₂) :=
  (m₁.product m₂).withActions cm (links.map ([·]))

/-- What happens at a place: a port event, or a value that goes over a link. -/
abbrev Happening := Ev String ⊕ (Connection String × Σ T : Type, T)

def Happening.place : Happening → Place := Sum.elim (fun e => [e.ref]) fun f => .link f.1

def Happening.events : Happening → List (Ev String)
  | .inl e => [e]
  | .inr (c, v) => [.out c.output v, .inp c.input v]

theorem Happening.map_ref {h : Happening} : h.events.map Ev.ref = h.place := by
  match h with
  | .inl _ => rfl
  | .inr _ => rfl

/-- The port is an end of a link. -/
def linked (links : List (Connection String)) (r : PortRef String) : Bool :=
  links.any fun c => r == .out c.output || r == .inp c.input

end

/-! ## Runs of two modules as one run -/

section

variable {S S₁ S₂ : Type}

theorem Does.split {m : StringModule S} {s s' : S} {b tr : List (Ev String)} (hb : b.length ≤ 1)
    (h : Does m s ((b ++ tr).map Ev.toIO) s') :
    ∃ s₁ s₂, Does m s [] s₁ ∧ m.evFires b s₁ s₂ ∧ Does m s₂ (tr.map Ev.toIO) s' := by
  match b, hb with
  | [], _ => exact ⟨s, s, .refl, rfl, h⟩
  | [e], _ =>
    refine (h.ind (Q := fun s l s' => Does m s l s' ∧ (l = e.toIO :: tr.map Ev.toIO →
      ∃ s₁ s₂, Does m s [] s₁ ∧ m.evFires [e] s₁ s₂ ∧ Does m s₂ (tr.map Ev.toIO) s'))
      (by simp [Does.refl]) ?_ ?_).2 rfl
    · intro e' s s₁ l s' he hl
      refine ⟨(Does.batch (b := [e']) ⟨_, he, rfl⟩).trans hl.1, fun heq => ?_⟩
      obtain ⟨h, rfl⟩ := List.cons.inj heq
      obtain rfl : e' = e := by cases e' <;> cases e <;> simp_all [Ev.toIO]
      exact ⟨s, s₁, .refl, ⟨_, he, rfl⟩, hl.1⟩
    · intro r hr s s₁ l s' hs ih
      refine ⟨(Does.rule hr hs).trans ih.1, fun heq => ?_⟩
      obtain ⟨a, b, h₁, h₂⟩ := ih.2 heq
      exact ⟨a, b, (Does.rule hr hs).trans h₁, h₂⟩

variable {m₁ : StringModule S₁} {m₂ : StringModule S₂} {cm : CM String}
  {links : List (Connection String)}

theorem Does.left {s s' : S₁} {t : S₂} (h : Does m₁ s [] s') :
    Does (joined m₁ m₂ cm links) (s, t) [] (s', t) := by
  refine h.ind (Q := fun s l s' => l = [] → Does (joined m₁ m₂ cm links) (s, t) [] (s', t))
    (fun _ _ => .refl) (by simp) (fun r hr s s₁ _ s' hs ih h => ?_) rfl
  have : Does (joined m₁ m₂ cm links) (s, t) [] (s₁, t) := .rule (r := liftL' r)
    (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem hr))) ⟨hs, rfl⟩
  exact this.trans (ih h)

theorem Does.right {s : S₁} {t t' : S₂} (h : Does m₂ t [] t') :
    Does (joined m₁ m₂ cm links) (s, t) [] (s, t') := by
  refine h.ind (Q := fun t l t' => l = [] → Does (joined m₁ m₂ cm links) (s, t) [] (s, t'))
    (fun _ _ => .refl) (by simp) (fun r hr t t₁ _ t' hs ih h => ?_) rfl
  have : Does (joined m₁ m₂ cm links) (s, t) [] (s, t₁) := .rule (r := liftR' r)
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr))) ⟨hs, rfl⟩
  exact this.trans (ih h)

/-- The two ends of each link are on different sides. -/
def Across (m₁ : StringModule S₁) (links : List (Connection String)) : Prop :=
  ∀ c ∈ links, m₁.owns (.out c.output) = !m₁.owns (.inp c.input)

theorem Across.sum (hx : Across m₁ links) {c} (hc : c ∈ links) {cm₁ cm₂ : CM String} :
    CM.sum m₁.owns cm₁ cm₂ (.out c.output) (.inp c.input) := by
  have := hx c hc
  cases h : m₁.owns (.inp c.input) <;> simp_all

/-- One step of the joined module, from what each side does. -/
theorem Does.happening {cm₁ cm₂} {s s' : S₁} {t t' : S₂} {h : Happening}
    (hl : ∀ c v, h = .inr (c, v) → c ∈ links) (hx : Across m₁ links)
    (hu : ∀ e, h = .inl e → linked links e.ref = false)
    (h₁ : m₁.evFires (h.events.filter (m₁.owns ·.ref)) s s')
    (h₂ : m₂.evFires (h.events.filter (!m₁.owns ·.ref)) t t') :
    Does (joined m₁ m₂ (.sum m₁.owns cm₁ cm₂) links) (s, t)
      ((h.elim ([·]) fun _ => []).map Ev.toIO) (s', t') := by
  have hf := evFires_product.mpr ⟨h₁, h₂⟩
  match h with
  | .inl e =>
    refine .batch (evFires_withActions.mpr ⟨?_, hf⟩)
    have := hu e rfl
    simp only [List.mem_singleton, forall_eq, Sum.elim_inl]
    cases e <;> simp_all [linked, PortRef.HiddenBy, Ev.ref, Action.inputs, Action.outputs] <;> grind
  | .inr (c, v) =>
    have hc := hl c v rfl
    refine .rule (List.mem_append_left _ (List.mem_map_of_mem (List.mem_map_of_mem hc)))
      ⟨[v], rfl, _, .refl _, ?_, hf⟩
    simpa [Action.events, Ev.ref, -CM.sum_iff] using hx.sum hc

/-- Two runs, with the links at the same places in both, are one run. -/
theorem Does.join {cm₁ cm₂} {J : List Happening} {s s' : S₁} {t t' : S₂}
    (hl : ∀ c v, .inr (c, v) ∈ J → c ∈ links) (hx : Across m₁ links)
    (hu : ∀ e, .inl e ∈ J → linked links e.ref = false)
    (h₁ : Does m₁ s (((J.flatMap (·.events)).filter (m₁.owns ·.ref)).map Ev.toIO) s')
    (h₂ : Does m₂ t (((J.flatMap (·.events)).filter (!m₁.owns ·.ref)).map Ev.toIO) t') :
    Does (joined m₁ m₂ (.sum m₁.owns cm₁ cm₂) links) (s, t)
      ((J.flatMap (Sum.elim ([·]) fun _ => [])).map Ev.toIO) (s', t') := by
  induction J generalizing s t with
  | nil => exact h₁.left.trans h₂.right
  | cons h J ih =>
    simp only [List.flatMap_cons, List.filter_append] at h₁ h₂ ⊢
    have len : (h.events.filter (m₁.owns ·.ref)).length ≤ 1 ∧
        (h.events.filter (!m₁.owns ·.ref)).length ≤ 1 := by
      match h with
      | .inl e => exact ⟨List.length_filter_le _ _, List.length_filter_le _ _⟩
      | .inr (c, v) =>
        have := hx c (hl c v (by simp))
        cases h : m₁.owns (.inp c.input) <;>
          simp_all [Happening.events, Ev.ref]
    obtain ⟨s₁, s₂, hs, hs₁, h₁⟩ := h₁.split len.1
    obtain ⟨t₁, t₂, ht, ht₁, h₂⟩ := h₂.split len.2
    have := Does.happening (cm₁ := cm₁) (cm₂ := cm₂) (h := h) (links := links)
      (by grind) hx (by grind) hs₁ ht₁
    rw [List.map_append]
    exact (hs.left.trans ht.right).trans (this.trans (ih (by grind) (by grind) h₁ h₂))

end

/-! ## The events of a cycle, in one order -/

section

variable {cm : CM String} [DecidableRel cm] {ps : List Place}

/-- The steps `X` are in an order that the matrix leaves open.  Then the steps `F` fit in
between, so that the matrix allows all the calls. -/
theorem _root_.Graphiti.CM.OneOrder.arrange (order : cm.OneOrder ps) {α : Type _}
    {events : α → List (Ev String)} {F X : List α}
    (hs : ∀ a ∈ F ++ X, (events a).map Ev.ref ∈ ps ∧ cm.Admissible (events a))
    (hn : ((F ++ X).map fun a => (events a).map Ev.ref).Nodup)
    (hX : X.Pairwise fun a b => ¬ cm.before ps ((events b).map Ev.ref) ((events a).map Ev.ref)) :
    ∃ J : List α, J.Perm (F ++ X) ∧ X.Sublist J ∧ cm.Admissible (J.flatMap events) := by
  obtain ⟨J, hJ, hsub, ho⟩ := exists_insert_all (P := fun a => (events a).map Ev.ref ∈ ps)
    (R := fun a b => cm.before ps ((events a).map Ev.ref) ((events b).map Ev.ref)) F (l := X)
    (fun a b c ha hb hc => order.trans _ ha _ hb _ hc) (fun a ha => order.irrefl _ ha)
    (fun a ha => (hs a (by simp [ha])).1) (fun a ha => (hs a (by simp [ha])).1) hX
  have hnJ := (hJ.map _).nodup_iff.mpr hn
  refine ⟨J, hJ, hsub, List.pairwise_flatMap.mpr ⟨fun a ha => (hs a (hJ.mem_iff.mp ha)).2, ?_⟩⟩
  refine (ho.and (List.pairwise_map.mp hnJ)).imp fun {a b} h x hx y hy => ?_
  by_contra hxy
  refine h.1 (CM.before_of_forced ?_)
  simp only [CM.forced, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  exact ⟨by simpa using h.2.symm, _, List.mem_map_of_mem hy, _, List.mem_map_of_mem hx, hxy⟩

/-- The ports can be put in an order that the joined matrix allows. -/
theorem _root_.Graphiti.CM.OneOrder.ordered (order : cm.OneOrder ps) {E : List (Ev String)}
    (hE : ∀ e ∈ E, [e.ref] ∈ ps) : ∃ tr, tr.Perm E ∧ (cm.joined ps).Admissible tr := by
  obtain ⟨J, hp, -, hJ⟩ := exists_insert_all (P := fun e : Ev String => [e.ref] ∈ ps)
    (R := fun a b : Ev String => cm.before ps [a.ref] [b.ref]) E (l := [])
    (fun a b c ha hb hc => order.trans _ ha _ hb _ hc) (fun a ha => order.irrefl _ ha)
    hE (by simp) .nil
  exact ⟨J, by simpa using hp, hJ⟩

end

/-! ## The theorem -/

section

variable {S₁ S₂ : Type} {m₁ : StringModule S₁} {m₂ : StringModule S₂} {cm₁ cm₂ : CM String}
  [DecidableRel cm₁] [DecidableRel cm₂] {links : List (Connection String)}

/-- The ports of the two sides carry the events `H`: each link that is used shows one
value at both ends, and the other events are `E`. -/
def Links (links : List (Connection String)) (H E : List (Ev String)) : Prop :=
  ∃ F : List (Connection String × Σ T : Type, T), (∀ f ∈ F, f.1 ∈ links) ∧ (F.map Prod.fst).Nodup ∧
    H.Perm ((F.map Sum.inr).flatMap Happening.events ++ E)

/-- **Joining.**  Two sides that follow their modules follow the joined module, if one
order of all ports and links suits both matrices. -/
theorem Tracks.join {H₁ H₂ E : Nat → List (Ev String)} {Inv₁ Inv₂} {ext : List (PortRef String)}
    (h₁ : Tracks m₁ cm₁ H₁ Inv₁) (h₂ : Tracks m₂ cm₂ H₂ Inv₂)
    (own₁ : ∀ t, ∀ e ∈ H₁ t, m₁.owns e.ref) (own₂ : ∀ t, ∀ e ∈ H₂ t, m₁.owns e.ref = false)
    (across : Across m₁ links) (hlinks : ∀ t, Links links (H₁ t ++ H₂ t) (E t))
    (hext : ∀ t, ∀ e ∈ E t, e.ref ∈ ext) (hu : ∀ r ∈ ext, linked links r = false)
    (nodup : ∀ t, ((E t).map Ev.ref).Nodup)
    (order : (CM.sum m₁.owns cm₁ cm₂).OneOrder (ext.map ([·]) ++ links.map Place.link)) :
    Tracks (joined m₁ m₂ (.sum m₁.owns cm₁ cm₂) links)
      (CM.joined (.sum m₁.owns cm₁ cm₂) (ext.map ([·]) ++ links.map Place.link)) E
      fun t s => Inv₁ t s.1 ∧ Inv₂ t s.2 := by
  have hE : ∀ t, ∀ e ∈ E t, [e.ref] ∈ ext.map ([·]) ++ links.map Place.link := by
    grind
  refine ⟨?_, fun t => order.ordered (hE t), fun t s tr hs hp ha => ?_⟩
  · obtain ⟨s₁, hs₁, hi₁⟩ := h₁.start
    obtain ⟨s₂, hs₂, hi₂⟩ := h₂.start
    exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, hi₁, hi₂⟩
  obtain ⟨F, hF, hn, hH⟩ := hlinks t
  have hsteps : ∀ h ∈ (F.map .inr ++ tr.map .inl : List Happening), h.events.map Ev.ref ∈ ext.map ([·]) ++
      links.map Place.link ∧ (CM.sum m₁.owns cm₁ cm₂).Admissible h.events := by
    simp only [List.mem_append, List.mem_map, Happening.map_ref]
    rintro _ (⟨f, hf, rfl⟩ | ⟨e, he, rfl⟩)
    · exact ⟨.inr ⟨_, hF f hf, rfl⟩, by
        simpa [CM.Admissible, Happening.events, Ev.ref, -CM.sum_iff] using across.sum (hF f hf)⟩
    · exact ⟨by simpa [Happening.place] using hE t e (hp.mem_iff.mp he), by simp [CM.Admissible, Happening.events]⟩
  have hplaces : ((F.map .inr ++ tr.map .inl : List Happening).map fun h =>
      h.events.map Ev.ref).Nodup := by
    simp only [Happening.map_ref]
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · simpa [Happening.place, Function.comp_def] using hn.map Place.link_injective
    · simpa [Happening.place, Function.comp_def] using
        ((hp.map _).nodup_iff.mpr (nodup t)).map List.singleton_injective
    · simp only [List.map_map, List.mem_map]
      rintro _ ⟨f, -, rfl⟩ _ ⟨e, -, rfl⟩
      simp [Happening.place, Place.link]
  obtain ⟨J, hJ, hsub, hadm⟩ := order.arrange hsteps hplaces (by
    simpa [CM.Admissible, List.pairwise_map, CM.joined, Happening.map_ref, Happening.place] using ha)
  have hperm : (J.flatMap Happening.events).Perm (H₁ t ++ H₂ t) := by
    refine (hJ.flatMap_right _).trans (.trans ?_ hH.symm)
    rw [List.flatMap_append]
    exact .append (.refl _) (by simpa [List.flatMap_map, Happening.events] using hp)
  have p₁ : (H₁ t ++ H₂ t).filter (m₁.owns ·.ref) = H₁ t := by
    rw [List.filter_append, List.filter_eq_self.mpr (own₁ t),
      List.filter_eq_nil_iff.mpr (by simpa using own₂ t), List.append_nil]
  have p₂ : (H₁ t ++ H₂ t).filter (!m₁.owns ·.ref) = H₂ t := by
    rw [List.filter_append, List.filter_eq_nil_iff.mpr (by simpa using own₁ t),
      List.filter_eq_self.mpr (by simpa using own₂ t), List.nil_append]
  obtain ⟨s₁, hd₁, hi₁⟩ := h₁.cycle t s.1 _ hs.1 (p₁ ▸ hperm.filter _) hadm.sum_left
  obtain ⟨s₂, hd₂, hi₂⟩ := h₂.cycle t s.2 _ hs.2 (p₂ ▸ hperm.filter _) hadm.sum_right
  have htr : tr = J.flatMap (Sum.elim ([·]) fun _ => []) := by
    refine List.Sublist.eq_of_length ?_ ?_
    · simpa [List.flatMap_map] using hsub.flatMap (Sum.elim ([·]) fun _ => [])
    · simpa [List.flatMap_map] using
        (hJ.flatMap_right (Sum.elim ([·]) fun _ => [])).length_eq.symm
  refine ⟨(s₁, s₂), htr ▸ Does.join (J := J) (fun c v h => ?_) across (fun e h => ?_) hd₁ hd₂,
    hi₁, hi₂⟩
  · have : (c, v) ∈ F := by simpa using hJ.mem_iff.mp h
    exact hF _ this
  · have : e ∈ tr := by simpa using hJ.mem_iff.mp h
    exact hu _ (hext t e (hp.mem_iff.mp this))

end

end AtomicActions.Lowering

end Graphiti

#print axioms Graphiti.AtomicActions.Lowering.Tracks.join
