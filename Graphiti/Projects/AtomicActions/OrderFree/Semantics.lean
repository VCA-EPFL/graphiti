/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Graphiti.Projects.AtomicActions.Congruence

@[expose] public section

/-!
# Order-free action semantics (experimental)

The direction worked out in `notes/action-order.md`:
- the conflict matrix is the only source of order: an action fires its calls in
  *some* order that the matrix allows, and no order is fixed by hand;
- a wire is undirected: its two ends carry the same value, nothing more (W);
- an action that contradicts the matrix has no allowed order, so it never fires
  (void);
- commutation of conflict-free pairs is an optional property (`Commutes`), not
  a requirement.

Main results:
- `fire_void`: an action whose calls cannot be ordered never fires;
- `fireEv_product` (separation): if the matrix constrains nothing across the
  two sides of a product, the product fires a bag of calls exactly when each
  side fires its own;
- `fireEv_elim` (node elimination): a node that every action leaves as it found
  it is just a constraint on the values of its calls (see `Nodes.lean`).
-/

namespace Graphiti

/-- Any order of `[a, b]` is `[a, b]` or `[b, a]`. -/
theorem List.perm_pair_iff {α : Type _} {a b : α} {o : List α} :
    o.Perm [a, b] ↔ o = [a, b] ∨ o = [b, a] := by
  classical
  constructor
  · intro h
    match o, h.length_eq with
    | [x, y], _ =>
      rw [List.cons_perm_iff_perm_erase] at h
      by_cases hx : x = a
      · subst hx
        simp_all
      · simp_all [List.erase_cons]
  · rintro (rfl | rfl)
    · simp
    · exact List.Perm.swap _ _ _

/-- Any order of `[a, b, c]` is one of its six permutations. -/
theorem List.perm_triple_iff {α : Type _} {a b c : α} {o : List α} :
    o.Perm [a, b, c] ↔ o = [a, b, c] ∨ o = [a, c, b] ∨ o = [b, a, c] ∨ o = [b, c, a] ∨
      o = [c, a, b] ∨ o = [c, b, a] := by
  classical
  constructor
  · intro h
    match o, h.length_eq with
    | [x, y, z], _ =>
      rw [List.cons_perm_iff_perm_erase] at h
      by_cases ha : a = x <;> by_cases hb : b = x <;> by_cases hc : c = x <;>
        simp_all [List.erase_cons, List.perm_pair_iff] <;> grind
  · intro h
    simp only [List.perm_iff_count]
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.count_cons] <;> omega

namespace CM

variable {Ident : Type _}

/-- A list of calls can be put in some allowed order only if every pair is
allowed one way or the other. -/
def Orderable (cm : CM Ident) (l : List (Ev Ident)) : Prop :=
  l.Pairwise (fun x y => cm x.ref y.ref ∨ cm y.ref x.ref)

theorem Admissible.orderable_of_perm {cm : CM Ident} {o l : List (Ev Ident)}
    (h : cm.Admissible o) (hp : o.Perm l) : cm.Orderable l :=
  (hp.pairwise_iff (fun h => Or.symm h)).mp (h.imp Or.inl)

/-- Ports that may never be together: conflict. -/
def writesBeforeReads : CM Ident
  | .inp _, .out _ => True
  | _, _ => False

/-! `simp` lemmas for matrix entries.  They are stated as propositions, not
proved by unfolding: `simp` cannot discharge a side condition such as
`cm p q` through a definitional unfolding (it fails to assign the proof). -/

@[simp] theorem sum_iff {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident} {x y} :
    sum own cm₁ cm₂ x y ↔
      (own x → own y → cm₁ x y) ∧ (own x = false → own y = false → cm₂ x y) := by
  unfold sum
  split <;> split <;> simp_all

@[simp] theorem readsBeforeWrite_out {p : InternalPort Ident} {y} :
    (readsBeforeWrite : CM Ident) (.out p) y :=
  trivial

@[simp] theorem writesBeforeReads_inp_out {p q : InternalPort Ident} :
    (writesBeforeReads : CM Ident) (.inp p) (.out q) :=
  trivial

/-- `cm` puts no constraint between the calls that `own` selects and the
others: across the two groups, both orders are allowed. -/
def Separates (cm : CM Ident) (own : PortRef Ident → Bool) : Prop :=
  ∀ p q, own p → own q = false → cm p q ∧ cm q p


@[simp] theorem sum_separates {own : PortRef Ident → Bool} {cm₁ cm₂ : CM Ident} :
    (sum own cm₁ cm₂).Separates own := by
  intro p q hp hq
  simp [sum, hp, hq]

/-- Every pair may come in either order.  A lemma rather than unfolding `top`,
so that `simp` can discharge side conditions like `top p q`. -/
@[simp] theorem top_apply {p q : PortRef Ident} : (top : CM Ident) p q := trivial

@[simp] theorem top_separates {own : PortRef Ident → Bool} : (top : CM Ident).Separates own := by
  simp [Separates]

end CM

namespace Module

variable {Ident : Type _} [DecidableEq Ident] {S : Type _}

/-- Order-free meaning of a bag of calls: they fire in some order that `cm`
allows. -/
def fireEv (cm : CM Ident) (m : Module Ident S) (E : List (Ev Ident)) : RelInt S :=
  fun s s' => ∃ o, o.Perm E ∧ cm.Admissible o ∧ m.evFires o s s'

/-- Order-free meaning of an action: one value per wire, and some order of its
calls that `cm` allows. -/
def fire (cm : CM Ident) (m : Module Ident S) (a : Action Ident) : RelInt S :=
  fun s s' => ∃ vs : List (Σ T : Type, T), vs.length = a.length ∧ m.fireEv cm (a.events vs) s s'

/-- Only the bag of calls matters, not the order it is written in. -/
theorem fireEv_perm {cm : CM Ident} {m : Module Ident S} {E E' : List (Ev Ident)}
    (h : E.Perm E') : m.fireEv cm E = m.fireEv cm E' := by
  funext s s'
  simp only [fireEv, h.congr_right]

@[simp] theorem fireEv_nil {cm : CM Ident} {m : Module Ident S} {s s'} :
    m.fireEv cm [] s s' ↔ s = s' := by
  simp [fireEv, CM.Admissible]

@[simp] theorem fireEv_single {cm : CM Ident} {m : Module Ident S} {e s s'} :
    m.fireEv cm [e] s s' ↔ m.evStep e s s' := by
  simp [fireEv, CM.Admissible]

/-- Conflict-free pairs commute.  An optional property, not a requirement. -/
def Commutes (cm : CM Ident) (m : Module Ident S) : Prop :=
  ∀ e f : Ev Ident, cm e.ref f.ref → cm f.ref e.ref → m.evFires [e, f] = m.evFires [f, e]

/-- **Void.** If the calls of an action cannot be ordered, it never fires. -/
theorem fire_void {cm : CM Ident} {m : Module Ident S} {a : Action Ident}
    (h : ∀ vs : List (Σ T : Type, T), vs.length = a.length → ¬ cm.Orderable (a.events vs))
    {s s'} : ¬ m.fire cm a s s' := by
  rintro ⟨vs, hl, o, hp, ha, -⟩
  exact h vs hl (ha.orderable_of_perm hp)

/-- An action with one wire fires its two calls in one of the two orders. -/
theorem fire_single {cm : CM Ident} {m : Module Ident S} {c : Connection Ident} {s s'} :
    m.fire cm [c] s s' ↔ ∃ v : Σ T : Type, T,
      (cm (.out c.output) (.inp c.input) ∧ m.evFires [.out c.output v, .inp c.input v] s s') ∨
      (cm (.inp c.input) (.out c.output) ∧ m.evFires [.inp c.input v, .out c.output v] s s') := by
  simp only [fire, fireEv, List.length_cons, List.length_nil, exists_vals_succ,
    List.length_eq_zero_iff, exists_eq_left, Action.events, List.zipWith_cons_cons,
    List.zipWith_nil_right, List.singleton_append, List.perm_pair_iff]
  constructor
  · rintro ⟨v, o, ho, ha, hf⟩
    rcases ho with rfl | rfl <;> refine ⟨v, ?_⟩ <;> simp_all [CM.Admissible, Ev.ref]
  · rintro ⟨v, ⟨hc, hf⟩ | ⟨hc, hf⟩⟩
    · exact ⟨v, _, Or.inl rfl, by simpa [CM.Admissible, Ev.ref] using hc, hf⟩
    · exact ⟨v, _, Or.inr rfl, by simpa [CM.Admissible, Ev.ref] using hc, hf⟩

section Product

variable {J K : Type _} {m₁ : Module Ident J} {m₂ : Module Ident K}

@[simp] theorem owns_product {r : PortRef Ident} :
    (m₁.product m₂).owns r = (m₁.owns r || m₂.owns r) := by
  cases r with
  | inp p =>
    simpa only [owns, Option.isSome_map, Option.isSome_or] using
      congrArg Option.isSome (find?_fst_product_inputs (m₁ := m₁) (m₂ := m₂) (p := p))
  | out p =>
    simpa only [owns, Option.isSome_map, Option.isSome_or] using
      congrArg Option.isSome (find?_fst_product_outputs (m₁ := m₁) (m₂ := m₂) (p := p))

/-- **Separation.** If the matrix constrains nothing across the two sides, a
product fires a bag of calls exactly when each side fires its own calls. -/
theorem fireEv_product {cm : CM Ident} (hcm : cm.Separates m₁.owns) {E : List (Ev Ident)}
    {x y x' y'} :
    (m₁.product m₂).fireEv cm E (x, y) (x', y') ↔
      m₁.fireEv cm (E.filter (m₁.owns ·.ref)) x x' ∧
      m₂.fireEv cm (E.filter (!m₁.owns ·.ref)) y y' := by
  constructor
  · rintro ⟨o, hp, ha, hf⟩
    rw [evFires_product] at hf
    exact ⟨⟨_, hp.filter _, ha.filter _, hf.1⟩, ⟨_, hp.filter _, ha.filter _, hf.2⟩⟩
  · rintro ⟨⟨o₁, hp₁, ha₁, h₁⟩, ⟨o₂, hp₂, ha₂, h₂⟩⟩
    have own₁ : ∀ e ∈ o₁, m₁.owns e.ref := by simp [hp₁.mem_iff]
    have own₂ : ∀ e ∈ o₂, m₁.owns e.ref = false := by simp [hp₂.mem_iff]
    refine ⟨o₁ ++ o₂, (hp₁.append hp₂).trans (List.filter_append_perm _ _), ?_, ?_⟩
    · simp only [CM.Admissible, List.pairwise_append] at *
      grind [CM.Separates]
    · simp_all [evFires_product, List.filter_eq_self.2, List.filter_eq_nil_iff.2]

/-- **Node elimination.** Let `m₂` be a node that, from state `e`, fires its
calls only by returning to `e`, and exactly when their values satisfy `C`
(`pure f`: the output is `f` of the input; `fork2`: its three ports carry one
value).  Next to `m₁`, such a node is just the constraint `C`. -/
theorem fireEv_elim {cm : CM Ident} (hcm : cm.Separates m₁.owns) {E : List (Ev Ident)} {e : K}
    {C : Prop} (hn : ∀ s', m₂.fireEv cm (E.filter (!m₁.owns ·.ref)) e s' ↔ s' = e ∧ C)
    {x x' s'} :
    (m₁.product m₂).fireEv cm E (x, e) (x', s') ↔
      s' = e ∧ C ∧ m₁.fireEv cm (E.filter (m₁.owns ·.ref)) x x' := by
  rw [fireEv_product hcm, hn]
  grind

end Product

end Module

end Graphiti
