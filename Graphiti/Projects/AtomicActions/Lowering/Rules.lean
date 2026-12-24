/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Compose

/-!
# A design from circuits for its parts

A design calls its parts (queues, memories) from rules.  Each part has a circuit that
is known to follow its spec, under a matrix of its own.  In a cycle, the calls to all
parts happen at once.  If they are the calls of some rules and of some ports of the
design, and one order of these suits the matrices of the parts, then the circuit
follows the design: `Tracks.rules`.

There are two matrices, for two questions:

- the matrix of the **design** orders the calls inside one rule;
- the matrix of the **circuits** orders the rules of one cycle.  It depends on the
  hardware: a queue of one place needs `deq` before `enq`, one of two places does not.

The matrix of the result is not chosen, it is computed: `CM.exposed`.  Two ports of the
design may be used in an order unless the rules in between force the other one.

The parts are specs without internal rules, as `Sound.spec` gives them.
-/

namespace Graphiti

open AtomicActions.Lowering

/-- The matrix that a circuit shows, from the one of its parts.  A cycle does the steps
`ps`, and port `x` of the design calls the parts at `at' x`. -/
def CM.exposed (cm : CM String) [DecidableRel cm] (ps : List Place) (at' : PortRef String → Place) :
    CM String := fun x y => ¬ cm.before ps (at' y) (at' x)

instance {cm : CM String} [DecidableRel cm] {ps at'} : DecidableRel (cm.exposed ps at') :=
  fun _ _ => by
    unfold CM.exposed
    infer_instance

namespace AtomicActions.Lowering

open Module

variable {S₁ S₂ : Type}

/-- Without internal rules, a run is its events. -/
theorem Does.fires {m : StringModule S₁} (hm : m.internals = []) {b : List (Ev String)} {s s'}
    (h : Does m s (b.map Ev.toIO) s') : m.evFires b s s' := by
  refine h.ind (Q := fun s l s' => ∀ b : List (Ev String), l = b.map Ev.toIO → m.evFires b s s')
    ?_ ?_ (by simp [hm]) b rfl
  · rintro s b hb
    obtain rfl : b = [] := by simpa using hb.symm
    rfl
  · rintro e s s₁ tr s' he ih (_ | ⟨e', b⟩) hb
    · simp at hb
    · obtain ⟨h, rfl⟩ := List.cons.inj hb
      obtain rfl : e = e' := by cases e <;> cases e' <;> simp_all [Ev.toIO]
      exact ⟨_, he, ih b rfl⟩

/-! ## Parts side by side -/

/-- Inside the netlist `rtl`, the calls `H` to a part follow the module `m`, under `cm`. -/
structure Inside (rtl : RTLIL.Json.YosysModule) (m : StringModule S₁) (cm : CM String)
    (refs : List (PortRef String)) (H : RTLIL.Json.NetEnv → Nat → List (Ev String)) : Prop where
  internals : m.internals = []
  owns : ∀ r ∈ refs, m.owns r
  nodup : refs.Nodup
  calls : ∀ env t, ((H env t).map Ev.ref).Sublist refs
  cycles : ∀ env, rtl.valid env → ∃ Inv, Tracks m cm (H env) Inv

theorem Inside.and {rtl} {m₁ : StringModule S₁} {m₂ : StringModule S₂} {cm₁ cm₂ refs₁ refs₂ H₁ H₂}
    (h₁ : Inside rtl m₁ cm₁ refs₁ H₁) (h₂ : Inside rtl m₂ cm₂ refs₂ H₂)
    (apart : ∀ r ∈ refs₂, m₁.owns r = false) :
    Inside rtl (m₁.product m₂) (.sum m₁.owns cm₁ cm₂) (refs₁ ++ refs₂)
      fun env t => H₁ env t ++ H₂ env t where
  internals := by simp [product, h₁.internals, h₂.internals]
  owns r hr := by
    rw [owns_product]
    rcases List.mem_append.mp hr with h | h
    · simp [h₁.owns r h]
    · simp [h₂.owns r h]
  calls env t := by
    rw [List.map_append]
    exact (h₁.calls env t).append (h₂.calls env t)
  nodup := h₁.nodup.append h₂.nodup fun r hr hr' => by simpa [h₁.owns r hr] using apart r hr'
  cycles env hv := by
    obtain ⟨Inv₁, t₁⟩ := h₁.cycles env hv
    obtain ⟨Inv₂, t₂⟩ := h₂.cycles env hv
    have own₁ : ∀ t, ∀ e ∈ H₁ env t, m₁.owns e.ref := fun t e he =>
      h₁.owns _ ((h₁.calls env t).subset (List.mem_map_of_mem he))
    have own₂ : ∀ t, ∀ e ∈ H₂ env t, m₁.owns e.ref = false := fun t e he =>
      apart _ ((h₂.calls env t).subset (List.mem_map_of_mem he))
    have p₁ : ∀ t, (H₁ env t ++ H₂ env t).filter (m₁.owns ·.ref) = H₁ env t := fun t => by
      rw [List.filter_append, List.filter_eq_self.mpr (own₁ t),
        List.filter_eq_nil_iff.mpr (by simpa using own₂ t), List.append_nil]
    have p₂ : ∀ t, (H₁ env t ++ H₂ env t).filter (!m₁.owns ·.ref) = H₂ env t := fun t => by
      rw [List.filter_append, List.filter_eq_nil_iff.mpr (by simpa using own₁ t),
        List.filter_eq_self.mpr (by simpa using own₂ t), List.nil_append]
    refine ⟨fun t s => Inv₁ t s.1 ∧ Inv₂ t s.2, ?_, fun t => ?_, fun t s tr hs hp ha => ?_⟩
    · obtain ⟨s₁, hs₁, hi₁⟩ := t₁.start
      obtain ⟨s₂, hs₂, hi₂⟩ := t₂.start
      exact ⟨(s₁, s₂), ⟨hs₁, hs₂⟩, hi₁, hi₂⟩
    · obtain ⟨tr₁, hp₁, ha₁⟩ := t₁.ordered t
      obtain ⟨tr₂, hp₂, ha₂⟩ := t₂.ordered t
      have o₁ := fun e he => own₁ t e (hp₁.mem_iff.mp he)
      have o₂ := fun e he => own₂ t e (hp₂.mem_iff.mp he)
      refine ⟨tr₁ ++ tr₂, hp₁.append hp₂, List.pairwise_append.mpr
        ⟨ha₁.imp_of_mem fun ha hb h => ?_, ha₂.imp_of_mem fun ha hb h => ?_, fun a ha b hb => ?_⟩⟩
      · simpa [CM.sum, o₁ _ ha, o₁ _ hb] using h
      · simpa [CM.sum, o₂ _ ha, o₂ _ hb] using h
      · simp [CM.sum, o₁ a ha, o₂ b hb]
    · obtain ⟨s₁, hd₁, hi₁⟩ := t₁.cycle t s.1 _ hs.1 (p₁ t ▸ hp.filter _) ha.sum_left
      obtain ⟨s₂, hd₂, hi₂⟩ := t₂.cycle t s.2 _ hs.2 (p₂ t ▸ hp.filter _) ha.sum_right
      exact ⟨(s₁, s₂), .batch (evFires_product.mpr
        ⟨hd₁.fires h₁.internals, hd₂.fires h₂.internals⟩), hi₁, hi₂⟩

/-! ## The theorem -/

section

variable (B : StringModule S₁) (M : StringModule S₂) (φ : S₁ → S₂ → Prop) (ps : List Place)

/-- When the parts `B` do the calls `c`, the design `M` shows the events `e`: none for a
rule, one for a port. -/
structure Step (c e : List (Ev String)) : Prop where
  place : c.map Ev.ref ∈ ps
  step : ∀ s s' d, φ s d → B.evFires c s s' → ∃ d', Does M d (e.map Ev.toIO) d' ∧ φ s' d'

variable {B M φ ps} {cm : CM String} [DecidableRel cm]

/-- A sequence of steps. -/
theorem Does.steps {J : List (List (Ev String) × List (Ev String))} {s s' d}
    (h : ∀ a ∈ J, Step B M φ ps a.1 a.2) (hφ : φ s d) (hf : B.evFires (J.flatMap (·.1)) s s') :
    ∃ d', Does M d ((J.flatMap (·.2)).map Ev.toIO) d' ∧ φ s' d' := by
  induction J generalizing s d with
  | nil => exact ⟨d, .refl, hf ▸ hφ⟩
  | cons a J ih =>
    obtain ⟨s₁, h₁, h₂⟩ := evFires_append.mp hf
    obtain ⟨d₁, hd₁, hφ₁⟩ := (h a (by simp)).step _ _ _ hφ h₁
    obtain ⟨d', hd', hφ'⟩ := ih (fun a ha => h a (.tail _ ha)) hφ₁ h₂
    exact ⟨d', by simpa using hd₁.trans hd', hφ'⟩

/-- **A design from circuits for its parts.**  The parts follow `B`.  In each cycle, the
calls to them are those of some rules `F`, and `calls e` for each event `e` on a port of
the design.  Then the circuit follows the design `M`. -/
theorem Inside.rules {rtl refs H} {at' : PortRef String → Place} {calls : Ev String → List (Ev String)}
    {E : RTLIL.Json.NetEnv → Nat → List (Ev String)} (h : Inside rtl B cm refs H)
    (allowed : ∀ p ∈ ps, p ≠ [] ∧ p.Pairwise cm) (order : cm.OneOrder ps)
    (start : ∀ s, B.init_state s → ∃ d, M.init_state d ∧ φ s d)
    (hat : ∀ e, (calls e).map Ev.ref = at' e.ref)
    (ports : ∀ env t, ∀ e ∈ E env t, Step B M φ ps (calls e) [e])
    (cycle : ∀ env, rtl.valid env → ∀ t, ∃ F : List (List (Ev String)),
      (∀ c ∈ F, Step B M φ ps c []) ∧ (H env t).Perm (F.flatten ++ (E env t).flatMap calls)) :
    ∀ env, rtl.valid env → ∃ Inv, Tracks M (cm.exposed ps at') (E env) Inv := by
  intro env hv
  obtain ⟨Inv, ht⟩ := h.cycles env hv
  refine ⟨fun t d => ∃ s, Inv t s ∧ φ s d, ?_, fun t => ?_, ?_⟩
  · obtain ⟨s, hs, hi⟩ := ht.start
    obtain ⟨d, hd, hφ⟩ := start s hs
    exact ⟨d, hd, s, hi, hφ⟩
  · obtain ⟨J, hJ, -, ho⟩ := exists_insert_all (P := fun e : Ev String => at' e.ref ∈ ps)
      (R := fun a b => cm.before ps (at' a.ref) (at' b.ref)) (E env t) (l := [])
      (fun a b c ha hb hc => order.trans _ ha _ hb _ hc) (fun a ha => order.irrefl _ ha)
      (fun e he => hat e ▸ (ports env t e he).place) (by simp) .nil
    exact ⟨J, by simpa using hJ, ho⟩
  rintro t d tr ⟨s, hi, hφ⟩ hp ha
  obtain ⟨F, hF, hH⟩ := cycle env hv t
  let rules : List (List (Ev String) × List (Ev String)) := F.map (·, [])
  let shown : List (List (Ev String) × List (Ev String)) := tr.map fun e => (calls e, [e])
  have steps : ∀ a ∈ rules ++ shown, Step B M φ ps a.1 a.2 := by
    simp only [rules, shown, List.mem_append, List.mem_map]
    rintro _ (⟨c, hc, rfl⟩ | ⟨e, he, rfl⟩)
    · exact hF c hc
    · exact ports env t e (hp.mem_iff.mp he)
  have all : ((rules ++ shown).flatMap (·.1)).Perm (H env t) := by
    refine .trans ?_ hH.symm
    rw [List.flatMap_append, List.flatMap_map, List.flatMap_map, List.flatMap_id']
    exact (hp.flatMap_right calls).append_left F.flatten
  have hn : ((rules ++ shown).map fun a => a.1.map Ev.ref).Nodup := by
    have := (all.map Ev.ref).nodup_iff.mpr (h.nodup.sublist (h.calls env t))
    rw [List.map_flatMap, List.nodup_flatMap] at this
    refine List.pairwise_map.mpr (this.2.imp_of_mem fun {a b} ha _ hd he => ?_)
    obtain ⟨e, he'⟩ := List.exists_mem_of_ne_nil a.1
      (by simpa using (allowed _ (steps a ha).place).1)
    have hb : e.ref ∈ b.1.map Ev.ref := by
      rw [← show a.1.map Ev.ref = b.1.map Ev.ref from he]
      exact List.mem_map_of_mem he'
    exact hd (List.mem_map_of_mem he') hb
  obtain ⟨J, hJ, hsub, hadm⟩ := order.arrange (events := Prod.fst) (F := rules) (X := shown)
    (fun a ha => ⟨(steps a ha).place, List.pairwise_map.mp (allowed _ (steps a ha).place).2⟩) hn
    (by simpa [shown, List.pairwise_map, hat, CM.Admissible, CM.exposed] using ha)
  obtain ⟨s', hd, hi'⟩ := ht.cycle t s _ hi ((hJ.flatMap_right _).trans all) hadm
  obtain ⟨d', hd', hφ'⟩ := Does.steps (fun a ha => steps a (hJ.mem_iff.mp ha)) hφ
    (hd.fires h.internals)
  have htr : tr = J.flatMap (·.2) := by
    refine List.Sublist.eq_of_length ?_ ?_
    · simpa [shown, List.flatMap_map] using hsub.flatMap (·.2)
    · simpa [rules, shown, List.flatMap_map] using (hJ.flatMap_right (·.2)).length_eq.symm
  exact ⟨d', htr ▸ hd', s', hi', hφ'⟩

end

end AtomicActions.Lowering

end Graphiti

#print axioms Graphiti.AtomicActions.Lowering.Inside.rules
