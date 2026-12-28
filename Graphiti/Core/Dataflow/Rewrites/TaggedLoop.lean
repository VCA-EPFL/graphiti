/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Core.Dataflow.Component

@[expose] public section

/-!
# The invariant of tagged loops

This file is shared by the proofs of `LoopRewrite2` and `WhileLoopRewrite`.  It only depends on the two functions of the
loop: `g` computes a value and the loop condition from the value that leaves the mux, and `h` is applied to the value on
its way back to the mux.
-/

open Batteries (AssocList)

namespace Graphiti.TaggedLoop

variable {α β : Type} (g : α → β × Bool) (h : β → α)

/-- `Loops g h i x`: starting from the input `i`, the loop reaches `x` through iterations that all continue. -/
inductive Loops (i : α) : α → Prop where
  | refl : Loops i i
  | step {x y} : Loops i x → g x = (y, true) → Loops i (h y)

/-- The loop started on `i` exits with the value `v`. -/
def Done (i : α) (v : β) : Prop := ∃ x, Loops g h i x ∧ g x = (v, false)

/--
The invariant of the rhs, given the in-flight tags `ord` with the inputs they were allocated for (oldest first), the
tagged values `mg` in front of `g`, in any order, the tag order `tgO` and the finished results `tgM` of the tagger, and
the tagged values `pl` in the pipeline between `g` and `branch`, each with the condition that `g` returned for it.
-/
structure Inv (ord mg : List (Nat × α)) (tgO : List Nat) (tgM : AssocList Nat β) (pl : List ((Nat × β) × Bool)) :
    Prop where
  order : tgO = ord.map Prod.fst
  nodup : (ord.map Prod.fst).Nodup
  merge_ok : ∀ t x, (t, x) ∈ mg → ∃ i, (t, i) ∈ ord ∧ Loops g h i x
  pipeline_ok : ∀ t y b, ((t, y), b) ∈ pl → ∃ i, (t, i) ∈ ord ∧ ∃ x, Loops g h i x ∧ g x = (y, b)
  map_ok : ∀ t v, tgM.find? t = some v → ∃ i, (t, i) ∈ ord ∧ Done g h i v
  flight_nodup : (mg.map Prod.fst ++ pl.map (·.1.1)).Nodup
  flight_fresh : ∀ t ∈ mg.map Prod.fst ++ pl.map (·.1.1), tgM.find? t = none

variable {g h}

theorem Inv.mem_order {ord mg tgO tgM pl t} (H : Inv g h ord mg tgO tgM pl)
    (ht : t ∈ mg.map Prod.fst ++ pl.map (·.1.1)) : t ∈ tgO := by
  have := H.merge_ok; have := H.pipeline_ok
  simp only [H.order, List.mem_append, List.mem_map] at ht ⊢
  grind

/-- The invariant only depends on the values in front of `g` and on the pipeline up to permutation. -/
theorem Inv.perm {ord mg mg' tgO tgM pl pl'} (H : Inv g h ord mg tgO tgM pl) (hm : mg.Perm mg') (hp : pl.Perm pl') :
    Inv g h ord mg' tgO tgM pl' := by
  have hp' := (hm.map Prod.fst).append (hp.map (·.1.1))
  have := H.merge_ok; have := H.pipeline_ok; have := H.flight_fresh
  constructor
  · apply H.order
  · apply H.nodup
  · grind [hm.mem_iff]
  · grind [hp.mem_iff]
  · apply H.map_ok
  · apply hp'.nodup_iff.mp H.flight_nodup
  · grind [hp'.mem_iff]

/-- The tagger allocates the fresh tag `t` for the input `v`. -/
theorem Inv.alloc {ord mg tgO tgM pl t v} (H : Inv g h ord mg tgO tgM pl) (ht : t ∉ tgO)
    (hm : tgM.find? t = none) :
    Inv g h (ord ++ [(t, v)]) ((t, v) :: mg) (tgO.concat t) tgM pl where
  order := by simp [H.order]
  nodup := by have := H.nodup; simp [List.nodup_append, H.order] at this ht ⊢; grind
  merge_ok := by have := H.merge_ok; simp only [List.mem_cons, List.mem_append]; grind [Loops.refl]
  pipeline_ok := by have := H.pipeline_ok; simp only [List.mem_append]; grind
  map_ok := by have := H.map_ok; simp only [List.mem_append]; grind
  flight_nodup := by
    have := H.flight_nodup; have := fun h' => ht (H.mem_order (t := t) h')
    simp_all
  flight_fresh := by have := H.flight_fresh; simp only [List.map_cons, List.cons_append, List.mem_cons]; grind

/-- The value `x` goes through `g` and enters the pipeline. -/
theorem Inv.merge_out {ord mg tgO tgM pl t x} (H : Inv g h ord ((t, x) :: mg) tgO tgM pl) :
    Inv g h ord mg tgO tgM (pl ++ [((t, (g x).1), (g x).2)]) where
  order := H.order
  nodup := H.nodup
  merge_ok := by have := H.merge_ok; grind
  pipeline_ok := by
    have := H.merge_ok t x (by simp); have := H.pipeline_ok
    simp only [List.mem_append, List.mem_singleton]; grind
  map_ok := H.map_ok
  flight_nodup := by have := H.flight_nodup; simp [List.nodup_append] at this ⊢; grind
  flight_fresh := by have := H.flight_fresh; simp at this ⊢; grind

/-- A value with the condition `true` leaves the pipeline and goes back through `h`. -/
theorem Inv.loop {ord mg tgO tgM pl t y} (H : Inv g h ord mg tgO tgM (((t, y), true) :: pl)) :
    Inv g h ord ((t, h y) :: mg) tgO tgM pl where
  order := H.order
  nodup := H.nodup
  merge_ok := by
    have := H.merge_ok; have := H.pipeline_ok t y true (by simp)
    simp only [List.mem_cons]; grind [Loops.step]
  pipeline_ok := by have := H.pipeline_ok; grind
  map_ok := H.map_ok
  flight_nodup := by have := H.flight_nodup; simp [List.nodup_append] at this ⊢; grind
  flight_fresh := by
    have := H.flight_fresh
    simp only [List.map_cons, List.cons_append, List.mem_cons, List.mem_append] at this ⊢
    grind

/-- A value with the condition `false` leaves the pipeline and is stored in the tagger. -/
theorem Inv.exit {ord mg tgO tgM pl t y} (H : Inv g h ord mg tgO tgM (((t, y), false) :: pl)) :
    Inv g h ord mg tgO (tgM.cons t y) pl where
  order := H.order
  nodup := H.nodup
  merge_ok := H.merge_ok
  pipeline_ok := by have := H.pipeline_ok; grind
  map_ok := by
    have := H.map_ok; have := H.pipeline_ok t y false (by simp)
    grind [AssocList.find?_cons_eq, AssocList.find?_cons_neq, Done]
  flight_nodup := by have := H.flight_nodup; simp [List.nodup_append] at this ⊢; grind
  flight_fresh := by
    have := H.flight_fresh; have := H.flight_nodup
    simp only [List.map_cons, List.mem_cons, List.mem_append, List.nodup_append, List.nodup_cons] at *
    grind [AssocList.find?_cons_neq]

/-- The tagger outputs the result `v` of the oldest tag `t`, which is the result of the loop on the input of `t`. -/
theorem Inv.output {ord mg tgO tgM pl t v} (H : Inv g h ord mg (t :: tgO) tgM pl) (hm : tgM.find? t = some v) :
    ∃ i ord', ord = (t, i) :: ord' ∧ Done g h i v ∧ Inv g h ord' mg tgO (tgM.eraseAll t) pl := by
  obtain ⟨⟨t', i⟩, ord', rfl, rfl, rfl⟩ : ∃ p ord', ord = p :: ord' ∧ p.1 = t ∧ ord'.map Prod.fst = tgO := by
    have := H.order; cases ord <;> simp at this; grind
  have hnd := H.nodup
  have hf := H.flight_fresh
  have hm' := H.merge_ok
  have hp := H.pipeline_ok
  have hmap := H.map_ok
  simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
  refine ⟨i, ord', rfl, ?_, rfl, hnd.2, ?_, ?_, ?_, H.flight_nodup, ?_⟩
  · grind
  · grind
  · grind
  · intro t2 v2 h2
    have := AssocList.find?_eraseAll_neg_full h2
    grind
  · grind [AssocList.find?_eraseAll_eq, AssocList.find?_eraseAll_neq]

theorem zip_concat {γ δ} {l₁ : List γ} {l₂ : List δ} {a b} (hl : l₁.length = l₂.length) :
    (l₁ ++ [a]).zip (l₂ ++ [b]) = l₁.zip l₂ ++ [(a, b)] := by
  simp [List.zip_append, hl]

/-! ### Shared left-hand side helpers -/

/-- The two possible states of `loop_init` while the lhs is idle. -/
def init_ok (s : List Bool × Bool) : Prop := s = ([], false) ∨ s = ([false], true)

theorem flush_loops_of {S : Type} {rules : List (S → S → Prop)} {lhsL : α → S}
    (hstep : ∀ x y, g x = (y, true) → existSR rules (lhsL x) (lhsL (h y)))
    {i x} (hl : Loops g h i x) : existSR rules (lhsL i) (lhsL x) := by
  induction hl with
  | refl => apply existSR.done
  | step _ hf ih => grind [existSR_transitive]

theorem flush_of {S : Type} {rules : List (S → S → Prop)}
    {lhsQ : List Bool × Bool → S} {lhsL : α → S} {lhsE : β → S}
    {init_s i v} (hi : init_ok init_s) (hd : Done g h i v)
    (hstart : init_ok init_s → existSR rules (lhsQ init_s) (lhsL i))
    (hstep : ∀ x y, g x = (y, true) → existSR rules (lhsL x) (lhsL (h y)))
    (hexit : ∀ x, g x = (v, false) → existSR rules (lhsL x) (lhsE v)) :
    existSR rules (lhsQ init_s) (lhsE v) := by
  obtain ⟨x, hl, hf⟩ := hd
  have := flush_loops_of hstep hl
  have := hexit x hf
  grind [existSR_transitive]

theorem types_eq {n : Nat} (types : Vector Nat n) : (types.map ("", ·)).map (·.2) = types := by
  simp [Vector.map_map, Function.comp_def]

end Graphiti.TaggedLoop
