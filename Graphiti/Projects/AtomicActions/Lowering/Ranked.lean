/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.OnePass
import Mathlib.Data.List.Dedup

/-!
# Cells in any order have executions

`onePass` asks for the cells in dependency order, and goes through all of them at once.  Here each net has a number instead, its rank, and what a gate drives
has a higher rank than what it reads (`Ranked`).  This can be checked for each cell alone, so for the cells of a chip in parts.  A cell can be there twice.
-/

namespace Graphiti.AtomicActions.Lowering

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- What a cell drives within a cycle, without the values. -/
def shapes (c : CellSpec) : List Shape := (now (fun _ _ _ => 0) c).map Driver.shape

/-- All that a cell drives. -/
def outs (c : Cell) : List Bit := (shapes c.spec).flatMap (·.out) ++ ((reg? c.spec).map (·.out)).getD []

/-- A gate with one output, that has a higher rank than its inputs, or a register. -/
structure Ranked (rank : Nat → Nat) (c : Cell) : Prop where
  supported : supported c.spec = true
  one : (shapes c.spec).length ≤ 1
  gate : ∀ d ∈ shapes c.spec, d.w = 1 ∧ ∃ y, d.out = [.net y] ∧ ∀ b ∈ d.reads, ∀ n, netOf b = some n → rank n < rank y
  reg : ∀ r, reg? c.spec = some r → r.out.length = r.w ∧ r.out.Nodup ∧ ∀ b ∈ r.out, ∃ n, b = .net n

/-- The rank of the output. -/
def rankOf (rank : Nat → Nat) (c : Cell) : Nat :=
  match shapes c.spec with
  | ⟨_, .net y :: _, _⟩ :: _ => rank y
  | _ => 0

theorem reg_shapes {c : CellSpec} {r : Driver} (h : reg? c = some r) : shapes c = [] := by
  cases c <;> simp_all [reg?, shapes, now, gate?]

theorem apart {o r : List Bit} (nets : ∀ b ∈ r, ∃ n, b = .net n) (h : ∀ b ∈ o, b ∉ r) : bitsDisjoint o r = true := by
  rw [disjoint_iff]
  intro b hb n e hn
  obtain ⟨k, rfl⟩ := nets b hb
  simp only [netOf, Option.some.injEq] at e
  grind

theorem Ranked.output {rank : Nat → Nat} {c : Cell} (h : Ranked rank c) {d : Shape} (hd : d ∈ shapes c.spec) :
    ∃ y, d.out = [.net y] ∧ rankOf rank c = rank y ∧ d.w = 1 ∧ ∀ b ∈ d.reads, ∀ n, netOf b = some n → rank n < rank y := by
  obtain ⟨w, y, o, r⟩ := h.gate d hd
  refine ⟨y, o, ?_, w, r⟩
  obtain ⟨x, e⟩ : ∃ x, shapes c.spec = [x] := List.length_eq_one_iff.mp (by have := h.one; have := List.length_pos_of_mem hd; omega)
  obtain ⟨w', o', r'⟩ := d
  simp only [e, List.mem_singleton] at hd
  subst hd o
  simp [rankOf, e]

variable {cells : List Cell} {rank : Nat → Nat} {ports : List (String × List Bit)} {inits : List (Nat × Bool)}

/-- **There are executions**, for all that is around the cells: `e` is its state, `out e` are the inputs that it gives in a cycle. -/
theorem ranked_reactive (ranked : ∀ c ∈ cells, Ranked rank c) (single : ∀ c ∈ cells, ∀ d ∈ cells, ∀ b, b ∈ outs c → b ∈ outs d → c = d)
    (free : (ports.flatMap Prod.snd).Nodup) (nets : ∀ b ∈ ports.flatMap Prod.snd, (∃ n, b = .net n) ∧ ∀ c ∈ cells, b ∉ outs c)
    (first : ∀ i ∈ inits, ∀ c ∈ cells, ∀ d ∈ shapes c.spec, .net i.1 ∉ d.out) (inputs : ∀ i ∈ inits, .net i.1 ∉ ports.flatMap Prod.snd)
    (same : ∀ i ∈ inits, ∀ j ∈ inits, i.1 = j.1 → i = j) {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E) :
    ∃ (env : NetEnv) (e : Nat → E), (∀ i ∈ inits, env 0 i.1 = i.2) ∧ (∀ c ∈ cells, cellValid env c) ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ p ∈ ports, ∀ t, evalBitsW env t p.2.length p.2 = out (e t) p.1 p.2.length := by
  classical
  let sorted := cells.dedup.mergeSort fun a b => decide (rankOf rank a ≤ rankOf rank b)
  have mem : ∀ {c}, c ∈ sorted ↔ c ∈ cells := by simp [sorted]
  have order : sorted.Pairwise fun a b => rankOf rank a ≤ rankOf rank b := by
    have := List.pairwise_mergeSort (le := fun a b => decide (rankOf rank a ≤ rankOf rank b)) (by simp; omega) (by simp; omega) cells.dedup
    simpa using this
  have nodup : sorted.Nodup := (List.mergeSort_perm _ _).nodup_iff.mpr (List.nodup_dedup _)
  let m : YosysModule := { name := "", ports := ports.map fun p => ⟨p.1, .input, p.2⟩, cells := sorted, inits := inits.dedup }
  have now : (nowAt m (fun _ _ _ => 0) (fun _ _ _ => 0) 0).map Driver.shape = (ports.map fun p => ⟨p.2.length, p.2, []⟩) ++ sorted.flatMap fun c => shapes c.spec := by
    simp [nowAt, m, YosysModule.inputPorts, List.filter_map, Function.comp_def, inputDriver, Driver.shape, List.map_flatMap, shapes]
  have owned : ∀ {c d b}, d ∈ shapes c.spec → b ∈ d.out → b ∈ outs c := fun hd hb => List.mem_append_left _ (List.mem_flatMap.mpr ⟨_, hd, hb⟩)
  have owned' : ∀ {c r b}, reg? c.spec = some r → b ∈ r.out → b ∈ outs c := fun hd hb => List.mem_append_right _ (by simpa [hd] using hb)
  have wf : m.wellFormed = true := by
    simp only [YosysModule.wellFormed, now, Bool.and_eq_true, List.all_eq_true, pairwiseB_iff, List.pairwise_append, List.pairwise_map, List.forall_mem_append,
      List.forall_mem_map, List.forall_mem_flatMap]
    refine ⟨⟨⟨⟨⟨⟨fun c hc => (ranked c (mem.mp hc)).supported, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · intro p hp
      have net := fun b hb => (nets b (List.mem_flatMap.mpr ⟨p, hp, hb⟩)).1
      simp [Shape.ok, distinct_of rfl ((List.nodup_flatMap.mp free).1 p hp) net, bitsDisjoint]
    · intro c hc d hd
      obtain ⟨y, o, -, w, r⟩ := (ranked c (mem.mp hc)).output hd
      simp only [Shape.ok, Bool.and_eq_true, disjoint_iff, o]
      exact ⟨distinct_of (by simp [w]) (by simp) (by simp), fun b hb n e => by have := r b hb n e; grind⟩
    · refine (List.nodup_flatMap.mp free).2.imp_of_mem fun {p q} hp _ h => apart ?_ fun b hb => ?_
      · simpa using fun b hb => (nets b (List.mem_flatMap.mpr ⟨p, hp, hb⟩)).1
      · simpa using fun hp => h hp hb
    · refine List.pairwise_flatMap.mpr ⟨fun c hc => ?_, ?_⟩
      · have := (ranked c (mem.mp hc)).one
        match h : shapes c.spec with
        | [] | [_] => simp
        | _ :: _ :: _ => simp [h] at this
      · refine (nodup.and order).imp_of_mem fun {c d} hc hd ⟨ne, le⟩ x hx y hy => ?_
        obtain ⟨n, o, e, -, r⟩ := (ranked c (mem.mp hc)).output hx
        obtain ⟨n', o', e', -⟩ := (ranked d (mem.mp hd)).output hy
        have : n ≠ n' := fun h => ne (single c (mem.mp hc) d (mem.mp hd) (.net n) (owned hx (by simp [o])) (owned hy (by simp [o', h])))
        simp only [Shape.before, disjoint_iff, o, o', List.mem_append, List.mem_singleton]
        rintro b (rfl | hb) k hk
        · simp_all [netOf]
        · have := r b hb k hk
          grind
    · intro p hp c hc d hd
      simp only [Shape.before, List.append_nil]
      exact apart (fun b hb => (nets b (List.mem_flatMap.mpr ⟨p, hp, hb⟩)).1) fun b hb h =>
        (nets b (List.mem_flatMap.mpr ⟨p, hp, h⟩)).2 c (mem.mp hc) (owned hd hb)
    · intro r hr
      obtain ⟨c, hc, e⟩ := List.mem_filterMap.mp hr
      obtain ⟨l, n, g⟩ := (ranked c (mem.mp hc)).reg r e
      refine ⟨distinct_of l n g, fun p hp => apart g fun b hb h => (nets b (List.mem_flatMap.mpr ⟨p, hp, hb⟩)).2 c (mem.mp hc) (owned' e h), fun d hd x hx =>
        apart g fun b hb h => ?_⟩
      have := single c (mem.mp hc) d (mem.mp hd) b (owned' e h) (owned hx hb)
      simp [← this, reg_shapes e] at hx
    · refine List.pairwise_filterMap.mpr (nodup.imp_of_mem fun {c d} hc hd ne r hr r' hr' => ?_)
      exact apart ((ranked c (mem.mp hc)).reg r hr).2.2 fun b hb h => ne (single c (mem.mp hc) d (mem.mp hd) b (owned' hr h) (owned' hr' hb))
    · intro i hi
      have hi : i ∈ inits := by simpa [m] using hi
      refine ⟨fun p hp => apart (by simp) fun b hb h => ?_, fun c hc d hd => apart (by simp) fun b hb h => ?_⟩ <;> simp only [List.mem_singleton] at h <;> subst h
      · exact inputs i hi (List.mem_flatMap.mpr ⟨p, hp, hb⟩)
      · exact first i hi c (mem.mp hc) d hd hb
    · exact (List.nodup_dedup inits).imp_of_mem fun {i j} hi hj ne => by
        have := same i (List.mem_dedup.mp hi) j (List.mem_dedup.mp hj)
        grind
  obtain ⟨env, e, v, z, s, i⟩ := reactive_of_wellFormed wf e₀ out next
  refine ⟨env, e, fun x hx => v.1 x (by simpa [m] using hx), fun c hc => v.2 c (mem.mpr hc), z, s, fun p hp t => ?_⟩
  exact i ⟨p.1, .input, p.2⟩ (by simp [m, YosysModule.inputPorts, List.filter_map, Function.comp_def]; exact hp) t

end Graphiti.AtomicActions.Lowering

#print axioms Graphiti.AtomicActions.Lowering.ranked_reactive
