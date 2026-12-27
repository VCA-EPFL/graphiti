/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Chip
import Graphiti.Projects.Ecp5.Kernel

/-!
# The connections of a chip as a table

`gather` goes through tiles and writes all their connections and constants into a table.  `gather_right`: the table is then right for each run of the
circuit that `Device.read` gives.  The chip can be split: each part starts with the table of the one before.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- What a circuit says about its wires, for `Table.add`. -/
def Circuit.entries (c : Circuit) : List (Wire × Nat) :=
  c.arcs.map (fun a => (a.1, a.2 + 3)) ++ c.constants.map fun a => (a.1, match a.2 with | true => 2 | false => 1)

def gather (dev : Device) (l : List Block) (T : Table) (k : Table → Bool) : Bool :=
  match l with
  | [] => k T
  | b :: l => match b.read dev with
    | none => false
    | some d => T.add 200 d.entries fun T => gather dev l T k

/-- The connections and constants of `c` hold. -/
def Circuit.Wired (c : Circuit) (env : NetEnv) : Prop := (∀ a ∈ c.arcs, cellValid env (arc a.1 a.2)) ∧ ∀ a ∈ c.constants, cellValid env (tie a.1 a.2)

variable {dev : Device} {env : NetEnv} {T : Table}

theorem entries_right {c : Circuit} (h : c.Wired env) : ∀ a ∈ c.entries, ∀ t, evalBit env t (Table.meaning a.1 a.2) = env t a.1 := by
  simp only [Circuit.entries, List.forall_mem_append, List.forall_mem_map]
  refine ⟨fun a ha t => (arc_valid.mp (h.1 a ha) t).symm, fun a ha t => ?_⟩
  rw [tie_valid.mp (h.2 a ha) t]
  cases a.2 <;> rfl

/-- **The table stays right**, and all tiles can be read. -/
theorem gather_right {l : List Block} {k : Table → Bool} (g : gather dev l T k = true) (h : T.Right env)
    (w : ∀ b ∈ l, ∀ d, b.read dev = some d → d.Wired env) : ∃ T' : Table, T'.Right env ∧ k T' = true := by
  induction l generalizing T with
  | nil => exact ⟨T, h, g⟩
  | cons b l ih =>
    unfold gather at g
    split at g
    · simp at g
    · next d e =>
      obtain ⟨T', h', r⟩ := T.right_add (fuel := 200) h (entries_right (w b (by simp) d e)) fun T => gather dev l T k
      exact ih (r ▸ g) h' fun b hb => w b (by simp [hb])

theorem gather_reads {l : List Block} {k : Table → Bool} (g : gather dev l T k = true) : ∀ b ∈ l, (b.read dev).isSome := by
  induction l generalizing T with
  | nil => simp
  | cons b l ih =>
    unfold gather at g
    split at g
    · simp at g
    · next d e =>
      obtain ⟨T', r⟩ := T.add_eq 200 d.entries fun T => gather dev l T k
      simpa [e] using ih (r ▸ g)

/-! ## The parts of a circuit that was read -/

/-- All of `c` is in `d`, except for block memories. -/
structure Circuit.Within (c d : Circuit) : Prop where
  arcs : ∀ a ∈ c.arcs, a ∈ d.arcs
  constants : ∀ a ∈ c.constants, a ∈ d.constants
  logic : ∀ a ∈ c.logic, a ∈ d.logic
  inits : ∀ a ∈ c.inits, a ∈ d.inits

theorem Circuit.Within.wired {c d : Circuit} {contents : Contents} (h : c.Within d) (r : d.Runs contents env) : c.Wired env := by
  simp only [Circuit.Runs, Circuit.cells, List.forall_mem_append, List.forall_mem_map] at r
  exact ⟨fun a ha => r.2.1.1 a (h.arcs a ha), fun a ha => r.2.1.2 a (h.constants a ha)⟩

/-- The constants of some tiles, in the order of `Device.add`. -/
def tiesOf (dev : Device) (l : List Block) (z : List (Wire × Bool)) : List (Wire × Bool) :=
  match l with
  | [] => z
  | b :: l => tiesOf dev l (((b.read dev).elim [] (·.ties)) ++ z)

theorem add_within {l : List Block} {c c' : Circuit} (h : dev.add c l = some c') :
    c.Within c' ∧ (∀ b ∈ l, ∃ d, b.read dev = some d ∧ d.Within c') ∧ c'.ties = tiesOf dev l c.ties := by
  induction l generalizing c with
  | nil => simp only [Device.add, Option.some.injEq] at h; subst h; exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, rfl⟩
  | cons b l ih =>
    simp only [Device.add, Option.bind_eq_some_iff] at h
    obtain ⟨d, e, h⟩ := h
    obtain ⟨⟨a, k, g, i⟩, m, z⟩ := ih h
    simp only [Circuit.append, Circuit.constants, List.map_append, List.mem_append] at a k g i
    refine ⟨⟨?_, ?_, ?_, ?_⟩, List.forall_mem_cons.mpr ⟨⟨d, e, ?_, ?_, ?_, ?_⟩, m⟩, ?_⟩ <;>
      first | grind [Circuit.constants] | simpa [tiesOf, e, Circuit.append] using z

theorem memories_within {l : List Block} {c c' : Circuit} (h : c.withMemories l = some c') :
    c.Within c' ∧ (∀ x ∈ c.memories, x ∈ c'.memories) ∧ ∀ b ∈ l, ∃ m, b.memory (find c.ties) = some m ∧ ∀ x ∈ m, x ∈ c'.memories := by
  induction l generalizing c with
  | nil => simp only [Circuit.withMemories, Option.some.injEq] at h; subst h; exact ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp⟩
  | cons b l ih =>
    simp only [Circuit.withMemories, Option.bind_eq_some_iff] at h
    obtain ⟨m, e, h⟩ := h
    obtain ⟨⟨a, k, g, i⟩, n, r⟩ := ih h
    simp only [List.mem_append] at n
    exact ⟨⟨a, k, g, i⟩, fun x hx => n x (.inr hx), List.forall_mem_cons.mpr ⟨⟨m, e, fun x hx => n x (.inl hx)⟩, r⟩⟩

/-- A logic tile has no other constants than resets. -/
theorem logic_ties {b : Block} {d : Circuit} (k : b.kind = n!"PLC2") (h : b.read dev = some d) : d.ties = [] := by
  simp only [Block.read, k, ite_true, Option.map_eq_some_iff] at h
  obtain ⟨t, -, rfl⟩ := h
  rfl

theorem tiesOf_logic {l : List Block} (k : ∀ b ∈ l, b.kind = n!"PLC2") (z : List (Wire × Bool)) : tiesOf dev l z = z := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    simp only [tiesOf]
    cases e : b.read dev with
    | none => simpa using ih fun b hb => k b (by simp [hb])
    | some d => simpa [logic_ties (k b (by simp)) e] using ih fun b hb => k b (by simp [hb])

theorem tiesOf_append {l m : List Block} (z : List (Wire × Bool)) : tiesOf dev (l ++ m) z = tiesOf dev m (tiesOf dev l z) := by
  induction l generalizing z with
  | nil => rfl
  | cons b l ih => simp [tiesOf, ih]

/-- **What a circuit has that was read.** -/
theorem read_within {l : Layout} {c : Circuit} (h : dev.read l = some c) (k : ∀ b ∈ l.logic.toList, b.kind = n!"PLC2") :
    ({ arcs := dev.buffers } : Circuit).Within c ∧ (∀ b ∈ l.others ++ l.logic.toList, ∃ d, b.read dev = some d ∧ d.Within c) ∧
      ∀ b ∈ l.memories, ∃ m, b.memory (find (tiesOf dev l.others [])) = some m ∧ ∀ x ∈ m, x ∈ c.memories := by
  simp only [Device.read, Option.bind_eq_some_iff] at h
  obtain ⟨c₁, h₁, h₂⟩ := h
  obtain ⟨⟨a, k', g, i⟩, m, z⟩ := add_within h₁
  obtain ⟨⟨a', k'', g', i'⟩, -, r⟩ := memories_within h₂
  rw [z, tiesOf_append, tiesOf_logic k] at r
  refine ⟨⟨fun x hx => a' x (a x hx), fun x hx => k'' x (k' x hx), fun x hx => g' x (g x hx), fun x hx => i' x (i x hx)⟩, fun b hb => ?_, r⟩
  obtain ⟨d, e, w⟩ := m b hb
  exact ⟨d, e, fun x hx => a' x (w.arcs x hx), fun x hx => k'' x (w.constants x hx), fun x hx => g' x (w.logic x hx), fun x hx => i' x (w.inits x hx)⟩

theorem add_from {l : List Block} {c c' : Circuit} (h : dev.add c l = some c') :
    c'.memories = c.memories ∧ ∀ x ∈ c'.logic, x ∈ c.logic ∨ ∃ b ∈ l, ∃ d, b.read dev = some d ∧ x ∈ d.logic := by
  induction l generalizing c with
  | nil => simp only [Device.add, Option.some.injEq] at h; subst h; exact ⟨rfl, fun x hx => .inl hx⟩
  | cons b l ih =>
    simp only [Device.add, Option.bind_eq_some_iff] at h
    obtain ⟨d, e, h⟩ := h
    obtain ⟨m, f⟩ := ih h
    have none : d.memories = [] := by
      revert e
      unfold Block.read
      repeat' split
      all_goals simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def, reduceCtorEq, false_implies]
      all_goals grind
    refine ⟨by simp [m, Circuit.append, none], fun x hx => ?_⟩
    have := f x hx
    simp only [Circuit.append, List.mem_append, List.mem_cons] at this ⊢
    grind

theorem memories_from {l : List Block} {c c' : Circuit} (h : c.withMemories l = some c') :
    c'.logic = c.logic ∧ ∀ x ∈ c'.memories, x ∈ c.memories ∨ ∃ b ∈ l, ∃ m, b.memory (find c.ties) = some m ∧ x ∈ m := by
  induction l generalizing c with
  | nil => simp only [Circuit.withMemories, Option.some.injEq] at h; subst h; exact ⟨rfl, fun x hx => .inl hx⟩
  | cons b l ih =>
    simp only [Circuit.withMemories, Option.bind_eq_some_iff] at h
    obtain ⟨m, e, h⟩ := h
    obtain ⟨g, f⟩ := ih h
    refine ⟨g, fun x hx => ?_⟩
    have := f x hx
    simp only [List.mem_append, List.mem_cons] at this ⊢
    grind

/-- **Where the parts of a circuit come from.** -/
theorem read_from {l : Layout} {c : Circuit} (h : dev.read l = some c) (k : ∀ b ∈ l.logic.toList, b.kind = n!"PLC2") :
    (∀ x ∈ c.logic, ∃ b ∈ l.others ++ l.logic.toList, ∃ d, b.read dev = some d ∧ x ∈ d.logic) ∧
      ∀ x ∈ c.memories, ∃ b ∈ l.memories, ∃ m, b.memory (find (tiesOf dev l.others [])) = some m ∧ x ∈ m := by
  simp only [Device.read, Option.bind_eq_some_iff] at h
  obtain ⟨c₁, h₁, h₂⟩ := h
  obtain ⟨m, f⟩ := add_from h₁
  obtain ⟨g, r⟩ := memories_from h₂
  rw [(add_within h₁).2.2, tiesOf_append, tiesOf_logic k, m] at r
  exact ⟨fun x hx => by simpa using f x (g ▸ hx), fun x hx => by simpa using r x hx⟩

/-- **A text means a circuit** if each of its tiles can be read. -/
theorem read_some {l : Layout} (h : ∀ b ∈ l.others ++ l.logic.toList, (b.read dev).isSome) (m : ∀ b ∈ l.memories, (find memoryKinds b.kind).isSome) :
    (dev.read l).isSome := by
  have a : ∀ (l : List Block) (c : Circuit), (∀ b ∈ l, (b.read dev).isSome) → (dev.add c l).isSome := fun l => by
    induction l with
    | nil => simp [Device.add]
    | cons b l ih =>
      intro c h
      obtain ⟨d, e⟩ := Option.isSome_iff_exists.mp (h b (by simp))
      simpa [Device.add, e] using ih _ fun b hb => h b (by simp [hb])
  have w : ∀ (l : List Block) (c : Circuit), (∀ b ∈ l, (find memoryKinds b.kind).isSome) → (c.withMemories l).isSome := fun l => by
    induction l with
    | nil => simp [Circuit.withMemories]
    | cons b l ih =>
      intro c h
      obtain ⟨d, e⟩ := Option.isSome_iff_exists.mp (h b (by simp))
      simpa [Circuit.withMemories, Block.memory, e] using ih _ fun b hb => h b (by simp [hb])
  obtain ⟨c, e⟩ := Option.isSome_iff_exists.mp (a _ { arcs := dev.buffers } h)
  simpa [Device.read, e] using w _ c m

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.gather_right
#print axioms Graphiti.Ecp5.read_within
#print axioms Graphiti.Ecp5.read_from
#print axioms Graphiti.Ecp5.read_some
