/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Quick
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Same

/-!
# The lines of the 200 MHz processor

`Quick.lines` keeps some lines of `Dual` and `Fast`, and has new ones.  `new` and `kept` find them.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Exp (mux mux4 mux8 rep lit)

variable {σ σ' : Nat → Bool}

set_option maxRecDepth 100000

/-- The nets of `Fast` that have another equation here, or none. -/
def replaced : List Nat := gone ++ fresh.map Line.key ++ [got, got + 1, 4800 + 108] ++ [netOf' put0, netOf' putA, netOf' putB] ++
  [opA0, opB0, opC0, opA1, opB1].flatMap (fun n => (List.range 6).flatMap fun k => (List.range 4).map (netOf' (Fast.high (n + 3720)) + 4 * k + ·))

/-- A set of numbers, as one number: this is fast to compute. -/
def mask (l : List Nat) : Nat := l.foldl (fun m k => m ||| 2 ^ k) 0

theorem mask_bit {l : List Nat} {k : Nat} : (mask l).testBit k = decide (k ∈ l) := by
  have : ∀ m : Nat, (l.foldl (fun m k => m ||| 2 ^ k) m).testBit k = (m.testBit k || decide (k ∈ l)) := by
    induction l with
    | nil => simp
    | cons a l ih => intro m; simp [ih, Nat.testBit_or, Nat.testBit_two_pow]; grind
  simp [mask, this]

theorem mask_mem {l : List Nat} {k : Nat} (h : k ∈ l) : (mask l).testBit k = true := by simp [mask_bit, h]

/-- The nets with another equation than in `Dual`. -/
def others' : Nat := mask (replaced ++ Fast.changed)

/-- The new lines. -/
theorem new (h : ∀ l ∈ lines, l.At σ σ') : ∀ l ∈ fresh, l.At σ σ' := by
  have e : fresh = values ++ fresh.drop values.length := by simp [fresh, List.append_assoc]
  rw [e]
  simp only [lines, before, behind, List.forall_mem_append] at h ⊢
  exact ⟨h.1.1, h.2.2⟩

theorem in_old {g : List Line} {l : Line} (h : l ∈ Fast.old g) : l ∈ g := List.mem_of_mem_filter h

/-- The lines of a group `g` of `Dual` that stay: all but those of the nets `ns`. -/
theorem kept (h : ∀ l ∈ lines, l.At σ σ') {g : List Line} (ns : List Nat) (hg : ∀ l ∈ Fast.old g, l ∈ Fast.lines)
    (k : g.all (fun l => ns.contains l.key || !others'.testBit l.key && !isTable l) = true) :
    ∀ l ∈ Line.without ns g, l.At σ σ' := by
  intro l hl
  simp only [Line.without, List.mem_filter, List.all_eq_true] at hl k
  have := k l hl.1
  have := @mask_mem (replaced ++ Fast.changed) l.key
  have m := hg l (by simp only [Fast.old, Line.without, List.mem_filter]; grind [others'])
  have s : l ∈ Line.without replaced (Fast.lines.filter fun l => !isTable l) := by
    simp only [Line.without, List.mem_filter]
    grind [others']
  refine h l ?_
  simp only [lines, before, List.mem_append]
  exact .inl (.inr s)

/-- The groups of `fresh`. -/
theorem parts (h : ∀ l ∈ lines, l.At σ σ') : (∀ l ∈ values, l.At σ σ') ∧ (∀ l ∈ told, l.At σ σ') ∧ (∀ l ∈ others, l.At σ σ') ∧
    (∀ l ∈ arrive', l.At σ σ') ∧ (∀ l ∈ places', l.At σ σ') ∧ (∀ l ∈ predecoded, l.At σ σ') ∧ (∀ l ∈ operands, l.At σ σ') ∧
    (∀ l ∈ copies, l.At σ σ') ∧ (∀ l ∈ regFile, l.At σ σ') ∧ (∀ l ∈ loads', l.At σ σ') ∧ (∀ l ∈ control, l.At σ σ') ∧
    (∀ l ∈ after, l.At σ σ') ∧ ∀ l ∈ loop, l.At σ σ' := by
  have n := new h
  simp only [fresh, List.forall_mem_append] at n
  grind

open Lean.Parser.Tactic in
/-- What the lines of the group `g` of `Dual` say, but those of the nets `ns`; `ls` are the definitions in it. -/
macro "keep" h:ident " : " g:ident " [" ls:simpLemma,* "]" " without " ns:term " from " a:term : tactic => `(tactic| (
  have $h := kept $a (g := $g) $ns (by simp only [Fast.lines, List.mem_append]; grind [in_old]) (by decide +kernel)
  sift [$ls,*] at $h:ident
  read [Exp.eval_part, Exp.eval_cat, Exp.eval_num, Exp.eval_mux] at $h:ident))

end Graphiti.AtomicActions.Rv32.Dual.Quick
