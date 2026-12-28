/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yann Herklotz
-/

module

public import Graphiti.Projects.CFG.CFGNodeToDFGNode
public import Graphiti.Projects.CFG.Semantics.Refinement

/-!
# Correctness of the translation of nodes

Every rewrite in `TranslateNode` is sound: the dataflow graph for an instruction refines the RTL step of the
instruction.
-/

@[expose] public section

open Batteries (AssocList)

namespace Graphiti.CFG.TranslateNode

variable {ge : Genv}

/-! ### Operations with one argument -/

/--
The values that are on their way to `writes` belong to the states that wait for them.  The node of the control-flow
graph has already performed the operation on all of these states.
-/
@[simp] def op1_φ (o : Operation) (r d : Reg) :
    (List State × List State) × (Nat → List Val) × (List State × (Nat → List Val)) × List Val → List State → Prop :=
  fun ⟨⟨fL, fR⟩, rd, ⟨wS, wV⟩, oq⟩ q =>
    wV 0 ++ (oq ++ rd 0 ++ fL.map (·.regs r)).map (fun v => o.unit [v]) = (wS ++ fR).map (fun s => o.unit [s.regs r]) ∧
    q = (wS ++ fR).map fun s => s.set d (o.unit [s.regs r])

theorem op1_sound : Sound ge op1 := by
  cfg_rewrite op1 1
  generalize getOp _ = x at *
  obtain ⟨o, args, d, nx⟩ := x
  obtain ⟨r, rfl⟩ : ∃ r, args = [r] := by simpa [List.length_eq_one_iff] using hp
  have ho : o.arity = 1 := by
    simp only [ExprLow.well_formed, sem, Instruction.sem, Instruction.wellFormed] at hwf
    grind
  clear hp hwf
  cfg_eval [ho]
  have := fun s => Instruction.Emits.op (ge := ge) (o := o) (d := d) (n := nx) (s := s) (List.cons_ne_nil r [])
  simulation (op1_φ o r d)
  all_goals simulation_simp []

/-! ### Operations with two arguments -/

/-- As `op1_φ`, where the two arguments of the operation wait in separate queues of the same length. -/
@[simp] def op2_φ (o : Operation) (r₁ r₂ d : Reg) :
    (List State × List State) × (Nat → List Val) × (List State × (Nat → List Val)) × List Val × List Val →
    List State → Prop :=
  fun ⟨⟨fL, fR⟩, rd, ⟨wS, wV⟩, ⟨a, b⟩⟩ q =>
    (a ++ rd 0 ++ fL.map (·.regs r₁)).length = (b ++ rd 1 ++ fL.map (·.regs r₂)).length ∧
    wV 0 ++ List.zipWith (fun v w => o.unit [v, w]) (a ++ rd 0 ++ fL.map (·.regs r₁)) (b ++ rd 1 ++ fL.map (·.regs r₂))
      = (wS ++ fR).map (fun s => o.unit [s.regs r₁, s.regs r₂]) ∧
    q = (wS ++ fR).map fun s => s.set d (o.unit [s.regs r₁, s.regs r₂])

theorem op2_sound : Sound ge op2 := by
  cfg_rewrite op2 1
  generalize getOp _ = x at *
  obtain ⟨o, args, d, nx⟩ := x
  obtain ⟨r₁, r₂, rfl⟩ : ∃ r₁ r₂, args = [r₁, r₂] := by simpa [List.length_eq_two] using hp
  have ho : o.arity = 2 := by
    simp only [ExprLow.well_formed, sem, Instruction.sem, Instruction.wellFormed] at hwf
    grind
  clear hp hwf
  cfg_eval [ho]
  have := fun s => Instruction.Emits.op (ge := ge) (o := o) (d := d) (n := nx) (s := s) (List.cons_ne_nil r₁ [r₂])
  simulation (op2_φ o r₁ r₂ d)
  all_goals simulation_simp [List.zipWith_cons_cons, List.zipWith_nil_left]

/-! ### Conditions with one argument -/

/-- The conditions in flight belong to the states in flight, and the control-flow graph has already sorted the states. -/
@[simp] def icond1_φ (c : Condition) (r : Reg) :
    (Nat → List Val) × (List State × List Bool) × (List State × List State) × List Val → (Nat → List State) → Prop :=
  fun ⟨rd, ⟨vs, cs⟩, ⟨fL, fR⟩, cq⟩ q =>
    cs ++ (cq ++ rd 0 ++ fL.map (·.regs r)).map (fun v => c.unit [v]) = (vs ++ fR).map (fun s => c.unit [s.regs r]) ∧
    q 0 = (vs ++ fR).filter (fun s => c.unit [s.regs r]) ∧
    q 1 = (vs ++ fR).filter (fun s => !c.unit [s.regs r])

theorem icond1_sound : Sound ge icond1 := by
  cfg_rewrite icond1 1
  generalize getIcond _ = x at *
  obtain ⟨c, args, n₁, n₂⟩ := x
  obtain ⟨r, rfl⟩ : ∃ r, args = [r] := by simpa [List.length_eq_one_iff] using hp
  have hc : c.arity = 1 := by
    simp only [ExprLow.well_formed, sem, Instruction.sem, Instruction.wellFormed] at hwf
    grind
  clear hp hwf
  cfg_eval [hc]
  have := fun s => Instruction.Emits.cond (ge := ge) (c := c) (args := [r]) (n₁ := n₁) (n₂ := n₂) (s := s)
  simulation (icond1_φ c r)
  case hin => refine ⟨_, _, ⟨?_, this _⟩, ?_⟩ <;> split <;> simulation_simp []
  all_goals simulation_simp [branchPop_sorted]

/-! ### No operation -/

theorem inop_sound : Sound ge inop := by
  cfg_rewrite inop 1
  generalize getInop _ = nx at *
  clear hp hwf
  cfg_eval []
  have := fun s => (Instruction.Step.nop (ge := ge) (n := nx) (s := s)).emits
  simulation (fun q q' : List State => q = q')
  simp_all

/-! ### The pass -/

theorem translate_sound : translate.All (Sound ge) :=
  ⟨⟨⟨op1_sound, op2_sound⟩, icond1_sound⟩, inop_sound⟩

/-- The translation of the nodes of a control-flow graph produces a graph that implements the control-flow graph. -/
theorem translate_correct {g g' st st'} (hg : Meaningful ge g.graph)
    (h : (RewriteHigh.lower <$> translate).exec g st = .ok g' st') : Implements ge g'.graph g.graph :=
  exec_implements (all_low translate_sound) hg h

/-- info: 'Graphiti.CFG.TranslateNode.translate_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms translate_correct

/-- info: 'Graphiti.CFG.TranslateNode.op1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms op1_sound

/-- info: 'Graphiti.CFG.TranslateNode.op2_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms op2_sound

/-- info: 'Graphiti.CFG.TranslateNode.icond1_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms icond1_sound

/-- info: 'Graphiti.CFG.TranslateNode.inop_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inop_sound

end Graphiti.CFG.TranslateNode
