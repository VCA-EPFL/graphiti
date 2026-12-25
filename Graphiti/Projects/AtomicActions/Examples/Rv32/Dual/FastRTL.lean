/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.FastShape
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.RTL
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Same

/-!
# Two instructions per cycle, with a faster clock: the result

`fast_correct`: the netlist of `Fast.lean` follows the generalized RV32I specification.  Its equations imply those of
`Netlist.lean`, so the proof about them is used again.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV

variable {env : NetEnv}

set_option maxRecDepth 100000 in
/-- The memories of the new netlist, for the old equations. -/
theorem fast_memories (hv : fast.valid env) : ∃ A B G, Memories env A B G := by
  have h := lines_hold (show (netlist _ _ Fast.lines 10000).valid env from hv)
  have w : ∀ l ∈ Fast.writing, l.Holds env := fun l hl => h l (by simp only [Fast.lines, List.mem_append, hl, true_or, or_true])
  have g : ∀ l ∈ groups, l.Holds env := fun l hl => h l (by simp only [Fast.lines, List.mem_append, hl, true_or, or_true])
  simp only [Fast.writing, List.forall_mem_append, List.forall_mem_cons] at w
  simp only [groups, List.forall_mem_cons] at g
  obtain ⟨⟨-, ⟨A, a₀, aw, ar⟩, ⟨B, b₀, bw, br⟩, ac, bc, -⟩, -⟩ := w
  obtain ⟨⟨G, -, gw, gr⟩, -⟩ := g
  simp only [List.forall_mem_cons] at ar br gr
  obtain ⟨a₁, a₂, a₄, a₅, a₆, -⟩ := ar
  obtain ⟨b₁, b₂, b₄, b₅, b₆, -⟩ := br
  refine ⟨A, B, G, a₀ rfl, b₀ rfl, fun t => ⟨Fast.implies_old fun l hl => (h l hl).at t, ?_, ⟨?_, bw t, a₆ t, b₆ t⟩, gw t, gr.1 t⟩⟩
  · simp only [BankReads, List.forall_mem_cons]
    exact ⟨⟨a₁ t, b₁ t⟩, ⟨a₂ t, b₂ t⟩, ⟨(ac t).trans (a₂ t), (bc t).trans (b₂ t)⟩, ⟨a₄ t, b₄ t⟩, ⟨a₅ t, b₅ t⟩, by simp⟩
  · rw [aw t]
    simp

theorem fast_inits : ∀ p ∈ rtl.inits, p ∈ fast.inits := by decide +kernel

theorem fast_sound : Sound spec (.line order) fast pins := sound_of rfl fast_inits fast_clocked fast_wf fun _ => fast_memories

/-- **The netlist with the faster clock implements RV32I**: it follows the generalized specification. -/
theorem fast_correct : circuit fast pins ⊑_sync downliftRV spec := fast_sound.refines_downlift pins_fit

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.fast_sound
#print axioms Graphiti.AtomicActions.Rv32.Dual.fast_correct
