/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickCorrect

/-!
# The 200 MHz processor: the memories in the netlist, and the registers at the start

The kernel computes the first values of the registers (`firsts_start`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json

variable {env : NetEnv}

set_option maxRecDepth 100000

/-! ## The first cycle -/

/-- The registers that start with 0: the first net and the width. -/
def firsts : List (Nat × Nat) := [goal, asked, asks, takesM, readyR, stop, holds, device, gotM, wasReg, wasBad, run0, run1, runW0, runW1, memory, doneW0, doneW1, here, lp,
  we (Bk 0), we (Bk 1), Quick.take opA0, Quick.take opB0, Quick.take opC0, Quick.take opA1, Quick.take opB1].map (fun e => (netOf' e, 1)) ++
  [(netOf' full, 4), (netOf' pc, 30)]

/-- **The netlist `m` has the lines of the proof**, and what starts with 0. -/
structure Has (m : YosysModule) : Prop where
  ports : m.ports = rtl.ports
  starts : ∀ p ∈ firsts, bitsInitEq m.inits (bus p.2 p.1) (0#p.2) = true
  holds : ∀ env, m.valid env → ∀ l ∈ lines, l.Holds env

/-- Any tables may guess. -/
theorem Has.tables {name : String} {tables : List Line} {n : Nat}
    (s : ∀ p ∈ firsts, bitsInitEq ((before ++ tables ++ behind).flatMap Line.inits) (bus p.2 p.1) (0#p.2) = true) :
    Has { netlist name [] (before ++ tables ++ behind) n with ports := rtl.ports } where
  ports := rfl
  starts := s
  holds env h l hl := lines_hold (show (netlist name [] (before ++ tables ++ behind) n).valid env from h) l (by
    simp only [lines, List.mem_append] at hl ⊢
    grind)

theorem quick_has : Has Dual.quick := .tables (by decide +kernel)

variable {m : YosysModule} (q : Has m)
include q

theorem zero' (hv : m.valid env) {n w : Nat} (h : (n, w) ∈ firsts) : (Exp.net n w).eval (env 0) = 0#w := by
  rw [Exp.eval, ← evalBitsW_eq_eval]
  exact evalBitsW_zero_of_inits _ _ hv (q.starts _ h)

theorem off' (hv : m.valid env) {n : Nat} (h : (n, 1) ∈ firsts) : (Exp.net n 1).on (env 0) = false := by
  rw [Exp.on, zero' q hv h]
  rfl

/-! ## The memories in the netlist -/

/-- The values in the two banks of registers, and in the table of the groups. -/
structure Blocks' (env : NetEnv) (H L : Nat → Half) (G : Nat → Groups) : Prop where
  startH : H 0 = fun _ _ => 0#16
  startL : L 0 = fun _ _ => 0#16
  lines : ∀ t, ∀ l ∈ lines, l.At (env t) (env (t + 1))
  high : ∀ t, HighStep (env t) (H t) (H (t + 1))
  low : ∀ t, LowStep (env t) (L t) (L (t + 1))
  reads : ∀ t, BankReads' (env t) (H t) (L t)
  group : ∀ t, group.eval (env t) = G t ((unitOf .gid).eval (env t))
  noted : ∀ t, G (t + 1) = noted (env t) (G t)

omit q in
theorem groups_in : ∀ l ∈ groups, l ∈ lines := by
  intro l hl
  have k : groups.all (fun l => !(replaced.contains l.key) && !isTable l) = true := by decide +kernel
  simp only [List.all_eq_true] at k
  have := k l hl
  simp only [lines, before, List.mem_append]
  refine .inl (.inr ?_)
  show l ∈ Line.without replaced (Fast.lines.filter fun l => !isTable l)
  simp only [Line.without, List.mem_filter, Fast.lines, List.mem_append]
  grind

theorem blocks_of (hv : m.valid env) : ∃ H L G, Blocks' env H L G := by
  have h := q.holds env hv
  have b : ∀ l ∈ banks, l.Holds env := fun l hl => h l (by simp only [lines, behind, List.mem_append, hl, true_or, or_true])
  have g : ∀ l ∈ groups, l.Holds env := fun l hl => h l (groups_in l hl)
  simp only [banks, List.forall_mem_cons] at b
  simp only [groups, List.forall_mem_cons] at g
  obtain ⟨⟨A, a₀, aw, ar⟩, ⟨B, b₀, bw, br⟩, ⟨C, c₀, cw, cr⟩, ⟨D, d₀, dw, dr⟩, -⟩ := b
  obtain ⟨⟨G, -, gw, gr⟩, -⟩ := g
  simp only [List.forall_mem_cons] at ar br cr dr gr
  have at' : ∀ t, ∀ l ∈ lines, l.At (env t) (env (t + 1)) := fun t l hl => (h l hl).at t
  refine ⟨fun t b => if b then B t else A t, fun t b => if b then D t else C t, G, ?_, ?_, at', fun t b a => ?_, fun t b a => ?_, fun t => ?_, gr.1, fun t => ?_⟩
  · funext b; cases b <;> simp [a₀ rfl, b₀ rfl]
  · funext b; cases b <;> simp [c₀ rfl, d₀ rfl]
  · cases b
    · exact congrFun (aw t) a
    · exact congrFun (bw t) a
  · cases b
    · exact congrFun (cw t) a
    · exact congrFun (dw t) a
  · simp only [BankReads', List.forall_mem_cons, Bool.false_eq_true, ite_true, ite_false]
    have low : ∀ w : BitVec 20, (w.extractLsb' 0 10).extractLsb' 1 4 = w.extractLsb' 1 4 ∧ (w.extractLsb' 0 10).extractLsb' 6 4 = w.extractLsb' 6 4 := by
      intro w
      constructor <;> by_bits
    have high : ∀ w : BitVec 20, (w.extractLsb' 10 10).extractLsb' 1 4 = w.extractLsb' 11 4 ∧ (w.extractLsb' 10 10).extractLsb' 6 4 = w.extractLsb' 16 4 := by
      intro w
      constructor <;> by_bits
    simp only [Exp.eval_part, low, high] at ar br cr dr ⊢
    simp [ar, br, cr, dr]
  · funext i
    rw [gw t]
    simp only [noted, (fetching (at' t)).valid.2.2, Exp.eval_cat]

end Graphiti.AtomicActions.Rv32.Dual.Quick
