/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline.Checks

/-!
# The rules that fire are a schedule

The gates in `controlGates` do not compute "no other rule fires": they leave out what never happens.
Here is why this is right (`fired`).

- `same_places`: `x` and `e` always have as many values as each other, so the rules that take the oldest
  of both only ask one of them.
- `d_kept`: what holds for each decoded instruction holds for the one in `d`.
- `no_store`: when a load runs, no store is waiting in `e`.  So `load` and `store` never use the port to
  the memory in the same cycle.
-/

namespace Graphiti.AtomicActions.Rv32.Pipeline

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open Commit (top topBits dev isSt)
open Execute (micro)

/-- What the bits in `d` stand for. -/
def tokOf (b : BitVec 284) : Token := (microOf b).token

abbrev ibPins := Loader.pins "ib" Loader.addrOf Loader.fetchedOf
abbrev dbPins := Loader.pins (m := 0) "db" reqOf (id : Word → Word)
abbrev mmPins := Client.pins "mm" reqOf (fun _ : BitVec 1 => ()) (id : Word → Word)
abbrev dPins := Stage.pins "d" tokOf

theorem bit_or_eq_one {x y : BitVec 1} : x ||| y = 1#1 ↔ x = 1#1 ∨ y = 1#1 := by revert x y; decide

theorem bit_not_on {x : BitVec 1} : ~~~x = 1#1 ↔ ¬ x = 1#1 := by revert x; decide

variable {env : NetEnv}

/-- The wires of a part, seen from outside. -/
theorem views {V : Type} {u : Instance} {i : Pinout V} (h : u.fits rtl) :
    u.view i env = fun t => i.view u.part (env.via u.net) t :=
  funext fun _ => Instance.view_eq h

variable (hv : rtl.valid env) (t : Nat)
include hv

theorem glue_valid : ∀ c ∈ glue.cells, cellValid env c := (PartOf.valid rtl_glue hv).2

theorem decode_valid : ∀ c ∈ Decode.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem execute_valid : ∀ c ∈ Execute.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem commit_valid : ∀ c ∈ Commit.cells, cellValid env c :=
  fun c hc => glue_valid hv c (by simp [glue, hc])

theorem control_valid : ∀ c ∈ controlGates, cellValid env c :=
  fun c hc => glue_valid hv c (by simp only [glue, List.mem_append, hc, true_or])

/-- The gates, as equations. -/
theorem control_eq : let on := fun k => evalBitsW env t 1 [.net k] = 1#1
    (on 7310 ↔ ¬ on 7350) ∧ (on 7311 ↔ ¬ on 7380) ∧ (on 7312 ↔ ¬ on 9263) ∧ (on 7314 ↔ ¬ on 7320) ∧
    (on 7236 ↔ on 7217 ∧ on 7350) ∧ (on 7234 ↔ on 7217 ∧ on 7386 ∧ on 7311 ∧ on 7210) ∧
    (on 7232 ↔ on 7217 ∧ on 7393 ∧ on 7311 ∧ on 7209) ∧ (on 7230 ↔ on 7217 ∧ on 7310 ∧ on 7380 ∧ on 7212) ∧
    (on 7238 ↔ on 7217 ∧ on 7310 ∧ on 7380 ∧ on 7213) ∧
    (on 7203 ↔ on 7236 ∨ on 7234 ∨ on 7232 ∨ on 7230) ∧ (on 7228 ↔ on 7236 ∨ on 7234 ∨ on 7238) ∧
    (on 7222 ↔ on 7214 ∧ on 9282 ∧ on 7204 ∧ on 7221 ∧ on 7219 ∧ (on 7312 ∨ on 7210)) ∧
    (on 7242 ↔ on 7222 ∧ on 7312) ∧ (on 7244 ↔ on 7222 ∧ on 9263) ∧
    (on 7240 ↔ on 7214 ∧ on 7206 ∧ on 7223) ∧ (on 7215 ↔ on 7222 ∨ on 7240) ∧ (on 7211 ↔ on 7234 ∨ on 7244) ∧
    (on 7246 ↔ on 7207 ∧ on 7314 ∧ on 7201 ∧ on 7224 ∧ on 7216) ∧ (on 7250 ↔ on 7207 ∧ on 7320) ∧
    (on 7252 ↔ on 7246 ∨ on 7250) ∧ (on 7248 ↔ on 7208) := by
  have h := control_valid hv
  gates! [controlGates] at h
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, -, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃⟩ := h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, h₉, h₁₀, h₁₁, h₁₂, h₁₃, h₁₄, h₁₅, h₁₆, h₁₇, h₁₉, h₂₀, h₂₁, h₂₂, h₂₃,
      bit_and_eq_one, bit_or_eq_one, bit_not_on] <;> rfl

/-- `x` is only asked for what it can do. -/
theorem x_asked : ∀ t, Board.Asked (Board.pins.view Board.rtl (env.via uX.net) t) := by
  intro t
  refine (Instance.view_eq (i := Board.pins) fits_x (env := env) (t := t)) ▸ ?_
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, run, -, -, drop, -, -, decode, -⟩ := control_eq hv t
  exact ⟨fun h => (run.mp h).2.2.2.1, fun h => (drop.mp h).2.2, fun h => (decode.mp h).2.2.1⟩

/-- **What holds for each decoded instruction holds for the one in `d`.** -/
theorem d_kept (on : evalBitsW env t 1 [.net 7214] = 1#1) : Kept (evalBitsW env t 284 (bus 284 Execute.d)) := by
  obtain ⟨r, hs, hr⟩ := Stage.rtl_computes (n := "d") (dec := tokOf) _ (Instance.valid fits_d hv)
  replace hr : (Stage.machine 284).Run r (uD.view dPins env) := (views fits_d).symm ▸ hr
  exact Stage.kept hs hr (fun t => Decode.kept (decode_valid hv) t) t on

/-- The queue `e`: its registers, and what always holds for its values. -/
theorem e_runs : ∃ q, Todos.machine.start (q 0) ∧ Todos.machine.Run q (fun t => uE.view Todos.pins env t) ∧
    ∀ t, ∀ x ∈ q t, TodoOk x := by
  obtain ⟨q, hs, hr⟩ := Todos.rtl_computes _ (Instance.valid fits_e hv)
  replace hr : Todos.machine.Run q (uE.view Todos.pins env) := (views fits_e).symm ▸ hr
  refine ⟨q, hs, hr, Todos.kept hs hr fun t on => ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, run, -⟩ := control_eq hv t
  exact Execute.todo_ok (execute_valid hv) t (d_kept hv t (run.mp on).1).2

/-- **`x` and `e` have as many values as each other.** -/
theorem same_places : evalBitsW env t 1 [.net 7202] = evalBitsW env t 1 [.net 7217] := by
  obtain ⟨q, hs, hr, -⟩ := e_runs hv
  obtain ⟨r, hs', hr'⟩ := Board.rtl_computes (Instance.valid fits_x hv) (x_asked hv)
  replace hr' : Board.machine.Run r (uX.view Board.pins env) := (views fits_x).symm ▸ hr'
  have e : ∀ t, evalBitsW env t 1 [.net 7217] = .ofBool (decide (0 < (q t).length)) := fun t => (hr t).1.2.1
  have x : ∀ t, evalBitsW env t 1 [.net 7202] = .ofBool (decide (0 < (r t).q.length)) := fun t => (hr' t).1.1
  have len : ∀ t, (r t).q.length = (q t).length := by
    intro t
    induction t with
    | zero => simp [hs'.2.1, show q 0 = [] from hs]
    | succ t ih =>
      obtain ⟨-, -, -, -, commit₁, commit₂, commit₃, commit₄, -, pop, -, run, -⟩ := control_eq hv t
      have ready : evalBitsW env t 1 [.net 7222] = 1#1 → evalBitsW env t 1 [.net 7221] = 1#1 ∧
        evalBitsW env t 1 [.net 7219] = 1#1 := fun h => ⟨(run.mp h).2.2.2.1, (run.mp h).2.2.2.2.1⟩
      have x := x t
      rw [ih] at x
      rw [(hr t).2, (hr' t).2]
      simp only [Board.machine, Board.Regs.q', Todos.machine, Board.Wires.writes, Board.Wires.fills]
      change (List.length ((if evalBitsW env t 1 [.net 7203] &&& evalBitsW env t 1 [.net 7202] = 1#1 then _ else _) ++
        if evalBitsW env t 1 [.net 7222] &&& evalBitsW env t 1 [.net 7221] = 1#1 then _ else _)) =
        List.length ((if evalBitsW env t 1 [.net 7203] = 1#1 then _ else _) ++
          if evalBitsW env t 1 [.net 7222] &&& evalBitsW env t 1 [.net 7219] = 1#1 then _ else _)
      rw [x]
      clear * - ready ih
      simp only [bit_and_eq_one, ofBool_eq_one, decide_eq_true_eq]
      grind
  rw [e, x, len]

/-- **When a load runs, the oldest thing to do is not a store.** -/
theorem no_store (load : evalBitsW env t 1 [.net 7244] = 1#1) (some : evalBitsW env t 1 [.net 7217] = 1#1) :
    ¬ evalBitsW env t 1 [.net 7386] = 1#1 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, run, -, load', -⟩ := control_eq hv t
  obtain ⟨run', ld⟩ := load'.mp load
  obtain ⟨q, -, hr, -⟩ := e_runs hv
  obtain ⟨-, h₁, h₂, h₃⟩ := (hr t).1
  have ready : (uE.view Todos.pins env t).enqReady = 1#1 := (run.mp run').2.2.2.2.1
  have some : (uE.view Todos.pins env t).deqValid = 1#1 := some
  have isLoad : (uE.view Todos.pins env t).enqData.extractLsb' 43 1 = 1#1 := by
    refine Eq.trans ?_ ld
    change (evalBitsW env t 44 Execute.bits).extractLsb' 43 1 = _
    rw [extract_bits (by decide)]
    rfl
  rw [h₁, ofBool_eq_one, decide_eq_true_eq] at some
  obtain ⟨x, l, hq⟩ := List.exists_cons_of_length_pos some
  have := (h₃ ready).2 x (by simp [hq]) isLoad
  rw [← h₂ x (by simp [hq]), Todos.store, Todos.bit_eq, decide_eq_false_iff_not] at this
  intro st
  refine this (Eq.trans ?_ st)
  change (evalBitsW env t 44 topBits).extractLsb' 36 1 = _
  rw [extract_bits (by decide)]
  rfl

/-- What the oldest thing to do is, on the nets. -/
theorem top_ok (some : evalBitsW env t 1 [.net 7217] = 1#1) : TodoOk (evalBitsW env t 44 topBits) := by
  obtain ⟨q, -, hr, ok⟩ := e_runs hv
  obtain ⟨-, h₁, h₂, -⟩ := (hr t).1
  have some : (uE.view Todos.pins env t).deqValid = 1#1 := some
  rw [h₁, ofBool_eq_one, decide_eq_true_eq] at some
  obtain ⟨x, l, hq⟩ := List.exists_cons_of_length_pos some
  rw [show evalBitsW env t 44 topBits = x from h₂ x (by simp [hq])]
  exact ok t x (by simp [hq])

/-- Exactly one of: no request, a store, a load. -/
theorem top_kind (some : evalBitsW env t 1 [.net 7217] = 1#1) :
    let on := fun k => evalBitsW env t 1 [.net k] = 1#1
    (on 7350 ↔ ¬ on 7393 ∧ ¬ on 7386) ∧ ¬ (on 7393 ∧ on 7386) := by
  have h := top_ok hv t some
  rw [TodoOk, extract_bits (by decide), extract_bits (by decide), extract_bits (by decide)] at h
  obtain ⟨h₁, h₂⟩ := h
  replace h₁ : evalBitsW env t 1 [.net 7350] = ~~~(evalBitsW env t 1 [.net 7393] ||| evalBitsW env t 1 [.net 7386]) := h₁
  replace h₂ : evalBitsW env t 1 [.net 7393] &&& evalBitsW env t 1 [.net 7386] = 0#1 := h₂
  dsimp only
  rw [h₁]
  generalize evalBitsW env t 1 [.net 7393] = a at *
  generalize evalBitsW env t 1 [.net 7386] = b at *
  clear h₁
  revert a b
  decide

/-- The program counter is right or wrong, not both. -/
theorem right_or_wrong (right : evalBitsW env t 1 [.net 7204] = 1#1) : ¬ evalBitsW env t 1 [.net 7206] = 1#1 := by
  obtain ⟨r, -, hr⟩ := PcUnit.rtl_computes _ (Instance.valid fits_p hv)
  replace hr : PcUnit.machine.Run r (uP.view PcUnit.pins env) := (views fits_p).symm ▸ hr
  obtain ⟨h₁, h₂, -⟩ := (hr t).1
  replace h₁ : evalBitsW env t 1 [.net 7204] = _ := h₁
  replace h₂ : evalBitsW env t 1 [.net 7206] = _ := h₂
  rw [h₁] at right
  rw [h₂]
  simp only [bit_and_eq_one, bit_not_eq_one] at right ⊢
  grind

/-- **The gates that fire the rules are right.** -/
theorem fired : control.Fired env t := by
  have same := same_places hv t
  have eqs := control_eq hv t
  dsimp only at eqs
  have store := no_store hv t
  have kind := top_kind hv t
  have right := right_or_wrong hv t
  dsimp only at kind
  have one : evalBitsW env t 1 [.one] = 1#1 := one_bit
  refine control_covers.fired ?_ ?_ ?_
  · simp only [control, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, On, same]
    clear store kind right
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro on <;> grind
  · simp only [opposites, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, On]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> grind
  · simp only [asks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, On,
      List.exists_mem_cons_iff, false_and, exists_false, or_false]
    grind

end Graphiti.AtomicActions.Rv32.Pipeline

#print axioms Graphiti.AtomicActions.Rv32.Pipeline.fired
