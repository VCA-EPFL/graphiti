/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SailTop.Fetch

/-!
# What `try_step` does before and after `execute`
-/

namespace Graphiti.AtomicActions.Rv32.SailTop

open RTLIL.GeneralizedRV32ISpec
open Sail Sail.ConcurrencyInterfaceV1 Sail.ArchSem
open LeanRV32I LeanRV32I.Functions

variable {prog : Mem} {r : RegFile} {small : Bool}

/-- A register that `Calm` does not mention. -/
def Free (x : Register) : Prop :=
  x ≠ .cur_privilege ∧ x ≠ .hart_state ∧ x ≠ .mstatus ∧ x ≠ .htif_tohost_base ∧ x ≠ .pma_regions ∧ x ≠ .elp

theorem Calm.update (c : Calm small r) {x v} (h : Free x) : Calm small (Function.update r x v) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h
  constructor <;> simp only [Function.update_of_ne, *, ne_eq, not_false_eq_true, Ne.symm] <;> grind [Calm]

/-- The registers `x0` to `x31` stay the same. -/
theorem getX_update {x v i} (h : x = .PC ∨ x = .nextPC ∨ x = .minstret ∨ x = .minstret_increment) : getX (Function.update r x v) i = getX r i := by
  rcases h with rfl | rfl | rfl | rfl <;> unfold getX <;> split <;> simp

/-- The registers before `execute`: the next instruction is the one that follows, and `v` says if this one is counted. -/
abbrev ready (r : RegFile) (v : Bool) : RegFile :=
  Function.update (Function.update r .minstret_increment v) .nextPC (BitVec.addInt (r .PC : Word) 4)

/-- After `execute`, only the program counter and the counters change. -/
structure Finished (small : Bool) (r r' : RegFile) : Prop where
  calm : Calm small r'
  pc : r' .PC = r .nextPC
  regs i : getX r' i = getX r i

theorem finished (c : Calm small r) : Finished small r (Function.update r .PC (r .nextPC)) ∧
    ∀ w, Finished small r (Function.update (Function.update r .PC (r .nextPC)) .minstret w) := by
  have c' := c.update (x := .PC) (v := r .nextPC) (by simp [Free])
  exact ⟨⟨c', by simp, by simp [getX_update]⟩, fun w => ⟨c'.update (by simp [Free]), by simp, by simp [getX_update]⟩⟩

theorem calm_ready (c : Calm small r) {v} : Calm small (ready r v) := (c.update (by simp [Free])).update (by simp [Free])

/-- The configuration switches off everything that is asked for here. -/
macro "instr" "[" l:Lean.Parser.Tactic.simpLemma,* "]" at':(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| follow [ext_fetch_hook, get_config_print_instr, get_config_print_exception, get_config_print_interrupt, landing_pad_bits_backwards, Functions.not,
      get_config_rvfi, hartSupports, hart_is_active, trapCause_is_interrupt, $l,*] $[$at']?)

theorem handled (c : Calm small r) {v e} : run prog (handle_exception v e) r = .trap := by
  instr [c.mode, ↓run_enabled no_S]

theorem handled' (c : Calm small r) {pc e} : run prog (exception_handler .Machine e pc) r = .trap := by
  instr [c.mode, ↓run_enabled no_S]

variable (c : Calm small r) (hp : (r .PC : Word).toNat % 4 = 0)
include c hp

/-- A fetch from a device is a trap. -/
theorem fetch_trap (h31 : (r .PC : Word)[31] = true) : run prog instruction r = .trap := by
  have c' (v) : Calm small (Function.update r .minstret_increment v) := c.update (by simp [Free])
  have h (v) := no_interrupt (prog := prog) (c' v)
  have h' (v) := fetch_eq (prog := prog) (c' v) (by simpa)
  have h'' (v p e) := handled (prog := prog) (c' v) (v := p) (e := e)
  instr [c.mode, c.active, ↓h, ↓h', h31, ↓h'']

variable (h31 : (r .PC : Word)[31] = false) {i : LeanRV32I.instruction} (hc : isRVC (Sail.BitVec.extractLsb (prog (r .PC)) 15 0) = false)
  (hi : ∀ r', run prog (encdec_backwards (prog (r .PC))) r' = .done i r') (hl : is_lpad_instruction i = false)
include h31 hc hi hl

/-- When `execute` finds something wrong, there is a trap. -/
theorem execute_trap (hx : ∀ v, ∃ r', Calm small r' ∧ ((∃ e pc, run prog (execute i) (ready r v) = .done (.Trap (.Machine, e, pc)) r') ∨
    run prog (execute i) (ready r v) = .done (.Illegal_Instruction ()) r')) : run prog instruction r = .trap := by
  have c' (v) : Calm small (Function.update r .minstret_increment v) := c.update (by simp [Free])
  have h (v) := no_interrupt (prog := prog) (c' v)
  have h' (v) := fetch_eq (prog := prog) (c' v) (by simpa)
  choose r' cr hx using hx
  have t (v p e) := handled (prog := prog) (cr v) (v := p) (e := e)
  have t' (v p e) := handled' (prog := prog) (cr v) (pc := p) (e := e)
  cases hb : (_get_Counterin_IR (r .mcountinhibit) == 0#1) <;> simp only [beq_eq_false_iff_ne, beq_iff_eq, ne_eq] at hb
  · obtain ⟨e, pc, hx⟩ | hx := hx false <;>
      instr [c.mode, c.active, ↓h, ↓h', hb, h31, hc, ↓hi, hl, c.landing, ↓hx, ↓t, ↓t']
  · obtain ⟨e, pc, hx⟩ | hx := hx (counter_priv_filter_bit (r .minstretcfg) .Machine == 0#1) <;>
      instr [c.mode, c.active, ↓h, ↓h', hb, h31, hc, ↓hi, hl, c.landing, ↓hx, ↓t, ↓t']

theorem execute_done (r' : Bool → RegFile) (cr : ∀ v, Calm small (r' v)) (hx : ∀ v, run prog (execute i) (ready r v) = .done (.Retire_Success ()) (r' v)) :
    ∃ v b r'', run prog instruction r = .done b r'' ∧ Finished small (r' v) r'' := by
  have c' (v) : Calm small (Function.update r .minstret_increment v) := c.update (by simp [Free])
  have h (v) := no_interrupt (prog := prog) (c' v)
  have h' (v) := fetch_eq (prog := prog) (c' v) (by simpa)
  generalize hs : run prog instruction r = s
  instr [c.mode, c.active, ↓h, ↓h', h31, hc, ↓hi, hl, c.landing, ↓hx, (cr _).active] at hs
  (repeat' split at hs) <;> subst hs <;> exact ⟨_, _, _, rfl, by first | exact (finished (cr _)).1 | exact (finished (cr _)).2 _⟩

/-- An instruction that asks the memory for something, and goes on with the answer `w`. -/
theorem execute_ask {q} (k : Bool → Word → SailM ExecutionResult) (r₁ : Bool → RegFile) (r' : Bool → Word → RegFile) (cr : ∀ v w, Calm small (r' v w))
    (hx : ∀ v, run prog (execute i) (ready r v) = .ask q (k v) (r₁ v)) (hk : ∀ v w, run prog (k v w) (r₁ v) = .done (.Retire_Success ()) (r' v w)) :
    ∃ k' r₂, run prog instruction r = .ask q k' r₂ ∧ ∃ v, ∀ w, ∃ b r'', run prog (k' w) r₂ = .done b r'' ∧ Finished small (r' v w) r'' := by
  have c' (v) : Calm small (Function.update r .minstret_increment v) := c.update (by simp [Free])
  have h (v) := no_interrupt (prog := prog) (c' v)
  have h' (v) := fetch_eq (prog := prog) (c' v) (by simpa)
  generalize hs : run prog instruction r = s
  instr [c.mode, c.active, ↓h, ↓h', h31, hc, ↓hi, hl, c.landing, ↓hx] at hs
  split at hs <;> subst hs
  on_goal 1 => refine ⟨_, _, rfl, counter_priv_filter_bit (r .minstretcfg) .Machine == 0#1, fun w => ?_⟩
  on_goal 2 => refine ⟨_, _, rfl, false, fun w => ?_⟩
  all_goals
    generalize hs : run prog _ _ = s
    instr [↓hk, (cr _ _).active] at hs
    (repeat' split at hs) <;> subst hs <;> exact ⟨_, _, rfl, by first | exact (finished (cr _ _)).1 | exact (finished (cr _ _)).2 _⟩

end Graphiti.AtomicActions.Rv32.SailTop
