/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Correct
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Shape

/-!
# Two instructions per cycle: the result

`rtl_correct`: the netlist follows the generalized RV32I specification, with two instructions in one answer of
the instruction memory.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV

variable {env : NetEnv}

set_option maxRecDepth 100000 in
/-- The ports are the nets of `Netlist.lean`. -/
theorem view_eq {t : Nat} : pins.view rtl env t = wires (env t) := by
  have w (x : Exp 1) : decide (x.eval (env t) = 1#1) = x.on (env t) := by rw [Exp.eval_bit]; cases x.on (env t) <;> simp
  simp only [wires, toMemory, toDevice, ← w]
  rfl

/-! ## The first cycle -/

/-- The registers have their first values. -/
def Starts (env : NetEnv) : Prop := ({ rtl with cells := [] } : YosysModule).valid env

/-- A register that starts with 0. -/
theorem zero (hv : Starts env) {n w : Nat} (h : bitsInitEq rtl.inits (bus w n) (0#w) = true) : (Exp.net n w).eval (env 0) = 0#w := by
  rw [Exp.eval, ← evalBitsW_eq_eval]
  exact evalBitsW_zero_of_inits _ _ hv h

theorem off (hv : Starts env) {n : Nat} (h : bitsInitEq rtl.inits (bus 1 n) (0#1) = true) : (Exp.net n 1).on (env 0) = false := by
  rw [Exp.on, zero hv h]
  rfl

theorem flow_start (hv : Starts env) : Flow (env 0) := by
  have h₁ : takesM.on (env 0) = false := off hv (by decide +kernel)
  have h₂ : asks.on (env 0) = false := off hv (by decide +kernel)
  have h₃ : device.on (env 0) = false := off hv (by decide +kernel)
  have h₄ : gotM.on (env 0) = false := off hv (by decide +kernel)
  have h₅ : runW0.on (env 0) = false := off hv (by decide +kernel)
  have h₆ : runW1.on (env 0) = false := off hv (by decide +kernel)
  have h₇ : memory.on (env 0) = false := off hv (by decide +kernel)
  have h₈ : run1.on (env 0) = false := off hv (by decide +kernel)
  have h₉ : doneW0.on (env 0) = false := off hv (by decide +kernel)
  have h₁₀ : doneW1.on (env 0) = false := off hv (by decide +kernel)
  constructor <;> simp [*]

/-! ## The memories -/

/-- The values in the memories. -/
structure Memories (env : NetEnv) (A B : Nat → Bank) (G : Nat → Groups) : Prop where
  startA : A 0 = fun _ => 0#32
  startB : B 0 = fun _ => 0#32
  lines : ∀ t, Lines (env t) (env (t + 1)) (A t) (B t) (A (t + 1)) (B (t + 1)) (G t) (G (t + 1))

theorem memories (hv : rtl.valid env) : ∃ A B G, Memories env A B G := by
  have h := lines_hold (show (netlist _ _ lines 10000).valid env from hv)
  have w := fun l hl => h l (show l ∈ lines by simp only [lines, List.mem_append]; exact .inl (.inl (.inl (.inl (.inr hl)))))
  have g := fun l hl => h l (show l ∈ lines by simp only [lines, List.mem_append]; exact .inl (.inl (.inl (.inl (.inl (.inr hl))))))
  simp only [writing, List.forall_mem_cons] at w
  simp only [groups, List.forall_mem_cons] at g
  obtain ⟨-, ⟨A, a₀, aw, ar⟩, ⟨B, b₀, bw, br⟩, -⟩ := w
  obtain ⟨⟨G, -, gw, gr⟩, -⟩ := g
  simp only [List.forall_mem_cons] at ar br gr
  obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, -⟩ := ar
  obtain ⟨b₁, b₂, b₃, b₄, b₅, b₆, -⟩ := br
  refine ⟨A, B, G, a₀ rfl, b₀ rfl, fun t => ⟨fun l hl => (h l hl).at t, ?_, ⟨?_, bw t, a₆ t, b₆ t⟩, gw t, gr.1 t⟩⟩
  · simp only [BankReads, List.forall_mem_cons]
    exact ⟨⟨a₁ t, b₁ t⟩, ⟨a₂ t, b₂ t⟩, ⟨a₃ t, b₃ t⟩, ⟨a₄ t, b₄ t⟩, ⟨a₅ t, b₅ t⟩, by simp⟩
  · rw [aw t]
    simp

/-- **At the start**, the program is at the address 0, and all registers are 0. -/
theorem follow_start (hv : Starts env) {A B G} (m : Memories env A B G) :
    ∃ s, (generalized dev).init_state s ∧ Follow (env 0) (A 0) (B 0) (G 0) s := by
  have g : goal.on (env 0) = false := off hv (by decide +kernel)
  have o : askOld.on (env 0) = false := off hv (by decide +kernel)
  have wr : wasReg.on (env 0) = false := off hv (by decide +kernel)
  have wb : wasBad.on (env 0) = false := off hv (by decide +kernel)
  have as : asked.on (env 0) = false := off hv (by decide +kernel)
  have ak : asks.on (env 0) = false := off hv (by decide +kernel)
  have r : run0.on (env 0) = false := off hv (by decide +kernel)
  have p₀ : putW0.on (env 0) = false := off hv (by decide +kernel)
  have p₁ : putW1.on (env 0) = false := off hv (by decide +kernel)
  have d₀ : doneW0.on (env 0) = false := off hv (by decide +kernel)
  have d₁ : doneW1.on (env 0) = false := off hv (by decide +kernel)
  have dv : device.on (env 0) = false := off hv (by decide +kernel)
  have ho : holds.on (env 0) = false := off hv (by decide +kernel)
  have he : here.on (env 0) = false := off hv (by decide +kernel)
  have fu : full.eval (env 0) = 0#4 := zero hv (by decide +kernel)
  have pc0 : pc.eval (env 0) = 0#30 := zero hv (by decide +kernel)
  have i₀ : insn0.eval (env 0) = 0#32 := zero hv (by decide +kernel)
  have i₁ : insn1.eval (env 0) = 0#32 := zero hv (by decide +kernel)
  have rs : regsOf.eval (env 0) = 0#20 := zero hv (by decide +kernel)
  have ba : bad.on (env 0) = false := by simp [(finishing (m.lines 0).parts.2.1).bad, wr, wb]
  have regs : ∀ d, after (env 0) (A 0) (B 0) d = fun _ => 0#32 := fun d => by
    funext i
    simp [after, reg, d₀, d₁, p₀, p₁, m.startA, m.startB]
  refine ⟨st (ready 0#32 fun _ => 0#32) [] [] [] [], ⟨_, ⟨rfl, rfl, show _ = _ from rfl⟩, rfl⟩, _, [], [], [], [], rfl, by simp [IBus, as], by simp [DBus, ak],
    flow_start hv, .inr ⟨0#30, .rest (by simp [d₀]) (by simp [dv]) ho (by rw [regs]; rfl), ?_, ?_, by rw [Mirror, i₀, i₁, rs]; rfl⟩⟩
  · refine ⟨by simp [g], by simp [o], by simp [wr], by simp [ba], by simp [g], fun _ => ⟨itemAt (env 0) (G 0) 0, itemAt (env 0) (G 0) 0, by simp [r], fun _ =>
      ⟨0#30, [], ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨0#30, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩⟩⟩ <;>
      simp [arrived, he, fu, bar, Chain, Asked, as, pc0, executed, r]
  · exact ⟨by simp [m.startA, m.startB], by simp [p₀], by simp [p₁], by simp [p₀]⟩

/-! ## The result -/

/-- The netlist, as a machine whose only state is the time. -/
def clocked (env : NetEnv) : Machine Wires Nat where
  start t := t = 0
  wires t v := v = pins.view rtl env t
  next t _ := t + 1

theorem shuffle {α : Type _} {a b c d e f : α} : [a, b, c, d, e, f].Perm [f, e, d, a, b, c] := by
  classical
  simp only [List.perm_iff_count, List.count_cons, List.count_nil]
  omega

theorem obeys (hv : Starts env) {A B G} (m : Memories env A B G) :
    (clocked env).Obeys spec (.line order) pins fun t w => ∃ s, w = wst Word s ∧ Follow (env t) (A t) (B t) (G t) s := by
  refine .of_line_run offers (fun _ => rfl) (by decide) (fun v => ?_) (by decide) (fun _ h => ?_) fun t v w hw h => ?_
  · exact shuffle
  · obtain ⟨s, i, f⟩ := follow_start hv m
    exact ⟨_, wide_init i, s, rfl, h ▸ f⟩
  · obtain ⟨s, rfl, f⟩ := h
    obtain rfl : v = wires (env t) := hw.trans view_eq
    have p := (m.lines (t + 1)).parts
    obtain ⟨s', g, f'⟩ := cycle (m.lines t) ⟨p.1, p.2.1, p.2.2.2.2.2.2.1⟩ f
    exact ⟨_, offers_events ▸ g, s', rfl, f'⟩

theorem rtl_ports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = pins.ports := by decide +kernel

/-- Another netlist, with the same ports and registers, is correct too if its wires and memories do what the lines say. -/
theorem sound_of {m : YosysModule} (ports : m.ports = rtl.ports) (inits : ∀ p ∈ rtl.inits, p ∈ m.inits) (clock : ClockedBy m "clk" = true)
    (wf : m.wellFormed = true) (h : ∀ env, m.valid env → ∃ A B G, Memories env A B G) : Sound spec (.line order) m pins := by
  refine ⟨⟨by rw [ports, rtl_ports], clock, receptive_of_wellFormed wf⟩, fun env hv => ?_⟩
  obtain ⟨A, B, G, l⟩ := h env hv
  have v : pins.view m env = pins.view rtl env := by
    funext t
    simp only [Pinout.view, YosysModule.portSig, YosysModule.portBits, YosysModule.findPort?, ports]
  rw [v]
  exact ⟨_, (obeys ⟨fun p hp => hv.1 p (inits p hp), by simp⟩ l).tracks (r := id) (v := pins.view rtl env) rfl fun _ => ⟨rfl, rfl⟩⟩

/-- Every cycle of the netlist is a run of the specification. -/
theorem rtl_sound : Sound spec (.line order) rtl pins := sound_of rfl (fun _ h => h) rtl_clocked rtl_wf fun _ => memories

/-- **The netlist implements RV32I**: it follows the generalized specification. -/
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV spec := rtl_sound.refines_downlift pins_fit

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.rtl_sound
#print axioms Graphiti.AtomicActions.Rv32.Dual.rtl_correct
