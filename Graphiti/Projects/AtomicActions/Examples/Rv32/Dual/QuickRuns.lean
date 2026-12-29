/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickStart

/-!
# The 200 MHz processor: the result

This processor is only correct with memories that are quick enough (`Prompt`): a memory answers in the cycle after the request, and it takes a request in
each cycle in which it has no answer that waits.

- `quick_correct`: with such memories, the netlist follows the generalized RV32I specification;
- `quick_with_memories`: connected to them, it runs one instruction at a time, as far as the devices can see.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Quick

open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.GeneralizedRV32ISpec

variable {env : NetEnv} {has : Word → Bool} {cut : Word → Word}

set_option maxRecDepth 100000

/-! ## The memories outside -/

/-- **A quick memory**: its wires for the requests and for the answers. -/
structure Prompt (valid ready respValid respReady : Nat → BitVec 1) : Prop where
  start : respValid 0 = 0#1
  takes : ∀ t, (respValid t = 1#1 → respReady t = 1#1) → ready t = 1#1
  gives : ∀ t, respValid (t + 1) = 1#1 ↔ valid t = 1#1 ∧ ready t = 1#1 ∨ respValid t = 1#1 ∧ respReady t ≠ 1#1

/-- The two memories of the processor are quick. -/
structure Prompts (v : Nat → Dual.Wires) : Prop where
  insns : Prompt (fun t => (v t).ireqValid) (fun t => (v t).ireqReady) (fun t => (v t).irespValid) (fun t => (v t).irespReady)
  data : Prompt (fun t => (v t).dreqValid) (fun t => (v t).dreqReady) (fun t => (v t).drespValid) (fun t => (v t).drespReady)

/-- The gates of the chip in front of a block memory make a quick memory of it. -/
theorem _root_.Graphiti.AtomicActions.Rv32.Handshake.prompt {h : Handshake} {clk : Bit} {n : Nat} (c : ∀ c ∈ h.cells clk n, c.Holds env) :
    Prompt (fun t => evalBitsW env t 1 [h.valid]) (fun t => evalBitsW env t 1 [h.ready]) (fun t => evalBitsW env t 1 [h.respValid]) fun t => evalBitsW env t 1 [h.respReady] := by
  obtain ⟨z, r⟩ := Handshake.runs c
  constructor
  · have := wire_on (env := env) (t := 0) (l := [h.respValid])
    rcases bit_cases (evalBitsW env 0 1 [h.respValid]) with e | e <;> simp_all
  all_goals simp only [ne_eq, wire_on, List.getD_cons_zero]; grind

theorem one_on {σ : Nat → Bool} {e : Exp 1} : e.eval σ = 1#1 ↔ e.on σ = true := by
  rw [Exp.eval_bit]
  cases e.on σ <;> simp

theorem Prompt.port {v r v' r' : Exp 1} (p : Prompt (fun t => v.eval (env t)) (fun t => r.eval (env t)) (fun t => v'.eval (env t)) fun t => r'.eval (env t)) (t : Nat) :
    Port' (env t) (env (t + 1)) v r v' r' := by
  have a := p.takes t
  have b := p.gives t
  simp only [one_on, ne_eq] at a b
  refine ⟨a, ?_⟩
  rw [Bool.eq_iff_iff, b]
  simp

variable {m : YosysModule} (q : Has m)
include q

/-- The ports are the nets of `Netlist.lean`. -/
theorem view_quick {t : Nat} : pins.view m env t = Dual.wires (env t) := by
  rw [← view_eq]
  simp only [Pinout.view, YosysModule.portSig, YosysModule.portBits, YosysModule.findPort?, q.ports]

/-- **At the start**, the program is at the address 0, and all registers are 0. -/
theorem follow_start' (hv : m.valid env) {H L G} (b : Blocks' env H L G) (p : Prompts fun t => Dual.wires (env t)) :
    ∃ s, (generalized dev cut).init_state s ∧ Follow' cut (env 0) (reg' (env 0) (H 0) (L 0)) (G 0) s := by
  have f := fun {n} => off' (n := n) q hv
  have g : goal.on (env 0) = false := f (by decide)
  have as : asked.on (env 0) = false := f (by decide)
  have ak : asks.on (env 0) = false := f (by decide)
  have tm : takesM.on (env 0) = false := f (by decide)
  have rr : readyR.on (env 0) = false := f (by decide)
  have st : stop.on (env 0) = false := f (by decide)
  have ho : holds.on (env 0) = false := f (by decide)
  have dv : device.on (env 0) = false := f (by decide)
  have gm : gotM.on (env 0) = false := f (by decide)
  have wr : wasReg.on (env 0) = false := f (by decide)
  have wb : wasBad.on (env 0) = false := f (by decide)
  have r : run0.on (env 0) = false := f (by decide)
  have r₁ : run1.on (env 0) = false := f (by decide)
  have d₀ : doneW0.on (env 0) = false := f (by decide)
  have d₁ : doneW1.on (env 0) = false := f (by decide)
  have he : here.on (env 0) = false := f (by decide)
  have lp₀ : lp.on (env 0) = false := f (by decide)
  have w₀ : ∀ b : Bool, (we (Bk b.toNat)).on (env 0) = false := by
    intro b
    cases b
    · exact f (by decide)
    · exact f (by decide)
  have t₁ : (Quick.take opA0).on (env 0) = false := f (by decide)
  have t₂ : (Quick.take opB0).on (env 0) = false := f (by decide)
  have t₃ : (Quick.take opC0).on (env 0) = false := f (by decide)
  have t₄ : (Quick.take opA1).on (env 0) = false := f (by decide)
  have t₅ : (Quick.take opB1).on (env 0) = false := f (by decide)
  have fu : full.eval (env 0) = 0#4 := zero' q hv (by decide)
  have pc0 : pc.eval (env 0) = 0#30 := zero' q hv (by decide)
  have rw₀ : runW0.on (env 0) = false := f (by decide)
  have rw₁ : runW1.on (env 0) = false := f (by decide)
  have me : memory.on (env 0) = false := f (by decide)
  have iv : irespV.on (env 0) = false := by
    have : irespV.eval (env 0) = 0#1 := p.insns.start
    rw [Exp.on, this]
    rfl
  have dv' : drespV.on (env 0) = false := by
    have : drespV.eval (env 0) = 0#1 := p.data.start
    rw [Exp.on, this]
    rfl
  have ba : bad.on (env 0) = false := by simp [(wires (b.lines 0)).bad, wb]
  have l₀ : l0'.on (env 0) = false := by simp [(turns (b.lines 0)).first, d₀]
  have regs : reg' (env 0) (H 0) (L 0) = fun _ => 0#32 := by
    funext i
    simp [reg', lp₀, w₀, b.startH, b.startL]
  have flow : Flow' (env 0) := by constructor <;> simp [*]
  have lo : lost (env 0) = false := by simp [lost, ba, wr]
  have facts : Facts (env 0) (reg' (env 0) (H 0) (L 0)) := by
    refine ⟨flow, ?_, ?_, ?_, by simp [Sized, d₀], ?_, by simp [as], by simp [regs], by simp [g]⟩ <;> constructor <;> simp [*]
  refine ⟨Dual.st (ready 0#32 fun _ => 0#32) [] [] [] [], ⟨_, ⟨rfl, rfl, show _ = _ from rfl⟩, rfl⟩, _, [], [], [], [], rfl, by simp [IBus, as], by simp [DBus, ak],
    flow, .inr ⟨0#30, .rest (by simp [d₀]) (by simp [dv]) ?_, facts, by simp [lo], by simp [g], itemAt (env 0) (G 0) 0, itemAt (env 0) (G 0) 0, by simp [r], fun _ _ =>
      ⟨by simp [r], by simp [fu], 0#30, [], ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨0#30, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_⟩⟩⟩
  · have : after' (env 0) (reg' (env 0) (H 0) (L 0)) ((ended end0).eval (env 0)) = fun _ => 0#32 := by
      funext i
      simp [after', d₀, d₁, regs]
    rw [this]
    rfl
  all_goals simp [arrived, he, fu, bar, Chain, Asked, as, pc0, executed, r]

/-! ## The runs -/

omit q in
/-- The calls to `generalized` of one event of the port. -/
theorem narrow_step' (e : Ev String) (s : Generalized) (s') (h : (spec cut).evStep e (wst Word s) s') :
    ∃ t, s' = wst Word t ∧ Does (generalized dev cut) s ((narrow e).map Ev.toIO) t := by
  match e with
  | .inp p v =>
    by_cases h₁ : p = ↑"ibus_resp"
    · subst h₁
      obtain ⟨x, y, t, t', rfl, g, g', rfl⟩ := (wide_inp apart).mp h
      exact ⟨t', rfl, by simpa [narrow] using Does.batch (b := [_, _]) ⟨_, g, _, g', rfl⟩⟩
    · by_cases h₂ : p ∈ [↑"dbus_resp", ↑"mmio_resp"]
      · obtain ⟨t, g, rfl⟩ := (wide_inp_other h₂ h₁ (by rcases h₂ with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp)).mp h
        exact ⟨t, rfl, by simpa [narrow, h₁] using Does.batch (b := [_]) ⟨_, g, rfl⟩⟩
      · exact absurd h (evStep_withPorts_inp_none (by simp_all [lookup_cons_ite]))
  | .out p v =>
    by_cases h₁ : p = ↑"ibus_req"
    · subst h₁
      obtain ⟨x, y, z, t, t', rfl, ⟨rfl, rfl⟩, g, g', rfl⟩ := (wide_out apart).mp h
      exact ⟨t', rfl, by simpa [narrow] using Does.batch (b := [_, _]) ⟨_, g, _, g', rfl⟩⟩
    · by_cases h₂ : p ∈ [↑"dbus_req", ↑"mmio_req"]
      · obtain ⟨t, g, rfl⟩ := (wide_out_other h₂ h₁ (by rcases h₂ with _ | ⟨_, _ | ⟨_, ⟨⟩⟩⟩ <;> simp)).mp h
        exact ⟨t, rfl, by simpa [narrow, h₁] using Does.batch (b := [_]) ⟨_, g, rfl⟩⟩
      · exact absurd h (evStep_withPorts_out_none (by simp_all [lookup_cons_ite]))

/-- **Every execution with quick memories is a run of the specification**, with two instructions in one answer. -/
theorem runs_wide (cut : Word → Word) (hv : m.valid env) (p : Prompts (pins.view m env)) :
    ∃ s : Nat → Generalized, (generalized dev cut).init_state (s 0) ∧
      ∀ t, Does (spec cut) (wst Word (s t)) ((events (pins.view m env t)).map Ev.toIO) (wst Word (s (t + 1))) := by
  have p : Prompts fun t => Dual.wires (env t) := by rwa [← show pins.view m env = _ from funext fun _ => view_quick q]
  obtain ⟨H, L, G, b⟩ := blocks_of q hv
  obtain ⟨s₀, start, f₀⟩ := follow_start' (cut := cut) q hv b p
  have step : ∀ t s, Follow' cut (env t) (reg' (env t) (H t) (L t)) (G t) s → ∃ s', Does (spec cut) (wst Word s) ((events (pins.view m env t)).map Ev.toIO) (wst Word s') ∧
      Follow' cut (env (t + 1)) (reg' (env (t + 1)) (H (t + 1)) (L (t + 1))) (G (t + 1)) s' := by
    intro t s f
    have c : Cycle' (env t) (env (t + 1)) (env (t + 2)) (H t) (L t) (H (t + 1)) (L (t + 1)) (G t) :=
      ⟨b.lines t, b.lines (t + 1), ⟨p.insns.port t, p.data.port t⟩, b.high t, b.low t, b.reads (t + 1), b.group t⟩
    obtain ⟨s', g, f'⟩ := cycle' c f
    rw [b.noted t]
    exact ⟨s', by rw [view_quick q, events, offers_events]; exact g, f'⟩
  have : Nonempty Generalized := ⟨s₀⟩
  choose! next hn hf using step
  let s : Nat → Generalized := fun t => t.rec s₀ next
  have rel : ∀ t, Follow' cut (env t) (reg' (env t) (H t) (L t)) (G t) (s t) := fun t => by
    induction t with
    | zero => exact f₀
    | succ t ih => exact hf t _ ih
  exact ⟨s, start, fun t => hn t _ (rel t)⟩

/-- The same, one instruction in an answer. -/
theorem quick_runs (cut : Word → Word) (hv : m.valid env) (p : Prompts (pins.view m env)) :
    ∃ s : Nat → Generalized, (generalized dev cut).init_state (s 0) ∧
      ∀ t, Does (generalized dev cut) (s t) (((events (pins.view m env t)).flatMap narrow).map Ev.toIO) (s (t + 1)) := by
  obtain ⟨s, start, step⟩ := runs_wide q cut hv p
  refine ⟨s, start, fun t => ?_⟩
  obtain ⟨g, h, d⟩ := wide_run narrow_step' (step t)
  rwa [show s (t + 1) = g from congrArg Prod.fst h]

/-- **A netlist with these lines and with quick memories implements RV32I**: it follows the generalized specification.  Data addresses with the same `cut` are one place. -/
theorem quick_correct (cut : Word → Word) :
    { circuit m pins with init_state := fun env => m.valid env ∧ Prompts (pins.view m env) } ⊑_sync downliftRV (spec cut) := by
  refine refines_downlift_of_runs ⟨rfl, rfl, by simp [pins], by simp [pins]⟩ fun env ⟨hv, p⟩ => ?_
  obtain ⟨s, start, step⟩ := runs_wide q cut hv p
  exact ⟨fun t => wst Word (s t), wide_init start, fun t => ⟨_, Pinout.offers_shown ▸ List.Perm.flatMap_right _ shuffle, step t⟩⟩

/-- The netlist asks for two words at a multiple of 8. -/
theorem aligned' (hv : m.valid env) (t : Nat) : (evalBitsW env t 32 (m.portBits "ibus_req_addr")).toNat % 8 = 0 := by
  obtain ⟨H, L, G, b⟩ := blocks_of q hv
  have h := (fetching (b.lines t)).addr
  have e : m.portBits "ibus_req_addr" = rtl.portBits "ibus_req_addr" := by simp only [YosysModule.portBits, YosysModule.findPort?, q.ports]
  rw [e, show evalBitsW env t 32 (rtl.portBits "ibus_req_addr") = ireqA.eval (env t) from evalBitsW_eq_eval, h]
  simp only [BitVec.toNat_append, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.zero_mod, Nat.or_zero]
  omega

/-! ## With the two memories -/

/-- The executions of the netlist with two quick memories, that have the contents `prog` and `data` at the start. -/
def withQuick (m : YosysModule) (prog data : Mem) (has : Word → Bool) (cut : Word → Word) : StringModule NetEnv :=
  { withMemories m pins traffic prog data has cut with
    init_state := fun env => (withMemories m pins traffic prog data has cut).init_state env ∧ Prompts (pins.view m env) }

/-- **The netlist with its memories runs one instruction at a time**, as far as the devices can see. -/
theorem quick_with_memories (prog data : Mem) (has : Word → Bool) (cut : Word → Word) :
    withQuick m prog data has cut ⊑_sync downliftRV (system (simple dev) prog data has cut).toModule := by
  refine refines_downlift_of_runs (rtl := m) (i := pins.devices) ⟨rfl, rfl, by simp [pins, Pinout.devices], by simp [pins, Pinout.devices]⟩
    fun env ⟨⟨hv, imem, dmem⟩, p⟩ => ?_
  have seen : ∀ t, ∀ e ∈ (traffic (pins.view m env t)).devices, Visible e := fun t e he => by
    simp only [traffic, List.mem_append, List.mem_map] at he
    rcases he with ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩ <;> simp [Visible, Ev.ref]
  obtain ⟨s, start, step⟩ := with_memories (fun _ => events_traffic _) seen (quick_runs q cut hv p) imem dmem
  refine ⟨s, start, fun t => ⟨_, ?_, step t⟩⟩
  change (traffic (pins.view m env t)).devices.Perm (pins.devices.handshakes (pins.view m env t))
  generalize pins.view m env t = v
  simp only [traffic, Rv32.moves, Pinout.handshakes, Pinout.devices, pins]
  split <;> split <;> simp [*, Chan.fires, List.Perm.swap]

/-- **With the memories of the chip**: the program `rom` and the data memory repeat every 4 KB, and there is no check of the address. -/
theorem quick_repeats (rom : Nat → Word) (data : Mem) :
    withQuick m (repeated rom) data (fun _ => true) around ⊑_sync downliftRV (system (simple dev) (repeated rom) data (fun _ => true) around).toModule :=
  quick_with_memories q _ _ _ _

end Graphiti.AtomicActions.Rv32.Dual.Quick

#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.cycle'
#print axioms Graphiti.AtomicActions.Rv32.Handshake.prompt
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.quick_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.quick_with_memories
#print axioms Graphiti.AtomicActions.Rv32.Dual.Quick.quick_repeats
