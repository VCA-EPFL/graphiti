/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.System
import Graphiti.Projects.AtomicActions.Lowering.Compose

/-!
# A processor with its memories, cycle by cycle

`System.lean` connects a *module* to its memories.  A netlist is not a module: its handshakes happen in cycles, and the
memories are circuits too.  Here a memory is anything that shows, on its wires, a run of the module `memory` (`Serves`).

`with_memories`: if the traffic of a processor follows `generalized`, and that of the two memories follows `memory`, then what
the devices see follows the simple specification, one instruction at a time.
-/

namespace Graphiti.AtomicActions.Rv32

open Module Lowering
open RTLIL.GeneralizedRV32ISpec

/-! ## The traffic of a cycle -/

/-- What goes over the ports of a processor in one cycle.  A port of two words counts as two calls. -/
structure Traffic where
  /-- To the instruction memory, and back. -/
  (fetches : List Word) (insns : List Word)
  /-- To the data memory, and back. -/
  (asks : List DMemReq) (words : List Word)
  /-- To and from the devices. -/
  devices : List (Ev String)

/-- What the instruction memory sees of an event of the processor. -/
def toImem : Ev String → Option (Ev String)
  | .inp p v => if p = ↑"ibus_resp" then some (.out (port "mem" "resp") v) else none
  | .out p v => if p = ↑"ibus_req" then some (.inp (port "mem" "req") v) else none

/-- What the data memory sees of it. -/
def toDmem : Ev String → Option (Ev String)
  | .inp p v => if p = ↑"dbus_resp" then some (.out (port "mem" "resp") v) else none
  | .out p v => if p = ↑"dbus_req" then some (.inp (port "mem" "req") v) else none

/-- What a memory does in a cycle.  The answers come first: a request is answered in a later cycle. -/
def exchange {Q : Type} (gives : List Word) (asks : List Q) : List (Ev String) :=
  gives.map (.out (port "mem" "resp") ⟨Word, ·⟩) ++ asks.map (.inp (port "mem" "req") ⟨Q, ·⟩)

/-- The events `b` of the processor, in some order, are this traffic. -/
structure Traffic.Is (c : Traffic) (b : List (Ev String)) : Prop where
  imem : b.filterMap toImem = exchange c.insns c.fetches
  dmem : b.filterMap toDmem = exchange c.words c.asks
  devices : (b.filter fun e => (toImem e).isNone && (toDmem e).isNone) = c.devices

/-- `s` are the states of a memory: its words, and the answers that it still has to give. -/
def ServesBy {Q : Type} [Request Q] (s : Nat → Mem × List Word) (init : Mem) (ask : Nat → List Q) (give : Nat → List Word)
    (has : Word → Bool := fun _ => true) (cut : Word → Word := id) : Prop :=
  (memory Q init "mem" has cut).init_state (s 0) ∧ ∀ t, (memory Q init "mem" has cut).evFires (exchange (give t) (ask t)) (s t) (s (t + 1))

/-- The devices see this event. -/
abbrev Visible (e : Ev String) : Prop := e.ref = .inp ↑"mmio_resp" ∨ e.ref = .out ↑"mmio_req"

/-- **A memory** that starts with the contents `init`.  In cycle `t` it gives the answers `give t` and then takes the requests
`ask t`.  It does what the module `memory` does, so it answers in order, with the word that the older stores left there.
For an address that it does not have (`has`), the answer is any word.
It may refuse a request, and it may answer after any number of cycles, but not in the cycle in which it takes the request. -/
def Serves {Q : Type} [Request Q] (init : Mem) (ask : Nat → List Q) (give : Nat → List Word)
    (has : Word → Bool := fun _ => true) (cut : Word → Word := id) : Prop :=
  ∃ s : Nat → Mem × List Word, ServesBy s init ask give has cut

/-! ## One cycle -/

section

variable {S : Type} {m : StringModule S}

variable {P : StringModule S} {prog data : Mem} {has : Word → Bool} {cut : Word → Word} {i d : Mem × List Word} {s s' : S}

theorem sys_step {x y : SysState S} (h : SysStep has cut P x y) : Does (system P prog data has cut).toModule x [] y := by
  obtain ⟨r, hr, h⟩ := (system_step (prog := prog) (data := data) (has := has) (cut := cut)).mpr h
  exact .rule hr h

theorem sys_own {i d} {s s' : S} (h : Does P s [] s') : Does (system P prog data has cut).toModule (i, d, s) [] (i, d, s') :=
  h.ind (Q := fun s l s' => l = [] → Does (system P prog data has cut).toModule (i, d, s) [] (i, d, s')) (fun _ _ => .refl)
    (by simp) (fun _ hr _ _ _ _ hs ih h => (sys_step (.cpu hr hs)).trans (ih h)) rfl

theorem mem_gives {Q : Type} [Request Q] {init : Mem} {has : Word → Bool} {cut : Word → Word} {v} {x y : Mem × List Word} :
    (memory Q init "mem" has cut).evStep (.out (port "mem" "resp") v) x y ↔ ∃ w, v = ⟨Word, w⟩ ∧ x = (y.1, w :: y.2) := by
  simp only [memory, primN_out, PortList.Fires]
  grind

theorem mem_takes {Q : Type} [Request Q] {init : Mem} {has : Word → Bool} {cut : Word → Word} {v} {x y : Mem × List Word} :
    (memory Q init "mem" has cut).evStep (.inp (port "mem" "req") v) x y ↔
      ∃ q w, v = ⟨Q, q⟩ ∧ (∀ a, Request.loads q = some a → has a = true → w = x.1 (cut a)) ∧ y = (Request.write x.1 q cut, x.2 ++ [w]) := by
  simp only [memory, primN_inp, PortList.Fires]
  grind

/-- One event of the processor. -/
theorem sys_event {e : Ev String} {i i' d d' : Mem × List Word} (h : P.evStep e s s')
    (hi : (memory Word prog "mem").evFires (toImem e).toList i i') (hd : (memory DMemReq data "mem" has cut).evFires (toDmem e).toList d d')
    (he : toImem e = none → toDmem e = none → Visible e) :
    Does (system P prog data has cut).toModule (i, d, s) (([e].filter fun e => (toImem e).isNone && (toDmem e).isNone).map Ev.toIO)
      (i', d', s') := by
  match e with
  | .inp p v =>
    simp only [toImem, toDmem] at hi hd he ⊢
    by_cases h₁ : p = ↑"ibus_resp"
    · subst h₁
      simp at hi hd ⊢
      obtain ⟨w, rfl, rfl⟩ := mem_gives.mp hi
      exact hd ▸ sys_step (.iresp h)
    by_cases h₂ : p = ↑"dbus_resp"
    · subst h₂
      simp at hi hd ⊢
      obtain ⟨w, rfl, rfl⟩ := mem_gives.mp hd
      exact hi ▸ sys_step (.dresp h)
    · simp [h₁, h₂] at hi hd he ⊢
      subst hi hd
      obtain rfl : p = ↑"mmio_resp" := by simpa [Visible, Ev.ref] using he
      exact .batch (b := [.inp _ v]) ⟨(i, d, s'), system_inp.mpr ⟨rfl, rfl, rfl, h⟩, rfl⟩
  | .out p v =>
    simp only [toImem, toDmem] at hi hd he ⊢
    by_cases h₁ : p = ↑"ibus_req"
    · subst h₁
      simp at hi hd ⊢
      obtain ⟨q, w, rfl, hw, rfl⟩ := mem_takes.mp hi
      obtain rfl := hw _ rfl rfl
      exact hd ▸ sys_step (.ireq h)
    by_cases h₂ : p = ↑"dbus_req"
    · subst h₂
      simp at hi hd ⊢
      obtain ⟨q, w, rfl, hw, rfl⟩ := mem_takes.mp hd
      exact hi ▸ sys_step (.dreq h hw)
    · simp [h₁, h₂] at hi hd he ⊢
      subst hi hd
      obtain rfl : p = ↑"mmio_req" := by simpa [Visible, Ev.ref] using he
      exact .batch (b := [.out _ v]) ⟨(i, d, s'), system_out.mpr ⟨rfl, rfl, rfl, h⟩, rfl⟩

/-- **One cycle** of a processor and its memories: the events can come in any order. -/
theorem system_cycle {b : List (Ev String)} {i i' d d' : Mem × List Word} (h : Does P s (b.map Ev.toIO) s')
    (hi : (memory Word prog "mem").evFires (b.filterMap toImem) i i') (hd : (memory DMemReq data "mem" has cut).evFires (b.filterMap toDmem) d d')
    (hb : ∀ e ∈ b, toImem e = none → toDmem e = none → Visible e) :
    Does (system P prog data has cut).toModule (i, d, s) ((b.filter fun e => (toImem e).isNone && (toDmem e).isNone).map Ev.toIO)
      (i', d', s') := by
  induction b generalizing s i d with
  | nil => cases hi; cases hd; exact sys_own h
  | cons e b ih =>
    have split : ∀ f : Ev String → Option (Ev String), (e :: b).filterMap f = (f e).toList ++ b.filterMap f := fun f => by
      cases h : f e <;> simp [h]
    rw [split, evFires_append] at hi hd
    obtain ⟨i₁, hi, hi'⟩ := hi
    obtain ⟨d₁, hd, hd'⟩ := hd
    obtain ⟨s₁, s₂, h₁, ⟨_, h₂, rfl⟩, h₃⟩ := Does.split (b := [e]) (by simp) h
    rw [show e :: b = [e] ++ b from rfl, List.filter_append, List.map_append]
    exact (sys_own h₁).trans ((sys_event h₂ hi hd (hb e (.head _))).trans (ih h₃ hi' hd' fun e he => hb e (.tail _ he)))

end

/-! ## All cycles -/

/-- **A processor with its memories runs one instruction at a time**, as far as the devices can see.  The processor and
the memories only have to follow their specifications in each cycle. -/
theorem with_memories {dev has : Word → Bool} {cut : Word → Word} {prog data : Mem} {c : Nat → Traffic} {b : Nat → List (Ev String)}
    (hb : ∀ t, (c t).Is (b t))
    (hc : ∀ t, ∀ e ∈ (c t).devices, Visible e)
    (cpu : ∃ s : Nat → Generalized, (generalized dev cut).init_state (s 0) ∧
      ∀ t, Does (generalized dev cut) (s t) ((b t).map Ev.toIO) (s (t + 1)))
    (imem : Serves prog (fun t => (c t).fetches) fun t => (c t).insns)
    (dmem : Serves data (fun t => (c t).asks) (fun t => (c t).words) has cut) :
    ∃ s : Nat → SysState MulticycleState, (system (simple dev) prog data has cut).toModule.init_state (s 0) ∧
      ∀ t, Does (system (simple dev) prog data has cut).toModule (s t) ((c t).devices.map Ev.toIO) (s (t + 1)) := by
  obtain ⟨s, start, step⟩ := cpu
  obtain ⟨i, istart, istep⟩ := imem
  obtain ⟨d, dstart, dstep⟩ := dmem
  obtain ⟨mm, φ, sim, init⟩ := valid (dev := dev) (prog := prog) (data := data) (has := has) (cut := cut) (cm := .top)
  obtain ⟨x, hx, hφ⟩ := init (i 0, d 0, s 0) ⟨istart, dstart, start⟩
  have go : ∀ t y, φ (i t, d t, s t) y → ∃ y', Does (system (simple dev) prog data has cut).toModule y ((c t).devices.map Ev.toIO) y' ∧
      φ (i (t + 1), d (t + 1), s (t + 1)) y' := fun t y h =>
    sim.star ((hb t).devices ▸ system_cycle (step t) ((hb t).imem ▸ istep t) ((hb t).dmem ▸ dstep t) fun e he h₁ h₂ =>
      hc t e ((hb t).devices ▸ by simp [he, h₁, h₂])) rfl y h
  have : Nonempty (SysState MulticycleState) := ⟨x⟩
  choose! next hnext hrel using go
  let y : Nat → SysState MulticycleState := fun t => t.rec x next
  have rel : ∀ t, φ (i t, d t, s t) (y t) := fun t => by
    induction t with
    | zero => exact hφ
    | succ t ih => exact hrel t _ ih
  exact ⟨y, hx, fun t => hnext t _ (rel t)⟩

/-! ## A netlist with its memories -/

/-- The value that goes over a channel in this cycle, if there is one. -/
def moves {T : Type} (valid ready : BitVec 1) (x : T) : List T := if valid = 1#1 ∧ ready = 1#1 then [x] else []

section

open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json Graphiti.RTLIL.DownliftRV

variable {V : Type}

/-- The channels of the devices. -/
def _root_.Graphiti.AtomicActions.Lowering.Pinout.devices (i : Pinout V) : Pinout V :=
  { i with ins := i.ins.filter (·.name = ↑"mmio_resp"), outs := i.outs.filter (·.name = ↑"mmio_req") }

/-- The executions of `rtl` in which the wires of the two memories behave as memories, with the contents `prog` and `data`
at the start.  `has` are the addresses of the data memory.  Only the wires of the devices are visible.  `c` is the traffic that the wires show. -/
def withMemories (rtl : YosysModule) (i : Pinout V) (c : V → Traffic) (prog data : Mem)
    (has : Word → Bool := fun _ => true) (cut : Word → Word := id) : StringModule NetEnv :=
  { circuit rtl i.devices with
    init_state := fun env => rtl.valid env ∧
      Serves prog (fun t => (c (i.view rtl env t)).fetches) (fun t => (c (i.view rtl env t)).insns) ∧
      Serves data (fun t => (c (i.view rtl env t)).asks) (fun t => (c (i.view rtl env t)).words) has cut }

theorem withMemories_correct {dev has : Word → Bool} {cut : Word → Word} {prog data : Mem} {rtl : YosysModule} {i : Pinout V} {c : V → Traffic}
    {b : V → List (Ev String)} (hb : ∀ v, (c v).Is (b v))
    (fit : i.devices.Fits (system (simple dev) prog data has cut).toModule)
    (hc : ∀ v, (c v).devices.Perm (i.devices.handshakes v))
    (cpu : ∀ env, rtl.valid env → ∃ s : Nat → Generalized, (generalized dev cut).init_state (s 0) ∧
      ∀ t, Does (generalized dev cut) (s t) ((b (i.view rtl env t)).map Ev.toIO) (s (t + 1))) :
    withMemories rtl i c prog data has cut ⊑_sync downliftRV (system (simple dev) prog data has cut).toModule := by
  have seen : ∀ v, ∀ e ∈ (c v).devices, Visible e := fun v e he => by
    have := (hc v).mem_iff.mp he
    simp only [Pinout.handshakes, Pinout.devices, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq] at this
    obtain ⟨_, ⟨⟨-, h⟩, -⟩, rfl⟩ | ⟨_, ⟨⟨-, h⟩, -⟩, rfl⟩ := this <;> simp [Visible, Ev.ref, h]
  refine refines_downlift_of_runs fit fun env ⟨hv, hi, hd⟩ => ?_
  obtain ⟨s, start, step⟩ := with_memories (fun _ => hb _) (fun _ => seen _) (cpu env hv) hi hd
  exact ⟨s, start, fun t => ⟨_, hc _, step t⟩⟩

/-! ## Such executions exist -/

/-- When the memories accept and answer, and what the devices do. -/
structure Timing where
  (fetch : Nat → Bool) (insn : Nat → Bool)
  (ask : Nat → Bool) (word : Nat → Bool)
  (device : Nat → Bool) (reply : Nat → Bool) (value : Nat → Word)

/-- The inputs of a processor.  An answer is offered when `Timing` says so and the memory has one: `n` words, for a port
of `n` words. -/
def Timing.inputs (c : Timing) (n : Nat) (x y : Mem × List Word) (t : Nat) (p : String) (w : Nat) : BitVec w :=
  match p with
  | "ibus_req_ready" => (BitVec.ofBool (c.fetch t)).setWidth w
  | "ibus_resp_valid" => (BitVec.ofBool (c.insn t && decide (n ≤ x.2.length))).setWidth w
  | "ibus_resp_data" => (x.2.getD 1 0 ++ x.2.getD 0 0).setWidth w
  | "dbus_req_ready" => (BitVec.ofBool (c.ask t)).setWidth w
  | "dbus_resp_valid" => (BitVec.ofBool (c.word t && decide (1 ≤ y.2.length))).setWidth w
  | "dbus_resp_data" => (y.2.getD 0 0).setWidth w
  | "mmio_req_ready" => (BitVec.ofBool (c.device t)).setWidth w
  | "mmio_resp_valid" => (BitVec.ofBool (c.reply t)).setWidth w
  | "mmio_resp_data" => (c.value t).setWidth w
  | _ => 0

/-- The memory after a cycle. -/
def served {Q : Type} [Request Q] (s : Mem × List Word) (asks : List Q) (gives : List Word) : Mem × List Word :=
  asks.foldl (fun s q => (Request.write s.1 q, s.2 ++ [s.1 ((Request.loads q).getD 0)])) (s.1, s.2.drop gives.length)

theorem served_fires {Q : Type} [Request Q] {init : Mem} {s : Mem × List Word} {asks : List Q} {gives : List Word}
    (h : gives <+: s.2) : (memory Q init "mem").evFires (exchange gives asks) s (served s asks gives) := by
  obtain ⟨l, h⟩ := h
  obtain ⟨m, _⟩ := s
  subst h
  refine evFires_append.mpr ⟨(m, l), ?_, ?_⟩
  · induction gives with
    | nil => rfl
    | cons w gives ih => exact ⟨_, mem_gives.mpr ⟨_, rfl, rfl⟩, ih⟩
  · simp only [served, List.drop_left]
    clear gives
    induction asks generalizing m l with
    | nil => rfl
    | cons q asks ih => exact ⟨_, mem_takes.mpr ⟨_, _, rfl, by simp +contextual, rfl⟩, ih _ _⟩

/-- The low half of two words. -/
theorem low_word {a b : Word} : (a ++ b).setWidth 32 = b := by
  apply BitVec.eq_of_getLsbD_eq
  grind [BitVec.getLsbD_append]

theorem moves_one {p : Bool} {r : BitVec 1} {l : List Word} :
    moves (.ofBool (p && decide (1 ≤ l.length))) r (l[0]?.getD 0#32) <+: l := by
  unfold moves
  cases l <;> split <;> simp_all

theorem moves_two {p : Bool} {r : BitVec 1} {l : List Word} :
    ((moves (.ofBool (p && decide (2 ≤ l.length))) r (l[0]?.getD 0#32, l[1]?.getD 0#32)).flatMap fun x => [x.1, x.2]) <+: l := by
  unfold moves
  rcases l with _ | ⟨_, _ | _⟩ <;> split <;> simp_all

/-- The value of an input wire. -/
theorem input_sig {rtl : YosysModule} {i : Pinout V} {env : NetEnv} {t : Nat} {f : String → (w : Nat) → BitVec w}
    (ports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = i.ports) (nodup : (i.ports.map Prod.fst).Nodup)
    (h : ∀ p ∈ rtl.inputPorts, evalBitsW env t p.bits.length p.bits = f p.name p.bits.length) :
    ∀ p ∈ i.ports, p.2.1 = .input → rtl.portSig env p.1 p.2.2 t = f p.1 p.2.2 := by
  rw [← ports] at nodup ⊢
  simp only [List.mem_map, List.map_map] at nodup ⊢
  rintro _ ⟨p, hp, rfl⟩ hd
  have : rtl.findPort? p.name = some p := by
    unfold YosysModule.findPort?
    clear ports h
    generalize rtl.ports = l at *
    induction l with
    | nil => simp at hp
    | cons a l ih =>
      rw [List.map_cons, List.nodup_cons] at nodup
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · rw [List.find?_cons_of_neg (by simpa using fun e => nodup.1 (List.mem_map.mpr ⟨p, hp, e.symm⟩))]
        exact ih nodup.2 hp
  rw [YosysModule.portSig, YosysModule.portBits, this]
  exact h p (List.mem_filter.mpr ⟨hp, by simp_all⟩)

/-- **There are executions with memories**, for every timing and for all devices: `out` says what the inputs of a cycle are, from
the states of the two memories and the time.  It only has to give answers that the memories have (`first`). -/
theorem memories_exist {rtl : YosysModule} (react : Reactive rtl) {i : Pinout V} (c : V → Traffic) (prog data : Mem)
    (ports : rtl.ports.map (fun p => (p.name, p.direction, p.bits.length)) = i.ports) (nodup : (i.ports.map Prod.fst).Nodup)
    (out : Mem × List Word → Mem × List Word → Nat → String → (w : Nat) → BitVec w)
    (first : ∀ x y t r, (∀ p ∈ i.ports, p.2.1 = .input → r p.1 p.2.2 = out x y t p.1 p.2.2) →
      (c (i.read r)).insns <+: x.2 ∧ (c (i.read r)).words <+: y.2) :
    ∃ (env : NetEnv) (x y : Nat → Mem × List Word), rtl.valid env ∧
      ServesBy x prog (fun t => (c (i.view rtl env t)).fetches) (fun t => (c (i.view rtl env t)).insns) ∧
      ServesBy y data (fun t => (c (i.view rtl env t)).asks) (fun t => (c (i.view rtl env t)).words) ∧
      ∀ t, ∀ p ∈ i.ports, p.2.1 = .input → rtl.portSig env p.1 p.2.2 t = out (x t) (y t) t p.1 p.2.2 := by
  let see (σ : Nets) : Traffic := c (i.read fun n w => σ.eval w (rtl.portBits n))
  obtain ⟨env, e, hv, h₀, step, inp⟩ := react (E := (Mem × List Word) × (Mem × List Word) × Nat) ((prog, []), (data, []), 0)
    (fun e => out e.1 e.2.1 e.2.2) fun e σ => (served e.1 (see σ).fetches (see σ).insns, served e.2.1 (see σ).asks (see σ).words,
      e.2.2 + 1)
  have time : ∀ t, (e t).2.2 = t := fun t => by
    induction t with
    | zero => rw [h₀]
    | succ t ih => rw [step, ih]
  have view : ∀ t, c (i.view rtl env t) = see (env t) := fun t => by
    simp only [see, Pinout.view, YosysModule.portSig, evalBitsW_eq_eval]
  have sig := fun t => input_sig (t := t) ports nodup fun p hp => inp p hp t
  have ok := fun t => first _ _ _ (fun n w => rtl.portSig env n w t) (sig t)
  refine ⟨env, fun t => (e t).1, fun t => (e t).2.1, hv, ⟨by simp [h₀, memory, primN], fun t => ?_⟩,
    ⟨by simp [h₀, memory, primN], fun t => ?_⟩, fun t => by simpa only [time] using sig t⟩
  · dsimp only
    rw [step, ← view]
    exact served_fires (ok t).1
  · dsimp only
    rw [step, ← view]
    exact served_fires (ok t).2

end

end Graphiti.AtomicActions.Rv32

#print axioms Graphiti.AtomicActions.Rv32.with_memories
#print axioms Graphiti.AtomicActions.Rv32.memories_exist
