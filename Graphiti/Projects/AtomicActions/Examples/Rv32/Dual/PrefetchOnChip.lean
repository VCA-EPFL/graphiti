/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Columns
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.PrefetchShape
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickOnChip
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickProcessor

/-!
# The chip of `prefetch` does what `prefetch` does with its memories

As in `QuickOnChip.lean` and `QuickProcessor.lean`, for memories of 16 KB.  Each bit of a word is alone here (`Columns.lean`), so it does not matter which bits
are together in a block memory.
-/

namespace Graphiti.AtomicActions.Rv32.Dual.Prefetch

open Lowering Module Ecp5
open Pipeline (readReq)
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Json hiding Cell
open Graphiti.RTLIL.GeneralizedRV32ISpec

/-! ## `prefetch` with its memories -/

/-- The first wire of a port of `prefetch`. -/
def wire (s : String) : Bit := (prefetch.portBits s).getD 0 .zero

def fetchShake : Handshake := ⟨wire "ibus_req_valid", wire "ibus_req_ready", wire "ibus_resp_valid", wire "ibus_resp_ready"⟩
def loadShake : Handshake := ⟨wire "dbus_req_valid", wire "dbus_req_ready", wire "dbus_resp_valid", wire "dbus_resp_ready"⟩

/-- The addresses of the data memory: all that are not those of the devices. -/
def has (a : Word) : Bool := !a.getLsbD 31

/-- **`prefetch` runs with the program `rom` and with a data memory that starts with `data`.** -/
structure OnMemories (rom : Nat → Word) (data : Mem) (env : NetEnv) : Prop where
  logic : prefetch.valid env
  fetches : ∀ c ∈ fetchShake.cells (wire "clk") spare, c.Holds env
  loads : ∀ c ∈ loadShake.cells (wire "clk") (spare + 2), c.Holds env
  program : ∀ i < 2, ∀ k < 32, Fixed env spare rom (fun t => (evalBitsW env t 32 (prefetch.portBits "ibus_req_addr")).toNat / 8 % 2048)
    ((prefetch.portBits "ibus_resp_data").getD (32 * i + k) .zero) i k
  memory : ∀ k < 32, let a := fun t => evalBitsW env t 32 (prefetch.portBits "dbus_req_addr")
    Column env (spare + 2) 4096 data (fun t => (a t).toNat / 4 % 4096) (fun t => evalBit env t (wire "dbus_req_we") && evalBit env t ((prefetch.portBits "dbus_req_sel").getD (k / 8) .zero))
      (fun t => has (a t)) ((prefetch.portBits "dbus_req_data").getD k .zero) ((prefetch.portBits "dbus_resp_data").getD k .zero) k

/-- **The memories of the chip are quick, and they do what memories do.** -/
theorem OnMemories.quick {rom : Nat → Word} {data : Mem} {env : NetEnv} (m : OnMemories rom data env) :
    (Quick.withQuick prefetch (repeats 4096 rom) data has (wrap 4096)).init_state env := by
  have imem : Serves (repeats 4096 rom) (fun t => (traffic (pins.view prefetch env t)).fetches) fun t => (traffic (pins.view prefetch env t)).insns := by
    simp only [traffic, Pinout.view, pins, YosysModule.portSig, moves_bits, apply_ite (List.flatMap _), List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append]
    exact fixed_serves (rows := 2048) m.fetches m.program (Quick.aligned' prefetch_has m.logic)
  have dmem : Serves data (fun t => (traffic (pins.view prefetch env t)).asks) (fun t => (traffic (pins.view prefetch env t)).words) has (wrap 4096) := by
    simp only [traffic, Pinout.view, pins, YosysModule.portSig, moves_bits, readReq, String.reduceAppend, wire_on, Bool.decide_eq_true]
    exact column_serves (by decide) (by decide) m.loads m.memory
  have a := Handshake.prompt m.fetches
  have b := Handshake.prompt m.loads
  simp only [fetchShake, loadShake, wire, first_wire] at a b
  exact ⟨⟨m.logic, imem, dmem⟩, a, b⟩

/-- **`prefetch` with the memories of the chip, seen from the devices, runs one instruction at a time.** -/
theorem on_memories_correct (rom : Nat → Word) (data : Mem) : { circuit prefetch board with init_state := OnMemories rom data } ⊑_sync
    downliftRV (system (simple dev) (repeats 4096 rom) data has (wrap 4096)).toModule := by
  rw [board_devices]
  exact syncRefines_trans (circuit_refines fun env m => ⟨env, m.quick, rfl⟩) (Quick.quick_with_memories prefetch_has _ data has _)

/-! ## The parts of `alone` -/

/-- The ports that the mapped netlist has. -/
def shared : List String := pads ++ ["rom_enable", "rom_address", "rom_load", "words", "ram_enable", "ram_writes", "ram_off", "ram_address", "ram_data", "ram_load", "loaded"]

theorem alone_inits : alone.inits = more.inits ++ prefetchNet.inits := loose_inits

theorem prefetch_of_alone {env : NetEnv} (h : alone.valid env) (l : ∀ c ∈ loaders, cellValid env ⟨"", c⟩) : prefetch.valid env := by
  rw [← prefetchNet.same]
  refine ⟨fun p hp => h.1 p (by simp [alone_inits, hp]), fun c hc => ?_⟩
  by_cases g : isLoader c.spec = true
  · have := List.all_eq_true.mp gone_loaders c hc
    simp only [g, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨d, hd, rfl⟩ := this
    exact l _ hd
  · exact h.2 c (mem_alone (by simp [unordered, hc, g]))

theorem more_of_alone {env : NetEnv} (h : alone.valid env) : shakes.valid env ∧ putLine.Holds env := by
  have m : ∀ c ∈ more.cells, cellValid env c := fun c hc => h.2 c (mem_alone (by simp [unordered, hc]))
  have i : ∀ p ∈ more.inits, env 0 p.1 = p.2 := fun p hp => h.1 p (by simp [alone_inits, hp])
  simp only [more, List.mem_append] at m i
  have p : (netlist "puts" [] [putLine] (spare + 200)).valid env := ⟨fun p hp => i p (.inl hp), fun c hc => m c (.inl hc)⟩
  exact ⟨⟨fun p hp => i p (.inr hp), fun c hc => m c (.inr hc)⟩, lines_hold p _ (by simp)⟩

theorem wire_bit {env : NetEnv} {t n w k : Nat} (h : k < w) : evalBit env t ((wiresOf (.net n w)).getD k .zero) = ((Exp.net n w).eval (env t)).getLsbD k := by
  rw [Exp.eval, ← evalBitsW_eq_eval, word_bit h]
  rfl

/-- A byte is written if the store is not for a device. -/
theorem puts_bytes {env : NetEnv} (h : prefetch.valid env) (p : putLine.Holds env) (t : Nat) {j : Nat} (hj : j < 4) :
    (evalBit env t ((wiresOf puts).getD j .zero) && !evalBit env t ((wiresOf dreqA).getD 31 .zero)) =
      (evalBit env t ((wiresOf dreqW).getD 0 .zero) && evalBit env t ((wiresOf dreqS).getD j .zero)) := by
  obtain ⟨_, _, _, b⟩ := Quick.blocks_of prefetch_has h
  have w := Quick.wires (b.lines t)
  have a := congrArg (·.getLsbD 31) w.dreqA
  have e := congrArg (·.getLsbD j) (p t)
  have d := w.dreqW
  rw [Exp.on] at d
  unfold puts dreqA dreqW dreqS at *
  have top : (BitVec.extractLsb' 2 30 (sum0.eval (env t)) ++ 0#2).getLsbD 31 = (sum0.eval (env t)).getLsbD 31 := by
    rw [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    rfl
  simp only [wire_bit, hj, show 31 < 32 by decide, show 0 < 1 by decide] at a d e ⊢
  rw [d, a, e, top, Exp.eval_and, Exp.eval_rep, BitVec.getLsbD_and]
  cases store.on (env t) <;> interval_cases j <;> simp [Bool.and_comm]

/-! ## The memories of the chip -/

theorem program_all : ∀ k < 64, ∃ l ∈ programBits, ∃ i < l.length, l.getD i 0 = k := by decide
theorem data_all : ∀ k < 32, ∃ l ∈ dataBits, l.length = 4 ∧ ∃ i < 4, l.getD i 0 = k ∧ l.getD 0 0 / 8 = k / 8 := by decide

theorem getD_mapped {l : List Nat} {f : Nat → Bit} {i : Nat} (h : i < l.length) : (l.map f).getD i .zero = f (l.getD i 0) := by simp [h]

section

variable {core : Netlist} {rom : Nat → Word} {data : Mem} {env : NetEnv}

/-- Each bit of the two instructions, in the block memory that has it (`G`) and behind its output register. -/
theorem program_bit (v : (bigChip core rom data).valid env) : let b := fun s k t => evalBit env t ((core.shell.portBits s).getD k .zero)
    ∀ k < 64, ∃ G : Nat → Bool, ∀ t, b "words" k (t + 1) = (if b "rom_load" 0 t then G t else b "words" k t) ∧
      G (t + 1) = if b "rom_enable" 0 t then (rom (2 * evalBitsNat env t (core.shell.portBits "rom_address") + k / 32)).getLsbD (k % 32) else G t := by
  intro b k hk
  obtain ⟨l, hl, i, hi, rfl⟩ := program_all k hk
  obtain ⟨I, load, step⟩ := v.2 _ (List.mem_append_left _ (List.mem_map_of_mem hl))
  refine ⟨fun t => I t i, fun t => ⟨?_, ?_⟩⟩
  · simpa only [getD_mapped hi] using load t i (by simpa using hi)
  · exact step t i (by simpa using hi)

/-- Each bit of the data words, in the block memory that has it: `m` for all words, and `D` for the last one that was read. -/
theorem data_bit (v : (bigChip core rom data).valid env) : let b := fun s k t => evalBit env t ((core.shell.portBits s).getD k .zero)
    let a := fun t => evalBitsNat env t (core.shell.portBits "ram_address")
    ∀ k < 32, ∃ (m : Nat → Nat → Bool) (D : Nat → Bool), (∀ r, m 0 r = (data (.ofNat 32 (4 * r))).getLsbD k) ∧ ∀ t,
      b "loaded" k (t + 1) = (if b "ram_load" 0 t then D t else b "loaded" k t) ∧
      (∀ r, m (t + 1) r = if b "ram_enable" 0 t ∧ b "ram_writes" (k / 8) t ∧ b "ram_off" 0 t = false ∧ a t = r then b "ram_data" k t else m t r) ∧
      if b "ram_enable" 0 t then b "ram_off" 0 t = false → D (t + 1) = m t (a t) else D (t + 1) = D t := by
  intro b a k hk
  obtain ⟨l, hl, n, i, hi, rfl, byte⟩ := data_all k hk
  obtain ⟨m, I, ⟨start, step⟩, load⟩ := v.2 _ (List.mem_append_right _ (List.mem_map_of_mem hl))
  refine ⟨fun t r => m t r i, fun t => I t i, fun r => by simp only [start], fun t => ⟨?_, fun r => ?_, ?_⟩⟩
  · simpa only [getD_mapped (n ▸ hi)] using load t i (by simpa [n] using hi)
  · simpa only [getD_mapped (n ▸ hi), byte] using (step t).1 r i hi
  · exact (step t).2 i hi

end

/-- **The chip runs `prefetch` with its memories**, with the same values at the pins. -/
theorem runs_on_chip {core : Netlist} (h : Logic alone shared insides core) {rom : Nat → Word} {data : Mem} {env : NetEnv} (v : (bigChip core rom data).valid env) :
    ∃ env', OnMemories rom data env' ∧ ∀ s ∈ pads, ∀ t w, evalBitsW env' t w (prefetch.portBits s) = evalBitsW env t w (core.shell.portBits s) := by
  have w := wiring
  choose! G g using program_bit v
  choose! m D start d using data_bit v
  dsimp only at g d
  obtain ⟨env', valid, same, given⟩ := h env v.1 fun s w t => .ofFnLE fun k : Fin w => if s = "ibus_resp_data" then G k t else D k t
  have bit : ∀ s ∈ shared, ∀ t k, evalBit env' t ((alone.portBits s).getD k .zero) = evalBit env t ((core.shell.portBits s).getD k .zero) :=
    fun s hs => bits_of_word (same s hs)
  have insn : ∀ t, ∀ k < 64, evalBit env' t ((wiresOf irespD).getD k .zero) = G k t := fun t k hk => by
    have e : alone.portBits "ibus_resp_data" = wiresOf irespD := by rw [w.same _ (by decide), w.answer]
    have g := given "ibus_resp_data" (by decide) t
    rw [e] at g
    rw [← word_bit (w := (wiresOf irespD).length) hk, g, BitVec.getLsbD_ofFnLE, dite_eq_left (show k < (wiresOf irespD).length from hk)]
    rfl
  have word : ∀ t, ∀ k < 32, evalBit env' t ((wiresOf drespD).getD k .zero) = D k t := fun t k hk => by
    have e : alone.portBits "dbus_resp_data" = wiresOf drespD := by rw [w.same _ (by decide), w.loaded]
    have g := given "dbus_resp_data" (by decide) t
    rw [e] at g
    rw [← word_bit (w := (wiresOf drespD).length) hk, g, BitVec.getLsbD_ofFnLE, dite_eq_left (show k < (wiresOf drespD).length from hk)]
    rfl
  obtain ⟨shakes, line⟩ := more_of_alone valid
  have lines := lines_hold shakes
  have take1 : ∀ l ∈ shake ireqV ireqR irespV irespR spare, l.Holds env' := fun l hl => lines l (by simp only [List.mem_append]; grind)
  have take2 : ∀ l ∈ shake dreqV dreqR drespV drespR (spare + 2), l.Holds env' := fun l hl => lines l (by simp only [List.mem_append]; grind)
  have wires1 := w.fetchShake
  have wires2 := w.loadShake
  have wires3 := w.request
  simp only [List.cons.injEq, and_true] at wires1 wires2 wires3
  obtain ⟨p0, p1, p2, p3, p4⟩ := wires1
  obtain ⟨p5, p6, p7, p8⟩ := wires2
  obtain ⟨q0, q1, q2⟩ := wires3
  have clock : wire "clk" = .net 2 := by rw [wire, p0]; rfl
  have free := fun t => bit "rom_load" (by decide) t 0
  have moves := fun t => bit "ram_load" (by decide) t 0
  have words := bit "words" (by decide)
  have loaded := bit "loaded" (by decide)
  rw [w.free] at free
  rw [w.moves] at moves
  rw [w.words] at words
  rw [w.putLoad] at loaded
  have logic : prefetch.valid env' := prefetch_of_alone valid (by
    have low : ∀ k < 32, (wiresOf word0 ++ wiresOf word1).getD k .zero = (wiresOf word0).getD k .zero := by decide
    have high : ∀ k < 32, (wiresOf word0 ++ wiresOf word1).getD (32 + k) .zero = (wiresOf word1).getD k .zero := by decide
    simp only [loaders, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨loader_holds fun t k hk => ?_, loader_holds fun t k hk => ?_, loader_holds fun t k hk => ?_⟩
    · have i := insn t k (by omega)
      rw [← low k hk, words, words, free, (g k (by omega) t).1, ← i]
      simp [List.getD_eq_getElem?_getD, hk]
    · have i := insn t (32 + k) (by omega)
      rw [← high k hk, words, words, free, (g (32 + k) (by omega) t).1, ← i]
      simp [List.getD_eq_getElem?_getD]
    · rw [loaded, loaded, moves, (d k hk t).1, word t k hk])
  refine ⟨env', ⟨logic, ?_, ?_, fun i hi k hk t => ?_, fun k hk => ?_⟩, fun s hs t k => ?_⟩
  · rw [clock, fetchShake, wire, wire, wire, wire, p1, p2, p3, p4]
    exact shake_cells take1
  · rw [clock, loadShake, wire, wire, wire, wire, p5, p6, p7, p8]
    exact shake_cells take2
  · have addr := number_same (bit "rom_address" (by decide) t)
    have ce := bit "rom_enable" (by decide) t 0
    rw [w.address, number_part (by decide)] at addr
    rw [w.fetch] at ce
    have s := (g (32 * i + k) (by omega) t).2
    rw [w.answer, insn _ _ (by omega), insn _ _ (by omega), s]
    simp only [← ce, ← addr, show (32 * i + k) / 32 = i by omega, show (32 * i + k) % 32 = k by omega]
    rfl
  · have addr := fun t => number_same (bit "ram_address" (by decide) t)
    have ce := fun t => bit "ram_enable" (by decide) t 0
    have wr := fun t => bit "ram_writes" (by decide) t (k / 8)
    have off := fun t => bit "ram_off" (by decide) t 0
    have wdata := fun t => bit "ram_data" (by decide) t k
    simp only [w.row, number_part (show 2 + 12 ≤ 32 by decide)] at addr
    rw [w.take] at ce
    rw [w.writes] at wr
    rw [w.off] at off
    rw [w.data] at wdata
    refine ⟨fun t r => m k t r, fun r _ => start k hk r, fun t => ?_⟩
    obtain ⟨-, put, get⟩ := d k hk t
    have both := puts_bytes logic line t (show k / 8 < 4 by omega)
    have dev : has (evalBitsW env' t 32 (prefetch.portBits "dbus_req_addr")) = !evalBit env' t ((wiresOf dreqA).getD 31 .zero) := by
      rw [has, q0, word_bit (by decide)]
    dsimp only
    rw [w.loaded, word _ k hk, word _ k hk, dev, wire, q1, q2]
    simp only [← ce, ← wr, ← off, ← addr, ← wdata, List.getD_cons_zero, on_net, Nat.reducePow] at put get ⊢
    refine ⟨fun r _ => ?_, by grind⟩
    simp only [put r, ← both, Bool.and_eq_true, Bool.not_eq_true', and_assoc]
  · rw [← w.same s (by simp [hs])]
    exact same s (by simp [shared, hs]) t k

/-- The same, as a refinement: what happens at the pins of the chip happens at the ports of `prefetch` with its memories. -/
theorem chip_refines {core : Netlist} (h : Logic alone shared insides core) (rom : Nat → Word) (data : Mem) :
    { circuit (bigChip core rom data).logic.shell board with init_state := (bigChip core rom data).valid } ⊑_sync
      { circuit prefetch board with init_state := OnMemories rom data } :=
  pads_refine rfl fun _ => runs_on_chip h

end Graphiti.AtomicActions.Rv32.Dual.Prefetch

#print axioms Graphiti.AtomicActions.Rv32.Dual.Prefetch.on_memories_correct
#print axioms Graphiti.AtomicActions.Rv32.Dual.Prefetch.runs_on_chip
#print axioms Graphiti.AtomicActions.Rv32.Dual.Prefetch.chip_refines
