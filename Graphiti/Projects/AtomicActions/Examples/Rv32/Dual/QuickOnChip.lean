/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickShape
import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Chip

/-!
# The chip of `quick` does what `quick` does with its memories

`OnMemories` says what `quick` and its two memories do together, with the parts of `OnChip.lean`: a request is taken when the memory has given the last
answer (`Handshake.cells`), and the memories have one register, for the answer.  The chip has one register more in each memory.  This is the register of
`quick` that takes the answer (`loaders`), so the word inside the memory of the chip is the answer.

`Logic.runs_on_chip`: each execution of the chip has an execution of `quick` with these memories, with the same values at the pads.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module Ecp5
open Pipeline (readReq)
open Graphiti.RTLIL Graphiti.RTLIL.Stream
open Graphiti.RTLIL.Json hiding Cell

/-! ## `quick` with its memories -/

/-- The first wire of a port of `quick`. -/
def quickWire (s : String) : Bit := (quick.portBits s).getD 0 .zero

def fetchShake : Handshake := ⟨quickWire "ibus_req_valid", quickWire "ibus_req_ready", quickWire "ibus_resp_valid", quickWire "ibus_resp_ready"⟩
def loadShake : Handshake := ⟨quickWire "dbus_req_valid", quickWire "dbus_req_ready", quickWire "dbus_resp_valid", quickWire "dbus_resp_ready"⟩

/-- **`quick` runs with the program `rom` and with a data memory that starts with `data`.**  `Handshake.runs` says what `fetches` and `loads` mean. -/
structure OnMemories (rom : Nat → Word) (data : Mem) (env : NetEnv) : Prop where
  logic : quick.valid env
  fetches : ∀ c ∈ fetchShake.cells (quickWire "clk") spare, c.Holds env
  loads : ∀ c ∈ loadShake.cells (quickWire "clk") (spare + 2), c.Holds env
  program : ∀ b ∈ program rom fetchShake (quickWire "clk") (quick.portBits "ibus_req_addr") (quick.portBits "ibus_resp_data") spare, b.Holds env
  memory : ∀ b ∈ dataMemory data (quickWire "clk") (quick.portBits "dbus_req_addr") (quick.portBits "dbus_req_data") (quick.portBits "dbus_req_sel")
    (quick.portBits "dbus_resp_data") (.net (spare + 2)) (quickWire "dbus_req_we") (spare + 4), b.Holds env

/-! ## The logic -/

/-- The ports that the mapped netlist has. -/
def shared : List String := pads ++ ["rom_enable", "rom_address", "rom_load", "words", "ram_enable", "ram_write", "ram_lanes", "ram_address", "ram_data", "ram_load", "loaded"]

/-- The mapped netlist `core` has the values of `gold` at the ports `shared`, whatever comes in at `insides`. -/
def Logic (gold : YosysModule) (shared insides : List String) (core : Netlist) : Prop := ∀ env, core.valid env → ∀ free : String → (w : Nat) → BVSignal w,
  ∃ env', gold.valid env' ∧
  (∀ s ∈ shared, ∀ t w, evalBitsW env' t w (gold.portBits s) = evalBitsW env t w (core.shell.portBits s)) ∧
  ∀ s ∈ insides, ∀ t, evalBitsW env' t (gold.portBits s).length (gold.portBits s) = free s _ t

/-- `insides` are ports. -/
def arePorts (gold : YosysModule) (insides : List String) : Bool := insides.all fun s => gold.ports.any fun p => p.name == s && decide (gold.portBits s = p.bits)

theorem Logic.of {gold : YosysModule} {shared insides : List String} {core : Netlist} {orders more PG PM A G Q R₀ R links guards ties masks rams}
    (c : Realized gold (core.turn orders) more PG PM A G Q R₀ R links guards ties masks rams) (once : gold.onePass = true) (ports : arePorts gold insides = true)
    (has : (shared.all fun s => core.ports.any fun p => p.name == s) = true) (not : (insides.all fun s => core.ports.all fun p => p.name != s) = true)
    (apart : (insides.all fun s => !(ties.map Prod.fst).contains s) = true) : Logic gold shared insides core := by
  intro env h free
  obtain ⟨env', valid, same, given⟩ := realized c (wellFormed_of_onePass once) (Netlist.turn_valid orders h) free
  refine ⟨env', valid, fun s hs => ?_, fun s hs => ?_⟩
  · have := List.all_eq_true.mp has s hs
    simp only [List.any_eq_true, beq_iff_eq] at this
    obtain ⟨p, hp, rfl⟩ := this
    exact same p hp
  · have := List.all_eq_true.mp ports s hs
    have a := List.all_eq_true.mp apart s hs
    have n := List.all_eq_true.mp not s hs
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true, bne_iff_ne] at this n
    obtain ⟨p, hp, rfl, e⟩ := this
    rw [e]
    exact given p hp (by simpa [YosysModule.findPort?, Netlist.shell, Netlist.turn] using n) (by simpa using a)

/-! ## The parts of `alone` -/

theorem alone_inits : alone.inits = shakes.inits ++ quickNet.inits := loose_inits

theorem quick_of_alone {env : NetEnv} (h : alone.valid env) (l : ∀ c ∈ loaders, cellValid env ⟨"", c⟩) : quick.valid env := by
  rw [← quickNet.same]
  refine ⟨fun p hp => h.1 p (by simp [alone_inits, hp]), fun c hc => ?_⟩
  by_cases g : isLoader c.spec = true
  · have := List.all_eq_true.mp gone_loaders c hc
    simp only [g, Bool.not_true, Bool.false_or, List.any_eq_true, decide_eq_true_eq] at this
    obtain ⟨d, hd, rfl⟩ := this
    exact l _ hd
  · exact h.2 c (mem_alone (by simp [unordered, hc, g]))

theorem shakes_of_alone {env : NetEnv} (h : alone.valid env) : shakes.valid env :=
  ⟨fun p hp => h.1 p (by simp [alone_inits, hp]), fun c hc => h.2 c (mem_alone (by simp [unordered, hc]))⟩

/-- What `shake` says, with gates of the FPGA. -/
theorem shake_cells {env : NetEnv} {v r rv rr n : Nat} (h : ∀ l ∈ shake (.net v 1) (.net r 1) (.net rv 1) (.net rr 1) n, l.Holds env) :
    ∀ c ∈ (Handshake.mk (.net v) (.net r) (.net rv) (.net rr)).cells (.net 2) n, c.Holds env := by
  have bit : ∀ t k, (Exp.net k 1).on (env t) = env t k := fun t k => by
    rw [Exp.on, Exp.eval, word_bit (by decide)]
    simp [bus]
  simp only [shake, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at h
  obtain ⟨a, b, c, z, d⟩ := h
  replace a := fun t => congrArg (·.getLsbD 0) (a t)
  replace b := fun t => congrArg (·.getLsbD 0) (b t)
  replace c := fun t => congrArg (·.getLsbD 0) (c t)
  replace d := fun t => congrArg (·.getLsbD 0) (d t)
  replace z := congrArg (·.getLsbD 0) (z 0 (by simp) rv rfl)
  simp only [← Exp.on.eq_1, Exp.on_and, Exp.on_or, Exp.on_not, bit] at a b c d z
  simp only [Handshake.cells, List.forall_mem_cons, Cell.Holds, on_net, on_zero, Enable.on, List.not_mem_nil, false_implies, implies_true, and_true]
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, by simpa using z, fun t => by simpa [← bit, Exp.on] using d t⟩ <;> simp only [a, b, c, lut] <;>
    cases env t v <;> cases env t rv <;> cases env t rr <;> decide

/-! ## The memories of the chip -/

section

variable {env env' : NetEnv}

/-- The word that is inside a memory with an output register is what the memory without this register gives. -/
theorem rom_inside {init : Nat → Nat → Bool} {ce clk' ce' : Bit} {addr out addr' out' : List Bit} {inside : Nat → Nat → Bool}
    (h : ∀ t, ∀ k < out.length, inside (t + 1) k = if evalBit env t ce then init (evalBitsNat env t addr) k else inside t k)
    (e : ∀ t, evalBit env' t ce' = evalBit env t ce) (a : ∀ t, evalBitsNat env' t addr' = evalBitsNat env t addr) (n : out'.length = out.length)
    (o : ∀ t, ∀ k < out.length, evalBit env' t (out'.getD k .zero) = inside t k) :
    (BlockRam.rom init clk' ce' addr' out').Holds env' := by
  intro t k hk
  rw [n] at hk
  simp only [o _ k hk, e, a, h t k hk]

theorem ram_inside {init : Nat → Nat → Bool} {ce we clk' ce' we' : Bit} {lanes addr di out lanes' addr' di' out' : List Bit} {m : Nat → Nat → Nat → Bool} {inside : Nat → Nat → Bool}
    (s : m 0 = init) (h : ∀ t, (∀ a, ∀ k < 18, m (t + 1) a k =
        if evalBit env t ce ∧ evalBit env t we ∧ evalBit env t (lanes.getD (k / 9) .zero) ∧ evalBitsNat env t addr = a then evalBit env t (di.getD k .zero) else m t a k) ∧
      ∀ k < out.length, inside (t + 1) k = if evalBit env t ce then m t (evalBitsNat env t addr) k else inside t k)
    (e : ∀ t, evalBit env' t ce' = evalBit env t ce) (w : ∀ t, evalBit env' t we' = evalBit env t we)
    (l : ∀ t, ∀ j < 2, evalBit env' t (lanes'.getD j .zero) = evalBit env t (lanes.getD j .zero))
    (a : ∀ t, evalBitsNat env' t addr' = evalBitsNat env t addr) (d : ∀ t, ∀ k < 18, evalBit env' t (di'.getD k .zero) = evalBit env t (di.getD k .zero))
    (n : out'.length = out.length) (o : ∀ t, ∀ k < out.length, evalBit env' t (out'.getD k .zero) = inside t k) :
    (BlockRam.ram init clk' ce' we' lanes' addr' di' out').Holds env' := by
  refine ⟨m, s, fun t => ⟨fun b k hk => ?_, fun k hk => ?_⟩⟩
  · simp only [e, w, a, l t (k / 9) (by omega), d t k hk, (h t).1 b k hk]
  · rw [n] at hk
    simp only [o _ k hk, e, a, (h t).2 k hk]

/-- The output register of a memory is the register of `quick`. -/
theorem loader_holds {z : Exp 32} {d : List Bit} {en : Exp 1}
    (h : ∀ t, ∀ k < 32, evalBit env (t + 1) ((wiresOf z).getD k .zero) = if evalBit env t ((wiresOf en).getD 0 .zero) then evalBit env t (d.getD k .zero) else evalBit env t ((wiresOf z).getD k .zero)) :
    cellValid env ⟨"", memoryRegister z d en⟩ := by
  intro t
  have b : evalBitsW env t 1 (wiresOf en) = .ofBool (evalBit env t ((wiresOf en).getD 0 .zero)) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    obtain rfl : i = 0 := by omega
    rw [word_bit hi]
    simp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [word_bit hk, h t k hk, b]
  cases evalBit env t ((wiresOf en).getD 0 .zero) <;> simp [dffeSpec, word_bit hk]

theorem number_same {t : Nat} {l l' : List Bit} (h : ∀ k, evalBit env' t (l'.getD k .zero) = evalBit env t (l.getD k .zero)) :
    evalBitsNat env' t l' = evalBitsNat env t l := by
  refine Nat.eq_of_testBit_eq fun k => ?_
  have := h k
  simp only [evalBitsNat_testBit]
  grind [evalBit]

theorem bits_of_word {l l' : List Bit} (h : ∀ t w, evalBitsW env' t w l' = evalBitsW env t w l) (t k : Nat) :
    evalBit env' t (l'.getD k .zero) = evalBit env t (l.getD k .zero) := by
  simpa only [word_bit (Nat.lt_succ_self k)] using congrArg (·.getLsbD k) (h t (k + 1))

end

/-- **The chip runs `quick` with its memories**, with the same values at the pins. -/
theorem Logic.runs_on_chip {core : Netlist} (h : Logic alone shared insides core) {rom : Nat → Word} {data : Mem} {idle : List Bit} {env : NetEnv}
    (v : (quickChip core rom data idle).valid env) :
    ∃ env', OnMemories rom data env' ∧ ∀ s ∈ pads, ∀ t w, evalBitsW env' t w (quick.portBits s) = evalBitsW env t w (core.shell.portBits s) := by
  obtain ⟨c, b⟩ := v
  have w := wiring
  simp only [quickChip, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.forall_mem_cons, BlockRam.Holds, Loads, List.length_map,
    List.length_range, List.not_mem_nil, false_implies, implies_true, and_true] at b
  obtain ⟨⟨I0, l0, i0⟩, ⟨I1, l1, i1⟩, ⟨m0, D0, s0, r0, d0⟩, m1, D1, s1, r1, d1⟩ := b
  let inside : String → Nat → Nat → Bool := fun s t k =>
    if s = "ibus_resp_data" then (if k / 32 = 0 then I0 else I1) t (k % 32)
    else if s = "dbus_resp_data" then (if k / 16 = 0 then D0 else D1) t (9 * (k / 8 % 2) + k % 8)
    else (if k / 2 = 0 then D0 else D1) t (9 * (k % 2) + 8)
  obtain ⟨env', valid, same, given⟩ := h env c fun s w t => .ofFnLE fun k : Fin w => inside s t k
  have bit : ∀ s ∈ shared, ∀ t k, evalBit env' t ((alone.portBits s).getD k .zero) = evalBit env t ((core.shell.portBits s).getD k .zero) :=
    fun s hs => bits_of_word (same s hs)
  have ans : ∀ s ∈ insides, ∀ t, ∀ k < (alone.portBits s).length, evalBit env' t ((alone.portBits s).getD k .zero) = inside s t k :=
    fun s hs t k hk => by rw [← word_bit hk, given s hs, BitVec.getLsbD_ofFnLE, dite_eq_left hk]
  -- the insides are what is inside
  have half : ∀ t, ∀ k < 32, evalBit env' t ((quick.portBits "ibus_resp_data").getD k .zero) = I0 t k ∧
      evalBit env' t ((quick.portBits "ibus_resp_data").getD (32 + k) .zero) = I1 t k := by
    intro t k hk
    have n : (alone.portBits "ibus_resp_data").length = 64 := by rw [w.same _ (by decide), w.answer]; rfl
    have a := ans "ibus_resp_data" (by decide) t k (by omega)
    have b := ans "ibus_resp_data" (by decide) t (32 + k) (by omega)
    rw [w.same _ (by decide)] at a b n
    rw [a, b]
    simp only [inside, ite_true, one_ne_zero, ite_false, show k / 32 = 0 by omega, show (32 + k) / 32 = 1 by omega, Nat.mod_eq_of_lt hk, show (32 + k) % 32 = k by omega, and_self]
  have byte : ∀ t, ∀ h < 2, ∀ k < 18, evalBit env' t (if k % 9 < 8 then (quick.portBits "dbus_resp_data").getD (16 * h + 8 * (k / 9) + k % 9) .zero
      else .net (spare + 4 + 2 * h + k / 9)) = (if h = 0 then D0 else D1) t k := by
    intro t h hh k hk
    have n : (alone.portBits "dbus_resp_data").length = 32 := by rw [w.same _ (by decide), w.loaded]; rfl
    have n' : (alone.portBits "unused").length = 4 := by rw [w.unused]; rfl
    split
    · have a := ans "dbus_resp_data" (by decide) t (16 * h + 8 * (k / 9) + k % 9) (by omega)
      rw [w.same _ (by decide)] at a n
      rw [a]
      simp only [inside, String.reduceEq, ite_true, ite_false, show (16 * h + 8 * (k / 9) + k % 9) / 16 = h by omega,
        show 9 * ((16 * h + 8 * (k / 9) + k % 9) / 8 % 2) + (16 * h + 8 * (k / 9) + k % 9) % 8 = k by omega]
    · have a := ans "unused" (by decide) t (2 * h + k / 9) (by omega)
      rw [w.unused] at a
      have e : (bus 4 (spare + 4)).getD (2 * h + k / 9) .zero = .net (spare + 4 + 2 * h + k / 9) := by
        simp [bus, show 2 * h + k / 9 < 4 by omega, Nat.add_assoc]
      rw [← e, a]
      simp only [inside, String.reduceEq, ite_false, show (2 * h + k / 9) / 2 = h by omega, show 9 * ((2 * h + k / 9) % 2) + 8 = k by omega]
  have first : ∀ s ∈ shared, ∀ t, evalBit env' t ((alone.portBits s).getD 0 .zero) = evalBit env t ((core.shell.portBits s).getD 0 .zero) := fun s hs t => bit s hs t 0
  have lines := lines_hold (shakes_of_alone valid)
  have take1 : ∀ l ∈ shake ireqV ireqR irespV irespR spare, l.Holds env' := fun l hl => lines l (by simp only [List.mem_append]; grind)
  have take2 : ∀ l ∈ shake dreqV dreqR drespV drespR (spare + 2), l.Holds env' := fun l hl => lines l (by simp only [List.mem_append]; grind)
  have wires1 := w.fetchShake
  have wires2 := w.loadShake
  simp only [List.cons.injEq, and_true] at wires1 wires2
  obtain ⟨p0, p1, p2, p3, p4⟩ := wires1
  obtain ⟨p5, p6, p7, p8⟩ := wires2
  have clock : quickWire "clk" = .net 2 := by rw [quickWire, p0]; rfl
  refine ⟨env', ⟨quick_of_alone valid ?_, ?_, ?_, ?_, ?_⟩, fun s hs t k => ?_⟩
  · have reg : ∀ {z : Exp 32} {d : List Bit} {en : Exp 1} {I : Nat → Nat → Bool} {out : List Bit} {load : Bit},
        (∀ t, ∀ k < 32, evalBit env' t ((wiresOf z).getD k .zero) = evalBit env t (out.getD k .zero)) →
        (∀ t, ∀ k < 32, evalBit env' t (d.getD k .zero) = I t k) → (∀ t, evalBit env' t ((wiresOf en).getD 0 .zero) = evalBit env t load) →
        (∀ t, ∀ k < 32, evalBit env (t + 1) (out.getD k .zero) = if evalBit env t load then I t k else evalBit env t (out.getD k .zero)) →
        cellValid env' ⟨"", memoryRegister z d en⟩ :=
      fun a b c e => loader_holds fun t k hk => by rw [a _ k hk, a _ k hk, b t k hk, c, e t k hk]
    have free := first "rom_load" (by decide)
    have moves := first "ram_load" (by decide)
    have words := bit "words" (by decide)
    have load := bit "loaded" (by decide)
    rw [w.free] at free
    rw [w.moves] at moves
    rw [w.words] at words
    rw [w.putLoad] at load
    rw [w.answer] at half
    rw [w.loaded] at byte
    have n0 : (wiresOf word0).length = 32 := rfl
    have n : (wiresOf irespD).length = 64 := rfl
    simp only [loaders, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨reg (I := I0) (fun t k hk => ?_) (fun t k hk => ?_) free l0, reg (I := I1) (fun t k hk => ?_) (fun t k hk => ?_) free l1, ?_⟩
    · rw [getD_range hk, Nat.mul_zero, Nat.zero_add, ← words]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, n0, hk]
    · rw [← (half t k hk).1]
      simp [List.getD_eq_getElem?_getD, hk]
    · rw [getD_range hk, ← words]
      simp [List.getD_eq_getElem?_getD, List.getElem?_append, n0]
    · rw [← (half t k hk).2]
      simp [List.getD_eq_getElem?_getD]
    · refine loader_holds fun t k hk => ?_
      have digit : ∃ i < 18, i % 9 < 8 ∧ 16 * (k / 16) + 8 * (i / 9) + i % 9 = k := ⟨9 * (k / 8 % 2) + k % 8, by omega, by omega, by omega⟩
      obtain ⟨i, hi, low, e⟩ := digit
      have b := byte t (k / 16) (by omega) i hi
      have r : k / 16 = 0 ∨ k / 16 = 1 := by omega
      rcases r with r | r <;> [have q := r0 t i hi; have q := r1 t i hi] <;>
        · rw [r] at b e
          rw [getD_range hi] at q
          simp only [low, ite_true, e, one_ne_zero, ite_false] at b q
          rw [load, load, moves, b, q]
  · rw [clock, fetchShake, quickWire, quickWire, quickWire, quickWire, p1, p2, p3, p4]
    exact shake_cells take1
  · rw [clock, loadShake, quickWire, quickWire, quickWire, quickWire, p5, p6, p7, p8]
    exact shake_cells take2
  · intro b hb
    have addr := fun t => number_same (bit "rom_address" (by decide) t)
    have ce := first "rom_enable" (by decide)
    rw [w.address] at addr
    rw [w.fetch] at ce
    simp only [program, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact rom_inside (out := List.replicate 32 .zero) (by simpa using i0) ce addr (by simp) fun t k hk => by
        rw [List.length_replicate] at hk
        simpa [hk] using (half t k hk).1
    · exact rom_inside (out := List.replicate 32 .zero) (by simpa using i1) ce addr (by simp) fun t k hk => by
        rw [List.length_replicate] at hk
        simpa [hk] using (half t k hk).2
  · intro b hb
    have addr := fun t => number_same (bit "ram_address" (by decide) t)
    have ce := first "ram_enable" (by decide)
    have we := first "ram_write" (by decide)
    have lanes := bit "ram_lanes" (by decide)
    have wdata := bit "ram_data" (by decide)
    rw [w.row] at addr
    rw [w.take] at ce
    rw [w.write] at we
    rw [w.lanes] at lanes
    rw [w.data] at wdata
    simp only [dataMemory, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hb
    have ones : ∀ {f g : Nat → Bit} {n : Nat}, (∀ t, ∀ k < n, evalBit env' t (f k) = evalBit env t (g k)) →
        ∀ t, ∀ k < n, evalBit env' t (((List.range n).map f).getD k .zero) = evalBit env t (((List.range n).map g).getD k .zero) :=
      fun h t k hk => by rw [getD_range hk, getD_range hk, h t k hk]
    have write : ∀ i t, ∀ k < 18, evalBit env' t (if k % 9 < 8 then (quick.portBits "dbus_req_data").getD (16 * i + 8 * (k / 9) + k % 9) .zero else .zero) =
        evalBit env t (if k % 9 < 8 then (core.shell.portBits "ram_data").getD (16 * i + 8 * (k / 9) + k % 9) .zero else .zero) :=
      fun i t k _ => by split; exacts [wdata t _, rfl]
    rcases hb with rfl | rfl
    · exact ram_inside (out := List.replicate 18 .zero) s0 (by simpa using d0) ce we (ones fun t k _ => lanes t _) addr (ones (write 0)) (by simp) fun t k hk => by
        rw [List.length_replicate] at hk
        rw [getD_range hk]
        exact byte t 0 (by decide) k hk
    · exact ram_inside (out := List.replicate 18 .zero) s1 (by simpa using d1) ce we (ones fun t k _ => lanes t _) addr (ones (write 1)) (by simp) fun t k hk => by
        rw [List.length_replicate] at hk
        rw [getD_range hk]
        exact byte t 1 (by decide) k hk
  · rw [← w.same s (by simp [hs])]
    exact same s (by simp [shared, hs]) t k

theorem pads_ports {l : List Port} {s : String} (h : s ∈ pads) : (l.filter fun p => p.name ∈ pads).find? (·.name == s) = l.find? (·.name == s) := by
  rw [List.find?_filter]
  congr 1
  funext p
  by_cases e : p.name = s <;> simp_all

/-- If each execution of the chip has one of `net` with the same values at the pins, the chip refines `net`. -/
theorem pads_refine {net : YosysModule} {chip : Chip} {core : Netlist} {ok : NetEnv → Prop} (ports : chip.logic.ports = core.ports.filter fun p => p.name ∈ pads)
    (h : ∀ env, chip.valid env → ∃ env', ok env' ∧ ∀ s ∈ pads, ∀ t w, evalBitsW env' t w (net.portBits s) = evalBitsW env t w (core.shell.portBits s)) :
    { circuit chip.logic.shell board with init_state := chip.valid } ⊑_sync { circuit net board with init_state := ok } := by
  refine circuit_refines fun env v => ?_
  obtain ⟨env', m, e⟩ := h env v
  refine ⟨env', m, funext fun t => ?_⟩
  have same : ∀ s ∈ pads, ∀ w, chip.logic.shell.portSig env s w t = net.portSig env' s w t := fun s hs w => by
    rw [YosysModule.portSig, YosysModule.portSig, e s hs]
    simp only [YosysModule.portBits, YosysModule.findPort?, Netlist.shell, ports, pads_ports hs]
  simp only [pads, List.forall_mem_cons] at same
  simp only [Pinout.view, board, readReq, String.reduceAppend, same]

/-- The same, as a refinement: what happens at the pins of the chip happens at the ports of `quick` with its memories. -/
theorem Logic.chip_refines {core : Netlist} (h : Logic alone shared insides core) (rom : Nat → Word) (data : Mem) (idle : List Bit) :
    { circuit (quickChip core rom data idle).logic.shell board with init_state := (quickChip core rom data idle).valid } ⊑_sync
      { circuit quick board with init_state := OnMemories rom data } :=
  pads_refine rfl fun _ => h.runs_on_chip

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.Logic.runs_on_chip
#print axioms Graphiti.AtomicActions.Rv32.Dual.Logic.chip_refines
