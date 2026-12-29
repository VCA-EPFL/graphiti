/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedParts
import Graphiti.Projects.AtomicActions.Lowering.Contract

/-!
# A placed and routed chip does what its netlist does: the whole chip

`Placement` has what place and route says: where each wire of the netlist is.  `Placement.Checked` is what the kernel computes, in parts that do not depend
on each other.  Then

- `Checked.reads`: the text means a circuit, `circuit`;
- `Checked.valid`: each run of it is a run of the netlist, with the values that its wires have at their places;
- `Checked.clocked`: each clock pin is connected to the pad of the clock;
- `Checked.drives`: the pads of the outputs are switched on;
- `Checked.refines`: seen from its pads, the chip refines the netlist.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

/-- What the memories with these numbers hold at first. -/
def contentsOf (numbers : List Nat) (blocks : List AtomicActions.Ecp5.BlockRam) : Contents :=
  fun n => (find (numbers.zip blocks) n).elim (fun _ _ => false) (·.groups)

theorem find_nodup {α : Type} {l : List (Nat × α)} (h : (l.map Prod.fst).Nodup) {n : Nat} {a : α} (m : (n, a) ∈ l) : find l n = some a := by
  induction l with
  | nil => simp at m
  | cons x l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at h
    rcases List.mem_cons.mp m with rfl | m
    · simp [find]
    · have : (x.1.beq n) = false := Bool.eq_false_iff.mpr fun e => h.1 _ m (Nat.eq_of_beq_eq_true e).symm
      simpa [find, this] using ih h.2 m

structure Placement where
  device : Device
  layout : Layout
  /-- The connections of the chip: at first none, then with those of each part of the tiles. -/
  tables : List Table
  /-- The number of tiles in a part. -/
  size : Nat
  /-- What place and route added to the netlist. -/
  extra : List (Wire × Nat)
  /-- The last table, with `extra`. -/
  table : Table
  /-- The wire of the chip for each wire of the netlist. -/
  wires : Table
  /-- The numbers of the block memories, in the order of the netlist. -/
  numbers : List Nat
  clock : Wire
  /-- The pads of each port. -/
  pads : List (String × Direction × List Wire)

/-- The clock pins of the registers and memories of a slice. -/
def Slice.clocks (s : Slice) (o k : Nat) : List Wire :=
  (match s.lo.reg, s.hi.reg with | none, none => [] | _, _ => [pinCLK o k]) ++ match s.mode with | .memory => [o + 89] | _ => []

def Memory.clocks (m : Memory) : List Wire :=
  match m.form with
  | .one | .nibbles => [m.a.clk]
  | .bytes => [m.b.clk]
  | .two => [m.a.clk, m.b.clk]
  | .fixed => if m.registers then [m.a.clk, m.b.clk] else [m.b.clk]

theorem slice_clocks {s : Slice} {o i : Nat} : ∀ d ∈ s.cells o i, ∀ k ∈ d.spec.clockDomains, ∃ w ∈ s.clocks o i, k = ([.net w], true) := by
  simp only [Slice.cells, List.forall_mem_append, List.forall_mem_map]
  refine ⟨⟨?_, ?_⟩, fun x hx => ?_⟩
  · unfold Slice.compute
    split <;> simp_all [Half.logic, Half.carry, Half.memory, Slice.clocks, lut, CellSpec.clockDomains]
  · simp [widen, choose, lut, CellSpec.clockDomains]
  · simp only [Slice.regs, List.mem_append, Option.mem_toList, Option.map_eq_some_iff] at hx
    simp only [Reg.cell, CellSpec.clockDomains, List.forall_mem_singleton]
    refine ⟨pinCLK o i, ?_, rfl⟩
    rcases hx with ⟨r, e, -⟩ | ⟨r, e, -⟩ <;> simp only [Slice.clocks, e, List.mem_append] <;> left <;> (try split) <;> simp_all

theorem memory_clocks {contents : Contents} {m : Memory} : ∀ d ∈ m.cells contents, ∀ k ∈ d.spec.clockDomains, ∃ w ∈ m.clocks, k = ([.net w], true) := by
  unfold Memory.cells Memory.clocks
  split <;> simp only [Memory.one, Memory.two, Memory.fixed, Memory.bytes, Memory.nibbles, List.forall_mem_append, List.forall_mem_map, List.forall_mem_cons] <;>
    cases m.registers <;> simp [*, Memory.port, Memory.reader, Memory.latch, Memory.unknown, lut, choose, CellSpec.clockDomains]

/-- Only logic tiles compute. -/
theorem read_logic {dev : Device} {b : Block} {d : Circuit} (k : b.kind ≠ n!"PLC2") (h : b.read dev = some d) : d.logic = [] := by
  revert h
  unfold Block.read
  simp only [k, ite_false]
  repeat' split
  all_goals simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def, reduceCtorEq, false_implies]
  all_goals grind

/-- The part `i` of a list. -/
def cut {α : Type} (n i : Nat) (l : List α) : List α := (l.drop (n * i)).take n

theorem cut_mem {α : Type} {n i : Nat} {l : List α} {x : α} (h : x ∈ cut n i l) : x ∈ l := List.mem_of_mem_drop (List.mem_of_mem_take h)

/-- All parts together are the list. -/
theorem cut_all {α : Type} {n k : Nat} {l : List α} (h : l.length ≤ n * k) {x : α} (m : x ∈ l) : ∃ i < k, x ∈ cut n i l := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem m
  have pos : 0 < n := by rcases Nat.eq_zero_or_pos n with rfl | h' <;> omega
  refine ⟨j / n, (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; omega), List.mem_iff_getElem.mpr ⟨j % n, ?_, ?_⟩⟩
  · have := Nat.div_add_mod j n
    have := Nat.mod_lt j pos
    simp only [cut, List.length_take, List.length_drop]
    omega
  · simp [cut, Nat.div_add_mod]

namespace Placement

variable (p : Placement)

def tiles : List Block := p.layout.others ++ p.layout.logic.toList

/-- The table before the part `i` of the tiles. -/
def before (i : Nat) : Table := p.tables.getD (i + 1) .leaf

/-- The number of parts. -/
def parts : Nat := p.tables.length - 2

def last : Table := p.before p.parts

def memories : List Memory := p.layout.memories.flatMap fun b => (b.memory (find (tiesOf p.device p.layout.others []))).getD []

def clockFits (w : Wire) : Bool := sameBit (origin p.last (.net w)) (origin p.last (.net p.clock))

/-! ### What the kernel computes -/

/-- The first table has the connections that are always there. -/
def startFits : Bool :=
  let blank := p.tables.getD 0 .leaf
  blank.all (·.beq 0) && blank.add 200 ({ arcs := p.device.buffers } : Circuit).entries (·.same (p.before 0))

/-- The table after the part `i`. -/
def gatherFits (i : Nat) : Bool := gather p.device (cut p.size i p.tiles) (p.before i) (·.same (p.before (i + 1)))

def kindsFit : Bool := p.tiles.length.ble (p.size * p.parts) && p.layout.logic.all (·.kind.beq n!"PLC2") && p.layout.memories.all fun b => (find memoryKinds b.kind).isSome

def extraFits : Bool := extend p.layout.logic p.extra p.last (·.same p.table)

def cellsFit (l : List Part) : Bool := l.all (fits p.table p.layout.logic p.wires)

def blocksFit (blocks : List AtomicActions.Ecp5.BlockRam) : Bool :=
  p.numbers.length.beq blocks.length && decide p.numbers.Nodup &&
    (p.numbers.zip blocks).all fun x => p.memories.any fun m => m.number.beq x.1 && blockFits p.table p.wires m x.2

def clocksFit (i : Nat) : Bool := (cut p.size i p.tiles).all fun b => match b.kind.beq n!"PLC2" with
  | true => [0, 1, 2, 3].all fun k => ((b.text.slice k).clocks (512 * b.page) k).all p.clockFits
  | false => true

def memoryClocksFit : Bool := p.memories.all fun m => m.clocks.all p.clockFits

def portFits (a : String × Direction × List Wire) (b : Port) : Bool :=
  decide (a.1 = b.name) && decide (a.2.1 = b.direction) && pinsFit p.table p.wires a.2.2 b.bits &&
    match a.2.1 with
    | .output => a.2.2.all fun w => sameBit (origin p.last (.net (w + 4))) .zero
    | _ => true

def portsFit (ports : List Port) : Bool := p.pads.length.beq ports.length && (p.pads.zip ports).all fun x => p.portFits x.1 x.2

/-- Only the pads, in the form that `circuit` uses. -/
def shell : YosysModule := { name := "", ports := p.pads.map fun a => { name := a.1, direction := a.2.1, bits := a.2.2.map .net }, cells := [] }

end Placement

/-- **The placement is right for this netlist.** -/
structure Placement.Checked (p : Placement) (chip : AtomicActions.Ecp5.Chip) : Prop where
  start : p.startFits = true
  gather : ∀ i < p.parts, p.gatherFits i = true
  kinds : p.kindsFit = true
  extra : p.extraFits = true
  cells : ∀ c ∈ chip.logic.cells, fits p.table p.layout.logic p.wires c = true
  blocks : p.blocksFit chip.blocks = true
  clocks : ∀ i < p.parts, p.clocksFit i = true
  memoryClocks : p.memoryClocksFit = true
  ports : p.portsFit chip.logic.ports = true

namespace Placement.Checked

variable {p : Placement} {chip : AtomicActions.Ecp5.Chip} (h : p.Checked chip) {env : NetEnv}
include h

theorem reads : (p.device.read p.layout).isSome := by
  have k := h.kinds
  simp only [kindsFit, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at k
  refine read_some (fun b hb => ?_) k.2
  obtain ⟨i, hi, m⟩ := cut_all k.1.1 hb
  exact gather_reads (h.gather i hi) b m

/-- **The circuit of the chip.** -/
noncomputable def circuit : Circuit := (p.device.read p.layout).get h.reads

theorem read_circuit : p.device.read p.layout = some h.circuit := (Option.some_get _).symm

theorem logic_kind : ∀ b ∈ p.layout.logic.toList, b.kind = n!"PLC2" := by
  have k := h.kinds
  simp only [kindsFit, Bool.and_eq_true] at k
  exact fun b hb => Nat.beq_eq ▸ Book.all_toList k.1.2 b hb

/-- The table of all connections is right, already for a circuit that only has the connections. -/
theorem last_right (w : h.circuit.Wired env) : p.last.Right env := by
  have r := read_within h.read_circuit h.logic_kind
  have wired : ∀ {c : Circuit}, c.Within h.circuit → c.Wired env := fun hc => ⟨fun a ha => w.1 a (hc.arcs a ha), fun a ha => w.2 a (hc.constants a ha)⟩
  have : ∀ i ≤ p.parts, (p.before i).Right env := fun i hi => by
    induction i with
    | zero =>
      have s := h.start
      simp only [startFits, Bool.and_eq_true] at s
      obtain ⟨T, right, e⟩ := Table.right_add (fuel := 200) (Table.right_blank (env := env) s.1) (entries_right (wired r.1)) (·.same (p.before 0))
      exact Book.same_eq (e ▸ s.2) ▸ right
    | succ i ih =>
      obtain ⟨T, right, e⟩ := gather_right (h.gather i hi) (ih (by omega)) fun b hb d e => by
        obtain ⟨d', e', w⟩ := r.2.1 b (cut_mem hb)
        obtain rfl : d = d' := by simpa [e] using e'
        exact wired w
      exact Book.same_eq e ▸ right
  exact this _ le_rfl

theorem wired {contents : Contents} (r : h.circuit.Runs contents env) : h.circuit.Wired env :=
  Circuit.Within.wired ⟨fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => h⟩ r

/-- The last table is right too: what was added comes from the logic. -/
theorem good {contents : Contents} (r : h.circuit.Runs contents env) : Good env p.table p.layout.logic := by
  obtain ⟨T, good, e⟩ := extend_sound (good_of_read h.read_circuit h.logic_kind r (h.last_right (h.wired r))) h.extra
  exact Book.same_eq e ▸ good

/-- **A run of the chip is a run of the netlist**: its wires have the values of their places. -/
theorem valid (r : h.circuit.Runs (contentsOf p.numbers chip.blocks) env) : chip.valid (onNetlist env p.wires) := by
  refine ⟨fun c hc => fits_holds (h.good r) (h.cells c hc), fun b hb => ?_⟩
  have f := h.blocks
  simp only [blocksFit, Bool.and_eq_true, Nat.beq_eq, decide_eq_true_eq, List.all_eq_true, List.any_eq_true] at f
  obtain ⟨⟨len, nodup⟩, f⟩ := f
  obtain ⟨n, hn⟩ : ∃ n, (n, b) ∈ p.numbers.zip chip.blocks := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hb
    exact ⟨p.numbers[j]'(by omega), List.mem_iff_getElem.mpr ⟨j, by simp [len, hj], by simp⟩⟩
  obtain ⟨m, hm, e, fit⟩ := f _ hn
  have number : contentsOf p.numbers chip.blocks m.number = b.groups := by
    rw [contentsOf, show m.number = n from Nat.beq_eq ▸ e, find_nodup (by rwa [List.map_fst_zip len.le]) hn]
    rfl
  refine block_holds (h.good r).right fit (fun d hd => ?_) number
  simp only [memories, List.mem_flatMap] at hm
  obtain ⟨x, hx, hm⟩ := hm
  obtain ⟨ms, e', w⟩ := (read_within h.read_circuit h.logic_kind).2.2 x hx
  simp only [e', Option.getD_some] at hm
  simp only [Circuit.Runs, Circuit.cells, Circuit.parts, List.forall_mem_append, List.forall_mem_flatMap] at r
  exact r.2.2.2 m (w m hm) d hd

/-- **Each clock pin is connected to the pad of the clock**: the two have the same value already for the connections alone. -/
theorem clocked {contents : Contents} : ∀ d ∈ h.circuit.parts contents, ∀ k ∈ d.spec.clockDomains, ∃ w, k = ([.net w], true) ∧
    ∀ env, h.circuit.Wired env → ∀ t, env t w = env t p.clock := by
  have same : ∀ {w}, p.clockFits w = true → ∀ env, h.circuit.Wired env → ∀ t, env t w = env t p.clock := fun {w} f env hw t => by
    have := congrArg (evalBit env t) (sameBit_eq f)
    simpa only [eval_origin (h.last_right hw), eval_net] using this
  have r := read_from h.read_circuit h.logic_kind
  simp only [Circuit.parts, List.forall_mem_append, List.forall_mem_flatMap]
  refine ⟨fun d hd k hk => ?_, fun m hm d hd k hk => ?_⟩
  · obtain ⟨b, hb, x, e, hx⟩ := r.1 d hd
    by_cases kind : b.kind = n!"PLC2"
    · obtain ⟨i, hi, hx⟩ := ((logic_read kind e).1 d).mp hx
      have parts := h.kinds
      simp only [kindsFit, Bool.and_eq_true, Nat.ble_eq] at parts
      obtain ⟨j, hj, mem⟩ := cut_all parts.1.1 hb
      have f := h.clocks j hj
      simp only [clocksFit, List.all_eq_true] at f
      have f := f b mem
      simp only [kind, Nat.beq_refl, List.all_eq_true] at f
      obtain ⟨w, hw, rfl⟩ := slice_clocks d hx k hk
      exact ⟨w, rfl, same (f i (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) w hw)⟩
    · simp [read_logic kind e] at hx
  · obtain ⟨b, hb, ms, e, hx⟩ := r.2 m hm
    have f := h.memoryClocks
    simp only [memoryClocksFit, memories, List.all_eq_true, List.mem_flatMap] at f
    have f := f m ⟨b, hb, by rwa [e]⟩
    obtain ⟨w, hw, rfl⟩ := memory_clocks d hd k hk
    exact ⟨w, rfl, same (f w hw)⟩

/-- **The pads of the outputs are switched on.**  The wire that switches a pad off is 4 after the one of its value. -/
theorem drives (w : h.circuit.Wired env) : ∀ a ∈ p.pads, a.2.1 = .output → ∀ x ∈ a.2.2, ∀ t, env t (x + 4) = false := by
  intro a ha o x hx t
  have f := h.ports
  simp only [portsFit, Bool.and_eq_true, Nat.beq_eq, List.all_eq_true] at f
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
  have f := f.2 (p.pads[j], chip.logic.ports[j]'(by omega)) (List.mem_iff_getElem.mpr ⟨j, by simp [← f.1, hj], by simp⟩)
  simp only [portFits, o, Bool.and_eq_true, List.all_eq_true] at f
  rw [← eval_net (env := env), ← eval_origin (h.last_right w), sameBit_eq (f.2 x hx)]
  rfl

/-- The pads have the values of the ports of the netlist. -/
theorem port {contents : Contents} (r : h.circuit.Runs contents env) (name : String) (n t : Nat) :
    p.shell.portSig env name n t = chip.logic.shell.portSig (onNetlist env p.wires) name n t := by
  have f := h.ports
  simp only [portsFit, Bool.and_eq_true, Nat.beq_eq] at f
  obtain ⟨len, f⟩ := f
  have right := (h.good r).right
  simp only [YosysModule.portSig, YosysModule.portBits, YosysModule.findPort?, shell, AtomicActions.Ecp5.Netlist.shell]
  generalize p.pads = l at len f
  generalize chip.logic.ports = m at len f
  induction l generalizing m with
  | nil => cases m <;> simp_all [evalBitsW]
  | cons a l ih =>
    cases m with
    | nil => simp at len
    | cons b m =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, List.length_cons, Nat.add_right_cancel_iff] at f len
      have f' := f.1
      simp only [portFits, Bool.and_eq_true, decide_eq_true_eq] at f'
      simp only [List.map_cons, List.find?_cons, f'.1.1.1]
      split
      · simp only [Option.map_some, Option.getD_some]
        rw [evalBitsW, evalBitsW, rowOf_eval, (pins_sound right f'.1.2 t).2.1]
      · exact ih m len f.2

/-- **Seen from its pads, the chip refines its netlist.** -/
theorem refines {V : Type} (i : AtomicActions.Lowering.Pinout V) :
    { AtomicActions.Lowering.circuit p.shell i with init_state := h.circuit.Runs (contentsOf p.numbers chip.blocks) } ⊑_sync
      { AtomicActions.Lowering.circuit chip.logic.shell i with init_state := chip.valid } :=
  AtomicActions.Lowering.circuit_refines fun env r => ⟨_, h.valid r, funext fun t => congrArg i.read (funext fun n => funext fun w => h.port r n w t)⟩

end Placement.Checked

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.Placement.Checked.reads
#print axioms Graphiti.Ecp5.Placement.Checked.valid
#print axioms Graphiti.Ecp5.Placement.Checked.clocked
#print axioms Graphiti.Ecp5.Placement.Checked.drives
#print axioms Graphiti.Ecp5.Placement.Checked.refines
