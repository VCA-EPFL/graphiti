/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.PlacedChip
import Graphiti.Projects.AtomicActions.Lowering.Ranked

/-!
# A placed and routed chip has executions

Without this, what is proved about all runs of the text of a chip could hold because there are none.  `ranks` is a table with a number for each wire: what drives
a wire has a lower number.  It is a proposal, and `Placement.Live` is what the kernel checks, tile by tile:

- the number of a wire is higher than the numbers of what drives it, so the chip has no loop of gates;
- the table of connections (`Placement.last`) has all of them, and none to an output of a slice, so no wire is driven twice.

`Live.runs`: then the circuit of the chip has a run, for all contents of its memories and for all that is connected to its pads.  Block memories
that one side writes and the other one reads (`Form.two`) are not covered.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json
open AtomicActions.Lowering (Nets Ranked outs shapes reg? netOf ranked_reactive)

/-! ## Where the connections of a circuit come from -/

/-- The cell for an entry of a table. -/
def routing (a : Wire × Nat) : Cell :=
  match a.2 with
  | n + 3 => arc a.1 n
  | 2 => tie a.1 true
  | _ => tie a.1 false

theorem routing_cells {c : Circuit} : c.arcs.map (fun a => arc a.1 a.2) ++ c.constants.map (fun a => tie a.1 a.2) = c.entries.map routing := by
  simp only [Circuit.entries, List.map_append, List.map_map]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  obtain ⟨w, b⟩ := a
  cases b <;> rfl

variable {dev : Device}

theorem add_entries {l : List Block} {c c' : Circuit} (h : dev.add c l = some c') :
    (∀ x ∈ c'.entries, x ∈ c.entries ∨ ∃ b ∈ l, ∃ d, b.read dev = some d ∧ x ∈ d.entries) ∧
      ∀ x ∈ c'.inits, x ∈ c.inits ∨ ∃ b ∈ l, ∃ d, b.read dev = some d ∧ x ∈ d.inits := by
  induction l generalizing c with
  | nil => simp only [Device.add, Option.some.injEq] at h; subst h; exact ⟨fun x hx => .inl hx, fun x hx => .inl hx⟩
  | cons b l ih =>
    simp only [Device.add, Option.bind_eq_some_iff] at h
    obtain ⟨d, e, h⟩ := h
    obtain ⟨f, g⟩ := ih h
    have split : ∀ x ∈ (d.append c).entries, x ∈ d.entries ∨ x ∈ c.entries := fun x hx => by
      simp only [Circuit.entries, Circuit.constants, Circuit.append, List.map_append, List.mem_append] at hx ⊢
      grind
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · have := f x hx
      have := split x
      simp only [List.mem_cons]
      grind
    · have := g x hx
      simp only [Circuit.append, List.mem_append, List.mem_cons] at this ⊢
      grind

theorem memories_entries {l : List Block} {c c' : Circuit} (h : c.withMemories l = some c') : c'.entries = c.entries ∧ c'.inits = c.inits := by
  induction l generalizing c with
  | nil => simp only [Circuit.withMemories, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | cons b l ih =>
    simp only [Circuit.withMemories, Option.bind_eq_some_iff] at h
    obtain ⟨m, e, h⟩ := h
    have := ih h
    exact this

theorem read_entries {l : Layout} {c : Circuit} (h : dev.read l = some c) :
    (∀ x ∈ c.entries, x ∈ ({ arcs := dev.buffers } : Circuit).entries ∨ ∃ b ∈ l.others ++ l.logic.toList, ∃ d, b.read dev = some d ∧ x ∈ d.entries) ∧
      ∀ x ∈ c.inits, ∃ b ∈ l.others ++ l.logic.toList, ∃ d, b.read dev = some d ∧ x ∈ d.inits := by
  simp only [Device.read, Option.bind_eq_some_iff] at h
  obtain ⟨c₁, h₁, h₂⟩ := h
  obtain ⟨e, i⟩ := memories_entries h₂
  obtain ⟨f, g⟩ := add_entries h₁
  rw [e, i]
  exact ⟨f, fun x hx => by simpa using g x hx⟩

/-- Only logic tiles have registers. -/
theorem read_inits {b : Block} {d : Circuit} (k : b.kind ≠ n!"PLC2") (h : b.read dev = some d) : d.inits = [] := by
  revert h
  unfold Block.read
  simp only [k, ite_false]
  repeat' split
  all_goals simp only [Option.map_eq_some_iff, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq, Option.pure_def, reduceCtorEq, false_implies]
  all_goals grind

/-! ## What the kernel computes -/

/-- The bit has a lower rank than `r`. -/
def below (R : Table) (r : Nat) : Bit → Bool
  | .net n => Nat.blt (R.read n) r
  | .zero | .one => true
  | _ => false

/-- The entry is in the table `T`, and it goes up. -/
def entryLive (T R : Table) (a : Wire × Nat) : Bool :=
  (T.read a.1).beq a.2 && match a.2 with
    | n + 3 => now! (R.read a.1) fun r => below R r (.net n)
    | _ => true

/-- The inputs of a gate have lower ranks than its output. -/
def gateLive (R : Table) (c : Cell) : Bool :=
  match c.spec with
  | .lut _ _ a [.net y] => now! (R.read y) fun r => a.all (below R r)
  | .mem _ _ _ _ _ _ [rp] => match rp.dataBits with
    | [.net y] => now! (R.read y) fun r => rp.addrBits.all (below R r)
    | _ => false
  | _ => true

/-- Nothing is written in the page `p` for the wires from `a` on. -/
def unused (p a l : Nat) : Bool := ((p >>> (32 * a + 64)) % 2 ^ (32 * l)).beq 0

/-- Nothing else drives the outputs of the slices of the tile `q`. -/
def pageLive (T : Table) (q : Nat) : Bool :=
  match T.get q with
  | some p => unused p 48 24 && unused p 84 4 && unused p 92 20
  | none => true

theorem unused_slot {p a l n : Nat} (h : unused p a l = true) (hn : a ≤ n) (hl : n < a + l) : slot p n = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have := congrArg (·.testBit (32 * (n - a) + i)) (Nat.eq_of_beq_eq_true h)
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit] at this
  rw [slot_bit, Nat.zero_testBit]
  by_cases hi : i < 32
  · have lt : 32 * (n - a) + i < 32 * l := by omega
    simpa [lt, hi, show 32 * a + 64 + (32 * (n - a) + i) = 32 * n + 64 + i by omega] using this
  · simp [hi]

/-! ## The outputs of a slice -/

@[simp] theorem outs_lut {t : Nat} {l : List Bit} {y : Wire} : outs (lut t l y) = [.net y] := rfl

@[simp] theorem outs_memory {h : Half} {w : Enable} {o i : Wire} : outs (h.memory w o i) = [.net (outF o i)] := rfl

@[simp] theorem outs_reg {r : Reg} {en : Enable} {o k i : Wire} : outs (r.cell en o k i) = [.net (outQ o i)] := rfl

/-- The numbers of these outputs in the tile, for the slice `k`. -/
def Inner (k n : Nat) : Prop :=
  48 ≤ n ∧ n < 72 ∧ n % 8 / 2 = k ∨ n = 84 + k ∨ 92 ≤ n ∧ n < 108 ∧ (n - 92) % 8 / 2 = k ∨ n = 108 + k

/-- All of them. -/
def Slice.drives (s : Slice) (o k : Wire) : List Wire :=
  (match s.mode with
    | .logic | .memory => [outF o (2 * k), outF o (2 * k + 1)]
    | .carry => [insideP o (2 * k), insideG o (2 * k), outF o (2 * k), carryMid o k, insideP o (2 * k + 1), insideG o (2 * k + 1), outF o (2 * k + 1), carryOut o k]
    | .other => []) ++
  [outX o (2 * k), outX o (2 * k + 1)] ++ s.lo.reg.toList.map (fun _ => outQ o (2 * k)) ++ s.hi.reg.toList.map fun _ => outQ o (2 * k + 1)

theorem slice_outs {s : Slice} {o k : Nat} : (s.cells o k).flatMap outs = (s.drives o k).map .net := by
  obtain ⟨mode, ⟨_, _, _, r⟩, ⟨_, _, _, r'⟩, e, w⟩ := s
  cases mode <;> cases r <;> cases r' <;> rfl

theorem drives_apart {s : Slice} {o k : Nat} (hk : k < 4) : (s.drives o k).Nodup ∧ ∀ w ∈ s.drives o k, o ≤ w ∧ Inner k (w - o) := by
  obtain ⟨mode, ⟨_, _, _, r⟩, ⟨_, _, _, r'⟩, e, w⟩ := s
  have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl | rfl <;> cases mode <;> cases r <;> cases r' <;>
    simp [Slice.drives, outF, outX, outQ, insideP, insideG, carryMid, carryOut, Inner, Nat.add_assoc]

theorem below_lower {R : Table} {r n : Nat} {b : Bit} (h : below R r b = true) (e : netOf b = some n) : R.read n < r := by
  cases b <;> simp_all [below, netOf, Nat.blt_eq]

theorem lut_ranked {R : Table} {t : Nat} {l : List Bit} {y : Wire} (h : gateLive R (lut t l y) = true) : Ranked R.read (lut t l y) := by
  simp only [gateLive, lut, now!_eq, List.all_eq_true] at h
  refine ⟨rfl, by simp [shapes, lut, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?], fun d hd => ?_, fun r hr => by simp [lut, reg?] at hr⟩
  obtain rfl : d = ⟨1, [.net y], l⟩ := by simpa [shapes, lut, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?, AtomicActions.Lowering.Driver.shape] using hd
  exact ⟨rfl, y, rfl, fun b hb n e => below_lower (h b hb) e⟩

theorem memory_ranked {R : Table} {h : Half} {w : Enable} {o i : Wire} (g : gateLive R (h.memory w o i) = true) : Ranked R.read (h.memory w o i) := by
  simp only [gateLive, Half.memory, now!_eq, List.all_eq_true] at g
  refine ⟨rfl, by simp [shapes, Half.memory, AtomicActions.Lowering.now], fun d hd => ?_, fun r hr => by simp [Half.memory, reg?] at hr⟩
  obtain rfl : d = ⟨1, [.net (outF o i)], [3, 1, 2, 0].map fun j => (h.ins o i).getD j .zero⟩ := by
    simpa [shapes, Half.memory, AtomicActions.Lowering.now, AtomicActions.Lowering.Driver.shape] using hd
  exact ⟨rfl, _, rfl, fun b hb n e => below_lower (g b hb) e⟩

theorem reg_ranked {rank : Nat → Nat} {r : Reg} {en : Enable} {o k i : Wire} : Ranked rank (r.cell en o k i) :=
  ⟨rfl, by simp [shapes, Reg.cell, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?],
    fun d hd => by simp [shapes, Reg.cell, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?] at hd,
    fun r hr => by simp only [Reg.cell, reg?, Option.some.injEq] at hr; subst hr; simp⟩

theorem latch_ranked {rank : Nat → Nat} {s : Side} {word : List Wire} (h : s.out.Nodup) : Ranked rank (Memory.latch s word) :=
  ⟨rfl, by simp [shapes, Memory.latch, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?],
    fun d hd => by simp [shapes, Memory.latch, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?] at hd,
    fun r hr => by
      simp only [Memory.latch, reg?, Option.some.injEq] at hr
      subst hr
      exact ⟨by simp, h.map fun _ _ e => by simpa using e, by simp⟩⟩

theorem unknown_ranked {rank : Nat → Nat} {a : Side} {i : Wire} : Ranked rank (Memory.unknown a i) :=
  ⟨rfl, by simp [shapes, Memory.unknown, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?],
    fun d hd => by simp [shapes, Memory.unknown, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?] at hd,
    fun r hr => by
      simp only [Memory.unknown, reg?, Option.some.injEq] at hr
      subst hr
      exact ⟨by simp, List.nodup_range.map fun _ _ e => by simpa using e, by simp⟩⟩

theorem slice_ranked {R : Table} {s : Slice} {o k : Nat} {c : Cell} (h : c ∈ s.cells o k) (g : gateLive R c = true) : Ranked R.read c := by
  have forms : (∃ t l y, c = lut t l y) ∨ (∃ h w i, c = Half.memory h w o i) ∨ ∃ r en i, c = Reg.cell r en o k i := by
    simp only [Slice.cells, widen, choose, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at h
    unfold Slice.compute Half.logic Half.carry at h
    split at h <;> grind
  rcases forms with ⟨t, l, y, rfl⟩ | ⟨h, w, i, rfl⟩ | ⟨r, en, i, rfl⟩
  exacts [lut_ranked g, memory_ranked g, reg_ranked]

/-! ## Block memories -/

namespace Memory

def width (m : Memory) : Nat := match m.form with | .one => 18 | .bytes => 9 | .nibbles => 4 | _ => 36

/-- The wires with the word that was read last. -/
def word (m : Memory) : List Wire :=
  match m.form with
  | .one => if m.registers then (List.range 18).map (m.inside + 2 + ·) else m.a.out
  | .bytes => if m.registers then (List.range 9).map (m.inside + ·) else m.b.out.take 9
  | .nibbles => (List.range 4).map (m.inside + 10 + ·)
  | _ => (if m.registers then (List.range 18).map (m.inside + ·) else m.a.out) ++ if m.registers then (List.range 18).map (m.inside + 18 + ·) else m.b.out

/-- The cells around the memory: the enables, and the output registers. -/
def around (m : Memory) : List Cell :=
  match m.form with
  | .one => (((List.range 2).map (m.inside + ·)).zip m.a.addr).map (fun w => lut 0b10000000 [.net m.a.enable, .net m.a.write, .net w.2] w.1) ++
      if m.registers then [latch m.a m.word] else []
  | .bytes => if m.registers then [latch { m.b with out := m.b.out.take 9 } m.word] else []
  | .nibbles => let shown := if m.registers then (List.range 4).map (m.inside + 14 + ·) else m.a.out.take 4
    [lut 0b00001000 [.net m.a.enable, .net m.a.write, .net (m.a.select.getD 0 0)] m.inside, unknown m.a m.inside] ++
      ((List.range 4).map fun n => choose (m.inside + 10 + n) (m.inside + 2 + n) (m.inside + 1) (shown.getD n 0)) ++
      if m.registers then [latch { m.a with out := m.a.out.take 4 } shown] else []
  | _ => if m.registers then [latch m.a ((List.range 18).map (m.inside + ·)), latch m.b ((List.range 18).map (m.inside + 18 + ·))] else []

/-- What the memory itself is connected to. -/
def places (m : Memory) : Nat := match m.form with | .one => 1024 | .bytes => 2048 | .nibbles => 4096 | _ => 512
def digits (m : Memory) : Nat := match m.form with | .one => 10 | .bytes => 11 | .nibbles => 12 | _ => 9
def groups (m : Memory) : Nat := match m.form with | .one => 2 | .bytes => 1 | _ => 4
def writer (m : Memory) : List MemWrPort :=
  match m.form with
  | .one => [port m.a.clk (m.a.addr.drop 4) m.a.data (lanes ((List.range 2).map (m.inside + ·)))]
  | .nibbles => [port m.a.clk (m.a.addr.drop 2) (m.a.data.take 4) (List.replicate 4 (.net m.inside))]
  | _ => []
def source (m : Memory) : Side := match m.form with | .one | .nibbles => m.a | _ => m.b
def row (m : Memory) : List Wire := match m.form with | .one => m.a.addr.drop 4 | .bytes => m.b.addr.drop 3 | .nibbles => m.a.addr.drop 2 | _ => m.b.addr.drop 5

/-- What it holds at first, as a list for the cell. -/
def first (contents : Contents) (m : Memory) : List (Nat × Nat × Bool) :=
  match m.form with | .nibbles => smallStart (contents m.number) | _ => start (contents m.number) m.groups m.places

def core (contents : Contents) (m : Memory) : Cell :=
  ⟨"", .mem m.width m.places 0 m.digits (m.first contents) m.writer [reader m.source.clk m.source.enable m.row m.word]⟩

theorem cells_core {contents : Contents} {m : Memory} (h : m.form ≠ .two) : ∀ c ∈ m.cells contents, c ∈ m.around ∨ c = m.core contents := by
  obtain ⟨form, a, b, i, n, r⟩ := m
  cases form
  case nibbles =>
    intro c hc
    simp only [cells, nibbles, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc
    simp only [around, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    rcases hc with ((hc | hc | hc) | hc) | hc
    exacts [.inl (.inl (.inl (.inl hc))), .inl (.inl (.inl (.inr hc))), .inr hc, .inl (.inl (.inr hc)), .inl (.inr hc)]
  all_goals cases r <;>
    simp_all [cells, one, fixed, bytes, around, core, first, word, width, places, digits, groups, writer, source, row, or_comm, or_assoc]

/-- What a memory contains, and the word that was read last. -/
abbrev State := (Nat → Nat → Bool) × (Nat → Bool)

def array (w : Nat) (f : Nat → Nat → Bool) : MemArray w := fun a => BitVec.ofFnLE fun k : Fin w => f a k

theorem array_bits {w : Nat} (x : MemArray w) : array w (fun a k => (x a).getLsbD k) = x := by
  funext a
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  simp [array, hk]

def begin (contents : Contents) (m : Memory) : State :=
  (fun a k => match m.form with
    | .nibbles => contents m.number (a / 2) (4 * (a % 2) + k)
    | _ => contents m.number (m.groups * a + k / 9) (k % 9), fun _ => false)

def next (m : Memory) (s : State) (σ : Nets) : State :=
  let x := array m.width s.1
  (fun a k => (applyMemWrites 0 m.places m.width m.digits (fun _ => σ) 0 m.writer x a).getLsbD k,
    if σ m.source.enable then fun k => (x (σ.eval m.digits (m.row.map .net)).toNat).getLsbD k else s.2)

/-- **A run of these states is a run of the memory.** -/
theorem core_valid {contents : Contents} {m : Memory} {env : NetEnv} {s : Nat → State} (h₀ : s 0 = m.begin contents) (step : ∀ t, s (t + 1) = m.next (s t) (env t))
    (shows : ∀ t, evalBitsW env t m.width (m.word.map .net) = BitVec.ofFnLE fun k : Fin m.width => (s t).2 k) : cellValid env (m.core contents) := by
  have contained : ∀ t, array m.width (s (t + 1)).1 = applyMemWrites 0 m.places m.width m.digits env t m.writer (array m.width (s t).1) := fun t => by
    rw [step, AtomicActions.Lowering.applyMemWrites_env]
    exact array_bits _
  refine ⟨fun t => array m.width (s t).1, ?_, contained, ?_⟩
  · have words : m.form ≠ .nibbles → m.width = 9 * m.groups := by unfold width groups; split <;> simp_all
    have small : m.form = .nibbles → m.width = 4 := fun e => by simp [width, e]
    unfold first
    split <;> simp only [start, smallStart, List.mem_flatMap, List.mem_map, List.mem_range, forall_exists_index, and_imp] <;> rintro _ a ha i hi rfl <;>
      simp_all [begin, array]
  · simp only [List.mem_singleton, forall_eq, memReadPortValid, reader, ite_true, List.not_mem_nil, false_implies, implies_true, true_and, readPortMemView,
      List.all_cons, List.all_nil, Bool.not_false, Bool.and_true, Bool.false_eq_true, ite_false]
    intro t
    have on : ∀ b : Bit, (evalBitsW env t 1 [b] == 1#1) = evalBit env t b := fun b => by rw [evalBitsW_singleton]; cases evalBit env t b <;> rfl
    simp only [on, shows, step t, next, eval_net, show evalBit env t .zero = false from rfl, Bool.false_eq_true, ite_false]
    rw [AtomicActions.Lowering.evalBitsW_eq_eval]
    split
    · apply BitVec.eq_of_getLsbD_eq
      intro k hk
      simp [hk]
    · rfl

end Memory

/-! ## The check -/

/-- The keys of a book go up from `lo` to `hi`, and they are what `f` says. -/
def Book.tidy {α : Type} (f : α → Nat) (lo hi : Nat) : Book α → Bool
  | leaf => true
  | node l n p r => n.beq (f p) && lo.ble n && n.blt hi && l.tidy f lo n && r.tidy f (n + 1) hi

theorem Book.tidy_get {α : Type} {f : α → Nat} {b : Book α} {lo hi : Nat} (h : b.tidy f lo hi = true) : ∀ p ∈ b.toList, b.get (f p) = some p ∧ lo ≤ f p ∧ f p < hi := by
  induction b generalizing lo hi with
  | leaf => simp [toList]
  | node l n p r hl hr =>
    simp only [tidy, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.blt_eq] at h
    obtain ⟨⟨⟨⟨e, a⟩, b⟩, h₁⟩, h₂⟩ := h
    intro x hx
    have no : f x ≠ n → n.beq (f x) = false := fun h => Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e).symm
    have below : f x < n → n.ble (f x) = false := fun h => Bool.eq_false_iff.mpr fun e => by have := Nat.le_of_ble_eq_true e; omega
    simp only [toList, List.mem_append, List.mem_cons] at hx
    unfold get
    rcases hx with hx | rfl | hx
    · obtain ⟨g, i, j⟩ := hl h₁ x hx
      rw [no (by omega), below (by omega)]
      exact ⟨g, i, by omega⟩
    · simp [← e, a, b]
    · obtain ⟨g, i, j⟩ := hr h₂ x hx
      rw [no (by omega), Nat.ble_eq_true_of_le (by omega)]
      exact ⟨g, by omega, j⟩

namespace Placement

variable (p : Placement) (R : Table)

/-- The table has all connections of the tile, and the ranks go up. -/
def tileLive (b : Block) : Bool :=
  match b.read p.device with
  | none => false
  | some d => d.entries.all (entryLive p.last R) && match b.kind.beq n!"PLC2" with
    | true => pageLive p.last b.page && [0, 1, 2, 3].all fun k => ((b.text.slice k).cells (512 * b.page) k).all (gateLive R)
    | false => true

def startLive : Bool := ({ arcs := p.device.buffers } : Circuit).entries.all (entryLive p.last R)

def tilesLive (i : Nat) : Bool := (cut p.size i p.tiles).all (p.tileLive R)

def booksLive : Bool := p.layout.logic.tidy Block.page 0 (2 ^ 16) && p.layout.others.all fun b => !b.kind.beq n!"PLC2"

/-- The wires of the pads that are inputs. -/
def inputs : List (String × List Wire) := p.pads.filterMap fun a => match a.2.1 with | .input => some (a.1, a.2.2) | _ => none

/-- The name of a memory. -/
def called (m : Memory) : String := "memory " ++ toString m.number

/-- All that the block memories and the pads drive. -/
def sources : List Bit := (p.memories.flatMap Memory.around).flatMap outs ++ (p.memories.flatMap Memory.word ++ p.inputs.flatMap Prod.snd).map .net

def memoriesLive : Bool :=
  p.memories.all (fun m => (match m.form with | .two => false | _ => true) && m.word.length.beq m.width && m.around.all (gateLive R) && decide m.a.out.Nodup && decide m.b.out.Nodup) &&
    decide (p.memories.map called ++ p.inputs.map Prod.fst).Nodup && decide p.sources.Nodup &&
      p.sources.all fun | .net w => (p.last.read w).beq 0 && (p.layout.logic.get (w / 512)).isNone | _ => false

/-- **What the kernel checks.** -/
structure Live : Prop where
  start : p.startLive R = true
  tiles : ∀ i < p.parts, p.tilesLive R i = true
  books : p.booksLive = true
  memories : p.memoriesLive R = true

/-! ## Nothing is driven twice -/

theorem one_owner {α β : Type} {f : α → List β} {l : List α} (h : (l.flatMap f).Nodup) {a b : α} (ha : a ∈ l) (hb : b ∈ l) {x : β} (i : x ∈ f a) (j : x ∈ f b) : a = b := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    simp only [List.flatMap_cons, List.nodup_append, List.mem_flatMap] at h
    grind

variable {p R} {chip : AtomicActions.Ecp5.Chip} (h : p.Checked chip) (l : p.Live R)
include h l

/-- Each entry is in the table. -/
theorem Live.entries : ∀ x ∈ h.circuit.entries, entryLive p.last R x = true ∧ x.2 ≠ 0 := by
  intro x hx
  refine ⟨?_, ?_⟩
  · rcases (read_entries h.read_circuit).1 x hx with hx | ⟨b, hb, d, e, hx⟩
    · exact List.all_eq_true.mp l.start x hx
    · have k := h.kinds
      simp only [kindsFit, Bool.and_eq_true, Nat.ble_eq] at k
      obtain ⟨i, hi, m⟩ := cut_all k.1.1 hb
      have := List.all_eq_true.mp (l.tiles i hi) b m
      simp only [tileLive, e, Bool.and_eq_true, List.all_eq_true] at this
      exact this.1 x hx
  · simp only [Circuit.entries, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨a, -, rfl⟩ | ⟨⟨w, b⟩, -, rfl⟩
    · simp
    · cases b <;> simp

/-- A cell of the logic is in a slice. -/
theorem Live.slice : ∀ c ∈ h.circuit.logic, gateLive R c = true ∧ ∃ b, b ∈ p.layout.logic.toList ∧ p.layout.logic.get b.page = some b ∧ pageLive p.last b.page = true ∧
    ∃ k < 4, c ∈ (b.text.slice k).cells (512 * b.page) k := by
  intro c hc
  obtain ⟨b, hb, d, e, hx⟩ := (read_from h.read_circuit h.logic_kind).1 c hc
  have books := l.books
  simp only [booksLive, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true'] at books
  have kind : b.kind = n!"PLC2" := by
    by_contra n
    simp [read_logic n e] at hx
  have mem : b ∈ p.layout.logic.toList := by
    rcases List.mem_append.mp hb with o | o
    · have := books.2 b o
      simp [kind] at this
    · exact o
  have k := h.kinds
  simp only [kindsFit, Bool.and_eq_true, Nat.ble_eq] at k
  obtain ⟨i, hi, m⟩ := cut_all k.1.1 hb
  have live := List.all_eq_true.mp (l.tiles i hi) b m
  simp only [tileLive, e, kind, Nat.beq_refl, Bool.and_eq_true, List.all_eq_true] at live
  obtain ⟨j, hj, hx⟩ := ((logic_read kind e).1 c).mp hx
  exact ⟨live.2.2 j (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) c hx, b, mem, (Book.tidy_get books.1 b mem).1, live.2.1, j, hj, hx⟩

omit l in
/-- The first value of a register belongs to a register. -/
theorem Live.inits : ∀ i ∈ h.circuit.inits, ∃ (r : Reg) (en : Enable) (o k n : Wire), r.cell en o k n ∈ h.circuit.logic ∧ i = (outQ o n, r.set) := by
  intro i hi
  obtain ⟨b, hb, d, e, hx⟩ := (read_entries h.read_circuit).2 i hi
  have kind : b.kind = n!"PLC2" := by
    by_contra n
    simp [read_inits n e] at hx
  have r := logic_read kind e
  obtain ⟨k, hk, hx⟩ := (r.2 i).mp hx
  obtain ⟨x, reg, rfl⟩ := List.mem_map.mp hx
  obtain ⟨d', e', w⟩ := (read_within h.read_circuit h.logic_kind).2.1 b hb
  obtain rfl : d = d' := by simpa [e] using e'
  exact ⟨x.2, _, _, k, x.1, w.logic _ ((r.1 _).mpr ⟨k, hk, List.mem_append_right _ (List.mem_map_of_mem reg)⟩), rfl⟩

omit h l in
theorem inner_place {q n k : Nat} (i : Inner k n) (hk : k < 4) : (512 * q + n) / 512 = q ∧ (512 * q + n) % 512 = n := by
  unfold Inner at i
  omega

omit h l in
theorem page_unused {T : Table} {q n k : Nat} (h : pageLive T q = true) (hk : k < 4) (i : Inner k n) : T.read (512 * q + n) = 0 := by
  unfold Table.read
  rw [now!_eq, (inner_place i hk).1, (inner_place i hk).2]
  unfold pageLive at h
  cases e : Book.get T q with
  | none => rfl
  | some x =>
    simp only [e, Bool.and_eq_true] at h
    obtain ⟨⟨a, b⟩, c⟩ := h
    unfold Inner at i
    have : 48 ≤ n ∧ n < 48 + 24 ∨ 84 ≤ n ∧ n < 84 + 4 ∨ 92 ≤ n ∧ n < 92 + 20 := by omega
    rcases this with i | i | i
    exacts [unused_slot a i.1 i.2, unused_slot b i.1 i.2, unused_slot c i.1 i.2]

/-- The cells of the chip, without the inside of the block memories. -/
def gates (p : Placement) (c : Circuit) : List Cell := c.entries.map routing ++ c.logic ++ p.memories.flatMap Memory.around

theorem Live.ranked : ∀ c ∈ p.gates h.circuit, Ranked R.read c := by
  intro c hc
  simp only [gates, List.mem_append, List.mem_map, List.mem_flatMap] at hc
  rcases hc with (⟨⟨w, v⟩, hx, rfl⟩ | hc) | ⟨m, hm, hc⟩
  · have := (l.entries h _ hx).1
    simp only [entryLive, Bool.and_eq_true] at this
    unfold routing
    split <;> refine lut_ranked ?_ <;> simp_all [gateLive, lut]
  · obtain ⟨g, b, -, -, -, k, -, hc⟩ := l.slice h c hc
    exact slice_ranked hc g
  · have := l.memories
    simp only [memoriesLive, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at this
    obtain ⟨⟨⟨⟨-, -⟩, g⟩, a⟩, b⟩ := this.1.1.1 m hm
    have g := g c hc
    unfold Memory.around at hc
    split at hc <;> split at hc <;> simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at hc
    rotate_left 2
    · obtain rfl := hc
      exact latch_ranked (b.sublist (List.take_sublist ..))
    · rcases hc with ((rfl | rfl) | ⟨x, -, rfl⟩) | rfl
      exacts [lut_ranked g, unknown_ranked, lut_ranked g, latch_ranked (a.sublist (List.take_sublist ..))]
    · rcases hc with (rfl | rfl) | ⟨x, -, rfl⟩
      exacts [lut_ranked g, unknown_ranked, lut_ranked g]
    rotate_left
    · rcases hc with ⟨x, -, rfl⟩ | rfl
      exacts [lut_ranked g, latch_ranked a]
    · obtain ⟨x, -, rfl⟩ := hc
      exact lut_ranked g
    · rcases hc with rfl | rfl
      exacts [latch_ranked a, latch_ranked b]

/-- What drives a wire. -/
theorem Live.driver : ∀ c ∈ p.gates h.circuit, ∀ b ∈ outs c, ∃ w, b = .net w ∧ (
    (∃ x, c = routing x ∧ x.1 = w ∧ p.last.read w = x.2 ∧ x.2 ≠ 0) ∨
    (p.last.read w = 0 ∧ ∃ b, p.layout.logic.get (w / 512) = some b ∧ ∃ k < 4, Inner k (w % 512) ∧ c ∈ (b.text.slice k).cells (512 * (w / 512)) k) ∨
    p.last.read w = 0 ∧ p.layout.logic.get (w / 512) = none ∧ c ∈ p.memories.flatMap Memory.around) := by
  intro c hc b hb
  simp only [gates, List.mem_append, List.mem_map] at hc
  rcases hc with (⟨x, hx, rfl⟩ | hc) | hc
  · obtain ⟨e, n⟩ := l.entries h x hx
    simp only [entryLive, Bool.and_eq_true] at e
    have : outs (routing x) = [.net x.1] := by unfold routing; split <;> rfl
    exact ⟨x.1, by simpa [this] using hb, .inl ⟨x, rfl, rfl, Nat.eq_of_beq_eq_true e.1, n⟩⟩
  · obtain ⟨-, b', -, e, live, k, hk, hc⟩ := l.slice h c hc
    have := List.mem_flatMap.mpr ⟨c, hc, hb⟩
    rw [slice_outs, List.mem_map] at this
    obtain ⟨w, hw, rfl⟩ := this
    obtain ⟨le, i⟩ := (drives_apart hk).2 w hw
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Nat.add_sub_cancel_left] at i
    have q := inner_place (q := b'.page) i hk
    exact ⟨_, rfl, .inr (.inl ⟨page_unused live hk i, b', by rw [q.1, e], k, hk, by rwa [q.2], by rwa [q.1]⟩)⟩
  · have := l.memories
    simp only [memoriesLive, Bool.and_eq_true, List.all_eq_true] at this
    have := this.2 b (List.mem_append_left _ (List.mem_flatMap.mpr ⟨c, hc, hb⟩))
    split at this
    · next w =>
      simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
      exact ⟨w, rfl, .inr (.inr ⟨Nat.eq_of_beq_eq_true this.1, this.2, hc⟩)⟩
    · simp at this

theorem Live.single : ∀ c ∈ p.gates h.circuit, ∀ d ∈ p.gates h.circuit, ∀ b, b ∈ outs c → b ∈ outs d → c = d := by
  intro c hc d hd b i j
  obtain ⟨w, rfl, f⟩ := l.driver h c hc b i
  obtain ⟨w', e, g⟩ := l.driver h d hd _ j
  obtain rfl : w = w' := by simpa using e
  rcases f with ⟨x, rfl, a, r, n⟩ | ⟨r, b, e, k, hk, m, f⟩ | ⟨r, e, f⟩ <;> rcases g with ⟨x', rfl, a', r', n'⟩ | ⟨r', b', e', k', hk', m', g⟩ | ⟨r', e', g⟩
  · rw [show x = x' from Prod.ext (a.trans a'.symm) (r.symm.trans r')]
  · omega
  · omega
  · omega
  · obtain rfl : b = b' := by simpa [e] using e'
    obtain rfl : k = k' := by unfold Inner at m m'; omega
    refine one_owner (l := (b.text.slice k).cells (512 * (w / 512)) k) ?_ f g i j
    rw [slice_outs]
    exact (drives_apart hk).1.map fun _ _ e => by simpa using e
  · simp [e] at e'
  · omega
  · simp [e] at e'
  · have := l.memories
    simp only [memoriesLive, Bool.and_eq_true, decide_eq_true_eq] at this
    exact one_owner (List.nodup_append.mp this.1.2).1 f g i j

/-! ## The runs -/

omit h l in
theorem find_called {α : Type} {f : α → String} {l : List α} (h : (l.map f).Nodup) {a : α} (m : a ∈ l) : (l.find? fun x => f x == f a) = some a := by
  induction l with
  | nil => simp at m
  | cons b l ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map, List.mem_cons, List.find?_cons] at h m ⊢
    grind

/-- **The chip has executions**, for all that is around it: `e` is its state, `out e` are the inputs that it gives in a cycle. -/
theorem Live.runs (contents : Contents) {E : Type} (e₀ : E) (out : E → String → (w : Nat) → BitVec w) (next : E → Nets → E) :
    ∃ (env : NetEnv) (e : Nat → E), h.circuit.Runs contents env ∧ e 0 = e₀ ∧ (∀ t, e (t + 1) = next (e t) (env t)) ∧
      ∀ a ∈ p.inputs, ∀ t, evalBitsW env t a.2.length (a.2.map .net) = out (e t) a.1 a.2.length := by
  have checked := l.memories
  simp only [memoriesLive, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨⟨⟨shape, names⟩, nodup⟩, apart⟩ := checked
  obtain ⟨names, -, other⟩ := List.nodup_append.mp names
  obtain ⟨-, free, twice⟩ := List.nodup_append.mp nodup
  let at' (n : String) := p.memories.find? fun x => called x == n
  have found : ∀ m ∈ p.memories, at' (called m) = some m := fun m hm => find_called names hm
  have absent : ∀ a ∈ p.inputs, at' a.1 = none := fun a ha => by
    simp only [at', List.find?_eq_none, beq_iff_eq]
    exact fun m hm => other _ (List.mem_map_of_mem hm) _ (List.mem_map_of_mem ha)
  let ports := p.memories.map (fun m => (called m, m.word.map Bit.net)) ++ p.inputs.map fun a => (a.1, a.2.map Bit.net)
  have bits : ports.flatMap Prod.snd = (p.memories.flatMap Memory.word ++ p.inputs.flatMap Prod.snd).map Bit.net := by
    simp [ports, List.flatMap_map, List.map_flatMap]
  have nets : ∀ b ∈ ports.flatMap Prod.snd, (∃ n, b = .net n) ∧ ∀ c ∈ p.gates h.circuit, b ∉ outs c := by
    rw [bits]
    intro b hb
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hb
    refine ⟨⟨w, rfl⟩, fun c hc i => ?_⟩
    have := apart _ (List.mem_append_right _ hb)
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at this
    have zero := Nat.eq_of_beq_eq_true this.1
    obtain ⟨w', e, f⟩ := l.driver h c hc _ i
    obtain rfl : w = w' := by simpa using e
    rcases f with ⟨x, -, -, r, n⟩ | ⟨-, b, e, -⟩ | ⟨-, -, f⟩
    · omega
    · simp [this.2] at e
    · exact twice _ (List.mem_flatMap.mpr ⟨c, f, i⟩) _ hb rfl
  have reg : ∀ i ∈ h.circuit.inits, ∃ (r : Reg) (en : Enable) (o k n : Wire), r.cell en o k n ∈ p.gates h.circuit ∧ i = (outQ o n, r.set) := fun i hi => by
    obtain ⟨r, en, o, k, n, m, e⟩ := Live.inits h i hi
    exact ⟨r, en, o, k, n, List.mem_append_left _ (List.mem_append_right _ m), e⟩
  obtain ⟨env, e, first, valid, start, step, inp⟩ := ranked_reactive (ports := ports) (inits := h.circuit.inits) (l.ranked h) (l.single h) (bits ▸ free) nets
    (fun i hi c hc d hd o => by
      obtain ⟨r, en, o', k, n, m, rfl⟩ := reg i hi
      obtain rfl := l.single h c hc _ m (.net (outQ o' n)) (List.mem_append_left _ (List.mem_flatMap.mpr ⟨d, hd, o⟩)) (by simp)
      simp [shapes, Reg.cell, AtomicActions.Lowering.now, AtomicActions.Lowering.gate?] at hd)
    (fun i hi o => by
      obtain ⟨r, en, o', k, n, m, rfl⟩ := reg i hi
      exact (nets _ o).2 _ m (by simp))
    (fun i hi j hj e => by
      obtain ⟨r, en, o, k, n, m, rfl⟩ := reg i hi
      obtain ⟨r', en', o', k', n', m', rfl⟩ := reg j hj
      have := l.single h _ m _ m' (.net (outQ o n)) (by simp) (by simpa using e)
      simp only [Reg.cell, Cell.mk.injEq, CellSpec.sdffe.injEq] at this
      have : r.set = r'.set := by cases h : r.set <;> cases h' : r'.set <;> simp_all
      exact Prod.ext e this)
    (e₀, fun n => (at' n).elim (fun _ _ => false, fun _ => false) (Memory.begin contents))
    (fun e n w => match at' n with
      | some _ => BitVec.ofFnLE fun k : Fin w => (e.2 n).2 k
      | none => out e.1 n w)
    fun e σ => (next e.1 σ, fun n => (at' n).elim (e.2 n) fun m => m.next (e.2 n) σ)
  have inp : ∀ x ∈ ports, ∀ t w, x.2.length = w → evalBitsW env t w x.2 = _ := fun x hx t w len => len ▸ inp x hx t
  refine ⟨env, fun t => (e t).1, ⟨first, ?_⟩, by simp [start], fun t => by simp [step], fun a ha t => ?_⟩
  · simp only [Circuit.cells, Circuit.parts, routing_cells, List.forall_mem_append, List.forall_mem_flatMap]
    refine ⟨fun c hc => valid c (by simp [gates, hc]), fun c hc => valid c (by simp [gates, hc]), fun m hm c hc => ?_⟩
    obtain ⟨b, hb, ms, e', hm⟩ := (read_from h.read_circuit h.logic_kind).2 m hm
    have mem : m ∈ p.memories := List.mem_flatMap.mpr ⟨b, hb, by simpa [e'] using hm⟩
    obtain ⟨⟨⟨⟨form, len⟩, -⟩, -⟩, -⟩ := shape m mem
    rcases Memory.cells_core (by rintro e; simp [e] at form) c hc with hc | rfl
    · exact valid c (List.mem_append_right _ (List.mem_flatMap.mpr ⟨m, mem, hc⟩))
    · refine Memory.core_valid (s := fun t => (e t).2 (called m)) (by simp [start, found m mem]) (fun t => by simp [step, found m mem]) fun t => ?_
      simpa only [found m mem] using inp (called m, m.word.map Bit.net) (List.mem_append_left _ (List.mem_map_of_mem mem)) t m.width
        (by simpa using Nat.eq_of_beq_eq_true len)
  · simpa only [absent a ha] using inp (a.1, a.2.map Bit.net) (List.mem_append_right _ (List.mem_map_of_mem ha)) t a.2.length (by simp)

end Placement

end Graphiti.Ecp5

#print axioms Graphiti.Ecp5.Placement.Live.runs
