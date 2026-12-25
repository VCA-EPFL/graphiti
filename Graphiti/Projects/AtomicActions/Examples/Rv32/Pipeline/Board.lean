/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Pipeline
import Graphiti.Projects.AtomicActions.Examples.Rv32.RegisterFile
import Graphiti.Projects.AtomicActions.Lowering.Line
import Graphiti.Projects.AtomicActions.Lowering.Schedule
import Graphiti.Projects.AtomicActions.Lowering.Slots

/-!
# A circuit for the registers and the writes in flight

The memory of `RegisterFile.lean`, three places for the writes of instructions that ran, and one
for the register that the next instruction to run will write.

`rd` comes last in a cycle: it sees the word that `wr` writes, and the value that `fill` brings.
So an instruction can be decoded in the cycle in which the one before it computes its operand.
-/

namespace Graphiti.AtomicActions.Rv32.Board

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open RegisterFile (view read_view write_view)

structure Wires where
  (wrValid : BitVec 1) (wrReady : BitVec 1) (wrData : Word)
  (fillValid : BitVec 1) (fillReady : BitVec 1) (known : BitVec 1) (fillData : Word)
  (skipValid : BitVec 1) (skipReady : BitVec 1)
  (rdValid : BitVec 1) (rdReady : BitVec 1) (use1 use2 : BitVec 1) (addr1 addr2 dst : BitVec 5)
  (data1 data2 : Word)

/-- An optional value: a bit that says if it is there, and the value. -/
def opt {w : Nat} (b : BitVec 1) (x : BitVec w) : Option (BitVec w) := if b = 1#1 then some x else none

def Wires.issue (v : Wires) : Issue :=
  ((opt v.use1 v.addr1, opt v.use2 v.addr2, v.dst), v.data1, v.data2)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("wr_valid", .input, 1), ("wr_ready", .output, 1),
    ("wr_data", .input, 32), ("fill_valid", .input, 1), ("fill_ready", .output, 1),
    ("fill_known", .input, 1), ("fill_data", .input, 32), ("skip_valid", .input, 1),
    ("skip_ready", .output, 1), ("rd_valid", .output, 1), ("rd_ready", .input, 1),
    ("rd_use1", .input, 1), ("rd_use2", .input, 1), ("rd_addr1", .input, 5),
    ("rd_addr2", .input, 5), ("rd_dst", .input, 5), ("rd_data1", .output, 32),
    ("rd_data2", .output, 32)]
  clock := "clk"
  read r := ⟨r "wr_valid" 1, r "wr_ready" 1, r "wr_data" 32, r "fill_valid" 1, r "fill_ready" 1,
    r "fill_known" 1, r "fill_data" 32, r "skip_valid" 1, r "skip_ready" 1, r "rd_valid" 1,
    r "rd_ready" 1, r "rd_use1" 1, r "rd_use2" 1, r "rd_addr1" 5, r "rd_addr2" 5, r "rd_dst" 5,
    r "rd_data1" 32, r "rd_data2" 32⟩
  ins := [⟨port "x" "wr", Word, Wires.wrValid, Wires.wrReady, Wires.wrData⟩,
    ⟨port "x" "fill", Option Word, Wires.fillValid, Wires.fillReady, fun v => opt v.known v.fillData⟩,
    ⟨port "x" "skip", Unit, Wires.skipValid, Wires.skipReady, fun _ => ()⟩]
  outs := [⟨port "x" "rd", Issue, Wires.rdValid, Wires.rdReady, Wires.issue⟩]

theorem pins_fit : pins.Fits (boardRegs "x") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) :=
  [.inp (port "x" "wr"), .inp (port "x" "fill"), .inp (port "x" "skip"), .out (port "x" "rd")]

def Wires.writes (v : Wires) : Prop := v.wrValid = 1#1 ∧ v.wrReady = 1#1
def Wires.fills (v : Wires) : Prop := v.fillValid = 1#1 ∧ v.fillReady = 1#1
def Wires.skips (v : Wires) : Prop := v.skipValid = 1#1 ∧ v.skipReady = 1#1
def Wires.reads (v : Wires) : Prop := v.rdReady = 1#1 ∧ v.rdValid = 1#1

instance {v : Wires} : Decidable v.writes := by unfold Wires.writes; infer_instance
instance {v : Wires} : Decidable v.fills := by unfold Wires.fills; infer_instance
instance {v : Wires} : Decidable v.skips := by unfold Wires.skips; infer_instance
instance {v : Wires} : Decidable v.reads := by unfold Wires.reads; infer_instance

/-- The memory, the writes in flight, and the register that the next instruction writes. -/
structure Regs where
  mem : BitVec 5 → Word
  q : List (BitVec 38)
  full : BitVec 1
  dst : BitVec 5

/-- A write in flight: the register, then the value with a bit that says if it is known. -/
def writeOf (b : BitVec 38) : Write :=
  (b.extractLsb' 0 5, opt (b.extractLsb' 5 1) (b.extractLsb' 6 32))

/-- The memory after `wr`. -/
def Regs.mem' (r : Regs) (v : Wires) : BitVec 5 → Word :=
  match r.q with
  | b :: _ => if v.writes then
      fun a => if a = (writeOf b).1 then (writeOf b).2.getD v.wrData else r.mem a else r.mem
  | [] => r.mem

/-- The writes in flight, after `wr` and `fill`. -/
def Regs.q' (r : Regs) (v : Wires) : List (BitVec 38) :=
  (if v.writes then r.q.tail else r.q) ++
    if v.fills then [v.fillData ++ (v.known ++ r.dst)] else []

/-- What a read of register `a` sees. -/
def Regs.sees (r : Regs) (v : Wires) (a : BitVec 5) : Option Word :=
  look (fun a => some (readReg (view (r.mem' v)) a)) ((r.q' v).map writeOf) a

def machine : Machine Wires Regs where
  start r := r.q = [] ∧ r.full = 0#1
  wires r v := (v.wrReady = 1#1 → 0 < r.q.length) ∧
    (v.fillReady = 1#1 → r.full = 1#1 ∧ v.skipValid = 0#1) ∧ (v.skipReady = 1#1 → r.full = 1#1) ∧
    (v.rdValid = 1#1 → (r.full = 1#1 → v.fills ∨ v.skips) ∧
      (v.use1 = 1#1 → r.sees v v.addr1 = some v.data1) ∧
      (v.use2 = 1#1 → r.sees v v.addr2 = some v.data2))
  next r v := {
    mem := r.mem' v
    q := r.q' v
    full := if v.reads then 1#1 else if v.fills ∨ v.skips then 0#1 else r.full
    dst := if v.reads then v.dst else r.dst }

theorem writeOf_append {x : Word} {k : BitVec 1} {d : BitVec 5} :
    writeOf (x ++ (k ++ d)) = (d, opt k x) := by
  have h₁ : (x ++ (k ++ d)).extractLsb' 0 5 = d := by
    apply BitVec.eq_of_getLsbD_eq
    grind
  have h₂ : (x ++ (k ++ d)).extractLsb' 5 1 = k := by
    apply BitVec.eq_of_getLsbD_eq
    grind
  have h₃ : (x ++ (k ++ d)).extractLsb' 6 32 = x := by
    apply BitVec.eq_of_getLsbD_eq
    grind
  simp only [writeOf, h₁, h₂, h₃]

section

variable {r : Regs} {v : Wires} {b : Regs × List Write × List (BitVec 5)}

/-- The calls of each method, one after the other. -/
theorem does_wr (h : v.wrReady = 1#1 → 0 < r.q.length) (l : List (BitVec 5)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.wrReady, v.wrValid, .inp (port "x" "wr") ⟨_, v.wrData⟩⟩)
      (view r.mem, r.q.map writeOf, l)
      (view (r.mem' v), (if v.writes then r.q.tail else r.q).map writeOf, l) := by
  obtain ⟨mem, q, full, dst⟩ := r
  by_cases h₁ : v.wrValid = 1#1 <;> by_cases h₂ : v.wrReady = 1#1 <;> cases q <;>
    simp_all [Offer.shown, Regs.mem', Wires.writes, write_view]
  exact ⟨_, _, rfl, rfl⟩

theorem does_fill {full d x} (h : v.fillReady = 1#1 → full = 1#1) (l : List (BitVec 38)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.fillReady, v.fillValid,
        .inp (port "x" "fill") ⟨Option Word, opt v.known v.fillData⟩⟩)
      (x, l.map writeOf, held full d)
      (x, (l ++ if v.fills then [v.fillData ++ (v.known ++ d)] else []).map writeOf,
        if v.fills then [] else held full d) := by
  by_cases h₁ : v.fillValid = 1#1 <;> by_cases h₂ : v.fillReady = 1#1 <;>
    simp_all [Offer.shown, Wires.fills, held]
  exact writeOf_append.symm

theorem does_skip {full d x} (h : v.skipReady = 1#1 → full = 1#1) (h' : v.fillReady = 1#1 → v.skipValid = 0#1)
    (l : List Write) :
    (boardRegs "x").evFires (Offer.shown ⟨v.skipReady, v.skipValid, .inp (port "x" "skip") ⟨Unit, ()⟩⟩)
      (x, l, if v.fills then [] else held full d)
      (x, l, if v.fills ∨ v.skips then [] else held full d) := by
  by_cases h₁ : v.skipValid = 1#1 <;> by_cases h₂ : v.skipReady = 1#1 <;>
    by_cases h₃ : v.fillReady = 1#1 <;> simp_all [Offer.shown, Wires.fills, Wires.skips, held]

theorem does_rd {full d x} {l : List Write}
    (h : v.rdValid = 1#1 → (full = 1#1 → v.fills ∨ v.skips) ∧
      (v.use1 = 1#1 → look (fun a => some (readReg x a)) l v.addr1 = some v.data1) ∧
      (v.use2 = 1#1 → look (fun a => some (readReg x a)) l v.addr2 = some v.data2)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.rdValid, v.rdReady, .out (port "x" "rd") ⟨Issue, v.issue⟩⟩)
      (x, l, if v.fills ∨ v.skips then [] else held full d)
      (x, l, held (if v.reads then 1#1 else if v.fills ∨ v.skips then 0#1 else full)
        (if v.reads then v.dst else d)) := by
  have reads : ∀ {b : BitVec 1} {a : BitVec 5} {y : Word},
      (b = 1#1 → look (fun a => some (readReg x a)) l a = some y) →
        Board.Reads (x, l, []) (opt b a) y := by
    simp only [Board.Reads, Board.writes, opt]
    grind
  by_cases h₁ : v.rdReady = 1#1 <;> by_cases h₂ : v.rdValid = 1#1 <;>
    by_cases h₃ : v.fills ∨ v.skips <;> simp_all [Offer.shown, Wires.reads, Wires.issue, held]

end

theorem machine_obeys : machine.Obeys (boardRegs "x") (.line order) pins
    fun r s => s = (view r.mem, r.q.map writeOf, held r.full r.dst) :=
  .of_line (fun v => [⟨v.wrReady, v.wrValid, .inp (port "x" "wr") ⟨_, v.wrData⟩⟩,
      ⟨v.fillReady, v.fillValid, .inp (port "x" "fill") ⟨Option Word, opt v.known v.fillData⟩⟩,
      ⟨v.skipReady, v.skipValid, .inp (port "x" "skip") ⟨Unit, ()⟩⟩,
      ⟨v.rdValid, v.rdReady, .out (port "x" "rd") ⟨Issue, v.issue⟩⟩])
    (fun _ => rfl) (by decide)
    (fun _ => List.perm_append_comm (l₁ := [_, _, _]) (l₂ := [_]))
    (List.perm_append_comm (l₁ := [_]) (l₂ := [_, _, _]))
    (fun r hr => ⟨_, ⟨by simp [defaultInitRegs, view], by simp [hr.1, hr.2, held]⟩, rfl⟩) (by
      rintro r v _ ⟨h₁, h₂, h₃, h₄⟩ rfl
      refine ⟨_, ?_, rfl⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evFires_append]
      exact ⟨_, does_wr h₁ _, _, does_fill (fun h => (h₂ h).1) _, _, does_skip h₃ (fun h => (h₂ h).2) _,
        does_rd h₄⟩)

/-! ## The netlist

The register announced is `bus 5 21`, and net 20 says if there is one. -/

/-- Three places, from net 1000 on. -/
abbrev slots : Slots := ⟨"writes", 3, 38, 1000⟩

/-- Read register `addr` into `z`.  The youngest write has the value; the register announced is
the last one.  Net `z + 45` says that the value is needed (`use`) and not known yet. -/
def look1 (i addr : Nat) (use : Bit) (z : Nat) : List Cell := [
  ⟨s!"not_x0_{i}", .unary .reduceOr false 5 1 (bus 5 addr) [.net (z + 32)]⟩,
  ⟨s!"same_next{i}", .binary .eq false false 5 5 1 (bus 5 addr) (bus 5 21) [.net (z + 33)]⟩,
  ⟨s!"hit_next{i}", .unary .reduceAnd false 3 1 [.net (z + 32), .net 20, .net (z + 33)] [.net (z + 34)]⟩,
  ⟨s!"same0_{i}", .binary .eq false false 5 5 1 (bus 5 addr) (bus 5 (slots.data 0)) [.net (z + 35)]⟩,
  ⟨s!"hit0_{i}", .binary .and false false 1 1 1 [.net (slots.full 0)] [.net (z + 35)] [.net (z + 36)]⟩,
  ⟨s!"same1_{i}", .binary .eq false false 5 5 1 (bus 5 addr) (bus 5 (slots.data 1)) [.net (z + 37)]⟩,
  ⟨s!"hit1_{i}", .binary .and false false 1 1 1 [.net (slots.full 1)] [.net (z + 37)] [.net (z + 38)]⟩,
  ⟨s!"same2_{i}", .binary .eq false false 5 5 1 (bus 5 addr) (bus 5 (slots.data 2)) [.net (z + 39)]⟩,
  ⟨s!"hit2_{i}", .binary .and false false 1 1 1 [.net (slots.full 2)] [.net (z + 39)] [.net (z + 40)]⟩,
  -- is the value missing?
  ⟨s!"wait0_{i}", .unary .reduceAnd false 3 1 [.net (z + 36), .net 60, .net 63] [.net (z + 41)]⟩,
  ⟨s!"wait1_{i}", .mux 1 [.net (z + 41)] [.net 61] [.net (z + 38)] [.net (z + 42)]⟩,
  ⟨s!"wait2_{i}", .mux 1 [.net (z + 42)] [.net 62] [.net (z + 40)] [.net (z + 43)]⟩,
  ⟨s!"wait_next{i}", .mux 1 [.net (z + 43)] [.net 64] [.net (z + 34)] [.net (z + 44)]⟩,
  ⟨s!"wait{i}", .unary .reduceAnd false 3 1 [use, .net (z + 32), .net (z + 44)] [.net (z + 45)]⟩,
  -- the value
  ⟨s!"value0_{i}", .mux 32 (bus 32 (z + 50)) (bus 32 300) [.net (z + 36)] (bus 32 (z + 90))⟩,
  ⟨s!"value1_{i}", .mux 32 (bus 32 (z + 90)) (bus 32 (slots.data 1 + 6)) [.net (z + 38)] (bus 32 (z + 130))⟩,
  ⟨s!"value2_{i}", .mux 32 (bus 32 (z + 130)) (bus 32 (slots.data 2 + 6)) [.net (z + 40)] (bus 32 (z + 170))⟩,
  ⟨s!"value{i}", .mux 32 (constBits 32 0) (bus 32 (z + 170)) [.net (z + 32)] (bus 32 (z + 210))⟩,
  ⟨s!"data{i}", .mux 32 (bus 32 (z + 210)) (bus 32 200) [.net (z + 34)] (bus 32 z)⟩]

def rtl : YosysModule where
  name := "registers"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"wr_valid", .input, [.net 3]⟩,
    ⟨"wr_ready", .output, [.net (slots.full 0)]⟩, ⟨"wr_data", .input, bus 32 100⟩,
    ⟨"fill_valid", .input, [.net 4]⟩, ⟨"fill_ready", .output, [.net 5]⟩,
    ⟨"fill_known", .input, [.net 6]⟩, ⟨"fill_data", .input, bus 32 200⟩,
    ⟨"skip_valid", .input, [.net 7]⟩, ⟨"skip_ready", .output, [.net 20]⟩,
    ⟨"rd_valid", .output, [.net 8]⟩, ⟨"rd_ready", .input, [.net 9]⟩,
    ⟨"rd_use1", .input, [.net 10]⟩, ⟨"rd_use2", .input, [.net 11]⟩,
    ⟨"rd_addr1", .input, bus 5 30⟩, ⟨"rd_addr2", .input, bus 5 40⟩, ⟨"rd_dst", .input, bus 5 50⟩,
    ⟨"rd_data1", .output, bus 32 400⟩, ⟨"rd_data2", .output, bus 32 700⟩]
  cells := ⟨"mem", ram 5 32 (.net 2) (bus 5 (slots.data 0)) (bus 32 300) (.net 12)
      [(bus 5 30, bus 32 450), (bus 5 40, bus 32 750)] (blank := false)⟩ ::
    (slots.cells (.net 2) (.net 12) (.net 13) ((bus 5 21 ++ [.net 6]) ++ bus 32 200) ++
      look1 1 30 (.net 10) 400 ++ look1 2 40 (.net 11) 700 ++ [
      ⟨"writes", .binary .and false false 1 1 1 [.net 3] [.net (slots.full 0)] [.net 12]⟩,
      ⟨"written", .mux 32 (bus 32 100) (bus 32 (slots.data 0 + 6)) [.net (slots.data 0 + 5)] (bus 32 300)⟩,
      ⟨"unknown0", .unary .not false 1 1 [.net (slots.data 0 + 5)] [.net 60]⟩,
      ⟨"unknown1", .unary .not false 1 1 [.net (slots.data 1 + 5)] [.net 61]⟩,
      ⟨"unknown2", .unary .not false 1 1 [.net (slots.data 2 + 5)] [.net 62]⟩,
      ⟨"no_write", .unary .not false 1 1 [.net 12] [.net 63]⟩,
      ⟨"unknown", .unary .not false 1 1 [.net 6] [.net 65]⟩,
      ⟨"unknown_next", .binary .or false false 1 1 1 [.net 65] [.net 7] [.net 64]⟩,
      -- the register announced leaves with `fill` or `skip`
      ⟨"no_skip", .unary .not false 1 1 [.net 7] [.net 66]⟩,
      ⟨"room", .unary .not false 1 1 [.net (slots.full 2)] [.net 67]⟩,
      ⟨"fill_ready", .unary .reduceAnd false 3 1 [.net 20, .net 67, .net 66] [.net 5]⟩,
      ⟨"fills", .binary .and false false 1 1 1 [.net 4] [.net 5] [.net 13]⟩,
      ⟨"skips", .binary .and false false 1 1 1 [.net 7] [.net 20] [.net 14]⟩,
      ⟨"leaves", .binary .or false false 1 1 1 [.net 13] [.net 14] [.net 15]⟩,
      ⟨"empty", .unary .not false 1 1 [.net 20] [.net 68]⟩,
      ⟨"free", .binary .or false false 1 1 1 [.net 68] [.net 15] [.net 69]⟩,
      ⟨"ready1", .unary .not false 1 1 [.net 445] [.net 70]⟩,
      ⟨"ready2", .unary .not false 1 1 [.net 745] [.net 71]⟩,
      ⟨"rd_valid", .unary .reduceAnd false 3 1 [.net 69, .net 70, .net 71] [.net 8]⟩,
      ⟨"reads", .binary .and false false 1 1 1 [.net 9] [.net 8] [.net 16]⟩,
      ⟨"stays", .mux 1 [.net 20] [.zero] [.net 15] [.net 17]⟩,
      ⟨"full_next", .binary .or false false 1 1 1 [.net 16] [.net 17] [.net 18]⟩,
      ⟨"full_reg", .dff 1 true [.net 2] [.net 18] [.net 20]⟩,
      ⟨"dst_reg", .dffe 5 true true [.net 2] (bus 5 50) [.net 16] (bus 5 21)⟩])
  inits := (20, false) :: slots.inits
  netnames := []

section

variable {env : NetEnv} {t : Nat}

/-- Place `i`: does it have a write to `a`? -/
def hit (n : Nat) (d : Nat → BitVec 38) (a : BitVec 5) (i : Nat) : Bool :=
  decide (i < n) && (writeOf (d i)).1 == a

/-- The word that is written. -/
def written (b : BitVec 38) (w : Word) : Word := (writeOf b).2.getD w

/-- What `look1` finds in the places: is it missing, and the value. -/
def missing (n : Nat) (d : Nat → BitVec 38) (wr : Prop) [Decidable wr] (a : BitVec 5) : Bool :=
  if hit n d a 2 then (writeOf (d 2)).2 == none else if hit n d a 1 then (writeOf (d 1)).2 == none
  else hit n d a 0 && (writeOf (d 0)).2 == none && !decide wr

def found (n : Nat) (d : Nat → BitVec 38) (f : BitVec 5 → Word) (w : Word) (a : BitVec 5) : Word :=
  if hit n d a 2 then (d 2).extractLsb' 6 32 else if hit n d a 1 then (d 1).extractLsb' 6 32
  else if hit n d a 0 then written (d 0) w else f a

/-- The writes in flight, after `wr`. -/
theorem found_eq {r : Regs} {v : Wires} {d : Nat → BitVec 38} {a : BitVec 5} (h0 : a ≠ 0#5)
    (hq : r.q.length ≤ 3) (hd : ∀ i x, r.q[i]? = some x → d i = x)
    (hm : missing r.q.length d v.writes a = false) :
    look (fun a => some (readReg (view (r.mem' v)) a))
      ((if v.writes then r.q.tail else r.q).map writeOf) a =
        some (found r.q.length d r.mem v.wrData a) := by
  obtain ⟨mem, q, full, dst⟩ := r
  have d₀ := hd 0
  have d₁ := hd 1
  have d₂ := hd 2
  clear hd
  have val : ∀ b : BitVec 38, (writeOf b).2 = none ∨ (writeOf b).2 = some (b.extractLsb' 6 32) := by
    intro b
    simp only [writeOf, opt]
    split <;> simp
  match q with
  | [] => simp [look, Regs.mem', found, hit, read_view, h0]
  | [x] =>
    rcases val x with hx | hx <;> by_cases w : v.writes <;>
      simp_all [look, Regs.mem', found, missing, hit, read_view, written] <;> grind
  | [x, y] =>
    rcases val x with hx | hx <;> rcases val y with hy | hy <;> by_cases w : v.writes <;>
      simp_all [look, Regs.mem', found, missing, hit, read_view, written] <;> grind
  | [x, y, z] =>
    rcases val x with hx | hx <;> rcases val y with hy | hy <;> rcases val z with hz | hz <;>
      by_cases w : v.writes <;>
      simp_all [look, Regs.mem', found, missing, hit, read_view, written] <;> grind
  | _ :: _ :: _ :: _ :: _ => simp at hq

/-- **Forwarding is right**: this is what a read sees after `wr` and `fill`. -/
theorem sees_eq {r : Regs} {v : Wires} {d : Nat → BitVec 38} {a : BitVec 5}
    (hq : r.q.length ≤ 3) (hd : ∀ i x, r.q[i]? = some x → d i = x)
    (hf : v.fills → r.full = 1#1) (hn : a ≠ 0#5 → r.full = 1#1 → r.dst = a → v.fills ∧ v.known = 1#1)
    (hm : a ≠ 0#5 → ¬ (r.full = 1#1 ∧ r.dst = a) → missing r.q.length d v.writes a = false) :
    r.sees v a = some (if a = 0#5 then 0#32 else if r.full = 1#1 ∧ r.dst = a then v.fillData
      else found r.q.length d r.mem v.wrData a) := by
  have look_x0 : ∀ (l : List Write) f, look f l 0#5 = f 0#5 := by
    intro l
    induction l <;> simp_all [look]
  by_cases h0 : a = 0#5
  · simp [h0, Regs.sees, look_x0, read_view]
  have last : ∀ (l : List Write) (m : Write) f,
      look f (l ++ [m]) a = if a = m.1 then m.2 else look f l a := by
    intro l m
    induction l <;> simp_all [look]
  have found := found_eq (r := r) (v := v) h0 hq hd
  simp only [Regs.sees, Regs.q', h0, ite_false]
  by_cases w : v.fills
  · simp only [w, ite_true, List.map_append, List.map_cons, List.map_nil, last]
    rw [show writeOf (v.fillData ++ (v.known ++ r.dst)) = (r.dst, opt v.known v.fillData) from writeOf_append]
    grind [opt]
  · grind

/-- The word that is written. -/
theorem written_eq {b : BitVec 38} {w : Word} :
    written b w = if b.extractLsb' 5 1 = 1#1 then b.extractLsb' 6 32 else w := by
  simp only [written, writeOf, opt]
  split <;> simp

/-- A read of register `addr`: when it has to wait, and what it gives. -/
theorem look1_eq {i addr use z} (h : ∀ c ∈ look1 i addr use z, cellValid env c) {n : Nat}
    {f : BitVec 5 → Word} {wr : Prop} [Decidable wr] {w : Word}
    (full : ∀ i < 3, evalBitsW env t 1 [.net (slots.full i)] = .ofBool (decide (i < n)))
    (mem : evalBitsW env t 32 (bus 32 (z + 50)) = f (evalBitsW env t 5 (bus 5 addr)))
    (k₀ : evalBitsW env t 1 [.net 60] = ~~~evalBitsW env t 1 [.net (slots.data 0 + 5)])
    (k₁ : evalBitsW env t 1 [.net 61] = ~~~evalBitsW env t 1 [.net (slots.data 1 + 5)])
    (k₂ : evalBitsW env t 1 [.net 62] = ~~~evalBitsW env t 1 [.net (slots.data 2 + 5)])
    (nw : evalBitsW env t 1 [.net 63] = .ofBool !decide wr)
    (hw : evalBitsW env t 32 (bus 32 300) = written (evalBitsW env t 38 (bus 38 (slots.data 0))) w) :
    let d := fun i => evalBitsW env t 38 (bus 38 (slots.data i))
    let a := evalBitsW env t 5 (bus 5 addr)
    let next := evalBitsW env t 1 [.net 20] = 1#1 ∧ evalBitsW env t 5 (bus 5 21) = a
    (evalBitsW env t 1 [.net (z + 45)] = 0#1 → evalBitsW env t 1 [use] = 1#1 → a ≠ 0#5 →
      if next then evalBitsW env t 1 [.net 64] = 0#1 else missing n d wr a = false) ∧
    evalBitsW env t 32 (bus 32 z) = if a = 0#5 then 0#32 else if next then
      evalBitsW env t 32 (bus 32 200) else found n d f w a := by
  gates [look1, constBits_eq, all_cons, all_nil, List.length_cons, List.length_nil,
    Nat.reduceAdd] at h
  have part : ∀ (i k m : Nat), k + m ≤ 38 → evalBitsW env t m (bus m (slots.data i + k)) =
    (evalBitsW env t 38 (bus 38 (slots.data i))).extractLsb' k m := fun i k m h => bus_part k h
  have reg : ∀ i, evalBitsW env t 5 (bus 5 (slots.data i)) = _ := fun i => part i 0 5 (by omega)
  have bit : ∀ i, evalBitsW env t 1 [.net (slots.data i + 5)] = _ := fun i => part i 5 1 (by omega)
  simp only [h, full 0 (by decide), full 1 (by decide), full 2 (by decide), mem, k₀, k₁, k₂, nw, hw,
    reg, bit, part _ 6 32 (by decide)]
  have unknown : ∀ b : BitVec 38, ((writeOf b).2 == none) = decide (b.extractLsb' 5 1 = 0#1) := by
    intro b
    simp only [writeOf, opt]
    rcases bit_cases (b.extractLsb' 5 1) with e | e <;> simp [e]
  have nz : ∀ a : BitVec 5, evalReduceOr 1 a = .ofBool (a != 0#5) := by simp
  simp only [missing, found, hit, unknown, nz, show ∀ b, (writeOf b).1 = b.extractLsb' 0 5 from fun _ => rfl]
  clear * -
  generalize evalBitsW env t 5 (bus 5 addr) = a
  generalize evalBitsW env t 38 (bus 38 (slots.data 0)) = d₀
  generalize evalBitsW env t 38 (bus 38 (slots.data 1)) = d₁
  generalize evalBitsW env t 38 (bus 38 (slots.data 2)) = d₂
  generalize evalBitsW env t 5 (bus 5 21) = next
  generalize evalBitsW env t 1 [.net 20] = nf
  generalize evalBitsW env t 1 [.net 64] = unk
  generalize evalBitsW env t 1 [use] = u
  generalize d₀.extractLsb' 5 1 = k₀
  generalize d₁.extractLsb' 5 1 = k₁
  generalize d₂.extractLsb' 5 1 = k₂
  simp only [BitVec.ofBool_and_ofBool, bit_and_one, bit_and_eq_one, ofBool_eq_one, bne_iff_ne,
    beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro h rfl h0
    rcases bit_cases nf with rfl | rfl <;> rcases bit_cases k₀ with rfl | rfl <;>
      rcases bit_cases k₁ with rfl | rfl <;> rcases bit_cases k₂ with rfl | rfl <;>
      simp_all <;> grind
  · grind

end

theorem rtl_computes : Computes rtl pins machine := by
  intro env hv
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  obtain ⟨f, -, hf, hr⟩ := ram_runs hmem
  simp only [List.forall_mem_append] at h
  obtain ⟨⟨⟨hs, l₁⟩, l₂⟩, h⟩ := h
  have h0 := hv.1
  obtain ⟨i0, h0⟩ := List.forall_mem_cons.mp h0
  obtain ⟨q, q0, hq⟩ := Slots.runs hs h0
  gates [all_cons, all_nil, List.length_cons, List.length_nil, Nat.reduceAdd, bit_and_one] at h
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hr
  obtain ⟨writes, wdata, k₀, k₁, k₂, nw, nk, unk, ns, room, fillReady, fills, skips, leaves, empty,
    free, r₁, r₂, rdValid, reads, stays, fullNext, fullReg, dstReg⟩ := h
  refine ⟨fun t => ⟨f t, q t, evalBitsW env t 1 [.net 20], evalBitsW env t 5 (bus 5 21)⟩,
    ⟨q0, by simp [evalBitsW_singleton, evalBit, i0]⟩, fun t => ?_⟩
  obtain ⟨now, -, next⟩ := hq t
  have ports : pins.view rtl env t = ⟨evalBitsW env t 1 [.net 3],
      evalBitsW env t 1 [.net (slots.full 0)], evalBitsW env t 32 (bus 32 100),
      evalBitsW env t 1 [.net 4], evalBitsW env t 1 [.net 5], evalBitsW env t 1 [.net 6],
      evalBitsW env t 32 (bus 32 200), evalBitsW env t 1 [.net 7], evalBitsW env t 1 [.net 20],
      evalBitsW env t 1 [.net 8], evalBitsW env t 1 [.net 9], evalBitsW env t 1 [.net 10],
      evalBitsW env t 1 [.net 11], evalBitsW env t 5 (bus 5 30), evalBitsW env t 5 (bus 5 40),
      evalBitsW env t 5 (bus 5 50), evalBitsW env t 32 (bus 32 400),
      evalBitsW env t 32 (bus 32 700)⟩ := rfl
  have len : (q t).length ≤ 3 := now.length
  have entry : evalBitsW env t 38 ((bus 5 21 ++ [.net 6]) ++ bus 32 200) =
      evalBitsW env t 32 (bus 32 200) ++ (evalBitsW env t 1 [.net 6] ++ evalBitsW env t 5 (bus 5 21)) := by
    rw [append_eq (m := 32) (n := 6) (by simp [bus_length]), append_eq (m := 1) (n := 5) bus_length]
  rw [ports]
  generalize hv' : Wires.mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = v
  have hw : v.writes ↔ evalBitsW env t 1 [.net 12] = 1#1 := by
    rw [writes, bit_and_eq_one, ← hv', Wires.writes]
  have hfill : v.fills ↔ evalBitsW env t 1 [.net 13] = 1#1 := by
    rw [fills, bit_and_eq_one, ← hv', Wires.fills]
  have hs : v.skips ↔ evalBitsW env t 1 [.net 14] = 1#1 := by
    rw [skips, bit_and_eq_one, ← hv', Wires.skips]
  have hread : v.reads ↔ evalBitsW env t 1 [.net 16] = 1#1 := by
    rw [reads, bit_and_eq_one, ← hv', Wires.reads]
  have ready : evalBitsW env t 1 [.net 5] = 1#1 → evalBitsW env t 1 [.net 20] = 1#1 ∧
      (q t).length < 3 ∧ evalBitsW env t 1 [.net 7] = 0#1 := by
    simp only [fillReady, bit_and_eq_one, room, ns, bit_not_eq_one, now.full 2 (by decide)]
    simp
    grind
  have full : v.fills → evalBitsW env t 1 [.net 20] = 1#1 := by
    rw [← hv']
    exact fun h => (ready h.2).1
  have leave : evalBitsW env t 1 [.net 69] = 1#1 → evalBitsW env t 1 [.net 20] = 1#1 →
      v.fills ∨ v.skips := by
    rw [hfill, hs, free, leaves, empty]
    intro h h'
    rw [h'] at h
    revert h
    generalize evalBitsW env t 1 [.net 13] = x
    generalize evalBitsW env t 1 [.net 14] = y
    revert x y
    decide
  have wd : evalBitsW env t 32 (bus 32 300) =
      written (evalBitsW env t 38 (bus 38 (slots.data 0))) v.wrData := by
    rw [wdata, written_eq, ← hv', ← bus_part 5 (by decide), ← bus_part 6 (by decide)]
    rfl
  -- a read port
  have port : ∀ {i addr use z}, (∀ c ∈ look1 i addr use z, cellValid env c) →
      evalBitsW env t 32 (bus 32 (z + 50)) = f t (evalBitsW env t 5 (bus 5 addr)) →
      evalBitsW env t 1 [.net 69] = 1#1 → evalBitsW env t 1 [.net (z + 45)] = 0#1 →
      evalBitsW env t 1 [use] = 1#1 → Regs.sees ⟨f t, q t, evalBitsW env t 1 [.net 20],
        evalBitsW env t 5 (bus 5 21)⟩ v (evalBitsW env t 5 (bus 5 addr)) =
          some (evalBitsW env t 32 (bus 32 z)) := by
    intro i addr use z h mem free wait on
    obtain ⟨h₁, h₂⟩ := look1_eq h (wr := v.writes) (w := v.wrData) now.full mem (k₀ t) (k₁ t) (k₂ t)
      (by rw [nw]; rcases bit_cases (evalBitsW env t 1 [.net 12]) with e | e <;> simp [hw, e]) wd
    replace h₁ := h₁ wait on
    rw [sees_eq (d := fun i => evalBitsW env t 38 (bus 38 (slots.data i))) len now.data full ?_ ?_, h₂]
    · rw [← hv']
    · intro h0 on same
      have u := h₁ h0
      rw [ite_eq_left ⟨on, same⟩, unk, nk] at u
      have : evalBitsW env t 1 [.net 6] = 1#1 ∧ evalBitsW env t 1 [.net 7] = 0#1 := by
        clear * - u
        revert u
        generalize evalBitsW env t 1 [.net 6] = x
        generalize evalBitsW env t 1 [.net 7] = y
        revert x y
        decide
      rcases leave free on with h | h <;> rw [← hv'] at h ⊢
      · exact ⟨h, this.1⟩
      · have := h.1.symm.trans this.2
        simp at this
    · intro h0 hn
      have := h₁ h0
      rwa [ite_eq_right hn] at this
  refine ⟨⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩, ?_⟩
  · subst hv'
    simpa [now.full 0 (by decide), ofBool_eq_one] using h
  · subst hv'
    exact ⟨(ready h).1, (ready h).2.2⟩
  · subst hv'
    exact h
  · have e : evalBitsW env t 1 [.net 8] = 1#1 := by
      subst hv'
      exact h
    simp only [rdValid, bit_and_eq_one, r₁, r₂, bit_not_eq_one] at e
    have p₁ := port l₁ (hr.1 t) e.1 e.2.1
    have p₂ := port l₂ (hr.2 t) e.1 e.2.2
    refine ⟨leave e.1, ?_, ?_⟩ <;> subst hv'
    · exact p₁
    · exact p₂
  simp only [machine, Regs.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have some : v.writes → 0 < (q t).length := by
      subst hv'
      intro h
      simpa [now.full 0 (by decide), ofBool_eq_one] using h.2
    have reg : evalBitsW env t 5 (bus 5 (slots.data 0)) =
      (writeOf (evalBitsW env t 38 (bus 38 (slots.data 0)))).1 := bus_part (w := 38) 0 (by omega)
    have first := now.data 0
    rw [hf, wd, reg]
    simp only [Regs.mem', ← hw]
    cases h : q t with
    | nil => simp [h] at some; simp [some]
    | cons b l =>
      rw [first b (by simp [h])]
      by_cases w : v.writes <;> simp [w, written]
  · rw [next, List.take_of_length_le]
    · simp only [Slots.left, Regs.q', ← hw, ← hfill, entry, ← hv']
    · have := fun h => (ready h).2.1
      simp only [Slots.left, fills, bit_and_eq_one, List.length_append]
      split <;> split <;> simp <;> grind
  · simp only [fullReg, fullNext, stays, hread, hfill, hs, leaves]
    generalize evalBitsW env t 1 [.net 16] = x
    generalize evalBitsW env t 1 [.net 13] = y
    generalize evalBitsW env t 1 [.net 14] = z
    rcases bit_cases x with rfl | rfl <;> rcases bit_cases y with rfl | rfl <;>
      rcases bit_cases z with rfl | rfl <;> simp [evalBitsW_singleton, evalBit]
  · simp only [hread]
    simp [dstReg, ← hv']

theorem rtl_tracks {env} (hv : rtl.valid env) : ∃ Inv, Tracks (boardRegs "x") (.line order)
    (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes env hv
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.Board

#print axioms Graphiti.AtomicActions.Rv32.Board.rtl_tracks
