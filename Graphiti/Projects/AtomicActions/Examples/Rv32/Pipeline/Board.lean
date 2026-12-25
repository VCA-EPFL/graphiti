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

A memory, three places for the writes of instructions that ran, and one for the register that the
next instruction to run will write.

`rd` comes last in a cycle: it sees the word that `wr` writes, and the word that `fill` brings.
So an instruction can be decoded in the cycle in which the one before it computes its operand.

**Late choices.**  These two words are only known at the end of the cycle, and so is the word
to fill in, which is one of three.  The circuit never waits for them:
- for `rd`, it answers with a word that it has, and two bits for each operand that say if it is
  another one: the word that `fill` brings, or the one that `wr` writes (`Answer.value`);
- for `fill`, it gets the three words, and chooses in the same step in which it moves its queue.
-/

namespace Graphiti.AtomicActions.Rv32.Board

open Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.Json
open Graphiti.RTLIL.GeneralizedRV32ISpec
open Lowering
open RegisterFile (view read_view write_view)

/-- One of three words: the sum if `sum`, else the shifted one if `shift`, else the last one.
With `less`, bit 0 is a comparison. -/
structure Choice where
  (sum shift less : BitVec 1) (x y z : Word) (test : BitVec 1)

def Choice.word (c : Choice) : Word :=
  let w := if c.sum = 1#1 then c.x else if c.shift = 1#1 then c.y else c.z
  if c.less = 1#1 then w.extractLsb' 1 31 ++ c.test else w

/-- What `rd` answers for an operand: `word`, unless a bit says that it is another one. -/
structure Answer where
  (word : Word) (filled written : BitVec 1)

def Answer.value (r : Answer) (fill wr : Word) : Word :=
  if r.filled = 1#1 then fill else if r.written = 1#1 then wr else r.word

structure Wires where
  (wrValid : BitVec 1) (wrReady : BitVec 1) (wrData : Word) (firstReady : BitVec 1) (firstData : Word)
  (fillValid : BitVec 1) (fillReady : BitVec 1) (late : BitVec 1) (choice : Choice)
  (skipValid : BitVec 1) (skipReady : BitVec 1)
  (rdValid : BitVec 1) (rdReady : BitVec 1) (use2 : BitVec 1) (addr1 addr2 dst : BitVec 5)
  (noDst : BitVec 1) (op1 op2 : Answer)

/-- An optional value: a bit that says if it is there, and the value. -/
def opt {w : Nat} (b : BitVec 1) (x : BitVec w) : Option (BitVec w) := if b = 1#1 then some x else none

def Wires.data1 (v : Wires) : Word := v.op1.value v.choice.word v.wrData
def Wires.data2 (v : Wires) : Word := v.op2.value v.choice.word v.wrData

/-- The first register is always asked for: an instruction that does not need it only loses time. -/
def Wires.issue (v : Wires) : Issue := ((some v.addr1, opt v.use2 v.addr2,
  if v.noDst = 1#1 then 0#5 else v.dst), v.data1, v.data2)

def pins : Pinout Wires where
  ports := [("clk", .input, 1), ("wr_valid", .input, 1), ("wr_ready", .output, 1),
    ("wr_data", .input, 32), ("first_ready", .input, 1), ("first_data", .output, 32),
    ("fill_valid", .input, 1), ("fill_ready", .output, 1), ("fill_late", .input, 1),
    ("fill_sum", .input, 1), ("fill_shift", .input, 1), ("fill_less", .input, 1),
    ("fill_x", .input, 32), ("fill_y", .input, 32), ("fill_z", .input, 32), ("fill_test", .input, 1),
    ("skip_valid", .input, 1), ("skip_ready", .output, 1), ("rd_valid", .output, 1),
    ("rd_ready", .input, 1), ("rd_use2", .input, 1), ("rd_addr1", .input, 5),
    ("rd_addr2", .input, 5), ("rd_dst", .input, 5), ("rd_no_dst", .input, 1),
    ("rd_word1", .output, 32), ("rd_filled1", .output, 1), ("rd_written1", .output, 1),
    ("rd_word2", .output, 32), ("rd_filled2", .output, 1), ("rd_written2", .output, 1)]
  clock := "clk"
  read r :=
    ⟨r "wr_valid" 1, r "wr_ready" 1, r "wr_data" 32, r "first_ready" 1, r "first_data" 32,
      r "fill_valid" 1, r "fill_ready" 1, r "fill_late" 1, ⟨r "fill_sum" 1, r "fill_shift" 1,
        r "fill_less" 1, r "fill_x" 32, r "fill_y" 32, r "fill_z" 32, r "fill_test" 1⟩,
      r "skip_valid" 1, r "skip_ready" 1, r "rd_valid" 1, r "rd_ready" 1, r "rd_use2" 1,
      r "rd_addr1" 5, r "rd_addr2" 5, r "rd_dst" 5, r "rd_no_dst" 1,
      ⟨r "rd_word1" 32, r "rd_filled1" 1, r "rd_written1" 1⟩,
      ⟨r "rd_word2" 32, r "rd_filled2" 1, r "rd_written2" 1⟩⟩
  ins := [⟨port "x" "wr", Word, Wires.wrValid, Wires.wrReady, Wires.wrData⟩,
    ⟨port "x" "fill", Held, Wires.fillValid, Wires.fillReady, fun v => ⟨v.late = 0#1, v.choice.word⟩⟩,
    ⟨port "x" "skip", Unit, Wires.skipValid, Wires.skipReady, fun _ => ()⟩]
  outs := [⟨port "x" "rd", Issue, Wires.rdValid, Wires.rdReady, Wires.issue⟩,
    ⟨port "x" "first", Word, Wires.wrReady, Wires.firstReady, Wires.firstData⟩]

theorem pins_fit : pins.Fits (boardRegs "x") := ⟨rfl, rfl, by simp [pins], by simp [pins]⟩

abbrev order : List (PortRef String) := [.out (port "x" "first"), .inp (port "x" "wr"),
  .inp (port "x" "fill"), .inp (port "x" "skip"), .out (port "x" "rd")]

def Wires.writes (v : Wires) : BitVec 1 := v.wrValid &&& v.wrReady
def Wires.fills (v : Wires) : BitVec 1 := v.fillValid &&& v.fillReady
def Wires.skips (v : Wires) : BitVec 1 := v.skipValid &&& v.skipReady
def Wires.reads (v : Wires) : BitVec 1 := v.rdReady &&& v.rdValid

/-! ## What the registers hold

A place holds the register to write, "it is one", "the value comes later", and the word. -/

def rdOf (b : BitVec 39) : BitVec 5 := b.extractLsb' 0 5
def isOf (b : BitVec 39) : BitVec 1 := b.extractLsb' 5 1
def lateOf (b : BitVec 39) : BitVec 1 := b.extractLsb' 6 1
def wordOf (b : BitVec 39) : Word := b.extractLsb' 7 32

def entryOf (b : BitVec 39) : Entry :=
  (if isOf b = 1#1 then rdOf b else 0#5, ⟨lateOf b = 0#1, wordOf b⟩)

/-- The memory and the writes in flight.  `full` says that a register is announced, and `real`
that it is not `x0`: then it is `dst`.  Without an announced register, `dst` is any number. -/
structure Regs where
  mem : BitVec 5 → Word
  q : List (BitVec 39)
  (full real : BitVec 1)
  dst : BitVec 5

def Regs.next (r : Regs) : List (BitVec 5) := held r.full (if r.real = 1#1 then r.dst else 0#5)

/-- The memory after `wr`. -/
def Regs.mem' (r : Regs) (v : Wires) : BitVec 5 → Word :=
  match r.q with
  | b :: _ => if v.writes &&& isOf b = 1#1 then fun a => if a = rdOf b then v.wrData else r.mem a
    else r.mem
  | [] => r.mem

/-- The writes in flight, after `wr` and `fill`. -/
def Regs.q' (r : Regs) (v : Wires) : List (BitVec 39) :=
  (if v.writes = 1#1 then r.q.tail else r.q) ++
    if v.fills = 1#1 then [v.choice.word ++ (v.late ++ (r.real ++ r.dst))] else []

/-- What a read of register `a` sees. -/
def Regs.sees (r : Regs) (v : Wires) (a : BitVec 5) : Option Word :=
  look (fun a => some (readReg (view (r.mem' v)) a)) (((r.q' v).map entryOf).map Entry.write) a

def machine : Machine Wires Regs where
  start r := r.mem = (fun _ => 0#32) ∧ r.q = [] ∧ r.full = 0#1 ∧ r.real = 0#1
  wires r v := v.wrReady = .ofBool (decide (0 < r.q.length)) ∧ (∀ b, r.q[0]? = some b → v.firstData = wordOf b) ∧
    (v.fillReady = 1#1 → r.full = 1#1) ∧ (v.skipReady = 1#1 → r.full = 1#1 ∧ v.fills = 0#1) ∧
    (v.rdValid = 1#1 → (r.full = 1#1 → v.fills = 1#1) ∧ r.sees v v.addr1 = some v.data1 ∧
      (v.use2 = 1#1 → r.sees v v.addr2 = some v.data2))
  next r v :=
    let empties := v.fills ||| v.skips
    { mem := r.mem' v
      q := r.q' v
      full := if v.reads = 1#1 then 1#1 else if empties = 1#1 then 0#1 else r.full
      real := if v.reads = 1#1 then ~~~v.noDst &&& .ofBool (v.dst != 0#5)
        else if empties = 1#1 then 0#1 else r.real
      dst := if r.full = 0#1 ∨ v.fills = 1#1 then v.dst else r.dst }

section

variable {x : Word} {k s : BitVec 1} {d : BitVec 5}

theorem isOf_append : isOf (x ++ (k ++ (s ++ d))) = s := by
  apply BitVec.eq_of_getLsbD_eq
  grind [isOf]

theorem lateOf_append : lateOf (x ++ (k ++ (s ++ d))) = k := by
  apply BitVec.eq_of_getLsbD_eq
  grind [lateOf]

theorem entryOf_append :
    entryOf (x ++ (k ++ (s ++ d))) = (if s = 1#1 then d else 0#5, ⟨k = 0#1, x⟩) := by
  have rd : rdOf (x ++ (k ++ (s ++ d))) = d := by
    apply BitVec.eq_of_getLsbD_eq
    grind [rdOf]
  have word : wordOf (x ++ (k ++ (s ++ d))) = x := by
    apply BitVec.eq_of_getLsbD_eq
    grind [wordOf]
  simp only [entryOf, rd, word, isOf_append, lateOf_append]

end

section

variable {r : Regs} {v : Wires}

/-- The calls of each method, one after the other. -/
theorem does_first {x l} (h : v.wrReady = .ofBool (decide (0 < r.q.length)))
    (h' : ∀ b, r.q[0]? = some b → v.firstData = wordOf b) :
    (boardRegs "x").evFires (Offer.shown ⟨v.wrReady, v.firstReady, .out (port "x" "first") ⟨_, v.firstData⟩⟩)
      (x, r.q.map entryOf, l) (x, r.q.map entryOf, l) := by
  by_cases h₁ : v.firstReady = 1#1 <;> by_cases h₂ : v.wrReady = 1#1 <;> cases hq : r.q <;>
    simp_all [Offer.shown, entryOf]

theorem does_wr (h : v.wrReady = .ofBool (decide (0 < r.q.length))) (l : List (BitVec 5)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.wrReady, v.wrValid, .inp (port "x" "wr") ⟨_, v.wrData⟩⟩)
      (view r.mem, r.q.map entryOf, l)
      (view (r.mem' v), (if v.writes = 1#1 then r.q.tail else r.q).map entryOf, l) := by
  obtain ⟨mem, q, full, real, dst⟩ := r
  have x0 : ∀ x, writeReg (view mem) 0#5 x = view mem := by simp [writeReg]
  by_cases h₁ : v.wrValid = 1#1 <;> by_cases h₂ : v.wrReady = 1#1 <;> cases q <;>
    simp_all [Offer.shown, Regs.mem', Wires.writes, bit_and_eq_one, entryOf]
  split <;> simp_all [write_view]

theorem does_fill {x} (h : v.fillReady = 1#1 → r.full = 1#1) (l : List (BitVec 39)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.fillReady, v.fillValid,
        .inp (port "x" "fill") ⟨Held, ⟨v.late = 0#1, v.choice.word⟩⟩⟩)
      (x, l.map entryOf, r.next)
      (x, (l ++ if v.fills = 1#1 then [v.choice.word ++ (v.late ++ (r.real ++ r.dst))] else []).map entryOf,
        if v.fills = 1#1 then [] else r.next) := by
  rcases bit_cases v.fillValid with h₁ | h₁ <;> rcases bit_cases v.fillReady with h₂ | h₂ <;>
    simp_all [Offer.shown, Wires.fills, Regs.next, held]
  exact entryOf_append.symm

theorem does_skip {x} (h : v.skipReady = 1#1 → r.full = 1#1 ∧ v.fills = 0#1) (l : List Entry) :
    (boardRegs "x").evFires (Offer.shown ⟨v.skipReady, v.skipValid, .inp (port "x" "skip") ⟨Unit, ()⟩⟩)
      (x, l, if v.fills = 1#1 then [] else r.next)
      (x, l, if v.fills ||| v.skips = 1#1 then [] else r.next) := by
  rcases bit_cases v.skipValid with h₁ | h₁ <;> rcases bit_cases v.skipReady with h₂ | h₂ <;>
    simp_all [Offer.shown, Wires.skips, Regs.next, held]

theorem does_rd {x} {l : List Entry}
    (h : v.rdValid = 1#1 → (r.full = 1#1 → v.fills = 1#1) ∧
      look (fun a => some (readReg x a)) (l.map Entry.write) v.addr1 = some v.data1 ∧
      (v.use2 = 1#1 → look (fun a => some (readReg x a)) (l.map Entry.write) v.addr2 = some v.data2)) :
    (boardRegs "x").evFires (Offer.shown ⟨v.rdValid, v.rdReady, .out (port "x" "rd") ⟨Issue, v.issue⟩⟩)
      (x, l, if v.fills ||| v.skips = 1#1 then [] else r.next) (x, l, (machine.next r v).next) := by
  have reads : v.rdValid = 1#1 → Board.Reads (x, l, []) (some v.addr1) v.data1 ∧
      Board.Reads (x, l, []) (opt v.use2 v.addr2) v.data2 := by
    simp only [Board.Reads, Board.writes, opt]
    grind
  have empty : v.rdValid = 1#1 → (if v.fills ||| v.skips = 1#1 then [] else r.next) = [] := by
    intro on
    rcases bit_cases r.full with f | f <;> simp_all [Regs.next, held]
  rcases bit_cases v.rdReady with h₁ | h₁ <;> rcases bit_cases v.rdValid with h₂ | h₂ <;>
    simp_all only [Offer.shown, Wires.reads, machine, Regs.next, held] <;> simp
  · grind
  · grind
  · grind
  · refine ⟨(reads trivial).1, (reads trivial).2, ?_⟩
    rcases bit_cases v.noDst with n | n <;> by_cases d : v.dst = 0#5 <;>
      simp [Wires.issue, n, d, ofBool_eq_one]
    rcases bit_cases r.full with f | f <;> simp_all

end

theorem machine_obeys : machine.Obeys (boardRegs "x") (.line order) pins
    fun r s => s = (view r.mem, r.q.map entryOf, r.next) :=
  .of_line (fun v => [⟨v.wrReady, v.firstReady, .out (port "x" "first") ⟨_, v.firstData⟩⟩,
      ⟨v.wrReady, v.wrValid, .inp (port "x" "wr") ⟨_, v.wrData⟩⟩,
      ⟨v.fillReady, v.fillValid, .inp (port "x" "fill") ⟨Held, ⟨v.late = 0#1, v.choice.word⟩⟩⟩,
      ⟨v.skipReady, v.skipValid, .inp (port "x" "skip") ⟨Unit, ()⟩⟩,
      ⟨v.rdValid, v.rdReady, .out (port "x" "rd") ⟨Issue, v.issue⟩⟩])
    (fun _ => rfl) (by decide)
    (fun _ => (List.perm_append_comm (l₁ := [_, _, _, _]) (l₂ := [_])).trans (.refl _))
    ((List.perm_append_comm (l₁ := [_, _, _, _]) (l₂ := [_])).trans (.refl _)).symm
    (fun r hr => ⟨_, ⟨by simp [defaultInitRegs, view], by simp [hr.2.1, hr.2.2.1, Regs.next, held]⟩, rfl⟩) (by
      rintro r v _ ⟨h₁, h₂, h₃, h₄, h₅⟩ rfl
      refine ⟨_, ?_, rfl⟩
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, evFires_append]
      exact ⟨_, does_first h₁ h₂, _, does_wr h₁ _, _, does_fill h₃ _, _, does_skip h₄ _,
        does_rd h₅⟩)

/-! ## Reading a register -/

/-- Nothing is ever written to `x0`. -/
structure Good (r : Regs) : Prop where
  mem : r.mem 0#5 = 0#32
  places : ∀ b ∈ r.q, isOf b = 1#1 → rdOf b ≠ 0#5
  last : r.real = 1#1 → r.full = 1#1 ∧ r.dst ≠ 0#5

theorem Good.next {r v} (h : Good r)
    (hr : v.reads = 1#1 → r.full = 1#1 → v.fills = 1#1) : Good (machine.next r v) := by
  obtain ⟨mem, places, last⟩ := h
  obtain ⟨m, q, full, real, dst⟩ := r
  refine ⟨?_, ?_, ?_⟩
  · cases q <;> simp_all [machine, Regs.mem', bit_and_eq_one]
    split <;> simp_all
    grind
  · have new : ∀ (x : Word) (k : BitVec 1), isOf (x ++ (k ++ (real ++ dst))) = 1#1 → rdOf (x ++ (k ++ (real ++ dst))) ≠ 0#5 := by
      intro x k h
      have := congrArg Prod.fst (entryOf_append (x := x) (k := k) (s := real) (d := dst))
      simp only [entryOf, h, ite_true] at this
      rw [isOf_append] at h
      simp_all
    simp only [machine, Regs.q', List.mem_append]
    grind [List.mem_of_mem_tail]
  · simp only [machine]
    rcases bit_cases v.reads with e | e <;> simp [e, bit_and_eq_one, ofBool_eq_one]
    · grind
    · rcases bit_cases full with f | f <;> simp_all

/-- Place `i` has a write to `a`. -/
def hit (n : Nat) (d : Nat → BitVec 39) (a : BitVec 5) (i : Nat) : Bool :=
  decide (i < n ∧ isOf (d i) = 1#1 ∧ rdOf (d i) = a)

theorem look_x0 {f} : ∀ {l : List Write}, look f l 0#5 = f 0#5
  | [] => rfl
  | _ :: l => by simp [look, look_x0 (l := l)]

theorem look_last {f a} {m : Write} : ∀ {l : List Write}, a ≠ 0#5 →
    look f (l ++ [m]) a = if a = m.1 then m.2 else look f l a
  | [], _ => by simp [look, *]
  | _ :: l, h => by simp [look, look_last (l := l) h]

theorem hits {a : BitVec 5} (h : a ≠ 0#5) {b : BitVec 39} :
    (a = if isOf b = 1#1 then rdOf b else 0#5) ↔ isOf b = 1#1 ∧ rdOf b = a := by
  split <;> simp [*, eq_comm (a := a), h.symm]

theorem stored {a : BitVec 5} {b : BitVec 39} {m : BitVec 5 → Word} {x : Word} :
    (if isOf b = 1#1 then fun a => if a = rdOf b then x else m a else m) a =
      if isOf b = 1#1 ∧ rdOf b = a then x else m a := by
  by_cases h : a = rdOf b <;> split <;> simp_all [eq_comm]

/-- The writes in the queue, after `wr`. -/
theorem found_eq {r : Regs} {v : Wires} {d : Nat → BitVec 39} {a : BitVec 5} (h0 : a ≠ 0#5)
    (len : r.q.length ≤ 3) (hd : ∀ i b, r.q[i]? = some b → d i = b)
    (known : ∀ i < 3, hit r.q.length d a i → lateOf (d i) = 0#1 ∨ i = 0 ∧ v.writes = 1#1) :
    look (fun a => some (readReg (view (r.mem' v)) a))
      (((if v.writes = 1#1 then r.q.tail else r.q).map entryOf).map Entry.write) a = some (
      if hit r.q.length d a 2 then wordOf (d 2) else if hit r.q.length d a 1 then wordOf (d 1)
      else if hit r.q.length d a 0 then if v.writes = 1#1 then v.wrData else wordOf (d 0)
      else r.mem a) := by
  obtain ⟨mem, q, full, real, dst⟩ := r
  have d₀ := hd 0
  have d₁ := hd 1
  have d₂ := hd 2
  have k₀ := known 0
  have k₁ := known 1
  have k₂ := known 2
  clear hd known
  match q with
  | [] => simp [look, Regs.mem', hit, read_view, h0]
  | [x] =>
    simp at d₀
    subst d₀
    rcases bit_cases v.writes with w | w <;>
      simp_all [look, Regs.mem', hit, read_view, entryOf, Entry.write, Held.value, hits h0, stored] <;> (repeat' split) <;> simp_all
  | [x, y] =>
    simp at d₀ d₁
    subst d₀ d₁
    rcases bit_cases v.writes with w | w <;>
      simp_all [look, Regs.mem', hit, read_view, entryOf, Entry.write, Held.value, hits h0, stored] <;> (repeat' split) <;> simp_all
  | [x, y, z] =>
    simp at d₀ d₁ d₂
    subst d₀ d₁ d₂
    rcases bit_cases v.writes with w | w <;>
      simp_all [look, Regs.mem', hit, read_view, entryOf, Entry.write, Held.value, hits h0, stored] <;> (repeat' split) <;> simp_all
  | _ :: _ :: _ :: _ :: _ => simp at len

/-- **Forwarding is right**: this is what a read sees after `wr` and `fill`, if no write to `a`
in the queue still misses its value. -/
theorem sees_eq {r : Regs} {v : Wires} {d : Nat → BitVec 39} {a : BitVec 5} (good : Good r)
    (len : r.q.length ≤ 3) (hd : ∀ i b, r.q[i]? = some b → d i = b)
    (full : r.real = 1#1 → v.fills = 1#1)
    (last : r.real = 1#1 → r.dst = a → v.late = 0#1)
    (known : ∀ i < 3, hit r.q.length d a i → lateOf (d i) = 0#1 ∨ i = 0 ∧ v.writes = 1#1) :
    r.sees v a = some (
      if r.real = 1#1 ∧ r.dst = a then v.choice.word
      else if hit r.q.length d a 2 then wordOf (d 2) else if hit r.q.length d a 1 then wordOf (d 1)
      else if hit r.q.length d a 0 then if v.writes = 1#1 then v.wrData else wordOf (d 0)
      else r.mem a) := by
  by_cases h0 : a = 0#5
  · subst h0
    have none : ∀ i, hit r.q.length d 0#5 i = false := by
      intro i
      by_cases h : i < r.q.length
      · have := good.places _ (List.getElem_mem h)
        have := hd i _ (List.getElem?_eq_getElem h)
        simp only [hit]
        grind
      · simp [hit, h]
    have := good.last
    simp only [Regs.sees, look_x0, none, read_view]
    grind [good.mem]
  · have found := found_eq h0 len hd known
    generalize (if hit r.q.length d a 2 then wordOf (d 2) else _) = z at found ⊢
    simp only [Regs.sees, Regs.q']
    by_cases w : v.fills = 1#1
    · simp only [w, ite_true, List.map_append, List.map_cons, List.map_nil, look_last h0]
      rw [show entryOf (v.choice.word ++ (v.late ++ (r.real ++ r.dst))) = _ from entryOf_append]
      simp only [Entry.write, Held.value]
      grind
    · grind

/-! ## The netlist

Net 20 is `full`, 21 is `real`, and 22 to 26 are `dst`. -/

/-- Three places, from net 1000 on. -/
abbrev slots : Slots := ⟨"x", 3, 39, 1000⟩

/-- The place after place `i`. -/
def after (i : Nat) : Nat := slots.data (if i + 1 < 3 then i + 1 else i)

/-- The value that comes to place `i`: the next place, or the new value.  Each bit of the word is a
choice out of four, with the select bits `500 + i` (low) and `510 + i` (high). -/
def comes (i : Nat) : List Cell := [
  ⟨s!"x{i}.sel0", .binary .or false false 1 1 1 [slots.more i] [.net 94] [.net (500 + i)]⟩,
  ⟨s!"x{i}.sel1", .binary .or false false 1 1 1 [slots.more i] [.net 95] [.net (510 + i)]⟩,
  Gate.mux 32 (bus 32 200) (bus 32 232) (500 + i) (2000 + 100 * i),
  Gate.mux 32 (bus 32 264) (bus 32 (after i + 7)) (500 + i) (2032 + 100 * i),
  Gate.mux 31 (bus 31 (2000 + 100 * i + 1)) (bus 31 (2032 + 100 * i + 1)) (510 + i) (slots.dataD i + 8),
  Gate.mux 1 [.net (2000 + 100 * i)] [.net (2032 + 100 * i)] (510 + i) (2064 + 100 * i),
  Gate.mux 1 [.net (2064 + 100 * i)] [.net 11] (520 + i) (slots.dataD i + 7),
  ⟨s!"x{i}.test", .mux 1 [.net 10] [.zero] [slots.more i] [.net (520 + i)]⟩,
  ⟨s!"x{i}.mark", .mux 7 ((bus 5 22 ++ [.net 21]) ++ [.net 7]) (bus 7 (after i)) [slots.more i]
    (bus 7 (slots.dataD i))⟩]

/-- Does place `j` write to register `a`?  The answer is on net `z + 2`. -/
def same (a j z : Nat) : List Cell := open Gate in [
  eq 3 (bus 3 (slots.data j)) (bus 3 a) z, eq 2 (bus 2 (slots.data j + 3)) (bus 2 (a + 3)) (z + 1),
  all [z, z + 1, slots.data j + 5, slots.full j] (z + 2)]

/-- The operand from register `a`, needed if all nets `use` are 1.  Net `b + 17` says that its value
is there.  The memory shows its value on `rf`, and `b + 100` is the word of the answer. -/
def operand (a : Nat) (use : List Nat) (rf b : Nat) : List Cell :=
  same a 0 (b + 3) ++ same a 1 (b + 6) ++ same a 2 (b + 9) ++ open Gate in [
  eq 3 (bus 3 22) (bus 3 a) b, eq 2 (bus 2 25) (bus 2 (a + 3)) (b + 1), all [b, b + 1, 21] (b + 2),
  all ([b + 2, 7] ++ use) (b + 12), all ([b + 5, 70, 96] ++ use) (b + 13),
  all ([b + 8, 71] ++ use) (b + 14), all ([b + 11, 72] ++ use) (b + 15),
  any [b + 12, b + 13, b + 14, b + 15] (b + 16), not (b + 16) (b + 17),
  not (b + 8) (b + 18), not (b + 11) (b + 19), not (b + 2) (b + 20),
  all [b + 5, 3, b + 18, b + 19, b + 20] (b + 21),
  all [b + 5, b + 18] (b + 22), any [b + 11, b + 22] (b + 23), any [b + 8, b + 11] (b + 24),
  mux 32 (bus 32 rf) (bus 32 (slots.data 0 + 7)) (b + 23) (b + 32),
  mux 32 (bus 32 (slots.data 1 + 7)) (bus 32 (slots.data 2 + 7)) (b + 23) (b + 64),
  mux 32 (bus 32 (b + 32)) (bus 32 (b + 64)) (b + 24) (b + 100)]

def rtl : YosysModule where
  name := "board"
  ports := [⟨"clk", .input, [.net 2]⟩, ⟨"wr_valid", .input, [.net 3]⟩,
    ⟨"wr_ready", .output, [.net (slots.full 0)]⟩, ⟨"wr_data", .input, bus 32 100⟩,
    ⟨"first_ready", .input, [.net 4]⟩, ⟨"first_data", .output, bus 32 (slots.data 0 + 7)⟩,
    ⟨"fill_valid", .input, [.net 5]⟩, ⟨"fill_ready", .output, [.net 6]⟩, ⟨"fill_late", .input, [.net 7]⟩,
    ⟨"fill_sum", .input, [.net 8]⟩, ⟨"fill_shift", .input, [.net 9]⟩, ⟨"fill_less", .input, [.net 10]⟩,
    ⟨"fill_x", .input, bus 32 200⟩, ⟨"fill_y", .input, bus 32 232⟩, ⟨"fill_z", .input, bus 32 264⟩,
    ⟨"fill_test", .input, [.net 11]⟩, ⟨"skip_valid", .input, [.net 12]⟩,
    ⟨"skip_ready", .output, [.net 13]⟩, ⟨"rd_valid", .output, [.net 14]⟩,
    ⟨"rd_ready", .input, [.net 15]⟩, ⟨"rd_use2", .input, [.net 16]⟩, ⟨"rd_addr1", .input, bus 5 40⟩,
    ⟨"rd_addr2", .input, bus 5 45⟩, ⟨"rd_dst", .input, bus 5 50⟩, ⟨"rd_no_dst", .input, [.net 17]⟩,
    ⟨"rd_word1", .output, bus 32 700⟩, ⟨"rd_filled1", .output, [.net 602]⟩,
    ⟨"rd_written1", .output, [.net 621]⟩, ⟨"rd_word2", .output, bus 32 900⟩,
    ⟨"rd_filled2", .output, [.net 802]⟩, ⟨"rd_written2", .output, [.net 821]⟩]
  cells := ⟨"regs", ram 5 32 (.net 2) (bus 5 (slots.data 0)) (bus 32 100) (.net 90)
      [(bus 5 40, bus 32 400), (bus 5 45, bus 32 432)] (blank := true)⟩ ::
    (slots.control (.net 2) (.net 3) (.net 5) ++ (List.range 3).flatMap comes ++
    slots.flags "waits" 70 (.net 2) (.net 3) (.net 91) ++
    operand 40 [] 400 600 ++ operand 45 [16] 432 800 ++ open Gate in [
    all [3, slots.data 0 + 5, slots.full 0] 90, all [7, 21] 91,
    not 8 92, not 9 93, all [92, 9] 94, all [92, 93] 95, not 3 96,
    -- the announced register
    any [5, 12] 97, not 97 98, all [20, 98] 99, any [15, 99] 140, reg 1 [.net 140] 20,
    not 17 141, any [50, 51, 52, 53, 54] 142, all [141, 142] 143, all [21, 98] 144,
    mux 1 [.net 144] [.net 143] 15 145, reg 1 [.net 145] 21,
    not 20 146, any [146, 5] 147, load 5 (bus 5 50) 147 22,
    not (slots.full 2) 148, all [20, 148] 6, not 5 149, all [20, 149] 13, all [617, 817, 147] 14])
  inits := (20, false) :: (21, false) :: ((List.range 3).map (fun i => (70 + i, false)) ++ slots.inits)
  netnames := []

/-- The circuit counts on this: `fill`, `skip` and `rd` are only asked for when they are ready. -/
def Asked (v : Wires) : Prop := (v.fillValid = 1#1 → v.fillReady = 1#1) ∧
  (v.skipValid = 1#1 → v.skipReady = 1#1) ∧ (v.rdReady = 1#1 → v.rdValid = 1#1)

section

variable {env : NetEnv} {t : Nat} {q : List (BitVec 39)}

theorem five {x y : BitVec 5} : x = y ↔
    x.extractLsb' 0 3 = y.extractLsb' 0 3 ∧ x.extractLsb' 3 2 = y.extractLsb' 3 2 := by
  refine ⟨by rintro rfl; simp, fun ⟨h, h'⟩ => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (·.getLsbD i) h
  have h' := congrArg (·.getLsbD (i - 3)) h'
  simp only [BitVec.getLsbD_extractLsb'] at h h'
  grind

theorem rdOf_low {x : BitVec 39} : (rdOf x).extractLsb' 0 3 = x.extractLsb' 0 3 := by
  apply BitVec.eq_of_getLsbD_eq
  grind [rdOf]

theorem rdOf_high {x : BitVec 39} : (rdOf x).extractLsb' 3 2 = x.extractLsb' 3 2 := by
  apply BitVec.eq_of_getLsbD_eq
  grind [rdOf]

/-- The contents of place `i`, full or not. -/
def shown (env : NetEnv) (t i : Nat) : BitVec 39 := evalBitsW env t 39 (bus 39 (slots.data i))

theorem same_iff {a j z : Nat} (now : slots.Shows env t q) (hj : j < 3)
    (h : ∀ c ∈ same a j z, cellValid env c) : evalBitsW env t 1 [.net (z + 2)] = 1#1 ↔
      hit q.length (shown env t) (evalBitsW env t 5 (bus 5 a)) j := by
  have d₁ := bus_part (env := env) (t := t) (w := 39) (n := 3) (lo := slots.data j) 0 (by omega)
  have d₂ := bus_part (env := env) (t := t) (w := 39) (n := 2) (lo := slots.data j) 3 (by omega)
  have d₃ := bus_part (env := env) (t := t) (w := 39) (n := 1) (lo := slots.data j) 5 (by omega)
  have a₁ := bus_part (env := env) (t := t) (w := 5) (n := 3) (lo := a) 0 (by omega)
  have a₂ := bus_part (env := env) (t := t) (w := 5) (n := 2) (lo := a) 3 (by omega)
  simp only [same] at h
  gates! [] at h
  obtain ⟨h₁, h₂, h₃⟩ := h
  simp only [bus_one, Nat.add_zero] at d₁ d₂ d₃ a₁ a₂
  rw [h₃, h₁, h₂, now.full j hj, d₁, d₂, d₃, a₁, a₂]
  simp only [bit_and_eq_one, ofBool_eq_one, hit, decide_eq_true_eq, five (y := evalBitsW env t 5 _),
    rdOf_low, rdOf_high, isOf, shown, beq_iff_eq]
  grind

def waits (b : BitVec 39) : Bool := decide (lateOf b = 1#1 ∧ isOf b = 1#1)

theorem pick {x a b c w : BitVec 1} {fill wr m p₀ p₁ p₂ : Word} :
    (if x = 1#1 then fill else if c &&& (w &&& (~~~b &&& (~~~a &&& ~~~x))) = 1#1 then wr
      else if b ||| a = 1#1 then if a ||| c &&& ~~~b = 1#1 then p₂ else p₁
      else if a ||| c &&& ~~~b = 1#1 then p₀ else m) =
    if x = 1#1 then fill else if a = 1#1 then p₂ else if b = 1#1 then p₁
      else if c = 1#1 then if w = 1#1 then wr else p₀ else m := by
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases a with rfl | rfl <;>
    rcases bit_cases b with rfl | rfl <;> rcases bit_cases c with rfl | rfl <;> simp

/-- What an operand says is right, if it says so. -/
theorem operand_right {a rf b : Nat} {use : List Nat} {mem : BitVec 5 → Word} {fill : Word}
    (now : slots.Shows env t q) (h : ∀ c ∈ operand a use rf b, cellValid env c)
    (flag : ∀ i < 3, evalBitsW env t 1 [.net (70 + i)] = .ofBool (q[i]?.any waits))
    (notWr : evalBitsW env t 1 [.net 96] = ~~~evalBitsW env t 1 [.net 3])
    (hrf : evalBitsW env t 32 (bus 32 rf) = mem (evalBitsW env t 5 (bus 5 a)))
    (ok : evalBitsW env t 1 [.net (b + 17)] = 1#1) (used : ∀ u ∈ use, evalBitsW env t 1 [.net u] = 1#1) :
    let x := evalBitsW env t 5 (bus 5 a)
    let real := evalBitsW env t 1 [.net 21]
    let dst := evalBitsW env t 5 (bus 5 22)
    let wr := evalBitsW env t 1 [.net 3]
    (real = 1#1 → dst = x → evalBitsW env t 1 [.net 7] = 0#1) ∧
    (∀ i < 3, hit q.length (shown env t) x i → lateOf (shown env t i) = 0#1 ∨ i = 0 ∧ wr = 1#1) ∧
    (Answer.mk (evalBitsW env t 32 (bus 32 (b + 100))) (evalBitsW env t 1 [.net (b + 2)])
        (evalBitsW env t 1 [.net (b + 21)])).value fill (evalBitsW env t 32 (bus 32 100)) =
      if real = 1#1 ∧ dst = x then fill
      else if hit q.length (shown env t) x 2 then wordOf (shown env t 2)
      else if hit q.length (shown env t) x 1 then wordOf (shown env t 1)
      else if hit q.length (shown env t) x 0 then
        if wr = 1#1 then evalBitsW env t 32 (bus 32 100) else wordOf (shown env t 0)
      else mem x := by
  intro x real dst wr
  simp only [operand, List.forall_mem_append] at h
  obtain ⟨⟨⟨s₀, s₁⟩, s₂⟩, h⟩ := h
  have hit₀ : _ ↔ hit q.length (shown env t) x 0 := same_iff now (by decide) s₀
  have hit₁ : _ ↔ hit q.length (shown env t) x 1 := same_iff now (by decide) s₁
  have hit₂ : _ ↔ hit q.length (shown env t) x 2 := same_iff now (by decide) s₂
  have word := fun i => bus_part (env := env) (t := t) (w := 39) (n := 32) (lo := slots.data i) 7 (by omega)
  have x₁ := bus_part (env := env) (t := t) (w := 5) (n := 3) (lo := 22) 0 (by omega)
  have x₂ := bus_part (env := env) (t := t) (w := 5) (n := 2) (lo := 22) 3 (by omega)
  have a₁ := bus_part (env := env) (t := t) (w := 5) (n := 3) (lo := a) 0 (by omega)
  have a₂ := bus_part (env := env) (t := t) (w := 5) (n := 2) (lo := a) 3 (by omega)
  have late : ∀ i < 3, hit q.length (shown env t) x i → lateOf (shown env t i) = 1#1 →
      evalBitsW env t 1 [.net (70 + i)] = 1#1 := by
    intro i hi hh hl
    simp only [hit, decide_eq_true_eq] at hh
    rw [flag i hi, List.getElem?_eq_getElem hh.1]
    have := now.data i _ (List.getElem?_eq_getElem hh.1)
    simp only [Option.any_some, waits, ofBool_eq_one, decide_eq_true_eq, ← this]
    exact ⟨hl, hh.2.1⟩
  have needed : evalReduceAnd 1 (evalBitsW env t use.length (use.map .net)) = 1#1 := by
    simpa [ofBool_eq_one, all_on, evalBitsW_singleton, On] using used
  gates! [List.cons_append, List.nil_append, List.length_map] at h
  obtain ⟨e₁, e₂, e₃, w₁, w₂, w₃, w₄, any, no, n₁, n₂, n₃, wrote, t₁, t₂, t₃, m₁, m₂, m₃⟩ := h
  have hitx : evalBitsW env t 1 [.net (b + 2)] = 1#1 ↔ real = 1#1 ∧ dst = x := by
    simp only [e₃, e₁, e₂, bit_and_eq_one, ofBool_eq_one, beq_iff_eq, five (x := dst)]
    simp only [Nat.add_zero] at x₁ a₁
    grind
  simp only [no, any, w₁, w₂, w₃, w₄, notWr, needed, bit_and_one] at ok
  simp only [m₃, m₁, m₂, t₃, t₂, t₁, wrote, n₁, n₂, n₃, word, hrf, ← hitx, ← hit₀, ← hit₁, ← hit₂,
    Answer.value]
  have l₀ := late 0 (by decide)
  have l₁ := late 1 (by decide)
  have l₂ := late 2 (by decide)
  rw [← hit₀] at l₀
  rw [← hit₁] at l₁
  rw [← hit₂] at l₂
  refine ⟨fun h₁ h₂ => ?_, fun i hi hh => ?_, ?_⟩
  · have := hitx.mpr ⟨h₁, h₂⟩
    rcases bit_cases (evalBitsW env t 1 [.net 7]) with e | e
    · exact e
    · simp [this, e] at ok
  · have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases bit_cases (lateOf (shown env t i)) with e | e
    · simp [e]
    rcases this with rfl | rfl | rfl
    · have on := hit₀.mpr hh
      rcases bit_cases wr with w | w
      · simp [on, l₀ on e, show evalBitsW env t 1 [.net 3] = 0#1 from w] at ok
      · simp [w]
    · have on := hit₁.mpr hh
      simp [on, l₁ on e] at ok
    · have on := hit₂.mpr hh
      simp [on, l₂ on e] at ok
  · simp only [pick, wordOf, shown, wr]
    rfl

theorem whole {x : Word} : x.extractLsb' 1 31 ++ x.extractLsb' 0 1 = x := by
  apply BitVec.eq_of_getLsbD_eq
  grind

theorem whole' {x : BitVec 39} : (x.extractLsb' 7 32).extractLsb' 1 31 ++
    (x.extractLsb' 7 32).extractLsb' 0 1 ++ x.extractLsb' 0 7 = x := by
  apply BitVec.eq_of_getLsbD_eq
  grind

theorem fills {i : Nat} (hi : i < 3) (h : ∀ c ∈ comes i, cellValid env c)
    (last : evalBitsW env t 1 [.net 94] = ~~~evalBitsW env t 1 [.net 8] &&& evalBitsW env t 1 [.net 9])
    (none : evalBitsW env t 1 [.net 95] = ~~~evalBitsW env t 1 [.net 8] &&& ~~~evalBitsW env t 1 [.net 9]) :
    evalBitsW env t 39 (bus 39 (slots.dataD i)) = if evalBitsW env t 1 [slots.more i] = 1#1 then
      evalBitsW env t 39 (bus 39 (slots.data (i + 1))) else
      (Choice.mk (evalBitsW env t 1 [.net 8]) (evalBitsW env t 1 [.net 9]) (evalBitsW env t 1 [.net 10])
        (evalBitsW env t 32 (bus 32 200)) (evalBitsW env t 32 (bus 32 232))
        (evalBitsW env t 32 (bus 32 264)) (evalBitsW env t 1 [.net 11])).word ++
        (evalBitsW env t 1 [.net 7] ++ (evalBitsW env t 1 [.net 21] ++ evalBitsW env t 5 (bus 5 22))) := by
  have next : evalBitsW env t 1 [slots.more i] = 1#1 → after i = slots.data (i + 1) := by
    simp only [after]
    split <;> simp_all [Slots.more_last]
  have split₁ : bus 39 (slots.dataD i) = bus 7 (slots.dataD i) ++
      ([.net (slots.dataD i + 7)] ++ bus 31 (slots.dataD i + 8)) := by
    simp [bus, List.range_succ, Nat.add_assoc]
  simp only [comes] at h
  gates! [] at h
  obtain ⟨s₀, s₁, m₀, m₁, m₂, m₃, m₄, test, mark⟩ := h
  have low := fun k => bus_part (env := env) (t := t) (w := 32) (n := 1) (lo := k + 100 * i) 0 (by omega)
  have high := fun k => bus_part (env := env) (t := t) (w := 32) (n := 31) (lo := k + 100 * i) 1 (by omega)
  have word := bus_part (env := env) (t := t) (w := 39) (n := 32) (lo := after i) 7 (by omega)
  have mark' := bus_part (env := env) (t := t) (w := 39) (n := 7) (lo := after i) 0 (by omega)
  simp only [Nat.add_zero, bus_one] at low mark'
  rw [split₁, append_eq (m := 32) (n := 7) bus_length,
    append_eq (m := 31) (n := 1) rfl]
  rw [show bus 7 (slots.dataD i) = _ from rfl, mark, m₄, m₃, m₂, test]
  simp only [low 2000, low 2032, high, m₀, m₁, s₀, s₁, last, none, word, mark']
  rw [append_eq (m := 1) (n := 6) rfl, append_eq (m := 1) (n := 5) bus_length]
  rcases bit_cases (evalBitsW env t 1 [slots.more i]) with e | e
  · rcases bit_cases (evalBitsW env t 1 [.net 8]) with e₁ | e₁ <;>
      rcases bit_cases (evalBitsW env t 1 [.net 9]) with e₂ | e₂ <;>
      rcases bit_cases (evalBitsW env t 1 [.net 10]) with e₃ | e₃ <;>
      simp only [e, e₁, e₂, e₃, Choice.word] <;> simp [whole]
  · rw [← next e]
    simp [e, whole']

end

theorem asked_and {a b : BitVec 1} (h : a = 1#1 → b = 1#1) : a &&& b = a := by
  revert a b; decide

theorem nonzero {env : NetEnv} {t lo : Nat} : evalBitsW env t 1 [.net lo] ||| (evalBitsW env t 1 [.net (lo + 1)] |||
    (evalBitsW env t 1 [.net (lo + 2)] ||| (evalBitsW env t 1 [.net (lo + 3)] |||
      evalBitsW env t 1 [.net (lo + 4)]))) = .ofBool (evalBitsW env t 5 (bus 5 lo) != 0#5) := by
  have bit := fun k h => bus_bit (env := env) (t := t) (w := 5) (lo := lo) k h
  rw [bit 1 (by decide), bit 2 (by decide), bit 3 (by decide), bit 4 (by decide),
    show evalBitsW env t 1 [.net lo] = _ from bit 0 (by decide)]
  generalize evalBitsW env t 5 (bus 5 lo) = x
  revert x; decide

theorem stays {a b c : BitVec 1} :
    a ||| b &&& ~~~c = if a = 1#1 then 1#1 else if c = 1#1 then 0#1 else b := by
  revert a b c; decide

theorem stays' {a b c d : BitVec 1} : (if a = 1#1 then d else b &&& ~~~c) =
    if a = 1#1 then d else if c = 1#1 then 0#1 else b := by revert a b c d; decide

theorem free {a b : BitVec 1} : ~~~a ||| b = 1#1 ↔ a = 0#1 ∨ b = 1#1 := by revert a b; decide

theorem write_eq {w x k : BitVec 1} {m : BitVec 5 → Word} {y : Word} {c : BitVec 5} :
    (fun a => if w &&& (x &&& k) = 1#1 ∧ a = c then y else m a) =
      if w &&& k &&& x = 1#1 then fun a => if a = c then y else m a else m := by
  funext a
  rcases bit_cases w with rfl | rfl <;> rcases bit_cases x with rfl | rfl <;>
    rcases bit_cases k with rfl | rfl <;> simp

theorem tail_eq {q : List (BitVec 39)} {b : BitVec 1} :
    (if b &&& .ofBool (decide (0 < q.length)) = 1#1 then q.tail else q) = if b = 1#1 then q.tail else q := by
  cases q <;> simp

theorem rtl_computes {env} (hv : rtl.valid env) (asked : ∀ t, Asked (pins.view rtl env t)) :
    ∃ r, machine.start (r 0) ∧ machine.Run r fun t => pins.view rtl env t := by
  obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
  simp only [List.forall_mem_append] at h
  obtain ⟨⟨⟨⟨⟨hc, hd⟩, hf⟩, op₁⟩, op₂⟩, h⟩ := h
  obtain ⟨f, f0, hs, hr⟩ := ram_runs hmem
  gates! [] at h
  obtain ⟨we, mark, n₈, n₉, last, none, notWr, gone, keep, stay, fullD, fullQ, noDst, nz, new, old,
    realD, realQ, empty, load, dst, room, fillReady, noFill, skipReady, rdValid⟩ := h
  obtain ⟨i₀, h0⟩ := List.forall_mem_cons.mp hv.1
  obtain ⟨i₁, h0⟩ := List.forall_mem_cons.mp h0
  obtain ⟨i₂, h0⟩ := List.forall_mem_append.mp h0
  let x := fun t => (Choice.mk (evalBitsW env t 1 [.net 8]) (evalBitsW env t 1 [.net 9])
    (evalBitsW env t 1 [.net 10]) (evalBitsW env t 32 (bus 32 200)) (evalBitsW env t 32 (bus 32 232))
    (evalBitsW env t 32 (bus 32 264)) (evalBitsW env t 1 [.net 11])).word ++
    (evalBitsW env t 1 [.net 7] ++ (evalBitsW env t 1 [.net 21] ++ evalBitsW env t 5 (bus 5 22)))
  obtain ⟨q, q0, hq⟩ := Slots.runs (s := slots) (x := x) hc (fun t i hi => fills hi
    (fun c hc => hd c (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hc⟩))
    (by rw [last, n₈]) (by rw [none, n₈, n₉])) h0
  have flag := Slots.flags_show (p := waits) hc hf
    (fun i hi => i₂ _ (List.mem_map_of_mem (List.mem_range.mpr hi))) q0 hq (fun t _ => by
      apply bit_ext
      simp only [x, mark, waits, lateOf_append, isOf_append, bit_and_eq_one, ofBool_eq_one,
        decide_eq_true_eq])
  let r := fun t => Regs.mk (f t) (q t) (evalBitsW env t 1 [.net 20]) (evalBitsW env t 1 [.net 21])
    (evalBitsW env t 5 (bus 5 22))
  have three := fun t => (hq t).1.length
  have full₀ := fun t => (hq t).1.full 0 (by decide)
  have full₂ := fun t => (hq t).1.full 2 (by decide)
  have show₀ : ∀ t b l, q t = b :: l → shown env t 0 = b := fun t b l e =>
    (hq t).1.data 0 b (by simp [e])
  -- what the wires say, in the names of the machine
  have writes : ∀ t, (pins.view rtl env t).writes = evalBitsW env t 1 [.net 3] &&& .ofBool (decide (0 < (q t).length)) := by
    intro t
    rw [← full₀]
    rfl
  have fillsv : ∀ t, (pins.view rtl env t).fills = evalBitsW env t 1 [.net 5] :=
    fun t => asked_and (asked t).1
  have skipsv : ∀ t, (pins.view rtl env t).skips = evalBitsW env t 1 [.net 12] :=
    fun t => asked_and (asked t).2.1
  have readsv : ∀ t, (pins.view rtl env t).reads = evalBitsW env t 1 [.net 15] :=
    fun t => asked_and (asked t).2.2
  have ready₆ : ∀ t, evalBitsW env t 1 [.net 5] = 1#1 → (q t).length < 3 ∧ evalBitsW env t 1 [.net 20] = 1#1 := by
    intro t e
    have : evalBitsW env t 1 [.net 6] = 1#1 := (asked t).1 e
    rw [fillReady, room, full₂] at this
    simp [bit_and_eq_one] at this
    exact ⟨by grind, this.1⟩
  have next : ∀ t, r (t + 1) = machine.next (r t) (pins.view rtl env t) := by
    intro t
    have mem : f (t + 1) = Regs.mem' (r t) (pins.view rtl env t) := by
      rw [hs]
      simp only [Regs.mem', writes, r]
      cases e : q t with
      | nil => simp [we, full₀, e]
      | cons b l =>
        have s0 := show₀ t b l e
        have d₁ := bus_part (env := env) (t := t) (w := 39) (n := 5) (lo := slots.data 0) 0 (by decide)
        have d₂ := bus_part (env := env) (t := t) (w := 39) (n := 1) (lo := slots.data 0) 5 (by decide)
        rw [we, full₀, show evalBitsW env t 5 (bus 5 (slots.data 0)) = _ from d₁,
          show evalBitsW env t 1 [.net (slots.data 0 + 5)] = _ from d₂]
        simp only [shown] at s0
        simp only [s0, e]
        exact write_eq
    have queue : q (t + 1) = Regs.q' (r t) (pins.view rtl env t) := by
      rw [(hq t).2]
      simp only [Regs.q', writes, fillsv, r]
      have len : (Slots.left env t (.net 3) (q t)).length ≤ (q t).length := by
        simp only [Slots.left]
        split <;> simp
      rw [tail_eq, List.take_of_length_le]
      · rfl
      · have : (q t).length ≤ 3 := three t
        change _ ≤ 3
        rw [List.length_append]
        by_cases e : evalBitsW env t 1 [.net 5] = 1#1
        · have := (ready₆ t e).1
          simp [e]
          omega
        · simp [e]
          omega
    simp only [machine, fillsv, skipsv, readsv]
    simp only [r, mem, queue, fullQ, fullD, stay, keep, gone, realQ, realD, new, old, noDst, nz, dst, load,
      empty, stays, stays', free, nonzero (lo := 50)]
    rfl
  have ready : ∀ t, evalBitsW env t 1 [.net 14] = 1#1 → (evalBitsW env t 1 [.net 20] = 1#1 →
      evalBitsW env t 1 [.net 5] = 1#1) ∧ evalBitsW env t 1 [.net 617] = 1#1 ∧
      evalBitsW env t 1 [.net 817] = 1#1 := by
    intro t h
    simp only [rdValid, load, empty, bit_and_eq_one, free] at h
    exact ⟨fun h₂ => h.2.2.resolve_left (by simp [h₂]), h.1, h.2.1⟩
  have good : ∀ t, Good (r t) := by
    intro t
    induction t with
    | zero => exact ⟨by simp [r, f0], by simp [r, q0], by simp [r, evalBitsW_singleton, evalBit, i₁]⟩
    | succ t ih =>
      rw [next]
      refine ih.next fun h => ?_
      rw [fillsv]
      exact (ready t ((asked t).2.2 (by rwa [readsv] at h))).1
  refine ⟨r, ⟨f0 rfl, q0, ?_, ?_⟩, fun t => ⟨⟨?_, ?_, ?_, ?_, fun h => ?_⟩, next t⟩⟩
  · simp [r, evalBitsW_singleton, evalBit, i₀]
  · simp [r, evalBitsW_singleton, evalBit, i₁]
  · exact full₀ t
  · intro b hb
    have d := bus_part (env := env) (t := t) (w := 39) (n := 32) (lo := slots.data 0) 7 (by decide)
    rw [(hq t).1.data 0 b hb] at d
    exact d
  · intro h
    have h : evalBitsW env t 1 [.net 6] = 1#1 := h
    rw [fillReady, bit_and_eq_one] at h
    exact h.1
  · intro h
    have h : evalBitsW env t 1 [.net 13] = 1#1 := h
    rw [skipReady, noFill, bit_and_eq_one, bit_not_eq_one] at h
    exact ⟨h.1, by rw [fillsv, h.2]⟩
  · have h := ready t h
    have sees {a rf b use} (op : ∀ c ∈ operand a use rf b, cellValid env c)
        (hrf : evalBitsW env t 32 (bus 32 rf) = f t (evalBitsW env t 5 (bus 5 a)))
        (ok : evalBitsW env t 1 [.net (b + 17)] = 1#1)
        (used : ∀ u ∈ use, evalBitsW env t 1 [.net u] = 1#1) :
        (r t).sees (pins.view rtl env t) (evalBitsW env t 5 (bus 5 a)) =
          some ((Answer.mk (evalBitsW env t 32 (bus 32 (b + 100))) (evalBitsW env t 1 [.net (b + 2)])
            (evalBitsW env t 1 [.net (b + 21)])).value (pins.view rtl env t).choice.word
              (evalBitsW env t 32 (bus 32 100))) := by
      obtain ⟨last, known, answer⟩ := operand_right (fill := (pins.view rtl env t).choice.word)
        (hq t).1 op (flag t) (notWr t) hrf ok used
      have wrote : ∀ i, hit (q t).length (shown env t) (evalBitsW env t 5 (bus 5 a)) i → i = 0 →
          (pins.view rtl env t).writes = evalBitsW env t 1 [.net 3] := by
        rintro i hh rfl
        simp only [hit, decide_eq_true_eq] at hh
        simp [writes, hh.1]
      rw [answer, sees_eq (d := shown env t) (good t) (three t) (fun i b hb => (hq t).1.data i b hb)
        (fun real => (fillsv t).trans (h.1 ((good t).last real).1)) last
        (fun i hi hh => (known i hi hh).imp_right fun ⟨z, w⟩ => ⟨z, (wrote i hh z).trans w⟩)]
      simp only [r, show (pins.view rtl env t).wrData = evalBitsW env t 32 (bus 32 100) from rfl]
      by_cases hh : hit (q t).length (shown env t) (evalBitsW env t 5 (bus 5 a)) 0
      · rw [wrote 0 hh rfl]
      · simp only [hh]
        rfl
    refine ⟨fun full => (fillsv t).trans (h.1 full), ?_, fun two => ?_⟩
    · exact sees (a := 40) (rf := 400) (b := 600) op₁ (hr _ List.mem_cons_self t) h.2.1 (by simp)
    · exact sees (a := 45) (rf := 432) (b := 800) op₂
        (hr _ (List.mem_cons_of_mem _ List.mem_cons_self) t) h.2.2 fun u hu => by
          rw [List.mem_singleton.mp hu]
          exact two

theorem rtl_tracks {env} (hv : rtl.valid env) (asked : ∀ t, Asked (pins.view rtl env t)) :
    ∃ Inv, Tracks (boardRegs "x") (.line order) (fun t => pins.handshakes (pins.view rtl env t)) Inv := by
  obtain ⟨r, hs, hr⟩ := rtl_computes hv asked
  exact ⟨_, machine_obeys.tracks hs hr⟩

end Graphiti.AtomicActions.Rv32.Board

#print axioms Graphiti.AtomicActions.Rv32.Board.rtl_tracks
