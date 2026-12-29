/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Ecp5.Blocks
import Graphiti.Projects.Ecp5.Gather

/-!
# A placed and routed chip does what its netlist does: the parts

`Graphiti/Projects/Ecp5` says what the text of a routed chip means.  Here each part of a netlist is compared with the slice where it was placed.

`wires` is a map from the wires of the netlist to those of the chip.  It comes from the place and route tool, and nothing is assumed about it: `Fits` is what the
kernel checks, and `holds` says that the part then does in the chip what it does in the netlist.  Tables are compared by their values, so the
router can exchange the inputs of a table.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL Graphiti.RTLIL.Json

abbrev Part := AtomicActions.Ecp5.Cell

/-! ## Tables with other inputs -/

/-- The digits of the 16 rows for the four inputs. -/
def patterns : List Nat := [43690, 52428, 61680, 65280]

def sameBit : Bit → Bit → Bool
  | .net a, .net b => a.beq b
  | .zero, .zero => true
  | .one, .one => true
  | _, _ => false

theorem sameBit_eq {a b : Bit} (h : sameBit a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [sameBit, Nat.beq_eq]

def sameBits : List Bit → List Bit → Bool
  | [], [] => true
  | a :: l, b :: m => match sameBit a b with
    | true => sameBits l m
    | false => false
  | _, _ => false

theorem sameBits_eq {l m : List Bit} (h : sameBits l m = true) : l = m := by
  induction l generalizing m with
  | nil => cases m <;> simp_all [sameBits]
  | cons a l ih => cases m <;> simp only [sameBits, Bool.false_eq_true] at h; split at h <;> grind [sameBit_eq]

/-- The values of `b` in all rows, when the inputs of the rows are `ins`. -/
def column (b : Bit) : (ins : List Bit) → (patterns : List Nat) → Option Nat
  | a :: l, p :: ps => match sameBit a b with
    | true => some p
    | false => column b l ps
  | _, _ => match b with
    | .zero => some 0
    | .one => some 65535
    | _ => none

/-- The columns of some wires, the last one first. -/
def columns (ins : List Bit) : List Bit → List Nat → Option (List Nat)
  | [], done => some done
  | b :: l, done => match column b ins patterns with
    | some c => columns ins l (c :: done)
    | none => none

/-- The column of a table whose inputs have these columns, the highest digit first. -/
def compose : List Nat → (table : Nat) → Nat
  | [], t => match t % 2 with
    | 0 => 0
    | _ => 65535
  | [c], t => match t % 4 with
    | 0 => 0
    | 1 => c ^^^ 65535
    | 2 => c
    | _ => 65535
  | c :: l, t => now! (2 ^ 2 ^ l.length) fun s => now! (compose l (t % s)) fun lo => now! (compose l (t / s)) fun hi => (hi &&& c) ||| (lo &&& (c ^^^ 65535))

/-- The table `t` with the inputs `ins` is the table `t'` with the inputs `ins'`. -/
def agree (t : Nat) (ins : List Bit) (t' : Nat) (ins' : List Bit) : Bool :=
  match columns ins ins [], columns ins ins' [] with
  | some c, some c' => (compose c t).beq (compose c' t')
  | _, _ => false

variable {v : Bit → Bool}

/-- The number of the row for the values `v`. -/
def rowOf (v : Bit → Bool) : List Bit → Nat
  | [] => 0
  | b :: l => (v b).toNat + 2 * rowOf v l

theorem rowOf_lt (l : List Bit) : rowOf v l < 2 ^ l.length := by
  induction l with
  | nil => simp [rowOf]
  | cons b l ih => simp only [rowOf, List.length_cons]; cases v b <;> grind

theorem rowOf_eval {env : NetEnv} {t : Nat} (l : List Bit) : evalBitsNat env t l = rowOf (evalBit env t) l := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [evalBitsNat, rowOf, ih]; cases evalBit env t b <;> simp

theorem ones_bit {r : Nat} (h : r < 16) : Nat.testBit 65535 r = true := by
  have : ∀ r < 16, Nat.testBit 65535 r = true := by decide
  exact this r h

/-- The number of the row, from the columns with the highest digit first. -/
def rowIn (r : Nat) : List Nat → Nat
  | [] => 0
  | c :: l => 2 ^ l.length * (c.testBit r).toNat + rowIn r l

theorem rowIn_lt (r : Nat) (l : List Nat) : rowIn r l < 2 ^ l.length := by
  induction l with
  | nil => simp [rowIn]
  | cons c l ih => simp only [rowIn, List.length_cons, Nat.pow_succ]; cases c.testBit r <;> simp <;> omega

theorem compose_bit {r : Nat} (h : r < 16) (l : List Nat) (t : Nat) : (compose l t).testBit r = t.testBit (rowIn r l) := by
  induction l generalizing t with
  | nil =>
    simp only [compose, rowIn, Nat.testBit_zero]
    split <;> simp_all [ones_bit]
  | cons c l ih =>
    cases l with
    | nil =>
      have : t.testBit (rowIn r [c]) = (t % 4).testBit (rowIn r [c]) := by
        rw [show 4 = 2 ^ 2 from rfl, Nat.testBit_mod_two_pow]
        simp [rowIn, Bool.toNat_lt]
      rw [this]
      have lt : t % 4 < 4 := Nat.mod_lt _ (by omega)
      simp only [compose, rowIn, List.length_nil]
      generalize t % 4 = u at lt ⊢
      cases e : c.testBit r <;> rcases (by omega : u = 0 ∨ u = 1 ∨ u = 2 ∨ u = 3) with rfl | rfl | rfl | rfl <;>
        simp [e, ones_bit h, Nat.testBit_xor] <;> decide
    | cons d l =>
      have lt := rowIn_lt r (d :: l)
      simp only [compose, now!_eq, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor, ones_bit h, ih, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow, lt]
      rw [rowIn.eq_2 r c]
      cases c.testBit r <;> simp [Nat.add_comm]

variable {ins : List Bit}

theorem column_bit (zero : v .zero = false) (one : v .one = true) {r : Nat} (h : r < 16) {b : Bit} {c : Nat} {ps : List Nat}
    (p : ∀ x ∈ ins.zip ps, x.2.testBit r = v x.1) (e : column b ins ps = some c) : c.testBit r = v b := by
  fun_induction column b ins ps <;> (try simp only [List.zip_cons_cons, List.forall_mem_cons] at p) <;> grind [sameBit_eq, ones_bit]

/-- The patterns are the digits of the rows. -/
theorem patterns_bit (h : ins.length ≤ 4) : ∀ x ∈ ins.zip patterns, x.2.testBit (rowOf v ins) = v x.1 := by
  match ins, h with
  | [], _ => simp
  | [a], _ => simp only [patterns, rowOf, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons]; cases v a <;> simp <;> decide
  | [a, b], _ => simp only [patterns, rowOf, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons]; cases v a <;> cases v b <;> simp <;> decide
  | [a, b, c], _ =>
    simp only [patterns, rowOf, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons]
    cases v a <;> cases v b <;> cases v c <;> simp <;> decide
  | [a, b, c, d], _ =>
    simp only [patterns, rowOf, List.zip_cons_cons, List.zip_nil_left, List.forall_mem_cons]
    cases v a <;> cases v b <;> cases v c <;> cases v d <;> simp <;> decide

theorem columns_row (zero : v .zero = false) (one : v .one = true) (h : ins.length ≤ 4) {l : List Bit} {done cs : List Nat} (e : columns ins l done = some cs) :
    cs.length = l.length + done.length ∧ rowIn (rowOf v ins) cs = 2 ^ done.length * rowOf v l + rowIn (rowOf v ins) done := by
  have lt : rowOf v ins < 16 := (rowOf_lt ins).trans_le (Nat.pow_le_pow_right (n := 2) (by omega) h)
  induction l generalizing done with
  | nil => simp_all [columns, rowOf]
  | cons b l ih =>
    simp only [columns] at e
    split at e
    · next c hc =>
      have := column_bit zero one lt (patterns_bit h) hc
      obtain ⟨n, r⟩ := ih e
      refine ⟨by simp [n]; omega, ?_⟩
      rw [r]
      simp only [rowIn, rowOf, List.length_cons, this, Nat.pow_succ]
      grind
    · simp at e

/-- **What the comparison means.** -/
theorem agree_sound (zero : v .zero = false) (one : v .one = true) (h : ins.length ≤ 4) {t t' : Nat} {ins' : List Bit} (e : agree t ins t' ins' = true) :
    t.testBit (rowOf v ins) = t'.testBit (rowOf v ins') := by
  have lt : rowOf v ins < 16 := (rowOf_lt ins).trans_le (Nat.pow_le_pow_right (n := 2) (by omega) h)
  unfold agree at e
  split at e
  · next c c' hc hc' =>
    have := congrArg (·.testBit (rowOf v ins)) (Nat.beq_eq ▸ e)
    simpa [compose_bit lt, (columns_row zero one h hc).2, (columns_row zero one h hc').2, rowIn] using this
  · simp at e

/-! ## The check for one part -/

section

variable (T : Table) (tiles : Book Block) (wires : Table)

/-- The wire of the chip for a wire of the netlist. -/
def goal : Bit → Bit
  | .zero => .zero
  | .one => .one
  | .net n => Table.meaning 0 (wires.read n)
  | .x => Table.meaning 0 (wires.read 0)
  | .z => Table.meaning 0 (wires.read 1)

/-- What drives a wire of the chip. -/
def origin : Bit → Bit
  | .net n => now! n (T.look 6)
  | b => b

/-- Give the slice `k` of the tile `q` to `f`. -/
def withSlice (q k : Nat) (f : Slice → Bool) : Bool :=
  match tiles.get q with
  | some b => match b.page.beq q with
    | true => match b.text.plain with
      | true => match (b.text.slices.getD 2 {}).writes with
        | true => f ((b.text.slices.getD k {}).slice true true (k < 2))
        | false => f ((b.text.slices.getD k {}).slice true false (k < 2))
      | false => match (b.text.slices.getD 2 {}).writes with
        | true => f ((b.text.slices.getD k {}).slice false true (k < 2))
        | false => f ((b.text.slices.getD k {}).slice false false (k < 2))
    | false => false
  | none => false

/-- Give the slice that drives the wire `b` to `f`, with the first wire of its tile, and the number of the wire among those from `first` on. -/
def at! (first : Nat) (b : Bit) (f : (o i : Nat) → Slice → Bool) : Bool :=
  match b with
  | .net w => now! (w % 512 - first) fun i => now! (512 * (w / 512)) fun o => match Nat.blt i 8 && (first + i).beq (w % 512) with
    | true => withSlice tiles (w / 512) (i / 2) (f o i)
    | false => false
  | _ => false

def Slice.halfOf (s : Slice) (i : Nat) : Half :=
  match i % 2 with
  | 0 => s.lo
  | _ => s.hi

def tableFits (s : Slice) (o i init : Nat) (ins : List Bit) : Bool :=
  match s.mode with
  | .logic => agree (s.halfOf i).table (((s.halfOf i).ins o i).map (origin T)) init (ins.map (goal wires))
  | _ => false

/-- One digit of a carry chain. -/
def digitFits (h : Half) (o i init : Nat) (a b c d : Bit) : Bool :=
  match h.inject with
  | false => agree h.table ((h.ins o i).map (origin T)) init ([a, b, c, d].map (goal wires)) &&
      agree (h.table % 16) (((h.ins o i).take 2).map (origin T)) (init % 16) ([a, b].map (goal wires))
  | true => false

def enableFits (e : Enable) (pin : Bit) (ce : AtomicActions.Ecp5.Enable) : Bool :=
  match e, ce with
  | .always, .always => true
  | .wire, .high b => sameBit pin (goal wires b)
  | .inverted, .low b => sameBit pin (goal wires b)
  | _, _ => false

/-- A digit of a small memory that is always 0, and that has no place in the chip. -/
def spare (init k : Nat) (d q : Bit) : Bool :=
  sameBit .zero (goal wires q) && sameBit .zero (goal wires d) && (List.range 16).all fun a => !init.testBit (4 * a + k)

def memoryFits (init k : Nat) (wck wre : Bit) (wad rad : List Bit) (d q : Bit) : Bool :=
  at! tiles 56 (goal wires q) fun o i s => match s.mode, s.write with
    | .memory, .wire =>
      let pins := (s.halfOf i).ins o i
      Nat.blt i 4 && sameBit (origin T (.net (o + 89))) (goal wires wck) && sameBit (origin T (.net (o + 91))) (goal wires wre) &&
        sameBits ([pin o 4 3, pin o 4 1, pin o 4 2, pin o 4 0].map fun w => origin T (.net w)) (wad.map (goal wires)) &&
        sameBits ([3, 1, 2, 0].map fun j => origin T (pins.getD j .zero)) (rad.map (goal wires)) &&
        sameBit (origin T (.net (pin o 5 ([2, 0, 3, 1].getD i 0)))) (goal wires d) &&
        (List.range 16).all fun a => (s.halfOf i).table.testBit (memoryRow a) == init.testBit (4 * a + k)
    | _, _ => false

/-- **The part does in the chip what it does in the netlist.** -/
def fits : Part → Bool
  | .lut4 init a b c d z => at! tiles 56 (goal wires z) fun o i s => tableFits T wires s o i init [a, b, c, d]
  | .pfumx blut alut c0 z => at! tiles 64 (goal wires z) fun o i _ =>
      (i % 2).beq 0 && sameBit (.net (outF o i)) (goal wires blut) && sameBit (.net (outF o (i + 1))) (goal wires alut) &&
        sameBit (origin T (.net (pinM o i))) (goal wires c0)
  | .l6mux21 d0 d1 sd z => at! tiles 64 (goal wires z) fun o i _ =>
      (i % 2).beq 1 && sameBit (origin T (.net (wideA o (i / 2)))) (goal wires d0) && sameBit (origin T (.net (wideB o (i / 2)))) (goal wires d1) &&
        sameBit (origin T (.net (pinM o i))) (goal wires sd)
  | .ccu2c init0 init1 cin a0 b0 c0 d0 a1 b1 c1 d1 s0 s1 cout => at! tiles 56 (goal wires s0) fun o i s => match s.mode with
    | .carry => (i % 2).beq 0 && sameBit (.net (outF o (i + 1))) (goal wires s1) && sameBit (.net (carryOut o (i / 2))) (goal wires cout) &&
        sameBit (origin T (.net (carryIn o (i / 2)))) (goal wires cin) && digitFits T wires s.lo o i init0 a0 b0 c0 d0 && digitFits T wires s.hi o (i + 1) init1 a1 b1 c1 d1
    | _ => false
  | .ff set ce clk lsr di q => at! tiles 48 (goal wires q) fun o i s => match (s.halfOf i).reg with
    | some r => (r.set == set) && sameBit (origin T (.net (if r.direct then pinM o i else pinF o i))) (goal wires di) &&
        sameBit (origin T (.net (pinLSR o (i / 2)))) (goal wires lsr) && enableFits wires s.enable (origin T (.net (pinCE o (i / 2)))) ce &&
        sameBit (origin T (.net (pinCLK o (i / 2)))) (goal wires clk)
    | none => false
  | .dpr16x4 init wck wre wad di rad out => (List.range 4).all fun k =>
      spare wires init k (di.getD k .zero) (out.getD k .zero) || memoryFits T tiles wires init k wck wre wad rad (di.getD k .zero) (out.getD k .zero)

/-! ### What place and route adds

Constants come from tables, and a carry chain gets a slice at its start and at its end.  Their outputs are equal to a constant or to another wire. -/

/-- The column of the table `t` with the inputs `l`, when the rows are for `ins`. -/
def value (ins : List Bit) (t : Nat) (l : List Bit) : Option Nat := (columns ins l []).map (compose · t)

/-- The column for the output of `Half.carry`. -/
def carried (p g cin : Nat) (inject : Bool) : Nat :=
  (p &&& cin) ||| ((p ^^^ 65535) &&& (match inject with | true => 0 | false => g))

/-- The wire `w` is equal to `b`. -/
def added (w : Wire) (b : Bit) : Bool :=
  now! (512 * (w / 512)) fun o => match Nat.ble 84 (w % 512) with
    | true => now! (w % 512 - 84) fun k => match Nat.blt k 4 with
      | true => withSlice tiles (w / 512) k fun s => match s.mode with
        | .carry =>
          let cin := origin T (.net (carryIn o k))
          let ins := [b, cin]
          let lo := (s.lo.ins o (2 * k)).map (origin T)
          let hi := (s.hi.ins o (2 * k + 1)).map (origin T)
          match value ins s.lo.table lo, value ins (s.lo.table % 16) (lo.take 2), value ins s.hi.table hi, value ins (s.hi.table % 16) (hi.take 2),
              column cin ins patterns, column b ins patterns with
          | some p, some g, some p', some g', some c, some r => (carried p' g' (carried p g c s.lo.inject) s.hi.inject).beq r
          | _, _, _, _, _, _ => false
        | _ => false
      | false => false
    | false => at! tiles 56 (.net w) fun o i s => match s.mode, b with
      | .logic, .zero => agree (s.halfOf i).table (((s.halfOf i).ins o i).map (origin T)) 0 []
      | .logic, .one => agree (s.halfOf i).table (((s.halfOf i).ins o i).map (origin T)) 1 []
      | .carry, _ => match i % 2, s.lo.inject with
        | 0, false =>
          let cin := origin T (.net (carryIn o (i / 2)))
          match value [b, cin] s.lo.table ((s.lo.ins o i).map (origin T)), column cin [b, cin] patterns, column b [b, cin] patterns with
          | some p, some c, some r => (p ^^^ c).beq r
          | _, _, _ => false
        | _, _ => false
      | _, _ => false

end

/-- Check what was added, and write it into the table.  The numbers are those of `Table.meaning`. -/
def extend (tiles : Book Block) (l : List (Wire × Nat)) (T : Table) (k : Table → Bool) : Bool :=
  match l with
  | [] => k T
  | (w, n) :: l => match added T tiles w (Table.meaning w n) with
    | true => T.add 1 [(w, n)] fun T => extend tiles l T k
    | false => false

/-! ## Block memories -/

section

variable (T : Table) (wires : Table)

def pinsFit (l : List Wire) (m : List Bit) : Bool := sameBits (l.map fun w => origin T (.net w)) (m.map (goal wires))

def outsFit (l : List Wire) (m : List Bit) : Bool := sameBits ((l.take m.length).map .net) (m.map (goal wires))

/-- The outputs come from registers with the enable `load`, or there are no such registers. -/
def loadFits (m : Memory) : Option Bit → List Wire → Bool
  | none, _ => !m.registers
  | some load, l => m.registers && pinsFit T wires l (l.map fun _ => load)

/-- The block memory has the form of the one in the netlist, and is connected in the same way.  What it holds at first does not matter here. -/
def blockFits (m : Memory) : AtomicActions.Ecp5.BlockRam → Bool
  | .rom _ clk ce addr out load => match m.form with
    | .fixed => addr.length.beq 9 && out.length.ble 36 && pinsFit T wires [m.b.clk, m.b.enable] [clk, ce] && pinsFit T wires (m.b.addr.drop 5) addr &&
        outsFit wires (m.a.out ++ m.b.out) out && m.a.out.length.beq 18 && m.b.out.length.beq 18 && loadFits T wires m load [m.a.load, m.b.load]
    | .bytes => addr.length.beq 11 && out.length.ble 9 && pinsFit T wires [m.b.clk, m.b.enable] [clk, ce] && pinsFit T wires (m.b.addr.drop 3) addr &&
        outsFit wires (m.b.out.take 9) out && m.b.out.length.beq 18 && loadFits T wires m load [m.b.load]
    | _ => false
  | .ram _ clk ce we lanes addr di out load => match m.form with
    | .one => lanes.length.beq 2 && addr.length.beq 10 && di.length.beq 18 && out.length.ble 18 && pinsFit T wires [m.a.clk, m.a.enable, m.a.write] [clk, ce, we] &&
        pinsFit T wires (m.a.addr.take 2) lanes && pinsFit T wires (m.a.addr.drop 4) addr && pinsFit T wires m.a.data di && outsFit wires m.a.out out &&
        m.a.out.length.beq 18 && loadFits T wires m load [m.a.load]
    | _ => false
  | .nibble _ clk ce we off addr di out load => match m.form with
    | .nibbles => addr.length.beq 12 && di.length.beq 4 && out.length.ble 4 && pinsFit T wires [m.a.clk, m.a.enable, m.a.write, m.a.select.getD 0 0] [clk, ce, we, off] &&
        pinsFit T wires (m.a.addr.drop 2) addr && pinsFit T wires (m.a.data.take 4) di && outsFit wires (m.a.out.take 4) out && m.a.out.length.beq 18 &&
        loadFits T wires m load [m.a.load]
    | _ => false

end

end Graphiti.Ecp5
