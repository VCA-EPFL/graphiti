/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Config

/-!
# Block memories

A block memory has 18432 bits and two sides, each with its own clock, address and data.  Five of its forms are described; all are an assumption about
the chip, and follow the rules of Yosys (`brams_16kd.txt` and `brams_map_16kd.v`), which has no model that can be simulated.

- `one`: only side A is used, with 1024 words of 18 bits.  A write and a read are the same access: the read gives the word from before the write.
- `two`: side A writes and side B reads, with 512 words of 36 bits.
- `fixed`: the same, and side A is switched off, so the words never change.
- `bytes`: only side B reads, with 2048 words of 9 bits that never change.
- `nibbles`: only side A is used, with 4096 words of 4 bits.  Two of them are in each group of 9 bits, whose last bit is not used.  There is no enable for a part of
  such a word, but the first pin that selects the memory is a wire.

**What a memory holds at first** is not in the text of its tile but in a part of its own, `.bram_init`, with 2048 words of 9 bits.  The setting `WID` is
the number of this part, its lowest digit first.  A larger word is several of these, the first one in the lowest digits.  So `Contents` can be
changed without a change of the circuit.

Each write has an enable for each group of 9 bits.  An output keeps its value while its side is not enabled.

**What is not known has any value**: in the form `two`, what is read from a word in the cycle in which it is
written.  Neither the documents nor Yosys say which one of the old and the new word it is.  The output then has any value until the next read
(`clash`).  Wires that nothing drives give this value.

**The pins that select a memory** (`CSDECODE`).  The memory does something only when its three pins have the values of this setting.  Like `WID`, the text has the lowest
digit first: nextpnr reverses both.  In the form `nibbles` the first pin has to be 0.  When it is 1 nothing is written.  What such an access reads is said nowhere, so
it is any word, which stays until the next access like every other one.

**Output registers** (`REGMODE`).  In all forms but `two`, the outputs can come from registers that take the word that was read a cycle later.  Each
side has its own clock and its own enable `OCE` for them.  In the form `fixed` the lower 18 bits leave through side A, and so they go through its register.
Assumption: `OCE` alone loads the register, also in a cycle in which the memory itself is not enabled (table 4.3 of the technical note FPGA-TN-02204 calls it
the clock enable for the output clock).  What a register has at first has any value.

**The pin for writes** has no meaning in the form `two`: nextpnr leaves it without a value, and says nothing about it in the text.  That the enable of side A is
enough there is an assumption.

**Constants.**  An unused side, a reset, and the pins that select a memory are tied to constants in the text.  A memory for which this is not so is not
described: its outputs have any value.
-/

namespace Graphiti.Ecp5

open Graphiti.RTLIL.Json

/-- Move a side to its place. -/
def Side.at (s : Side) (o : Wire) : Side :=
  ⟨s.addr.map (o + ·), s.data.map (o + ·), s.out.map (o + ·), s.select.map (o + ·), o + s.clk, o + s.enable, o + s.write, o + s.reset, o + s.load⟩

/-- What the memories hold at first: number of the memory, word of 9 bits, digit. -/
abbrev Contents := Nat → Nat → Nat → Bool

inductive Form where
  | one | two | fixed | bytes | nibbles

structure Memory where
  form : Form
  a : Side
  b : Side
  /-- The first of the wires inside. -/
  inside : Wire
  number : Nat
  /-- Do the outputs come from registers? -/
  registers : Bool

namespace Memory

/-- The first contents of `n` words with `k` times 9 bits. -/
def start (f : Nat → Nat → Bool) (k n : Nat) : List (Nat × Nat × Bool) :=
  (List.range n).flatMap fun a => (List.range (9 * k)).map fun i => (a, i, f (k * a + i / 9) (i % 9))

/-- The enables of the groups of 9 bits, for each bit. -/
def lanes (w : List Wire) : List Bit := w.flatMap fun e => List.replicate 9 (.net e)

/-- A write port that is always clocked by the rising edge. -/
def port (clk : Wire) (addr data : List Wire) (en : List Bit) : MemWrPort :=
  { clkBits := [.net clk], addrBits := addr.map .net, dataBits := data.map .net, enBits := en }

/-- A read gives the word from before the edge. -/
def reader (clk en : Wire) (addr out : List Wire) : MemRdPort :=
  { clkEnable := true, clkBits := [.net clk], transpMask := [false], ceOverSrst := false, srstVal := 0, initBits := [], enBits := [.net en], srstBits := [.zero]
    addrBits := addr.map .net, dataBits := out.map .net }

/-- The output register of a side. -/
def latch (s : Side) (word : List Wire) : Cell := ⟨"", .dffe s.out.length true true [.net s.clk] (word.map .net) [.net s.load] (s.out.map .net)⟩

/-- Side A alone.  `i` is the first of the wires inside, and `r` says that there are output registers. -/
def one (f : Nat → Nat → Bool) (a : Side) (i : Wire) (r : Bool) : List Cell :=
  let on := (List.range 2).map (i + ·)
  let word := if r then (List.range 18).map (i + 2 + ·) else a.out
  let addr := a.addr.drop 4
  (on.zip a.addr).map (fun w => lut 0b10000000 [.net a.enable, .net a.write, .net w.2] w.1) ++
    [⟨"", .mem 18 1024 0 10 (start f 2 1024) [port a.clk addr a.data (lanes on)] [reader a.clk a.enable addr word]⟩] ++ if r then [latch a word] else []

/-- Side A writes, and side B reads. -/
def two (f : Nat → Nat → Bool) (a b : Side) (i : Wire) : List Cell :=
  let on := (List.range 4).map (i + ·)
  let same := i + 4
  let any := i + 5
  let next := i + 6
  let clash := i + 7
  let out := a.out ++ b.out
  let word := (List.range 36).map (i + 8 + ·)
  let unknown := (List.range 36).map (i + 44 + ·)
  (on.zip a.addr).map (fun w => lut 0b1000 [.net a.enable, .net w.2] w.1) ++
    [⟨"", .mem 36 512 0 9 (start f 4 512) [port a.clk (a.addr.drop 5) (a.data ++ b.data) (lanes on)] [reader b.clk b.enable (b.addr.drop 5) word]⟩,
      ⟨"", .binary .eq false false 9 9 1 ((a.addr.drop 5).map .net) ((b.addr.drop 5).map .net) [.net same]⟩,
      lut 0b1111111111111110 (on.map .net) any,
      -- a read makes `clash` new, and otherwise it stays
      lut 0b1000111110001000 [.net same, .net any, .net clash, .net b.enable] next,
      ⟨"", .sdffe 1 true true true 0 [.net b.clk] [.net next] [.one] [.zero] [.net clash]⟩] ++
    (List.range 36).map fun n => choose (word.getD n 0) (unknown.getD n 0) clash (out.getD n 0)

/-- Side B reads, and nothing writes. -/
def fixed (f : Nat → Nat → Bool) (a b : Side) (i : Wire) (r : Bool) : List Cell :=
  let low := if r then (List.range 18).map (i + ·) else a.out
  let high := if r then (List.range 18).map (i + 18 + ·) else b.out
  [⟨"", .mem 36 512 0 9 (start f 4 512) [] [reader b.clk b.enable (b.addr.drop 5) (low ++ high)]⟩] ++ if r then [latch a low, latch b high] else []

/-- Side B reads words of 9 bits, and nothing writes. -/
def bytes (f : Nat → Nat → Bool) (b : Side) (i : Wire) (r : Bool) : List Cell :=
  let word := if r then (List.range 9).map (i + ·) else b.out.take 9
  [⟨"", .mem 9 2048 0 11 (start f 1 2048) [] [reader b.clk b.enable (b.addr.drop 3) word]⟩] ++ if r then [latch { b with out := b.out.take 9 } word] else []

/-- The first contents of 4096 words with 4 bits. -/
def smallStart (f : Nat → Nat → Bool) : List (Nat × Nat × Bool) :=
  (List.range 4096).flatMap fun a => (List.range 4).map fun i => (a, i, f (a / 2) (4 * (a % 2) + i))

/-- An access takes the pin that selects the memory, and four bits that nothing drives, from `i + 6`. -/
def unknown (a : Side) (i : Wire) : Cell :=
  ⟨"", .dffe 5 true true [.net a.clk] (.net (a.select.getD 0 0) :: (List.range 4).map fun n => .net (i + 6 + n)) [.net a.enable] ((List.range 5).map fun n => .net (i + 1 + n))⟩

/-- Side A alone, with words of 4 bits.  It does something when the first pin that selects it is 0. -/
def nibbles (f : Nat → Nat → Bool) (a : Side) (i : Wire) (r : Bool) : List Cell :=
  let word := (List.range 4).map (i + 10 + ·)
  let shown := if r then (List.range 4).map (i + 14 + ·) else a.out.take 4
  [lut 0b00001000 [.net a.enable, .net a.write, .net (a.select.getD 0 0)] i, unknown a i,
    ⟨"", .mem 4 4096 0 12 (smallStart f) [port a.clk (a.addr.drop 2) (a.data.take 4) (List.replicate 4 (.net i))] [reader a.clk a.enable (a.addr.drop 2) word]⟩] ++
    ((List.range 4).map fun n => choose (i + 10 + n) (i + 2 + n) (i + 1) (shown.getD n 0)) ++ if r then [latch { a with out := a.out.take 4 } shown] else []

/-- **The circuit of a block memory.** -/
def cells (contents : Contents) (m : Memory) : List Cell :=
  match m.form with
  | .one => one (contents m.number) m.a m.inside m.registers
  | .two => two (contents m.number) m.a m.b m.inside
  | .fixed => fixed (contents m.number) m.a m.b m.inside m.registers
  | .bytes => bytes (contents m.number) m.b m.inside m.registers
  | .nibbles => nibbles (contents m.number) m.a m.inside m.registers

end Memory

namespace Text

/-- The settings that all forms need.  `tied` says which wires are constant, and `free` how many of the pins that select the memory are not. -/
def quiet (t : Text) (m s : Name) (side : Side) (tied : Wire → Option Bool) (free : Nat := 0) (decode : Nat := 0b111) : Bool :=
  let inverted : Bool := t.enums.enum [m, n!".RST", s, n!"MUX"] (Name.join [n!"RST", s]) = n!"INV"
  let direct := fun (pin : Name) => t.enums.enum [m, n!".", pin, n!"MUX"] pin = pin
  tied side.reset == some inverted && (side.select.drop free).all (tied · == some true) && find t.words (Name.join [m, n!".CSDECODE_", s]) == some decode &&
    direct (Name.join [n!"CE", s]) && direct (Name.join [n!"CLK", s]) &&
    [n!"0", n!"1", n!"2", n!"3"].all fun i => direct (Name.join [n!"AD", s, i])

/-- Do the outputs of these sides come from registers? -/
def registers (t : Text) (m : Name) (sides : List Name) : Option Bool :=
  let mode := fun s => t.enums.enum [m, n!".REGMODE_", s] n!"NOREG"
  let direct := fun (pin : Name) => t.enums.enum [m, n!".", pin, n!"MUX"] pin = pin
  if sides.all (mode · == n!"NOREG") then some false
  else if sides.all fun s => mode s == n!"OUTREG" && direct (Name.join [n!"OCE", s]) && direct (Name.join [n!"CLK", s]) then some true
  else none

/-- This pin is always 0.  The text inverts it, or not. -/
def low (t : Text) (m pin : Name) (w : Wire) (tied : Wire → Option Bool) : Bool :=
  tied w == some (t.enums.enum [m, n!".", pin, n!"MUX"] pin = n!"INV" : Bool)

/-- **What the text of a block memory means.**  `m` is its name, and `i` the first wire for its inside. -/
def memory (t : Text) (m : Name) (a b : Side) (tied : Wire → Option Bool) (i : Wire) : List Memory :=
  let number := (List.range 9).foldl (fun n k => 2 * n + (((find t.words (Name.join [m, n!".WID"])).getD 0).testBit k).toNat) 0
  let mode := t.enums.enum [m, n!".MODE"] n!"NONE"
  if mode = n!"DP16KD" ∧ t.quiet m n!"A" a tied ∧ (tied b.clk).isSome ∧ t.enums.enum [m, n!".DP16KD.DATA_WIDTH_A"] n!"18" = n!"18" ∧
      t.enums.enum [m, n!".DP16KD.WRITEMODE_A"] n!"" = n!"READBEFOREWRITE" ∧ t.enums.enum [m, n!".WEAMUX"] n!"WEA" = n!"WEA" then
    (t.registers m [n!"A"]).toList.map (⟨.one, a, b, i, number, ·⟩)
  else if mode = n!"DP16KD" ∧ t.quiet m n!"A" a tied 1 0b011 ∧ t.low m n!"CEB" b.enable tied ∧ t.enums.enum [m, n!".DP16KD.DATA_WIDTH_A"] n!"18" = n!"4" ∧
      t.enums.enum [m, n!".DP16KD.WRITEMODE_A"] n!"" = n!"READBEFOREWRITE" ∧ t.enums.enum [m, n!".WEAMUX"] n!"WEA" = n!"WEA" then
    (t.registers m [n!"A"]).toList.map (⟨.nibbles, a, b, i, number, ·⟩)
  else if mode = n!"DP16KD" ∧ t.quiet m n!"B" b tied ∧ t.low m n!"CEA" a.enable tied ∧ t.low m n!"WEB" b.write tied ∧
      t.enums.enum [m, n!".DP16KD.DATA_WIDTH_B"] n!"18" = n!"9" then
    (t.registers m [n!"B"]).toList.map (⟨.bytes, a, b, i, number, ·⟩)
  else if mode = n!"PDPW16KD" ∧ t.quiet m n!"B" b tied ∧ t.enums.enum [m, n!".PDPW16KD.DATA_WIDTH_R"] n!"" = n!"36" then
    if t.low m n!"CEA" a.enable tied ∧ t.low m n!"RSTA" a.reset tied then (t.registers m [n!"A", n!"B"]).toList.map (⟨.fixed, a, b, i, number, ·⟩)
    else if t.quiet m n!"A" a tied ∧ t.registers m [n!"A", n!"B"] = some false then [⟨.two, a, b, i, number, false⟩] else []
  else []

end Text

end Graphiti.Ecp5
