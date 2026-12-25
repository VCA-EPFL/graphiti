/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Lowering.Lines

/-!
# Two instructions per cycle: the pieces

Words computed from words: the decoder, the unit that computes, the end of a shift, the bytes of a load
and of a store, and the choice of an operand.  `Netlist.lean` connects them to registers.

Words are chosen with `mux4` and `mux8`: on an ECP5 these are one and two slices for each bit.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Exp (mux mux4 mux8 rep lit)

/-! ## What an instruction is -/

/-- Bits 2 to 6 of the instruction. -/
def isOp (i : Exp 32) (n : Nat) : Exp 1 := (i.part 2 5).is n
def f3 (i : Exp 32) : Exp 3 := i.part 12 3

def isBr (i : Exp 32) := isOp i 0b11000
def isJal (i : Exp 32) := isOp i 0b11011
def isJalr (i : Exp 32) := isOp i 0b11001
def isLd (i : Exp 32) := isOp i 0b00000
def isSt (i : Exp 32) := isOp i 0b01000
def isLui (i : Exp 32) := isOp i 0b01101
def isAuipc (i : Exp 32) := isOp i 0b00101
/-- Arithmetic. -/
def isAr (i : Exp 32) := isOp i 0b00100 ||| isOp i 0b01100

/-- The instruction is legal, and a jump goes to a multiple of 4.  The processor stops at another one. -/
def isLegal (i : Exp 32) : Exp 1 :=
  let f := f3 i
  let low := (i.part 25 5 ++ i.bit 31).is 0
  (i.part 0 2).is 3 &&& (isBr i &&& ~~~(f.part 1 2).is 1 &&& ~~~i.bit 8 ||| isJal i &&& ~~~i.bit 21 |||
    isJalr i &&& f.is 0 ||| isLui i ||| isAuipc i ||| isLd i &&& ~~~(f.is 3 ||| f.is 6 ||| f.is 7) |||
    isSt i &&& ~~~(f.bit 2 ||| f.is 3) |||
    isOp i 0b00100 &&& mux (f.is 1) (low &&& ~~~i.bit 30) (~~~f.is 5 ||| low) |||
    isOp i 0b01100 &&& (low &&& (~~~i.bit 30 ||| f.is 0 ||| f.is 5)))

/-- It writes a register, other than `x0`. -/
def writes (i : Exp 32) : Exp 1 := ~~~(i.bit 5 &&& ~~~i.bit 4 &&& ~~~i.bit 2) &&& (i.part 7 5).any
/-- It reads its registers. -/
def uses₁ (i : Exp 32) : Exp 1 := ~~~(i.bit 2 &&& (i.bit 4 ||| i.bit 3))
def uses₂ (i : Exp 32) : Exp 1 := i.bit 5 &&& ~~~i.bit 2

/-- With the guess `g` ("it jumps"): it uses the unit for addresses. -/
def usesUnit (i : Exp 32) (g : Exp 1) : Exp 1 := isBr i ||| isJal i ||| isJalr i ||| isAuipc i ||| g
/-- Nothing may run in the same cycle after it. -/
def isLast (i : Exp 32) (g : Exp 1) : Exp 1 := isJalr i ||| g &&& ~~~isBr i &&& ~~~isJal i
/-- Nothing may run in the same cycle before it. -/
def isFirst (i : Exp 32) (g : Exp 1) : Exp 1 := ~~~i.bit 6 &&& ~~~i.bit 4 ||| isLast i g

/-- `i` may run in the same cycle as the instruction before it, which is known by its register, by `w`
("it writes one"), `u` ("it uses the unit") and `l` ("it is the last"). -/
def pairs (rd : Exp 5) (w u l : Exp 1) (i : Exp 32) (g : Exp 1) : Exp 1 :=
  isLegal i &&& ~~~(w &&& (uses₁ i &&& rd.eq (i.part 15 5) ||| uses₂ i &&& rd.eq (i.part 20 5))) &&&
    ~~~(u &&& usesUnit i g) &&& ~~~l &&& ~~~isFirst i g

/-! ## The control bits -/

/-- - `minus`: subtract; `uns`: compare without signs; `alt`: the shift copies the sign;
- the result is the sum (`sum`), a comparison (`less`), a shift (`right`, `left`), the word of the unit for
  addresses (`link`), the second operand (`lui`), or a bitwise operation (`both`, `either`);
- `late`: the result is complete one cycle later. -/
inductive Ctl where
  | minus | uns | alt | both | either | sum | less | right | left | lui | link | f3 | late

@[reducible] def Ctl.w : Ctl → Nat
  | .f3 => 3
  | _ => 1

def Ctl.all : List Ctl :=
  [.minus, .uns, .alt, .both, .either, .sum, .less, .right, .left, .lui, .link, .f3, .late]

def ctl (i : Exp 32) : (c : Ctl) → Exp c.w
  | .minus => isBr i ||| isAr i &&& ((f3 i).is 2 ||| (f3 i).is 3 ||| (f3 i).is 0 &&& i.bit 5 &&& i.bit 30)
  | .uns => mux (isBr i) (i.bit 13) (i.bit 12)
  | .alt => i.bit 30
  | .both => (f3 i).is 7
  | .either => (f3 i).is 6
  | .sum => mux (isAr i) ((f3 i).is 0) (~~~(i.bit 2 ||| i.bit 6))
  | .less => isAr i &&& ((f3 i).is 2 ||| (f3 i).is 3)
  | .right => isAr i &&& (f3 i).is 5
  | .left => isAr i &&& (f3 i).is 1
  | .lui => isLui i
  | .link => i.bit 6 ||| isAuipc i
  | .f3 => f3 i
  | .late => isLd i ||| isAr i &&& (i.part 12 2).is 1

/-- The number in the instruction, if it goes to the second operand. -/
def imm (i : Exp 32) : Exp 32 :=
  mux (i.bit 2 &&& i.bit 4) (i.part 12 20 ++ (0 : Exp 12))
    (rep 20 (i.bit 31) ++ (i.part 25 7 ++ mux (i.bit 5 &&& ~~~i.bit 2) (i.part 7 5) (i.part 20 5)))

/-- The number to add to the program counter. -/
def offset (i : Exp 32) : Exp 32 :=
  mux (i.bit 4) (i.part 12 20 ++ (0 : Exp 12))
    (mux (i.bit 3) (rep 12 (i.bit 31) ++ (i.part 12 8 ++ (i.bit 20 ++ (i.part 21 10 ++ (0 : Exp 1)))))
      (rep 20 (i.bit 31) ++ (i.bit 7 ++ (i.part 25 6 ++ (i.part 8 4 ++ (0 : Exp 1))))))

/-! ## The unit that computes -/

nets (n) 0: total 35, most 33, logic 32, word 32, result 32

namespace Alu2

/-- The operand `b` comes inverted if there is a subtraction. -/
def sum (n : Nat) : Exp 32 := (total n).part 1 32
def isLess (n : Nat) : Exp 1 := (total n).bit 33
def isMore (n : Nat) : Exp 1 := ~~~(most n).bit 32
/-- What comes in at the top of a shift. -/
def fill (c : (c : Ctl) → Exp c.w) (a : Exp 32) : Exp 1 := c .alt &&& (c .right &&& a.bit 31)

/-- The first half of a shift, by 16 places, is here; the other half is in `ending`. -/
def lines (n : Nat) (c : (c : Ctl) → Exp c.w) (a b link : Exp 32) : List Line :=
  let x := mux (c .uns) 0 (a.bit 31)
  let y := mux (c .uns) 1 (b.bit 31)
  let shift := c .right ||| c .left
  let turned := mux (c .left) a.rev a
  [ total n ::= ((0 : Exp 1) ++ (x ++ (a ++ (1 : Exp 1)))) + ((0 : Exp 1) ++ (y ++ (b ++ c .minus))),
    most n ::= (x ++ a) + (y ++ b),
    logic n ::= mux (c .link) link (mux (c .lui) b (mux (c .both) (a &&& b) (mux (c .either) (a ||| b) (a ^^^ b)))),
    word n ::= mux4 shift (shift &&& b.bit 4) (logic n) (logic n) turned (rep 16 (fill c a) ++ turned.part 16 16),
    result n ::= mux (c .less) ((0 : Exp 31) ++ isLess n) (mux (c .sum) (sum n) (word n)) ]

end Alu2

nets (n) 0: near 44, ended 32

/-- The other half of a shift: by `k` places, and `turn` if the bits are in the wrong order. -/
def ending (n : Nat) (w : Exp 32) (k : Exp 4) (turn fill : Exp 1) : List Line :=
  let e := rep 16 fill ++ w
  [ near n ::= mux4 (k.bit 1) (k.bit 0) (e.part 0 44) (e.part 1 44) (e.part 2 44) (e.part 3 44),
    ended n ::= mux8 turn (k.bit 3) (k.bit 2) ((near n).part 0 32) ((near n).part 4 32) ((near n).part 8 32)
      ((near n).part 12 32) ((near n).part 0 32).rev ((near n).part 4 32).rev ((near n).part 8 32).rev
      ((near n).part 12 32).rev ]

/-! ## Bytes -/

nets (n) 0: sign 1, taken 32

/-- What a load takes from the word `d`, for the size `f` and the low bits `o` of the address.
`d` comes late: it goes through two gates. -/
def takes (n : Nat) (d : Exp 32) (f : Exp 3) (o : Exp 2) : List Line :=
  let p := mux (f.bit 1) 0 o
  let half := f.bit 0 &&& ~~~f.bit 1
  let signed := ~~~f.bit 2 &&& ~~~(f.bit 0 &&& o.is 3)
  -- the top bit of the byte at `o`, or of the one after it
  [ sign n ::= mux4 (o.bit 1 ||| half &&& o.bit 0) (o.bit 0 ^^^ half) (d.bit 7) (d.bit 15) (d.bit 23) (d.bit 31),
    taken n ::= mux (f.bit 1) (d.part 16 16) (rep 16 (sign n &&& signed)) ++
      (mux (f.bit 0 ||| f.bit 1) (mux4 (p.bit 1) (p.bit 0) (d.part 8 8) (d.part 16 8) (d.part 24 8) 0) (rep 8 (sign n &&& signed)) ++
        mux4 (p.bit 1) (p.bit 0) (d.part 0 8) (d.part 8 8) (d.part 16 8) (d.part 24 8)) ]

/-- The word `d`, moved to the byte `o` of a word. -/
def placed (d : Exp 32) (f : Exp 3) (o : Exp 2) : Exp 32 :=
  let p := mux (f.bit 1) 0 o
  mux4 (p.bit 1) (p.bit 0) d (d.part 0 24 ++ (0 : Exp 8)) (d.part 0 16 ++ (0 : Exp 16)) (d.part 0 8 ++ (0 : Exp 24))

/-- The bytes to store. -/
def places (f : Exp 3) (o : Exp 2) : Exp 4 :=
  (f.bit 1 ||| o.is 3 ||| f.bit 0 &&& o.is 2) ++ ((f.bit 1 ||| o.is 2 ||| f.bit 0 &&& o.is 1) ++
    ((f.bit 1 ||| o.is 1 ||| f.bit 0 &&& o.is 0) ++ (f.bit 1 ||| o.is 0)))

end Graphiti.AtomicActions.Rv32.Dual
