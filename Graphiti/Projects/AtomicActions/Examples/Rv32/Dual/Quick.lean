/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Fast

/-!
# Two instructions per cycle, drawn for 200 MHz

The same stages as in `Netlist.lean` and `Fast.lean`, with less to do in each cycle:
- **memories** always take a request and answer in the next cycle.  Only then is this netlist right; the words that they answer go to a register at once;
- **operands**: which value an instruction reads is compared a cycle before it is in front;
- **registers**: two banks by the parity of the number, each written once in a cycle; a second result for the same bank waits in `pd`;
- **bytes and halves** of the memory are put in place after the cycle in which they arrive, and wait for a bank like a second result;
- **a wrong guess** of an address is found a cycle later (`wasBad`).
-/

namespace Graphiti.AtomicActions.Rv32.Dual
open Lowering
open Graphiti.RTLIL.Json
open Exp (mux mux4 mux8 rep lit)
namespace Quick
open Fast (low high mid same use' two rest0 rest1 first0 first1 firstF0 firstF1 new2 new3 one2 one3 may out)

/-! What the queue also knows of an instruction. -/
inductive More where | illA | illB | u1 | u2 | uB | wr | fU | fS | jR | jK
def More.at' : More → Nat | illA => 0 | u1 => 1 | u2 => 2 | illB => 3 | uB => 4 | wr => 5 | fU => 6 | fS => 7 | jR => 8 | jK => 9
def Mores : List More := [.illA, .illB, .u1, .u2, .uB, .wr, .fU, .fS, .jR, .jK]
def more (i : Nat) (f : More) : Exp 1 := .net (12000 + 20 * i + f.at') 1
def more' (i : Nat) (f : More) : Exp 1 := .net (12100 + 20 * i + f.at') 1

/-! What each word is: tables of at most 6 inputs. -/
nets (k) 0: a1 1, a2 1, a3 1, a4 1, a5 1, a6 1, illA 1, zero7 1, late7 1, need7 1, illB 1, unitOf' 1, lastOf 1, firstOf 1, rdSome 1, wr3 1, uses1 1, uses2 1, usesB 1, wr' 1
nets (k) 0: h1 1, m1 1, l1 1, h2 1, m2 1, l2 1, hits 1, kinds 1
nets 12495: jN0 1, jN1 1
nets (k) 20: okOp 1, okF 1, badB 1, wrongX 1, sh7 1, any7 1, f7 1, notS 1, jR' 1, jD 1
nets 12700: ext0 4, ext1 4, irespM 8, lastT 1, lastQ 1, gL 1, gZ 1, gJ 1, gY 1, tE1 1, tE2 1, gE1 1, gE2 1
def W0 := 12400
def W1 := 12430
def jK' (k : Nat) : Exp 1 := .net (12490 + (k - 12400) / 30) 1
def X0 := 12460 -- the last one, and word0
def X1 := 12470 -- the last one, and word1
def X01 := 12480 -- word0 and word1
def of (k : Nat) : More → Exp 1 | .illA => illA k | .illB => illB k | .u1 => uses1 k | .u2 => uses2 k | .uB => usesB k | .wr => wr' k | .fU => let i := if k = W0 then word0 else word1; i.bit 2 &&& i.bit 4 | .fS => (let i := if k = W0 then word0 else word1; i.bit 5 &&& ~~~i.bit 2) | .jR => jR' k | .jK => jK' k
def okOp' (i : Exp 32) : Exp 1 := isBr i ||| isJal i ||| isJalr i ||| isLui i ||| isAuipc i ||| isLd i ||| isSt i ||| isAr i
/-- The second register is an operand (of a legal instruction). -/
def uB' (i : Exp 32) : Exp 1 := i.bit 5 &&& ~~~i.bit 2 &&& (i.bit 6 ||| i.bit 4)
def uS (i : Exp 32) (g : Exp 1) : Exp 1 := i.bit 6 ||| ~~~i.bit 5 &&& i.bit 2 ||| g
def about (k : Nat) (i : Exp 32) (g : Exp 1) : List Line :=
  let b := i.bit; let f := f3 i
  [ okOp k ::= isBr i ||| isJal i ||| isJalr i ||| isLui i ||| isAuipc i ||| isLd i ||| isSt i ||| isAr i,
    -- a load, a store, a branch or a jump to a register: is `f3` right?
    okF k ::= mux (b 6) (mux (b 2) (f.is 0) (~~~(f.part 1 2).is 1)) (mux (b 5) (~~~f.bit 2 &&& ~~~f.is 3) (~~~(f.is 3 ||| f.is 6 ||| f.is 7))),
    illA k ::= ~~~okOp k ||| ~~~b 4 &&& ~~~b 3 &&& ~~~okF k,
    badB k ::= b 6 &&& ~~~b 2 &&& (b 8 ||| ~~~b 14 &&& b 13), wrongX k ::= b 3 &&& b 21 ||| ~~~(b 0 &&& b 1),
    sh7 k ::= ~~~b 6 &&& b 4 &&& ~~~b 2 &&& (b 5 ||| ~~~b 13 &&& b 12), any7 k ::= ~~~(i.part 25 5 ++ b 31).is 0, f7 k ::= b 30 &&& ~~~(f.is 5 ||| f.is 0 &&& b 5),
    illB k ::= badB k ||| wrongX k ||| sh7 k &&& (any7 k ||| f7 k),
    unitOf' k ::= uS i g, lastOf k ::= isLast i g, firstOf k ::= ~~~okOp' i ||| isFirst i g,
    rdSome k ::= (i.part 7 5).any, wr3 k ::= ~~~(b 5 &&& ~~~b 4 &&& ~~~b 2), wr' k ::= rdSome k &&& wr3 k,
    uses1 k ::= uses₁ i, uses2 k ::= uses₂ i, usesB k ::= uB' i ]
/-- Does the register `rd` meet one of the instruction `i`, which is the second of a pair? -/
def meets (k : Nat) (rd : Exp 5) (w : Exp 1) (i : Exp 32) : List Line :=
  let r := i.part 15 5; let q := i.part 20 5
  [ h1 k ::= (rd.part 3 2).eq (r.part 3 2), m1 k ::= (rd.part 1 2).eq (r.part 1 2), l1 k ::= w &&& ~~~i.bit 2 &&& (rd.bit 0).eq (r.bit 0),
    h2 k ::= (rd.part 3 2).eq (q.part 3 2) &&& i.bit 5, m2 k ::= (rd.part 1 2).eq (q.part 1 2), l2 k ::= w &&& ~~~i.bit 2 &&& (rd.bit 0).eq (q.bit 0),
    hits k ::= h1 k &&& m1 k &&& l1 k ||| h2 k &&& m2 k &&& l2 k ]
/-- It uses the unit; nothing runs in the same cycle after it (of a legal instruction). -/
def lS (i : Exp 32) (g : Exp 1) : Exp 1 := mux (i.bit 6) (i.bit 2 &&& ~~~i.bit 3) g
/-- `i` may be the second of a pair, after one that uses the unit (`u`) and is the last (`l`). -/
def fits (i : Exp 32) (g u l : Exp 1) : Exp 1 :=
  let b := i.bit; let f := f3 i
  let kind := b 1 &&& mux (b 6) (b 5 &&& ~~~b 4 &&& ~~~(b 3 ^^^ b 2)) (b 4 &&& ~~~b 3 &&& ~~~g)
  let word := b 0 &&& mux (b 6) (mux (b 2) (~~~b 21) (~~~b 8 &&& ~~~(~~~b 14 &&& b 13))) 1
  let shift := ~~~b 6 &&& ~~~b 2 &&& (b 5 ||| ~~~b 13 &&& b 12)
  kind &&& word &&& ~~~l &&& mux shift (~~~(i.part 25 5 ++ b 31).any &&& ~~~(b 30 &&& ~~~(f.is 5 ||| f.is 0 &&& b 5))) (~~~(u &&& uS i g))
def arrive' : List Line :=
  about W0 word0 hereG0 ++ about W1 word1 hereG1 ++ meets X0 lastRd lastW (mux hereK0 word0 word1) ++ meets X01 (word0.part 7 5) (wr3 W0) word1 ++
  [ joins0 ::= 0, joins1 ::= 0,
    jR' W0 ::= ~~~hits X0, jR' W1 ::= ~~~mux hereK0 (hits X01 &&& rdSome W0) (hits X0),
    jK' W0 ::= fits word0 hereG0 lastU lastL, jK' W1 ::= fits word1 hereG1 (mux hereK0 (uS word0 hereG0) lastU) (mux hereK0 (lS word0 hereG0) lastL),
    .reg lastW (mux hereK1 (wr' W1) (wr' W0)) enter none,
    .reg lastU (mux hereK1 (uS word1 hereG1) (uS word0 hereG0)) enter none, .reg lastL (mux hereK1 (lS word1 hereG1) (lS word0 hereG0)) enter none,
    -- the other half, a cycle later
    queue 1 .joins ::= more 1 .jR &&& more 1 .jK,
    both ::= full.bit 1 &&& queue 1 .joins, two ::= full.bit 1 &&& queue 1 .joins ]
def entryU (i : Nat) : Fld → Option (Exp 1) | .unit => some (unitOf' (if i = 0 then W0 else W1)) | _ => none


nets 12200: long 1, crooked 1, putSize 3, putOff 2, half0 1, legal1 1, sumA 1, sumB 1, mayGo 1, longs 1, badX 1, badY 1, checks 1, differs 1, badE0 1, badE1 1, stayY 1, slowAny 1
nets (n) 10110: loadN 1
nets (n) 10000: take 1, slow 1, fronts 32, self' 32, goTake 1, goSlow 1, lateN 1, g2 1, g1 1, g0 1, fast' 1
nets 12320: eqg 3
nets 12350: tEqg 3
nets (n) 8600: other 32
nets (n) 10100: lateR1 1, lateR0 1, lateD0 1, pass1 1, pass0 1, bank 32

/-- Two slices for each bit; what comes late (`leave`, the new instructions) goes through them once. -/
def low' {w : Nat} (i : Nat) (r g s : Exp 1) (q₀ q₁ q₂ e₀ e₁ : Exp w) : Exp w :=
  mux leave (mux r (mux two q₂ q₁) (mux g e₀ e₁)) (mux (full.bit i) (mux s q₀ q₀) (mux s e₀ e₁))
def moreLow (i : Nat) (r g s : Exp 1) (f : More) : Line :=
  more' i f ::= low' i r g s (more i f) (more (i + 1) f) (more (i + 2) f) (of W0 f) (of W1 f)
def ent0 : (f : Fld) → Exp f.w | .unit => unitOf' W0 | f => entry0 f
def ent1 : (f : Fld) → Exp f.w | .unit => unitOf' W1 | f => entry1 f
def lowPlace (i : Nat) (r g s : Exp 1) (f : Fld) : Line :=
  queue' i f ::= low' i r g s (queue i f) (queue (i + 1) f) (queue (i + 2) f) (ent0 f) (ent1 f)
def highPlace (i : Nat) (new one : Exp 1) (f : Fld) : Line :=
  queue' i f ::= mux4 new one (queue i f) (queue 3 f) (ent0 f) (ent1 f)
def places' : List Line :=
  [Fld.unit, .slot, .guess, .hit, .gid, .insn].map (lowPlace 0 rest0 first0 firstF0) ++ [Fld.unit, .slot, .guess, .hit, .gid, .insn].map (lowPlace 1 rest1 first1 firstF1) ++
    [Fld.unit, .slot, .guess, .hit, .gid, .insn].map (highPlace 2 new2 one2) ++ [Fld.unit, .slot, .guess, .hit, .gid, .insn].map (highPlace 3 new3 one3)
def moreHigh (i : Nat) (new one : Exp 1) (f : More) : Line :=
  more' i f ::= mux4 new one (more i f) (more 3 f) (of W0 f) (of W1 f)
def predecoded : List Line :=
  Mores.map (moreLow 0 rest0 first0 firstF0) ++ Mores.map (moreLow 1 rest1 first1 firstF1) ++
    Mores.map (moreHigh 2 new2 one2) ++ Mores.map (moreHigh 3 new3 one3) ++
    (List.range 4).flatMap fun i => Mores.map fun f => .reg (more i f) (more' i f) none (some 0)

nets 12290: putV0 1, sameR 1
/-! Copies, inverted so that they stay copies: the numbers of the registers, and what is written, for the half of the banks above. -/
nets 12540: shifts0 1, shifts1 1
nets 12780: fn0 2, fn1 2, side0 1, side1 1, low0 1, low1 1, none0 1, none1 1
nets 12545: nr0 10, nr1 10, nputR0 5, nputR1 5
nets 12600: crossA' 32, crossB' 32, putA' 32, putB' 32, by' 2
/-- The two low bits of an address, without the adder: there is no subtraction here. -/
def low2 : Exp 2 := let a : Exp 32 := keep opA0; let b : Exp 32 := keep opB0; (a.bit 1 ^^^ b.bit 1 ^^^ (a.bit 0 &&& b.bit 0)) ++ (a.bit 0 ^^^ b.bit 0)
nets 12250: signAt 2, signOf 1, byteAt 2
open Fast (doneA doneB doneR again answered goes goesWrong goesW1 staysW1 goesM goesR staysHeld staysDevice goesT staysT tookJ)
/-! Two banks; the parity of the low 4 bits of a number chooses.  Each bank takes one word in a cycle; one word can wait in `pd` for a cycle, and so do bytes and halves.
`la0`, `la1`: the first or second result of the pair in the write stage has to wait, for the bank `pb`; `lp`: one of them.  `blkR`: the next pair has to wait. -/
nets 17000: left 1, stop 1, readyR 1, blk' 1, lateW 5, la0 1, la1 1, lp 1, pb 1, blkR 1, subD 1, bD0 1, bD1 1, xa 1, ya 1, yb 1, l0' 1, l1' 1, bR0 1, bR1 1, subR 1, cb0 1, cb1 1, pd 32, pn 32, kg1 1, kg2 1, signedR 1, al 16, ac 1, cw0 2, cw1 2, cw2 2, sameQ 1, shortM 1, pairR 1
nets (k) 0: we 1, wa 4, waN 4, wd 32, vs 2, vsN 2, pk 1, hz 1, ts 1, wad 4, vsd 2
nets (k) 0: c1h 1, c1m 1, c1l 1, c0h 1, c0m 1, c0l 1, ph 1, pm 1, pl 1, cE1 1, cE0 1, cF 1, par 1, mv 4, mvI 4, st 4, stI 4, ow 1, cI1 1, cI0 1, cIF 1
def Bk (k : Nat) : Nat := 17200 + 100 * k
/-- The place `k` where an instruction can come from: 0 to 3 the queue, 4 and 5 the new ones; `s`: its first or second register. -/
def Cd (k s : Nat) : Nat := 17400 + 50 * (2 * k + s)
nets (n) 13000: yL 4, yS 4, yM 4, yT 4, slowD 1, yc 2, y2a 1, y2b 1, y2c 1, b0h 16, b0l 16, b1h 16, b1l 16
def parity (r : Exp 5) : Exp 1 := r.bit 0 ^^^ r.bit 1 ^^^ r.bit 2 ^^^ r.bit 3
def bankOf (k : Nat) (e : Exp 1) : Exp 1 := if k = 0 then ~~~e else e
def bankLines (k : Nat) : List Line :=
  let b := Bk k
  [ pk b ::= lp &&& bankOf k pb, hz b ::= doneW0 &&& ~~~subD &&& bankOf k bD0, ts b ::= hz b,
    wad b ::= mux4 (pk b) (ts b) (doneR1.part 1 4) (doneR0.part 1 4) (lateW.part 1 4) (lateW.part 1 4),
    vsd b ::= mux (pk b) 3 (mux (hz b &&& ~~~sameR) ((0 : Exp 1) ++ (loads : Exp 1)) 2),
    .reg (we b) (pk b ||| moves &&& (hz b ||| doneW1 &&& bankOf k bD1)) none (some 0),
    .reg (wa b) (wad b) none none, .reg (waN b) (~~~wad b) none none, .reg (vs b) (vsd b) none none, .reg (vsN b) (~~~vsd b) none none,
    -- 0 the result, 1 the loaded word, 2 the second result, 3 what waited
    wd b ::= mux4 ((vs b).bit 1) ((vs b).bit 0) (putD0.part 16 16) (putLoad.part 16 16) (putD1.part 16 16) (pd.part 16 16) ++
      mux4 ((vsN b).bit 1) ((vsN b).bit 0) (pd.part 0 16) (putD1.part 0 16) (putLoad.part 0 16) (putD0.part 0 16) ]
def banks : List Line :=
  let read (_ : Nat) (out : Nat → Exp 16) (a : Exp 10) (b : Exp 10) : List (Exp 4 × Exp 16) :=
    [(a.part 1 4, out opA0), (a.part 6 4, out opB0), (b.part 1 4, out opA1), (b.part 6 4, out opB1)]
  [ .ram true (we (Bk 0)) (wa (Bk 0)) ((wd (Bk 0)).part 16 16) (read 0 b0h (regsOf.part 0 10) (regsOf.part 10 10)),
    .ram true (we (Bk 1)) (wa (Bk 1)) ((wd (Bk 1)).part 16 16) (read 1 b1h (regsOf.part 0 10) (regsOf.part 10 10)),
    .ram true (we (Bk 0)) (waN (Bk 0)) ((wd (Bk 0)).part 0 16) (read 0 b0l nr0 nr1),
    .ram true (we (Bk 1)) (waN (Bk 1)) ((wd (Bk 1)).part 0 16) (read 1 b1l nr0 nr1) ]
def cw (l : Nat) : Exp 2 := if l = 0 then cw0 else if l = 1 then cw1 else cw2
/-- Which result has to wait.  Bytes and halves always do: only the word itself goes from the memory to a bank. -/
def waits2 : List Line :=
  let kind (sign : Exp 1) : Exp 2 := mux l0' (mux sign 0 (mux loads 2 1)) 3
  let c (b : Nat) : Exp 1 := runW1 &&& bankOf b bR1 &&& runW0 &&& pairR
  [ subD ::= shortM &&& ~~~device, .reg shortM subR leave none, .reg pairR (isLd insn0 &&& ~~~insn0.bit 13 ||| ~~~(parity (insn0.part 7 5) ^^^ parity (insn1.part 7 5))) leave none, .reg bD0 bR0 leave none, .reg bD1 bR1 leave none, .reg lateW (mux l0' doneR0 doneR1) none none,
    xa ::= doneW0 &&& (subD ||| lp &&& ~~~(bD0 ^^^ pb)), ya ::= doneW1 &&& lp &&& ~~~(bD1 ^^^ pb), yb ::= doneW1 &&& doneW0 &&& ~~~subD &&& ~~~(bD0 ^^^ bD1),
    l0' ::= xa &&& ~~~sameR, l1' ::= ya ||| yb &&& ~~~sameR,
    .reg la0 (moves &&& l0') none (some 0), .reg la1 (moves &&& l1') none (some 0), .reg lp (moves &&& (l0' ||| l1')) none (some 0), .reg pb (mux l0' bD0 bD1) none none,
    subR ::= load &&& ~~~(ctlOf 0 .f3 : Exp 3).bit 1, .reg bR0 (parity (insn0.part 7 5)) leave none, .reg bR1 (parity (insn1.part 7 5)) leave none, cb0 ::= c 0, cb1 ::= c 1,
    blk' ::= xa &&& mux bD0 cb1 cb0 ||| (ya ||| yb) &&& mux bD1 cb1 cb0,
    .reg kg1 (loads &&& ((sizeM : Exp 3).part 0 2).is 0) none none, .reg kg2 subD none none, .reg signedR (loads &&& ~~~(sizeM : Exp 3).bit 2 &&& ~~~((sizeM : Exp 3).bit 0 &&& (done0.part 0 2).is 3)) none none,
    .reg cw0 (kind 0) none none, .reg cw1 (kind (loads &&& ((sizeM : Exp 3).part 0 2).is 0)) none none, .reg cw2 (kind subD) none none,
    pn ::= mux4 (cw2.bit 1) (cw2.bit 0) (rep 16 signOf) (putD0.part 16 16) (putLoad.part 16 16) (putD1.part 16 16) ++
      (mux4 (cw1.bit 1) (cw1.bit 0) (rep 8 signOf) (putD0.part 8 8) (al.part 8 8) (putD1.part 8 8) ++ mux4 (cw0.bit 1) (cw0.bit 0) (rep 8 signOf) (putD0.part 0 8) (al.part 0 8) (putD1.part 0 8)),
    .reg pd pn none none,
    moves ::= ~~~stop, leave ::= ~~~stop &&& ~~~stay, drespR ::= readyR,
    .reg readyR (goesT &&& ~~~(alive &&& (Alu2.sum alu0).bit 31) &&& ~~~blk' ||| staysT) none (some 0),
    .reg stop (goesM &&& (Alu2.sum alu0).bit 31 ||| goesR ||| staysHeld ||| leave &&& blk') none (some 0) ]
/-- For the instruction at `k`, a cycle before it reads: where will the value of its register `r` be?
  0, 2 the banks, 1 the sign of a loaded byte, 3 the number of the instruction, 4 the first result, 5 the loaded word, 6 the second result, 7 what waited.  The fourth bit: it is 5. -/
def ahead (k : Nat) (r : Exp 5) (u own : Exp 1) (i : Bool) : List Line :=
  let near (h m l v : Exp 1) (a : Exp 5) : List Line := [h ::= (a.part 3 2).eq (r.part 3 2), m ::= (a.part 1 2).eq (r.part 1 2), l ::= v &&& (a.bit 0).eq (r.bit 0)]
  let a := cE1 k; let b := cE0 k; let f := cF k; let p := par k
  near (c1h k) (c1m k) (c1l k) (doneW1 &&& u) doneR1 ++ near (c0h k) (c0m k) (c0l k) (doneW0 &&& u) doneR0 ++ near (ph k) (pm k) (pl k) (lp &&& u) lateW ++
  [ cE1 k ::= c1h k &&& c1m k &&& c1l k, cE0 k ::= c0h k &&& c0m k &&& c0l k, cF k ::= ph k &&& pm k &&& pl k, par k ::= parity r,
    mv k ::= (~~~a &&& b &&& loads) ++ ((a ||| b ||| f) ++ ((a ||| ~~~b &&& (f ||| p)) ++ (~~~a &&& mux b loads f))), st k ::= (0 : Exp 1) ++ (f ++ ((f ||| p) ++ f)) ] ++
  if i then
    let o := ow k; let a := cI1 k; let b := cI0 k; let f := cIF k
    [ ow k ::= own, cI1 k ::= c1h k &&& c1m k &&& c1l k &&& o, cI0 k ::= c0h k &&& c0m k &&& c0l k &&& o, cIF k ::= ph k &&& pm k &&& pl k &&& o,
      mvI k ::= (~~~a &&& b &&& loads) ++ ((a ||| b ||| f) ++ ((~~~o ||| a ||| ~~~b &&& (f ||| p)) ++ (~~~o ||| ~~~a &&& mux b loads f))),
      stI k ::= (0 : Exp 1) ++ (f ++ ((~~~o ||| f ||| p) ++ (~~~o ||| f))) ] else []
def aheads : List Line :=
  let at' (k : Nat) (i : Exp 32) (u1 u2 o : Exp 1) := ahead (Cd k 0) (i.part 15 5) u1 1 false ++ ahead (Cd k 1) (i.part 20 5) u2 o true
  (List.range 4).flatMap (fun k => at' k (queue k .insn) (more k .u1) (more k .u2) (more k .uB)) ++ at' 4 word0 (~~~(word0.bit 2 &&& (word0.bit 4 ||| word0.bit 3))) (word0.bit 5 &&& ~~~word0.bit 2) (uB' word0) ++ at' 5 word1 (~~~(word1.bit 2 &&& (word1.bit 4 ||| word1.bit 3))) (word1.bit 5 &&& ~~~word1.bit 2) (uB' word1)
/-- The choice for the instruction that will be at the place `i`. -/
def chosen (n i s : Nat) (r g f : Exp 1) (mv st : Nat → Exp 4) : List Line :=
  let m k := mv (Cd k s); let t k := st (Cd k s)
  [ .reg (yL n) (mux4 r (mux r two g) (m 5) (m 4) (m (i + 1)) (m (i + 2))) none none, .reg (yS n) (mux moves (mux (full.bit i) (m i) (mux f (m 4) (m 5))) (mux (full.bit i) (t i) (mux f (t 4) (t 5)))) none none ]
def choices : List Line :=
  chosen opA0 0 0 rest0 first0 firstF0 mv st ++ chosen opB0 0 1 rest0 first0 firstF0 mvI stI ++ chosen opC0 0 1 rest0 first0 firstF0 mv st ++
  chosen opA1 1 0 rest1 first1 firstF1 mv st ++ chosen opB1 1 1 rest1 first1 firstF1 mvI stI ++ [ .reg left leave none none ]
def copies : List Line :=
  [    .reg nr0 (~~~(queue' 0 .insn).part 15 10) none (some 0), .reg nr1 (~~~(queue' 1 .insn).part 15 10) none (some 0),
    .reg shifts0 (ctl insn0 .right ||| ctl insn0 .left) leave none, .reg shifts1 (ctl insn1 .right ||| ctl insn1 .left) leave none,
    .reg fn0 ((isLui insn0 ||| ~~~ctl insn0 .sum &&& (f3 insn0).is 7) ++ (isLui insn0 ||| ~~~ctl insn0 .sum &&& (f3 insn0).is 6)) leave none, .reg side0 (ctl insn0 .link ||| ctl insn0 .less ||| ctl insn0 .right ||| ctl insn0 .left) leave none, .reg none0 (ctl insn0 .less ||| ctl insn0 .right ||| ctl insn0 .left) leave none,
    .reg fn1 ((isLui insn1 ||| ~~~ctl insn1 .sum &&& (f3 insn1).is 7) ++ (isLui insn1 ||| ~~~ctl insn1 .sum &&& (f3 insn1).is 6)) leave none, .reg side1 (ctl insn1 .link ||| ctl insn1 .less ||| ctl insn1 .right ||| ctl insn1 .left) leave none, .reg none1 (ctl insn1 .less ||| ctl insn1 .right ||| ctl insn1 .left) leave none,
    by' ::= mux ((ctlOf 0 .f3 : Exp 3).bit 1) 0 low2,
    dreqD ::= mux4 (by'.bit 1) (by'.bit 0) (keep opC0) ((keep opC0 : Exp 32).part 0 24 ++ (0 : Exp 8)) ((keep opC0 : Exp 32).part 0 16 ++ (0 : Exp 16)) ((keep opC0 : Exp 32).part 0 8 ++ (0 : Exp 24)),
    dreqS ::= Dual.places (ctlOf 0 .f3) low2 ]
/-! Operands. -/
/-- The number in the instruction at the place `k`. -/
def number (k : Nat) : Exp 32 :=
  let i := queue k .insn
  mux (more k .fU) (i.part 12 20 ++ (0 : Exp 12)) (rep 20 (i.bit 31) ++ (i.part 25 7 ++ mux (more k .fS) (i.part 7 5) (i.part 20 5)))
def flipped (n : Nat) : Exp 32 :=
  let lane i := (keep n).part (8 * i) 8 ^^^ rep 8 ((flip n).bit i)
  lane 3 ++ (lane 2 ++ (lane 1 ++ lane 0))
def values : List Line :=
  [value opA0 ::= keep opA0, value opC0 ::= keep opC0, value opA1 ::= keep opA1, value opB0 ::= flipped opB0, value opB1 ::= flipped opB1]

nets (n) 9000: far 32
/-- The result, if it is not the sum. -/
def logics (n k b : Nat) (a : Exp 32) : List Line :=
  let c := ctlOf k; let shift := if k = 0 then shifts0 else shifts1; let b' := keep b
  let fn : Exp 2 := if k = 0 then fn0 else fn1; let side := if k = 0 then side0 else side1
  let turned := mux (c .left) a.rev a
  let fill := Alu2.fill c a
  [ other n ::= mux side (mux (if k = 0 then none0 else none1) 0 linkWord) (mux4 (fn.bit 1) (fn.bit 0) (a ^^^ b') (a ||| b') (a &&& b') b'),
    far n ::= rep 32 shift &&& mux4 (b'.bit 4) (b'.bit 3) turned (rep 8 fill ++ turned.part 8 24) (rep 16 fill ++ turned.part 16 16) (rep 24 fill ++ turned.part 24 8) ]
def others : List Line :=
  logics alu0 0 opB0 (keep opA0) ++ logics alu1 1 opB1 (keep opA1) ++
  [ low0 ::= mux (ctlOf 0 .less) (Alu2.isLess alu0) ((other alu0).bit 0), low1 ::= mux (ctlOf 1 .less) (Alu2.isLess alu1) ((other alu1).bit 0),
    .reg by0 ((0 : Exp 1) ++ (rep 3 (runLate0 &&& ~~~memory) &&& (value opB0).part 0 3)) leave none, .reg by1 ((0 : Exp 1) ++ (rep 3 runLate1 &&& (value opB1).part 0 3)) leave none,
    sumA ::= ctlOf 0 .sum &&& ~~~ctlOf 0 .less, sumB ::= ctlOf 1 .sum &&& ~~~ctlOf 1 .less,
    result alu0 ::= far alu0 ||| ((mux (ctlOf 0 .sum) ((Alu2.sum alu0).part 1 31) ((other alu0).part 1 31)) ++ low0), result alu1 ::= far alu1 ||| ((mux (ctlOf 1 .sum) ((Alu2.sum alu1).part 1 31) ((other alu1).part 1 31)) ++ low1) ]

open Fast (inR1 inW0 inW1 inM isR0 isR1 isW0 isW1 isM isS bad0 life)
/-! What a pair needs is compared a cycle before it is in front.  Each instruction that can be in front next (the places 0 to 3 of the queue, and the two words that
arrive) with each result; `leave` comes last and only chooses.  `mr1`, `mr0`: the operand is a result of the pair in the execute stage; `md1`, `md0`: in the finish stage. -/
nets (n) 10150: mr1 1, mr0 1, md1 1, md0 1, la 4, lb 4, sa 4, lc 4, sb 4
def bitOf {w : Nat} (e : Exp w) (c : Nat) : Exp 1 := match e with | .net k _ => .net (k + c) 1 | _ => 0
def cand (k : Nat) : Exp 32 := if k < 4 then queue k .insn else if k = 4 then word0 else word1
def candM (k : Nat) (f : More) : Exp 1 := if k < 4 then more k f else of (if k = 4 then W0 else W1) f
/-- Of a word that arrives: directly from its bits, together with the comparison of one bit. -/
def raw (i : Exp 32) (a : Nat) : Exp 1 := if a = 0 then ~~~(i.bit 2 &&& (i.bit 4 ||| i.bit 3)) else if a = 1 then i.bit 5 &&& ~~~i.bit 2 else uB' i
def used' (k a : Nat) : Exp 1 := if k < 4 then more k (if a = 0 then .u1 else if a = 1 then .u2 else .uB) else raw (cand k) a
nets 18400: isRes 6
/-- The results: 0, 1 the pair in front, 2, 3 in the execute stage, 4, 5 in the finish stage. -/
def result' (t : Nat) : Exp 5 × Exp 1 := match t with
  | 0 => (insn1.part 7 5, full.bit 0 &&& more 1 .wr) | 1 => (insn0.part 7 5, full.bit 0 &&& more 0 .wr) | 2 => (runR1, runW1) | 3 => (runR0, runW0) | 4 => (doneR1, doneW1) | _ => (doneR0, doneW0)
/-- `a`: 0 the first register, 1 the second, 2 the second if it is not for a store. -/
def eqNet (k a t i : Nat) : Exp 1 := .net (18000 + ((k * 3 + a) * 6 + t) * 3 + i) 1
def eqH (k a t : Nat) := eqNet k (min a 1) t 0
def eqM (k a t : Nat) := eqNet k (min a 1) t 1
def eqL (k a t : Nat) := eqNet k a t 2
def hit' (k a t : Nat) : Exp 1 := eqH k a t &&& eqM k a t &&& eqL k a t
def matches' : List Line :=
  (List.range 6).flatMap fun k => (List.range 3).flatMap fun a => (List.range 6).flatMap fun t =>
    let r := (cand k).part (if a = 0 then 15 else 20) 5; let (d, v) := result' t
    (if a = 2 then [] else [ eqH k a t ::= (d.part 3 2).eq (r.part 3 2), eqM k a t ::= (d.part 1 2).eq (r.part 1 2) ]) ++
    [ eqL k a t ::= (if k < 4 then v else 1) &&& used' k a &&& (d.bit 0).eq (r.bit 0) ]
/-- One of these registers: `i` is the place of the instruction, `u` the result to compare with if the pair leaves, `v` if it stays. -/
def known (n i a c u v : Nat) (z keeps : Exp 1) : List Line :=
  let r := if i = 0 then rest0 else rest1; let g := if i = 0 then first0 else first1; let s := if i = 0 then firstF0 else firstF1
  [ (bitOf (la n) c) ::= (if u = 0 then two &&& hit' (i + 2) a u else mux two (hit' (i + 2) a u) (hit' (i + 1) a u)), (bitOf (lb n) c) ::= mux g (hit' 4 a u) (hit' 5 a u),
    (bitOf (sb n) c) ::= (bitOf isRes v) &&& mux s (hit' 4 a v) (hit' 5 a v), (bitOf (sa n) c) ::= hit' i a v,
      .reg z (mux leave (mux r (bitOf (la n) c) ((bitOf isRes u) &&& bitOf (lb n) c)) (keeps &&& mux (full.bit i) (bitOf (sa n) c) (bitOf (sb n) c))) none (some 0) ]
def knowns (n i a : Nat) : List Line :=
  known n i a 0 0 2 (mr1 n) 1 ++ known n i a 1 1 3 (mr0 n) 1 ++ known n i a 2 2 4 (md1 n) (~~~moves) ++ known n i a 3 3 5 (md0 n) (~~~moves)
/-- `c`: is the operand used?  If not, its value does not matter, or it is the number of the instruction. -/
def operand (n i a : Nat) (minus : Exp 1) (inv : Bool) (p : Nat) (x : Exp 32) : List Line :=
  knowns n i a ++
  let r1 := mr1 n; let r0 := mr0 n; let d1 := md1 n; let d0 := md0 n
  [ goTake n ::= ~~~r1 &&& ~~~r0 &&& ~~~d1 &&& d0 &&& loads &&& (if i = 0 then mayGo else mayGo &&& both),
    goSlow n ::= ~~~r1 &&& r0 &&& load,
    fast' n ::= mux r1 runLate1 (r0 &&& runLate0 &&& ~~~load),
    -- one that waits takes the result in each cycle: what comes too early is replaced
    sel2 n ::= mux leave (r1 ||| ~~~r0 &&& (d1 ||| d0)) (wait n ||| slowD n),
    sel1 n ::= mux leave (~~~r1 &&& (r0 ||| d1 ||| d0)) (wait n ||| slowD n),
    sel0 n ::= mux leave (mux r1 (~~~ctlOf 1 .sum) (mux r0 (~~~ctlOf 0 .sum) d1)) (whom n &&& ~~~slowD n &&& ~~~take n),
    loadN n ::= leave ||| wait n ||| slowD n ||| take n,
    waits' n ::= mux leave (fast' n) (wait n &&& ~~~moves),
    whom' n ::= mux leave (r1 ||| ~~~fast' n) (whom n ||| moves),      -- 1 too if it does not wait
    -- the register; the sign is only in the bytes that are not in the loaded word
    y2c n ::= take n ||| mux left ((yL n).bit 2) ((yS n).bit 2), yc n ::= (~~~take n &&& mux left ((yL n).bit 1) ((yS n).bit 1)) ++ (take n ||| mux left ((yL n).bit 0) ((yS n).bit 0)),
    y2a n ::= mux left (mux (take n) (~~~kg1) ((yL n).bit 2 &&& ~~~((yL n).bit 3 &&& kg1))) (mux (take n) (~~~kg1) ((yS n).bit 2 &&& ~~~((yS n).bit 3 &&& kg1))),
    y2b n ::= mux left (mux (take n) (~~~kg2) ((yL n).bit 2 &&& ~~~((yL n).bit 3 &&& kg2))) (mux (take n) (~~~kg2) ((yS n).bit 2 &&& ~~~((yS n).bit 3 &&& kg2))),
    fronts n ::= let c1 := (yc n).bit 1; let c0 := (yc n).bit 0
      mux8 (y2b n) c1 c0 (b0h p) (rep 16 signOf) (b1h p) (x.part 16 16) (putD0.part 16 16) (putLoad.part 16 16) (putD1.part 16 16) (pd.part 16 16) ++
      (mux8 (y2a n) c1 c0 ((b0l p).part 8 8) (rep 8 signOf) ((b1l p).part 8 8) (x.part 8 8) (putD0.part 8 8) (al.part 8 8) (putD1.part 8 8) (pd.part 8 8) ++
       mux8 (y2c n) c1 c0 ((b0l p).part 0 8) (rep 8 signOf) ((b1l p).part 0 8) (x.part 0 8) (putD0.part 0 8) (al.part 0 8) (putD1.part 0 8) (pd.part 0 8)),
    .reg (keep n) (mux8 (sel2 n) (sel1 n) (sel0 n) (fronts n) (fronts n) ((Alu2.sum alu0).part 1 31 ++ low0) ((other alu0).part 1 31 ++ low0) ((Alu2.sum alu1).part 1 31 ++ low1) ((other alu1).part 1 31 ++ low1)
      (ended end0) (ended end1)) (loadN n) none,
    .reg (wait n) (waits' n) none (some 0), .reg (whom n) (whom' n) none none,
    .reg (slow n) (mux leave (goSlow n) (slow n &&& ~~~moves)) none (some 0),
    .reg (take n) (mux leave (goTake n) (slow n &&& moves &&& loads &&& isS &&& ~~~bad)) none (some 0), slowD n ::= slow n &&& device ] ++
  if inv then [ flip' n ::= minus, .reg (flip n) (rep 4 (flip' n)) leave none ] else []

def needs₁ (i : Nat) : Exp 1 := more i .u1
def needs₂ (i : Nat) : Exp 1 := more i .u2

def operands : List Line :=
  matches' ++ (List.range 6).map (fun t => (bitOf isRes t) ::= (if t = 0 then two &&& (result' 0).2 else (result' t).2)) ++ operand opA0 0 0 0 false opA0 putD1 ++
  operand opB0 0 2 (ctl insn0 .minus) true opB0 (number 0) ++
  operand opC0 0 1 0 false opB0 putD1 ++
  operand opA1 1 0 0 false opA1 putD1 ++
  operand opB1 1 2 (ctl insn1 .minus) true opB1 (number 1) ++
  [ sameR ::= doneW1 &&& sameQ, .reg sameQ (runR0.eq runR1) leave none ]

/-! The loaded word: raw in a register, then in place.  Where each byte comes from is known a cycle before.
  high: 0 no load, 1 the sign, 2 the word, 3 zero.  mid: 0 to 2 the bytes 1 to 3, 3 zero, 4 the sign, else no load.  low: 0 to 3 the bytes, else no load. -/
def loads' : List Line :=
  let f : Exp 3 := sizeM; let o : Exp 2 := done0.part 0 2; let half := f.bit 0 &&& ~~~f.bit 1; let d := putLoad
  [ Fast.loaded gotDev mrespD sizeM (done0.part 0 2), .reg putLoad drespD moves none,
    .reg signAt ((o.bit 1 ||| half &&& o.bit 0) ++ (o.bit 0 ^^^ half)) moves none, .reg byteAt (mux (f.bit 1) 0 o) moves none,
    signOf ::= mux4 (signAt.bit 1) (signAt.bit 0) (d.bit 7) (d.bit 15) (d.bit 23) (d.bit 31) &&& signedR,
    al ::= mux4 (byteAt.bit 1) (byteAt.bit 0) (d.part 8 8) (d.part 16 8) (d.part 24 8) 0 ++ mux4 (byteAt.bit 1) (byteAt.bit 0) (d.part 0 8) (d.part 8 8) (d.part 16 8) (d.part 24 8) ]

/-! Which pairs run. -/
def lateIn (n k : Nat) : Exp 1 := if k = 0 then mr1 n &&& runLate1 else if k = 1 then mr0 n &&& runLate0 else md0 n &&& isLoadM
def waiting (a b w : Nat) : List Line :=
  [ (.net w 1 : Exp 1) ::= lateIn a 0 ||| lateIn b 0, (.net (w + 1) 1 : Exp 1) ::= lateIn a 1 ||| lateIn b 1, (.net (w + 2) 1 : Exp 1) ::= lateIn a 3 ||| lateIn b 3 ]
nets 12270: w01 1, w02 1, w03 1, w11 1, w12 1, w13 1, wait' 1, waitB 1, illGo 1
def control : List Line :=
  waiting opA0 opC0 12270 ++ waiting opA1 opB1 12273 ++
  [ wait' ::= w01 ||| w02 ||| w03, waitB ::= both &&& (w11 ||| w12 ||| w13), illGo ::= mayGo &&& (more 0 .illA ||| more 0 .illB), bad0 ::= more 0 .illA ||| more 0 .illB,
    slowAny ::= mr0 opA0 ||| mr0 opC0 ||| both &&& (mr0 opA1 ||| mr0 opB1),
    may ::= full.bit 0 &&& ~~~goal, mayGo ::= full.bit 0 &&& ~~~goal &&& ~~~bad, out ::= moves &&& bad,
    stayY ::= mux moves (isS &&& ~~~bad) stay,
    inR1 ::= full.bit 0 &&& ~~~goal &&& both, inW0 ::= may &&& more 0 .wr, inW1 ::= may &&& both &&& more 1 .wr,
    inM ::= may &&& (isLd insn0 ||| isSt insn0), 
    isR0 ::= run0 &&& ~~~goal, isR1 ::= run1 &&& ~~~goal, isW0 ::= runW0 &&& ~~~goal, isW1 ::= runW1 &&& ~~~goal,
    isM ::= memory &&& ~~~goal, isS ::= (illegal ||| long) &&& run0 &&& ~~~goal,
    life run0 may isR0, life run1 inR1 isR1, life runW0 inW0 isW0, life runW1 inW1 isW1, life memory inM isM,
    .reg long (mux leave (mayGo &&& load &&& slowAny) (long &&& ~~~moves)) none (some 0),
    .reg illegal bad0 leave none,
    .reg stay (mux leave (illGo ||| mayGo &&& (wait' ||| waitB)) stayY) none (some 0) ]

/-! To the finish stage. -/
def equal30 (k g : Nat) (a b : Exp 30) : List Line :=
  (List.range 15).map (fun i => (.net (k + i) 1 : Exp 1) ::= (a.part (2 * i) 2).eq (b.part (2 * i) 2)) ++
  (List.range 3).map (fun i => (.net (g + i) 1 : Exp 1) ::= ((.net (k + 5 * i) 5 : Exp 5)).all)
def after : List Line :=
  let took := off0 ^^^ off1 ^^^ guess
  [ gL ::= leave &&& run0 &&& ~~~goal &&& ~~~wasBad, gJ ::= run0 &&& wrongJal, gZ ::= ~~~goal &&& mux wasBad moves (leave &&& gJ), tE1 ::= (target.part 2 30).eq guessPc, tE2 ::= guessPc.eq (target.part 2 30), gE1 ::= goalM.eq guessM, gE2 ::= guessM.eq goalM,
    badX ::= isR0 &&& ~~~bad &&& counts &&& guess &&& (isB ||| isJ), badE0 ::= ~~~onSecond &&& guess &&& counts &&& (isB ||| isJ),
    doneA ::= isR0 &&& runW0, doneB ::= isR0 &&& run1 &&& runW1, doneR ::= isR0 &&& jumpReg,
    answered ::= mrespV &&& mrespR, goes ::= leave &&& isR0 &&& ~~~bad,
    goesWrong ::= goes &&& wrongJal ||| out,
    goesW1 ::= doneB &&& ~~~bad &&& ~~~(wrongJal &&& ~~~onSecond), badE1 ::= badE0 &&& ~~~(tE1 &&& tE2), staysW1 ::= doneW1 &&& ~~~moves,
    checks ::= wasReg &&& holds, differs ::= wasReg &&& holds &&& ~~~(guessedM &&& gE1 &&& gE2), badY ::= bad &&& ~~~moves,
    goesM ::= goes &&& memory, goesR ::= goes &&& jumpReg, staysHeld ::= ~~~leave &&& holds &&& ~~~answered &&& ~~~(wasReg &&& ~~~crooked),
    staysDevice ::= device &&& ~~~moves, goesT ::= leave &&& dreqV, staysT ::= ~~~leave &&& ~~~moves &&& (takesM ||| answered &&& asks),
    tookJ ::= moves &&& wasReg ||| isJ,
    .reg goal (gL &&& (off0 ||| off1) ||| gZ) none (some 0),
    .reg doneW0 (mux leave (doneA &&& ~~~bad) (doneW0 &&& ~~~moves)) none (some 0),
    .reg doneW1 (mux leave (goesW1 &&& ~~~badE1 &&& ~~~off0) staysW1) none (some 0),
    .reg wasReg (mux leave (doneR &&& ~~~bad) (wasReg &&& ~~~moves)) none (some 0),
    .reg wasBad (mux leave (badX &&& ~~~(tE1 &&& tE2)) (badY ||| differs)) none (some 0),
    .reg holds (goesM &&& (Alu2.sum alu0).bit 31 ||| goesR ||| staysHeld) none (some 0),
    .reg crooked ((Alu2.sum alu0).bit 1) leave none,
    .reg device (goesM &&& (Alu2.sum alu0).bit 31 ||| staysDevice) none (some 0),
    .reg takesM (goesT &&& ~~~(alive &&& (Alu2.sum alu0).bit 31) ||| staysT) none (some 0),
    .reg upTaken (tookJ ||| isB &&& took) none none,
    bad ::= wasBad &&& ~~~goal, early ::= wasBad ]

/-! Fetch: the table of 128 counters in 8 parts, with the choice between them in two slices; one step of the history for each group. -/
nets 12500: nn0 8, nn1 8, nc0 8, nc1 8, hitAny 1, jumpAny 1
nets 19000: pr0 3, pr1 3, even 1, calm 1, pcA 4, pcB 4, other' 30
nets 19100: was0 8, was1 8, wasN0 8, wasN1 8, hold 6, early1 1, adv 1, prC0 3, prC1 3, hitA 1, hitB 1
nets 19150: wayC 3, wayN 3, noN0 1, noN1 1, goT0 30, goT1 30
def plain (p : Exp 30) : Exp 6 := p.part 5 6
def tagPair (e : Exp 36) (p : Exp 30) (i : Nat) : Exp 1 := (e.part (30 + 2 * i) 2 ^^^ p.part (5 + 2 * i) 2).all
def isAt' (e : Exp 36) (p : Exp 30) : Exp 1 := (e.part 30 6 ^^^ plain p).all
def loop : List Line :=
  [ pr0 ::= tagPair tab0 pc 2 ++ tagPair tab0 pc 1 ++ tagPair tab0 pc 0, pr1 ::= tagPair tab1 pc 2 ++ tagPair tab1 pc 1 ++ tagPair tab1 pc 0,
    .reg pcA (~~~nextPc.part 1 4) adv (some 15), .reg pcB (nextPc.part 1 4 ^^^ 5) adv (some 5),
    room ::= ~~~full.bit 2, early1 ::= ~~~here ||| room, adv ::= goal ||| early1,
    irespR ::= adv, news ::= early1 &&& ~~~goal, .reg asked 1 none (some 0), .reg askOld 0 none (some 0), .reg here (asked &&& ~~~goal) none (some 0), back ::= irespR, sent ::= adv, ireqV ::= sent, renew ::= 1, .reg pc nextPc adv (some 0),
    even ::= ~~~pc.bit 0 &&& ~~~goal, calm ::= ~~~goal,
    Fast.jump0 ::= pr0.all &&& even &&& ~~~no0, Fast.jump1 ::= pr1.all &&& calm &&& ~~~no1,
    prC0 ::= tagPair tabC0 elsewhere 2 ++ tagPair tabC0 elsewhere 1 ++ tagPair tabC0 elsewhere 0, prC1 ::= tagPair tabC1 elsewhere 2 ++ tagPair tabC1 elsewhere 1 ++ tagPair tabC1 elsewhere 0,
    hitC0 ::= prC0.all &&& ~~~elsewhere.bit 0, hitC1 ::= prC1.all, jumpsC0 ::= mux upUse (prC0.all &&& ~~~elsewhere.bit 0 &&& ~~~noN0) (prC0.all &&& ~~~elsewhere.bit 0 &&& ~~~noC0), jumpsC1 ::= mux upUse (prC1.all &&& ~~~noN1) (prC1.all &&& ~~~noC1),
    other' ::= mux goal (mux goG0 goT0 (mux goG1 goT1 (goNext ++ (0 : Exp 1)))) ((pc.part 1 29 + 1) ++ (0 : Exp 1)),
    .reg goT0 (tabC0.part 0 30) renew none, .reg goT1 (tabC1.part 0 30) renew none,
    nextPc ::= mux Fast.jump0 (tab0.part 0 30) (mux Fast.jump1 (tab1.part 0 30) other'),
    hit0 ::= pr0.all &&& ~~~pc.bit 0, hit1 ::= pr1.all ]
def changed (a : Exp 7) (d : Exp 1) (o : Exp 8) : Exp 8 :=
  let at' (k : Nat) := mux ((a.part 4 3).is k) d (o.bit k)
  at' 7 ++ at' 6 ++ at' 5 ++ at' 4 ++ at' 3 ++ at' 2 ++ at' 1 ++ at' 0
def eighth (w : Exp 1) (o o' n c : Exp 8) (a : Exp 7) (d : Exp 1) (p : Exp 4) (q : Exp 30) : List Line :=
  [ .ram true w (~~~a.part 0 4) (changed a d o') [(p, n), (~~~a.part 0 4, o')], .ram true w (a.part 0 4) (changed a d o) [(q.part 1 4, c), (a.part 0 4, o)] ]
def pick' (z : Exp 1) (v : Exp 8) (a : Exp 3) : Line :=
  z ::= mux8 (a.bit 2) (a.bit 1) (a.bit 0) (v.bit 0) (v.bit 1) (v.bit 2) (v.bit 3) (v.bit 4) (v.bit 5) (v.bit 6) (v.bit 7)
def pick (z : Exp 1) (v : Exp 8) (a : Exp 7) : Line :=
  z ::= mux8 (a.bit 6) (a.bit 5) (a.bit 4) (v.bit 0) (v.bit 1) (v.bit 2) (v.bit 3) (v.bit 4) (v.bit 5) (v.bit 6) (v.bit 7)
def step (h : Exp 6) (k t : Exp 1) : Exp 6 := mux k (h.part 0 5 ++ t) h
def guesses : List Line :=
  let entry := ~~~plain upPc ++ upTo
  let next := Predict.counts up2Count up2Taken
  [ .ram true (up &&& upTaken &&& ~~~upPc.bit 0) (upPc.part 1 4) entry [(pc.part 1 4, tab0), (elsewhere.part 1 4, tabC0)],
    .ram true (up &&& upTaken &&& upPc.bit 0) (upPc.part 1 4 ^^^ 5) entry [(pcB, tab1)],
    .ram true (up &&& upTaken &&& upPc.bit 0) (upPc.part 1 4) entry [(elsewhere.part 1 4, tabC1)],
    .ram true (up2 &&& ~~~up2Slot) up2At (next ^^^ 2) [(upAt, count0)],
    .ram true (up2 &&& up2Slot) up2At (next ^^^ 2) [(upAt, count1)] ] ++
  eighth (up2 &&& ~~~up2Slot) was0 wasN0 nn0 nc0 up2At (~~~next.bit 1) pcA elsewhere ++ eighth (up2 &&& up2Slot) was1 wasN1 nn1 nc1 up2At (~~~next.bit 1) pcA elsewhere ++
  [ pick no0 nn0 (place pc histNow), pick no1 nn1 (place pc histNow), pick' noC0 nc0 wayC, pick' noC1 nc1 wayC, pick' noN0 nc0 wayN, pick' noN1 nc1 wayN,
    wayC ::= (place elsewhere (hist.part 0 5 ++ takes')).part 4 3, wayN ::= (place elsewhere ((hist.part 0 4 ++ upTaken) ++ takes')).part 4 3,
    hitA ::= pr0.all &&& even, hitB ::= pr1.all &&& calm,
    hold ::= mux goal (step goHist (goH0 ||| goH1) (goG0 ||| goG1)) histNow,
    .reg histNow (mux (hitA ||| hitB) (histNow.part 0 5) (hold.part 1 5) ++ (Fast.jump0 ||| Fast.jump1 ||| ~~~(hitA ||| hitB) &&& hold.bit 0)) adv (some 0) ]

/-! The banks: as before, but the lines of Fast for put0 and the operands are elsewhere. -/
def netOf' {w : Nat} : Exp w → Nat | .net n _ => n | _ => 0
def old := Line.without

/-- The registers that are gone. -/
def gone : List Nat := [testL1, testE1, testN1].map (fun n => (n : Exp 1) |> fun | .net k _ => k | _ => 0) ++ [opA0, opB0, opC0, opA1, opB1].map (fun n => (isLoad n : Exp 4) |> fun | .net k _ => k | _ => 0) ++
  [opA0, opC0, opA1].map (fun n => (flip n : Exp 4) |> fun | .net k _ => k | _ => 0)

def regFile : List Line := bankLines 0 ++ bankLines 1 ++ waits2 ++ aheads ++ choices
def told : List Line :=
  let u := queue 0 .unit; let a := insn0; let b := insn1; let g0 := queue 0 .guess; let g1 := queue 1 .guess
  let br (i : Exp 32) := i.bit 6 &&& ~~~i.bit 2
  [ .reg counts (mux u (mux (a.bit 6) (~~~(a.bit 2 &&& ~~~a.bit 3)) g0) (both &&& b.bit 6)) leave none,
    .reg wrongJal (mux u (mux (a.bit 6) (a.bit 3 &&& ~~~g0) g0) (both &&& b.bit 3 &&& ~~~g1)) leave none,
    .reg isB (mux u (br a) (br b)) leave none, .reg isJ (mux u (a.bit 3) (b.bit 3)) leave none,
    .reg testL0 (mux u (br a &&& (a.bit 14 ^^^ a.bit 12 ^^^ g0)) (both &&& br b &&& (b.bit 14 ^^^ b.bit 12 ^^^ g1))) leave none,
    .reg testE0 (mux u (br a &&& ~~~(a.bit 14 ^^^ a.bit 12 ^^^ g0)) (both &&& br b &&& ~~~(b.bit 14 ^^^ b.bit 12 ^^^ g1))) leave none,
    .reg testN0 (mux u (br a &&& (a.bit 12 ^^^ g0)) (both &&& br b &&& (b.bit 12 ^^^ g1))) leave none,
    off0 ::= ~~~onSecond &&& mux (Alu2.isLess alu0) testL0 (mux (Alu2.isMore alu0) testN0 testE0), off1 ::= onSecond &&& mux (Alu2.isLess alu1) testL0 (mux (Alu2.isMore alu1) testN0 testE0) ]
def fresh : List Line := values ++ told ++ others ++ arrive' ++ places' ++ predecoded ++ operands ++ copies ++ regFile ++ loads' ++ control ++ after ++ loop ++ guesses.filter (·.key ≠ 0)
/-- The tables that guess: the ones with the first memories of `Fast.tables`. -/
def isTable : Line → Bool
  | .ram (aw := a) (w := v) .. => (a, v) = (5, 32) || (a, v) = (4, 36) || (a, v) = (7, 1) || (a, v) = (7, 2)
  | _ => false
/-- The lines before the tables that guess, and those behind them. -/
def before : List Line :=
  let news := fresh.map Line.key
  values ++ old (gone ++ news ++ [got, got + 1, 4800 + 108] ++ [netOf' put0, netOf' putA, netOf' putB] ++ [opA0, opB0, opC0, opA1, opB1].flatMap (fun n => (List.range 6).flatMap fun k => (List.range 4).map (netOf' (high (n + 3720)) + 4 * k + ·))) (Fast.lines.filter (fun l => !isTable l))
def behind : List Line := banks ++ fresh.drop values.length

/-- **All lines but the tables that guess.**  The proof needs only these: whatever a table answers, a wrong guess is found.  So it holds for each netlist
that has them (`Has`). -/
def lines : List Line := before ++ behind

end Quick

def quick : YosysModule := { netlist "rv32i_dual_quick" [] (Quick.before ++ Quick.guesses.filter (·.key = 0) ++ Quick.behind) 20000 with ports := rtl.ports }


end Graphiti.AtomicActions.Rv32.Dual
