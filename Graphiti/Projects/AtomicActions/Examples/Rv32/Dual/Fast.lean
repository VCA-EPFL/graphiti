/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Netlist
import Graphiti.Projects.AtomicActions.Lowering.Replace

/-!
# Two instructions per cycle: a netlist with a faster clock

The registers and the cycles are those of `Netlist.lean`.  Some wires are computed in another way, for an FPGA whose
gates are tables with 4 inputs, where two or four tables next to each other make a choice for free:

* A signal that comes late (`leave`, `moves`, `bad`, a word of the memory) goes into the last gate.  Everything
  else is ready before, for both of its values.
* `opC0` and `opB0` read the same register of the program, so they share a port of the memories.

This file has the new equations only.  `Same.lean` proves that they imply the old ones.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Graphiti.RTLIL.Json (YosysModule)
open Exp (mux mux4 mux8 rep lit)

namespace Fast

/-! ## The word of the memory -/

/-- The word of the memory goes through the last gate only. -/
def loaded (n : Nat) (d : Exp 32) (f : Exp 3) (o : Exp 2) : Line :=
  let p := mux (f.bit 1) 0 o
  let signed := ~~~f.bit 2 &&& ~~~(f.bit 0 &&& o.is 3)
  taken n ::= mux (f.bit 1) (d.part 16 16) (rep 16 (sign n) &&& rep 16 signed) ++
    (mux (f.bit 0 ||| f.bit 1) (mux4 (p.bit 1) (p.bit 0) (d.part 8 8) (d.part 16 8) (d.part 24 8) 0) (rep 8 (sign n) &&& rep 8 signed) ++
      mux4 (p.bit 1) (p.bit 0) (d.part 0 8) (d.part 8 8) (d.part 16 8) (d.part 24 8))

/-! ## Fetch -/

nets 6100: tagHit0 6, tagHit1 6, low0 1, high0 1, low1 1, high1 1, jump0 1, jump1 1

/-- The next address.  The words of the tables come late. -/
def next : List Line :=
  let straight := (pc.part 1 29 + 1) ++ (0 : Exp 1)
  [ tagHit0 ::= tab0.part 30 6 ^^^ tag pc, tagHit1 ::= tab1.part 30 6 ^^^ tag pc,
    low0 ::= (tagHit0.part 0 4).all, high0 ::= (tagHit0.part 4 2).all &&& ~~~pc.bit 0 &&& ~~~goal,
    low1 ::= (tagHit1.part 0 4).all, high1 ::= (tagHit1.part 4 2).all &&& ~~~goal,
    jump0 ::= low0 &&& high0 &&& ~~~no0, jump1 ::= low1 &&& high1 &&& ~~~no1,
    nextPc ::= mux4 jump0 jump1 (mux4 goal goTable straight straight (goNext ++ (0 : Exp 1)) goTarget)
      (tab1.part 0 30) (tab0.part 0 30) (tab0.part 0 30) ]

def request : List Line :=
  [ irespR ::= asked &&& (~~~here ||| room ||| askOld ||| goal),
    sent ::= (~~~asked ||| irespV &&& irespR) &&& ireqR,
    renew ::= ~~~goal ||| early ||| (~~~asked ||| irespV) &&& ireqR ]

/-- As `Predict.tables`, but the history for the next jump does not wait for `early`: then nobody looks at it. -/
def tables : List Line :=
  let pcHist : Exp 6 := hist'.part 0 5 ++ takes'
  let entry := ~~~tag upPc ++ upTo
  let next := Predict.counts up2Count up2Taken
  [ .ram true (up &&& upTaken &&& ~~~upPc.bit 0) (upPc.part 1 4) entry [(pc.part 1 4, tab0), (elsewhere.part 1 4, tabC0)],
    .ram true (up &&& upTaken &&& upPc.bit 0) (upPc.part 1 4) entry [(pc.part 1 4, tab1), (elsewhere.part 1 4, tabC1)],
    .ram true (up2 &&& ~~~up2Slot) up2At (~~~next.bit 1) [(place pc histNow, no0), (place elsewhere pcHist, noC0)],
    .ram true (up2 &&& up2Slot) up2At (~~~next.bit 1) [(place pc histNow, no1), (place elsewhere pcHist, noC1)],
    .ram true (up2 &&& ~~~up2Slot) up2At (next ^^^ 2) [(upAt, count0)],
    .ram true (up2 &&& up2Slot) up2At (next ^^^ 2) [(upAt, count1)] ]

/-! ## The queue -/

nets 6150: two 1, rest0 1, rest1 1, first0 1, first1 1, firstF0 1, firstF1 1, goNew2 1, goOne2 1, goOne3 1, stayOne2 1, stayOne3 1,
  new2 1, new3 1, one2 1, one3 1

/-- What each place of the queue needs to know, if the pair leaves and if it stays. -/
def shape : List Line :=
  let first (v : Exp 4) (i : Nat) := (firstFree v).bit i &&& hereK0
  let two' := full.bit 1 &&& queue 1 .joins
  let rest : Exp 4 := mux two' ((0 : Exp 2) ++ full.part 2 2) ((0 : Exp 1) ++ full.part 1 3)
  [ two ::= two', rest0 ::= rest.bit 0, rest1 ::= rest.bit 1, first0 ::= first rest 0, first1 ::= first rest 1,
    firstF0 ::= first full 0, firstF1 ::= first full 1,
    goNew2 ::= ~~~rest.bit 2, goOne2 ::= mux (rest.bit 2) (~~~two') (~~~first rest 2), goOne3 ::= ~~~first rest 3,
    stayOne2 ::= ~~~full.bit 2 &&& ~~~first full 2, stayOne3 ::= ~~~full.bit 3 &&& ~~~first full 3,
    new2 ::= mux leave goNew2 (~~~full.bit 2), new3 ::= leave ||| ~~~full.bit 3,
    one2 ::= mux leave goOne2 stayOne2, one3 ::= mux leave goOne3 stayOne3 ]

/-- The places 0 and 1. -/
def lowPlace (i : Nat) (r g s : Exp 1) (f : Fld) : Line :=
  queue' i f ::= mux leave (mux r (mux two (queue (i + 2) f) (queue (i + 1) f)) (mux g (entry0 f) (entry1 f)))
    (mux (full.bit i) (queue i f) (mux s (entry0 f) (entry1 f)))

/-- The places 2 and 3. -/
def highPlace (i : Nat) (new one : Exp 1) (f : Fld) : Line :=
  queue' i f ::= mux4 new one (queue i f) (queue 3 f) (entry0 f) (entry1 f)

def places : List Line :=
  Fld.all.map (lowPlace 0 rest0 first0 firstF0) ++ Fld.all.map (lowPlace 1 rest1 first1 firstF1) ++
    Fld.all.map (highPlace 2 new2 one2) ++ Fld.all.map (highPlace 3 new3 one3)

/-! ## Operands -/

nets (n) 0: high 1, mid 1, low 1, same 1

/-- `same z`: `v`, and `a` and `b` are equal. -/
def compare (z : Nat) (v : Exp 1) (a b : Exp 5) : List Line :=
  [ high z ::= (a.part 3 2).eq (b.part 3 2), mid z ::= (a.part 1 2).eq (b.part 1 2), low z ::= v &&& (a.bit 0).eq (b.bit 0),
    same z ::= high z &&& mid z &&& low z ]

/-! For the operand `n`: is its register that of an instruction in the execute, finish or write stage?  Then, the choice if
the pair leaves (`go`...), and if it stays. -/
def run₁ (n : Nat) := same (n + 3720)
def run₀ (n : Nat) := same (n + 3724)
def done₁ (n : Nat) := same (n + 3728)
def done₀ (n : Nat) := same (n + 3732)
def put₁ (n : Nat) := same (n + 3736)
def put₀ (n : Nat) := same (n + 3740)
nets (n) 3700: use' 1, goDone 1, goRun 1, go0 1, goLoad 1, stayWhom 1, stayLoad 1, goFlip 1, goWait 1

/-- The choice for the operand `n`: the register `r`, or a number if `use` is 0. -/
def operand (n : Nat) (r : Exp 5) (use minus : Exp 1) (file' : Exp 32) : List Line :=
  compare (n + 3720) runW1 runR1 r ++ compare (n + 3724) runW0 runR0 r ++ compare (n + 3728) doneW1 doneR1 r ++
    compare (n + 3732) doneW0 doneR0 r ++ compare (n + 3736) putW1 putR1 r ++ compare (n + 3740) putW0 putR0 r ++
  [ use' n ::= use,
    goDone n ::= use' n &&& ~~~run₁ n &&& ~~~run₀ n &&& (done₁ n ||| done₀ n),
    goRun n ::= use' n &&& (run₁ n ||| run₀ n),
    go0 n ::= ~~~use' n ||| run₁ n ||| ~~~run₀ n &&& done₁ n,
    goLoad n ::= loads &&& use' n &&& ~~~run₁ n &&& ~~~run₀ n &&& ~~~done₁ n &&& done₀ n,
    stayWhom n ::= wait n &&& whom n, stayLoad n ::= loads &&& wait n &&& ~~~whom n,
    goFlip n ::= minus,
    late n ::= mux (run₁ n) runLate1 (run₀ n &&& runLate0),
    goWait n ::= use' n &&& late n,
    sel2 n ::= ~~~leave ||| goDone n,
    sel1 n ::= mux leave (goRun n) (~~~(wait n &&& moves)),
    sel0 n ::= mux leave (go0 n) (moves &&& stayWhom n),
    waits' n ::= mux leave (goWait n) (wait n &&& ~~~moves),
    whom' n ::= mux leave (run₁ n) (whom n),
    fromLoad n ::= mux leave (goLoad n) (moves &&& stayLoad n),
    flip' n ::= mux leave (goFlip n) ((flip n).bit 0 &&& wait n),
    file n ::= file' ]

/-- The value of a register, or what is written to it now. -/
def read (n : Nat) : Exp 32 := mux (put₁ n) putD1 (mux (put₀ n) put0 (bankA n ^^^ bankB n))

/-- `opC0` is the same register as `opB0`. -/
def operands : List Line :=
  operand opA0 (regsOf.part 0 5) 1 0 (read opA0) ++
  operand opB0 (regsOf.part 5 5) (uses₂ insn0 &&& ~~~isSt insn0) (ctl insn0 .minus) (read opB0) ++
  operand opC0 (regsOf.part 5 5) 1 0 (file opB0) ++ operand opA1 (regsOf.part 10 5) 1 0 (read opA1) ++
  operand opB1 (regsOf.part 15 5) (uses₂ insn1) (ctl insn1 .minus) (read opB1)

/-- The two banks, with one port for `opB0` and `opC0`. -/
def writing : List Line :=
  [ put0 ::= mux putIsLoad putLoad putD0,
    .ram true (putW0 &&& ~~~putSame) putR0 putA [(insn0.part 15 5, bankA opA0), (insn0.part 20 5, bankA opB0),
      (insn1.part 15 5, bankA opA1), (insn1.part 20 5, bankA opB1), (putR1, crossA)],
    .ram true putW1 putR1 putB [(insn0.part 15 5, bankB opA0), (insn0.part 20 5, bankB opB0),
      (insn1.part 15 5, bankB opA1), (insn1.part 20 5, bankB opB1), (putR0, crossB)],
    bankA opC0 ::= bankA opB0, bankB opC0 ::= bankB opB0 ] ++ Dual.writing.drop 3

/-! ## From the queue to the execute stage -/

nets 6400: upperI 1, longI 1, signI 1, jumps 1, branches 1, shortI 1, upperE 1, longE 1, signE 1, jumpsE 1, branchesE 1, shortE 1,
  lowJ 5, lowB 5, plus 32, plusE 30

/-- The number to add, with each kind of instruction decoded once.  With the letter `E`: for the address where to go if the guess was wrong,
which is the next instruction if the guess is a jump. -/
def targets : List Line :=
  let i := unitInsn
  let g := unitOf .guess
  let low (j b : Exp 1) : Exp 5 := rep 5 j &&& lowJ ||| rep 5 b &&& lowB
  [ upperI ::= i.bit 4, longI ::= i.bit 4 ||| i.bit 3, signI ::= i.bit 31,
    jumps ::= i.bit 3 &&& ~~~i.bit 4, branches ::= ~~~i.bit 3 &&& ~~~i.bit 4, shortI ::= ~~~i.bit 4,
    upperE ::= i.bit 4 &&& ~~~g, longE ::= (i.bit 4 ||| i.bit 3) &&& ~~~g, signE ::= i.bit 31 &&& ~~~g,
    jumpsE ::= i.bit 3 &&& ~~~i.bit 4 &&& ~~~g, branchesE ::= ~~~i.bit 3 &&& ~~~i.bit 4 &&& ~~~g, shortE ::= ~~~i.bit 4 &&& ~~~g,
    lowJ ::= i.bit 20 ++ i.part 21 4, lowB ::= i.bit 7 ++ i.part 8 4,
    plus ::= mux upperI (i.part 20 12) (rep 12 signI) ++ (mux longI (i.part 12 8) (rep 8 signI) ++
      ((low jumps branches).bit 4 ++ ((i.part 25 6 &&& rep 6 shortI) ++ ((low jumps branches).part 0 4 ++ (0 : Exp 1))))),
    plusE ::= mux upperE (i.part 20 12) (rep 12 signE) ++ (mux longE (i.part 12 8) (rep 8 signE) ++
      ((low jumpsE branchesE).bit 4 ++ ((i.part 25 6 &&& rep 6 shortE) ++
        ((low jumpsE branchesE).part 2 2 ++ (g ||| (low jumpsE branchesE).bit 1))))),
    load' target (base + plus), load' elsewhere (base.part 2 30 + plusE) ]

nets 6550: may 1, out 1, inR1 1, inW0 1, inW1 1, inM 1, inS 1, isR0 1, isR1 1, isW0 1, isW1 1, isM 1, isS 1,
  us1 1, us2 1, us3 1, us4 1, wait0 1, wait1 1, store0 1, bad0 1, waitJ 1, waitS 1

/-- A register that is cleared if the last instructions were wrong; `a` if the pair leaves. -/
def life (z a b : Exp 1) : Line := .reg z (~~~out &&& mux leave a b) none (some 0)

/-- Which instructions run in the next cycle.  `in...`: from the queue; `is...`: those that stay. -/
def control : List Line :=
  [ us1 ::= uses₁ insn0, us2 ::= uses₂ insn0, us3 ::= uses₁ insn1, us4 ::= uses₂ insn1,
    wait0 ::= us1 &&& late opA0 ||| us2 &&& late opC0, wait1 ::= us3 &&& late opA1 ||| us4 &&& late opB1,
    store0 ::= isSt insn0, bad0 ::= ~~~isLegal insn0, waitJ ::= jumpReg &&& (queue 0 .unit ||| store0 ||| both &&& queue 1 .unit), waitS ::= both &&& wait1 ||| waitJ,
    may ::= full.bit 0 &&& ~~~goal, out ::= moves &&& bad,
    inR1 ::= full.bit 0 &&& ~~~goal &&& both, inW0 ::= may &&& writes insn0, inW1 ::= may &&& both &&& writes insn1,
    inM ::= may &&& (isLd insn0 ||| isSt insn0), inS ::= may &&& (wait0 ||| waitS ||| bad0),
    isR0 ::= run0 &&& ~~~goal, isR1 ::= run1 &&& ~~~goal, isW0 ::= runW0 &&& ~~~goal, isW1 ::= runW1 &&& ~~~goal,
    isM ::= memory &&& ~~~goal, isS ::= illegal &&& run0 &&& ~~~goal,
    life run0 may isR0, life run1 inR1 isR1, life runW0 inW0 isW0, life runW1 inW1 isW1, life memory inM isM,
    .reg stay (mux leave (inS &&& ~~~bad) (mux moves (isS &&& ~~~bad) stay)) none (some 0) ]

/-! ## From the execute stage to the finish stage -/

nets 6600: doneA 1, doneB 1, doneR 1, again 1, answered 1, goes 1, goesWrong 1, goesW1 1, staysW1 1, goesBad 1, badJ 1, badB 1, goesM 1, goesR 1,
  staysHeld 1, staysDevice 1, goesT 1, staysT 1, tookJ 1

/-- The comparison of a branch (`off0`, `off1`) and the sum come last. -/
def after : List Line :=
  let took := off0 ^^^ off1 ^^^ guess
  [ doneA ::= isR0 &&& runW0, doneB ::= isR0 &&& run1 &&& runW1, doneR ::= isR0 &&& jumpReg, again ::= goal &&& ~~~sent,
    answered ::= mrespV &&& mrespR, goes ::= leave &&& isR0 &&& ~~~bad,
    goesWrong ::= goes &&& (wrongJal ||| badTarget) ||| out ||| again,
    goesW1 ::= goes &&& doneB &&& ~~~((wrongJal ||| badTarget) &&& ~~~onSecond), staysW1 ::= doneW1 &&& ~~~moves,
    goesBad ::= goes &&& badTarget, badJ ::= goesBad &&& isJ ||| wasBad &&& ~~~moves, badB ::= goesBad &&& isB,
    goesM ::= goes &&& memory, goesR ::= goes &&& jumpReg, staysHeld ::= ~~~leave &&& holds &&& ~~~answered,
    staysDevice ::= device &&& ~~~moves, goesT ::= leave &&& dreqV, staysT ::= ~~~leave &&& ~~~moves &&& (takesM ||| answered &&& asks),
    tookJ ::= moves &&& wasReg ||| isJ,
    .reg goal (goes &&& (off0 ||| off1) ||| goesWrong) none (some 0),
    .reg doneW0 (mux leave (doneA &&& ~~~bad) (doneW0 &&& ~~~moves)) none (some 0),
    .reg doneW1 (goesW1 &&& ~~~off0 ||| staysW1) none (some 0),
    .reg wasReg (mux leave (doneR &&& ~~~bad) (wasReg &&& ~~~moves)) none (some 0),
    .reg wasBad (badJ ||| badB &&& took) none (some 0),
    .reg holds (goesM &&& sum0.bit 31 ||| goesR &&& sum0.bit 1 ||| staysHeld) none (some 0),
    .reg device (goesM &&& sum0.bit 31 ||| staysDevice) none (some 0),
    .reg takesM (goesT &&& ~~~(alive &&& sum0.bit 31) ||| staysT) none (some 0),
    .reg upTaken (tookJ ||| isB &&& took) none none ]

/-! ## The netlist -/

/-- The nets that have a new equation. -/
def changed : List Nat :=
  ([loaded got drespD sizeM (done0.part 0 2), loaded gotDev mrespD sizeM (done0.part 0 2)] ++ request ++ next ++ places ++
    operands ++ targets ++ control ++ after).map Line.key

/-- The lines that stay. -/
def old (ls : List Line) : List Line := Line.without changed ls

def lines : List Line :=
  values ++ learned ++ old finish ++ [loaded got drespD sizeM (done0.part 0 2), loaded gotDev mrespD sizeM (done0.part 0 2)] ++
    old execute ++ tables ++ next ++
    request ++ old front ++ arrive ++ shape ++ places ++ old held ++ groups ++ writing ++ operands ++ old Dual.operands ++
    old issue ++ targets ++ control ++ after ++ old toFinish ++ old learn

end Fast

def fast : YosysModule := { netlist "rv32i_dual_fast" [] Fast.lines 10000 with ports := rtl.ports }

end Graphiti.AtomicActions.Rv32.Dual
