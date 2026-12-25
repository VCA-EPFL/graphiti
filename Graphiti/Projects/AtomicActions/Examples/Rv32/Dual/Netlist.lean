/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.Blocks

/-!
# Two instructions per cycle: the netlist

```
 fetch      two words at once, from a multiple of 8; tables guess where the next two are
 arrive     the words, and may they run together?
 queue      four instructions; the oldest two read the registers
 execute    two adders, one unit for addresses and branches, the request to the memory
 finish     the answer of the memory, the second half of a shift
 write      two banks of registers, whose exclusive or is the value
```

The instructions stay in order.  Two of them move together if the second one does not need the first
one, and only the first one uses the memory.  An operand comes from the registers, or from any result that is
computed at this moment.

The state of the tables that guess (`Predict`) does not matter for the result.

Nets are listed by stage.  Net 2 is the clock.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering
open Graphiti.RTLIL.Json (Port YosysModule)
open Exp (mux mux4 mux8 rep lit)

/-! ## The nets -/

/-! The ports. -/
nets 3: ireqV 1, ireqR 1, irespV 1, irespR 1, dreqV 1, dreqR 1, dreqW 1, drespV 1, drespR 1, mreqV 1, mreqR 1, mreqW 1,
  mrespV 1, mrespR 1, ireqA 32, irespD 64, dreqA 32, dreqD 32, dreqS 4, drespD 32, mreqA 32, mreqD 32, mreqS 4, mrespD 32

/-! Fetch.  `goal`: fetch from `newPc` instead of `pc`, because the last instructions were wrong.  `askK`, `askG`, `askH`: which
words of the last request are wanted, if one jumps, and if the table knows it. -/
nets 400: pc 30, newPc 30, goal 1, asked 1, askOld 1, askK0 1, askK1 1, askG0 1, askG1 1, askH0 1, askH1 1, askL 29, gid 3,
  goTable 1, goTarget 30, goNext 29, goG0 1, goG1 1, goH0 1, goH1 1, goHist 6, hist 6, histNow 6
nets 700: askPc 30, nextPc 30, sent 1, back 1, news 1, free 1, cand 30, early 1, turns 1, hist' 6, known0 1, known1 1, jumps0 1,
  jumps1 1, hit0 1, hit1 1, jumpsC0 1, jumpsC1 1, hitC0 1, hitC1 1, renew 1
nets 900: tab0 36, tab1 36, tabC0 36, tabC1 36, no0 1, no1 1, noC0 1, noC1 1, count0 2, count1 2

/-! Arrive. -/
nets 1100: here 1, word0 32, word1 32, hereK0 1, hereK1 1, hereG0 1, hereG1 1, hereH0 1, hereH1 1, hereId 3,
  lastRd 5, lastW 1, lastU 1, lastL 1, enter 1, joins0 1, joins1 1

/-- What the queue keeps of an instruction.  Its address is that of its group, with `slot`. -/
inductive Fld where
  | unit | joins | slot | guess | hit | gid | insn

namespace Fld

@[reducible] def w : Fld → Nat
  | gid => 3
  | insn => 32
  | _ => 1

def at' : Fld → Nat
  | unit => 0 | joins => 1 | slot => 2 | guess => 3 | hit => 4 | gid => 5 | insn => 8

def all : List Fld := [unit, joins, slot, guess, hit, gid, insn]

end Fld

/-- The queue, and what it will have in the next cycle.  `full i`: there is an instruction at the place `i`. -/
def queue (i : Nat) (f : Fld) : Exp f.w := .net (1300 + 40 * i + f.at') f.w
def queue' (i : Nat) (f : Fld) : Exp f.w := .net (1500 + 40 * i + f.at') f.w
nets 1700: full 4, room 1, full' 4, both 1, regsOf 20, group 59, waits 1

/-! Execute. -/
nets 1800: run0 1, run1 1, runW0 1, runW1 1, runR0 5, runR1 5, runLate0 1, runLate1 1, stay 1, illegal 1, load 1, store 1, memory 1, jumpReg 1,
  onSecond 1, isB 1, isJ 1, upper 1, guess 1, counts 1, wrongJal 1, wasHit 1, elsewhere 30, takes' 1, target 32, link4 32,
  guessPc 30, unitPc 30, testL0 1, testE0 1, testN0 1, testL1 1, testE1 1, testN1 1
def ctlOf (k : Nat) (c : Ctl) : Exp c.w := .net (2100 + 20 * k + match c with
  | .minus => 0 | .uns => 1 | .alt => 2 | .both => 3 | .either => 4 | .sum => 5 | .less => 6 | .right => 7 | .left => 8
  | .lui => 9 | .link => 10 | .late => 11 | .f3 => 12) c.w
nets 2200: leave 1, alive 1, off0 1, off1 1, badTarget 1, wrong 1, wrongFirst 1, jumped 1, linkWord 32, base 32
/-- The two units that compute. -/
def alu0 := 2400
def alu1 := 2600

/-! Operands: five of them, from the numbers `opA0`.... -/
nets (n) 0: sel2 1, sel1 1, sel0 1, late 1, waits' 1, whom' 1, fromLoad 1, flip' 1, wait 1, whom 1, isLoad 4, flip 4,
  bankA 32, bankB 32, file 32, keep 32, value 32
def opA0 := 3000
def opB0 := 3200
def opC0 := 3400
def opA1 := 3600
def opB1 := 3800

/-! Finish. -/
nets 4000: doneW0 1, doneW1 1, doneR0 5, doneR1 5, done0 32, done1 32, by0 4, by1 4, turn0 1, turn1 1, fill0 1, fill1 1,
  asks 1, isLoadM 1, device 1, writeM 1, sentM 1, gotM 1, holds 1, takesM 1, sizeM 3, dataM 32, bytesM 4,
  wasReg 1, wasBad 1, goalM 30, pcM 30, guessM 30, guessedM 1
nets 4400: moves 1, bad 1, loads 1
def end0 := 4500
def end1 := 4600
def got := 4700
def gotDev := 4740

/-! Write. -/
nets 4800: putW0 1, putW1 1, putR0 5, putR1 5, putD0 32, putD1 32, putLoad 32, putIsLoad 1, putSame 1, put0 32, crossA 32, crossB 32, putA 32, putB 32

/-! What the branches did. -/
nets 5200: up 1, upTaken 1, upHit 1, upPc 30, upTo 30, upHist 6, up2 1, up2At 7, up2Slot 1, up2Taken 1, up2Count 2,
  upUse 1, upAt 7

/-! ## Fetch and guess -/

/-- Where the counters for this address are: the last six jumps count too. -/
def place (p : Exp 30) (h : Exp 6) : Exp 7 := (p.part 5 3 ^^^ h.part 0 3 ^^^ h.part 3 3) ++ p.part 1 4

/-- A few bits that stand for the address. -/
def tag (p : Exp 30) : Exp 6 := p.part 5 6 ^^^ p.part 11 6 ^^^ ((0 : Exp 1) ++ p.part 17 5)

def isAt (e : Exp 36) (p : Exp 30) : Exp 1 := (e.part 30 6 ^^^ tag p).all

namespace Predict

/-- For the instructions at `p`: does the table have them, and do they jump? -/
def look (p : Exp 30) (e₀ e₁ : Exp 36) (n₀ n₁ h₀ h₁ j₀ j₁ : Exp 1) : List Line :=
  [ h₀ ::= isAt e₀ p &&& ~~~p.bit 0, h₁ ::= isAt e₁ p, j₀ ::= h₀ &&& ~~~n₀, j₁ ::= h₁ &&& ~~~n₁ ]

/-- One more jump in the history, if there was a branch. -/
def push (h : Exp 6) (k₀ t₀ k₁ t₁ : Exp 1) : Exp 6 :=
  let g := mux k₀ (h.part 0 5 ++ t₀) h
  mux (k₁ &&& ~~~t₀) (g.part 0 5 ++ t₁) g

/-- A counter of two bits. -/
def counts (c : Exp 2) (up : Exp 1) : Exp 2 :=
  mux up (c.bit 1 ||| c.bit 0) (c.bit 1 &&& c.bit 0) ++ mux up (c.bit 1 ||| ~~~c.bit 0) (c.bit 1 &&& ~~~c.bit 0)

def pcHist : Exp 6 := hist'.part 0 5 ++ (early ||| takes')

def tables : List Line :=
  let entry := ~~~tag upPc ++ upTo
  let next := Predict.counts up2Count up2Taken
  [ .ram true (up &&& upTaken &&& ~~~upPc.bit 0) (upPc.part 1 4) entry [(pc.part 1 4, tab0), (elsewhere.part 1 4, tabC0)],
    .ram true (up &&& upTaken &&& upPc.bit 0) (upPc.part 1 4) entry [(pc.part 1 4, tab1), (elsewhere.part 1 4, tabC1)],
    .ram true (up2 &&& ~~~up2Slot) up2At (~~~next.bit 1) [(place pc histNow, no0), (place elsewhere pcHist, noC0)],
    .ram true (up2 &&& up2Slot) up2At (~~~next.bit 1) [(place pc histNow, no1), (place elsewhere pcHist, noC1)],
    .ram true (up2 &&& ~~~up2Slot) up2At (next ^^^ 2) [(upAt, count0)],
    .ram true (up2 &&& up2Slot) up2At (next ^^^ 2) [(upAt, count1)] ]

end Predict

def front : List Line :=
  [ askPc ::= mux goal newPc pc,
    ireqA ::= askPc.part 1 29 ++ (0 : Exp 3),
    free ::= ~~~here ||| room,
    irespR ::= asked &&& (free ||| askOld ||| goal),
    back ::= irespV &&& irespR,
    ireqV ::= ~~~asked ||| back,
    sent ::= ireqV &&& ireqR,
    news ::= back &&& ~~~askOld &&& ~~~goal ] ++
  Predict.look pc tab0 tab1 no0 no1 hit0 hit1 jumps0 jumps1 ++
  Predict.look elsewhere tabC0 tabC1 noC0 noC1 hitC0 hitC1 jumpsC0 jumpsC1 ++
  [ cand ::= mux early goalM elsewhere,
    renew ::= ~~~goal ||| sent ||| early,
    turns ::= mux goal goTable (jumps0 ||| jumps1),
    nextPc ::= mux8 goal turns (~~~goal &&& jumps0) ((pc.part 1 29 + 1) ++ (0 : Exp 1)) (tab0.part 0 30) (tab1.part 0 30)
      (tab0.part 0 30) (goNext ++ (0 : Exp 1)) newPc goTarget newPc,
    .reg pc nextPc (goal ||| sent) (some 0),
    .reg newPc cand renew none,
    .reg goal (leave &&& run0 &&& ~~~goal &&& wrong &&& ~~~bad ||| moves &&& bad ||| goal &&& ~~~sent) none (some 0),
    .reg goTable ((jumpsC0 ||| jumpsC1) &&& ~~~early) renew none,
    .reg goTarget (mux jumpsC0 (tabC0.part 0 30) (tabC1.part 0 30)) renew none,
    .reg goNext (cand.part 1 29 + 1) renew none,
    .reg goG0 (jumpsC0 &&& ~~~early) renew none, .reg goG1 (jumpsC1 &&& ~~~early) renew none,
    .reg goH0 (hitC0 &&& ~~~early) renew none, .reg goH1 (hitC1 &&& ~~~early) renew none,
    .reg goHist Predict.pcHist renew none,
    .reg histNow (mux goal (mux sent (Predict.push goHist goH0 goG0 goH1 goG1) goHist) (Predict.push histNow hit0 jumps0 hit1 jumps1))
      (goal ||| sent) (some 0),
    .reg asked (sent ||| asked &&& ~~~back) none (some 0),
    .reg askOld (~~~sent &&& (goal ||| askOld)) none (some 0),
    .reg askK0 (~~~askPc.bit 0) sent none,
    .reg askK1 (~~~mux goal goG0 jumps0) sent none,
    .reg askG0 (mux goal goG0 jumps0) sent none, .reg askG1 (mux goal goG1 jumps1) sent none,
    .reg askH0 (mux goal goH0 hit0) sent none, .reg askH1 (mux goal goH1 hit1) sent none,
    .reg askL (askPc.part 1 29) sent none ]

/-! ## Arrive -/

/-- What the queue gets. -/
def entry0 : (f : Fld) → Exp f.w
  | .unit => usesUnit word0 hereG0 | .joins => joins0 | .slot => 0 | .guess => hereG0 | .hit => hereH0
  | .gid => hereId | .insn => word0
def entry1 : (f : Fld) → Exp f.w
  | .unit => usesUnit word1 hereG1 | .joins => joins1 | .slot => 1 | .guess => hereG1 | .hit => hereH1
  | .gid => hereId | .insn => word1

def arrive : List Line :=
  [ enter ::= here &&& room &&& ~~~goal,
    joins0 ::= pairs lastRd lastW lastU lastL word0 hereG0,
    joins1 ::= pairs (mux hereK0 (word0.part 7 5) lastRd) (mux hereK0 (writes word0) lastW)
      (mux hereK0 (usesUnit word0 hereG0) lastU) (mux hereK0 (isLast word0 hereG0) lastL) word1 hereG1,
    .reg here (news ||| here &&& ~~~free &&& ~~~goal) none (some 0),
    .reg word0 (irespD.part 0 32) free none, .reg word1 (irespD.part 32 32) free none,
    .reg hereK0 askK0 free none, .reg hereK1 askK1 free none, .reg hereG0 askG0 free none, .reg hereG1 askG1 free none,
    .reg hereH0 askH0 free none, .reg hereH1 askH1 free none, .reg hereId gid free none,
    .reg gid (gid + 1) news (some 0),
    .reg lastRd (mux hereK1 (word1.part 7 5) (word0.part 7 5)) enter none,
    .reg lastW (mux hereK1 (writes word1) (writes word0)) enter none,
    .reg lastU (mux hereK1 (usesUnit word1 hereG1) (usesUnit word0 hereG0)) enter none,
    .reg lastL (mux hereK1 (isLast word1 hereG1) (isLast word0 hereG0)) enter none ]

/-! ## The queue -/

/-- What is left in the queue, and the first free place. -/
def rest : Exp 4 := mux both ((0 : Exp 2) ++ full.part 2 2) ((0 : Exp 1) ++ full.part 1 3)
def firstFree (v : Exp 4) : Exp 4 := (v.part 0 3 ++ (1 : Exp 1)) &&& ~~~v

def more (v : Exp 4) : Exp 4 :=
  let f := firstFree v
  v ||| rep 4 enter &&& (f ||| rep 4 (hereK0 &&& hereK1) &&& (f.part 0 3 ++ (0 : Exp 1)))

/-- The place `i` gets its own instruction, one from further back, or a new one. -/
def slotLines (i : Nat) (f : Fld) : List Line :=
  let first v := (firstFree v).bit i &&& hereK0
  let new := ~~~mux leave (rest.bit i) (full.bit i)
  let one := mux leave (mux (rest.bit i) (~~~both) (~~~first rest)) (~~~full.bit i &&& ~~~first full)
  let two := leave &&& rest.bit i &&& both
  [ queue' i f ::= if i < 2 then mux8 new two one (queue i f) (queue (i + 1) f) (queue (i + 2) f) (queue (i + 2) f)
        (entry0 f) (entry1 f) (entry0 f) (entry1 f)
      else mux4 new one (queue i f) (queue 3 f) (entry0 f) (entry1 f),
    .reg (queue i f) (queue' i f) none (some 0) ]

def held : List Line :=
  [ both ::= full.bit 1 &&& queue 1 .joins ] ++ (List.range 4).flatMap (fun i => Fld.all.flatMap (slotLines i)) ++
  [ full' ::= rep 4 (~~~goal) &&& mux leave (more rest) (more full),
    .reg full full' none (some 0), .reg room (~~~full'.bit 2) none (some 1),
    .reg regsOf ((queue' 1 .insn).part 15 10 ++ (queue' 0 .insn).part 15 10) none (some 0) ]

/-- The oldest two instructions, and the registers that they read. -/
abbrev insn0 : Exp 32 := queue 0 .insn
abbrev insn1 : Exp 32 := queue 1 .insn

/-- The instruction that uses the unit for addresses. -/
def second : Exp 1 := ~~~queue 0 .unit
def unitInsn : Exp 32 := mux second insn1 insn0
def unitOf (f : Fld) : Exp f.w := mux second (queue 1 f) (queue 0 f)

/-! ## Operands -/

/-- One word, with 4 copies of its control bits. -/
def flipped (n : Nat) : Exp 32 :=
  let lane i := mux ((isLoad n).bit i) (putLoad.part (8 * i) 8) ((keep n).part (8 * i) 8) ^^^ rep 8 ((flip n).bit i)
  lane 3 ++ (lane 2 ++ (lane 1 ++ lane 0))

/-- An operand of the pair that will be in the execute stage: the register `r`, or the number `x` if `use` is 0; inverted
if `minus`.  The newest result for this register is the right one.  If it is not complete, the operand waits, and gets
it from the finish stage. -/
def operand (n : Nat) (r : Exp 5) (use : Exp 1) (x : Exp 32) (minus : Exp 1) : List Line :=
  let run₁ := runW1 &&& runR1.eq r
  let run₀ := runW0 &&& runR0.eq r
  let done₁ := doneW1 &&& doneR1.eq r
  let done₀ := doneW0 &&& doneR0.eq r
  let gets := wait n &&& moves
  let put₁ := putW1 &&& putR1.eq r
  [ late n ::= mux run₁ runLate1 (run₀ &&& runLate0),
    sel2 n ::= mux leave (use &&& ~~~run₁ &&& ~~~run₀ &&& (done₁ ||| done₀)) 1,
    sel1 n ::= mux leave (use &&& (run₁ ||| run₀)) (~~~gets),
    sel0 n ::= mux leave (~~~use ||| run₁ ||| ~~~run₀ &&& done₁) (gets &&& whom n),
    waits' n ::= mux leave (use &&& late n) (wait n &&& ~~~moves),
    whom' n ::= mux leave run₁ (whom n),
    fromLoad n ::= loads &&& mux leave (use &&& ~~~run₁ &&& ~~~run₀ &&& ~~~done₁ &&& done₀) (gets &&& ~~~whom n),
    flip' n ::= mux leave minus ((flip n).bit 0 &&& wait n),
    file n ::= mux4 (put₁ ||| putW0 &&& putR0.eq r) put₁ (bankA n ^^^ bankB n) (bankA n ^^^ bankB n) put0 putD1,
    .reg (keep n) (mux8 (sel2 n) (sel1 n) (sel0 n) (file n) x (result alu0) (result alu1) (ended end0) (ended end1)
      (value n) (value n)) none none,
    .reg (wait n) (waits' n) none (some 0), .reg (whom n) (whom' n) none none,
    .reg (isLoad n) (rep 4 (fromLoad n)) none (some 0), .reg (flip n) (rep 4 (flip' n)) none (some 0) ]

/-- The five operands of the pair in the execute stage. -/
def values : List Line := [opA0, opB0, opC0, opA1, opB1].map fun n => value n ::= flipped n

def operands : List Line :=
  operand opA0 (regsOf.part 0 5) 1 0 0 ++ operand opB0 (regsOf.part 5 5) (uses₂ insn0 &&& ~~~isSt insn0) (imm insn0) (ctl insn0 .minus) ++
  operand opC0 (regsOf.part 5 5) 1 0 0 ++ operand opA1 (regsOf.part 10 5) 1 0 0 ++
  operand opB1 (regsOf.part 15 5) (uses₂ insn1) (imm insn1) (ctl insn1 .minus)

/-! ## From the queue to the execute stage -/

/-- The pair in the queue goes on. -/
def go : Exp 1 := full.bit 0 &&& ~~~goal &&& ~~~bad

/-- Registers that change when the pair in the execute stage leaves. -/
def load' {w : Nat} (z d : Exp w) : Line := .reg z d leave none

def issue : List Line :=
  let i := unitInsn
  let g := unitOf .guess
  let there := base + offset i
  [ base ::= group.part 30 29 ++ (unitOf .slot ++ (0 : Exp 2)),
    waits ::= uses₁ insn0 &&& late opA0 ||| uses₂ insn0 &&& late opC0 |||
      both &&& (uses₁ insn1 &&& late opA1 ||| uses₂ insn1 &&& late opB1) |||
      jumpReg &&& (queue 0 .unit ||| isSt insn0 ||| both &&& queue 1 .unit),
    .reg run0 (mux leave go (run0 &&& ~~~(goal ||| moves &&& bad))) none (some 0),
    .reg run1 (mux leave (go &&& both) (run1 &&& ~~~(goal ||| moves &&& bad))) none (some 0),
    .reg runW0 (mux leave (go &&& writes insn0) (runW0 &&& ~~~(goal ||| moves &&& bad))) none (some 0),
    .reg runW1 (mux leave (go &&& both &&& writes insn1) (runW1 &&& ~~~(goal ||| moves &&& bad))) none (some 0),
    .reg memory (mux leave (go &&& (isLd insn0 ||| isSt insn0)) (memory &&& ~~~(goal ||| moves &&& bad))) none (some 0),
    .reg stay (mux leave ((waits ||| ~~~isLegal insn0) &&& go) (mux moves (illegal &&& run0 &&& ~~~goal &&& ~~~bad) stay)) none (some 0),
    load' illegal (~~~isLegal insn0),
    load' runR0 (insn0.part 7 5), load' runR1 (insn1.part 7 5), load' runLate0 (ctl insn0 .late), load' runLate1 (ctl insn1 .late),
    load' load (isLd insn0), load' store (isSt insn0), load' jumpReg (isJalr insn0),
    load' onSecond second, load' isB (isBr i), load' isJ (isJal i), load' upper (isAuipc i), load' guess g, load' wasHit (unitOf .hit),
    load' counts (mux second (both &&& (isBr insn1 ||| isJal insn1)) (~~~isJalr insn0 &&& (isBr insn0 ||| isJal insn0 ||| g))),
    load' wrongJal (mux second (both &&& isJal insn1 &&& ~~~g) (~~~isJalr insn0 &&& mux (isJal insn0) (~~~g) (g &&& ~~~isBr insn0))),
    load' testL0 (~~~second &&& isBr insn0 &&& insn0.bit 14), load' testE0 (~~~second &&& isBr insn0 &&& ~~~insn0.bit 14),
    load' testN0 (~~~second &&& isBr insn0 &&& (insn0.bit 12 ^^^ queue 0 .guess)),
    load' testL1 (second &&& both &&& isBr insn1 &&& insn1.bit 14), load' testE1 (second &&& both &&& isBr insn1 &&& ~~~insn1.bit 14),
    load' testN1 (second &&& both &&& isBr insn1 &&& (insn1.bit 12 ^^^ queue 1 .guess)),
    -- where to go if the guess was wrong
    load' elsewhere (base.part 2 30 + mux g 1 ((offset i).part 2 30)), load' takes' (~~~g),
    load' target there, load' link4 (base + 4), load' guessPc (group.part 0 30), load' unitPc (base.part 2 30) ] ++
  Ctl.all.map (fun c => load' (ctlOf 0 c) (ctl insn0 c)) ++ Ctl.all.map (fun c => load' (ctlOf 1 c) (ctl insn1 c))

/-- The address of each group, and what was fetched after it. -/
def groups : List Line :=
  [ .ram false back gid (askL ++ pc) [(unitOf .gid, group)] ]

/-! ## The execute stage -/

/-- The sum of the first unit is also the address for the memory, and the goal of an indirect jump. -/
abbrev sum0 : Exp 32 := Alu2.sum alu0

def execute : List Line :=
  [ linkWord ::= mux upper target link4 ] ++
  Alu2.lines alu0 (ctlOf 0) (value opA0) (value opB0) linkWord ++ Alu2.lines alu1 (ctlOf 1) (value opA1) (value opB1) linkWord ++
  [ off0 ::= (Alu2.isLess alu0 &&& testL0 ||| ~~~Alu2.isLess alu0 &&& ~~~Alu2.isMore alu0 &&& testE0) ^^^ testN0,
    off1 ::= (Alu2.isLess alu1 &&& testL1 ||| ~~~Alu2.isLess alu1 &&& ~~~Alu2.isMore alu1 &&& testE1) ^^^ testN1,
    badTarget ::= counts &&& guess &&& ~~~(target.part 2 30).eq guessPc &&& (isB ||| isJ),
    wrong ::= off0 ||| off1 ||| wrongJal ||| badTarget,
    wrongFirst ::= off0 ||| (wrongJal ||| badTarget) &&& ~~~onSecond,
    jumped ::= isJ ||| isB &&& (off0 ^^^ off1 ^^^ guess),
    alive ::= run0 &&& ~~~goal &&& ~~~bad,
    dreqV ::= memory &&& run0 &&& ~~~goal &&& ~~~stay &&& moves &&& ~~~wasBad,
    dreqA ::= sum0.part 2 30 ++ (0 : Exp 2),
    dreqW ::= store &&& ~~~sum0.bit 31,
    dreqS ::= places (ctlOf 0 .f3) (sum0.part 0 2),
    dreqD ::= placed (value opC0) (ctlOf 0 .f3) (sum0.part 0 2),
    leave ::= moves &&& ~~~stay &&& (~~~memory ||| dreqR) ]

/-! ## The finish stage -/

def finish : List Line :=
  [ early ::= wasReg ||| wasBad,
    bad ::= wasReg &&& ~~~(guessedM &&& goalM.eq guessM) ||| wasBad,
    moves ::= ~~~(asks &&& ~~~drespV) &&& ~~~holds,
    loads ::= isLoadM &&& ~~~device,
    drespR ::= takesM,
    mreqV ::= device &&& ~~~sentM,
    mreqA ::= done0.part 2 30 ++ (0 : Exp 2),
    mreqD ::= dataM, mreqS ::= bytesM, mreqW ::= writeM,
    mrespR ::= device &&& sentM &&& ~~~gotM ] ++
  ending end0 done0 by0 turn0 fill0 ++ ending end1 done1 by1 turn1 fill1 ++
  takes got drespD sizeM (done0.part 0 2) ++ takes gotDev mrespD sizeM (done0.part 0 2)

/-- The execute stage gives `d`; a stage that leaves nothing behind gives 0. -/
def moved (z d : Exp 1) : Line := .reg z (mux leave d (z &&& ~~~moves)) none (some 0)

def toFinish : List Line :=
  let answered := mrespV &&& mrespR
  [ moved doneW0 (alive &&& runW0), moved doneW1 (alive &&& run1 &&& runW1 &&& ~~~wrongFirst),
    moved asks dreqV, moved device (alive &&& memory &&& sum0.bit 31),
    moved wasReg (alive &&& jumpReg), moved wasBad (alive &&& badTarget &&& jumped),
    -- a jump to an address that is not a multiple of 4 stays here
    .reg holds (mux leave (alive &&& (memory &&& sum0.bit 31 ||| jumpReg &&& sum0.bit 1)) (holds &&& ~~~answered)) none (some 0),
    .reg takesM (mux leave (dreqV &&& ~~~(alive &&& sum0.bit 31)) (~~~moves &&& (takesM ||| answered &&& asks))) none (some 0),
    .reg sentM (~~~leave &&& (sentM ||| mreqV &&& mreqR)) none (some 0),
    .reg gotM (~~~leave &&& (gotM ||| answered)) none (some 0),
    .reg done0 (mux leave (result alu0) (taken gotDev)) (leave ||| answered) none,
    load' done1 (result alu1), load' doneR0 runR0, load' doneR1 runR1,
    load' by0 (rep 4 (runLate0 &&& ~~~memory) &&& (value opB0).part 0 4), load' by1 (rep 4 runLate1 &&& (value opB1).part 0 4),
    load' turn0 (ctlOf 0 .left), load' turn1 (ctlOf 1 .left),
    load' fill0 (Alu2.fill (ctlOf 0) (value opA0)), load' fill1 (Alu2.fill (ctlOf 1) (value opA1)),
    load' isLoadM load, load' writeM store, load' sizeM (ctlOf 0 .f3), load' dataM dreqD, load' bytesM dreqS,
    load' goalM (mux jumpReg (sum0.part 2 30) (target.part 2 30)), load' pcM unitPc, load' guessM guessPc, load' guessedM guess ]

/-! ## The registers -/

def writing : List Line :=
  [ put0 ::= mux putIsLoad putLoad putD0,
    .ram true (putW0 &&& ~~~putSame) putR0 putA [(insn0.part 15 5, bankA opA0), (insn0.part 20 5, bankA opB0),
      (insn0.part 20 5, bankA opC0), (insn1.part 15 5, bankA opA1), (insn1.part 20 5, bankA opB1), (putR1, crossA)],
    .ram true putW1 putR1 putB [(insn0.part 15 5, bankB opA0), (insn0.part 20 5, bankB opB0),
      (insn0.part 20 5, bankB opC0), (insn1.part 15 5, bankB opA1), (insn1.part 20 5, bankB opB1), (putR0, crossB)],
    putA ::= put0 ^^^ crossB,
    putB ::= putD1 ^^^ crossA,
    .reg putW0 (moves &&& doneW0) none (some 0), .reg putW1 (moves &&& doneW1) none (some 0),
    .reg putSame (doneW0 &&& doneW1 &&& doneR0.eq doneR1) moves none,
    .reg putR0 doneR0 moves none, .reg putR1 doneR1 moves none,
    .reg putD0 (ended end0) moves none, .reg putD1 (ended end1) moves none,
    .reg putLoad (taken got) moves none, .reg putIsLoad loads moves none ]

/-! ## What the branches did, for the tables -/

def learned : List Line :=
  [ upUse ::= up &&& (upTaken ||| upHit),
    hist' ::= mux upUse (hist.part 0 5 ++ upTaken) hist,
    upAt ::= place upPc hist ]

def learn : List Line :=
  let last := moves &&& wasReg
  [ .reg up (leave &&& run0 &&& ~~~goal &&& counts ||| last) none (some 0),
    .reg upTaken (last ||| jumped) none none, .reg upHit (mux last (guessedM ||| bad) wasHit) none none,
    .reg upPc (mux last pcM unitPc) none none, .reg upTo (mux last goalM (target.part 2 30)) none none,
    .reg hist hist' none (some 0),
    .reg up2 upUse none (some 0), .reg up2At upAt none none, .reg up2Slot (upPc.bit 0) none none,
    .reg up2Taken upTaken none none, .reg up2Count (mux (upPc.bit 0) count1 count0 ^^^ 2) none none ]

/-! ## The netlist -/

/-- Each part of a cycle uses the wires of those before it. -/
def lines : List Line :=
  values ++ learned ++ finish ++ execute ++ Predict.tables ++ front ++ arrive ++ held ++ groups ++ writing ++ operands ++
    issue ++ toFinish ++ learn

def port (name : String) (d : Graphiti.RTLIL.Json.Direction) {w : Nat} (e : Exp w) : Port := ⟨name, d, (e.build none 0).1⟩

/-- The names of the wires of one memory. -/
def memPort (p : String) (v r : Exp 1) (a d : Exp 32) (s : Exp 4) (we rv rr : Exp 1) (rd : Exp 32) : List Port :=
  [port (p ++ "_req_valid") .output v, port (p ++ "_req_ready") .input r, port (p ++ "_req_addr") .output a,
    port (p ++ "_req_data") .output d, port (p ++ "_req_sel") .output s, port (p ++ "_req_we") .output we,
    port (p ++ "_resp_valid") .input rv, port (p ++ "_resp_ready") .output rr, port (p ++ "_resp_data") .input rd]

def rtl : YosysModule := netlist "rv32i_dual"
  ([port "ibus_req_valid" .output ireqV, port "ibus_req_ready" .input ireqR, port "ibus_req_addr" .output ireqA,
    port "ibus_resp_valid" .input irespV, port "ibus_resp_ready" .output irespR, port "ibus_resp_data" .input irespD] ++
    memPort "dbus" dreqV dreqR dreqA dreqD dreqS dreqW drespV drespR drespD ++
    memPort "mmio" mreqV mreqR mreqA mreqD mreqS mreqW mrespV mrespR mrespD) lines 10000

end Graphiti.AtomicActions.Rv32.Dual
