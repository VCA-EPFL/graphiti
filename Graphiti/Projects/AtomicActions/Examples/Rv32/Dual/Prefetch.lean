/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.AtomicActions.Examples.Rv32.Dual.QuickRuns

/-!
# The 200 MHz processor, with a large table that fills the small one ahead of time

`quick` guesses where jumps go with a table of 32 entries, which is too small for most programs.  `prefetch` keeps this table and how it is read, so the
loop of the fetch unit does not change.  A second table, of 512 entries in a block memory, says for each jump which jump comes two jumps later, and where that
one goes.  So when fetch finds a jump in the small table, the entry for the jump two later is copied into the small table before it is needed:

- `ask`: fetch finds a jump, or a jump was just learned; its address goes to the large table;
- two cycles later the entry is there (`far`), and it is compared with the address (`same`);
- in the next cycle it is written into the small table (`put`), unless a wrong guess was found in the meantime.

**The large table is not in this netlist.**  Its answer `far` is an input, and can be anything: a wrong entry gives a wrong guess, and the processor finds
these.  So `prefetch_correct` needs no assumption about this memory.  It also says nothing about how often the guesses are right.
-/

namespace Graphiti.AtomicActions.Rv32.Dual

open Lowering Module
open Graphiti.RTLIL Graphiti.RTLIL.Stream Graphiti.RTLIL.DownliftRV
open Graphiti.RTLIL.Json hiding Cell

namespace Prefetch

open Quick
open Exp (mux)

nets 19444: far 36
nets 19740: pcF 11, ask 11, tag1 2, tag2 2, last 11, prev 11
nets 19830: typ0 1, typ1 1, typ2 1, typ3 1, go0 1, go1 1, go2 1, ready 1, slotN 1, advP 1, upNew 1, learn 1, wrote0 1, wrote1 1, put 1, same 1
nets 18500: top 8, found 33, entry 36, row 4

/-- An executed jump is learned if it was not in the small table, or with a wrong target. -/
def learning : List Line :=
  [ learn ::= up &&& upTaken &&& (upNew ||| wasBad), .reg upNew (mux (moves &&& wasReg) (~~~guessedM) (~~~guess)) none none,
    -- the last two executed jumps, and the upper part of the last target
    .reg last (upPc.part 0 11) (up &&& upTaken) (some 0), .reg prev last (up &&& upTaken) (some 0), .reg top (upTo.part 22 8) (up &&& upTaken) (some 0) ]

/-- The jump after which the large table is asked.  `typ` says that it was learned, and not found by fetch: then a wrong guess does not stop it. -/
def asking : List Line :=
  [ .reg advP adv none (some 0), .reg typ0 learn none (some 0), .reg pcF (upPc.part 0 11) none none,
    slotN ::= ~~~askG0, ask ::= mux typ0 pcF (askL.part 0 10 ++ slotN), go0 ::= typ0 ||| (askG0 ||| askG1) &&& advP &&& ~~~goal,
    .reg go1 go0 none (some 0), .reg typ1 typ0 none (some 0), .reg tag1 (ask.part 9 2) none none,
    .reg go2 (go1 &&& (typ1 ||| ~~~goal)) none (some 0), .reg typ2 typ1 none (some 0), .reg tag2 tag1 none none ]

/-- The answer, and what is written into the small table. -/
def filling : List Line :=
  [ same ::= far.bit 35 &&& (far.part 33 2).eq tag2,
    .reg found (far.part 0 33) none none, .reg ready (go2 &&& (typ2 ||| ~~~goal) &&& same) none (some 0), .reg typ3 typ2 none none,
    put ::= ready &&& (typ3 ||| ~~~goal),
    wrote0 ::= learn &&& ~~~ready &&& ~~~upPc.bit 0 ||| put &&& ~~~found.bit 0, wrote1 ::= learn &&& ~~~ready &&& upPc.bit 0 ||| put &&& found.bit 0,
    row ::= mux ready (found.part 1 4) (upPc.part 1 4),
    entry ::= mux ready (~~~found.part 5 6) (~~~plain upPc) ++ mux ready (top ++ found.part 11 22) upTo,
    .ram true wrote0 row entry [(pc.part 1 4, tab0), (elsewhere.part 1 4, tabC0)],
    .ram true wrote1 (row ^^^ 5) entry [(pcB, tab1)],
    .ram true wrote1 row entry [(elsewhere.part 1 4, tabC1)] ]

/-- The other tables are those of `quick`: they say whether a branch jumps. -/
def tables : List Line := learning ++ asking ++ filling ++ (guesses.filter (·.key = 0)).drop 3

end Prefetch

def prefetch : YosysModule := { netlist "rv32i_dual_prefetch" [] (Quick.before ++ Prefetch.tables ++ Quick.behind) 20000 with ports := rtl.ports }

set_option maxRecDepth 100000 in
theorem prefetch_has : Quick.Has prefetch := .tables (by decide +kernel)

/-- **`prefetch` implements RV32I** with quick memories, whatever the large table answers. -/
theorem prefetch_correct (cut : Word → Word) :
    { circuit prefetch pins with init_state := fun env => prefetch.valid env ∧ Quick.Prompts (pins.view prefetch env) } ⊑_sync downliftRV (spec cut) :=
  Quick.quick_correct prefetch_has cut

end Graphiti.AtomicActions.Rv32.Dual

#print axioms Graphiti.AtomicActions.Rv32.Dual.prefetch_correct
