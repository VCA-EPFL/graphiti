---
name: fpga-layout-first
description: How to design a circuit for a high clock on any FPGA by hand - top down from the clock to a budget of tiles for each unit and wire, bottom up from each unit built and routed alone, and back again whenever a measurement contradicts the plan. Use before writing or changing the pipeline or the netlist of a design that has to be fast on an FPGA, or when a design misses its clock and place and route does not help. For a Lattice ECP5, use it together with ecp5-place-route.
---

# Down, up, and back

Gates are fast and wires are not. In a processor on an ECP5, the paths that missed 200 MHz were 30 % gates and 70 % wires. A flat guess for each wire (500 ps) promised 210 MHz; the routed
chip had 164 MHz, because its slow wires took 960 ps. No placement repaired that. So decide **where things are** before you decide what the gates are.

One direction is not enough:

- **Only top down**, the plan is a wish: it does not know that a memory needs 4.1 ns, or that a loop has a gate too many.
- **Only bottom up**, the units are fast and the design is not. A core with 235 MHz and a register file with 243 MHz gave 186 MHz together: in both tests the other side was a register, so each used
  almost the whole cycle.

So go down with budgets, up with measurements, and **take each surprise back to the level that can repair it**. Expect several rounds; a round for one unit takes minutes.

## Down: from the clock to the units

1. **Measure the wire.** For your chip: the delay of a wire at 0, 2, 4, 8, 16 tiles in a *full* design, not on an empty chip. Mostly it is a constant and a price for each tile.
2. **Turn the clock into tiles.** (period - gates) / wires on the path = time for each wire = tiles. Write this table down: "4 wires: 5 tiles; 5 wires: 2 or 3 tiles".
3. **Find the loops, and what each one does in the architecture** ("the next address needs the last one"). They decide the clock; everything else can get a register.
4. **Count the area of each loop.** n tiles make a square of side sqrt(n), and its parts are about that far from each other. If the side is more than the budget, the loop does not fit, whatever
   the placer does. Then it needs less area, fewer wires, or a cycle more. This takes a minute with a pencil, and it is right.
5. **Cut the design into units, and draw them as neighbours**: who feeds whom sits beside whom. Hard blocks first, they cannot move: the instruction memory beside fetch, the data memory beside the
   operands, the register file beside operand read and write-back.
6. **Write a contract for each border**: which signals cross, at what time in the cycle they leave, how many tiles they may go. Best is a register on the border. **Control counts most**: "ready",
   "stop", "this pair moves on" are few wires, they are forgotten, and they read and drive everything.
7. **Count the cycles that a border costs**, on real programs, before you build it. Compare cycles x period.

## Up: each unit alone

Take the unit out of the design **with its hard block and with the logic at its border**. **Do not replace the neighbours by registers**: then each input is there at the start of the cycle, each
unit uses the whole cycle, and two such units do not fit together. Give each input the time and the place of its contract (a register, then as many gates and tiles as the neighbour needs), and
each output the time that the neighbour still needs. Say what is inside when you give a number for a unit. Then, for one unit at a time:

1. **What does the logic alone allow?** The slowest path with one fixed time for each wire (450 ps). If that misses the clock, do not place anything.
2. **Trace the slowest path gate by gate, and say in words what it does.** "It hashes the address to compare a tag" shows the repair; "7 gates" does not.
3. **Repair that path in the netlist**, test it, look again. Work this out until many *different* paths are equally slow.
4. **Place it by hand**: the tightest loop first, bit by bit, everything that reads or makes bit b in one small column, so that data goes a few tiles up and down, and only carries, shifts and
   selects go across. The rest is a ring around it. Then let a search improve it, also from an automatic start, and keep the better one.
5. **Route it and take that number.** It needs a margin of 10 to 20 % over the goal, because the connections come on top.

## Back: what a measurement sends where

| You see | Go back to |
|---|---|
| too slow with 450 ps for each wire | the netlist of the unit: a level less, a late signal on the last gate |
| the logic allows it, the routed unit does not reach it, one path is worst | that path: its cells, its readers, its place |
| the same, but many unrelated paths are equally slow | the architecture. The unit is at its limit; more placing gives 1 to 3 % |
| the routed wires are much slower than the best ones for the same places | full wiring: move single cells of the slow paths a few tiles and route only their wires again. That gave 4.7 % after the router alone had stopped |
| several starts of the search end at the same number | a path, not the placement |
| the search moves cells far from your plan | the plan: it forgot what these cells are connected to |
| the units are fast, together they are not | the contracts: add up, for each signal that crosses, the time before the border and the time after it. More than a cycle: move the border |
| a hard block is faster in another mode, the design is slower | the contract of that block: its output may leave later, and from a fixed place |
| the repair costs cycles | the top: cycles x period, on real programs |
| the router never finishes, always with the same few conflicts | two things in one place, or a tile that asks for more wires than it has. Print these wires; do not try other seeds |

**Connect two units as soon as both have their margin**, not all of them at the end, and measure the pair with everything that crosses. What it teaches goes into the contract, and
into the next version of the unit. Then the next neighbour.

One round, for the fetch unit of a processor (one run each, all with the same number of cycles):

| | MHz |
|---|---|
| in the design: 5.7 ns, a gate behind the instruction memory. *Up:* the output register of the memory was free | 201 alone |
| *Trace:* a hash before a comparison. Plain address bits do the same | 208 |
| *Netlist:* tables with full words, late selects last, both cases looked up and chosen later | 213 |
| *Place:* by hand, 90 groups of cells | 220 |
| *Netlist and search again:* no gain; many paths at 4.4 to 4.6 ns. **Stop here**, or change the architecture | 218 |

The logic gave 12 MHz, the placement 7. For the data memory of the same design the same change of mode was right alone (202 to 623 MHz) and wrong together (187 to 177 MHz), because its
word went on through the longest path of the design. So a unit is only finished when its neighbour is happy with it.

## An area, counted

The loop "result to operand" of a processor with two instructions per cycle needs 100 tiles: a square of 10, inside the budget. But the registers and the comparisons with results on
their way need 435 tiles around it, and their paths went into the middle in the same cycle. A register between the ring and the square costs 2.4 % more cycles in a model. To let results reach
the other half a cycle later costs 4.5 %, and does not remove the ring.

## Fewer wires on a path

In the order of what it gave:

- **Decide a cycle earlier.** Selects of a multiplexer from registers, not from logic: the alignment of a loaded word went from 8 levels to 2.
- **A late signal goes through the last gate only**: `late ? X : Y`, with X and Y ready. Look for the late signal first; it can come from the other end of the chip (a "ready").
- **Turn a verdict into a register.** If a rare case holds a stage for one cycle, "wrong" is a register, and all the control loops that read it lose levels.
- **A careful condition instead of the exact one.** To wait once too often costs almost no cycles, and saves a level.
- **Take what you may throw away.** A register that waits for a result can load in each cycle; what comes too early is replaced. So its select does not need "is it here now?".
- **Use the free inputs** of carry cells and multiplexers: the inversion of a subtraction, one more source.
- **Copies of registers for each region**, when the readers are far from each other for a good reason. Not because of the number of readers: see below.
- **State that only guesses may be wrong.** Branch predictors can be split, late and approximate.
- **Look up both cases and choose last**, if the choice is late and the tables are small.
- **Keep both results and choose in the next cycle**, if that cycle has room: it moves a select of 30 bits out of the slow path, for 30 registers.
- **Fill the small memories.** Memories of which one bit is used spread a loop over many tiles. Store words; a write reads the old word at its own place and changes one bit.

## What did not help

- **Less fan-out as a goal.** At the same distance, a wire with more than 63 readers was only 15 % slower than one with a single reader. Fan-out hurts because the readers need room.
- **More air between the cells.** Four densities gave 161 to 165 MHz.
- **A longer search.** After 15 seconds the placement was within 4 % of the one after 7 minutes. If the clock is too low then, change the design.
- **Trust in the estimate of the placer.** One plan was 4 % better before the routes, and 1 % after them. Compare routed chips.

## Traps

- Synthesis merges copies: two registers with the same input become one. Store one of them inverted, or make the copy after mapping.
- A search on a busy computer gives a worse placement in the same time. Do not compare its results with those of a quiet one.
- An assumption that makes a signal earlier ("the memory is always ready") passes all tests with a perfect memory. One such design stood still for ever when the memory said no.
- Synthesis builds a shared signal into your table if they have a part in common, and the path gets a level more. Group the expression in another way.
- When a register changes its meaning, look for *every* reader. One forgotten gate gave 6 wrong programs out of 32; the 8 programs written by hand were all right.
- Test after each change with random programs *and* random delays. A prototype has no proof.
