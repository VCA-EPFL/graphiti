---
name: fpga-layout-first
description: How to design a circuit for a high clock on any FPGA, from the layout up - a budget of tiles for each wire, the tightest loop placed by hand first, then a netlist that fits it, with the distances checked after each change. Use before writing or changing the pipeline or the netlist of a design that has to be fast on an FPGA, or when a design misses its clock and place and route does not help. For a Lattice ECP5, use it together with ecp5-place-route.
---

# From the layout up

Gates are fast and wires are not. In a processor on an ECP5, the paths that missed 200 MHz were 30 % gates and 70 % wires. A flat guess for each wire (500 ps) promised 210 MHz; the routed
chip had 164 MHz, because its slow wires took 960 ps. No placement repaired that. So decide **where things are** before you decide what the gates are.

## The order of work

1. **Measure the wire.** For your chip: the delay of a wire at 0, 2, 4, 8, 16 tiles in a *full* design, not on an empty chip. Mostly it is a constant and a price for each tile.
2. **Turn the clock into tiles.** (period - gates) / wires on the path = time for each wire = tiles. Write this table down: "4 wires: 5 tiles; 5 wires: 2 or 3 tiles".
3. **Count the area of each loop.** n tiles make a square of side sqrt(n), and its parts are about that far from each other. If the side is more than the budget, the loop does not fit, whatever
   the placer does. Then it needs less area, fewer wires, or a cycle more. This takes a minute with a pencil, and it is right.
4. **Place the tightest loop by hand first**, bit by bit: everything that reads or makes bit b in one small column, so that data goes a few tiles up and down, and only carries, shifts and
   selects go across. Everything else is a ring around it.
5. **Put registers on the borders of the layout**, not in the middle of a block of logic: between the ring and the loop, at a row of hard blocks, before each long way.
6. **Only now write the gates**, for this layout. After each change look at the slow paths with the *distances of the plan*, before the full place and route.
7. **Count the cycles that a border costs**, on real programs, before you build it. Compare cycles x period.

An example. The loop "result to operand" of a processor with two instructions per cycle needs 100 tiles: a square of 10, inside the budget. But the registers and the comparisons with results on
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

## What did not help

- **Less fan-out as a goal.** At the same distance, a wire with more than 63 readers was only 15 % slower than one with a single reader. Fan-out hurts because the readers need room.
- **More air between the cells.** Four densities gave 161 to 165 MHz.
- **A longer search.** After 15 seconds the placement was within 4 % of the one after 7 minutes. If the clock is too low then, change the design.
- **Trust in the estimate of the placer.** One plan was 4 % better before the routes, and 1 % after them. Compare routed chips.

## Traps

- Synthesis merges copies: two registers with the same input become one. Store one of them inverted.
- Synthesis builds a shared signal into your table if they have a part in common, and the path gets a level more. Group the expression in another way.
- When a register changes its meaning, look for *every* reader. One forgotten gate gave 6 wrong programs out of 32; the 8 programs written by hand were all right.
- Test after each change with random programs *and* random delays. A prototype has no proof.
