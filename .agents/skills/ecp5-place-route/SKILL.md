---
name: ecp5-place-route
description: Synthesis, placement and routing for a Lattice ECP5 (LFE5U-85F) that make a proved Graphiti netlist faster than nextpnr does, with a floorplan made by hand from the data flow, fan-out and geometry, and a chip that Lean checks at the end. Use when asked to place, route, floorplan or speed up the clock of a design on an ECP5, or to replace the chip of a proof.
---

# Place and route for an ECP5

You decide where the parts of a design go; small programs do the exact work (legal places, wires, delays). Nothing here has to be trusted: at the end Lean reads the text of the chip
and proves that it is the netlist (`Graphiti/Projects/AtomicActions/Ecp5/Placed.lean`). So try anything; the proof finds mistakes. It does not say how fast the chip is: that comes
from the delays of Project Trellis.

## Steps

1. **Synthesis.** `.agents/skills/lower-actions-to-rtlil/SKILL.md`, "Down to the parts of an ECP5". The clock is mostly decided there: look for the loops with the most gates before you
   place anything.
2. `run.sh prepare DIR MAPPED.json`: tables of the chip, and nextpnr's placement. Only its packing and its pads are used later.
3. **The floorplan** (below): `run.sh plan DIR NAME PLAN.py NAMES.json`. Read its picture and its slowest paths, correct the plan, repeat. One round takes a minute.
4. `run.sh improve DIR NAME BETTER 600 SEED`: exchanges neighbours. Try some seeds and heats (30 to 80) at the same time; keep those with a short longest path *and* few wires.
5. `run.sh route DIR BETTER 1.15`: also with 1.07, 1.1 and 1.2. The same placement gives clocks that differ by 5 %.
6. `run.sh finish DIR BETTER`, then the proof (below).

Also run steps 4 and 5 from nextpnr's own placement (`improve DIR first BETTER`) and keep the faster chip. For the processor that was 150.6 MHz, against 146.2 MHz from the
floorplan and 120 to 132 MHz from nextpnr alone. A floorplan without step 4 gave 118.4 MHz. What the plan gives for sure is understanding: which loop limits the clock, and what to
change in the netlist. With 330 ps for each wire this
processor would reach 191 MHz, but its slow wires take about 740 ps: shorten them, or change the netlist so that fewer distant parts talk to each other in one cycle.

## The floorplan

`scripts/floorplan.py` says what a plan is. `Graphiti/Projects/AtomicActions/Examples/Rv32/measure/plan.py` is one for a processor; `signals.py` there gives the nets their names again.

1. **List the loops** from register to register with only short wires (330 ps each). Those within 15 % of the slowest one decide the floorplan. Everything else goes around them.
2. **Count inputs, not tables.** A tile has 8 tables, but with more than 20 to 24 inputs the wires make detours. That gives the area of each block. If a block does not fit in its
   rectangle, its cells land far away and the plan is worse than none.
3. **Draw the blocks as a square** around what they share. A row of memories can be crossed for free, so use both sides of it.
4. **Look at which bits talk to each other**, not only at bit numbers:
   - a carry chain runs along a row, 8 bits for each tile. The first bits have to arrive early and the last ones leave late; those in the middle have time on both sides;
   - a shifter or a reversal connects the bits b and 31-b: fold the word;
   - a register file is written on all ports: one column for some bits, with all ports, not one block for each port.
5. **Seat the most critical cells first** (`first` in the plan), the long carry chains before all.
6. **Read the slowest paths by name.** A long wire has a reason: a cell in the wrong block (often a last gate that is in one slice with an uncritical register), or no room.

## Facts about the chip

| From a register to a table | ps |
|---|---|
| same tile | 210 |
| next tile | 400 |
| 6 tiles along the row / along the column | 640 / 840 |
| 12 tiles along the row / along the column | 960 / 1100 |

- A block memory needs 4.1 ns from the clock to its output: its data may go through two gates, close to it.
- Fan-out itself costs about 2 ps for each input. What costs time is that many ends need many of the good wires in one place: connections of nets with 11 to 24 inputs are 270 ps
  slower than the best possible one, those with 1 or 2 inputs are not slower. More room helps; copies of the driver do not have to.
- 8 tables that share their controls are one tile: put the registers of the controls in it too.
- Uncritical wires over long distances have to take the wires of 6 tiles. A chain of more than 63 switches is correct, but Lean does not follow it (`portsFit` fails).

## What nextpnr gets wrong

- **After it reads a design again, its clock is too low.** It counts the carry of each slice twice (56 ps for each slice; the database has it for the whole slice, and so does nextpnr in
  its first run). With a long carry chain that is 10 % of the clock. `audit.py` counts it once, and gives the clock of a first run within 0.7 MHz.
- **Wires that leave through `F5` have no delay in it.** `audit.py` shows both figures. Compare designs by the second one.
- **After it reads a design again, it forgets the constants on unconnected inputs of block memories.** The chip would be wrong. `ties.py` puts them back; the proof found this.

## The proof

For the processor: copy `NAME.config` and `NAME.wires` to `mapped/chip.config` and `mapped/chip.wires`. Lake does not see that they changed, so also change `Dual/Placed/Text.lean`: the
number of parts in `sizes` (300 tiles each; the build tells if it is wrong). Then divide `tiles 0 n` and `clocks 0 n` over the files `Part*.lean`, about 2 minutes for each,
give the numbers to `kernel_all` in `Dual/Placed.lean`, and build that. If a check is false, find out which wire it is about before you change a proof: so far it was always the chip.
