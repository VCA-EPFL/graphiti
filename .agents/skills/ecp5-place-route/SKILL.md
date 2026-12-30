---
name: ecp5-place-route
description: Fast designs for a Lattice ECP5 (LFE5U-85F), made for the chip from the start - levels of logic, slices, wires, fan-out and hard blocks - then mapped, placed by a hand-made floorplan and routed, with Lean checks that say what is wrong at each step. Use when asked for a high clock (Fmax), for bottlenecks, or to map, place, route or floorplan a design on an ECP5, or to replace the chip of a proof.
---

# Fast designs for an ECP5

You decide what a cycle does and where its parts go; small programs do the exact work (legal places, wires, delays), and Lean says whether the result is still right. Nothing here has to
be trusted for correctness. Lean does not say how fast the chip is: that comes from the delays of Project Trellis.

**First read `.agents/skills/fpga-layout-first/SKILL.md`**, the order of work for any FPGA (budgets down, measured units up, and back), and `references/ecp5-fabric.md`: what a slice can do, what it reaches, and what fits in one cycle.
The clock is decided there. Place and route then win 10 to 20 %.

## Find the bottleneck

0. **Before anything is placed**: `run.sh paths DIR NAMES.json MHZ 650` lists the slow paths of a mapped design in a second. Change, map, look: a minute for each round. Look at the number
   of wires, not only at the time. For 200 MHz: 4 wires of 5 tiles, or 5 wires of 2 or 3 tiles.
1. `run.sh loops DIR first NAMES.json MHZ`: the paths that are too slow even with 500 ps for each wire. **These need another netlist.** With 330 ps: the best that can be hoped for.
2. If this list is empty and the clock is still too low, it is the placement: `run.sh plan` shows the slowest paths by name.
3. For each group of paths, read "Design for a clock", point 3, and write down the choices. If one of them costs cycles, **count them on real programs first**: a small model of the pipeline
   over the instructions that were run is enough, such as
   `measure/cycles.py`. Compare it with a known design first.
4. After `finish`: `run.sh missed DIR NAME 5000 NAMES.json` says how much of the slow paths is gates, distance and detour, and which words they connect.
   `run.sh trace DIR NAME NAMES.json START END` prints the slowest route from one word to another gate by gate, with tiles and readers. Say in words what it does before you change it.
   `run.sh crit DIR NAME NAMES.json` shows the slowest paths with three times: as routed, with the best wires for these places (an estimate, up to about 100 ps too high), and the gates alone.
   Far from the best: detours, so step 7 below. The best is too slow: move the cells. Gates are most of it: change the logic.
   `run.sh crowd DIR NAME X0 X1 Y0 Y1` shows where the wiring is full. Above 80 % of the wires of 2 and 6 tiles, expect detours.
5. Compare by time (cycles / clock), not by clock.

An example, for the processor with two instructions per cycle at 150.6 MHz: for 200 MHz, 63 of 1476 pairs of registers are too slow. They are five loops:

| Loop | Too slow because | A cut | Cycles |
|---|---|---|---|
| block memory to loaded word | 4.3 ns without the output register | output register, align in the next cycle | + 8 % |
| result to operands | a gate for "is it the loaded word?" before the adder | goes away with the cut above | 0 |
| result to write enable of the memory | the address check after the adder | check one cycle later | about 0 |
| guess to "wrong" to stop | 8 levels | decide one cycle later | + 2 % |
| fetched words to pairing, guess to next guess | 6 or 7 levels | decode one cycle before | + 2 % |

Together about 13 % more cycles for a third more clock. **This is an estimate**: the cycles come from `cycles.py`, and none of it is built. To delay every result by a cycle would cost 39 %, and
win nothing.

## Steps

1. **Synthesis.** `.agents/skills/lower-actions-to-rtlil/SKILL.md`, "Down to the parts of an ECP5".
2. `run.sh prepare DIR MAPPED.json`: tables of the chip, and nextpnr's placement. Only its packing and its pads are used later.
   nextpnr feeds a register behind a wide multiplexer over the pin `M`, a wire of about 0.5 ns. `direct.py` puts it into the slice of the multiplexer, without a wire: about 500 registers of
   the processor. `run.sh check` accepts such a chip. It helps when these registers end the slowest paths: the proved processor did not get faster (149.8 MHz against 150.6), but the
   middle of a processor alone went from 200 to 223 MHz, together with the routes of `route.cc`.
3. **The floorplan** (below): `run.sh plan DIR NAME PLAN.py NAMES.json`. Read its picture and its slowest paths, correct the plan, repeat. One round takes a minute.
4. `run.sh improve DIR NAME BETTER 600 SEED`: exchanges neighbours. Try some seeds and heats (30 to 80) at the same time; keep those with a short longest path *and* few wires.
5. `run.sh route DIR BETTER 1.15`: also with 1.07, 1.1 and 1.2. The same placement gives clocks that differ by 5 %.
   `GOAL=4950 run.sh route ...` aims at a time in ps. Take one that can be reached: with 4950 a processor got 5,091 ps, with 4750 it got 5,281.
   Then `run.sh polish DIR BETTER BETTER 4900 60 SEED`: the slowest paths take better wires (5,058 to 5,011 ps in a minute). Try some seeds. After you moved a few cells, polish from
   the old routes instead of routing again: the rest of the chip keeps its times.
6. `run.sh finish DIR BETTER`, then `run.sh check`, then the proof (below).
7. If `crit` shows detours: `run.sh eco DIR BETTER BEST GOAL 45 12 6`, then `finish` again. `eco.cc` takes a cell of a slow path, moves it a few tiles, routes only its wires again, and keeps the
   change if the *routed* times get better. 12 rounds, each from the best of 6 runs (one core each). GOAL is a time in ps, a little below what you have.
   The processor with 16 + 16 KB went from 5,076 to 4,850 ps (197.0 to 206.2 MHz by `audit.py`) in about 26 such rounds, where more rounds of the router alone gave nothing. 549 of its 8,422 cells
   moved. The netlist stays the same, so tests and proofs of the netlist stay valid; only the places and wires are checked again.
   Stop when many different paths are equally slow (there, 344 ends within 200 ps of the slowest).

**A new part in a finished chip** (a multiplier, for example): draw it, `prepare`, give the old cells their old places, then `run.sh extend DIR NAME OLDDIR OLDNAME GOAL`, then `eco`. The old wires stay, and only
the 650 new nets and those that they disturb are routed. For the multiplier that gave 5,309 ps in two minutes, against 5,649 ps for the whole chip from nothing in five, and 5,834 ps for
better wires one path at a time. `eco` then brought it below 5,000. Two things to know:
- **Put a result register behind its last table**, in the same slot. A register that takes the result over its other input (`M`) costs a wire of about 550 ps, which was the whole margin here.
- If packing fails, the old packed files stay, and the times look fine but belong to the old netlist. Look for `Program finished normally` in `first.log`.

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

7. **For the tightest loop, give each cell its tile**, as `examples/core/plan.py` does in 30 lines: a row for each operand, a column for every 2 bits, the adders in the middle, both ends of the
   carry chain nearest to them. If the placer says "0.15 tiles from the plan, on average", the plan is real; with 2 tiles it is only a wish. Map this block alone first (`names.py` is next to it).

## Table by table

A whole processor went from 177 to 200.3 MHz by `audit.py`, and is now proved up to the official Sail model. Some logic changed, and each table and register got its exact slot in a
small drawing program per unit. The router chose only the wires.
Check each drawing against the netlist (same registers, same function) before you look at its clock.

- **List what a gate reads and what reads it, with places and times, before you place it.** A gate off the straight line between them costs its whole detour. If something is read in two
  distant places, make a copy.
- **Move a register to where the slowest path in and the slowest path out are equal.** When all registers of a loop are equal, stop: only a change of the logic helps.
- **The pins differ.** D is the fastest, then C, then B and A; the late signal goes there. The router exchanges the pins of a table by itself, but not those of small memories and carry
  cells: there you choose. If two neighbours both want pin D, use the other half of the tile: the same wires reach C and D there. `best.bin` says so in advance.
- **A table and the multiplexer in the same place leave over the same wire** (F0 to F7), so only one of them can be read elsewhere. The router never gets such a tile free of conflicts.
- **Rows 10, 22, 34, ... have no slices.** Move or mirror a drawing by 12 rows, or its rows change their distances.
- **Fix the pads** and take their connections from a small routed design with the same pads: `PADS=/path/routed.json` for each step of `run.sh`. nextpnr went in circles for ever on the whole chip.
  It has to be the routed design for exactly these pads. With another one nextpnr routes wires again without a word, and the clock is wrong (5.5 instead of 5.0 ns).
- **More memory without multiplexers**: narrower and deeper block memories, each with a few bits of all words. For 16 + 16 KB: 8 blocks of 2048 x 9 for the program, 8 of 4096 x 4 for the data. Which
  bits share a block is free, so choose it for short wires. See "Block memories" in `references/ecp5-fabric.md`.
- Say what a program did. A plan that a program finishes is not placement by hand.

## Routes

- Uncritical wires over long distances have to take the wires of 6 tiles. A chain of more than 63 switches is correct, but Lean does not follow it (`portsFit` fails).

## What nextpnr gets wrong

- **After it reads a design again, its clock is too low.** It counts the carry of each slice twice (56 ps for each slice, at grade 8; the database has it for the whole slice, and so does nextpnr in
  its first run). The cause is in `ecp5/arch.cc`: `constr_z` says which half of the slice a cell is (the second one passes the carry on in 0 ps). Packing sets it, the JSON file does not keep it, so every cell counts as a first half. With a long carry chain that is 10 % of the clock. `audit.py` counts it once, and gives the clock of a first run within 0.7 MHz.
- **Wires that leave through `F5` have no delay in it.** `audit.py` shows both figures. Compare designs by the second one.
- **It gives no delay to wires that start at `JF5`,** an output of a block memory or a pad: `trellis_import.py` looks for `F5` anywhere in the name. That is up to 0.45 ns. `audit.py` counts it.
- **After it reads a design again, it forgets the constants on unconnected inputs of block memories.** The chip would be wrong. `ties.py` puts them back; the proof found this.

## The proof in the loop

Do not keep the proof for the end. After each step, run the cheapest check that can fail, read what it says, and go back to the step that it names.

| After | Check | Time | What a failure says |
|---|---|---|---|
| a new idea for the registers | a prototype, with the random programs and random delays of `measure/test.sh` | 2 min | the first program with a wrong result. It has no proof: errors get through |
| the same | programs with each case that the specification defines, also those that compilers never make. A half word at an odd address was wrong in a routed chip: 1,517 programs had none, and the proof found it | 1 min | a case that the design forgot |
| new registers | the invariant in Lean, **before** the gates are optimized | | the case that does not hold: often a real error, such as an answer that nobody asked for |
| new equations, same registers | the new ones imply the old ones (`Fast.implies_old`) | 1 min | the wire whose equation differs |
| mapping | `find.py` | 1 min | `not equal: N`, with the nodes. Nothing to place before this is 0 |
| `finish` | `run.sh check DIR NAME .../measure/check.lean .../mapped/fast.cells NAMES.json` | 40 s | part, pin, tile, the wire that should be there and the one that is |
| `check` says "right" | the kernel, below | 5 min | nothing should fail here; it does not say where |

What `check` says, and where to go:

- *no block memory has the output*, or *a pin that has to be constant is not*: the constants of the block memories are lost. `ties.py`.
- *its route ends at ..., which drives nothing here*: a switch is missing or wrong. `route.cc`, or `inject.py` lost it.
- *the inputs are right, but its table is ...*: inputs were exchanged without the table. `inject.py`; for a carry chain or a small memory they must never be exchanged.
- *the input ... is not in the netlist*, for two parts at once: two cells have changed places. `apply.py`, or the proposal of `wires.py`.
- *over more than 63 switches*: right, but Lean does not follow it. Route again with another growth.
- *does not have the clock*: a clock switch. *Lean does not know one of its settings*: a new kind of tile or mode; it has to be added to the model (`Graphiti/Projects/Ecp5`), which is a
  decision for the user.

If a check fails for a design that works in simulation, believe the check. So far it was right each time.

**What no check finds: a part that only guesses.** A wrong value in a jump table costs time and never changes a result. In one chip the enable of the output register (`OCEA`) of the large table was
tied to 0: the table did nothing, and all tests passed. The proof would have passed too, because it allows any value there. So count the cycles of a real program on the *gates* and compare
them with the design before it was drawn (Dhrystone, 500 runs: 238,735 in both). Do it after every change of such a part, before the chip is placed.
It happened again with the multiplier: one new table had its choice the wrong way round, all 184 programs were right, and Dhrystone took 286,845 cycles instead of 250,506. To find such a fault, write
all registers that both versions have to a file in each cycle, and look for the first difference. It was there in cycle 4.

## The proof

For the processor: copy `NAME.config` and `NAME.wires` to `mapped/chip.config` and `mapped/chip.wires`. Lake does not see that they changed, so also change `Dual/Placed/Text.lean`: the
number of parts in `sizes` (300 tiles each; the build tells if it is wrong). Then divide `tiles 0 n` and `clocks 0 n` over the files `Part*.lean`, about 2 minutes for each,
give the numbers to `kernel_all` in `Dual/Placed.lean`, and build that. If a check is false, `run.sh check` says which wire it is about.

### A second chip next to a proved one

The chip with prefetched jumps (`Dual/Prefetch*.lean`) was proved next to `quick` in this way. The old chip stays, and its proofs are built again at the end.

1. **State the proofs about a cycle for any netlist that has the unchanged part** (`Quick.Has`). Then they hold for both, and what the new table answers is an input with any value.
2. **Share the general lemmas, copy only what computes.** Shared, in the `Quick*` files: `looseOf`, `copyOf`, `layersAt`, `mem_layers`, `pads_refine`.
   Also `Columns.lean`, for memories of any size, one bit of the words at a time.
   New for each chip: `PrefetchNet`, `Loose`, `Alone`, `Shape`, `Chip`, `OnChip`, `Mapped/`, `Placed/`, `Live/`, `Routed`, and `sail/proof/SailTop/PrefetchChip.lean`.
3. **The certificate** (`mapped/prefetch.proof`): `cells.py` writes the drawn parts, `question.lean` the question, `hints.py` what `find.py` cannot see alone: which register is which, which one is a
   copy, and what holds in each cycle. For this chip they are in `~/.cache/graphiti-ecp5-prototype/q/prove16`, not in the repository; the general `cells.py`, `question.lean` and `find.py` are in
   `Graphiti/Projects/AtomicActions/Ecp5`. Then compare the routed chip with the netlist (`place.lean` there, like `run.sh check`) before you build anything in Lean.
4. **Build the heavy files 2 or 3 at a time.** Each `Mapped/Part*.lean` takes about a minute and up to 17 GB.
5. A form of block memory that the model does not know gives any value. For a table that only guesses that is enough. For anything else the model has to be extended first.
