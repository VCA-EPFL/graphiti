# The ECP5 as a designer has to see it

Speed grade 8. The delays come from Project Trellis. "Measured" means `scripts/limits.py`: one small circuit alone on the chip, placed and routed by nextpnr, best of 3 seeds. A real
design is slower. Run it again for a structure that is not here: add a circuit to the script, it takes half a minute.

## The ceiling

| Part | Highest clock (Lattice data sheet FPGA-DS-02012 1.9, table 3.20) |
|---|---|
| slices: tables, registers, small memories | 441 MHz |
| block memory **with** its output register | 272 MHz; 214 MHz if a write reads the old word (`READBEFOREWRITE`) |
| multiplier, all registers | 225 MHz |

The slowest hard block that you use is the ceiling. Everything else has to be faster than it with some room. 700 to 950 MHz as in the papers of Langhammer needs an Agilex, whose blocks reach that.

## What fits in one cycle (measured)

| Between two registers | MHz | | Between two registers | MHz |
|---|---|---|---|---|
| 1 table | over 441 | | 8-bit adder | over 441 |
| 2 tables | 383 | | 16-bit adder | 420 |
| 3 tables | 278 | | 32-bit adder | 366 |
| 4 tables | 217 | | 64-bit adder | 270 |
| 5 tables | 175 | | 32 bits equal? | 332 |
| 6 tables | 149 | | choice of 2 / 4 / 8 / 16 words | over 441 / 441 / 340 / 265 |
| block memory, nothing after it | 199 | | 32-bit shifter in 1 / 2 / 3 cycles | 240 / 362 / 427 |
| block memory, 2 tables | 163 | | small memory of 16 / 32 words | over 441 / 380 |
| the same, output register | over 441 (cap 272) | | the same, output register, 2 tables | 384 (cap 272) |

| Loop: a sum that is an operand again in the next cycle | MHz |
|---|---|
| 16 bits, 2 operands | 320 |
| 32 bits, 1 / 2 operands | 288 / 279 |
| two 32-bit sums, 4 operands (two instructions per cycle) | 242 |
| the same with a register after the sum | 354 |
| two units with logic, 5 operands of 8 choices, all selects and other inputs from registers | 191 |

The last one again, step by step (`examples/core`; one run each, clock by `audit.py`):

| | MHz | Tables |
|---|---|---|
| Yosys and nextpnr | 191 | 1550 |
| gates chosen by hand, nextpnr | 200 | 869 |
| and `direct.py`, `route.cc` | 223 | |
| **placed by hand**, a tile for every 2 bits, no search at all | 228 | |
| from there, 30 seconds of `improve` | 235 | |
| `improve` from nextpnr's placement instead | 234 | |

So the loop of such a processor fits into 200 MHz with room. For a block this small a search finds as good a placement as the hand; the hand gives a compact shape that stays when the rest of the
chip is around it. **That it stays is not measured yet.**

## Inside a tile

- 4 slices; each has 2 tables of 4 inputs and 2 registers. A table with its register behind it is free (no wire). Use this: put a register behind each table that ends a stage.
- A register behind a multiplexer needs no wire either: `OFX` leaves through the wire `F` of its place, and that is `DI` of the register there. nextpnr does not use this.
- 8 tables make one of 7 inputs, with two levels of `L6MUX21`; both halves need all their multiplexers.
- The input `C` of a carry cell is free in an adder: it takes the inversion for a subtraction.
- 2 tables and a multiplexer make 5 inputs, 4 tables 6 inputs: a choice of 4 words is 2 tables for each bit, one level. The select goes to the pin `M`.
- A carry chain has 2 bits for each slice, 8 for each tile, 28 ps for each bit, and goes to the next tile in the row. Its first bit costs 355 ps, and the way out 330.
- 4 enables, 2 clocks and 2 resets for the whole tile. Registers with many different enables do not fit together.
- Small memory: 16 words of 4 bits use 3 slices, one of them for the write.
- **One switch only** (about 170 ps): the output of a table reaches one input of each other table of its tile: `F0`, `F2` go to `D`; `F1`, `F3` to `B`; `F4`, `F6` to `C`; `F5`, `F7` to `A`.
  A register reaches only its own table: `Q0` to `D0`, `Q1` to `B1`, `Q2` to `D2`, `Q3` to `B3`, `Q4` to `C4`, `Q5` to `A5`, `Q6` to `C6`, `Q7` to `A7`.
  So a register that keeps or counts its own value costs almost no wire, and one level of tables that feeds the next one belongs in the same tile, on different letters.
- From other tiles, `A` only takes the wires 1, 3, 5, 7 of a bundle, `B` the same, `C` and `D` only 0, 2, 4, 6; for tables 0 to 3 each letter takes only two of them. The router may
  exchange the inputs of a table, but not those of a carry chain or a small memory: these need air around them.

## Between tiles

From a register to a table, in ps: best / middle over all pins.

| | along the row | along the column |
|---|---|---|
| same tile | 207 / 357 | |
| 1 tile | 394 / 467 | 399 / 412 |
| 2 tiles | 400 / 561 | 410 / 574 |
| 1 in both directions | 538 / 592 | |
| 3 or 4 tiles | 595 / 620 | |
| 6 tiles | 636 / 658 | 670 / 847 |
| 9 tiles | 633 / 748 | |
| 12 tiles | 855 / 874 | 925 / 1098 |

**In a full design they are slower** (the processor, 8500 cells, routed; middle over all wires):

| Tiles | 0 to 3 | 4 to 7 | 8 to 11 | 12 to 15 | 16 to 19 | 20 to 23 |
|---|---|---|---|---|---|---|
| 1 reader | 455 | 839 | 908 | 1154 | | |
| 32 to 63 readers | 724 | 958 | 1088 | 1272 | 1624 | 2097 |
| more | 750 | 970 | 1063 | 1322 | 1636 | 1866 |

There are wires of 1, 2 and 6 tiles, and no diagonal ones. So 6 tiles along a row cost little more than 3: data goes along rows. Every 12 rows there is a row of block memories or multipliers.

**Full wiring costs more than distance.** In the processor at 197 MHz, up to 89 % of the wires of 2 and 6 tiles were used in the middle of the datapath, and the slowest
paths were detours there.

## Fan-out

There is no step at which a wire becomes slow by itself: each input adds about 2 ps. The steps come from the geometry, because the ends need room:

| Inputs | Lowest period (measured, 1 table) | Why |
|---|---|---|
| to 16 | 1.4 ns | they fit in the tiles around the driver |
| 32 | 1.55 ns | |
| 64 | 1.75 ns | the wires of 2 tiles are not enough |
| 128 to 256 | 1.95 ns | wires of 6 tiles, then branches |

- In a crowded design it starts earlier: nets with 11 to 24 inputs were 270 ps slower than the best way, because many ends want the same good wires.
- 32 bits with one select are 32 inputs: 4 tiles. That is fine if these 4 tiles are in one row. It is not if the bits are elsewhere for another reason. Then copy the register: one copy
  for each group of bits **that sit together**, not one for each byte.
- Early signals (a decoded instruction): send them through one or two registers on their way, as a tree.

## Block memories (measured, routed)

| | Word leaves after the clock | Alone, to or from a register |
|---|---|---|
| without the output register | 4.10 to 4.26 ns | 192 to 202 MHz: one wire, no gate, the register at most 3 tiles away |
| with it | 0.72 to 0.74 ns (a register of a slice: 0.40) | 439 to 623 MHz, before the ceiling above |

- On the 85F they stand only in the rows 22, 46, 70 and 82; the multipliers are in 10, 34 and 58. None of these rows has slices, so **11 rows of logic between two of them** is the height of a
  block of a floorplan. Two rows of memories are 24 rows apart: a word that must arrive in one cycle needs all its memories in one row.
- **Sizes**: 512 x 36, 1024 x 18, 2048 x 9, 4096 x 4. The narrow ones make a larger memory without a multiplexer behind it.
- **The narrow ones have no enable for each byte.** Put only bits of one byte into a block, and use its write enable. One more condition that comes late,
  such as "the address is not a device" (bit 31), goes to a pin that selects the memory (`CS`), without a gate.
- **`CSDECODE` and `WID` are reversed in the text of the chip**: the lowest digit first. All zeros and all ones hide a mistake here.
- `OCE` is the enable of the output register. The guide (FPGA-TN-02204) calls it the "clock enable for the output clock", but does not say that it works while `CE` is 0. **Not tested on a chip.**
  A design that takes a word without a new request depends on it: simulate both readings.
- A port without a clock keeps `OCE` at 0; otherwise nextpnr writes a timing check for the wrong edge.
- A bypass that Yosys puts behind a memory, for a word that is read and written at once, is a gate on the slowest wire of the chip. `(* no_rw_check *)` removes it if this never happens.
- Two memories at one place are not refused by `floorplan.py`. The router then ends with the same few conflicts for ever.

## Multipliers (`MULT18X18D`)

- Grade 8, only the middle register used (`REG_PIPELINE_CLK CLK0`, the others `NONE`): operands must be there 1,985 ps before the edge, the enable 210 ps, and the product comes 1,113 ps after it.
  So half a cycle is left before the block and most of one after it: enough for a 32 x 32 product from four blocks at 200 MHz, with the sums in the second cycle.
- **nextpnr has no times for this form.** It counts the block as if it had no register (3,066 ps from operand to product). `netlist.py` takes the times from the database, so trust `crit` and `slow`, not nextpnr's report.
- Each pin has one fixed way to the ordinary wires. They are in `scripts/multiplier_pins.json`, read off a small design that nextpnr routed.
- For signed and unsigned operands in one block, put the operand at the top pins and switch `SIGNEDA` and `SIGNEDB`. The top bit of the product is a sign bit only if an operand is signed.

## Carry chains

- nextpnr adds a cell in front of a chain whose carry comes from a register, and one behind it if the last carry is read. Leave two places free there, or the drawing collides with them.
- Write a last carry that nobody reads as `"COUT": ["x"]`. With `"COUT": []` nextpnr crashes while it packs, without a message.

# Design for a clock

Read this before the netlist exists. After it exists, place and route can win 10 to 20 %, and never a level of logic.

1. **Take the ceiling** from the hard blocks. Then the number of levels follows from the table: over 270 MHz at most 2 or 3, over 200 at most 4. One adder of 32 bits counts as 2.
2. **Draw the loops.** Everything outside a loop can have as many registers as you like. A loop cannot: a register in it costs a cycle each time around. So the loops decide the clock.
   In a processor: result to operand, guess to next guess, "wrong guess" to stop, pairing or stalling to the queue, load to use.
3. **For each loop that is too long**, in this order:
   - move work out of it: decode, compare and select one cycle before; compute both cases and select last;
   - keep it in one tile: loops of one bit can be deep, loops of 32 bits not;
   - accept the cycle, after you counted what it costs on real programs;
   - remove it: many threads in turn, so that nobody waits for the last result. This is how the soft processors of Langhammer reach the limit of their blocks: no forwarding at all.
4. **At most one long way in each stage.** Two levels one after the other that both go far (the shifts by 8 and by 16) fail in a full design, even if they pass alone. Put the register between them.
5. **Cut the stages where the geometry cuts**: at a row of memories, between the program side and the data side. A stage that only carries data is a good stage.
6. **Fit the design to the ratio of the chip**: how many tiles are between two rows of memories, and does each lane fit there?
7. Above 185 MHz use the output register of a block memory. If a register stands behind the memory already, move it inside: no cycle is lost. But see "Block memories": its word then
   leaves later and from a fixed place, so what follows needs a short path. Measure it together with what follows.
8. Check with `paths.py` at 650 ps for each wire before you place anything. A path that is too slow there stays too slow; 500 ps was too optimistic.

Sources: M. Langhammer, G. Baeckler, K. Bozman, *A 950 MHz SIMT Soft Processor*, arXiv 2504.07538 (2025); M. Langhammer, G. Constantinides, *A Statically and Dynamically Scalable Soft
GPGPU*, arXiv 2401.04261, and *eGPU: A 750 MHz Class Soft GPGPU for FPGA*, arXiv 2307.08378. Points 3 to 6 are theirs, in other words.
