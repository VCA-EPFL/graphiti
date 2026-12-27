# Testing and measuring the RV32I processors

Nothing here is part of a proof.  These files run a processor on programs, and measure its clock on an ECP5.

- `dual.v`: a processor that runs up to two instructions per cycle, written by hand.  **It is not proved, and it has errors**
  (see below).  It was the reference for the proved version, `../Dual/`.
- `map.sh DESIGN`: maps a proved netlist to an ECP5.  `DESIGN` is `pipeline` (one instruction per cycle), `dual` (two) or `fast` (two, with a faster clock).
  It writes `netlist.json` (the proved netlist itself; `../Files.lean` proves what this text means), `hints.json` (names and hints for the mapper),
  `DESIGN.cells` (the parts of the ECP5) and `DESIGN.proof` (what the kernel needs to compare them with the proved netlist; not for `dual`).  The files in `../mapped/` come from here.
  `mapped.lean` writes the parts again as `gates.json`, and `join.py` puts them into `soc.v`, with block RAMs as memories: `place.json`.
- `test.sh CORE`: the cycles of 8 programs, then 32 random programs, then all of them with memories that refuse and answer
  late at random.  Every result is checked against an instruction simulator (`programs.py`).  `CORE` is a Verilog file with a module `top`,
  `netlist.json` or `gates.json`.
- `place.sh CORE`: the clock for 24 placements.  `CORE` is a Verilog file or `place.json`.

- `chip.sh`: the whole chip, `../Dual/OnFpga.lean`, with its memories inside: 40 programs through its pins, again with devices that are ready at random, and its clock.
  `chip.lean` writes the parts, with a program in the memories, `chip.cc` is what is around the chip, and `dp16kd.v` a model of the block memory.
- `check.lean`: is a routed chip the netlist?  The checks of `../Dual/Placed.lean`, but compiled: 40 seconds, and each fault with its part, pin and wire.
- `cycles.py`: a rough model of the pipeline, to count what a change would cost before it is built.
- `plan.py`: a floorplan of that chip, made by hand, and `signals.py`, which gives its wires their names again.  Both are for the skill `.agents/skills/ecp5-place-route`.

The scripts need Yosys and nextpnr-ecp5 (`pip install yowasp-yosys yowasp-nextpnr-ecp5`), `g++` and Python.  `programs/*.bin` are the `.c`
files compiled with `riscv32-unknown-elf-gcc -march=rv32i -mabi=ilp32 -O2 -ffreestanding -nostdlib -fno-builtin -T link.ld start.S`, and
`objcopy -O binary`.

Always run the random programs too: compiled code uses few of the instructions, so a processor with an error can pass all 8.

The parts, compared with the proved netlist by the kernel (`../Pipeline/Mapped.lean`, `../Dual/Mapped.lean`):

| | cycles (geometric mean) | clock (median of 24) | time | LUT4 |
|---|---|---|---|---|
| `pipeline` | 33 496 | 126.9 MHz | 264 µs | 3149 |
| `fast` | 23 714 | 124.4 MHz | 191 µs | 6336 |

Before, the mapper saw the core together with its memories.  The result was faster, but only the netlist before the mapper was proved:

| | cycles (geometric mean) | clock (median of 24) | time | LUT4 |
|---|---|---|---|---|
| `pipeline` | 33 496 | 136.6 MHz | 245 µs | 3357 |
| `dual` | 23 714 | 123.9 MHz | 191 µs | 6380 |
| `fast` | 23 714 | 132.5 MHz | 179 µs | 6291 |

So the clock is 6 to 7 % slower.  Now the mapper sees the core alone, and does not know how long the memories take: in most
placements of `fast` that were looked at, the slowest path ends at the address of the data memory.  The LUT4 include those of `soc.v`.

The whole chip, with its memories inside (`fast`, always the same parts; only the places and the wires differ):

| | clock | time |
|---|---|---|
| nextpnr, 8 placements | 120 to 132 MHz | 180 to 197 µs |
| the floorplan alone, no exchanges (an earlier plan) | 118.4 MHz | 200 µs |
| the floorplan `plan.py`, exchanges, own router | 146.2 MHz | 162 µs |
| nextpnr's placement, exchanges, own router: `../mapped/chip.config` | **150.6 MHz** | **158 µs** |

The last two are the best of many runs, not medians: one chip is enough.  One placement gives clocks that differ by up to 5 % with other settings of the router, so the
difference between the last two rows says little.  The clock counts the delay of wires that leave a slice through `F5`, which nextpnr leaves out.  It comes from the
delays of Project Trellis, not from a chip on a table.  The wires set it: the slowest path
has 2.2 ns of gates and 4.4 ns in 6 wires, about 740 ps each.  If each wire took 330 ps (about the way to the next tile), the clock would be 191 MHz, and then the load from the block memory would be the limit.

The steps before and after the mapper of Yosys (`slices.py`, `legal.py`, `boxes.v`) need no trust, like Yosys itself: the kernel compares their result.
They put choices of 4 and 8 words into slices, make one table of each bit that `export.lean` lists, tell the mapper how long these take, give each
multiplexer of a slice its own tables, and copy a gate or a register that has many more than 48 readers.  `soc.v` and `join.py` are **not proved**.
All tests pass on the `gates.json` of `pipeline` and `fast`, in the same cycles as before the mapper.  On a busy machine a program can reach the time
limit of `test.sh`, which then reports it as "without a result".

The programs, the random programs and the random delays all pass on `dual.v`.  The proof of `../Dual/` still found that
the circuit took an answer of the instruction memory when it had asked for nothing; `dual.v` does this too (`irr`).
`dual.v` also treats half words at odd addresses, and jumps to addresses that are not multiples of 4, in a different way
from the specification.
