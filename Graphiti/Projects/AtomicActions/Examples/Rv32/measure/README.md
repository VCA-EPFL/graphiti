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

The steps before and after the mapper of Yosys (`slices.py`, `legal.py`, `boxes.v`) need no trust, like Yosys itself: the kernel compares their result.
They put choices of 4 and 8 words into slices, make one table of each bit that `export.lean` lists, tell the mapper how long these take, give each
multiplexer of a slice its own tables, and copy a gate or a register that has many more than 48 readers.  `soc.v` and `join.py` are **not proved**.
All tests pass on the `gates.json` of `pipeline` and `fast`, in the same cycles as before the mapper.  On a busy machine a program can reach the time
limit of `test.sh`, which then reports it as "without a result".

The programs, the random programs and the random delays all pass on `dual.v`.  The proof of `../Dual/` still found that
the circuit took an answer of the instruction memory when it had asked for nothing; `dual.v` does this too (`irr`).
`dual.v` also treats half words at odd addresses, and jumps to addresses that are not multiples of 4, in a different way
from the specification.
