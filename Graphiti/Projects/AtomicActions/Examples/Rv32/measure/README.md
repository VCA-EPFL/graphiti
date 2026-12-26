# Testing and measuring the RV32I processors

Nothing here is part of a proof.  These files run a processor on programs, and measure its clock on an ECP5.

- `dual.v`: a processor that runs up to two instructions per cycle, written by hand.  **It is not proved, and it has errors**
  (see below).  It was the reference for the proved version, `../Dual/`.
- `map.sh DESIGN`: maps a proved netlist to an ECP5.  `DESIGN` is `pipeline` (one instruction per cycle), `dual` (two) or `fast` (two, with a faster clock).
  It writes `netlist.json` (the proved netlist itself; `../Files.lean` proves what this text means), `hints.json` (names and hints for the mapper), `gates.json` (the core after the mapper) and `place.json` (with block RAMs as memories).
- `test.sh CORE`: the cycles of 8 programs, then 32 random programs, then all of them with memories that refuse and answer
  late at random.  Every result is checked against an instruction simulator (`programs.py`).  `CORE` is a Verilog file with a module `top`,
  `netlist.json` or `gates.json`.
- `place.sh CORE`: the clock for 24 placements.  `CORE` is a Verilog file or `place.json`.

The scripts need Yosys and nextpnr-ecp5 (`pip install yowasp-yosys yowasp-nextpnr-ecp5`), `g++` and Python.  `programs/*.bin` are the `.c`
files compiled with `riscv32-unknown-elf-gcc -march=rv32i -mabi=ilp32 -O2 -ffreestanding -nostdlib -fno-builtin -T link.ld start.S`, and
`objcopy -O binary`.

Always run the random programs too: compiled code uses few of the instructions, so a processor with an error can pass all 8.

| | cycles (geometric mean) | clock (median of 24) | time | LUT4 |
|---|---|---|---|---|
| `pipeline`, proved | 33 496 | 136.6 MHz | 245 µs | 3357 |
| `dual`, proved | 23 714 | 123.9 MHz | 191 µs | 6380 |
| `fast`, proved | 23 714 | 132.5 MHz | 179 µs | 6291 |

With the scripts before these ones: `pipeline` 140.5 MHz (238 µs), `dual` 119.6 MHz (198 µs), and `dual.v` 122.7 MHz (193 µs); medians of 12
placements.  So the new scripts are better for `dual` and worse for `pipeline`.

What `map.sh` does before and after the mapper of Yosys (`slices.py`, `legal.py`, `boxes.v`) is **not proved**.  It puts choices of 4 and 8
words into slices, makes one table of each bit that `export.lean` lists, tells the mapper how long these take, gives each
multiplexer of a slice its own tables, and copies a gate or a register that has many more than 48 readers.  All tests pass on the `gates.json` of the three
processors too, in the same cycles.

The programs, the random programs and the random delays all pass on `dual.v`.  The proof of `../Dual/` still found that
the circuit took an answer of the instruction memory when it had asked for nothing; `dual.v` does this too (`irr`).
`dual.v` also treats half words at odd addresses, and jumps to addresses that are not multiples of 4, in a different way
from the specification.
