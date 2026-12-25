# Testing and measuring the RV32I processors

Nothing here is part of a proof.  These files run a processor on programs, and measure its clock on an ECP5.

- `dual.v`: a processor that runs up to two instructions per cycle, written by hand.  **It is not proved.**  It is the
  reference for the version in Lean: how it is built, and how fast it can be.
- `test.sh CORE`: the cycles of 8 programs, then 32 random programs, then all of them with memories that refuse and answer
  late at random.  Every result is checked against an instruction simulator (`programs.py`).
- `place.sh CORE`: the clock with block RAMs as memories, for six placements.

`CORE` is a Verilog file or a netlist in the JSON format of Yosys, with a module `top`.  The scripts need Yosys and
nextpnr-ecp5 (`pip install yowasp-yosys yowasp-nextpnr-ecp5`), `g++` and Python.  `programs/*.bin` are the `.c` files compiled
with `riscv32-unknown-elf-gcc -march=rv32i -mabi=ilp32 -O2 -ffreestanding -nostdlib -fno-builtin -T link.ld start.S`, and
`objcopy -O binary`.

Always run the random programs too: compiled code uses few of the instructions, so a processor with an error can pass all 8.

| | cycles (geometric mean) | clock (median) | time |
|---|---|---|---|
| one per cycle, proved | 33 496 | 140.5 MHz | 238 µs |
| `dual.v` | 23 714 | 122.7 MHz | 193 µs |
