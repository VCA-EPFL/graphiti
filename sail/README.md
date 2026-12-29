# RV32I: our machine and the official Sail model

This package proves that the machine of `Graphiti/Projects/AtomicActions/Examples/Rv32`, which runs one instruction at a time with its program and data memory, shows its devices only
what the official Sail model of RISC-V can show them. With the proof of the routed chip, this holds for the pads of the 150.6 MHz ECP5 processor.

It is a package of its own: `lake build` in the main folder does not build it.

    cd sail/proof && lake build

`SailTop/Chip.lean` needs the proof of the routed chip, which is slow to build the first time.

## The theorems

- `simple_sail`, `simple_sail_refines` (`Refinement`): `system (simple dev) prog data has cut` implements `sailMachine small cut prog data`.
- `simple_traces` (`Traces`): each trace of requests and answers of our machine is a trace of the model.
- `clocked_sail`, `clocked_traces` (`Cycles`): the same for a circuit with a clock that implements our machine.
- `chip_sail` (`Chip`): the placed and routed chip.
- `quick_chip_sail` (`QuickChip`): the placed and routed chip of `quick`, whose memories repeat every 4 KB.  Not part of `lake build`: its checks take long and need up to 17 GB each, so build `QuickRouted.lean` first.
- `prefetch_chip_sail` (`PrefetchChip`): the placed and routed chip of `prefetch`, whose memories repeat every 16 KB.  Also not part of `lake build`; it needs `PrefetchRouted.lean`.

## What they do not say

- After a trap of the model everything is allowed: words that are not in RV32I, `ecall`, `ebreak`, CSR instructions, accesses and jumps that are not aligned, addresses without memory or device.
- The same after a device answers without a request. For devices that only answer requests this case is gone (second half of `simple_traces`).
- The traces are included in those of the model, not equal to them, and nothing says that the processor goes on. `decodeRV32I` does not know `FENCE`: our machine stops there.
- Trusted: the Sail model, its translation to Lean, and the configuration (machine mode, no extension but Ziccif, no interrupts). The model in Lean was not compared with the C emulator of Sail.

## The folders

- `Lean_RV32I/`: the model, written in Lean by sail 0.20.2 (commit 409942b687 of rems-project/sail) from `zeldovich/sail-riscv`, commit 070832a1e4. Do not edit it. Licence: `Lean_RV32I/LICENCE`.
- `lean-sail/`: the library that it uses, with a free monad; copied from `mit-pdos/xv6iris`, see its README. The original project has no licence file.
- `proof/`: `sailMachine` (`SailTop/Machine.lean`) and the proofs.
- `gen/`, `docker/`: how the model was made.

| File in `proof/SailTop` | What is there |
| --- | --- |
| `Machine` | the machine, and when it may do anything |
| `Run`, `Fetch`, `Around` | how to compute with the model; fetch; what is around `execute` |
| `Decode`, `Registers`, `Execute`, `Memory` | the 37 instructions |
| `Instruction` | one whole instruction, and when it is a trap |
| `Boot` | the reset of the model |
| `Refinement`, `Traces`, `Cycles`, `Chip` | the theorems |
| `Checks` | tests of both machines on programs and random instructions |

## Make the model again

1. Put the two repositories, at the commits above, into `src/sail-sc` (sail) and `src/sail-riscv`.
2. `podman build -t localhost/sail-lean-sc -f docker/Containerfile src` makes the container with sail.
3. `gen/run.sh` writes `gen/raw`. It uses `gen/sail-config-rv32i.json` (from `gen/make_config.py`), the modules in `gen/sail-modules.txt`, and `gen/Hooks.lean`.
4. `gen/install.sh gen/raw` makes `Lean_RV32I`. All changes to the text that sail wrote are in this script.
5. `gen/build.sh` builds it.
