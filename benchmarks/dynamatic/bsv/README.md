# Simulation of the Dynamatic benchmarks in Bluespec

This goes from the DOT files of the five benchmarks to simulated results: `graphiti --bluespec` prints a circuit, `bsc`
compiles it together with the components of `bsv-elastic-circuits` and a testbench, and Bluesim runs it on several data
sets. The return value and every word of the written memories have to be equal to those of a C reference, bit for bit.

There are two variants of each circuit. `ooo` is the rewritten, out-of-order circuit, with the mux IDs and the number of tags
from the JSON files. `inorder` is the baseline without rewrites (`--parse-only`). It still gets the mux IDs, because the Python
script needs them to insert the Init node.

## Running it

Needed are `bsc` and `bluetcl` (both on the `PATH`, also when a simulation runs), `gcc`, `jq`, `python3`, a built `graphiti`
with its oracle (`make build-exe` in the root of the repository), and `uv` for the scripts of graphiti.

```sh
make -j4            # all benchmarks, both variants; the same as `make test-bsv` in the root of the repository
make gemm           # one benchmark, both variants
make ooo            # one variant of all benchmarks
make gemm-inorder
make DATASETS=mixed VARIANTS=ooo BENCHMARKS="gemm mvt" EXTRA=
make selftest       # checks the testbench and check.py with faulty stand-in circuits
make interp         # checks the C references against the graphs, without hardware
```

A run ends with a table of all results, and `make` fails if a row fails. These variables can be set on the command line:

| variable | default | meaning |
| --- | --- | --- |
| `BSV_COMPONENTS` | `../bsv-elastic-circuits`, next to the repository | checkout of the component library |
| `GRAPHITI` | `.lake/build/bin/graphiti` | the executable |
| `GRAPHITI_PYTHON` | `uv run` | runs the scripts of graphiti, has to accept `--project DIR` |
| `GRAPHITI_FLAGS` | | more flags for graphiti, for example `--oracle FILE` |
| `BSC`, `BSC_FLAGS`, `PYTHON` | `bsc`, none, `python3` | |
| `MEM_SIZE` | 1024 | words of each memory, at most 65536 |
| `SIM_SECONDS` | 1800 | a simulation is killed after this time |

Changing one of these does not rebuild anything by itself, so run `make clean` first.

Everything that is generated is in `build`: `build/VARIANT/BENCHMARK` has the circuit, the output of `bsc` (`bsc.log`) and the
logs of the simulations (`DATASET.log`), and `build/data/BENCHMARK/DATASET` has the input and the result of the reference
(`ref.txt`).

## What is checked

- The result has to come within a limit (300 cycles for each iteration of the inner loops).
- The result must not come before the last store. A memory controller only knows the stores that were announced to it, so an
  early result is possible if an announcement is late. After the result is ready, the circuit runs for 4000 more cycles, in
  which the result has to stay ready, and the memories must not change. A late store that is neither announced nor visible
  to the first read of the memories (one word per cycle, beginning at the address of the last store) would be missed.
- There must not be a second result in another 4000 cycles.
- The return value and the memories have to be equal to the reference. The whole memory is compared, so stores to wrong
  addresses are found as well.
- The simulation has to reach its end.
- Every memory file has to be found and complete. Bluesim only prints a message about this, and goes on.

Below the table is a list of the rules that `bsc` blocks because of a conflict with another rule. It does not warn when such a
conflict goes through a CReg. These rules do not make a result wrong, so they are no failure, but they can cost cycles.

`cycles` in the table is the time from the cycle in which the inputs are accepted to the first cycle in which the result is
ready.

## Files

- `ref/*.c`: the function of each benchmark. The C sources of the benchmarks are not in this repository, so these were
  derived from the DOT files, which differ from the usual versions of these kernels in bounds and row lengths.
- `gen.py`: writes the data sets (`mixed`, `uneven`, `special`, `wide`) with a fixed seed.
- `tb/Testbench.bsv`: the testbench, and `tb/Tb_*.bsv`: its connection to the interface of each circuit.
- `check.py`: compares logs with references and prints the table.
- `interp.py`: an untimed interpreter for the DOT graphs, which picks the order of events at random. `make interp` runs it on
  the original and on the rewritten graphs. If a simulation gives a wrong result, this tells whether the graph or the hardware
  is wrong.
- `test/`: a stand-in for a circuit, with faults that the testbench and `check.py` have to find.

## Notes on the graphs

- `gsum_single` returns its loop counter, which is always 999, and drops the sum. A correct result therefore says nothing
  about its arithmetic. `gsum_single_sum` is a copy of the graph in which the destinations of the two values are swapped, so
  that the sum is returned. It is not one of the benchmarks, and has a table of its own.
- `gemm`: the merge `phi_n38` in front of the middle loop gets a constant 0 in each iteration of the outer loop, and the
  final 0 of the loop condition as well. Both select the initial value of the loop, of which there is only one, so the circuit
  can deadlock when the merge is taken literally. The original graphs of `gsum_many`, `matvec` and `mvt` have the same problem
  in their inner loops, where `dynamatic-to-graphiti.py` replaces the merge by an Init node. `interp.py --init-merges` reads all
  these merges as Init nodes, and `make interp` uses it. Without this option, the interpreter shows the deadlock. The Bluespec
  printer makes the same replacement in the circuits (`initLoopHeads` in `BluespecPackage.lean`).
- `mvt` runs its two loops at the same time, and the return value comes from the second one. Only the memory controller of
  `x1` makes the result wait for the first loop.
