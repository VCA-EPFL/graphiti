<picture class="logo">
  <source media="(prefers-color-scheme: dark)" srcset="/docs/static/img/graphiti-logo-white.svg" />
  <source media="(prefers-color-scheme: light)" srcset="/docs/static/img/graphiti-logo.svg" />
  <img src="/img/graphiti-logo.svg" width="75%" />
</picture>

## How to build

The following commands should successfully build the project.

```shell
# Setup the mathlib 4 cache
make setup
# Build the core library (use `make ci` to also build all rewrite proofs and projects)
lake build
```

The executables `graphiti` and `graphiti-cfg` can be built using the following, which requires an [installation of `rust` and
`cargo`](https://www.rust-lang.org/tools/install) to install the oracle which is used for the rewrites.

```shell
make build-exe
```

The oracle will be installed under `./bin/graphiti_oracle`.

## Executing the rewriter

Graphiti can be executed on one of the bundled Dynamatic benchmarks using:

```shell
lake exe graphiti --oracle ./bin/graphiti_oracle -o out.dot -l out.json --mids phi_1 --tag-nums 10 -- ./benchmarks/dynamatic/gsum_single.dot
```

The loop head mux IDs and the tag count for each benchmark are listed in the `.json` file next to its `.dot` file.

```text
$ lake exe graphiti --help
graphiti -- v0.1.0

FORMAT
  graphiti [OPTIONS...] FILE

OPTIONS
  -h, --help          print this help text
  -o, --output FILE   set output file
  -l, --log FILE      set JSON log output
  -m, --mids          a list of mux IDs to transform
  -t, --tag-nums      number of tags to allocate to all taggers
  --log-stdout        set JSON log output to STDOUT
  --no-dynamatic-dot  don't output dynamatic DOT, instead output the raw
                      dot that is easier for debugging purposes
  --bluespec          output a Bluespec package that implements the circuit
  --mem-size N        number of words of each memory in the Bluespec package
                      (default: 1024)
  --bluespec-dot      output a dot with BlueSpec types
  --no-python         do not run python scripts
  --no-reverse        do not undo rewrites
  --reverse           undo pure-generation rewrites (default)
  --oracle            path to the oracle executable
                      (default: $GRAPHITI_REPO/bin/graphiti_oracle)
  --parse-only        only parse the input without performing rewrites
  --python            python interpreter (default: uv run)
  --fast              use the fast but unverified rewrite approach
```

It will read a DOT graph from the input FILE, and then rewrite it using the internal rewrites.  It will then print it as
a dynamatic dot graph to the output.  With `--bluespec`, it prints a complete Bluespec package instead, which instantiates the
components of the `bsv-elastic-circuits` library:

```shell
lake exe graphiti --bluespec -o gsum_many.bsv --mids phi_3 --tag-nums 10 -- ./benchmarks/dynamatic/gsum_many.dot
```

The rewrites that were performed can be traced using the output JSON log file.  This log file outputs data in the
following format:

```json5
// List of objects, each representing a rewrite.
[
  {
    // type of entry, one of rewrite, abstraction, concretisation, debug or marker "..."
    "type": "Graphiti.EntryType.rewrite",
    // name of the rewrite, or null
    "name": "combine-mux",
    // input graph that was received by the rewrite
    "input_graph": "{ modules := [ ... ], connections := [ ... ] }",
    // output graph that was produced by the rewrite
    "output_graph": "{ modules := [ ... ], connections := [ ... ] }",
    // a list of nodes making up the subgraph that was matched
    "matched_subgraph": ["node1", "node2"],
    // the types of the matched nodes, in the same order
    "matched_subgraph_types": [["mux", 3], ["fork2", 7]],
    // nodes that were untouched but renamed when going from input to output
    // a null value means the node was removed
    "renamed_input_nodes": {"a": "b", "c": "d", "e": null},
    // name of nodes that were added to the output
    "new_output_nodes": ["x", "y", "z"],
    // fresh type counter after the rewrite
    "fresh_types": ["", 40],
    // optional debug information
    "debug": null
  },
  { "...": "..." }
]
```

## Translating CompCert RTL to a dataflow circuit

The executable `graphiti-cfg` translates the control-flow graph of an RTL function, which
[our version of CompCert](https://github.com/vca-EPFL/compcert) prints as JSON with `-drtl`, to a dataflow circuit.
`make build-exe` builds it as well.

```shell
lake exe graphiti-cfg --short -o gcd.dot ./tests/cfg/gcd.rtl.json
dot -Tsvg gcd.dot -o gcd.svg
```

With `--graphiti`, it prints a circuit that `graphiti` can read, so that a C function can be turned into an out-of-order
circuit.  `graphiti` needs the oracle, which `make build-exe` installs.  `simulate-dot.py` runs such a circuit on a stream of
calls:

```shell
lake exe graphiti-cfg --graphiti -o fib.dot ./tests/cfg/fib.rtl.json
lake exe graphiti --no-python -o fib-ooo.dot fib.dot
python3 scripts/simulate-dot.py fib-ooo.dot --args "x1=10" --args "x1=7" --stats
```

The input format, the options and the supported instructions are described in
[the reference](docs/content/reference/cfg-cli.md).

## Citing Graphiti

If you use Graphiti in any way or are comparing against it, please cite our ASPLOS'26 paper:

```bibtex
@inproceedings{10.1145/3779212.3790166,
author = {Herklotz, Yann and Elakhras, Ayatallah and Camaioni, Martina and Ienne, Paolo and Josipovi\'{c}, Lana and Bourgeat, Thomas},
title = {Graphiti: Formally Verified Out-of-Order Execution in Dataflow Circuits},
year = {2026},
isbn = {9798400723599},
publisher = {Association for Computing Machinery},
address = {New York, NY, USA},
doi = {10.1145/3779212.3790166},
booktitle = {Proceedings of the 31st ACM International Conference on Architectural Support for Programming Languages and Operating Systems, Volume 2},
pages = {821–837},
numpages = {17},
keywords = {high-level synthesis, interactive theorem proving, lean 4},
location = {USA},
series = {ASPLOS '26}
}
```

## Code structure

The repository follows the structure proposed by the [Research Codebase Manifesto](https://www.moderndescartes.com/essays/research_code/).

- `Graphiti/Core`:
> Libraries for reusable components like cloud data storage, notebook tooling, neural network libraries, model serialization/deserialization, statistics tests, visualization, testing libraries, hyperparameter optimization frameworks, wrappers and convenience functions built on top of third-party libraries. Engineers typically work here.  Code is reviewed to engineering standards. Code is tested, covered by continuous integration, and should never be broken. Very low tolerance for tech debt.  Breaking changes to core code should be accompanied by fixes to affected project code. The project owner should assist in identifying potential breakage. No need to fix experimental code.

- `Graphiti/Projects`:
> A new top-level folder for each major effort (rough criteria: a project represents 1-6 months of work). Engineers and researchers work here.  Code is reviewed for correctness. Testing is recommended but optional, as is continuous integration.  No cross-project dependencies. If you need code from a different project, either go through the effort of polishing the code into core, or clone the code.
- `Graphiti/Experimental`:
> Anything goes. Typically used by researchers. I suggest namespacing by time (e.g. a new directory every month).  Rubber-stamp approvals. Code review is optional and comments may be ignored without justification. Do not plug this into continuous integration.  The goal of this directory is to create a safe space for researchers so that they do not need to hide their work. By passively observing research code “in the wild”, engineers can understand research pain points.  Any research result that is shared outside the immediate research group may not be derived from experimental code.
