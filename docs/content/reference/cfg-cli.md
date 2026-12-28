+++
title = "CFG command-line interface"
description = "Input format, options and output of the graphiti-cfg executable."
weight = 15
[menus.main]
  parent = "reference"
  weight = 15
+++

`graphiti-cfg` translates the control-flow graph of a CompCert RTL function to a dataflow circuit and prints it as a
DOT graph. It is built from `CFGToDFG.lean` and installed at `.lake/build/bin/graphiti-cfg`. `lake exe graphiti-cfg`
runs it through Lake.

## Synopsis

```text
graphiti-cfg [OPTIONS...] FILE
```

`FILE` is an RTL program in JSON, or `-` for standard input. For example, `tests/cfg/gcd.rtl.json`:

```shell
lake exe graphiti-cfg --short -o gcd.dot tests/cfg/gcd.rtl.json
```

## Options

| Option | Argument | Default | Effect |
| --- | --- | --- | --- |
| `-h`, `--help` | | | Print the help text and exit with status 0. |
| `-f`, `--function` | `NAME` | the only function | Function to translate. Required if the program has more than one. |
| `-o`, `--output` | `FILE` | standard output | Where to write the graph. |
| `-l`, `--log` | `FILE` | none | Write the rewrites to `FILE`, in the format of the [log]({{< relref "log-format.md" >}}). |
| `--cfg-only` | | off | Print the control-flow graph without translating it. |
| `--values` | | off | Translate to a graph whose tokens are tuples of values instead of whole program states. Its loops start with a `mux`. |
| `--graphiti` | | off | Translate as `--values`, but print a [circuit](#circuits) that `graphiti` can read. |
| `--short` | | off | Print `pure` instead of the whole function in the labels of pure nodes, which can be thousands of characters long. |
| `--oracle` | `PATH` | `$GRAPHITI_REPO/bin/graphiti_oracle` | Oracle executable. It is only started if joins or splits are left between pure nodes, which does not happen for the functions that we tried. `GRAPHITI_REPO` defaults to `.`. |

## Input

The input is the RTL that [our version of CompCert](https://github.com/vca-EPFL/compcert) prints as JSON with `-drtl`. It
has to be configured for `rv64-linux`, because the semantics in `Graphiti/Projects/CFG/Semantics` assumes 64-bit
pointers.

```shell
ccomp -drtl -S gcd.c
lake exe graphiti-cfg --short -o gcd.dot gcd.rtl.json.8
```

CompCert writes one file for every pass over RTL, from `gcd.rtl.json.0`, before any optimisation, to `gcd.rtl.json.8`,
which is what the register allocator gets.

The format is the one that Lean derives for the type `Program` in `Graphiti/Projects/CFG/Basic.lean`. The program is an
object from function names to functions, and the code of a function is an object from node numbers to instructions:

```json
{
"f": {
  "params": [1],
  "stacksize": 0,
  "entrypoint": 2,
  "code": {
    "2": {"Iop": {"operation": {"Oaddimm": {"imm": 1}}, "regs": [1], "dest": 2, "next": 1}},
    "1": {"Ireturn": {"reg": 2}}
  }
}
}
```

A constructor with arguments is an object with the name of the constructor as its only key, and a constructor without
arguments, such as `"Omove"`, is a string. Constants are signed, `Ofloatconst` and `Osingleconst` contain the bits of the
constant, and a symbol is the number that CompCert uses for it.

Only the selected function has to be supported. `Iload`, `Istore`, `Icall`, `Itailcall`, `Ibuiltin` and `Ijumptable` are
rejected, and so is a function that jumps back to its entry point. `Itailcall` and `Ibuiltin` are not part of the type
`Instruction`, so they are rejected everywhere in the function. Other code that is not reachable from the entry point is
ignored.

## Output

The input of the graph is the initial state of the function, and there is an output for every `Ireturn`. Before the
translation starts, `Function.toCFG` checks the assumptions of `lowerToDFG_returns`, which proves that every value the
graph returns is a result of the function.

The translation does not cover everything yet. These messages are printed on standard error, and the graph is still
correct:

| Message | Meaning |
| --- | --- |
| `warning: not translated: ...` | The instruction is still a node of the graph. This happens for an `Iop` without exactly one or two registers, and for an `Icond` with two registers. |
| `note: N of M branches are not in normal form` | Every loop and `if` is a branch. It is in normal form if its condition is one pure node, and the code that runs when the condition holds is another one. This is not possible if this code contains another branch, or if the condition uses a value that is computed right before the branch. |

### Circuits

`--graphiti` prints the components of Dynamatic, in the format of `benchmarks/dynamatic/*.dot`. There is an `Entry` for
every parameter that the function reads, named after its register, such as `x1`, an `Entry` `start` for the control token,
and an `Exit` `end` for the result. A tuple of `n` values is a single wire with `32 * n` bits, which `Split` and `Concat` take
apart and put together.

`graphiti` makes the loops of this circuit out-of-order. It needs the [oracle]({{< relref "build" >}}):

```shell
lake exe graphiti-cfg --graphiti -o fib.dot tests/cfg/fib.rtl.json
lake exe graphiti --no-python -o fib-ooo.dot fib.dot
python3 scripts/simulate-dot.py fib-ooo.dot --args "x1=10" --args "x1=7" --stats
```

`lowerToValues_correct` proves that the graph of `--values` implements the control-flow graph. The step from this graph to
the circuit is not verified. Only 32-bit integers are supported: a value of another size is not noticed if the function only
copies it. The tool fails if

- an operation or a comparison has no operator, such as `Oneg`, `Ocmp` and all operations on 64-bit integers and floats;
- there is an `if`, a loop in a loop, or a loop that starts with its body;
- a register is read that is neither a parameter nor assigned.

## Exit status

The status is 0 if a graph was printed, also if there were warnings, and 1 otherwise.
