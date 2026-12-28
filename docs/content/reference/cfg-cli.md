+++
title = "CFG command-line interface"
description = "Input format, options and output of the graphiti-cfg executable."
weight = 15
[menus.main]
  parent = "reference"
  weight = 15
+++

`graphiti-cfg` reads a CompCert RTL function and prints its control-flow graph as a DOT graph. It is built from `CFGToDFG.lean` and installed at `.lake/build/bin/graphiti-cfg`. `lake exe graphiti-cfg`
runs it through Lake.

## Synopsis

```text
graphiti-cfg [OPTIONS...] FILE
```

`FILE` is an RTL program in JSON, or `-` for standard input. For example, `tests/cfg/gcd.rtl.json`:

```shell
lake exe graphiti-cfg --cfg-only -o gcd.dot tests/cfg/gcd.rtl.json
```

## Options

| Option | Argument | Default | Effect |
| --- | --- | --- | --- |
| `-h`, `--help` | | | Print the help text and exit with status 0. |
| `-f`, `--function` | `NAME` | the only function | Function to print. Required if the program has more than one. |
| `-o`, `--output` | `FILE` | standard output | Where to write the graph. |
| `--cfg-only` | | off | Print the control-flow graph. This is the only output so far, so the option is required. |

## Input

The input is the RTL that [our version of CompCert](https://github.com/vca-EPFL/compcert) prints as JSON with `-drtl`. It
has to be configured for `rv64-linux`.

```shell
ccomp -drtl -S gcd.c
lake exe graphiti-cfg --cfg-only -o gcd.dot gcd.rtl.json.8
```

CompCert writes one file for every pass over RTL, from `gcd.rtl.json.0`, before any optimisation, to `gcd.rtl.json.8`,
which is what the register allocator gets.

The format is the one that Lean derives for the type `Program` in `Graphiti/Projects/CFG/RTL.lean`. The program is an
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

The input of the graph is the initial state of the function. Every instruction is a node, and a `merge` is in front of a node with
several predecessors.

## Exit status

The status is 0 if a graph was printed, and 1 otherwise.
