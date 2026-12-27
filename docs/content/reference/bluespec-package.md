+++
title = "Bluespec package"
description = "The package that graphiti --bluespec prints: interface, components, loop heads, buffers and rules."
weight = 45
[menus.main]
  parent = "reference"
  weight = 45
+++

`graphiti --bluespec -o NAME.bsv` prints the circuit as a complete Bluespec package. It instantiates the components of the
`bsv-elastic-circuits` library and connects them with one rule per edge. The code is in
`Graphiti/Core/Dataflow/BluespecPackage.lean` and `Graphiti/Core/Dataflow/BufferPlacement.lean`.

```shell
lake exe graphiti --bluespec -o gsum_many.bsv --mids phi_3 --tag-nums 10 -- benchmarks/dynamatic/gsum_many.dot
bsc -u -verilog -p +:COMPONENTS gsum_many.bsv
```

`COMPONENTS` stands for the directories of the library, separated by colons. With `-sim` instead of `-verilog`, the circuit can
be simulated with Bluesim. With `--parse-only`, the circuit is printed without the loop rewrite, so it runs in order.

## Interface

The file name without its extension is the name of the package, because `bsc` looks for a package in the file of the same name.
For `gsum_many.bsv`, the module is `mkgsum_many` and its interface `Gsum_many_ifc`.

| Member | For | Meaning |
| --- | --- | --- |
| `interface Put#(t) NAME` | each `Entry` node | Takes a token. `t` is `void` for the start signal. |
| `method ActionValue#(t) result()` | the `Exit` node | Returns the result. It is ready when the value has arrived and every memory controller that is connected to the `Exit` node is `finished`. |
| `interface MCHost_ifc#(Bit#(32), Bit#(32)) mem_NAME` | each memory that is written | Reads the memory from outside of the circuit. |

Each memory controller loads `NAME.hex` from the working directory of the simulation, where `NAME` is the attribute `memory` of its
node. The file has one hexadecimal word per line and as many lines as `--mem-size` says.

A memory that is only read can have several controllers, each with its own copy. It is an error if a memory with a copy is
written.

## Components

Each node becomes one instance. The types of its ports come from type inference, except for memory controllers, whose ports are
described by the attributes `in` and `out`.

| Node type | Module |
| --- | --- |
| `forkN` | `mkeagerfork` |
| `mergeN` | `mkmerge` |
| `join`, `split`, `branch`, `mux`, `sink` | `mkcombine`, `mksplit`, `mkbranch`, `mkmux`, `mksink` |
| `initBool` | `mkinit(False)` |
| `constantNat`, `constantBool` | `mkconstant(v)`, with the attribute `value` |
| `tag_untagger_val` | `mktagger`, with `--tag-nums` tags |
| `operatorN`, `cond_operatorN` | `mkoperator1`, `mkarithmetici`, `mkarithmeticf`, `mkcompi`, `mkcompf` or `mkoperator3`, depending on the attribute `op` |
| `load` | `mkload` or `mkstore`, depending on the attribute `op` |
| `mc`, `_graphiti_MC` | `mkmc("NAME.hex", size)` |
| `input...`, `output...`, `_graphiti_Exit` | `mkbuffer(2)`, which separates the circuit from its environment |

The list `operators` in `BluespecPackage.lean` has the supported operations and their latencies. The latencies are those of the
library. The attribute `latency` of a node is not used.

An instance has the name of its node, changed where Bluespec needs it: it starts with a lower-case letter (`MC_a` becomes
`mc_a`), names that start with a digit get the prefix `n_`, and reserved words get the suffix `_`. The instance of an `Entry` node
ends in `_in`, because the interface already has the name of the node.

## Loop heads

A loop that is not rewritten can begin with a merge that selects between the initial value and the value of the previous
iteration. It receives the constant `false` whenever the loop is entered, and the condition of the loop. When an inner loop is
entered again, both the constant and the condition that ended the previous run select the initial value. There is only one
initial value, so the circuit would wait forever for another one.

`Netlist.initLoopHeads` therefore replaces such a merge by an init node. It outputs the constant once and then passes on the
condition. The constant is connected to a sink, and a comment in the package names the merge. A merge is replaced if

- its output is a `Bool` that only selects inputs of muxes, directly or through forks,
- one of its two inputs comes from a constant, directly or through forks, and
- the other input closes a loop that begins at the merge.

A merge in the body of a loop is not replaced, although its inputs can also depend on its output. The scripts and the rewrites do
not see the replacement.

## Buffers

The components are transparent: a token can pass through any number of them in one cycle, but each of them only holds one token.
`Flow.placeBuffers` adds buffers in two steps.

1. Every cycle gets an opaque buffer (`mkbuffer`). A loop is cut where the value of the previous iteration enters a mux, a
   merge or an init node, from the outer loops to the inner ones. These buffers have two slots. In a tagged loop, the buffer is
   behind the merge and has one slot for each tag: all tags can be in the loop at the same time, and there has to be space for
   them outside of the body, so that the body can always drain.
2. Paths that split and join again are balanced with transparent buffers (`mktransparentbuffer`). If a token arrives `s` cycles
   earlier than the token it has to wait for, its edge gets `s + 1` slots, but not more than there are tags inside of a tagged
   loop. A tagged loop counts as one cycle for each tag, so a path around it can hold a value for each of them.

The ports of a component are only connected in this analysis if tokens travel between them. Thus, a load is not a cycle, and
the edges to the control ports of a memory controller are never buffered.

## Rules

Each edge becomes a rule that is named after both of its ends, such as `load_5_out1_to_fcmp_10_in1`. An edge with a buffer has two
rules, which end in `_enter` and `_leave`. All rules have the attribute `fire_when_enabled`, so `bsc` reports an error if a conflict
could keep one of them from firing.

## Errors

Nothing is printed if a part of the graph has no counterpart in the package. The message starts with the name and the type of
the node:

```text
add_1 (operator2): unknown operation 'fdiv_op'
6355e0b3c2b1583c (tag_untagger_val): a tagger needs the number of tags, which is set with --tag-nums
```

Other causes are ports that are not connected, attributes that are missing, constants with more than 32 bits, edges between
ports of different types, and a file name that is not an identifier or that is the name of a package of the library.
