# Atomic actions on Graphiti modules

A Bluespec-like rule language on top of Graphiti `Module`s, together with its
refinement theory.  A *design* is a set of submodules plus *rules*: atomic
actions that call several submodule methods in one step.  The main result is
**substitution**: replacing a submodule by an implementation is sound inside any
design, provided the implementation refines the submodule *relative to its
conflict matrix*.  No order inside an action is fixed by hand: an action fires
its calls in *some order the conflict matrix allows*, and an action the matrix
does not allow is void.  The design decisions and the litmus cases behind them
are in `notes/action-order.md`.

Build it with

```
lake build Graphiti.Projects.AtomicActions
```

It is not part of the default `lake build` target, like the other projects.
Lowering to netlists is a separate target, because it needs the RTLIL project:

```
lake build Graphiti.Projects.AtomicActions.Lowering
```

## Why a new layer

A Graphiti graph connects one output to one input per edge, and each edge fires
on its own.  A Bluespec rule fires several method calls *atomically*: in
`r1 <= r2; r2 <= r1`, both reads see the old values.  As two separate edges,
the second read sees the value the first edge just wrote.

Atomic multi-port steps break the usual congruence of `⊑`.  An implementation
may fire two methods back to back where the spec needs internal steps in between.
Under `⊑` alone the spec may interleave, so that does not matter.  Inside an
atomic rule it cannot interleave.  `Examples/Inbox.lean` is a concrete instance:
a queue and a pipeline with a one-place inbox are `⊑`-equivalent, but a rule that
enqueues twice fires on the queue and never on the inbox pipeline.

So refinement has to say which batches of method calls the implementation may
fire atomically.  That is what a Bluespec conflict matrix records, and it is
what `⊑[cm]` adds.

## The model, file by file

| File | Contents |
|---|---|
| `Event.lean` | `PortRef` (a port and its direction), `Ev` (a port firing with a value), `evStep` / `evFires` (one event, a batch back to back), `Moves` (Lipton movers), cast-free datasheet lemmas `evStep_inp_of_find` |
| `Action.lean` | `hide` (remove ports), `addRules` (add internal rules), `Action` (a list of `Connection`s) |
| `ConflictMatrix.lean` | `CM`, `Admissible`, `⊑[cm]` (a weak simulation of batches), `refines_cm_bot`, the matrices `readsBeforeWrite`, `outputsFirst`, `top`, `CM.sum`, and `refines_φ_of_evStep` (event-based ordinary refinement) |
| `Bridge.lean` | Proving `⊑[cm]` from ordinary `⊑` and pairwise mover facts |
| `Traces.lean` | Back to Graphiti: `⊑[cm]` gives `⊑` for a spec without internal rules, and inclusion of traces for every spec |
| `PerMethod.lean` | One simulation case per method gives `⊑[CM.readsBeforeWrite]` (any reads, then at most one action, as in Fjfj) and `⊑` |
| `Part.lean` | A module with its matrix, `CM.readsBeforeWrite` by default; `p ∥ q` combines both |
| `Congruence.lean` | `⊑[cm]` is preserved by `addRules`, `hide`, product |
| `Semantics.lean` | What an action does: `fireEv`, `fire`, void actions, the orderability lint, separation (`fireEv_product`, `fireEv_sum`), node elimination |
| `Theory.lean` | `Commutes` and order irrelevance, directed wires as a stricter matrix (`CM.directed`) |
| `Design.lean` | The language: `withActions`, substitution |
| `Connect.lean` | A graph edge *is* a one-connection action |
| `Ports.lean` | Design ports (actions with an open end), methods, the derived matrix; batches carry over, substitution, commutation lifts |
| `Check.lean` | `CM.HasOrder` and its decision procedure (`by check_order`); `Design`: a design whose rules and ports are proved not void by the matrix |
| `Movers.lean` | Movers of actions from movers of calls; calls of different components always move |
| `Primitives/` | `prim1` (one input and one output method), `register`, `fifo`, `slot`; `pureNode` and `fork2Node` (`Nodes.lean`); `primN` (any number of ports) and `joinNode` (`Multi.lean`); all with datasheets |
| `Primitives/Queue.lean` | A queue with a pure read `first` and an action `deq`; `tick`, a source of `Unit` |
| `Examples/Tutorial.lean` | **Start here**: a running total, from the parts to a proof against its spec. Copy it to start a design |
| `Examples/Accumulator.lean` | An accumulator: the computed matrix, and replacing a part |
| `Examples/Litmus.lean` | The litmus cases of `notes/action-order.md`, proved |
| `Examples/Swap.lean` | Register swap: from rule to correctness of an implementation |
| `Examples/Chain.lean` | Modularity: one two-stage proof gives pipelines of any shape |
| `Examples/Pipeline.lean` | Two-FIFO pipeline vs queue, both directions; the pipeline used inside a larger design |
| `Examples/Inbox.lean` | Counterexample: `⊑` holds, `⊑[cm]` fails, and the failing mover fact |
| `Examples/PerMethod.lean` | The inbox proved one method at a time; torn reads: `⊑` holds, `⊑[cm]` fails with reads only |
| `Examples/RunningTotalDefault.lean` | The tutorial's design from parts: no matrix written, one proof case per method |
| `Examples/Methods.lean` | Counter and `exch` as designs with ports; a call that splits a method is void; a rotating queue substituted into a pipeline that has internal rules |
| `Examples/Cpu.lean` | A small processor on a register file, implemented with bypassing or a scoreboard, by substitution |
| `Primitives/Client.lean` | One transaction with something outside, such as a memory: send, request, response, receive |
| `Examples/PipelinedCpu.lean` | The processor in three rules, equivalent to the atomic one and to the instruction set, with movers over 11 components |

### Lowering to a netlist

A design is lowered inside Lean, with no external tool.  The netlist and its proof
are written by hand, or by a model that follows the skill
`.agents/skills/lower-actions-to-rtlil`.  Lean checks the result, so only the
statement has to be trusted.

| File | Contents |
|---|---|
| `Lowering/Contract.lean` | `Pinout` (which wires form which port), `Lowers m cm rtl pins` (the netlist implements the module, used under the matrix `cm`), `Lowers.refines` (hence it refines every module `m` refines); `Sound`, the same without progress, and `Sound.spec` (a spec inherits it) |
| `Lowering/Receptive.lean` | `YosysModule.wellFormed`, a check that computes: the netlist runs whatever its inputs are |
| `Lowering/OnePass.lean` | The same check in one pass, for more than a hundred cells |
| `Lowering/Machine.lean` | One clock cycle as a function on registers; splits the proof into design against cycle, and cycle against netlist |
| `Examples/RunningTotalByte.lean`, `Examples/RunningTotalRTL.lean` | The running total on 8 bits, and its netlist |
| `Lowering/Text.lean` | JSON as text: `J.read_print`, a text that was printed is read back, for every value |
| `Lowering/Print.lean` | `YosysModule.file`, the text for Yosys, and `read_file`: **the text means the netlist** |
| `Lowering/Ram.lean` | A memory with one write port, and what its cell means as a function |
| `Lowering/Steady.lean` | An optional extra: offers stay until taken, `ready` stays until something comes |
| `Examples/PairSum.lean`, `Examples/PairSumRTL.lean` | Two inputs, two outputs, two rules in one cycle; proved phase by phase |
| `Examples/PipelinedCpuRTL.lean` | The pipelined processor: a memory, a hazard, three rules in one cycle; down to the instruction set |
| `Examples/LoweringCheats.lean` | Useless netlists that the contract rejects |
| `Lowering/Compose.lean` | `CM.OneOrder` (the matrices and the links leave an order) and `Tracks.join`: two modules, each followed by its circuit, are followed when their ports are linked |
| `Lowering/Subst.lean`, `Lowering/Join.lean` | `Joint` (which ports and wires to link), `Joint.rtl` (the joined netlist, computed), `Sound.join` (it is sound) |
| `Lowering/Rename.lean` | `Sound.rename`: the same netlist under other port names, to use it twice |
| `Examples/TwoTotalsRTL.lean` | Two running totals in a chain, from one netlist and its spec; a ring of them, rejected for its loop of gates |
| `Lowering/Rules.lean` | `Inside.rules`: circuits for the parts of a design, and calls that are those of its rules, give a circuit for the design; `CM.exposed`, the matrix of the result |
| `Lowering/Instance.lean` | `Instance` (a netlist inside another one, as in Verilog), `assemble` (the netlist, computed), `Instance.inside` (what was proved about the part still holds) |
| `Lowering/Schedule.lean` | `Schedule.gates`: the gates that fire the rules, computed from the list of rules and their calls; `Schedule.cycle`: they are right, for every design; `Covers.fired`: control gates written by hand are right too, if a few tables are |
| `Lowering/Gates.lean` | `gates`: from gates on 32-bit buses to equations between `BitVec`s, without listing the nets |
| `Lowering/Parts.lean` | A queue of one place, empty or not at the start, and a transaction (`Client`), proved once for all widths and types |
| `Lowering/Slots.lean` | A queue of any size, all of whose places can be seen |
| `Lowering/Stage.lean` | A register between two stages; `Stage.kept`: what holds for every value that enters holds for the one inside |
| `Lowering/Line.lean` | `CM.line`: the matrix that puts the methods of a part in one order, and the proof that its circuit follows it |
| `Lowering/Lines.lean` | A netlist as a list of equations between words, one per wire, register or memory; `lines_hold`: a run of the netlist satisfies all of them.  `Line.At`: what they say about one cycle |
| `Lowering/Replace.lean` | Change some lines of a netlist and keep its proof: `Line.of_without` leaves only the changed lines to prove |
| `Lowering/Wide.lean` | `wide`: a port with one handshake for two calls of the same method, the first one first |
| `Examples/TwoPerCycle.lean` | The running total again, same design: rule `step` fires twice in one cycle |
| `Examples/CpuParts.lean`, `Examples/CpuFromParts.lean` | The pipelined processor again, from circuits for its queues, register file and scoreboard |
| `Examples/MergeRTL.lean` | Two rules that call the same method: the generated gates let the more urgent one go first |
| `Examples/Rv32/` | **A real processor**: RV32I, one instruction at a time (four rules, 155 cells), then with a pipeline (ten rules, 447 cells), then with two instructions per cycle, see below |

`Lowers` asks for the wires of the pinout, one clock, an execution for all inputs,
and executions that follow the design and make progress.  Refinement alone would
accept a circuit that does nothing.

The handshakes of one cycle happen at once, so a circuit has no order between ports.
The order comes from the matrix, as for rules: a cycle must follow the design in
every order that the matrix allows, and there must be one.

There are two ways to build a netlist from netlists that are already proved.  Both need
only the spec of each one, and neither covers progress:

- `Sound.join` links ports of two circuits by plain channels;
- `Inside.rules` is for a design whose rules call several parts at once.  The matrix of
  the design orders the calls inside a rule.  The matrices of the circuits order the
  rules inside a cycle, so they decide which rules can fire together.

### The RV32I processor

`Examples/Rv32/` has all 37 base instructions.  The design is four rules (`fetch`, `exec`,
`request`, `finish`) over four parts: the next program counter, the register file, and one
transaction with each memory.

| File | Contents |
|---|---|
| `Act.lean` | What an instruction does with the two words it reads, and that this is the spec |
| `Core.lean` | The design; `core_refines`: it implements `multicycleRV32I`, the spec that SERV was proved against |
| `RegisterFile.lean` | A circuit for the register file |
| `Decoder.lean`, `Alu.lean`, `Datapath.lean` | The gates that compute, and that they compute `act` |
| `Rules.lean` | The calls of each rule, and the schedule |
| `Netlist.lean`, `Checks.lean` | The netlist, computed, and the checks that it is well formed |
| `CoreRTL.lean` | `rtl_correct : circuit rtl pins ⊑_sync downliftRV multicycleRV32I` |

The theorem says nothing about progress: a circuit that never fetches would satisfy it.

A pipeline does not implement `multicycleRV32I`: its early loads can be seen by the memories.
These files are the specification for one, after section 8.1 of the Fjfj paper:

| File | Contents |
|---|---|
| `Spec.lean` | `simple`, the multicycle core with ports for the devices; `generalized`, the same with load buffers that may load early |
| `SpecCases.lean` | Four small programs: which early loads can happen |
| `System.lean` | `system P`: a processor with its two memories; `valid`: with the memories, the early loads cannot be seen; `system_correct`: so it is enough to implement `generalized` |

And this is the pipeline (fetch, decode, execute, commit), eleven rules over seven parts,
down to its netlist.  The devices are at the addresses from `0x80000000` on:

| File | Contents |
|---|---|
| `Pipeline.lean` | The design, and what each rule does |
| `Pipeline/Flow.lean` | The instructions in flight: their results do not depend on what the older ones write |
| `Pipeline/Correct.lean` | `pipeline_refines`: it implements `generalized`; `pipeline_correct`: with its memories, it runs one instruction at a time, as far as the devices can see |
| `Pipeline/Cases.lean` | Three runs: two loads in flight, a load that overtakes a store, an instruction on the wrong path |
| `Pipeline/PcUnit.lean`, `Pipeline/Board.lean`, `Pipeline/Loader.lean`, `Pipeline/Todos.lean` | Circuits for four parts: the program counters, the registers with their scoreboard, a port to a memory, the last queue |
| `Pipeline/Micro.lean`, `Pipeline/Decode.lean`, `Pipeline/Execute.lean`, `Pipeline/Commit.lean` | The decoded instruction as bits: the gates that make them, and the gates that compute from them, now and at commit |
| `Pipeline/Rules.lean` | The calls of each rule, the schedule, and `order`: the circuits leave one order for the rules of a cycle |
| `Pipeline/Netlist.lean`, `Pipeline/Checks.lean` | The netlist, computed, and the checks that it is well formed |
| `Pipeline/Control.lean` | `fired`: the gates that fire the rules are right |
| `Pipeline/RTL.lean` | `rtl_correct : circuit rtl pins ⊑_sync downliftRV (generalized mmio)` |
| `Closed.lean` | Any netlist with its two memories: `withMemories rtl pins traffic prog data` are the executions of the netlist in which the wires of the memories behave as memories, with any delay |
| `Pipeline/Memories.lean` | `rtl_with_memories : withMemories rtl … ⊑_sync downliftRV (system (simple mmio) prog data)`: **the netlist with its memories runs one instruction at a time**, as far as the devices can see; `rtl_memories_exist`: such executions exist, for every timing |

This theorem says nothing about progress either.

The fastest version runs up to **two instructions per cycle**.  It has no design in between: a cycle of the
netlist is a sequence of steps of `generalized`, where the same step can happen twice.  The
instruction memory answers with two words, so the spec is `wide (generalized dev) …`:

| File | Contents |
|---|---|
| `Dual/Blocks.lean`, `Dual/Netlist.lean` | The netlist, as equations |
| `Dual/Compute.lean` | The blocks: decoder, units, shifts, bytes |
| `Dual/Run.lean` | What the spec can do in a cycle: fetch, run an instruction, load, store, use a device |
| `Dual/Front.lean`, `Dual/Chain.lean` | `Front`: the queue and the words that arrive are a chain of guessed instructions; it stays true |
| `Dual/Values.lean` | An operand is the newest value of its register, or it waits for it |
| `Dual/Execute.lean` | `Pair`: the two instructions in the execute stage; `decides`: if the guess was wrong, the circuit knows, and knows where to go |
| `Dual/Issue.lean` | The pair comes from the queue, or it stays |
| `Dual/Finish.lean` | The last stage, and its handshakes |
| `Dual/Program.lean`, `Dual/Commit.lean` | Where the spec is: it runs an instruction when it leaves the execute stage, or when its memory answers |
| `Dual/Cycle.lean` | `place_step`: the circuit always has the next instruction of the program, or fetches it |
| `Dual/Correct.lean` | `cycle`: one cycle of the circuit is a run of the spec; the pinout and the order of the handshakes |
| `Dual/Shape.lean` | No loop, no net driven twice, one clock (computed by the kernel, a few minutes) |
| `Dual/RTL.lean` | `rtl_correct : circuit rtl pins ⊑_sync downliftRV spec` |
| `Dual/Fast.lean` | The same registers and cycles, with other equations between them, for a faster clock on an ECP5 |
| `Dual/Same.lean` | `Fast.implies_old`: the new equations imply the old ones, so the proof above is used again |
| `Dual/FastShape.lean`, `Dual/FastRTL.lean` | `fast_correct : circuit fast pins ⊑_sync downliftRV spec` |
| `Dual/Memories.lean` | `fast_with_memories`: the same as `rtl_with_memories`, for the netlist with a faster clock |
| `Dual/Quick.lean` | Another processor with two instructions in a cycle, drawn for 200 MHz. It needs memories that answer in the next cycle and never refuse (`Prompt`) |
| `Dual/QuickRuns.lean` | Its theorems: `quick_correct`, and `quick_repeats` with its memories. For its routed chip see `Dual/QuickRouted.lean` below |
| `Dual/Quick*.lean` | The proof: equations of the wires (`QuickLines`, `QuickSteps`, `QuickMoves`), queue and fetch (`QuickQueue`, `QuickFront`), registers and operands (`QuickFile`, `QuickReads`, `QuickKnown`, `QuickOperand`, `QuickWaits`), results (`QuickExecute`), the invariant (`QuickCycle`), one cycle (`QuickCorrect`) |
| `Dual/Prefetch.lean` | `quick` with another way to guess jumps: a large table fills the small one ahead of time. `prefetch_correct` holds for all values that the large table may give. Its proof is the one of `quick`: `Quick.Has` says what a netlist needs for it |

`Files.lean` has the last step before other tools: `Pipeline.file_correct` and `Dual.file_correct` say that the text
`rtl.file` means a netlist, and that this netlist with its memories runs one instruction at a time.  `measure/export.lean` writes
this text to a file, and nothing else.

The folder `sail/` of the repository goes one step higher: this machine and the routed chip implement the official Sail model of RISC-V.

### The parts of an ECP5

`Ecp5/` compares a netlist with the one that another program (Yosys) made from it out of the parts of an ECP5.  That program is not
trusted: `Checked gold mapped …` is a list of checks that the kernel computes, and `Checked.refines` says that the mapped netlist
then refines the first one, for all ports and every pinout.

| File | Contents |
|---|---|
| `Cells.lean` | The parts (`LUT4`, `PFUMX`, `L6MUX21`, `CCU2C`, `TRELLIS_FF`, `TRELLIS_DPR16X4`), what they do, and netlists of them |
| `Sweep.lean` | Nodes that are equal, one after the other: each step is a truth table over a few nodes that are already known |
| `Nodes.lean`, `Words.lean`, `Rtlil.lean`, `Parts.lean` | Every wire of both netlists as a node: a gate with four inputs over other nodes |
| `Model.lean`, `Check.lean` | All nodes in two numbers; the small memories |
| `Equivalent.lean` | `equivalent`: each execution of the mapped netlist has one of the other with the same values on all ports; `Checked.refines` |
| `Invariants.lean`, `Turn.lean` | `realized`: the same for a mapping that uses more, for example that a register is 1 only if another one is |
| `Runs.lean` | `Netlist.reactive`: a mapped netlist has executions, for all inputs |
| `Load.lean`, `Print.lean` | `ecp5_netlist`: a mapped netlist and its proof from two files; a file for the place and route tool |
| `cells.py`, `question.lean`, `find.py` | From the output of Yosys to these two files |

`Examples/RunningTotalMapped.lean` is a small example.  Then the two processors, whose data are in `Examples/Rv32/mapped/`:

| File | Contents |
|---|---|
| `Examples/Rv32/Pipeline/Mapped.lean`, `Examples/Rv32/Dual/Mapped.lean` | `mapped_realizes`: the parts do what the proved netlist does.  The kernel needs several minutes and 7 GB for each |
| `Examples/Rv32/Mapped.lean` | `withMemories_mapped`: the same when memories answer the requests |
| `Examples/Rv32/MappedCorrect.lean` | `mapped_with_memories`: **the parts, with memories at their ports, run one instruction at a time** |
| `Examples/Rv32/Pipeline/MappedRuns.lean`, `Examples/Rv32/Dual/MappedRuns.lean` | `mapped_memories_exist`: there are such executions, for every timing of the memories |

`Checked` does not cover block memories, or memories that are read at the clock: they stay outside, at the ports of the netlist that is compared.
Lake does not see a change of the data files (`.cells`, `.proof`): delete the `.olean` of the Lean file that reads them.

**The whole chip** has the processor and its two memories, and only the clock and the channels of the devices on its pins:

| File | Contents |
|---|---|
| `Ecp5/Blocks.lean` | Block memories (`DP16KD`), and chips that have them.  Trusted, like `Cells.lean` |
| `Ecp5/ChipRuns.lean`, `Ecp5/ChipPrint.lean` | `Chip.reactive`: a chip has executions, for all that is around it; a file for the place and route tool |
| `Examples/Rv32/OnChip.lean` | A program memory and a data memory of 4 KB as block memories: `program_serves`, `dataMemory_serves` |
| `Examples/Rv32/Dual/Chip.lean` | `chip_correct`: the chip runs one instruction at a time, for each core that has the values of `fast` at its ports |
| `Examples/Rv32/Dual/OnFpga.lean` | `processor_correct`: **what happens at the pins of the FPGA is what a processor does that runs one instruction at a time**; `processor_runs`: it has executions |
| `Ecp5/PlacedReport.lean` | `Placement.faults`: which part, pin and wire of a routed chip is wrong.  A help, not a proof |
| `Examples/Rv32/Dual/Placed.lean` | `placed_correct`: **the same for the placed and routed chip, seen from its pads, from the text of its configuration**; `placed_clocked`, `placed_drives`: its clock pins and its output pads |
| `Examples/Rv32/Dual/Quick.lean`, `QuickMapped.lean`, `QuickOnChip.lean` | `quick`: a faster processor, drawn table by table with scripts.  `quickCore.checked`, `Logic.runs_on_chip`: its parts, with block memories that have output registers, do what `quick` does with its memories (`OnMemories`) |
| `Examples/Rv32/Dual/QuickPlaced.lean` | `quick_placed`: **the same for its placed and routed chip** |
| `Lowering/Ranked.lean`, `Ecp5/PlacedRuns.lean` | `Placement.Live.runs`: the text of a routed chip has executions, for every state machine that is connected to its pads (what it gives in a cycle depends on its state only): no loop of gates, no wire with two drivers |
| `Examples/Rv32/Dual/QuickProcessor.lean`, `QuickRouted.lean` | `quick_placed_correct`: **the routed chip of `quick`, seen from its pads, runs one instruction at a time**; `quick_placed_runs`: it has executions |
| `Examples/Rv32/Columns.lean` | Memories of any size, one bit of the words at a time: `fixed_serves`, `column_serves`.  It does not matter which bits are together in a block memory |
| `Examples/Rv32/Dual/PrefetchMapped.lean`, `PrefetchOnChip.lean`, `PrefetchPlaced.lean` | The same steps for `prefetch`, with 16 KB for the program and 16 KB for the data |
| `Examples/Rv32/Dual/PrefetchRouted.lean` | `prefetch_placed_correct`, `prefetch_placed_runs`: **the theorems of `quick` for the routed chip of `prefetch`** |

The program repeats every 4 KB.  The data memory has the first 4 KB.  At other addresses below `0x80000000`, a load gives any word and a store does nothing: the
core also asks for words that it does not need, at any address, so the chip cannot refuse them.  The devices are from `0x80000000` on.

In the chip of `quick` the data memory also repeats every 4 KB, below `0x80000000`.  Its checks take about 25 minutes of one core, and up to 17 GB each: build the files
`QuickMapped/Part*.lean` two or three at a time.  They are not in `Lowering.lean`.

In the chip of `prefetch` both memories repeat every 16 KB, and a pin of the data memory says that the address is one of a device.  The large table is a block memory in a form that
`Ecp5/Blocks.lean` does not have, so the theorems let it give any values.  That is enough: a wrong guess costs cycles, and never changes a result.  The checks take as
long as those of `quick`.

`measure/` has the scripts that map these netlists to an ECP5, test them and time them.
The skill `.agents/skills/ecp5-place-route` places and routes them: 150.6 MHz for this chip, against 120 to 132 MHz from nextpnr.

### Actions

```lean
abbrev Action (Ident) := List (Connection Ident)
```

An action is a bundle of ordinary connections.  Each connection is a *wire*:
its output and its input carry the same value, and nothing more.  Actions stay
outside `ExprLow`: a design is a module plus actions, so graphs, rewrites and
their proofs are unchanged.

What an action does (`Semantics.lean`):

```lean
def fireEv (cm : CM Ident) (m : Module Ident S) (E : List (Ev Ident)) : RelInt S :=
  fun s s' => ∃ o, o.Perm E ∧ cm.Admissible o ∧ m.evFires o s s'

def fire (cm : CM Ident) (m : Module Ident S) (a : Action Ident) : RelInt S :=
  fun s s' => ∃ vs, vs.length = a.length ∧ m.fireEv cm (a.events vs) s s'
```

The calls fire back to back, in *some* order the matrix allows.  The matrix is
the only source of order.  If no order is allowed, the action never fires
(`fire_void`); `Action.Orderable` checks this on ports, as a lint.  When the
calls the matrix leaves unordered commute (`Commutes`, optional), every
allowed order gives the same result (`Commutes.evFires_eq`).

`m.withActions cm as` adds one internal rule per action, then hides every port
the actions use.  Ports are hidden only once all the rules are in place, so
several rules may call the same method.  It is built from `addRules` and
`hide`, each with its own refinement lemma.

Computation and fan-out are nodes in the body: `pureNode` applies a function,
and `fork2Node` copies a value.  A node that every action leaves as it found it
is only a constraint on the values of its calls (`fireEv_elim`).

`Connect.lean` proves `m.withActions cm [[c]] = m.connect' c.output c.input`
for every matrix that lets the edge's output come before its input and not the
reverse.  That is an equality, so the action layer conservatively extends the
graph layer: every `ExprLow.connect` is a one-connection action under
`CM.readsBeforeWrite` (`ExprLow.build_module'_connect`).

### Conflict matrices and `⊑[cm]`

```lean
abbrev CM (Ident) := PortRef Ident → PortRef Ident → Prop
```

`cm x y`: ports `x` and `y` may fire in one atomic batch, `x` before `y`.  In
Bluespec terms, CF means both orders, SB one order, C neither.  Inputs and
outputs live in separate maps of a `Module`, so the matrix is indexed by
direction too.  A batch is admissible when *every ordered pair* in it is allowed
(`CM.Admissible`).  Admissibility only looks at pairs, never at arbitrary
subsets, as in Bluespec.

`imod ⊑[cm] smod` is a weak simulation of batches.  Every internal step of the
implementation is matched by internal steps of the spec.  Every admissible batch
the implementation fires atomically, the spec fires atomically too, with
internal steps before and after it.  A single event is always admissible, so the
spec may take internal steps on both sides of every port: no order between
ports and internal steps is built in.

This is weaker than Graphiti's `⊑`, which lets the spec take internal steps
only after an input and only before an output (the shape of a graph edge,
"output, then input").  `⊑` gives `⊑[edge]`, the matrix of one graph edge (`refines_cm_edge`), not the
converse (`Litmus.lazy_not_refines`): its asymmetry is that order, built in.
The weak base is needed for design ports, which may mix inputs and outputs:
with `⊑`, substitution fails (`MethodCases.armed_design_not_refines`).

There are two matrices, kept apart on purpose:

- the **interface matrix** `cm` is part of the refinement statement.  It is what
  users of a module rely on;
- **mover facts** are about one port and one *internal rule* of the spec.  They
  appear only as hypotheses of the bridge theorem, as a proof technique, and
  never in a statement users depend on.

### Main theorems

| Theorem | Statement |
|---|---|
| `refines_cm_edge`, `refines_cm_bot` | `⊑` gives `⊑[edge]` (an output, then an input), hence `⊑[⊥]`; strictly weaker: `lazy_refines`, `lazy_not_refines` |
| `refines_cm.mono`, `refines_cm_φ.run` | strengthening the matrix; internal runs are simulated |
| `refines_cm_refl`, `refines_cm_trans` | `⊑[cm]` is a preorder |
| `refines_cm_addRules` | adding internal rules simulated by the spec |
| `refines_cm_hide` | hiding ports preserves `⊑[cm]` |
| `refines_cm_product` | `⊑[cm₁]` and `⊑[cm₂]` give `⊑[CM.sum own cm₁ cm₂]` on the product |
| `refines_cm_of_movers` | **bridge**: `⊑` plus pairwise mover facts gives `⊑[cm]` |
| `refines_cm_of_lockstep` | the spec needs no internal step around port events: every matrix, no mover |
| `refines_cm_of_refines_no_internals` | a spec without internal rules satisfies every matrix |
| `refines_cm_iff_refines` | if the spec has no internal rules, `⊑[cm]` and `⊑` are equivalent, for every matrix |
| `refines_cm_trace_inclusion` | `⊑[cm]` gives Graphiti's `trace_inclusion`, for every spec and matrix |
| `CM.hasOrder_iff`, `Design.refines` | the order check is decidable; substitution in a checked design |
| `fire_void`, `fireEv_product`, `fireEv_sum`, `fireEv_elim` | void actions, separation, node elimination |
| `Commutes.evFires_eq`, `Commutes.product`, `Commutes.withActions` | order irrelevance, and it is compositional |
| `withActions_single_eq_connect'` | a graph edge is a one-connection action |
| `refines_cm_withActions`, `refines_cm_withActions_product` | **substitution** in a design, with no hypothesis on the actions |
| `refines_cm_withPorts` | **substitution** in a design with ports and methods, relative to the derived matrix |

The bridge assumes three things:

- the matrix never puts an input before an output (Bluespec's reads before
  writes);
- every output that may be followed by an output is a *left mover* past the
  spec's internal rules;
- the spec's internal rules are *right movers* past every input that may follow
  an input.

Every hypothesis is about one port and one rule.  The proof is a Lipton
reduction: an admissible batch is "outputs, then inputs".  The spec's
preparation steps are pulled before the outputs, and its tidy-up steps are
pushed after the inputs.

## Writing a design

From `Examples/Swap.lean`:

```lean
def regs : Module String (T × T) := (register T "r1" a).product (register T "r2" b)

/-- `rule swap; r1 <= r2; r2 <= r1; endrule` -/
def swapRule : Action String :=
  [⟨port "r1" "read", port "r2" "write"⟩, ⟨port "r2" "read", port "r1" "write"⟩]

def regsCM : CM String := CM.sum (register T "r1" a).owns CM.readsBeforeWrite CM.readsBeforeWrite

def swap : Module String (T × T) := (regs T a b).withActions (regsCM T a) [swapRule]
```

- **The lint** is one `simp`: `swapRule.Orderable (regsCM T a)`.  A rule writing
  `r2` twice fails it, so it is void (`twoWrites_void`).
- **Behaviour** comes from the datasheets: `swap_rule` shows that the rule maps
  `(x, y)` to `(y, x)`, in every order the matrix allows.
- **Substitution**: given `countedRegister_refines : countedRegister ⊑[cm] register`
  for every `cm`, the swap design built from counted registers refines the swap
  design built from registers:

  ```lean
  Module.refines_cm_withActions_product countedRegister_refines countedRegister_refines
  ```

## How to prove a refinement

1. **Datasheets.**  State each module's port behaviour once, without casts, as
   in `register_write`, `fifo_deq` or `pipe_enq`.  For a design, the datasheet
   follows from `Module.evStep_withActions`, `Module.evStep_product` and the
   primitives' datasheets by `simp`.  For an action, unfold `Module.fire`, split
   the body with `Module.fireEv_sum` or `Module.fireEv_product`, and enumerate
   the orders with `List.perm_pair_iff`.
2. **Ordinary refinement.**  Use `Module.refines_φ_of_evStep`: simulate one input
   event, one output event and one internal rule at a time.
3. **The matrix.**
   - If the spec has no internal rules, use `refines_cm_of_refines_no_internals`
     and you are done.
   - Otherwise use `refines_cm_of_movers` and prove the mover facts, each about
     one port and one rule (`deq_moves_move`, `move_moves_enq`).
4. **Compose.**  Use `refines_cm_withActions_product` (or `refines_cm_product`,
   `refines_cm_withActions`, `refines_cm_trans`).  Designs nest:
   `Chain.chain_queues` and `Pipeline.producer_impl` use designs as submodules.

## Limitations and next steps

- **`⊑[cm]` does not give Graphiti's `⊑`.**  The base is a weak simulation
  (above).  Results about `⊑`, such as the rewriter's correctness, still feed
  into `⊑[cm]` (through `refines_cm_bot` and the bridge), but a `⊑[cm]` result
  cannot be fed back into them.
- **`Commutes` with nodes.**  Commutation lifts to design ports
  (`Commutes.withPorts`) when the body commutes, but nodes under `CM.top` do
  not commute in the strict sense (`notes/methods.md`, Q-M7).
- **Only `Design` is checked.**  `withActions` and `withPorts` accept void
  actions; `Design` (`Check.lean`) requires every rule and port to have an
  allowed order.  The older examples still use `withActions`.
- **Refinement is safety only.**  A module that never fires refines the spec
  (`Cpu.stuck_refines`), and the order check does not see rules blocked by the
  state.  Progress needs its own statements (`Cpu.cpu_run`).
- **Directed vs undirected wires.**  There is one semantics, undirected wires.
  "Directed" is a stricter matrix (`CM.directed`), used to state that a rule is
  loop-free (`Action.LoopFree`, required by `Design`).  On loop-free rules the
  two agree if the body commutes (`fire_directed_eq`).  Nodes under `CM.top` do
  not commute, so the theorem does not cover designs that use them.
- **Bridge scope.**  The bridge needs reads-before-writes matrices and only
  port × rule mover facts.  Specs whose internal rules interact with each other
  inside a batch would need internal × internal entries.
- **Graph-level integration.**  A design's body is a `Module`.  Lifting designs
  to `ExprLow`/`ExprHigh` with an environment, and connecting the rewriter's
  correctness to `⊑[cm]`, is future work.  `Connect.lean` is the first step.
- **Schedules.**  The semantics is the reference one: one rule per step, and no
  clocks.  A netlist may fire several rules in one cycle, and `Lowers` asks that the
  cycle equals them one after the other.  Which rules to fire is chosen, and
  proved, for each design; deriving a schedule from the matrix between rules is
  future work.
- **Lowering.**  Memories have reads that answer in the
  same cycle; clocked read ports are not supported by `wellFormed`.  Every port must be one
  ready/valid channel.  Nothing is said about speed.  A port that shows a register
  which may change is not `Steady` (`sum_not_steady`).
- **Joining netlists.**  `Sound.join` says nothing about progress: two circuits that wait
  for each other can be joined, and the result is sound.  A link joins one output to one
  input, and its transfer is an action of its own: it is not merged with other calls.
  Two ports that the matrix forbids in the same cycle, in both orders, make `OneOrder`
  fail even if they never fire together.
- **Designs from parts.**  `Inside.rules` needs parts whose specs have no internal rules.
  The gates that fire the rules are generated, those for the data are not.  If two rules
  share a call, the more urgent one always wins, so the other may never fire.  A method
  that is a port of the design is called by that port alone.  An order that depends on data is
  not seen: `issue` and `commit` may also be swapped when they use different registers,
  as `PipelinedCpuRTL.lean` does, but the matrices refuse a plain memory
  (`plain_no_order`).
