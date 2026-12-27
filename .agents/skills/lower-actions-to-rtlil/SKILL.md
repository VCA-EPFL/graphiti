---
name: lower-actions-to-rtlil
description: Lowers an atomic-actions design (the Bluespec-like language in Graphiti/Projects/AtomicActions) to an RTLIL netlist, inside Lean and with no external tool, and proves that the netlist implements the design. Use when asked to compile, lower or synthesize a `Design`, or to write a circuit for one.
---

# Lower an atomic-actions design to an RTLIL netlist

You write a netlist and a proof; Lean checks both. The result is one theorem:

```lean
theorem rtl_lowers : Lowers design.toModule design.matrix rtl pins
```

Everything is a Lean value. `YosysModule` is only the name of the Lean type of
RTLIL netlists: do not call Yosys or any other tool.

Read these first, in this order:

1. `Graphiti/Projects/AtomicActions/Lowering/Contract.lean`: what `Lowers` says.
2. `Graphiti/Projects/AtomicActions/Lowering/Machine.lean`: the two-proof split.
3. `Graphiti/Projects/AtomicActions/Examples/RunningTotalByte.lean` (a design) and
   `Examples/RunningTotalRTL.lean` (its netlist): one rule, two ports.
4. `Examples/PairSum.lean` and `Examples/PairSumRTL.lean`: two rules in one cycle, four
   ports.

5. `Examples/PipelinedCpuRTL.lean`: three rules in one cycle, a memory, a rule that also
   depends on data, and gates that compute.

**Copy** the example closest to your design.

If the design is made of parts that already have netlists, linked by plain channels, do not
write a new one: join them, as in `Examples/TwoTotalsRTL.lean`. If its rules call several such
parts, use them as instances, as in `Examples/CpuFromParts.lean`. Both are described
below.

## What is fixed and what is yours

| Fixed: ask before changing | Yours |
|---|---|
| the design and its spec | registers, queue sizes |
| `pins : Pinout Wires`: wires, clock, channels | which rules fire in a cycle, in what order |
| `Lowers` and everything in `Lowering/` | the netlist and the proofs |

If no pinout is given, propose one and say so in your report: a wrong pinout makes
the theorem say the wrong thing. Never weaken the design to make a proof pass. If
the design cannot be lowered as written, stop and report why.

## Steps

### 1. Prepare the design

- Every value must be fixed by a known number of bits: `BitVec w`, not `Nat`. The type
  itself may be richer. If a channel carries, say, an instruction with a function in it,
  the `data` of its `Chan` decodes the wires; the registers of step 3 keep the bits, and
  `Rel` decodes them. The design does not change.
- Every port must be one ready/valid channel. A read `first` and an action `deq`
  become one output port, whose open end is `first` and which also fires `deq`:
  `(out, ⟨[⟨port "t" "out", port "o" "deq"⟩], some (port "o" "first")⟩)`.
- Keep the design in its own file, a `module` that does not import RTLIL files.
  Their `simp` lemmas can make the proofs below run forever.
- In that file, prove what each rule and each port does on states where the nodes
  are empty (skip what the design file already proves, under any name): one
  `<rule>_does` per rule, one `<port>_does` per port with the port's name
  in the statement, and `design_internals` (one `fireM_single` rewrite per rule).
  A port with an empty action uses `evStep_withPorts_leftover_inp` or `_out`. If it is
  not first in its list, prove the lookup by `simp [design, lookup_cons_ite]`.
- After changing the design file, `lake build` it, or the netlist file reads the old one.
- `pins.Fits design.toModule` is proved by `⟨rfl, rfl, by simp [pins], by simp [pins]⟩`.
  Prove it now: it checks the names and types of the channels.

### 2. Choose the hardware

- A queue becomes one register and a "full" bit (`held`). Go to two places only if needed.
- Choose which rules fire in a cycle, and in what order, and write it down in a comment.
  From the last stage to the first lets every stage refill in the cycle that empties it.
  You do not choose the order of the ports: the matrix does.
- Start with each rule firing at most once per cycle.  A rule may also fire several times:
  a cycle is any sequence of rules (`Machine.Obeys.of_run`).  If a port gives or takes two
  values in one handshake, use `wide` (`Lowering/Wide.lean`).  See `Examples/TwoPerCycle.lean`.
- An array becomes a `ram` (`Lowering/Ram.lean`): one write per cycle, reads that answer in
  the same cycle and show the value from before the write. If a rule reads after a write in
  the order you chose, show that the addresses differ, or forward the written value.
- State that repeats other state (a scoreboard, a count) needs no register: say in `Rel`
  how it follows from the others. State that nobody reads later needs none either: use
  `Rel r s := ∃ x, s = r.toState x`.
- A port that only reads a register is always valid: its `valid` wire is the constant bit
  `.one`. Say whether it reads before or after the rules of the cycle.

### 3. Write one cycle

`structure Regs`, one small function per control signal, and `Regs.next`. Then
`machine : Machine Wires Regs`: `start` lists the initial values you rely on, and
`wires` gives every output wire.

### 4. Prove that a cycle follows the design

`machine_implements : machine.Implements design.toModule pins Rel`. No netlist here.

- `Rel r s` is usually `s = r.toState`. Add invariants to it if the proof needs them.
- State one `Does` lemma per port and per rule (`does_in`, `does_out`, `does_step`),
  with `Does.inp`, `Does.out`, `Does.fire`.
- `Implements` asks for a cycle in every order of the handshakes that the matrix allows.
  Do it in two parts, as in all the examples. `ports_commute : PortsCommute …` says that the
  ports commute. `cycle` then uses the one order of `pins.handshakes`: the handshakes
  first, then the rules. `PortsCommute.cycle` gives the other orders.
- `ordered` is `Pinout.ordered (by check_order)`. It needs
  `instance : DecidableRel design.matrix`. If it fails, two ports conflict and cannot share
  a cycle: stop and report it.
- `cycle`, up to four control bits: split on them with `bit_cases`, `simp`, then close
  each case with a chain of `Does.trans`, as in `RunningTotalRTL.lean`.
- `cycle`, more bits: one lemma per phase (port or rule), stated on `held f x` with the
  next full bit as an expression, such as `held (f &&& ~~~rdy) x`. Each splits only on
  its own bits. Chain them with `.trans` into `h`, then `convert h using 1`, split on the
  full bits and the `ready` inputs, `simp`, `grind`, as in `PairSumRTL.lean`.
- A rule that also depends on data (a hazard, a comparison): give its phase a parameter
  `go : BitVec 1` and a hypothesis `go = 1#1 → guard`, as in `does_issue`.
- With several `ready` outputs, do not destructure the wires `v`: keep the equations of
  `wires` as hypotheses and give them to `simp`.
- `outputs`: if the design can output, `valid` comes. Bound the number of cycles by
  hand (`hrun 0`, `hrun 1`, ...). To show that a state has nothing to output, use
  `CanOutput.now`, or `Does.ind` for an invariant of runs.
- `inputs`: when all outputs are taken and all inputs offered, `ready` comes. An input
  that waits for its partner may need cycle 1; that is where "all offered" is used.
- With three stages or more, first prove what the full bits become in one cycle when the
  outputs are taken (`Regs.flow`), about any `r' = r.next v`. Use it once per cycle; do
  not unfold `next` several times.
- With several channels, split `hc` with `simp only [pins, List.mem_cons,
  List.not_mem_nil, or_false] at hc`, then `rcases`. A lemma that says a state has
  nothing to output must name its channel, since a read may always output.

### 5. Write the netlist

- Nets 0 and 1 are reserved. Every net has one driver.
- Every cell has its own name, also different from the names of the rules, which name their
  gates. The proofs do not check it, but a file keeps one cell for each name. Add
  `#guard (rtl.cells.map (·.name)).Nodup`.
- Gates go in dependency order: a gate reads only inputs, registers and earlier gates.
- Give an initial value to every register that `machine.start` mentions, in `inits`.
- `bus w lo` is `w` nets from `lo` on.
- Name internal registers in `netnames`, to read them with `netSig`.
- Use `.dffe` or `.dff` with the clock of the pinout and rising edge. No `.ff`, no
  `.unknown`.
- A memory is a definition of its own, outside `yosys_eval%`, and goes before the gates
  that use what it reads (its addresses then come from inputs or registers):
  ```lean
  def rfCell : Cell := ⟨"rf", ram 3 16 (.net 2) wAddr wData wEn [(addr1, data1), (addr2, data2)]⟩
  def core : YosysModule := yosys_eval% { ... }                       -- everything else
  def rtl : YosysModule := { core with cells := rfCell :: core.cells }
  ```
- The control signals of step 3 should be gates one for one. That is what makes step
  6 automatic.

### 6. Prove that the netlist computes the cycle

`rtl_computes : Computes rtl pins machine`. You give the values of the registers, `regs env`.
As in the example: initial values
with `evalBitsW_zero_of_inits`, then `yosys_simp [rtl]` on the equations `h`, `yosys_simp`
on the goal, `simp only [h]`, and `trivial`. This needs the gates to match the control
signals one for one.

With more than about ten gates, do it in two steps, as in `PipelinedCpuRTL.lean`:

1. `gates`: each control signal of the machine equals its net.
2. `simp only [machine, Regs.next, gates, ...]`, then the registers as above.

Helpers for the second step:

- A register that holds a record, a pair or an array needs a lemma that pushes
  `if p then a else b` to the fields: `pair_ite`, `code_ite`, `upd_ite`. The last one also
  turns the array update of the design into the one of `ram_valid`.
- If the gates compute something in another way than the machine (one adder for two
  operations), prove that as a lemma about `evalMux` and `BitVec.ofBool`: `alu16_shared`.
- For `eq` gates, give `beq_extended` and `beq_extended_const` to `yosys_simp`. If `simp`
  merges two of them on one side only, add `BitVec.ofBool_or_ofBool`.

The contents of a memory are on no wire. Get them from `ram_valid`, and never unfold `rfCell`:

```lean
obtain ⟨hmem, h⟩ := List.forall_mem_cons.mp hv.2
obtain ⟨f, h0, hs, hr⟩ := ram_valid hmem        -- f t a : word at address a in cycle t
yosys_simp [core] at h
yosys_simp [bus, List.range_succ] at hr hs
```

Then the registers of the machine are `regs env` with `f t` for the array.

### 7. Finish

```lean
theorem rtl_lowers : Lowers design.toModule design.matrix rtl pins :=
  Machine.lowers rfl (by decide +kernel) (by decide +kernel) rtl_computes machine_implements

-- only if there is a spec, with `design_correct : design.toModule ⊑ spec`
theorem rtl_correct : circuit rtl pins ⊑_sync downliftRV spec :=
  rtl_lowers.refines pins_fit design_correct
```

If neighbours need steady handshakes (an offer stays, with its data, until it is taken;
`ready` stays until something comes), also prove `rtl_steady : Steady rtl pins` with
`Machine.steady`, as in the examples. It looks at two cycles only. A port that shows a
register which may change cannot satisfy it: leave it out as `PairSumRTL.lean` does, and
say so in your report.

If the third argument fails, `rtl.wellFormed` is false: look for a net driven twice, a
gate listed too early, or an initial value on a net that is not a register.

## Joining netlists that are already proved

Follow `Examples/TwoTotalsRTL.lean`. No gate is written by hand.

1. Pass each netlist to its spec: `rtl_lowers.sound.spec (refines_cm_of_refines_no_internals …)`.
2. If a netlist is used twice, rename its ports: `Sound.rename` with `InternalPort.swap`.
3. Write the `Joint`: `links` (ports), `wires` (wires that become one, the clock included),
   `names₁` and `names₂` (the wires that stay, with their new names).
4. `yosys_eval% joint.rtl a b "name"` computes the netlist, and `Sound.join` proves it.
   - `check_order` fails: the matrices leave no order between the links.
   - `wellFormed` fails: the links close a loop of gates. A register has to cut it.
5. Refine the joined specs to one spec, and use `Sound.refines`.

The result is `Sound`, not `Lowers`: say in your report that progress is not proved.

## Building a design from circuits for its parts

Follow `Examples/CpuFromParts.lean`, and `Examples/MergeRTL.lean` if two rules call the same
method. Use it when the design has queues and memories that
already have circuits. `Lowering/Parts.lean` has a queue of one place (`fifo`, or `fifoFrom` with a
start value) and a transaction with a memory (`Client`); `Lowering/Slots.lean` has the gates of
a queue of any size, to use inside a part that looks at all its places; `Examples/CpuParts.lean` and
`Examples/Rv32/RegisterFile.lean` have register files.

1. A new part needs its spec, a `Machine`, and `Machine.Obeys.of_one` if its matrix leaves
   one order. For a part with several methods, choose their order in a cycle and use
   `CM.line` with `Machine.Obeys.of_line` (`Examples/Rv32/Pipeline/PcUnit.lean` is the
   shortest example). No progress is asked. A method is a channel: `valid` and `ready` are "can be
   called" and "is called". Wires that the environment gives, such as a read address, are
   part of the data.
2. List the calls of each rule, with their values (`issues`, `execs`, `commits`), and prove a
   `Step` for each from the `<rule>_fire` lemma of the design. The same for the ports.
   Do this in a file without circuits, as `Examples/Rv32/Rules.lean`.
3. `control : Schedule` lists each method with its two nets (the part can do it; it is asked
   for) and each rule with its calls, the most urgent first. If one rule calls a method, use
   the net of the rule to ask for it. If several do, use a fresh net. Leave `net + 1` free for
   a rule that shares a call with a more urgent one. Prove `control.Ok` by `decide`.
   If data decides whether the rule may fire (the kind of an instruction), give the nets that
   say so as its `guard`. `Schedule.guarded` gives them back in the proof.
   Check `OneOrder` of `control.places` **before you write other gates**.
   If it fails, find the parts that disagree and choose other circuits for them: a bypass, or
   a queue of two places. This is where the hardware is chosen.
   If the priorities of `control.gates` are on the slowest path, and data already keeps the rules
   apart, write the control gates by hand and prove them with `Schedule.Covers.fired`, as in
   `Examples/Rv32/Pipeline/Control.lean`.
4. `glue`: `control.gates`, then the gates that compute data, by hand. For a method that
   several rules call, this includes choosing the data by the nets of the rules.
   `Schedule.exclusive` proves that two rules that share a call never fire together.
5. One `Instance` for each part, far apart `base`s, and `assemble`. Check each `fits`,
   `wellFormed` and `ClockedBy` by `decide +kernel`.
6. `nets : control.Nets env t (offers env t) := rfl` checks the nets. State what the data
   gates compute (`values`), then prove a `Step` for the calls of each rule (`picked`), using
   that the rule fires if its data is chosen. `Schedule.cycle` does the rest: do not reason
   about the control gates.
7. `Inside.rules` gives `Sound`, under the computed matrix `CM.exposed`.

### Large netlists

For more than about fifty cells, or 32-bit data, follow `Examples/Rv32/`.

- Name the buses (`abbrev insn := 200`, then `bus 32 insn`) and write the data gates as plain
  definitions, without `yosys_eval%`. Use `gates [...]` (`Lowering/Gates.lean`) instead of
  `yosys_simp`: it keeps each bus folded. `constBits` gives constants, `bus_part` a field.
- Prove the decoder first (`shape`: for each kind of instruction, the value of each control
  net), then one lemma per block. Do not split on all the instructions at once.
- Use `yosys_eval%` only for the final `assemble`, with a higher `maxRecDepth`.
- `wellFormed` by `decide +kernel` compares all pairs of gates. Use
  `wellFormed_of_onePass (by decide +kernel)`, which goes through them once.
- Put the checks that compute in files of their own, a few parts in each
  (`Pipeline/Checks/`): Lake builds files at the same time, but not the theorems of one file.
- `simp` must not see a wide bus that it can unfold: `generalize` its value first.
- If `picked` runs out of heartbeats, make one lemma for each rule. State its calls as an
  explicit list, proved by `rfl`, and rewrite the values afterwards.
- A gate loop often comes from data chosen by the net of a rule. Choose it by the guard.
- Share adders: `a + b`, `a - b`, signed and unsigned "less" are one `$add` with one more bit
  at each end (`Examples/Rv32/Alu.lean`). Keep the statement of the block's lemma, and nothing
  after it changes.
- To move work to the next cycle, keep its operands in the queue and let the abstraction function
  of the queue compute the result (`Examples/Rv32/Pipeline/Micro.lean`). The design keeps the
  result and does not change.
- Simulate before the proof of `picked`: a wrong wire shows at once.
- If the design allows any value (a guess of the next address), no proof checks that the circuit
  gives a good one. Count the cycles of a few programs.
- Hypotheses about all cycles (`∀ t, …`) make `simp_all` and `grind` run forever. Take the equation
  you need for one `t`, `rw` it, and leave the rest to a small lemma about `BitVec`.
- For speed, look at the slowest paths of a placed netlist, change the circuit, then prove it.
  See "What the ECP5 rewards" in `notes/methods.md`.

Since progress is not proved, simulate the netlist on a small input, and report the result as
a test, not as a proof.

### Netlists as equations

For a circuit with many registers that move together (a processor with several instructions in flight), write equations
between words instead of cells (`Lowering/Lines.lean`), and prove from the equations.  Example: `Examples/Rv32/Dual/`.

- `nets 100: a 32, b 1` names nets.  A line is `z ::= e`, `.reg z d en init` or `.ram …`.  `netlist` makes the cells.
- `lines_hold` turns `rtl.valid env` into `l.Holds env` for every line, and `Holds.at` gives one cycle: `l.At σ σ'`, where
  `σ` has the nets now and `σ'` those of the next cycle.  No proof after this looks at a cell or at the time.
- Read a list of lines with `simp only [part, List.forall_mem_cons, ↓Line.at_wire_bit, Line.at_wire, ↓Line.at_reg_bit, Line.at_reg,
  ↓Line.at_load_bit, Line.at_load, …] at h`, then `obtain`.  The arrows make the lemmas for one bit win.  Put the result
  in a structure with one field per net, once for each stage.
- Relate the nets to the *specification* by structures of facts ("this pair is in the execute stage"), one step lemma for each.
  Start with the invariants of the control bits: everything needs them.
- `grind` can build a proof that the kernel rejects when a literal such as `0#2` is around.  Prove the facts about control
  bits before the words come into the context, or `generalize` the words.
- To write a file for other tools, write `rtl.file` (`Lowering/Print.lean`).  `read_file (by decide +kernel)` proves that it means
  the netlist, and `Sound.numbered` that what you proved still holds.  Put hints for the tools in another file.
- To connect a processor to its memories, use `withMemories` (`Examples/Rv32/Closed.lean`): then only the devices stay visible.
- `onePass` on 3900 cells takes the kernel minutes: keep the check in a file of its own.  Check that a run did not hit a time limit
  before you believe it.

### A faster clock for a netlist that is proved

Do not prove the new netlist from the start.  Example: `Dual/Fast.lean` and `Dual/Same.lean`.

- Keep the registers and the cycles.  Write a second list of lines with the old lines that stay (`Line.without changed old`) and
  the new ones, and prove `(∀ l ∈ new, l.At σ σ') → ∀ l ∈ old, l.At σ σ'`.  `Line.of_without` leaves only the changed lines as goals.
- A change of the registers or of the cycles needs a new proof.  First look for what the clock can gain without one.
- Measure before you prove: about 24 placements, because medians of 6 or 12 differ by up to 2 % for the same netlist.  Compare with the *old*
  netlist in the *same* flow; a better mapper flow alone can look like better logic.
- Drop every change that gains nothing by itself.  It costs a proof.
- What helped: the latest signal goes into the last gate; compute both cases before; share a memory port between equal reads;
  stage a comparison.  See `notes/methods.md`, section 13.

### Down to the parts of an ECP5

Let Yosys map the netlist, and let the kernel compare (`Ecp5/`).  Example: `Examples/RunningTotalMapped.lean`; for a processor, `measure/map.sh` does steps 1 to 3.

1. Map the proved netlist alone, without its block memories, and run `setundef -init -zero` before: otherwise Yosys can start a register
   at 1 that is 0 in the proof.
2. `cells.py` writes the parts (`.cells`), `question.lean` what has to be found (add the design to its list), and `find.py` the proof (`.proof`).
   It must print `not equal: 0`.
3. `ecp5_netlist mapped from "file" of rtl` gives `mapped.checked`.  Then use `equivalent`, or `mapped.checked.refines` for a `circuit`.
4. Also check `mapped.clockedBy`, and `mapped.runs` (there are executions; use `Netlist.runs_of_quick` for a big netlist).  `Checked` does not say either.

- If a `sweep` theorem fails, the proof file is wrong, not the netlist: check each step in Python first, it is much faster.
- If `find.py` cannot do a wide cone, map again with another wire delay (`abc9 -W`): another cut is often easier.
- Measure and test the netlist that is proved (`Netlist.file`), not another run of the mapper.
- For places and wires, and a proof about the routed chip: the skill `ecp5-place-route`.

## Checks before you report

1. `#print axioms rtl_lowers` prints only `propext`, `Classical.choice`, `Quot.sound`.
   No `sorry`, `native_decide` or `bv_decide`.
2. The statement is exactly `Lowers design.toModule design.matrix rtl pins`, with the
   given `design` and `pins`.
3. If `grind` ends with a "(kernel) application type mismatch" about `decide (1#1 = 1)`,
   that is a bug of `grind` in Lean 4.34.1. Prove the step for a variable `p : Prop` in
   place of `c = 1#1`, by `split <;> simp`.
4. Run Lean with a time limit (`timeout 60 lake env lean File.lean`). A proof that takes
   longer needs to be split, not a longer limit.

Report: the registers and gates, the order inside a cycle, which rules can fire in the
same cycle, and anything you assumed.

## What the theorem does not say

- Nothing about speed: latency, throughput, clock period or area.
- Progress of a port assumes that every output is taken from some point on, and for
  inputs also that every input is offered.
- `valid` may drop before `ready` comes, unless you prove `Steady`.
