# A model of the ECP5

The goal is to prove that a design is still correct after it was placed and routed.  The chip is one fixed circuit, and a design is only the setting
of its parts.  Placing and routing then need no trust: the result is read back as a netlist.

```
lake build Graphiti.Projects.Ecp5.Example.Accumulator
```

`Example/Accumulator.lean` does this for a small design, `s <= s + a` with 8 bits: `accumulates` says that the pads of the placed and routed chip
do exactly that, in each run.

| File | Contents |
|---|---|
| `Name.lean`, `Mux.lean` | names as numbers; how a text sets multiplexers; search trees |
| `Wire.lean` | numbers for the wires of the chip; delays; a multiplexer that is set is an equality in cycles, and a delay in time |
| `Route.lean` | from a wire back to what drives it, through any number of multiplexers |
| `Slice.lean` | **assumption**: what a slice computes (two tables, their carry or two small memories, two registers) |
| `Database/` | **assumption**: the multiplexers of all tiles, written by `database.py` from the database of Project Trellis |
| `Tile.lean` | a logic tile and its border |
| `Config.lean` | the text that nextpnr writes, as settings of a tile |
| `Rename.lean` | a cell does the same on wires with the same values |
| `Chip.lean` | the circuit of a whole text: logic, interconnect, pads and clocks; the same circuit without its routing; the check of the clocks |
| `Example/` | an accumulator of 8 bits: its text, one of its tiles in cycles and in time, and the whole chip in cycles |
| `test/config.py` | writes the text of nextpnr as a Lean file |
| `test/slices.sh` | compares `Slice.lean` with the models of Yosys, on random settings |

## Choices

- **Two meanings for one circuit.**  A tile is a list of cells of `YosysModule`, so it has the meaning in cycles of `JsonSemantics.lean` and the one in time of
  `TimedJson.lean`.  `TimedJson.lean` connects the two for a circuit that passes its timing check, and `CombStreamBridge.lean` connects the second to
  the gates and flip-flops of `CombinationalStream.lean`.
- **The setting is in the label of a node**, not an input of the circuit: the inputs that a multiplexer does not take are gone.
- **Hierarchy.**  `Tile.border_cycles` and `Tile.border_time` are proved once, for all settings and all places: from outside, a tile is its slices, and one
  arc for each wire that a slice reads or that leaves the tile.
- **Delays are an assumption**, a smallest and a largest one for each wire, and never part of the circuit.
- **What is not described has any value**: a wire that nothing drives, a register with an unusual setting, a mode that is missing.  A design that needs it cannot be proved.
- **One exception** (`idle`): the reset of a slice reads 0 when nothing drives it.  nextpnr leaves it like this for every register without reset.
- **A connection that the chip does not have is an error** (`Text.tile` is `none`), and so is one in a tile that is not described.
- **Clocks are checked, not modelled in cycles.**  The meaning in cycles does not look at the clock of a register.  So `Circuit.ClockedBy` follows each clock back
  through the clock network, and asks that all are the same pad, with the same edge.
- **A pad has three wires**: what comes in, what the chip wants to drive, and whether it is off.
- **Names are numbers** (`n!"A0"`).  To compare two strings, the kernel makes lists of characters and bytes; this was nearly all of its time.

## What is assumed

`Slice.lean`, `Database/`, `idle`, the delays, that a constant `0` for a clock or a reset of an interconnect tile is a 1 (`ties`: this is how nextpnr writes it), that
`test/config.py` copies the text, and that `ecppack` writes the bits that the text says.  The database is the result of experiments, not of a
document of Lattice.  Its delays are fitted to measurements (for `q_to_span0vt` the three values go down from the first to the last).

## What is missing

- block memories, multipliers, PLLs, and registers in the pads;
- the comparison with a mapped netlist, for designs that are too large to be understood wire by wire;
- the whole chip in time, with the differences between the clocks of the registers;
- a circuit with a loop of tables may have no run at all, and then each theorem about its runs is true.  Nothing here checks that there is none.
