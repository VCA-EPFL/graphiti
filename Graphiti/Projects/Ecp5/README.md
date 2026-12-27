# A model of the ECP5

The goal is to prove that a design is still correct after it was placed and routed.  The chip is one fixed circuit, and a design is only the setting
of its parts.  Placing and routing then need no trust: the result is read back as a netlist.

```
lake build Graphiti.Projects.Ecp5.Example
```

| File | Contents |
|---|---|
| `Wire.lean` | numbers for the wires of the chip; delays; a multiplexer that is set is an equality in cycles, and a delay in time |
| `Route.lean` | from a wire back to what drives it, through any number of multiplexers |
| `Slice.lean` | **assumption**: what a slice computes (two tables, their carry, two registers) |
| `Plc2.lean` | **assumption**: the multiplexers of a logic tile, written by `plc2.py` from the database of Project Trellis |
| `Tile.lean` | a tile and its border |
| `Config.lean` | the text that nextpnr writes, as settings of a tile |
| `Example.lean` | one tile of an accumulator of 8 bits, placed and routed by nextpnr |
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
- **A connection that the chip does not have is an error** (`Text.tile` is `none`).

## What is assumed

`Slice.lean`, `Plc2.lean`, `idle`, the delays, and that `ecppack` writes the bits that the text says.  The database is the result of experiments, not of a
document of Lattice.  Its delays are fitted to measurements (for `q_to_span0vt` the three values go down from the first to the last).

## What is missing

- the tiles that are not logic (clocks, block memories, pins), and slices used as memories;
- the chip: many tiles together, and the comparison with the mapped netlist;
- all registers must have the same clock: the meaning in cycles does not look at clock wires;
- speed: the kernel needs up to 2.7 s for the text of one tile, nearly all of it for comparing names.  Numbers will be needed for a processor (1799 logic tiles).
