"""resets.py MAPPED.json: stops if a register has a reset that comes from a gate.  place.cc and route.cc do not know these wires: nextpnr would add them at the end, take wires of
other nets for them, and route a large part of the chip again.  Remedy: `dffunmap -srst-only` in Yosys before `map_ffs` and before `map_luts`."""
import json, sys
m = max(json.load(open(sys.argv[1]))['modules'].values(), key=lambda v: len(v.get('cells', {})))['cells']
bad = [n for n, c in m.items() if c['type'] == 'TRELLIS_FF' and isinstance((c['connections'].get('LSR') or ['0'])[0], int)]
if bad: sys.exit(f'{len(bad)} registers have a reset from a gate, such as {bad[0]}: use dffunmap -srst-only in Yosys')
