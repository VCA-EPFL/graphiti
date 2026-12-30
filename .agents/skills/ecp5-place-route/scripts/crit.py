"""crit.py NAME NAMES.json [N=15] [PATTERN] [ALL]: after `finish`, in the folder of the design: the slowest routed paths, one for each pair of words (ALL: each one).
In front: the path as routed, with the best possible wires for these places, and its gates alone, in ps.  Then each wire: routed / best possible, and its readers.
Routed much slower than possible: detours, `eco` helps.  Possible is already too slow: move the cells.  Gates alone take most of the time: change the logic."""
import collections, re, sys
import audit, floorplan as F
from netlist import Netlist
sys.setrecursionlimit(100000); n, names = sys.argv[1:3]; many = int((sys.argv[3:] or [15])[0]); R = re.compile((sys.argv[4:] or [''])[0]); every = len(sys.argv) > 5
N, d, src, A = audit.honest(n + '.done.json', n + '.done.sdf', full=True)
c = F.Chip(names, 'mapped.json', n + '.json', n + '.net'); low = F.fastest(c, F.fabric('fabric.txt')[0], 'best.bin')
M = Netlist(n + '.json', 'first.sdf', n + '.done.json'); at = {}
for b in M.nets:
    for q, r in M.snk[b]:
        if r not in ('CLK', 'CLKA', 'CLKB', 'WCK', 'LSR', 'CLKI', 'CLK0'): at[q, r] = len(at)
assert len(at) == len(c.ins); best = lambda i: 0 if i not in at or c.inside(at[i]) else low(at[i])
place = lambda q: tuple(map(int, re.match(r'X(\d+)/Y(\d+)', N.cells[q]['attributes']['NEXTPNR_BEL']).groups())); readers = collections.Counter(src.values())
word = {c.names[o[0]]: c.label(k) for k, o in enumerate(c.outs)}; label = lambda q: re.sub(r'\$|core\.|_TRELLIS_FF.*|_PFUMX.*', '', word.get(q, q) if N.cells[q]['type'] == 'TRELLIS_FF' else q)[-20:]
ends = sorted(((A(src[i])[0] + d.get(i, 0) + s, i) for i, s in N.setup.items() if i in src), reverse=True); seen = set()
for t, i in ends:
    out = []; j = i; wires = fastest = 0
    while j in src:
        o = src[j]; r, m = d.get(j, 0), best(j); wires += r; fastest += m
        if r or place(o[0]) != place(j[0]): out.append('%s(%d,%d) -%.0f/%.0f x%d->' % (label(o[0]), *place(o[0]), r, m, readers[o]))
        k = A(o)[1]
        if k is None: break
        j = o[0], k
    key = re.sub(r'[\d.\[\]=~]+', '', label(i[0]) + label(o[0])); line = f'{t:.0f} {t - wires + fastest:.0f} {t - wires:.0f} | ' + ' '.join(out[::-1]) + ' %s(%d,%d)' % (label(i[0]), *place(i[0]))
    if R.search(line) and (every or key not in seen): print(line); many -= 1
    seen.add(key)
    if not many: break
top = ends[0][0]; print('ends within 50, 100, 200 ps of the slowest:', *(sum(t > top - k for t, _ in ends) for k in (50, 100, 200)))
