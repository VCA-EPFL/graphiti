"""paths.py MAPPED.json NAMES.json MHZ [WIRE=650] [LINES=40]: the slow paths of a mapped design before it is placed; it takes a second.
A wire inside a slice is free, each other one takes WIRE ps.  500 is optimistic, a routed design of 1000 tiles has 650 to 950 on its slow paths: so look at the number of wires first.
A line: ps, wires, ps in gates, the end, and the path back to its start (l: table, p and x: PFUMX and L6MUX21, c: carry; *N: that many inputs)."""
import collections, json, re, sys
mapped, names, mhz = sys.argv[1], sys.argv[2], float(sys.argv[3]); WIRE = int(sys.argv[4]) if len(sys.argv) > 4 else 650; N = int(sys.argv[5]) if len(sys.argv) > 5 else 40
m = max(json.load(open(mapped))['modules'].values(), key=lambda v: len(v.get('cells', {}))); C = m['cells']
name = {int(b): f'{w}[{i}]' for b, (w, i) in json.load(open(names)).items()}
drv = {}; arcs = collections.defaultdict(list); ends = []; start = {}; fan = collections.Counter()
for n, c in C.items():
    k, t = c['connections'], c['type']; g = lambda p: [b for b in k.get(p, []) if isinstance(b, int)]
    for p, bs in k.items():
        if c['port_directions'][p] == 'input': fan.update(b for b in bs if isinstance(b, int))
    if t == 'LUT4': [arcs[g('Z')[0]].append((a, 180, 1)) for p in 'ABCD' for a in g(p)]; [drv.__setitem__(b, t) for b in g('Z')]
    elif t in ('PFUMX', 'L6MUX21'):
        z = g('Z')[0]; drv[z] = t; s = ('BLUT', 'ALUT', 'C0') if t == 'PFUMX' else ('D0', 'D1', 'SD')
        for p in s[:2]: arcs[z] += [(a, 55 if t == 'PFUMX' else 167, 0) for a in g(p)]
        arcs[z] += [(a, 171, 1) for a in g(s[2])]
    elif t == 'CCU2C':
        for q in ('S0', 'S1', 'COUT'):
            for z in g(q):
                drv[z] = t; arcs[z] += [(a, 50 if q == 'COUT' else 211, 0) for a in g('CIN')]
                for p in [x + '0' for x in 'ABCD'] + ([x + '1' for x in 'ABCD'] if q != 'S0' else []): arcs[z] += [(a, 340 if (q == 'COUT') else 180 if p[1] == q[1] else 420, 1) for a in g(p)]
    elif t == 'TRELLIS_DPR16X4':
        for z in g('DO'): drv[z] = t; arcs[z] += [(a, 180, 1) for a in g('RAD')]; start[z] = ('ram', 500)
        for p in ('DI', 'WAD', 'WRE'): ends += [(a, 'small memory', p, 1) for a in g(p)]
    elif t == 'DP16KD':
        for p in k:
            if p[:2] == 'DO': start.update({z: (name.get(z, 'block memory'), 4263) for z in g(p)}); drv.update({z: t for z in g(p)})
            elif p[:3] != 'CLK': ends += [(a, 'block memory', p[:2], 1) for a in g(p)]
    elif t == 'TRELLIS_FF':
        z = g('Q')[0]; start[z] = (name.get(z, '?'), 395); drv[z] = t
        ends += [(a, name.get(z, '?'), 'DI', 0) for a in g('DI')] + [(a, name.get(z, '?'), p, 1) for p in ('CE', 'LSR') for a in g(p)]
sys.setrecursionlimit(10**6); at = {}; prev = {}
def T(b):
    if b in at: return at[b]
    at[b] = (0, 0)
    best = (start[b][1], 0) if b in start else (0, 0)
    for a, d, w in arcs.get(b, []):
        q = T(a)
        if (q[0] + d + w * WIRE, q[1] + w) > best: best = (q[0] + d + w * WIRE, q[1] + w); prev[b] = a
    at[b] = best; return best
fam = lambda s: re.sub(r'\[\d+\]', '', s)
R = []
for b, n, p, w in ends:
    q = T(b)
    if drv.get(b) in ('TRELLIS_FF', 'DP16KD', 'TRELLIS_DPR16X4'): w = 1
    x = 60 if p in ('CE', 'LSR') else 0
    R.append((q[0] + w * WIRE + x, q[1] + w, n, p, b))
R.sort(reverse=True); seen = collections.Counter()
print(f'{len([1 for c in C.values() if c["type"]=="LUT4"])} LUT4, {len([1 for c in C.values() if c["type"]=="TRELLIS_FF"])} FF; slowest {R[0][0]:.0f} ps = {1e6/R[0][0]:.0f} MHz at {WIRE} ps for each wire')
for t, w, n, p, b in R:
    if t < 1e6 / mhz or N == 0: break
    f = fam(n), p in ('CE', 'LSR')
    seen[f] += 1
    if seen[f] > 1: continue
    N -= 1; path = []; c = b
    while c is not None: path.append((name.get(c) or {'LUT4': 'l', 'PFUMX': 'p', 'L6MUX21': 'x', 'CCU2C': 'c'}.get(drv.get(c), '?')) + (f'*{fan[c]}' if fan[c] > 15 else '')); c = prev.get(c)
    s = ' < '.join(path); s = re.sub(r'(?:c < )+c', 'c..', s); print(f'{t:.0f} {w}w {t-w*WIRE:.0f}g {n}.{p}: {s}')
