"""A floorplan by hand.

floorplan.py place PLAN.py NAMES.json MAPPED.json PLACED.json NET FABRIC OUT.pos    every cell at the place that the plan gives it, or as near as possible
floorplan.py slow  NAMES.json MAPPED.json PLACED.json NET FABRIC BEST [HOW MANY]    the slowest path to each word of registers, with the best possible wires
floorplan.py map   PLAN.py NAMES.json MAPPED.json PLACED.json NET                   a picture

NAMES: {net of MAPPED: [word, bit]}, at least for the registers.  NET: what netlist.py writes for PLACED.  The plan is a Python file about `Group`s: cells that have to stay together (a
carry chain, a wide multiplexer, a small memory, a table with its register).  It has:
- `place(g)`: (x, y), or None: then the group goes to the middle of what it is connected to.
- `first(g)`: a number.  Groups with a larger one choose their place first; equal ones by how slow their paths are.
- `CROWD`: how many inputs a tile may have.  With more than about 24 the router has to take detours.
- `letter(g)`: for the picture."""
import collections, importlib.util, json, mmap, re, struct, sys
LUT, FF, WRITE, BLOCK, PAD = range(5)

def fabric(name):
    t = open(name).read().split(); n = int(t[0]); wires = t[1:1 + n]; k = 2 + n + 9 * int(t[1 + n]); tiles = map(int, t[k + 1:])
    return wires, {(x, y): kind for x, y, kind in zip(tiles, tiles, tiles)}

class Output:  # of a cell: `inputs` it drives, the registers (word, bit) that it depends on (`sources`) and that depend on it (`reaches`)
    def __init__(s, chip, i): s.chip, s.i = chip, i
    sources = property(lambda s: s.chip.sources[s.i]); reaches = property(lambda s: s.chip.reaches[s.i])
    inputs = property(lambda s: len(s.chip.sinks[s.i])); label = property(lambda s: s.chip.label(s.i))
    into_register = property(lambda s: any(s.chip.cells[s.chip.ins[i][0]][0] == FF for i in s.chip.sinks[s.i]))

class Group:
    def __init__(s, chip, cells):
        s.cells = cells; s.kinds = {chip.cells[c][0] for c in cells}; s.x, s.y = chip.cells[cells[0]][1:3]
        s.registers = [chip.register[c] for c in cells if chip.register.get(c)]; s.names = [chip.names[c] for c in cells]
        s.carry = any(chip.json[c]['parameters'].get('MODE') == 'CCU2' for c in cells); s.outputs = [Output(chip, o) for c in cells for o in chip.outputs[c]]
        s.sources = set().union(*(o.sources for o in s.outputs)); s.reaches = set().union(*(o.reaches for o in s.outputs)); s.slack = 0

class Chip:
    def __init__(s, names, mapped, placed, net):
        known = {int(k): tuple(v) for k, v in json.load(open(names)).items()}
        m = next(iter(json.load(open(placed))['modules'].values()))['cells']; s.names = list(m); s.json = list(m.values())
        t = iter(open(net).read().split()); n = lambda: int(next(t)); rows = lambda f: (next(t), [f() for _ in range(n())])[1]
        s.sites = rows(lambda: (n(), n(), n())); s.cells = rows(lambda: [n() for _ in range(7)]); s.outs = rows(lambda: (n(), n(), n(), n(), next(t)))
        s.ins = rows(lambda: (n(), n(), n(), n(), n(), n(), next(t), next(t), n())); arcs = rows(lambda: (n(), n(), n())); next(t); of = [n() for _ in s.cells]
        s.sinks, s.into, s.after, s.outputs, s.inputs = (collections.defaultdict(list) for _ in range(5))
        for i, p in enumerate(s.ins): s.sinks[p[1]].append(i); s.inputs[p[0]].append(i)
        for a, b, d in arcs: s.into[b].append((a, d)); s.after[a].append((b, d))
        for o, p in enumerate(s.outs): s.outputs[p[0]].append(o)
        left = {o: len(s.into[o]) for o in range(len(s.outs))}; s.order = [o for o in left if not left[o]]
        for o in s.order:
            for i in s.sinks[o]:
                for b, _ in s.after[i]:
                    left[b] -= 1
                    if not left[b]: s.order.append(b)
        s.name_nets(known, mapped, m); s.ends()
        g = collections.defaultdict(list)
        for c, k in enumerate(of): g[k].append(c)
        s.groups = {k: Group(s, l) for k, l in g.items()}; s.of = of

    def name_nets(s, known, mapped, m):  # a net of the mapped netlist and one of nextpnr are the same if they are at the same pins
        vote = collections.defaultdict(collections.Counter); old = max(json.load(open(mapped))['modules'].values(), key=lambda v: len(v.get('cells', {})))['cells']
        def pair(new, bits):
            if new and bits: vote[new[0]][bits] += 1
        for n, c in old.items():
            con = c['connections']
            if c['type'] == 'CCU2C':
                for k in '01':
                    q = m[f'{n}$CCU2_COMB{k}']['connections']
                    for a, b in ((f'S{k}', 'F'), *((x + k, x) for x in 'ABCD')): pair(q.get(b), con.get(a, [0])[0])
            elif c['type'] == 'TRELLIS_DPR16X4':
                for k in range(4): pair(m[f'{n}$DPRAM_COMB{k}']['connections'].get('F'), con['DO'][k])
            elif n in m:
                for p, b in con.items():
                    if p != 'CLK': pair(m[n]['connections'].get({'Z': 'F'}.get(p, p)), b[0])
        s.known = {b: known.get(v.most_common(1)[0][0]) for b, v in vote.items()}
        used = {b[0] for c in s.json for p, b in c['connections'].items() if b and c['port_directions'][p] != 'output'}
        s.net = [b[0] for c in s.json for p, b in c['connections'].items() if b and c['port_directions'][p] == 'output' and b[0] in used]
        s.register = {c: s.known.get(q[0]) or ('?', c) for c, j in enumerate(s.json) if s.cells[c][0] == FF for q in [j['connections'].get('Q')] if q}
    def label(s, o): v = s.known.get(s.net[o]); return f'{v[0]}[{v[1]}]' if v else s.names[s.outs[o][0]]
    def ends(s):
        s.reaches, s.sources = [set() for _ in s.outs], [set() for _ in s.outs]
        big = {BLOCK: 'memory', PAD: 'pad', WRITE: 'write', LUT: 'write', FF: '?'}
        for o in reversed(s.order):
            for i in s.sinks[o]:
                c = s.ins[i][0]; k = s.cells[c][0]
                if s.ins[i][2] >= 0 or k == PAD: s.reaches[o].add(s.register.get(c) or (big[k], 0))
                for b, _ in s.after[i]: s.reaches[o] |= s.reaches[b]
        for o in s.order:
            c = s.outs[o][0]; k = s.cells[c][0]
            if k != LUT: s.sources[o] = {s.register.get(c) or (big[k], 0)}
            for i, _ in s.into[o]: s.sources[o] |= s.sources[s.ins[i][1]]

    # ---- time
    def times(s, d):
        arrive, rest = [-1e9] * len(s.outs), [-1e9] * len(s.outs)
        for o in s.order: arrive[o] = max([s.outs[o][1] if s.outs[o][1] >= 0 else -1e9] + [arrive[s.ins[i][1]] + d[i] + k for i, k in s.into[o]])
        s.end = lambda i: max([s.ins[i][2] if s.ins[i][2] >= 0 else -1e9] + [k + rest[b] for b, k in s.after[i]])
        for o in reversed(s.order): rest[o] = max([s.end(i) + d[i] for i in s.sinks[o]], default=-1e9)
        s.arrive, s.rest, s.d = arrive, rest, d; return max(a + r for a, r in zip(arrive, rest))
    def inside(s, i): c, o, _, fixed, x, _, w, *_ = s.ins[i]; return fixed or x < 0 or s.outs[o][2] < 0 or w[0] == 'F' or w[:2] == 'DI' or PAD in (s.cells[c][0], s.cells[s.outs[o][0]][0])
    def path(s, i):
        p = []
        while True:
            o = s.ins[i][1]; p.append(i); b = max([(s.arrive[s.ins[j][1]] + s.d[j] + k, j) for j, k in s.into[o]], default=(-1e9, 0))
            if s.outs[o][1] >= b[0]: return p[::-1]
            i = b[1]

def place(chip, plan, tiles, out):
    all_ = [g for g in chip.groups.values()]; T = chip.times([0 if chip.inside(i) else 330 + 12 * min(20, len(chip.sinks[p[1]])) for i, p in enumerate(chip.ins)])
    pull = collections.defaultdict(list)
    for i, p in enumerate(chip.ins):
        a, b = chip.groups[chip.of[chip.outs[p[1]][0]]], chip.groups[chip.of[p[0]]]; t = (chip.arrive[p[1]] + chip.d[i] + chip.end(i)) / T; a.slack, b.slack = max(a.slack, t), max(b.slack, t)
        if a is not b and not p[3]: w = max(.02, t) ** 6 / len(chip.sinks[p[1]]) ** .5; pull[a].append((b, w)); pull[b].append((a, w))
    at = {}; loose = []
    for g in all_:
        q = (g.x, g.y) if PAD in g.kinds else plan.place(g)
        if q: at[g] = q
        else: loose.append(g)
    print(len(all_) - len(loose), 'groups have a place in the plan,', len(loose), 'go to the middle of what they are connected to')
    for _ in range(200):
        for g in loose:
            l = [(at[b], w * (.02 if PAD in b.kinds else 1)) for b, w in pull[g] if b in at]
            if l: s = sum(w for _, w in l); at[g] = tuple(sum(p[k] * w for p, w in l) / s for k in (0, 1))
    C = chip.cells; used = {}; load = collections.Counter(); pins = [sum(not chip.inside(i) for i in chip.inputs[c]) for c in range(len(C))]
    def fits(l, dx, dy, dz, crowd):
        add = collections.Counter()
        for c in l:
            k, x, y, z, enable, m, _ = C[c]; x += dx; y += dy; z += dz
            if tiles.get((x, y)) != 1 or not 0 <= z < 8 or (x, y, k, z) in used: return False
            add[x, y] += pins[c]; o = used.get((x, y, 1, z ^ 1)); q = used.get((x, y, 1 - k, z)) if k < 2 else None
            if k == FF and o is not None and o not in l and C[o][4] != enable: return False   # one enable for each slice
            if q is not None and q not in l and m and C[q][5]: return False                 # one user of the input M
        return all(load[t] + v <= crowd or not load[t] for t, v in add.items())
    near = sorted(((x, y) for x in range(-40, 41) for y in range(-30, 31)), key=lambda q: abs(q[0]) + 1.5 * abs(q[1]) + (.4 if q[0] and q[1] else 0))  # along a row is faster
    def turns(l):  # other slices of the tile
        zs = [C[c][3] for c in l]; low, wide = min(zs), max(zs) - min(zs)
        if len({(C[c][1], C[c][2]) for c in l}) > 1 or any(C[c][6] or C[c][0] == WRITE for c in l): return [0]
        return [z - low for z in range(8)] if not wide else [z - low for z in (0, 2, 4, 6)] if wide == 1 and low % 2 == 0 else [0, 4] if max(zs) < 4 else [0, -4] if low >= 4 else [0]
    moved = 0; sites = {(x, y): z for x, y, z in chip.sites}
    for g in sorted(at, key=lambda g: -plan.first(g) - g.slack):
        l = g.cells; X, Y = at[g]
        if PAD in g.kinds: continue
        if BLOCK in g.kinds: C[l[0]][1:4] = [X, Y, sites[X, Y]]; continue
        bx, by = round(X - sum(C[c][1] for c in l) / len(l)), round(Y - sum(C[c][2] for c in l) / len(l)); tz = turns(l)
        x, y, z = next((x, y, z) for crowd in (plan.CROWD, plan.CROWD + 6, 99) for x, y in near for z in tz if fits(l, bx + x, by + y, z, crowd)); moved += abs(x) + abs(y)
        for c in l: C[c][1] += bx + x; C[c][2] += by + y; C[c][3] += z; used[tuple(C[c][i] for i in (1, 2, 0, 3))] = c; load[C[c][1], C[c][2]] += pins[c]
    print(f'{moved / len(at):.2f} tiles from the plan, on average')
    open(out, 'w').writelines('%d %d %d %d\n' % tuple(c[:4]) for c in C)

def fastest(chip, wires, best):
    "the time of the best wire for each input, for these places"
    f = open(best, 'rb'); m = mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ); nt = struct.unpack_from('i', m)[0]; table = {m[8 + 8 * i:16 + 8 * i].rstrip(b'\0').decode(): i for i in range(nt)}; wid = {w: i for i, w in enumerate(wires)}
    def low(i):
        if chip.inside(i): return 0
        _, o, _, _, x, y, _, t, _ = chip.ins[i]; _, _, ox, oy, w = chip.outs[o]; dx, dy = ox - x, oy - y; far = 300 + 40 * (abs(dx) + abs(dy))
        if t not in table or max(abs(dx), abs(dy)) > 20: return far
        v = struct.unpack_from('f', m, 8 + 8 * nt + 4 * (((table[t] * len(wires) + wid[w]) * 41 + dy + 20) * 41 + dx + 20))[0]; return 1.08 * v + 4 * min(12, len(chip.sinks[o])) if v < 9000 else far
    return low

def slow(chip, wires, best, many):
    low = fastest(chip, wires, best)
    T = chip.times([low(i) for i in range(len(chip.ins))]); words = collections.defaultdict(list); print(f'{T:.0f} ps')
    for i, p in enumerate(chip.ins):
        if p[2] >= 0: words[chip.register.get(p[0], ('memory' if chip.cells[p[0]][0] == BLOCK else 'write',))[0]].append((chip.arrive[p[1]] + chip.d[i] + p[2], i))
    for w, l in sorted(words.items(), key=lambda q: -max(q[1])[0])[:many]:
        t, i = max(l); s = ''
        for k in chip.path(i):
            o = chip.ins[k][1]; c = chip.cells[chip.outs[o][0]]
            if chip.d[k] or 'CCU2' not in chip.names[chip.outs[o][0]]: s += f'{chip.label(o)} ({c[1]},{c[2]}) -{chip.d[k]:.0f}-> '
        c = chip.cells[chip.ins[i][0]]; print(f'{t:.0f} {sum(q[0] > T - 500 for q in l)} of {len(l)}: {s}{w} ({c[1]},{c[2]})')

def picture(chip, plan):
    t = collections.defaultdict(collections.Counter)
    for g in chip.groups.values():
        for c in g.cells:
            if chip.cells[c][0] < BLOCK: t[tuple(chip.cells[c][1:3])][plan.letter(g)] += 1
            elif chip.cells[c][0] == BLOCK: t[tuple(chip.cells[c][1:3])]['M'] = 99
    xs, ys = [x for x, _ in t], [y for _, y in t]; print('columns from', min(xs))
    for y in sorted(set(ys)): print(f'{y:3d} ' + ''.join(t[x, y].most_common(1)[0][0] if (x, y) in t else ' ' for x in range(min(xs), max(xs) + 1)).rstrip())

if __name__ == '__main__':
    a = sys.argv[1:]; what = a.pop(0) if a else ''; plan = None
    if what in ('place', 'map'): sp = importlib.util.spec_from_file_location('plan', a.pop(0)); plan = importlib.util.module_from_spec(sp); sp.loader.exec_module(plan)
    if what == 'place' and len(a) == 6: place(Chip(*a[:4]), plan, fabric(a[4])[1], a[5])
    elif what == 'slow' and len(a) in (6, 7): slow(Chip(*a[:4]), fabric(a[4])[0], a[5], int(a[6]) if len(a) > 6 else 15)
    elif what == 'map' and len(a) == 4: picture(Chip(*a), plan)
    else: raise SystemExit(__doc__)
