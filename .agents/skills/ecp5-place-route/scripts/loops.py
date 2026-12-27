"""loops.py NAMES.json MAPPED.json PLACED.json NET MHZ [WIRE=500]: which paths between registers do not fit into the period, when each wire takes WIRE ps?

No placement can repair these: they need fewer gates, or a register.  For each pair of register words: the time, the wires (levels) and the gates.
500 ps is a wire of a good placement of a design with 1000 tiles; 330 is the best that one can hope for.  Wires inside a slice are free."""
import collections, re, sys
from floorplan import BLOCK, Chip

def family(w): return re.sub(r'(?<=[a-zA-Z])\d+$|^[ABC][01](?=\.)|^q\d(?=\.)', '*', w)  # A0.keep, B1.keep: *.keep

def main(names, mapped, placed, net, mhz, wire=500):
    c = Chip(names, mapped, placed, net); period, wire = 1e6 / float(mhz), float(wire); d = [0 if c.inside(i) else wire for i in range(len(c.ins))]
    begin = lambda o: c.register.get(c.outs[o][0]) or (('memory',) if c.cells[c.outs[o][0]][0] == BLOCK else ('small memory',)); starts = collections.defaultdict(list)
    for o, p in enumerate(c.outs):
        if p[1] >= 0: starts[family(begin(o)[0])].append(o)
    worst = {}
    for a, l in starts.items():
        at = {o: (c.outs[o][1], 0) for o in l}
        for o in c.order:
            for i, k in c.into[o]:
                q = at.get(c.ins[i][1])
                if q and q[0] + d[i] + k > at.get(o, (-1,))[0]: at[o] = q[0] + d[i] + k, q[1] + (d[i] > 0)
        for i, p in enumerate(c.ins):
            if p[2] >= 0 and p[1] in at:
                t, n = at[p[1]]; r = c.register.get(p[0]) or (('memory',) if c.cells[p[0]][0] == BLOCK else ('small memory',)); t, n = t + d[i] + p[2], n + (d[i] > 0)
                k = a, family(r[0]); worst[k] = max(worst.get(k, (0, 0)), (t, n))
    all_ = max(worst.values())[0]; bad = sorted(((t, n, k) for k, (t, n) in worst.items() if t > period), reverse=True)
    print(f'with {wire:.0f} ps for each wire: {all_:.0f} ps, {1e6/all_:.0f} MHz.  For {mhz} MHz, {len(bad)} of {len(worst)} pairs are too slow ({period:.0f} ps):')
    ends = collections.defaultdict(list)
    for t, n, (a, b) in bad: ends[b].append(f'{a} {t:.0f} ({n} wires, {t-n*wire:.0f} gates)')
    for b, l in ends.items(): print(f'  to {b}: from ' + '; '.join(l[:6]) + (f'; and {len(l)-6} more' if len(l) > 6 else ''))

if __name__ == '__main__': main(*sys.argv[1:])
