"""direct.py PLACED.json OUT.json: registers directly behind a multiplexer.
nextpnr feeds the register behind a PFUMX or L6MUX21 over the pin M: one more wire, about 0.5 ns.  The slice has a way without a wire: the output of the multiplexer leaves through the wire F of its
place, and that is the input DI of the register of the same place.  Here each such register goes there; one that was in the way goes to the next free place."""
import collections, json, re, sys

def main(placed, out):
    doc = json.load(open(placed)); C = next(iter(doc['modules'].values()))['cells']; drv = {}; at = {}; combs = {}
    def spot(c): x, y, s, n = re.fullmatch(r'X(\d+)/Y(\d+)/SLICE([A-D]).*?(\d)', c['attributes']['NEXTPNR_BEL']).groups(); return int(x), int(y), 2 * 'ABCD'.index(s) + int(n)
    def put(c, p): c['attributes']['NEXTPNR_BEL'] = f"X{p[0]}/Y{p[1]}/SLICE{'ABCD'[p[2] // 2]}.{re.sub('[0-9]+$', '', c['attributes']['NEXTPNR_BEL'].split('/')[2][7:])}{p[2] % 2}"; at[p] = c
    users = collections.Counter(b for c in C.values() for p, l in c['connections'].items() if c['port_directions'][p] != 'output' and p not in ('F1', 'FXA', 'FXB') for b in l)
    for n, c in C.items():
        for p, b in c['connections'].items():
            if b and c['port_directions'][p] == 'output': drv[b[0]] = c, p
        if c['type'] == 'TRELLIS_FF': at[spot(c)] = c
        if c['type'] == 'TRELLIS_COMB': combs[spot(c)] = c
    same = lambda c: (tuple(c['connections'].get('CE') or ()), tuple(c['connections'].get('LSR') or ()), tuple(c['connections'].get('CLK') or ()), *(c['parameters'].get(k) for k in ('CEMUX', 'LSRMUX', 'CLKMUX', 'SRMODE', 'GSR')))
    want = {}; taken = {}
    for n, c in C.items():
        b = c['connections'].get('M') if c['type'] == 'TRELLIS_FF' else None
        if not b or b[0] not in drv: continue
        d, p = drv[b[0]]
        if d['type'] != 'TRELLIS_COMB' or p not in ('OFX', 'F'): continue
        if any(users[b] for o in ('F', 'OFX') if o != p for b in d['connections'].get(o) or ()): continue      # the wire F is for the other output
        q = spot(d)
        if q in taken or (q in at and at[q]['connections'].get('DI')): continue      # two registers behind one gate: the second one stays
        o = next((o for o in (taken.get((*q[:2], q[2] ^ 1)), at.get((*q[:2], q[2] ^ 1))) if o is not None and (o['connections'].get('DI') or id(o) in want)), None)
        if o is not None and same(o) != same(c): continue                            # one enable for each slice
        taken[q] = c; want[id(c)] = q
    for c in taken.values(): del at[spot(c)]
    homeless = []
    for q in taken:
        for z in (q[2], q[2] ^ 1):                                                    # the place itself, and the other register of the slice if its enable differs
            o = at.get((*q[:2], z))
            if o is not None and (z == q[2] or same(o) != same(taken[q])):
                if o['connections'].get('DI'): sys.exit('a register behind a table is in the way')
                homeless.append(o); del at[*q[:2], z]
    for q, c in taken.items():
        o = at.get((*q[:2], q[2] ^ 1)); assert o is None or same(o) == same(c), 'two enables in one slice'
        put(c, q); c['connections']['DI'] = c['connections'].pop('M'); c['port_directions']['DI'] = 'input'; c['connections']['M'] = []; c['parameters']['SD'] = '1 '
    for c in homeless:
        x, y, _ = spot(c); done = False
        for r in range(1, 40):
            for dx in range(-r, r + 1):
                for dy in {r - abs(dx), abs(dx) - r}:
                    for z in range(8):
                        p = x + dx, y + dy, z; o = at.get((*p[:2], z ^ 1)); k = combs.get(p)
                        if p in at or not any((*p[:2], w) in combs for w in range(8)) or (o is not None and same(o) != same(c)) or (k and k['connections'].get('M')): continue
                        put(c, p); done = True; break
                    if done: break
                if done: break
            if done: break
        assert done
    json.dump(doc, open(out, 'w')); print(len(taken), 'registers are now behind their gate without a wire;', len(homeless), 'others had to move')

if __name__ == '__main__': main(*sys.argv[1:])
