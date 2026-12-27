#!/usr/bin/env python3
"""cells.py GATES.json OUT.cells NAMES.json
Writes the netlist of ECP5 parts that Yosys made in the format of Load.lean, and names for its wires, which help to find the proof (find.py).
The parts are in dependency order, registers last.  A value that Yosys leaves open is 0, and each output that is not used has a wire of its own."""
import json, sys
ms = json.load(open(sys.argv[1]))['modules']; m = ms['top'] if 'top' in ms else next(x for x in ms.values() if 'top' in x['attributes'])
num = {'0': 0, '1': 1, 'x': 0}
same = {y: a for c in m['cells'].values() if c['type'] == '$buf' for a, y in zip(c['connections']['A'], c['connections']['Y'])}
def w(b):
    while b in same: b = same[b]
    if b not in num: num[b] = len(num) - 1
    return num[b]
free = 0
parts = []  # letter, words before the wires, inputs, outputs, how to write them
for name, c in m['cells'].items():
    P, C, t = c['parameters'], c['connections'], c['type']
    if t == '$buf' or t.startswith('$specify'): continue
    i = lambda k: w(C[k][0]) if C.get(k) else 0
    def o(k, n=0):
        global free
        l = C.get(k) or []
        if n < len(l) and l[n] not in ('0', '1', 'x'): return w(l[n])
        free += 1
        return w(('free', free))
    v = lambda k: int(P[k], 2)
    if t == 'LUT4': parts.append(('L', [v('INIT')], [i(k) for k in 'ABCD'], [o('Z')], name))
    elif t == 'PFUMX': parts.append(('F', [], [i(k) for k in ('BLUT', 'ALUT', 'C0')], [o('Z')], name))
    elif t == 'L6MUX21': parts.append(('X', [], [i(k) for k in ('D0', 'D1', 'SD')], [o('Z')], name))
    elif t == 'CCU2C':
        assert P['INJECT1_0'] == 'NO' == P['INJECT1_1']
        parts.append(('C', [v('INIT0'), v('INIT1')], [i(k) for k in ('CIN', 'A0', 'B0', 'C0', 'D0', 'A1', 'B1', 'C1', 'D1')], [o(k) for k in ('S0', 'S1', 'COUT')], name))
    elif t == 'TRELLIS_FF':
        assert P['CLKMUX'] == 'CLK' and P.get('LSRMUX', 'LSR') == 'LSR' and P['GSR'] == 'DISABLED' and (i('LSR') == 0 or P['SRMODE'] == 'LSR_OVER_CE'), P
        ce = {'1 ': '1', '1': '1', 'CE': i('CE'), 'INV': f"-{i('CE')}"}[P['CEMUX']]
        parts.append(('R', [int(P['REGSET'] == 'SET'), ce], [i(k) for k in ('CLK', 'LSR', 'DI')], [o('Q')], name))
    elif t == 'TRELLIS_DPR16X4':
        assert P['WCKMUX'] == 'WCK' and P['WREMUX'] == 'WRE', P
        l = lambda k: [w(b) for b in C[k]] + [0] * (4 - len(C[k]))
        parts.append(('D', [int(P['INITVAL'].replace('x', '0'), 2)], [i('WCK'), i('WRE')] + l('WAD') + l('DI') + l('RAD'), [o('DO', k) for k in range(4)], name))
    else: sys.exit(f'{name}: no model of {t}')
by = {x: p for p in parts if p[0] != 'R' for x in p[3]}
out, state = [], {}
for p in parts:
    stack = [(p, False)]
    while stack:
        q, done = stack.pop()
        if done: out.append(q); state[q[4]] = 2; continue
        if q[4] in state:
            assert state[q[4]] == 2 or q[0] == 'R', f'a loop at {q[4]}'
            continue
        state[q[4]] = 1; stack.append((q, True))
        if q[0] != 'R': stack += [(by[x], False) for x in (q[2] if q[0] != 'D' else q[2][-4:]) if x in by and state.get(by[x][4]) != 2]
out.sort(key=lambda p: p[0] == 'R')
with open(sys.argv[2], 'w') as f:
    for n, p in m['ports'].items(): print('P', n, p['direction'], *[w(b) for b in p['bits']], file=f)
    for p in out: print(p[0], *p[1], *p[2], *p[3], file=f)
json.dump(dict(wires={n: [num.get(same.get(b, b), 0) for b in x['bits']] for n, x in m['netnames'].items()}, rams=[p[4] for p in out if p[0] == 'D']), open(sys.argv[3], 'w'))
print(len(num), 'wires', {k: sum(p[0] == k for p in out) for k in 'LFXCRD'})
