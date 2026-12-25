# slices.py IN.json OUT.json
#   Puts parts of a netlist into slices of the ECP5: two LUT4 and a PFUMX give 5 inputs, two slices and an L6MUX21 give 6.
#   - The bits listed in "tables" of IN become one table each, of at most 6 inputs.
#   - Choices out of 4 and 8 words become slices.
#   Not proved: test the result.
import collections, itertools, json, sys

j = json.load(open(sys.argv[1])); hints = json.load(open(sys.argv[3])) if len(sys.argv) > 3 else j
m = j['modules']['top']; C = m['cells']

# Wires with two names.
alias = {}
for n, c in list(C.items()):
    if c['type'] == '$pos': alias.update(zip(c['connections']['Y'], c['connections']['A'])); del C[n]
def real(b):
    while b in alias: b = alias[b]
    return b
for c in C.values(): c['connections'] = {p: [real(b) for b in k] for p, k in c['connections'].items()}
for p in m['ports'].values(): p['bits'] = [real(b) for b in p['bits']]

readers = collections.Counter(); drv = {}
for n, c in C.items():
    for p, k in c['connections'].items():
        for i, b in enumerate(k):
            if c['port_directions'][p] == 'output': drv[b] = (n, i)
            else: readers[b] += 1
for p in m['ports'].values(): readers.update(p['bits'] if p['direction'] == 'output' else [])
fresh = itertools.count(max(b for c in C.values() for k in c['connections'].values() for b in k if isinstance(b, int)) + 1).__next__
def add(n, t, par, ins, out, z):
    C[n] = dict(hide_name=1, type=t, parameters=par, attributes={}, port_directions={**{p: 'input' for p in ins}, out: 'output'}, connections={**{p: [b] for p, b in ins.items()}, out: [z]})
def table(t, z, init, ins): add(f'$l{z}', t, {'INIT': init}, dict(zip('ABCD', ins + ['0'] * (4 - len(ins)))), 'Z', z)
def pfumx(z, low, high, s): add(f'$p{z}', 'PFUMX', {}, dict(BLUT=low, ALUT=high, C0=s), 'Z', z)
def l6mux(z, low, high, s): add(f'$m{z}', 'L6MUX21', {}, dict(D0=low, D1=high, SD=s), 'Z', z)

# ---- One table for each listed bit ----
net = {}
for k, v in m['netnames'].items():
    if k.startswith('N_'): _, a, i = k.split('_'); net[int(a) + int(i)] = real(v['bits'][0])
borders = {b for b in net.values() if isinstance(b, int)} - {net.get(k) for k in hints.get('late', [])}  # a table stops at a bit with a name
STATE = ('$dff', '$dffe', '$mem_v2'); START = STATE + ('$add',)

def inputs(b):
    "the bits that the gate of b reads, for b alone"
    n, i = drv[b]; c = C[n]; t = c['type']
    if t in START: return []
    return [x for p, k in c['connections'].items() if p != 'Y' for x in (k if t in ('$eq', '$reduce_and', '$reduce_or') or p == 'S' else [k[i]])]
def leaves(b, borders, top=True):
    if not isinstance(b, int): return []
    if b in borders and not top or b not in drv or C[drv[b][0]]['type'] in START: return [b]
    return list(dict.fromkeys(y for x in inputs(b) for y in leaves(x, borders, False)))
def value(b, env):
    if not isinstance(b, int): return b == '1'
    if b in env: return env[b]
    n, i = drv[b]; k = C[n]['connections']; t = C[n]['type']; f = lambda p: value(k[p][i], env)
    if t == '$not': return not f('A')
    if t == '$and': return f('A') and f('B')
    if t == '$or': return f('A') or f('B')
    if t == '$xor': return f('A') != f('B')
    if t == '$mux': return f('B') if value(k['S'][0], env) else f('A')
    if t == '$eq': return all(value(x, env) == value(y, env) for x, y in zip(k['A'], k['B']))
    if t == '$reduce_and': return all(value(x, env) for x in k['A'])
    if t == '$reduce_or': return any(value(x, env) for x in k['A'])
    raise Exception(t)
def rows(l): return (dict(zip(l, v)) for v in itertools.product((False, True), repeat=len(l)))
def support(o, l, env):
    "the bits of l that matter for o, if the others are as in env"
    return [x for x in l if any(value(o, {**env, **e, x: False}) != value(o, {**env, **e, x: True}) for e in rows([y for y in l if y != x]))]
depth = {}
def level(b):
    "about how late a bit is"
    if not isinstance(b, int) or b not in drv: return 0
    if b not in depth:
        t = C[drv[b][0]]['type']; depth[b] = {'$dff': 0, '$dffe': 0, '$mem_v2': 3, '$add': 5}.get(t) if t in START else 1 + max(map(level, leaves(b, borders)), default=0)
    return depth[b]
def cut(o):
    "the inputs of the table for o: the latest ones are replaced by their own inputs, while the table stays small"
    known = borders; best = l = leaves(o, known)
    while len(l) <= 12:
        last = max(map(level, support(o, l, dict.fromkeys(l, False))), default=0)
        late = {x for x in l if x in known and x in drv and C[drv[x][0]]['type'] not in START and level(x) == last}
        if not late: break
        known = known - late; l = leaves(o, known)
        if len(l) > 12 or len(support(o, l, dict.fromkeys(l, False))) > 5: break
        best = l
    return best

made = []; sizes = collections.Counter()
def build(o, env, l, z):
    "tables that compute o from l, on the net z"
    if len(l) <= 4:
        l = l + ['0'] * (4 - len(l)); init = ''.join(str(int(value(o, {**env, **{x: bool(v >> q & 1) for q, x in enumerate(l) if x != '0'}}))) for v in range(15, -1, -1))
        made.append((table, 'HARD_LUT', z, init, l)); return
    best = None
    for s in l:  # which input chooses between the two halves
        halves = [(e := {**env, s: v}, support(o, [x for x in l if x != s], e)) for v in (False, True)]
        cost = (max(len(k) for _, k in halves) > 4, sum(len(k) for _, k in halves))
        if best is None or cost < best[0]: best = (cost, s, halves)
    (wide, _), s, halves = best; ends = [fresh(), fresh()]
    for (e, k), y in zip(halves, ends):
        if wide and len(k) <= 4: a, b = fresh(), fresh(); build(o, e, k, a); build(o, e, k, b); made.append((pfumx, y, a, b, '0'))
        else: build(o, e, k, y)
    made.append((l6mux if wide else pfumx, z, *ends, s))

wanted = set()
for k in hints.get('tables', []):
    b = net.get(k)
    if b in drv and C[drv[b][0]]['type'] in ('$dff', '$dffe'): b = C[drv[b][0]]['connections']['D'][drv[b][1]]  # of a register: its next value
    if b in drv and C[drv[b][0]]['type'] not in START: wanted.add(b)
left = 0
for o in sorted(wanted):
    l = cut(o); env = dict.fromkeys(l, False)
    if len(l) <= 12: l = support(o, l, env)
    if len(l) > 6: left += 1; continue
    sizes[len(l)] += 1; build(o, env, l, o)
done = {a[2] if a[0] is table else a[1] for a in made} & wanted
for o in done: n, i = drv[o]; C[n]['connections']['Y'][i] = fresh()  # the old gate drives a net that nobody reads
G = {t: {n: {p: list(k) for p, k in c['connections'].items()} for n, c in C.items() if c['type'] == t} for t in ('$mux', '$xor', '$and')}
for f, *a in made: f(*a)
for o in done: drv[o] = (f'$l{o}', 0)

# ---- Choices between words ----
mux = G['$mux']
def whole(bits, kind):
    "the gate that drives exactly these bits, if nothing else reads them"
    d = [drv.get(b) for b in bits]
    if None in d or len({x[0] for x in d}) != 1 or any(readers[b] != 1 for b in bits): return None
    n = d[0][0]
    return n if n in kind and [x[1] for x in d] == list(range(len(kind[n]['Y']))) else None
def both(n):
    a, b = whole(mux[n]['A'], mux), whole(mux[n]['B'], mux)
    return (a, b) if a and b else None
four = {n: p for n in mux if (p := both(n))}
eight = {n: p for n, p in four.items() if p[0] in four and p[1] in four}
def lut(x, y, s):
    "one bit out of two, or the exclusive or of two bits"
    z = fresh(); d = drv.get(x)
    if x == y and d and d[0] in G['$xor']: k = G['$xor'][d[0]]; table('LUT4', z, '0110011001100110', [k['A'][d[1]], k['B'][d[1]]])
    else: table('LUT4', z, '1100101011001010', [x, y, s])
    return z
def slice_(n, i, z): pfumx(z, *(lut(mux[a]['A'][i], mux[a]['B'][i], mux[a]['S'][0]) for a in four[n]), mux[n]['S'][0])
gone = set(); bits = collections.Counter(); inside = {x for p in eight.values() for x in p}
for n, k in mux.items():  # s ? a : x & y  is one table
    a = whole(k['A'], G['$and'])
    if n in inside or n in four or not a or len(k['Y']) < 8: continue
    for i, z in enumerate(k['Y']): table('LUT4', z, '1100110010100000', [G['$and'][a]['A'][i], k['B'][i], G['$and'][a]['B'][i], k['S'][0]]); bits['a table'] += 1
    gone.add(n)
for n, (a, b) in eight.items():
    if n in inside: continue
    for i, z in enumerate(mux[n]['Y']): x, y = fresh(), fresh(); slice_(a, i, x); slice_(b, i, y); l6mux(z, x, y, mux[n]['S'][0]); bits['8'] += 1
    gone |= {n, a, b, *four[a], *four[b]}
for n in four:
    if n in gone or n in inside or any(n in p for k, p in four.items() if k not in gone and k not in eight): continue
    for i, z in enumerate(mux[n]['Y']): slice_(n, i, z); bits['4'] += 1
    gone |= {n, *four[n]}
for n in gone: del C[n]

# ---- Registers with several copies: they stay apart ----
for n, c in list(C.items()):
    k = c['connections']
    if c['type'] != '$dff' or not (len(k['D']) == 4 and len(set(k['D'])) == 1 or len(k['D']) == 20): continue
    for d, q in zip(k['D'], k['Q']):
        add(f'$f{q}', 'TRELLIS_FF', dict(GSR='DISABLED', CEMUX='1 ', CLKMUX='CLK', LSRMUX='LSR', REGSET='RESET'), dict(CLK=k['CLK'][0], DI=d, LSR='0'), 'Q', q)
        C[f'$f{q}']['attributes'] = {'keep': '0' * 31 + '1'}; bits['register'] += 1
        for x in m['netnames'].values():
            if x['bits'] == [q]: x['attributes'].pop('init', None)
    del C[n]
for c in C.values():
    if c['type'] == 'LUT4': c['type'] = 'SLICE_LUT'
m['netnames'] = {k.replace('N_', 'w_', 1): v for k, v in m['netnames'].items() if '$auto' not in k}
print(f'tables by inputs: {dict(sorted(sizes.items()))}, left to the mapper: {left}; bits: {dict(bits)}')
json.dump({'modules': j['modules']}, open(sys.argv[2], 'w'))
