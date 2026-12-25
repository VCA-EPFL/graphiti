# legal.py IN.json OUT.json [READERS]
#   After the mapper: each multiplexer of a slice gets tables that nothing else reads, and a gate or a register with many more
#   than READERS readers (48 by default) is copied.  Not proved: test the result.
import collections, json, sys

j = json.load(open(sys.argv[1])); m = next(j['modules'][k] for k in ('soc', 'top') if k in j['modules']); C = m['cells']
most = int(sys.argv[3]) if len(sys.argv) > 3 else 48
new = max(b for c in C.values() for k in c['connections'].values() for b in k if isinstance(b, int)) + 1
OUT = {'LUT4': 'Z', 'PFUMX': 'Z', 'L6MUX21': 'Z', 'TRELLIS_FF': 'Q'}; WIRE = '1010101010101010'; done = collections.Counter()
drv = {}; readers = collections.defaultdict(list)
def ins(c): return [(p, i, b) for p, k in c['connections'].items() if c['port_directions'][p] == 'input' for i, b in enumerate(k)]
def index():
    drv.clear(); readers.clear()
    for n, c in C.items():
        for p, k in c['connections'].items():
            if c['port_directions'][p] == 'output': drv.update((b, n) for b in k)
        for p, i, b in ins(c): readers[b].append((n, p, i))
    for p, k in m['ports'].items(): [readers[b].append((None, p, i)) for i, b in enumerate(k['bits'])]
index()
def put(c, out):
    "a new cell, and the net that it drives"
    global new; z = new; new += 1; n = f'$b{z}'; c['connections'][out] = [z]; C[n] = c; drv[z] = n
    for p, i, b in ins(c): readers[b].append((n, p, i))
    return z
def copy(n): c = json.loads(json.dumps(C[n])); return put(c, OUT[c['type']])
def cell(t, par, k): return put(dict(hide_name=1, type=t, parameters=par, attributes={}, port_directions={**{p: 'input' for p in k}, 'Z': 'output'}, connections={p: [b] for p, b in k.items()}), 'Z')
def lut(init, k): return cell('LUT4', {'INIT': init}, dict(zip('ABCD', k + ['0'] * 4)))
def own(n):
    "the inputs of the multiplexer n come from cells of the right kind, which nothing else reads"
    kinds, ports = (('LUT4',), ('ALUT', 'BLUT')) if C[n]['type'] == 'PFUMX' else (('PFUMX', 'L6MUX21'), ('D0', 'D1'))
    for p in ports:
        b = C[n]['connections'][p][0]; d = drv.get(b); t = C[d]['type'] if d else ''
        if t in kinds and len(readers[b]) == 1: z = b
        elif t in kinds: z = copy(d); done[f'{t} copied'] += 1
        elif kinds == ('LUT4',): z = lut(WIRE, [b]); done['LUT4 added'] += 1
        else:
            half = lambda: lut(C[d]['parameters']['INIT'], [C[d]['connections'][q][0] for q in 'ABCD']) if t == 'LUT4' else lut(WIRE, [b])
            z = cell('PFUMX', {}, dict(ALUT=half(), BLUT=half(), C0='0')); done['PFUMX added'] += 1
        if z != b: readers[b].remove((n, p, 0)); readers[z].append((n, p, 0)); C[n]['connections'][p] = [z]
        if C[drv[z]]['type'] != 'LUT4': own(drv[z])
for t, ports in ('L6MUX21', ('D0', 'D1')), ('PFUMX', ('ALUT', 'BLUT')):
    inner = {drv.get(c['connections'][p][0]) for c in C.values() if c['type'] == 'L6MUX21' for p in ('D0', 'D1')}
    for n in [n for n, c in C.items() if c['type'] == t and n not in inner]: own(n)
while dead := [n for n, c in C.items() if c['type'] in OUT and OUT[c['type']] == 'Z' and not readers[c['connections']['Z'][0]]]:
    for n in dead:
        for p, i, b in ins(C[n]): readers[b].remove((n, p, i))
        del C[n]; done['dropped'] += 1

# Readers that belong to the same word stay together.
word = {b: k.rsplit('_', 1)[0] for k, v in m['netnames'].items() for b in v['bits'] if k.startswith('core.w_') or k.startswith('w_')}
def group(r):
    n, p, _ = r; out = next((k[0] for q, k in C[n]['connections'].items() if C[n]['port_directions'][q] == 'output' and k), None)
    return p if p in ('CE', 'LSR', 'WRE') else '', str(word.get(out, n)), p, n
for _ in range(2):  # the second time for the inputs of the copies
    index()
    for b, rs in list(readers.items()):
        d = drv.get(b); rs = [r for r in rs if r[0]]
        if len(rs) <= most * 1.3 or not d or C[d]['type'] not in ('LUT4', 'TRELLIS_FF'): continue
        rs.sort(key=group); size = -(-len(rs) // -(-len(rs) // most))
        for a in range(size, len(rs), size):
            z = copy(d); done['copies'] += 1
            for n, p, i in rs[a:a + size]: C[n]['connections'][p][i] = z
print(dict(done)); json.dump(j, open(sys.argv[2], 'w'))
