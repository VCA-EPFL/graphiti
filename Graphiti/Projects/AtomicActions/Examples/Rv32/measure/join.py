# join.py CORE.json SOC.json OUT.json
#   Puts the parts of the core into the mapped soc.v, where the core is an empty box.  No part of the core changes.
import json, sys
core, soc = (json.load(open(p)) for p in sys.argv[1:3]); (c,) = core['modules'].values(); s = soc['modules']['soc']
new = max(b for x in [*s['ports'].values(), *s['netnames'].values()] for b in x['bits'] if isinstance(b, int)) + 1
new = max(new, max(b for x in s['cells'].values() for k in x['connections'].values() for b in k if isinstance(b, int)) + 1)
(box,) = (n for n, x in s['cells'].items() if x['type'] == 'top'); outside = s['cells'].pop(box)['connections']; wire = {}; same = {}
for p, x in c['ports'].items():
    for b, o in zip(x['bits'], outside.get(p, [])):
        if x['direction'] == 'input': wire[b] = o
        elif b in ('0', '1') or b in wire: same[o] = b  # an output that is a constant, an input or another output
        else: wire[b] = o
def w(b):
    global new
    if not isinstance(b, int): return b
    if b not in wire: wire[b] = new; new += 1
    return wire[b]
for x in s['cells'].values(): x['connections'] = {p: [w(same[b]) if b in same else b for b in k] for p, k in x['connections'].items()}
for x in s['ports'].values(): x['bits'] = [w(same[b]) if b in same else b for b in x['bits']]
for n, x in c['cells'].items(): s['cells']['core.' + n] = {**x, 'connections': {p: [w(b) for b in k] for p, k in x['connections'].items()}}
s['netnames'] = {}; json.dump({'modules': {'soc': s}}, open(sys.argv[3], 'w'))
