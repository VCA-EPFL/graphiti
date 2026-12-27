"""names.py MAPPED.json OUT.json: the names of the words of a design in Verilog that keep their names: one letter, and perhaps a digit."""
import json, re, sys
m = max(json.load(open(sys.argv[1]))['modules'].values(), key=lambda v: len(v.get('cells', {}))); best = {}
for n, x in m['netnames'].items():
    if re.fullmatch(r'[a-z]\d?', n):
        for i, b in enumerate(x['bits']):
            if isinstance(b, int): best.setdefault(b, [n, i])
json.dump(best, open(sys.argv[2], 'w'))
