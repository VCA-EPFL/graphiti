"""signals.py CELLS.names OUT: the word and bit of each net of the mapped `fast` design, for a floorplan: {net: [word, bit]}.
`CELLS.names` is a file of map.sh.  The names of the words are those of ../Dual/Netlist.lean and ../Dual/Fast.lean."""
import json, os, re, sys
dual = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../Dual/'); word = {}
def nets(first, text, before=''):
    for name, w in re.findall(r"([\w'₀₁]+) (\d+)", text):
        for i in range(int(w)): word.setdefault(first + i, (before + name, i))
        first += int(w)
source = ''.join(open(dual + f + '.lean').read() for f in ('Blocks', 'Netlist', 'Fast'))
for m in re.finditer(r'^nets (\d+): ((?:.*\n)(?:  .*\n)*)', source, re.M): nets(int(m[1]), m[2])
part = {m[2].split()[0]: m[2] for m in re.finditer(r'^nets \(n\) (\d+): ((?:.*\n)(?:  .*\n)*)', source, re.M)}
for i, p in enumerate(('A0', 'B0', 'C0', 'A1', 'B1')): nets(3000 + 200 * i, part['sel2'], p + '.'); nets(6700 + 200 * i, part["use'"], p + '.')
for i in range(2): nets(2400 + 200 * i, part['total'], f'alu{i}.'); nets(4500 + 100 * i, part['near'], f'end{i}.')
nets(4700, part['sign'], 'got.'); nets(4740, part['sign'], 'gotDev.')
for i in range(4):
    for n, q in ((1300, ''), (1500, "'")): nets(n + 40 * i, 'unit 1, joins 1, slot 1, guess 1, hit 1, gid 3, insn 32', f'q{i}{q}.')
for k in range(2): nets(2100 + 20 * k, 'minus 1, uns 1, alt 1, both 1, either 1, sum 1, less 1, right 1, left 1, lui 1, link 1, late 1, f3 3', f'c{k}.')
best = {}
for k, bits in json.load(open(sys.argv[1]))['wires'].items():
    m = re.match(r'init_(\d+)|w_(\d+)_(\d+)|ram_(\d+)\.(\d+)\.(\d+)|((?:[id]bus|mmio)_\w+?)(?=_[A-Z]|$)', k)
    if not m: continue
    far = len(re.findall('LUT4|PFUMX|L6MUX|CCU2C|TRELLIS', k[m.end():]))  # a wire that has its name from another one, some gates away
    for i, b in enumerate(bits):
        n = m[1] or m[2]; w = [f'ram{m[4]}_{m[5]}', int(m[6])] if m[4] else [m[7], i] if m[7] else list(word.get(int(n), (n, 0)))
        if m[2]: w[1] += int(m[3])
        if b not in best or best[b][0] > far: best[b] = far, w
json.dump({b: w for b, (_, w) in best.items()}, open(sys.argv[2], 'w'))
