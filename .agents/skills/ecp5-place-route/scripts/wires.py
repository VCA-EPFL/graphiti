"""wires.py MAPPED.json ROUTED.json OUT: where nextpnr put each wire of the netlist.

The clock comes first.  `PlacedLoad.lean` says what the lines are.  Nothing here has to be trusted: Lean checks the result."""
import json, os, re, sys
ROOT = os.path.join(os.path.dirname(os.path.abspath(__file__)), "../../../../Graphiti/Projects/Ecp5")
tile = lambda x, y: 512 * (x + 8) + 512 * 256 * (y + 8)
load = lambda f: next(iter(json.load(open(f))["modules"].values()))
m, r = load(sys.argv[1]), load(sys.argv[2])
sides = {}
for site, a, b in re.findall(r'n!"(EBR\d)", (⟨.*?⟩), (⟨.*?⟩)\)', open(f"{ROOT}/Database/Memories.lean").read()):
    f = lambda s: [[int(n) - tile(0, 0) for n in l.split(",")] for l in re.findall(r"\[(.*?)\]", s)][2]
    sides[site] = f(a), f(b)
at, bel = {}, {}
for n, c in r["cells"].items():
    x, y, b = re.fullmatch(r"X(\d+)/Y(\d+)/(.*)", c["attributes"]["NEXTPNR_BEL"]).groups()
    o = tile(int(x), int(y))
    if q := re.fullmatch(r"SLICE(.)\.(K|FF)(.)", b): at[n] = o, 2 * "ABCD".index(q[1]) + int(q[3])
    elif q := re.fullmatch(r"PIO(.)", b): at[n] = o, "ABCD".index(q[1])
    elif b in sides: at[n] = o, b
    bel[n] = b
W, pads = {}, {}
def put(net, w):
    if isinstance(net, int): W[net] = w
for n, p in m["ports"].items():
    pads[n] = []
    for i, b in enumerate(p["bits"]):
        o, k = at[(f"{n}[{i}]" if len(p["bits"]) > 1 else n) + "$tr_io"]
        pads[n].append(o + (324 if p["direction"] == "input" else 328) + k)
        if p["direction"] == "input": put(b, o + 324 + k)
wide, lut = [], {}
for n, c in m["cells"].items():
    t, con = c["type"], c["connections"]
    if t == "LUT4": o, i = at[n]; put(con["Z"][0], o + 56 + i); lut[con["Z"][0]] = n
    elif t == "TRELLIS_FF": o, i = at[n]; put(con["Q"][0], o + 48 + i)
    elif t == "CCU2C":
        o, i = at[n + "$CCU2_COMB0"]
        put(con["S0"][0], o + 56 + i); put(con["S1"][0], o + 57 + i); put(con["COUT"][0], o + 84 + i // 2)
    elif t == "TRELLIS_DPR16X4":
        for k in range(4):
            o, i = at[f"{n}$DPRAM_COMB{k}"]
            put(con["DO"][k], o + 56 + i)
    elif t == "DP16KD":
        o, b = at[n]
        for s, l in zip("AB", sides[b]):
            for i, w in enumerate(l):
                for net in con.get(f"DO{s}{i}", []): put(net, o + w)
for n, c in m["cells"].items():
    if c["type"] == "PFUMX": o, i = at[lut[c["connections"]["BLUT"][0]]]; put(c["connections"]["Z"][0], o + 64 + (i & ~1))
# a multiplexer of two pairs: the slice whose inputs are their outputs
inputs = {}
for k in range(4):
    a = [42, 45, 46, 512 + 43][k]; b = [40, 41, 44, 43][k]
    inputs[k] = a + 24, b + 24
for n, c in m["cells"].items():
    if c["type"] == "L6MUX21": wide.append(c["connections"])
while wide:
    rest = []
    for c in wide:
        a, b = W.get(c["D0"][0]), W.get(c["D1"][0])
        if a is None or b is None: rest.append(c); continue
        ok = [512 * q + 64 + 2 * k + 1 for k in range(4) for q in (a // 512, a // 512 - 1) if 512 * q + inputs[k][0] == a and 512 * q + inputs[k][1] == b]
        if len(ok) != 1: sys.exit(f"no place: {c} {a} {b} {a%512} {b%512}")
        put(c["Z"][0], ok[0])
    if len(rest) == len(wide): sys.exit("no place for some multiplexers")
    wide = rest
D = []
back = {}
for n, c in r["cells"].items():
    if n not in at: continue
    o, i = at[n] if not isinstance(at[n][1], str) else (0, 0)
    for p, bs in c["connections"].items():
        for b in bs:
            if p in ("F", "Q", "OFX", "FCO") and bel[n].startswith("SLICE"): back[b] = o + {"F": 56 + i, "Q": 48 + i, "OFX": 64 + i, "FCO": 84 + i // 2 if i % 2 else 108 + i // 2}[p]
            if p == "O": back[b] = o + 324 + i
const = {back[r["cells"][n]["connections"]["F"][0]]: v for n, v in (("$PACKER_GND", 0), ("$PACKER_VCC", 1)) if n in r["cells"]}
D += [(w, v) for w, v in const.items()]
for n, c in r["cells"].items():
    if n.startswith("$nextpnr_CCU2C"):
        con = {p: b for p, b in c["connections"].items() if b}
        for p in ("F", "FCO"):
            if p in con and (p == "F" or n[-1] == "1"):
                src = con.get("FCI") if p == "F" else r["cells"][n[:-1] + "0"]["connections"].get("A")
                s = back[src[0]]
                D.append((back[con[p][0]], const[s] if s in const else ("=", s)))
with open(sys.argv[3], "w") as f:
    clk = m["ports"]["clk"]["bits"][0]
    for n, w in sorted(W.items(), key=lambda x: (x[0] != clk, x)): print("W", n, w, file=f)
    for w, v in D: print("D", w, v[1] + 3 if isinstance(v, tuple) else v + 1, file=f)
    for n, c in m["cells"].items():
        if c["type"] == "DP16KD": print("B", next(W[b[0]] for p, b in c["connections"].items() if p.startswith("DO") and b and b[0] in W), file=f)
    for n, l in pads.items(): print(m["ports"][n]["direction"][0].upper(), n, *l, file=f)
print(len(W), len(D))
