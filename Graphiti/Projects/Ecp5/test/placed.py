"""placed.py CELLS ROUTED.json [MAPPED.json]: is the circuit that `placed.lean` reads the netlist that nextpnr placed?  Nothing here is part of a proof.

CELLS is the output of `placed.lean`, ROUTED.json what `nextpnr-ecp5 --write` gives, and MAPPED.json what it was given (it has the constants at the pins of memories).
Each net has the wire of its driver.  All these wires get random values, and then each cell must compute the same from them in both circuits.
"""
import json
import os
import random
import re
import sys
from collections import Counter

N = 1024  # so many random values at once
ALL = (1 << N) - 1
random.seed(1)
HERE = os.path.dirname(os.path.abspath(__file__))


def tile(x, y):
    return 512 * (x + 8) + 512 * 256 * (y + 8)


def table(t, ins):
    r = 0
    for row in range(1 << len(ins)):
        if t >> row & 1:
            m = ALL
            for i, v in enumerate(ins):
                m &= v if row >> i & 1 else ~v & ALL
            r |= m
    return r


luts, ffs, mems, eqs, pads = {}, {}, {}, {}, {}
pins = lambda s: s.split(",") if s else []
for line in open(sys.argv[1]):
    k, *w = line.rstrip("\n").split(" ")
    if k == "lut":
        luts[w[0]] = (int(w[1]), pins(w[2]))
    elif k == "ff":
        ffs[w[0]] = w[1:]
    elif k == "mem":
        for i, y in enumerate(pins(w[0])):
            mems[y] = (i, w)
    elif k == "eq":
        eqs[w[0]] = (pins(w[1]), pins(w[2]))
    elif k == "pad":
        pads[tuple(map(int, w[:3]))] = w[3:]
    else:
        sys.exit("a cell was not written")

cells = next(iter(json.load(open(sys.argv[2]))["modules"].values()))["cells"]
mapped = next(iter(json.load(open(sys.argv[3]))["modules"].values()))["cells"] if len(sys.argv) > 3 else {}
sides = {}
for site, a, b in re.findall(r'n!"(EBR\d)", (⟨.*?⟩), (⟨.*?⟩)\)', open(f"{HERE}/../Database/Memories.lean").read()):
    f = lambda s: [[int(n) - tile(0, 0) for n in l.split(",")] for l in re.findall(r"\[(.*?)\]", s)]
    sides[site] = (f(a)[2], f(b)[2])

# the wire of each net
place, wire = {}, {}
for n, c in cells.items():
    x, y, bel = re.fullmatch(r"X(\d+)/Y(\d+)/(.*)", c["attributes"]["NEXTPNR_BEL"]).groups()
    o = tile(int(x), int(y))
    outs = {}
    if m := re.fullmatch(r"SLICE(.)\.(K|FF)(.)", bel):
        k = "ABCD".index(m[1])
        i = 2 * k + int(m[3])
        place[n] = (o, k, i)
        outs = {"Q": o + 48 + i} if m[2] == "FF" else {"F": o + 56 + i, "OFX": o + 64 + i, "FCO": o + 84 + k if i % 2 else o + 108 + k}
    elif m := re.fullmatch(r"PIO(.)", bel):
        place[n] = (int(x), int(y), "ABCD".index(m[1]))
        outs = {"O": o + 324 + place[n][2]}
    elif bel in sides:
        place[n] = (o, bel)
        outs = {f"DO{s}{i}": o + w for s, l in zip("AB", sides[bel]) for i, w in enumerate(l)}
    for p, w in outs.items():
        for b in c["connections"].get(p, []):
            wire[b] = str(w)
for n, c in cells.items():
    if c["type"] == "DCCA":
        wire[c["connections"]["CLKO"][0]] = wire[c["connections"]["CLKI"][0]]
for c in cells.values():  # through slice C, to the memories of slices A and B
    if c["type"] == "TRELLIS_RAMW":
        for p, q in zip(["WADO0", "WADO1", "WADO2", "WADO3", "WDO0", "WDO1", "WDO2", "WDO3"], ["D0", "B0", "C0", "A0", "C1", "A1", "D1", "B1"]):
            if c["connections"].get(p):
                wire[c["connections"][p][0]] = wire[c["connections"][q][0]] if c["connections"][q] else "none"
value = {w: random.getrandbits(N) for w in wire.values()}
free = {}


def chip(w, top=False):
    """The value of a wire of the chip."""
    if w in ("zero", "one"):
        return ALL if w == "one" else 0
    if not top and w in value:
        return value[w]
    if w in luts:
        return table(luts[w][0], [chip(i) for i in luts[w][1]])
    return free.setdefault(w, random.getrandbits(N))  # nothing drives it


bad, good = Counter(), Counter()


def same(kind, n, a, b):
    (good if a == b else bad)[kind] += 1
    if a != b and bad[kind] <= 3:
        print("DIFFERENT:", kind, n, place[n])


for n, c in cells.items():
    con, par = c["connections"], c["parameters"]
    net = lambda p, default=None: value[wire[con[p][0]]] if con.get(p) else default if default is not None else free.setdefault((n, p), random.getrandbits(N))
    src = lambda p: wire[con[p][0]] if con.get(p) else None
    init = int(par.get("INITVAL", "0").strip() or "0", 2) if c["type"] != "DP16KD" else 0
    if c["type"] == "TRELLIS_COMB":
        o, k, i = place[n]
        abcd = [net(p, ALL) for p in "ABCD"]
        f, mode = table(init, abcd), par.get("MODE", "LOGIC")
        if mode == "DPRAM":
            y = str(o + 56 + i)
            if y not in mems:
                same("small memory", n, 0, 1)
                continue
            m = mems[y][1]
            rows = lambda a, b: sorted(zip(a, b))
            row = lambda a: sum((a >> j & 1) << r for j, r in enumerate([3, 1, 2, 0]))
            base, digit = n.rsplit("$DPRAM_COMB", 1)
            if src("WD") == "none" and mapped[base]["connections"]["DI"][int(digit)] == "x":
                m = [*m[:9], "none", *m[10:]]  # a digit that the design does not use
            same("small memory", n, (rows(pins(m[5]), pins(m[8])), m[7], m[9], m[10], int(m[11])),
                 (rows([src(p) or "one" for p in "DBCA"], [src(f"WAD{j}") for j in range(4)]), src("WCK"), src("WD"), src("WRE"),
                  sum((init >> row(a) & 1) << a for a in range(16))))
            f = net("F") if con.get("F") else None
        elif mode == "CCU2":
            inject, cin = par["CCU2_INJECT1"] == "YES", net("FCI")
            if con.get("FCO"):
                g = 0 if inject else table(init % 16, abcd[:2])
                same("carry", n, chip(src("FCO"), True), f & cin | ~f & ALL & g)
            f ^= 0 if inject else cin
        if con.get("F") and mode != "DPRAM":
            same("table", n, chip(src("F"), True), f)
        if con.get("OFX"):
            a, b = (net("FXA"), net("FXB")) if i % 2 else (value[src("F")] if con.get("F") else f, net("F1"))
            m = net("M")
            same("wide multiplexer", n, chip(src("OFX"), True), b & m | a & ~m)
    elif c["type"] == "TRELLIS_FF":
        q = src("Q")
        if q not in ffs:
            same("register", n, 0, 1)
            continue
        kind, v, clk, d, en, rst = ffs[q]
        nxt = lambda d, e, r, s: r & (ALL if s else 0) | ~r & (e & d | ~e & value[q])
        e, r = chip(en), chip(rst)
        cem = par["CEMUX"].strip()
        same("register", n, (kind[:8], clk, int(v), nxt(chip(d), e if kind.endswith("true") and kind.count("true") == 3 else ~e & ALL, r, int(v))),
             ("truetrue", src("CLK"), par["REGSET"] == "SET", nxt(net("DI" if par["SD"].strip() == "1" else "M"),
              {"1": ALL, "0": 0}.get(cem, net("CE", 0)) ^ (ALL if cem == "INV" else 0), net("LSR", 0), par["REGSET"] == "SET")))
    elif c["type"] == "TRELLIS_IO" and par["DIR"] == "OUTPUT":
        out, off = pads.get(place[n], (None, None))
        same("pad", n, (chip(out), off), (net("I"), "zero"))
    elif c["type"] == "DP16KD":
        o, site = place[n]
        old = mapped[n]["connections"]
        val = lambda p: net(p) if con.get(p) else {"0": 0, "1": ALL}.get(old.get(p, ["x"])[0], "any")
        wide = int(par["DATA_WIDTH_A"], 2) == 36
        q = [str(o + w) for l in sides[site] for w in l][: 36 if wide else 18]
        unknown = lambda a, b: all(y == "any" or x == y for x, y in zip(a, b)) and len(a) == len(b)
        fixed = wide and val("CEA") == 0
        first = luts[q[0]][1][0] if wide and not fixed else q[0]  # behind the multiplexer for a clash
        i, m = mems.get(first, (0, None))
        if m is None:
            same("block memory", n, 0, 1)
            continue
        rs = "B" if wide else "A"
        low = 5 if wide else 4
        if fixed:
            same("memory that is only read", n, (i, m[3], m[4], m[7], pins(m[0]), m[8], [chip(b) for b in pins(m[5])], chip(m[6])),
                 (0, "true", src("CLKB"), "none", q, "none", [val(f"ADB{j}") for j in range(5, 14)], val("CEB")))
            continue
        lanes = [val("CEA") & val("WEA") & val(f"ADA{j}") for j in range(4 if wide else 2)]
        data = [val(f"DIA{j}") for j in range(18)] + ([val(f"DIB{j}") for j in range(18)] if wide else [])
        same("block memory", n, (i, m[3], m[4], m[7], [chip(b) for b in pins(m[5])], chip(m[6]), [chip(b) for b in pins(m[8])], [chip(b) for b in pins(m[10])]),
             (0, "true", src("CLK" + rs), src("CLKA"), [val(f"AD{rs}{j}") for j in range(low, 14)], val("CE" + rs), [val(f"ADA{j}") for j in range(low, 14)],
              [e for e in lanes for _ in range(9)]))
        same("data of a block memory", n, unknown([chip(b) for b in pins(m[9])], data), True)
        if wide:
            c0 = luts[q[0]][1][2]
            same("clash", n, [(luts[y][0], luts[y][1][0], luts[y][1][2]) for y in q], [(luts[q[0]][0], w, c0) for w in pins(m[0])])
            e = [w for w in luts[ffs[c0][3]][1] if w in eqs]
            same("clash", n, len(e) == 1 and [list(map(chip, l)) for l in eqs[e[0]]] == [[val(f"ADA{j}") for j in range(5, 14)], [val(f"ADB{j}") for j in range(5, 14)]], True)
used = {w for w in wire.values()}
print("the same in both:", ", ".join(f"{v} {k}" for k, v in good.items()))
print("memories of the chip that the netlist does not have:", len([m for m in mems if m not in used and not any(m in luts.get(q, (0, []))[1] for q in used)]))
sys.exit(f"{sum(bad.values())} DIFFERENT: {dict(bad)}" if bad else 0)
