"""database.py ECP5_DB: write the files of this folder from the database of Project Trellis (the folder `ECP5`).

Wires that are always connected inside the routing of a logic tile get one number, so those connections disappear.  The numbers of the
wires around the slices are a formula, which `Slice.lean` uses; the others come after.  The clock network is not the same in all tiles, so it
is written for each chip, with the numbers of its wires on the chip.
"""
import json
import os
import re
import sys

STRIDE_X, STRIDE_Y, BIAS = 512, 512 * 256, 8
HERE = os.path.dirname(os.path.abspath(__file__))
DB = sys.argv[1]
HEAD = """/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Graphiti.Projects.Ecp5.Mux

/-!
# {title}

Written by `database.py` from the database of Project Trellis: do not edit.  {text}
-/

namespace Graphiti.Ecp5
"""


def read(kind):
    """the multiplexers and the fixed connections of a kind of tile"""
    muxes, fixed, cur = [], [], None
    for line in open(f"{DB}/tiledata/{kind}/bits.db"):
        w = line.split()
        if not w:
            cur = None
        elif w[0] == ".mux":
            cur = (w[1], [])
            muxes.append(cur)
        elif w[0] == ".fixed_conn":
            fixed.append((w[1], w[2]))
        elif w[0][0] == ".":
            cur = None
        elif cur:
            cur[1].append(w[0])
    return muxes, fixed


def split(name):
    """the tile that a name speaks of, and the name there"""
    m = re.match(r"((?:[NS]\d+)?)((?:[EW]\d+)?)_(.*)", name)
    if not m or not (m[1] or m[2]):
        return 0, 0, name
    y = int(m[1][1:]) * (1 if m[1][0] == "S" else -1) if m[1] else 0
    x = int(m[2][1:]) * (1 if m[2][0] == "E" else -1) if m[2] else 0
    return x, y, m[3]


# ---- numbers

num = {}
for i in range(8):
    k, h, s = i // 2, i % 2, "ABCD"[i // 2]
    for j, l in enumerate("ABCDM"):
        num[f"{l}{i}"] = 8 * j + i
    num[f"F{i}"], num[f"Q{i}"], num[f"F{i}_SLICE"] = 40 + i, 48 + i, 56 + i
    num[f"F{'X' if h else '5'}{s}_SLICE"] = 64 + i
for k in range(4):
    num[f"CE{k}"], num[f"MUXCLK{k}"], num[f"MUXLSR{k}"] = 72 + k, 76 + k, 80 + k
num["FCO"] = 87  # 84 + k is the carry that leaves slice k
for k in range(2):
    num[f"CLK{k}"], num[f"LSR{k}"] = 88 + k, 90 + k
# 92 to 127: the inside of the slices

plc_mux, plc_fixed = read("PLC2")
fixed = dict(plc_fixed)
assert not {split(s) for s, _ in plc_mux} & {split(s) for s in fixed}, "a wire with two drivers"
# a fixed connection that leaves the tile is the same in all tiles, so it can be followed from the other side
follow = {split(s)[2]: (split(s), split(d)) for s, d in fixed.items()}


def root(w):
    x, y, base = w
    if base in follow and base not in num:
        (sx, sy, _), (dx, dy, d) = follow[base]
        return root((x - sx + dx, y - sy + dy, d))
    return w


def number(names, first):
    for n in names:
        if n not in num:
            num[n] = first
            first += 1
    assert first <= STRIDE_X
    return first


cib_mux, _ = read("CIB")
free = number(sorted({root(split(n))[2] for s, l in plc_mux for n in [s] + l}), 128)
free = number(sorted({root(split(n))[2] for s, l in cib_mux for n in [s] + l}) + [f"J{l}{i}" for l in "FQ" for i in range(8)], free)
free = number([f"{s}_HPBX{i:02}00" for s in "LR" for i in range(16)] + [f"G_VPTX{i:02}00" for i in range(16)], free)
free = number([f"{n}{p}_PIO" for n in ("JPADDI", "PADDO", "PADDT") for p in "ABCD"] + [f"JDI{p}" for p in "ABCD"], free)


def wire(name):
    x, y, base = root(split(name))
    return num[base] + STRIDE_X * (x + BIAS) + STRIDE_Y * (y + BIAS)


# ---- printing


def mux_text(name, sink, out, choices):
    c = ", ".join(f'(n!"{x}", {n})' for x, n in choices)
    return f'  ⟨n!"{name}", {sink}, {str(out).lower()}, [{c}]⟩'


def listing(head, items):
    return head + " := [" + ("\n" + ",\n".join(items) if items else "") + "]\n"


def pairs(l):
    return "[" + ", ".join(f"({a}, {b})" for a, b in l) + "]"


def write(name, title, text, body):
    with open(f"{HERE}/{name}.lean", "w") as f:
        f.write(HEAD.format(title=title, text=text) + "\n" + "\n".join(body) + "\nend Graphiti.Ecp5\n")


def spans(name, muxes, cond=""):
    out = lambda s: bool(re.search("[HV]0[126]", s))
    return listing(f"def {name} : List Mux", [mux_text(s, wire(s), out(s), [(x, wire(x)) for x in l]) for s, l in muxes])


# ---- the logic tile

pins = [f"{p}{i}_SLICE" for i in range(8) for p in "ABCDM"] + [f"DI{i}_SLICE" for i in range(8)]
pins += [f"FX{p}{s}_SLICE" for p in "AB" for s in "ABCD"] + [f"{p}{k}_SLICE" for p in ("CE", "CLK", "LSR") for k in range(4)] + ["FCI_SLICE"]
pins += [f"{p}{i}{s}_SLICE" for s in "AB" for p, c in (("WAD", 4), ("WD", 2)) for i in range(c)] + ["WCK0_SLICE", "WRE0_SLICE", "WCK1_SLICE", "WRE1_SLICE"]
# the write port of a slice memory comes from the inputs of slice C (function `dram_to_ramw_split` of nextpnr)
for a, b in [("WADO0C", "D4"), ("WADO1C", "B4"), ("WADO2C", "C4"), ("WADO3C", "A4"), ("WDO0C", "C5"), ("WDO1C", "A5"), ("WDO2C", "D5"), ("WDO3C", "B5")]:
    follow[a + "_SLICE"] = ((0, 0, a + "_SLICE"), (0, 0, b))
write("Plc2", "The routing of a logic tile", "See `Wire.lean` for the numbers.", [
    spans("plc2", plc_mux),
    "/-- The inputs of the slices that no multiplexer of the tile drives by their own name. -/\n"
    + listing("def slicePins : List (Name × Wire)", [f'  (n!"{n}", {wire(n)})' for n in pins])])

# ---- the interconnect tile, next to all other parts

same = lambda k: sorted((a, sorted(b)) for a, b in read(k)[0]) == sorted((a, sorted(b)) for a, b in cib_mux)
cib_kinds = [k for k in sorted(os.listdir(f"{DB}/tiledata")) if "CIB" in k and same(k)]
ties = [(f"CIB.J{l}{i}MUX", wire(f"J{l}{i}"), l in ("CLK", "LSR")) for l, c in (("A", 8), ("B", 8), ("C", 8), ("D", 8), ("CE", 4), ("CLK", 2), ("LSR", 2)) for i in range(c)]
write("Cib", "The routing of an interconnect tile", "These tiles are next to the block memories, the pads and the other parts that are not logic.", [
    spans("cib", cib_mux),
    "/-- The settings that replace a wire by a constant.  The last field says that the text is the opposite of the value: nextpnr writes `0`\nfor a clock or a reset that is 1. -/\n"
    + listing("def ties : List (Name × Wire × Bool)", [f'  (n!"{n}", {w}, {str(b).lower()})' for n, w, b in ties]),
    listing("/-- The kinds of tiles with this routing. -/\ndef cibKinds : List Name", ["  " + ", ".join(f'n!"{k}"' for k in cib_kinds)])])

# ---- pads


def pads(kind):
    muxes, fx = read(kind)
    muxes = [(s, [x for x in l if re.search(r"JPADDI._PIO$", x)]) for s, l in muxes if re.search(r"JDI.$", s)]
    back = {}
    for s, d in fx:
        back.setdefault(split(s), []).append(split(d))
    res, seen = [], set()

    def ends(w):
        """what drives a wire through fixed connections, as far as this file describes it"""
        if re.fullmatch(r"JPADDI._PIO|JDI.|J[AB]\d", w[2]):
            return [w]
        return [e for d in back.get(w, []) for e in ends(d)]

    for s, _ in fx:
        w = split(s)
        if w not in seen and re.fullmatch(r"PADD[OT]._PIO|JDI.|J[FQ]\d", w[2]):
            seen.add(w)
            es = [e for d in back[w] for e in ends(d)]
            assert len(es) <= 1, (kind, s, es)
            res += [(w, e) for e in es]
    return muxes, res


def letter_of(conn):
    return re.search(r"(?:PADD[OTI]|JDI)([A-D])", conn[0][2] + " " + conn[1][2])[1]


def home(kind, conn):
    """Where the settings of the pad of a connection are, seen from the tile that has the connection.  A text does not name a tile without settings,
    so the connections of a pad must go where its settings are."""
    letter = letter_of(conn)
    return (0, 2) if letter in "CD" else (1, 0) if letter == "B" and not re.match("PIC[LR]", kind) else (0, 0)


pad_kinds = {}
for k in sorted(os.listdir(f"{DB}/tiledata")):
    if re.match(r"S?PIC|PIO|MIB_CIB_LR|EFB|BANKREF8", k):
        m, f = pads(k)
        if m or f:
            pad_kinds[k] = (m, f)
kinds_at = []
for dev in ("LFE5U-25F", "LFE5U-85F"):
    at = {}
    for t in json.load(open(f"{DB}/{dev}/tilegrid.json")):
        m = re.search(r"R(\d+)C(\d+):(.*)", t)
        at.setdefault((int(m[2]), int(m[1])), []).append(m[3])
    kinds_at.append(at)
moved = {}
for at in kinds_at:
    for (x, y), ks in at.items():
        for k in ks:
            for c in pad_kinds.get(k, ([], []))[1]:
                dx, dy = home(k, c)
                to = [q for q in at.get((x + dx, y + dy), []) if f"PIO{letter_of(c)}.BASE_TYPE" in open(f"{DB}/tiledata/{q}/bits.db").read()] if (dx, dy) != (0, 0) else [k]
                assert len(to) == 1, (k, x, y, c, to)
                l = moved.setdefault(to[0], [])
                c = tuple((a - dx, b - dy, n) for a, b, n in c)
                if c not in l:
                    l.append(c)
for k, l in moved.items():
    assert len({a for a, _ in l}) == len(l), k  # one driver
    pad_kinds[k] = (pad_kinds.get(k, ([], []))[0], l)
for k, (m, l) in pad_kinds.items():
    n = lambda w: num[w[2]] + STRIDE_X * (w[0] + BIAS) + STRIDE_Y * (w[1] + BIAS)
    pad_kinds[k] = (m, [(n(a), n(b)) for a, b in l] if k in moved else [])
body = []
for k, (m, f) in sorted(pad_kinds.items()):
    ms = ", ".join(mux_text(s, wire(s), False, [(x, wire(x)) for x in l]).strip() for s, l in m)
    body.append(f'  (n!"{k}", [{ms}], {pairs(f)})')
write("Pads", "The connections of the pads", "", [
    "/-- For each kind of tile with pads: the multiplexers that take the value of a pad, and the connections that are always there.\nThose of a pad are listed at the tile that has its settings, which can be a neighbour of the tile where they are. -/\n"
    + listing("def padKinds : List (Name × List Mux × List (Wire × Wire))", body)])

# ---- block memories: all pins are wires of the interconnect tiles above or below

sites = {}
for k in sorted(os.listdir(f"{DB}/tiledata")):
    for s, d in read(k)[1]:
        if d == "JDOA0_EBR":
            sites[k] = f"EBR{int(split(s)[2][2:]) // 2}"  # JF0, JF2, JF4, JF6
for dev in ("LFE5U-25F", "LFE5U-85F"):
    for t, v in json.load(open(f"{DB}/{dev}/tilegrid.json")).items():
        for s in v["sites"]:
            if s["name"].startswith("EBR") and t.split(":")[1] in sites and f"C{s['pos_col']}:" in t:
                assert sites[t.split(":")[1]] == s["name"], (t, s)
body = []
for k, site in sorted(sites.items()):
    ins = {s: d for s, d in read(k)[1] if s.endswith("_EBR")}
    outs = {d: s for s, d in read(k)[1] if d.endswith("_EBR")}
    bus = lambda d, p, r: "[" + ", ".join(str(wire(d[f"J{p}{i}_EBR"])) for i in r) + "]"
    side = lambda p: (f"⟨{bus(ins, 'AD' + p, range(14))}, {bus(ins, 'DI' + p, range(18))}, {bus(outs, 'DO' + p, range(18))}, {bus(ins, 'CS' + p, range(3))}, "
                      + ", ".join(str(wire(ins[f'J{n}{p}_EBR'])) for n in ("CLK", "CE", "WE", "RST", "OCE")) + "⟩")
    body.append(f'  (n!"{k}", n!"{site}", {side("A")}, {side("B")})')
write("Memories", "The pins of the block memories", "", [
    "/-- For each kind of tile where a block memory begins: its name in the text, and the wires of its two sides. -/\n"
    + listing("def memoryKinds : List (Name × Name × Side × Side)", body)])

# ---- the clock network of one chip


def clocks(dev, short, prefix):
    grid = json.load(open(f"{DB}/{dev}/tilegrid.json"))
    g = json.load(open(f"{DB}/{dev}/globals.json"))
    gnum = {}

    def absolute(tile, name):
        m = re.search(r"R(\d+)C(\d+)", tile)
        m2 = re.match(r"(\d+K)_(.*)", name)
        if m2:
            if m2[1] != prefix:
                return None
            name = m2[2]
        x, y, base = split(name)
        x, y = x + int(m[2]), y + int(m[1])
        if base.startswith("G_HPRX"):  # one for each quarter of the chip
            q = next(q for q, b in g["quadrants"].items() if b["x0"] <= x <= b["x1"] and b["y0"] <= y <= b["y1"])
            base = f"G_{q}PCLK{int(base[6:8])}"
        if base.startswith("G_") and not base.startswith("G_VPTX"):
            return gnum.setdefault(base, len(gnum) + 2)  # 0 and 1 are not wires
        if base not in num:
            return None
        return num[base] + STRIDE_X * (x + BIAS) + STRIDE_Y * (y + BIAS)

    body, always = [], {}
    for tile in sorted(grid):
        kind = tile.split(":")[1]
        if not re.search("MID_|CMUX|SPINE", kind):
            continue
        muxes, fx = read(kind)
        ms = []
        for s, l in muxes:
            if s.startswith("G_") and absolute(tile, s) is not None:
                ms.append(mux_text(s, absolute(tile, s), False, [(x, absolute(tile, x)) for x in l if absolute(tile, x) is not None]).strip())
        back = {}
        for s, d in fx:
            back.setdefault(split(s) if not re.match(r"\d+K_", s) else s, []).append(d)

        def ends(n):
            if n in back or split(n) in back:
                return [e for d in back.get(n, back.get(split(n), [])) for e in ends(d)]
            a = absolute(tile, n)
            return [] if a is None else [a]

        for s, _ in fx:
            if re.match(r"G_(CLKI|[VH]PF|J.*PCLK)", s):
                es = ends(s)
                assert len(es) <= 1, (tile, s, es)
                for e in es:
                    assert always.setdefault(absolute(tile, s), e) == e, (tile, s)
        for n in sorted({split(d)[2] for _, d in fx if d.startswith("G_CLKO")}):
            always[absolute(tile, n)] = absolute(tile, n.replace("CLKO", "CLKI"))
        if ms:
            body.append(f'  (n!"{tile}", [{", ".join(ms)}])')
    assert len(gnum) + 2 < STRIDE_X, len(gnum)
    taps = sorted((v["lx0"], v["lx1"], v["rx1"], int(k[1:])) for k, v in g["taps"].items())
    sp = lambda q, c: next((v["x"], v["y"]) for k, v in g["spines"].items() if k == f"{q}{c}")
    quarters = g["quadrants"]
    rows = []
    for lx0, lx1, rx1, c in taps:
        h = "UL" if lx0 <= quarters["UL"]["x1"] else "UR"
        rows.append(f"⟨{lx1}, {rx1}, {c}, {sp(h, c)}, {sp('L' + h[1], c)}⟩")
    write(short, f"The clock network of the {dev}", "The numbers of the wires are those on the chip.", [
        "/-- The multiplexers of each tile of the clock network. -/\n" + listing(f"def clocks{prefix} : List (Name × List Mux)", body),
        f"/-- The connections of the clock network that are always there.  A clock buffer (`DCC`) is one of them. -/\ndef buffers{prefix} : List (Wire × Wire) := {pairs(sorted(always.items()))}\n",
        f"/-- The columns that bring the clocks to the rows. -/\ndef taps{prefix} : Taps := ⟨{quarters['UL']['y1']}, [{', '.join(rows)}]⟩\n"])


clocks("LFE5U-25F", "Clocks25", "25K")
clocks("LFE5U-85F", "Clocks85", "85K")
print("numbers used:", free, "of", STRIDE_X, "| HPBX", num["G_HPBX0000"], "L", num["L_HPBX0000"], "VPTX", num["G_VPTX0000"], "| pads", num["JPADDIA_PIO"], "| kinds", len(cib_kinds), len(pad_kinds))
