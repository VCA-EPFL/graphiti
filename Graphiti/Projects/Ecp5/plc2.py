"""plc2.py BITS_DB > Plc2.lean: the routing of a logic tile (PLC2), from the database of Project Trellis
(ECP5/tiledata/PLC2/bits.db).

Wires that are always connected get one number, so the fixed connections of the database disappear.  The numbers of
the wires around the slices are a formula, which `Slice.lean` uses; the others come after, in the order of their names.
"""
import re
import sys

STRIDE_X, STRIDE_Y, BIAS = 512, 512 * 256, 8


def layout():
    """name -> number, for the wires around the slices"""
    n = {}
    for i in range(8):
        k, h, s = i // 2, i % 2, "ABCD"[i // 2]
        for j, l in enumerate("ABCDM"):
            n[f"{l}{i}"] = 8 * j + i
        n[f"F{i}"], n[f"Q{i}"], n[f"F{i}_SLICE"] = 40 + i, 48 + i, 56 + i
        n[f"F{'X' if h else '5'}{s}_SLICE"] = 64 + i
    for k in range(4):
        n[f"CE{k}"], n[f"MUXCLK{k}"], n[f"MUXLSR{k}"] = 72 + k, 76 + k, 80 + k
    n["FCO"] = 87  # 84 + k is the carry that leaves slice k
    for k in range(2):
        n[f"CLK{k}"], n[f"LSR{k}"] = 88 + k, 90 + k
    return n  # 92 to 127: the inside of the slices


def split(name):
    """the tile that a name speaks of, and the name there"""
    m = re.match(r"([NSEW])(\d)_(.*)", name)
    if not m:
        return 0, 0, name
    d, k, base = m[1], int(m[2]), m[3]
    return {"N": (0, -k), "S": (0, k), "W": (-k, 0), "E": (k, 0)}[d] + (base,)


def main(path):
    muxes, fixed, cur = [], {}, None
    for line in open(path):
        w = line.split()
        if not w:
            cur = None
        elif w[0] == ".mux":
            cur = (w[1], [])
            muxes.append(cur)
        elif w[0] == ".fixed_conn":
            fixed[w[1]] = w[2]
        elif cur:
            cur[1].append(w[0])
    num = layout()
    driven = {split(s) for s, _ in muxes}
    assert not driven & {split(s) for s in fixed}, "a wire with two drivers"
    # a fixed connection that leaves the tile is the same in all tiles, so it can be followed from the other side
    follow = {split(s)[2]: (split(s), split(d)) for s, d in fixed.items()}

    def root(w):
        x, y, base = w
        if base in follow and base not in num:
            (sx, sy, _), (dx, dy, d) = follow[base]
            return root((x - sx + dx, y - sy + dy, d))
        return w

    srcs = sorted({root(split(s)) for _, l in muxes for s in l} | {root(split(s)) for s, _ in muxes})
    free = 128
    for _, _, base in sorted(srcs, key=lambda w: w[2]):
        if base not in num:
            num[base] = free
            free += 1
    assert free <= STRIDE_X

    def wire(name):
        x, y, base = root(split(name))
        return num[base] + STRIDE_X * (x + BIAS) + STRIDE_Y * (y + BIAS)

    print("""/-
Copyright (c) 2026 VCA Lab, EPFL. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# The routing of a logic tile of the ECP5

Written by `plc2.py` from the database of Project Trellis: do not edit.  Each multiplexer has the wire that it drives, and the wires that
it can choose from.  See `Wire.lean` for the numbers.
-/

namespace Graphiti.Ecp5

/-- A multiplexer of the routing: exactly one of its inputs can drive its output. -/
structure Mux where
  name : String
  sink : Nat
  /-- The wire reaches other tiles. -/
  out : Bool
  choices : List (String × Nat)

def plc2 : List Mux := [""")
    for i, (s, l) in enumerate(muxes):
        c = ", ".join(f'("{x}", {wire(x)})' for x in l)
        print(f'  ⟨"{s}", {wire(s)}, {str(bool(re.search("[HV]0[126]", s))).lower()}, [{c}]⟩{"," if i + 1 < len(muxes) else "]"}')
    print("""
/-- The inputs of the slices that no multiplexer of the tile drives by their own name. -/
def slicePins : List (String × Nat) := [""")
    pins = [f"{p}{i}_SLICE" for i in range(8) for p in "ABCDM"] + [f"DI{i}_SLICE" for i in range(8)]
    pins += [f"FX{p}{s}_SLICE" for p in "AB" for s in "ABCD"] + [f"{p}{k}_SLICE" for p in ("CE", "CLK", "LSR") for k in range(4)] + ["FCI_SLICE"]
    print("  " + ",\n  ".join(f'("{n}", {wire(n)})' for n in pins) + "]")
    print("\nend Graphiti.Ecp5")


main(sys.argv[1])
