"""config.py FILE.config NAME: write a configuration of nextpnr as a list of tiles for Lean (`Block` in `Chip.lean`), on the standard output.

Nothing is left out, except comments, bits that the database does not know (`unknown:`), and what the block memories hold at first.  The connections of a tile get the order that `settings` expects,
which is the one of the database.
"""
import os
import re
import sys

HERE = os.path.dirname(os.path.abspath(__file__))


def order(file):
    return {n: i for i, n in enumerate(re.findall(r'⟨n!"([^"]+)"', open(f"{HERE}/../Database/{file}.lean").read()))}


def main(path, name):
    plc, cib = order("Plc2"), order("Cib")
    out, groups, cur = [], [], None
    for line in open(path):
        w = line.split()
        if w and w[0] in (".tile", ".tile_group"):  # a block memory is a group of tiles, and has the name of the first one
            cur = (w[1], [], [], [])
            (out if w[0] == ".tile" else groups).append(cur)
        elif not w or w[0][0] == ".":
            cur = None
        elif cur and w[0] == "arc:":
            cur[1].append((w[1], w[2]))
        elif cur and w[0] == "word:":
            cur[2].append((w[1], w[2]))
        elif cur and w[0] == "enum:":
            if (w[1], w[2]) not in cur[3]:
                cur[3].append((w[1], w[2]))
    show(name, out, plc, cib)
    if groups:
        show(name + "Memories", groups, plc, cib)


def show(name, tiles, plc, cib):
    print(f"def {name} : List Block := [")
    rows = []
    for tile, arcs, words, enums in tiles:
        kind = tile.split(":")[1]
        m = re.search(r"R(\d+)C(\d+)", tile)
        key = plc if kind == "PLC2" else cib if "CIB" in kind else {}
        arcs.sort(key=lambda a: (key.get(a[0], 0), a[0]))
        names = lambda l: "[" + ", ".join(f'(n!"{a}", n!"{b}")' for a, b in l) + "]"
        rows.append(f'  ⟨n!"{tile}", n!"{kind}", {m[2]}, {m[1]}, {names(arcs)}, ' + "[" + ", ".join(f'(n!"{a}", 0b{b})' for a, b in words) + f"], {names(enums)}⟩")
    print(",\n".join(rows) + "]")


main(*sys.argv[1:3])
