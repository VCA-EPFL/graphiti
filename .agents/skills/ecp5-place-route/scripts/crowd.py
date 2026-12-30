"""crowd.py ROUTES X0 X1 Y0 Y1: how full the wiring is: the wires of 2 and 6 tiles that start in each group of 2x2 tiles and are used, in %.
Above 80 % the router takes detours; there it helps to move cells away, not to look for better gates."""
import collections, re, sys
X0, X1, Y0, Y1 = map(int, sys.argv[2:]); C = collections.Counter()
for l in open(sys.argv[1]):
    m = re.match(r'X(\d+)/Y(\d+)/[HV]0[26]', l)
    if m: C[int(m[1]), int(m[2])] += 1
print('      ' + ' '.join(f'{x:3d}' for x in range(X0, X1, 2)))   # a tile has 32 wires of 2 tiles and 16 of 6
for y in range(Y0, Y1, 2): print(f'{y:4d}  ' + ' '.join(f'{100 * sum(C[a, b] for a in (x, x + 1) for b in (y, y + 1)) / 4 / 48:3.0f}' for x in range(X0, X1, 2)))
