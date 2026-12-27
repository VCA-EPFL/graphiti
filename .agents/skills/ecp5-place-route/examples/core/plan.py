"""One tile for every two bits of an operand; 16 columns, 7 rows.  The adders are in the middle; the bits at both ends of the carry chain are nearest to them."""
import re
CROWD = 40
X, Y = 46, 24
ROW = {'x0': 0, 'x1': 1, 'x2': 3, 'x3': 5, 'x4': 6}; ADD = {'0': 2, '1': 4}
def col(b): p = b // 2; return 7 - p if p < 8 else 23 - p            # 0..7: bits 14..0, 8..15: bits 30..16
def place(g):
    for w, b in g.registers:
        if w in ROW: return X + col(b), Y + ROW[w]
    names = {o.label for o in g.outputs}; own = [re.fullmatch(r'(\w+)\[(\d+)\]', n) for n in names]; own = {(m[1], int(m[2])) for m in own if m}
    if g.carry: return X + 6.5, Y + ADD['0' if ('x0', 0) in g.sources or 'x0' in {w for w, _ in g.sources} else '1']
    for w, b in own | set(g.registers):
        if w[0] == 'l': c = col(b); return X + (c * 5 / 7 if c < 8 else 11 + (c - 8) * 4 / 7), Y + ADD[w[1]]
        if w[0] == 'f': return X + col(b), Y + (-1 if w < 'f2' else 3 if w == 'f2' else 7)
        if w[0] == 'e': return X + col(b), Y + ADD[w[1]]
        if w[0] == 's': return X + 7.5, Y + ROW['x' + w[1]]
        if w == 'c': return X + 7.5, Y + (2 if b < 4 else 4)
        if w == 'r': return X + col(b), Y + 8
        if w == 'o': return X + col(b), Y + 9
        if w == 'a': return X + b % 16, Y - 1 if b < 20 else Y + 8
def first(g):
    if g.carry: return 9
    w = {w for w, _ in g.registers}
    return 5 if w & set(ROW) else 4 if any(o.label[0] == 'l' for o in g.outputs) else 3 if any(x[0] == 's' for x in w) else 0
def letter(g):
    w = g.registers[0][0] if g.registers else ''
    return '+' if g.carry else w[1] if w in ROW else 'l' if any(o.label[0] == 'l' for o in g.outputs) else w[:1] or '-'
