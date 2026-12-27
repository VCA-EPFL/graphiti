"""The floorplan of the `fast` design, for .agents/skills/ecp5-place-route/scripts/floorplan.py: a butterfly around the row of the memories.

               columns 20-35            36-47                     48-65                                     66-71
  rows  5-11                                                      registers: ports of the first instruction
  rows 12-21   predictor, addresses     control, branch check     first adder and its operands              second half
  row  22      program                  queue                     data memory                               of the shifts
  rows 23-28   fetched words, pairing   decoder                   second adder and its operands
  rows 29-36                                                      registers: ports of the second instruction

- Both results go to all five operands, and a load too, so the two adders are as near as possible to the data memory.
- 8 bits of the value of an operand are 8 tables with the same two control registers: one tile, next to the 8 bits of the adder.
- A shift connects the bits b, 15-b, 16+b and 31-b, so these four are in one column (`fold`).  Those with the first and the last bit of the carry chain are nearest to it.
- The registers have one column for 4 bits, with all the ports, because each bit is written to all ports."""
import re
CROWD = 24
OPERANDS = {'C0': 12.3, 'A0': 13.6, 'B0': 18.3, 'A1': 24, 'B1': 27}     # their rows
VALUES = {'A0': 14, 'B0': 17, 'A1': 24, 'B1': 27}                       # 8 bits of the value of an operand are one tile, with the two registers that control them, next to 8 bits of the adder
ADDER = {'0': 15, '1': 25}; ADDER_X = 53                                # the rows of the adders, and where the carry begins; 8 bits are one tile
QUEUE = {'q0': (42.5, 20), 'q1': (42.5, 25), 'q2': (38, 20), 'q3': (38, 25)}
KEEP = {p + '.keep' for p in OPERANDS}; COMPUTE = KEEP | {'putLoad'}

def fold(b): b %= 32; b = min(b, 31 - b); return min(b, 15 - b)
def column(b): k = fold(int(b)); return 58.7 + k * 2 if k < 4 else 51.8 - (k - 4) * 2
def carry(b): return ADDER_X + (b + 1) / 8
def within(g, h): return ((g.cells[0] * 7919) % 101 / 100 - .5) * h     # somewhere in h rows
def within_bit(b): return (b // 16) * .4 - .2
def byte(b): return (b % 8 - 3.5) * .45

def register(w, b):
    p, _, f = w.partition('.')
    if w in KEEP: return column(b), OPERANDS[p]
    if p in VALUES and f in ('isLoad', 'flip'): return ADDER_X + b, VALUES[p]
    if p in OPERANDS: return (column(8 * b + 4), OPERANDS[p]) if f in ('isLoad', 'flip') else (46.5, OPERANDS[p])
    if p in QUEUE: return QUEUE[p][0] + byte(b), QUEUE[p][1] + b // 8 - 1.5
    if w in ('done0', 'mreqA', 'mmio_req_addr'): return 66, 17 + fold(b) * .6
    if w == 'done1': return column(b), 23.5            # in one slice with the last gate of the result of the second adder
    if w == 'putLoad': return 57 + byte(b), (20.5 if b % 16 < 8 else 23) + within_bit(b)
    if w in ('putD0', 'putD1', 'ram1175_4'): return column(b), 21
    if w in ('mmio_req_data', 'dataM'): return 66, 24 + fold(b) * .5
    row = {'link4': 11, 'unitPc': 11, 'target': 12, 'pcM': 12, 'guessPc': 13, 'goalM': 14, 'guessM': 15}.get(w)
    if row: return 44 + b / 8, row
    if w == 'elsewhere': return 36 + b / 8, 12
    if w in ('word0', 'word1', 'ibus_resp_data'): return 31 + byte(b), (18 if w == 'word1' else 24) + b % 32 // 8
    at = {'pc': (27, 15), 'newPc': (29, 14), 'askL': (27, 19), 'ibus_req_addr': (29, 19), 'goTarget': (31, 12), 'goNext': (30, 13), 'upTo': (34, 14), 'upPc': (34, 15)}.get(w)
    if at: return at[0] + byte(b), at[1] + b / 20
    if re.match(r'here|last|gid', w): return 35, 21 + b % 3
    if w == 'regsOf': return 45, 20 + b / 3

def memory(g, bits):
    m = re.search(r'ram(\d+)_(\d+)\[(\d+)', ' '.join(o.label for o in g.outputs))
    if not m: return None
    i, port, b = map(int, m.groups())
    if i in (1175, 1176): b = sum(bits) / len(bits) if bits else b; return 46.5 + [3, 1, 5, 4, 2, 6, 0, 7][int(b) // 4] * 2.4 + within(g, 2), {0: 8.5, 1: 6.5, 2: 30.5, 3: 32.5, 4: 35}[port] + (i == 1175) * .7
    if i == 1171: return 37 + b / 6, 16.5
    if i in (314, 320): return (30 if port else 26) + b / 8, 16 if i == 314 else 17
    return 33, 17

def place(g):
    used, by = {w for w, _ in g.sources}, {w for w, _ in g.reaches}; bits = sorted({b for w, b in g.reaches if w in KEEP}); reads = {b for w, b in g.sources if w in KEEP}
    if 3 in g.kinds: w, b = min(re.fullmatch(r'(.bus)_resp_data\[(\d+)\]', o.label).groups() for o in g.outputs if '_resp_data[' in o.label); return ((28 if int(b) >= 32 else 31) if w == 'ibus' else 55 if int(b) >= 16 else 58), 22
    if g.carry and len(g.cells) >= 30 and used & KEEP: u = '0' if 'A0.keep' in used else '1'; return ADDER_X + 2, ADDER[u] + (not by & {'mmio_req_addr', 'done1'})  # a comparison is outside
    if g.registers: return register(*g.registers[0])
    if not bits and 'memory' in by and not by & {'mmio_req_data', 'goal'}: return 58, 19.5 if used & KEEP else 21  # is this an address of the data memory?
    if 2 in g.kinds: return memory(g, bits)
    to, of = by & KEEP, sorted(w[:2] for w in used & KEEP)
    if len(bits) == 1 and (len(to) == 1 or to == {'B0.keep', 'C0.keep'}):   # the choice of an operand; what comes from the registers is below
        return (column(bits[0]), OPERANDS[min(to)[:2]] + within(g, 1)) if any(o.into_register for o in g.outputs) else (column(bits[0]), (29 if min(to)[1] == '1' else 11) + within(g, 2))
    if to and len(of) == 1 and len(reads) == 1: b, = reads; return (ADDER_X + b // 8, VALUES[of[0]]) if of[0] in VALUES and is_value(g) else ((carry(b) + column(b)) / 2, OPERANDS[of[0]])
    if to and of and len(bits) == 1: return column(bits[0]), (24.5 if of[0][1] == '1' else 16) + within(g, 3)
    if to and used & {'by0', 'by1', 'turn0', 'turn1'}: return 67.5 + (sum(map(column, bits)) / len(bits) - 55) * .25, (17 if 'by0' in used else 24) + within(g, 7)
    whose = {w[:2] for w in by if w[2:3] == '.' and w[:2] in OPERANDS}
    if len(whose) == 1 and not bits: return 45.5 + within(g, 2), OPERANDS[whose.pop()]
    if not bits and len(by) < 9 and 'memory' not in by and any(w[:3] in ('q0.', 'q1.') for w in used) and any(w[:3] in ('c0.', 'c1.') for w in by): return 46 + within(g, 3), 25 if any(w[:3] == 'q1.' for w in used) else 17
    if len(g.reaches) == 1: (w, b), = g.reaches; return None if w.endswith(('isLoad', 'flip')) else register(w, b)

def is_value(g): return any({w[3:] for w, _ in o.sources} & {'isLoad'} and len(o.sources) <= 5 for o in g.outputs)

def first(g):  # the values of the operands and the results, then the loaded word, then the way between them, then the registers of the operands
    if g.carry and {w for w, _ in g.sources} & KEEP: return 5
    if any(w == 'putLoad' for w, _ in g.registers): return 2.8
    if any(w[2:] in ('.isLoad', '.flip') for w, _ in g.registers): return 4
    if any(w[2:] == '.keep' for w, _ in g.sources) and is_value(g) and 0 in g.kinds: return 3.5
    p = 0
    for o in g.outputs:
        to, of = {w for w, _ in o.reaches} & KEEP, {w for w, _ in o.sources}; result = len({b for w, b in o.reaches if w in KEEP}) == 1 and len(to) == 5 and bool(of & KEEP)
        if 0 in g.kinds: p = max(p, 3 if (result and o.inputs >= 5) or (o.inputs >= 4 and len(o.sources) <= 5 and 'putLoad' in of and of & KEEP) else 2.5 if result else 1 if o.into_register else 0)
    return p

def letter(g):
    used, by, own = {w for w, _ in g.sources}, {w for w, _ in g.reaches}, g.registers[0][0] if g.registers else ''; name = lambda w: w[0].upper() if w[1] == '0' else w[0].lower()
    if own in KEEP: return name(own)
    if own: return own[1] if re.match(r'q\d', own) else {'putLoad': 'L', 'done0': 'D', 'done1': 'D', 'mmio_req_addr': 'D'}.get(own, 'w' if own.startswith('word') else 'p' if re.match('pc|newPc|go|ask|up', own) else '-')
    if 2 in g.kinds: return 'r' if by & KEEP else 't'
    if g.carry: return '+' if used & KEEP else '-'
    if by & KEEP: return name(min(by & KEEP)) if len(by & KEEP) == 1 else '=' if used & KEEP else 's'
    if by and all(re.match(r'q\d', w) for w in by) and not any('joins' in w for w in by): return min(by)[1]
    return 'j' if any('joins' in w for w in by) else '?' if 'guessM' in used else '-'
