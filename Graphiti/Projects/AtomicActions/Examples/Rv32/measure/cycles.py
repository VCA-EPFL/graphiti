"""cycles.py [NAME=VALUE ...]: how many cycles would another pipeline need?  A rough model over the instructions that the 8 programs run, to compare ideas before one is built.

  width=2   instructions per cycle        alu=1 shift=2 load=2   cycles until another instruction can use the result
  wrong=5   cycles lost by a wrong guess  cross=0                more cycles for a result that goes to the other one of the two pipelines
  address=0 more cycles if an address or a branch needs a result
Without arguments it is the processor `fast`: 23573 cycles, really 23714.  Single programs are up to 14 % off, so trust only the differences."""
import glob, math, os, sys
import programs

def decode(i):
    op, f = i & 127, i >> 12 & 7
    kind = {0x63: 'branch', 0x6f: 'jump', 0x67: 'jump to register', 3: 'load', 0x23: 'store'}.get(op, 'shift' if op in (0x13, 0x33) and f in (1, 5) else 'alu')
    use = ({i >> 15 & 31} if op in (0x13, 0x33, 0x67, 0x63, 3, 0x23) else set()) | ({i >> 20 & 31} if op in (0x33, 0x63, 0x23) else set())
    return kind, 0 if op in (0x63, 0x23) else i >> 7 & 31, use - {0}
ONE = {'branch', 'jump', 'jump to register', 'load', 'store'}   # they need the unit for addresses: one in each cycle

def cycles(trace, width=2, alu=1, shift=2, load=2, wrong=5, cross=0, address=0):
    ready, t, count, last, table, i = [(0, 0)] * 32, 0, [2] * 512, 0, {}, 0      # ready: when a register has its value, and from which pipeline
    late = {'shift': shift, 'load': load}
    def when(r, pipe, kind): at, of = ready[r]; return at + (cross if pipe != of else 0) + (address if kind in ONE and at >= t else 0)
    while i < len(trace):
        pc, (kind, rd, use) = trace[i]; t = max([t] + [when(r, 0, kind) for r in use]); group = [i]
        if width == 2 and i + 1 < len(trace) and trace[i + 1][0] == pc + 4 and kind not in ('branch', 'jump', 'jump to register'):
            k, d, u = trace[i + 1][1]
            if rd not in u and not (kind in ONE and k in ONE) and not (rd and rd == d) and all(when(r, 1, k) <= t for r in u): group.append(i + 1)
        for pipe, j in enumerate(group):
            pc, (kind, rd, use) = trace[j]; next = trace[j + 1][0] if j + 1 < len(trace) else pc
            if rd: ready[rd] = t + late.get(kind, alu), pipe
            if kind == 'branch':
                x, taken = (pc >> 2 ^ last << 1) & 511, next != pc + 4; guess = count[x] >= 2 and pc in table
                count[x] = min(3, count[x] + 1) if taken else max(0, count[x] - 1); last = (last << 1 | taken) & 63
                if taken: table[pc] = next
                if guess != taken: t += wrong
            elif kind in ('jump', 'jump to register'):
                if table.get(pc) != next: t += wrong
                table[pc] = next
        t += 1; i += len(group)
    return t

if __name__ == '__main__':
    known, s, options = {}, [], {k: int(v) for k, v in (a.split('=') for a in sys.argv[1:])}
    for f in sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/programs/*.bin')):
        if f.endswith('/dev.bin'): continue
        trace = []; programs.run(open(f, 'rb').read(), seen=lambda pc, i: trace.append((pc, known.setdefault(i, decode(i))))); s.append(math.log(cycles(trace, **options)))
    print(f'{math.exp(sum(s) / len(s)):.0f} cycles, geometric mean')
