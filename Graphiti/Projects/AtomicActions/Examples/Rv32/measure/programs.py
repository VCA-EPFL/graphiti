"""Random RV32I programs, and an instruction simulator that gives their results.

programs.py DIR N      writes DIR/r0.bin ... with the results in DIR/results.txt
programs.py DIR N 4K   the same for memories of 4 KB, a program that cannot be written, and also with the programs of this folder
programs.py FILE.bin   prints each register write of one program: register, value, address"""
import glob, os, random, struct, sys


def program(seed, small=False):
    R = random.Random(seed)
    code = []
    imm = lambda op, f3, rd, a, i: (i & 0xfff) << 20 | a << 15 | f3 << 12 | rd << 7 | op
    reg3 = lambda f7, f3, rd, a, b: f7 << 25 | b << 20 | a << 15 | f3 << 12 | rd << 7 | 0x33
    store = lambda f3, a, b, i: (i >> 5 & 127) << 25 | b << 20 | a << 15 | f3 << 12 | (i & 31) << 7 | 0x23
    upper = lambda op, rd, i: i << 12 | rd << 7 | op
    branch = lambda f3, a, b, o: ((o >> 12 & 1) << 31 | (o >> 5 & 63) << 25 | b << 20 | a << 15 | f3 << 12 |
                                  (o >> 1 & 15) << 8 | (o >> 11 & 1) << 7 | 0x63)
    jal = lambda rd, o: ((o >> 20 & 1) << 31 | (o >> 1 & 1023) << 21 | (o >> 11 & 1) << 20 | (o >> 12 & 255) << 12 |
                         rd << 7 | 0x6f)
    # x31: the data, x30: the device, x29: how many rounds are left, x28: the result
    code += [imm(0x13, 0, 31, 0, 2032) if small else upper(0x37, 31, 8), upper(0x37, 30, 0x80000), imm(0x13, 0, 29, 0, 12), imm(0x13, 0, 28, 0, 0)]
    for r in range(1, 16):
        code += [upper(0x37, r, R.getrandbits(20)), imm(0x13, 0, r, r, R.getrandbits(12))]
    top = len(code)
    reg = lambda: R.choice([0] + list(range(1, 8)) * 2)
    offset = lambda f: R.randrange(64) * 4 + (0 if f == 2 else R.choice([0, 2]) if f in (1, 5) else R.randrange(4))
    for _ in range(250):
        x, rd, a, b = R.random(), reg(), reg(), reg()
        if x < .28:
            f = R.randrange(8)
            code.append(reg3(0x20 if f in (0, 5) and R.random() < .5 else 0, f, rd, a, b))
        elif x < .5:
            f, i = R.randrange(8), R.getrandbits(12)
            if f in (1, 5):
                i = i & 31 | (0x400 if f == 5 and R.random() < .5 else 0)
            code.append(imm(0x13, f, rd, a, i))
        elif x < .66:
            f = R.choice([0, 1, 2, 4, 5])
            code.append(imm(3, f, rd, 31, offset(f)))
        elif x < .8:
            f = R.randrange(3)
            code.append(store(f, 31, b, offset(f)))
        elif x < .92:
            code.append(branch(R.choice([0, 1, 4, 5, 6, 7]), a, b, 4 * R.randrange(1, 5)))
        elif x < .95:
            code.append(jal(rd, 4 * R.randrange(1, 4)))
        elif x < .97:
            code.append(upper(R.choice([0x37, 0x17]), rd, R.getrandbits(20)))
        else:  # jalr over one instruction
            code += [imm(0x13, 0, 0, 0, 0)] * 5 + [upper(0x17, 9, 0), imm(0x67, 0, rd, 9, 12 + R.randrange(2)),
                                                 imm(0x13, 0, rd, rd, 1)]
        if R.random() < .35:
            code.append(reg3(0, 0, 28, 28, rd) if R.random() < .25 else imm(0x13, 0, 0, 0, 0))
    code += [imm(0x13, 0, 0, 0, 0)] * 6
    for r in range(1, 8):
        code += [imm(0x13, 1, 10, 28, 5), imm(0x13, 5, 11, 28, 27), reg3(0, 6, 28, 10, 11), reg3(0, 4, 28, 28, r)]
    for o in range(0, 256, 16):
        code += [imm(3, 2, 12, 31, o), reg3(0, 0, 28, 28, 12)]
    code.append(imm(0x13, 0, 29, 29, -1))
    code += [branch(0, 29, 0, 8), jal(0, 4 * (top - len(code) - 1)), store(2, 30, 28, 0), jal(0, 0)]
    return struct.pack('<%dI' % len(code), *code)


def run(binary, trace=None, small=False, seen=None):
    """The word that the program stores to the device."""
    m = list(struct.unpack('<%dI' % (len(binary) // 4), binary)) + [0] * (16384 - len(binary) // 4)
    p = m[:] if small else m
    x, pc, M = [0] * 32, 0, 0xffffffff
    sx = lambda v, n: (v & (1 << n) - 1) - ((v >> n - 1 & 1) << n)
    while True:
        i = p[pc >> 2 & 16383]
        if seen: seen(pc, i)
        op, f, rd, a, b = i & 127, i >> 12 & 7, i >> 7 & 31, x[i >> 15 & 31], x[i >> 20 & 31]
        next, v = pc + 4 & M, None
        if op in (0x13, 0x33):
            c, alt = (sx(i >> 20, 12) & M, f == 5 and i >> 30 & 1) if op == 0x13 else (b, i >> 30 & 1)
            v = [a - c if alt else a + c, a << (c & 31), sx(a, 32) < sx(c, 32), a < c, a ^ c,
                 (sx(a, 32) if alt else a) >> (c & 31), a | c, a & c][f]
        elif op == 0x37: v = i & ~0xfff
        elif op == 0x17: v = pc + (i & ~0xfff)
        elif op == 0x6f:
            v, next = next, pc + sx((i >> 31) << 20 | (i >> 12 & 255) << 12 | (i >> 20 & 1) << 11 | (i >> 21 & 1023) << 1, 21)
        elif op == 0x67: v, next = next, a + sx(i >> 20, 12) & ~1
        elif op == 0x63:
            taken = [a == b, a != b, 0, 0, sx(a, 32) < sx(b, 32), sx(a, 32) >= sx(b, 32), a < b, a >= b][f]
            if taken: next = pc + sx((i >> 31) << 12 | (i >> 7 & 1) << 11 | (i >> 25 & 63) << 5 | (i >> 8 & 15) << 1, 13)
        elif op == 3:
            at = a + sx(i >> 20, 12)
            assert not small or 0 <= at < 4096
            w = m[at >> 2 & 16383] >> 8 * (at & 3)
            v = [sx(w, 8), sx(w, 16), w, 0, w & 255, w & 65535][f]
        elif op == 0x23:
            at = a + sx(i >> 25 << 5 | rd, 12) & M
            if at >> 31: return b
            assert not small or at < 4096
            k = [0xff, 0xffff, M][f] << 8 * (at & 3)
            m[at >> 2 & 16383] = m[at >> 2 & 16383] & ~k | b << 8 * (at & 3) & k
        else: raise ValueError(f'{i:08x} at {pc:x} is no instruction')
        if v is not None and rd:
            x[rd] = v & M
            if trace: trace(rd, x[rd], pc)
        pc = next & M


if __name__ == '__main__':
    if sys.argv[1].endswith('.bin'):
        run(open(sys.argv[1], 'rb').read(), lambda r, v, pc: print(f'{r} {v:08x} {pc:x}'))
    else:
        small, all = len(sys.argv) > 3, {f'r{k}': program(k, len(sys.argv) > 3) for k in range(int(sys.argv[2]))}
        for f in glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/programs/*.bin') if small else []:
            p = open(f, 'rb').read()
            assert p[:4] == struct.pack('<I', 0x10137)  # the stack starts at 0x10000, now at 0x1000
            if f[-8:] != '/dev.bin': all[os.path.basename(f)[:-4]] = struct.pack('<I', 0x1137) + p[4:]
        with open(sys.argv[1] + '/results.txt', 'w') as results:
            for name, p in all.items():
                open(f'{sys.argv[1]}/{name}.bin', 'wb').write(p)
                print(f'{name} {run(p, small=small):08x}', file=results)
