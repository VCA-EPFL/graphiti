#!/usr/bin/env python3
"""find.py QUESTION NAMES OUT.proof [HINTS]
Finds why a mapped netlist does the same as the proved one, for Load.lean, which describes the format.  Nothing here has to be trusted.

1. Registers that seem to have the same value in every cycle form a class: start with one class, and split it as long as the next values differ
   in a simulation with random values.
2. In a random simulation, nodes with the same values are candidates to be equal.  From the inputs to the outputs, each node is replaced
   by an earlier one if a table over at most K nodes shows that they are equal.  A counterexample of the SAT solver that comes with Lean
   gives better random values.
3. Where no small table is enough, the proof is a decision diagram: its nodes are more gates, and small tables show each of its steps.
4. Only the steps that the outputs and the registers need are written.

HINTS is for a netlist that uses more than equal registers (`Invariants.lean`).  Its names of nodes are those of QUESTION:
- `same`: [register, register of the proved netlist, inverted], and `constant`: [register, value].  Then step 1 is not done;
- `guards`: [register, table, registers]: the register is always this gate over registers;
- `ties`: [wire, wire]: this input that only the proved netlist has gets the values of a wire of the mapped netlist.
- `lemmas`: [wire, [table, wires]]: the wire is always this gate, where `self` is what the wire was before.  From there on it is replaced by the gate.
- `first`: registers that choose between others: they are the first ones in a diagram.
- `masked`: registers: data for small memories that depends on them has to be the same only when there is a write.
- `ports`: {wire of the proved netlist: the name of its input port}, for `ties`.
The address pins of the small memories can then be in any order.  What is not equal is described with `words`: {wire of the proved netlist: [name, bit]}.

If the environment has FIND_KEEP, this file keeps the result of the sweep, and the next run starts from there: for work on the diagrams."""
import json, sys, random, collections, subprocess, glob, os, time, pickle
sys.setrecursionlimit(100000); random.seed(1)
CAD = sorted(glob.glob(os.path.expanduser('~/.elan/toolchains/*/bin/cadical')))[-1]
Q = json.load(open(sys.argv[1])); H = json.load(open(sys.argv[4])) if len(sys.argv) > 4 else None; names = json.load(open(sys.argv[2])); K, K2 = 12, 20
guards, extra = {}, []
if H:   # the gates of the guards, for this cycle and the next
    at = {x[0]: n for n, x in enumerate(Q['nodes']) if x[0]}
    def gate_of(t, l): extra.append((t, *l)); Q['nodes'].append([0, 0, t, *l]); return len(Q['nodes']) - 1
    for q, t, l in H['guards']:
        l = [at[i] for i in l]; l0, l1 = l + [0] * (4 - len(l)), [i + 1 for i in l] + [0] * (4 - len(l))
        guards[at[q]] = [(gate_of(u, l0), gate_of(u, l1)) for u in (t, 65535 ^ t)]
masks = {}
if H and H['masked']:   # the gates for data that counts only if there is a write
    l = Q['nodes']; reach = {at[x]: True for x in H['masked']}; wide = {i: w for i, w, _ in Q['mems']}
    def reaches(n):
        if n not in reach: reach[n] = False; reach[n] = any([reaches(i) for i in l[n][3:] if i])
        return reach[n]
    memory = lambda i, what, r, b: at[3 + 4 * (b + 256 * (r + 256 * 16 * (what + 8 * i)))]
    for j, ((wre, wad, di, rad, out), name) in enumerate(zip(Q['rams'], names['rams'])):
        cell, p, k = name.rsplit('.', 2); i = int(cell.rsplit('_', 1)[1]); cols = (wide[i] + 3) // 4; r, c = int(k) // cols, int(k) % cols
        for t in range(4):
            if 4 * c + t < wide[i] and reaches(d := memory(i, 3, 0, 4 * c + t)): masks[j, t] = (gate_of(0x8888, [wre, di[t], 0, 0]), gate_of(0x8888, [memory(i, 4, r, 0), d, 0, 0]))
N = len(Q['nodes']); ident = [x[0] for x in Q['nodes']]; kind = [x[1] for x in Q['nodes']]
f = [x[2] for x in Q['nodes']]; ins = [x[3:] for x in Q['nodes']]
at = {i: n for n, i in enumerate(ident) if i}
mem = lambda i, what, p, r, b: at[3 + 4 * (b + 256 * (r + 256 * (p + 16 * (what + 8 * i))))]
known = {n: l for n, l in Q['known']}
if H: known.update((at[a], 2 * at[b]) for a, b in H['ties'])
regs = [n for n in range(N) if kind[n] >= 2]; guard = {}
if H:   # each register: its class, and is it inverted
    pair = {q: (q, False) for q in regs}
    for a, b, i in H['same']: pair[at[a]] = (at[b], bool(i))
    def root(q):
        b, i = pair[q]
        if b == q or b == 0: return b, i
        c, j = root(b); return c, i != j
    for a, x in H['constant']: b, i = root(at[a]); pair[b] = (0, bool(x) != i)
    pair = {q: root(q) for q in regs}
    guard = {q: guards[b][i] for q, (b, i) in pair.items() if b in guards}; known.update((q, 2 * z) for q, (z, _) in guard.items())
    regs = [q for q in regs if q not in guard]
say = lambda *a: print(*a, file=sys.stderr, flush=True)

# inputs that the table ignores do not count
for n in range(N):
    if ins[n]:
        for j in range(4):
            m = [0x5555, 0x3333, 0x0F0F, 0x00FF][j]; s = 1 << j
            if (f[n] & m) == ((f[n] >> s) & m): ins[n][j] = 0

# the small memories
width = {i: w for i, w, _ in Q['mems']}; rams = []; ram_of = {}
for (wre, wad, di, rad, out), name in zip(Q['rams'], names['rams']):
    cell, p, k = name.rsplit('.', 2); i = int(cell.rsplit('_', 1)[1]); w = width[i]; p, k = int(p), int(k)
    cols = (w + 3) // 4; r, c = k // cols, k % cols
    reads = [mem(i, 0, p, r, 4 * c + t) if 4 * c + t < w else 0 for t in range(4)]
    rams.append(dict(i=i, p=p, r=r, c=c, ra=mem(i, 1, p, 0, 0), wa=mem(i, 2, 0, 0, 0), wd=mem(i, 3, 0, 0, 4 * c), en=mem(i, 4, 0, r, 0),
                     reads=reads, wre=wre, wad=wad, di=di, rad=rad, w=w))
    for o, d in zip(out, reads):
        if d: ram_of[o] = (len(rams) - 1, d)

lemma_at = {at[i]: g for i, g in H['lemmas']} if H else {}
wires_of = lambda g: [x for i in g[1] for x in ([] if i == 'self' else wires_of(i) if isinstance(i, list) else [at[i]])]
deps = lambda n: ins[n] + wires_of(lemma_at[n]) if n in lemma_at else ins[n] if ins[n] else rams[ram_of[n][0]]['rad'] if n in ram_of else [known[n] // 2] if n in known else []
topo, seen = [], [0] * N
for r in range(N):
    st = [(r, 0)]
    while st:
        n, done = st.pop()
        if done: topo.append(n); seen[n] = 2; continue
        if seen[n]: continue
        seen[n] = 1; st.append((n, 1)); st += [(i, 0) for i in deps(n) if not seen[i]]
level, depth = [0] * N, [0] * N  # depth: how many memories are read before
for n in topo:
    d = deps(n)
    level[n] = 1 + max([level[i] for i in d], default=0); depth[n] = max([depth[i] for i in d], default=0) + (n in ram_of)

def ev(t, vs, full):
    "the table t of the values vs"
    def go(t, k):
        if k == 0: return full if t & 1 else 0
        h = 1 << (k - 1); lo, hi = t & ((1 << h) - 1), t >> h
        if lo == hi: return go(lo, k - 1)
        a, b, v = go(lo, k - 1), go(hi, k - 1), vs[k - 1]
        return a ^ ((a ^ b) & v)
    return go(t, 4)
def simulate(src, full):
    "src: the values of the nodes without gates"
    v = [0] * N
    for n in topo:
        if ins[n]: v[n] = ev(f[n], [v[i] for i in ins[n]], full)
        elif n in known: v[n] = v[known[n] // 2] ^ (full if known[n] & 1 else 0)
        elif n in ram_of: v[n] = v[ram_of[n][1]]
        elif n: v[n] = src(n)
    return v
def noise(bits):
    r = random.getrandbits; return random.choice([lambda: r(bits), lambda: r(bits) & r(bits) & r(bits), lambda: r(bits) | r(bits) | r(bits)])()

def table(k, memo={}):
    "the values of k free inputs in all 2^k rows"
    if k not in memo:
        memo[k] = []
        for i in range(k):
            m, s = ((1 << (1 << i)) - 1) << (1 << i), 2 << i
            while s < 1 << k: m |= m << s; s *= 2
            memo[k].append(m)
    return memo[k]

# 1. classes of registers; class 0 has the registers that keep their first value
cls = {q: 0 for q in regs}; inv = {q: kind[q] == 3 for q in regs}
if H: cls = {q: pair[q][0] for q in regs}; inv = {q: pair[q][1] for q in regs}
def split(v, full):
    if H: return False
    ids, new = {(0, 0): 0}, {}
    for q in regs:
        k = (cls[q], v[q + 1] ^ (full if inv[q] else 0)) if cls[q] or v[q + 1] ^ (full if inv[q] else 0) else (0, 0)
        new[q] = ids.setdefault(k, len(ids))
    changed = len({0, *new.values()}) != len({0, *cls.values()}); cls.update(new); return changed
def classes(bits=2048):
    calm = 0; full = (1 << bits) - 1
    while calm < 8:
        X = collections.defaultdict(lambda: noise(bits)); X[0] = 0
        calm = 0 if split(simulate(lambda n: X[cls[n]] ^ (full if inv[n] else 0) if kind[n] else noise(bits), full), full) else calm + 1
classes()

# 2. a sweep
base = len(extra)
def new_gate(t, l):
    ins.append(l); f.append(t); level.append(1 + max(level[i] for i in l)); extra.append((t, *l)); return len(ins) - 1
def sweep(v, full):
    for l, k in (ins, N), (f, N), (level, N), (extra, base): del l[k:]
    when, lemmas = {}, []
    def lemma(n):
        l = R(n); h = l // 2; assert ins[h] and h < N
        old = new_gate(f[h] ^ (65535 if l & 1 else 0), ins[h])
        build = lambda g: new_gate(g[0], (x := [old if i == 'self' else build(i) if isinstance(i, list) else at[i] for i in g[1]]) + [0] * (4 - len(x)))
        y = build(lemma_at[n]); change = {x: (R(x), 2 * y ^ (R(x) ^ l)) for x in [*(x for x in rep if rep[x] // 2 == h), h]}
        lemmas.append((n, l, y, change)); rep.update((x, z) for x, (_, z) in change.items())
    rep = {}; steps = {}; cexs = []; hard = []
    R = lambda n: rep.get(n, 2 * n)
    for n, l in known.items(): rep[n] = l
    head = {}
    for q in regs:
        if cls[q] == 0: rep[q] = int(inv[q])
        elif cls[q] in head: rep[q] = 2 * head[cls[q]] ^ (inv[q] != inv[head[cls[q]]])
        else: head[cls[q]] = q
    links = {q: rep[q] for q in regs if q in rep}
    def IN(n): return [R(i) for i in ins[n]]
    def cone(roots, leaves):
        seen, out = set(leaves) | {0}, []
        def go(x):
            if x in seen: return
            seen.add(x)
            for l in IN(x): go(l // 2)
            out.append(x)
        for r in roots: go(r)
        return out
    def wrong(a, l, leaves):
        "how many rows of the table over the leaves tell a and l apart"
        k = len(leaves); full = (1 << (1 << k)) - 1; tt = {0: 0, **dict(zip(leaves, table(k)))}
        for x in cone([a, l // 2], leaves): tt[x] = ev(f[x], [tt[i // 2] ^ (full if i & 1 else 0) for i in IN(x)], full)
        return bin(tt[a] ^ tt[l // 2] ^ (full if l & 1 else 0)).count('1') / (1 << k)
    def check(a, l, leaves): return wrong(a, l, leaves) == 0
    def window1(a, l, K, mode):
        A, B = {a}, {l // 2} - {0}
        def expand(L, t):
            L.remove(t); L.update(i // 2 for i in IN(t) if i > 1)
        for _ in range(300):
            L = A | B
            if (mode == 0 or not A ^ B) and len(L) <= K:
                ls = sorted(L)
                if check(a, l, ls): return ls
            cand = [x for x in (A ^ B if mode and A ^ B else L) if ins[x]] or [x for x in L if ins[x] and mode]
            if not cand: return None
            if mode == 2: t = min(cand, key=lambda x: (len({i // 2 for i in IN(x)} - L - {0}), -level[x], x))
            else: t = max(cand, key=lambda x: (level[x], x))
            if t in A: expand(A, t)
            if t in B: expand(B, t)
    def descend(a, l, K, small):
        "from the first common nodes backwards, along the inputs that rule out most of the wrong rows"
        A, B = {a}, {l // 2} - {0}
        def expand(L, t):
            L.remove(t); L.update(i // 2 for i in IN(t) if i > 1)
        while A ^ B:
            c = [x for x in A ^ B if ins[x]]
            if not c or len(A | B) > small and len(c) < len(A ^ B): break
            t = max(c, key=lambda x: (level[x], x))
            if t in A: expand(A, t)
            if t in B: expand(B, t)
        L = A | B
        if len(L) > K: return None
        for _ in range(60):
            if check(a, l, sorted(L)): return sorted(L)
            c = [M for t in L if ins[t] and len(M := L - {t} | {i // 2 for i in IN(t) if i > 1}) <= K]
            if not c: return None
            L = min(c, key=lambda M: (wrong(a, l, sorted(M)) * (1 + 1e-4 * (len(M) > len(L))), len(M), sum(level[x] for x in M)))
        return None
    def window(a, l, K): return next((w for m in (0, 1, 2) if (w := window1(a, l, K, m)) is not None), None)
    def sat(a, l):
        c = []; V = {0: 1}; c.append([-1]); st = [a, l // 2]; done = {0}; lit = lambda l: (-1 if l & 1 else 1) * V.setdefault(l // 2, len(V) + 1)
        while st:
            x = st.pop()
            if x in done: continue
            done.add(x); y = lit(2 * x)
            if not ins[x]: continue
            vs = [lit(i) for i in IN(x)]; st += [i // 2 for i in IN(x)]
            for m in range(16): c.append([(-vs[j] if m >> j & 1 else vs[j]) for j in range(4)] + [y if f[x] >> m & 1 else -y])
        A, B = lit(2 * a), lit(l); c += [[A, B], [-A, -B]]
        r = subprocess.run([CAD, '-q', '-t', '20'], input=f'p cnf {len(V)} {len(c)}\n' + ''.join(' '.join(map(str, x)) + ' 0\n' for x in c), capture_output=True, text=True)
        if r.returncode == 20: return 'equal'
        if r.returncode != 10: return 'timeout'
        val = {abs(int(t)): int(t) > 0 for l in r.stdout.splitlines() if l[:1] == 'v' for t in l[1:].split() if t != '0'}
        return {x: val.get(V[x], False) for x in done if x in V and not ins[x]}
    sig = collections.defaultdict(list); sig[0].append(0)
    for n in sorted((n for n in range(N) if n), key=lambda n: (depth[n], level[n], n)):
        if n in rep: continue
        if n in ram_of:
            rep[n] = R(ram_of[n][1]); continue
        when[n] = len(when); x = v[n]; neg = x & 1; x ^= full if neg else 0; tries = 0; found = False
        if ins[n] or not kind[n]:
            for c in sig[x] if ins[n] else []:
                l = R(c // 2) ^ (c & 1) ^ neg
                w = window(n, l, K) or next((w for k in (12, 16) for m in (4, 7, 99) if (w := descend(n, l, k, m))), None) or window(n, l, K2)
                if w is not None: rep[n] = l; steps[n] = (l, w); found = True; break
                s = sat(n, l)
                if s == 'equal': rep[n] = l; hard.append((n, l)); found = True; break
                if s == 'timeout': say('timeout', n, l); continue
                cexs.append(s); tries += 1
                if tries > 3: break
        if not found: sig[x].append(2 * n ^ neg)
        if n in lemma_at: lemma(n)
    return rep, steps, hard, cexs, links, (when, lemmas)

bits = 1 << 14; full = (1 << bits) - 1; X = collections.defaultdict(lambda: noise(bits)); X[0] = 0
v = simulate(lambda n: X[cls[n]] ^ (full if inv[n] else 0) if kind[n] else noise(bits), full)
turns = []
for r in rams if H else []:   # the order of the address pins
    fit = [[j for j in range(4) if v[r['wad'][j]] == v[r['wa'] + t] and v[r['rad'][j]] == v[r['ra'] + t]] for t in range(4)]
    p = [x[0] if x else t for t, x in enumerate(fit)]
    if sorted(p) != [0, 1, 2, 3]: say('the address of', r, 'has other bits', fit); p = [0, 1, 2, 3]
    turns.append(p); r['wad'] = [r['wad'][j] for j in p]; r['rad'] = [r['rad'][j] for j in p]
KEEP = os.environ.get('FIND_KEEP')
for it in range(20) if not (KEEP and os.path.exists(KEEP)) else []:
    t = time.time(); rep, steps, hard, cexs, links, more = sweep(v, full)
    say(f'pass {it}: {len(steps)} steps, {len(hard)} only by SAT, {len(cexs)} counterexamples, {time.time() - t:.0f} s')
    if not cexs and not split(v, full): break
    if not cexs: continue
    B = 16; tot = B * len(cexs); fa = (1 << tot) - 1; memo = {}
    def near(n):
        x = 0; k = cls[n] if kind[n] else ('n', n)
        if k == 0: return fa if inv[n] else 0
        if k not in memo:
            for i, z in enumerate(cexs):
                b = z.get(n); b = random.getrandbits(1) if b is None else b ^ (inv[n] if kind[n] else 0)
                r = random.getrandbits; x |= (((1 << B) - 1 if b else 0) ^ (r(B) & r(B) & r(B) & r(B) & ~1)) << (i * B)
            memo[k] = x
        return memo[k] ^ (fa if kind[n] and inv[n] else 0)
    # a class has its value in the counterexample at the register that stands for it
    for q in regs:
        if q not in links: near(q)
    w = simulate(near, fa)
    v = [a | b << bits for a, b in zip(v, w)]; bits += tot; full = (1 << bits) - 1; split(v, full)

if KEEP and not os.path.exists(KEEP): pickle.dump((rep, steps, hard, links, more, ins, f, level, extra), open(KEEP, 'wb'))
elif KEEP: rep, steps, hard, links, more, ins, f, level, extra = pickle.load(open(KEEP, 'rb'))

# 3. decision diagrams
when, lemmas = more; final = rep; R = lambda n: rep.get(n, 2 * n)
def at_time(k):
    "the replacements before the node with the number k"
    global rep
    rep = dict(final)
    for n, _, _, change in reversed(lemmas):
        if when[n] >= k: rep.update((x, z) for x, (z, _) in change.items())
def cone(roots, leaves):
    seen, out = set(leaves) | {0}, []
    def go(x):
        if x in seen: return
        seen.add(x)
        for i in ins[x]: go(R(i) // 2)
        out.append(x)
    for r in roots: go(r)
    return out
class Diagram:
    """The functions of some gates over the leaves, in this order.  A function is a literal: a leaf, or a node (leaf, literal if 1, literal if 0).
    `parts` has the pairs (table, literals) that were met, each with its result."""
    def __init__(self, order, gates, most):
        self.pos = {x: i for i, x in enumerate(order)}; self.node = {}; self.key = {}; self.parts = {}; self.most = most; self.fresh = -1
        self.val = {0: 0, **{x: 2 * x for x in order}}
        for g in gates: self.val[g] = self.of(f[g], [self.val[R(i) // 2] ^ (R(i) & 1) for i in ins[g]])
    def top(self, l): return self.pos.get(self.node.get(l // 2, (l // 2,))[0], 1 << 30) if l not in (0, 1) else 1 << 30
    def half(self, l, x, b):
        if l in (0, 1): return l
        if l // 2 == x: return b ^ (l & 1)
        n = self.node.get(l // 2); return n[2 - b] ^ (l & 1) if n and n[0] == x else l
    def make(self, x, hi, lo):
        if hi == lo: return hi
        s = hi & 1; k = (x, hi ^ s, lo ^ s)
        if k == (x, 0, 1): return 2 * x ^ 1 ^ s
        if k not in self.key: self.key[k] = self.fresh; self.node[self.fresh] = k; self.fresh -= 1
        return 2 * self.key[k] ^ s
    def simple(self, t, ls):
        "the same function, without constants, negations and inputs that do not count; or its literal"
        ls = list(ls)
        for j in range(4):
            m = [0x5555, 0x3333, 0x0F0F, 0x00FF][j]; s = 1 << j; lo, hi = t & m, t >> s & m
            if ls[j] == 0: hi = lo
            elif ls[j] == 1: lo = hi
            elif ls[j] & 1: lo, hi = hi, lo; ls[j] ^= 1
            t = lo | hi << s
            if lo == hi: ls[j] = 0
        if t in (0, 65535): return t & 1
        for j in range(4):
            p = [0xAAAA, 0xCCCC, 0xF0F0, 0xFF00][j]
            if ls[j] and t in (p, 65535 ^ p): return ls[j] ^ (t != p)
        return t, tuple(ls)
    def of(self, t, ls):
        k = self.simple(t, ls)
        if isinstance(k, int): return k
        if k not in self.parts:
            if len(self.parts) > self.most: raise OverflowError
            x = min(((self.top(l), i) for i, l in enumerate(k[1])))[1]; x = self.node.get(k[1][x] // 2, (k[1][x] // 2,))[0]
            hi, lo = (self.of(k[0], [self.half(l, x, b) for l in k[1]]) for b in (1, 0)); self.parts[k] = (self.make(x, hi, lo), x)
        return self.parts[k][0]
    def differ(self, a, b):
        "values of the leaves for which a and b differ"
        self.most = 1 << 30; d, out = self.of(0x6666, [a, b, 0, 0]), {}
        while d not in (0, 1):
            x = self.node.get(d // 2, (d // 2,))[0]; b = int(self.half(d, x, 1) != 0); out[x] = b; d = self.half(d, x, b)
        return out

good, k = set(), N   # what the gates of the lemmas read: good leaves
for _, _, y, _ in lemmas: good |= {i for g in range(k + 1, y + 1) for i in ins[g] if i}; k = y + 1
first_ones = {at[i] for i in H['first']} if H else set()
def plan(a, l, good):
    "leaves in a good order such that the diagrams of a and l are equal"
    b = l // 2; below = lambda r: set(cone([r], ()))
    both = below(a) & below(b) | {R(i) // 2 for i in good} - {a, b}; L = set()
    def cut(x, seen):
        if x in seen or not x: return
        seen.add(x)
        if x in both or not ins[x]: L.add(x)
        else: [cut(R(i) // 2, seen) for i in ins[x]]
    cut(a, set()); cut(b, set())
    def open_(x): L.remove(x); L.update(R(i) // 2 for i in ins[x] if R(i) > 1)
    def close(x):
        "the leaf x depends on a few other leaves only"
        out = set()
        def go(y, first=False):
            if y == 0: return True
            if y in L and not first: out.add(y); return True
            return bool(ins[y]) and len(out) < 7 and all(go(R(i) // 2) for i in ins[y])
        return go(x, True) and len(out) < 7
    while xs := [x for x in L if ins[x] and close(x)]: open_(max(xs, key=lambda x: level[x]))
    def visit(roots):
        seen, out = {0}, []
        def go(x):
            if x in seen: return
            seen.add(x)
            if x in L: out.append(x)
            else: [go(R(i) // 2) for i in ins[x]]
        for r in roots: go(r)
        return out
    chooses = {0: True}
    def choice(x):
        "it depends only on the registers `first`"
        if x not in chooses: chooses[x] = all(choice(R(i) // 2) for i in ins[x]) if ins[x] else x in first_ones
        return chooses[x]
    def grouped(order, pairs=False):
        "leaves that meet in one gate are neighbours, and leaves that many gates read are first"
        gates = cone([a, b], L); under = {0: set(), **{x: {x} for x in L}}; count = collections.Counter()
        for g in gates:
            i = {R(i) // 2 for i in ins[g]}; under[g] = set().union(*(under[x] for x in i)); count.update(i & L)
        first = {x for x in L if count[x] > 12}; group = {x: {x} for x in L}
        for g in sorted(gates, key=lambda g: (len(under[g]), g)):
            u = under[g] - first
            if 2 <= len(u) <= 4 and (pairs or not (len(u) == 4 and all(R(i) // 2 in L for i in ins[g]))):
                m = set().union(*(group[x] for x in u))
                if len(m) <= 8: group.update((x, m) for x in m)
        out = [x for x in order if x in first]
        for x in order: out += [y for y in order if y in group[x] and y not in out]
        return out
    for _ in range(200):
        best = None; gates = cone([a, b], L); o1, o2 = visit([a, b]), visit([b, a])
        for order in (o1, o2, grouped(o1), grouped(o2), grouped(o1, True), *([[x for x in o if choice(x)] + [x for x in o if not choice(x)] for o in (o1, grouped(o1))] if first_ones else [])):
            try: d = Diagram(order, gates, len(best.parts) if best else 6000)
            except OverflowError: continue
            best = d
        if best and best.val[a] == best.val[b] ^ (l & 1): return best, gates
        wrong = []
        if best:
            asg = best.differ(best.val[a], best.val[b] ^ (l & 1))
            for x in [x for x in L if ins[x]]:
                memo = {0: 0}
                def value(y, first=False):
                    if y in L and not first: return asg.get(y, 0)
                    if y not in memo:
                        c = [None if (z := value(R(i) // 2)) is None else z ^ (R(i) & 1) for i in ins[y]]
                        r = {f[y] >> m & 1 for m in range(16) if all(c[j] in (None, m >> j & 1) for j in range(4))} if c else {0, 1}
                        memo[y] = r.pop() if len(r) == 1 else None
                    return memo[y]
                if value(x, True) not in (None, asg.get(x, 0)): wrong.append(x)
        if wrong: open_(min(wrong, key=lambda x: (level[x], x))); continue
        xs = [x for x in L if ins[x] and set(cone([x], ())) - {x} & L] or [x for x in L if ins[x]]
        if not xs: return None
        open_(max(xs, key=lambda x: (level[x], x)))

def prove(a, l, change={}):
    """The steps `T` that show that the node a is l.  Each part of the diagram gets a gate p, and a gate q that chooses between the results of its
    halves.  First q = p for all of them, by the definition of p; then, from the leaves on, q is the node of the diagram that is the result."""
    d = plan(a, l, () if change else good)
    if d is None: return None
    d, gates = d; b = l // 2; out = []; now = {}; leaves = lambda *ls: sorted({x for x in ls if x})
    def gate(t, ls):
        for j in range(4):
            if ls[j] & 1: m = [0x5555, 0x3333, 0x0F0F, 0x00FF][j]; s = 1 << j; t = (t & m) << s | t >> s & m
        ls = [x // 2 for x in ls]; ins.append(ls); f.append(t); extra.append((t, *ls)); return len(ins) - 1
    root = lambda x: now.get(x, 2 * a if x == a else R(x))
    def step(n, lit, x, y, ls):
        full = (1 << (1 << len(ls))) - 1; tt = {0: 0, **dict(zip(ls, table(len(ls))))}
        def go(z):
            if z not in tt: assert ins[z]; tt[z] = ev(f[z], [go(root(i) // 2) ^ (full if root(i) & 1 else 0) for i in ins[z]], full)
            return tt[z]
        k = root(lit // 2) ^ (lit & 1) ^ root(y)
        assert root(x) == root(n) and k < 2 and go(x) == go(y) ^ (full if k else 0)
        now[n] = lit; out.append(('T', n, lit, x, y, *ls))
    real = {}  # the gates of the diagram
    def node(z):
        "a literal of the diagram as a literal of a gate"
        x = z // 2
        if x >= 0: return z
        if x not in real: v, hi, lo = d.node[x]; hi, lo = node(hi), node(lo); real[x] = gate(0xCACA, [lo, hi, 2 * v, 0])
        return 2 * real[x] ^ (z & 1)
    part = {}
    def via(t, ls):
        k = d.simple(t, ls); return node(k) if isinstance(k, int) else 2 * part[k][0]
    # `parts` has the halves before the whole
    for k, (r, x) in d.parts.items():
        p = gate(k[0], [node(z) for z in k[1]]); halves = [[d.half(z, x, b) for z in k[1]] for b in (1, 0)]
        hi, lo = (via(k[0], h) for h in halves); part[k] = p, gate(0xCACA, [lo, hi, 2 * x, 0]), leaves(x, *(node(z) // 2 for h in halves for z in h))
    shadow = {g: gate(f[g], [R(i) for i in ins[g]]) for g in gates}
    for p, q, ls in part.values(): step(q, 2 * p, q, p, ls)
    for g in gates: step(shadow[g], 2 * g, shadow[g], g, leaves(*(R(i) // 2 for i in ins[g])))
    for k, (r, x) in d.parts.items():
        p, q, _ = part[k]; n = d.node.get(r // 2)
        # the result does not look at x if both halves have the same
        step(p, node(r), q, node(r) // 2, leaves(x, *(node(z) // 2 for z in (n[1:] if n and n[0] == x else [r]))))
    for g in gates:
        ls = [d.val[R(i) // 2] ^ (R(i) & 1) for i in ins[g]]; step(g, node(d.val[g]), shadow[g], via(f[g], ls) // 2, leaves(*(node(z) // 2 for z in ls)))
    if now[a] != l:
        c = now[a] // 2; x = c
        if now[a] & 1: x = gate(0x5555, [2 * c, 0, 0, 0]); step(x, 2 * c + 1, x, c, [c])
        step(a, l, x, c, [c])
    for g in gates:
        if g != a: step(g, 2 * g, g, g, [g])
    if change:   # a lemma
        for x, (_, z) in change.items(): step(x, z, x, x, [x])
        step(a, 2 * a, a, a, [a])
    return out, gates, [x for x in d.pos]

# 4. what is needed
sinks, bad = [], []; hard = dict(hard); proofs = {}
def timed(x, *a):
    t = time.time(); p = prove(x, *a)
    say(f'{x} is {a[0]}:', 'no diagram' if p is None else f'{len(p[0])} steps, {len(p[2])} leaves, {time.time() - t:.1f} s'); return p
def same(what, a, b, flip=0):
    sinks.extend((a, b))
    if R(a) != R(b) ^ flip: bad.append((what, a, b))
for a, b in Q['ports']: same('port', a, b)
for q, l in links.items():
    if l < 2:
        sinks.append(q + 1)
        if R(q + 1) != l: bad.append(('register', q, l))
    else: same('register', q + 1, l // 2 + 1, l & 1)
for q, (_, z) in guard.items(): same('guard', q + 1, z)
for j, r in enumerate(rams):
    same('enable', r['wre'], r['en'])
    for t in range(4):
        same('write address', r['wad'][t], r['wa'] + t); same('read address', r['rad'][t], r['ra'] + t)
        if r['reads'][t]: same('data', *masks.get((j, t), (r['di'][t], r['wd'] + t)))
def explain(what, a, b, flip=0):
    "values of the registers for which two nodes differ"
    n = lambda x: '%s.%d' % tuple(H['words'].get(str(ident[x] // 4), ('?%d' % (ident[x] // 4), 0))) if ident[x] % 4 == 1 else f'chip{ident[x] // 4}' if ident[x] % 4 == 2 else f'mem{ident[x]}'
    V = {0: 1}; c = [[-1]]; st = [R(a) // 2, R(b) // 2]; done = {0}; lit = lambda l: (-1 if l & 1 else 1) * V.setdefault(l // 2, len(V) + 1)
    while st:
        x = st.pop()
        if x in done: continue
        done.add(x); y = lit(2 * x)
        if ins[x]:
            l = [R(i) for i in ins[x]]; vs = [lit(i) for i in l]; st += [i // 2 for i in l]
            for m in range(16): c.append([(-vs[j] if m >> j & 1 else vs[j]) for j in range(4)] + [y if f[x] >> m & 1 else -y])
    A, B = lit(R(a)), lit(R(b) ^ flip); c += [[A, B], [-A, -B]]
    out = subprocess.run([CAD, '-q'], input=f'p cnf {len(V)} {len(c)}\n' + ''.join(' '.join(map(str, x)) + ' 0\n' for x in c), capture_output=True, text=True).stdout
    val = {int(t) for l in out.splitlines() if l[:1] == 'v' for t in l[1:].split()}; asg = {x: V[x] in val for x in V if x and not ins[x]}
    def differ(z):
        memo = {0: 0}
        def go(x):
            if x not in memo: memo[x] = f[x] >> sum((go(R(i) // 2) ^ (R(i) & 1)) << j for j, i in enumerate(ins[x])) & 1 if ins[x] else int(z[x])
            return memo[x]
        return go(R(a) // 2) ^ (R(a) & 1) ^ go(R(b) // 2) ^ (R(b) & 1) ^ flip
    for x in asg:
        if asg[x] and differ({**asg, x: False}): asg[x] = False
    say(what, n(a) if ident[a] else n(a - 1) + ' next', '; ones:', *[n(x) for x in asg if asg[x]], '; zeros that matter:', *[n(x) for x in asg if not asg[x] and not differ({**asg, x: True})])
say('not equal:', len(bad), bad[:10])
if H:
    seen = collections.Counter()
    for what, a, b in bad[:300]:
        k = (what, (H['words'].get(str(ident[a - (not ident[a])] // 4)) or [''])[0]); seen[k] += 1
        if seen[k] == 1: explain(what, a, b, 0)
    say(dict(seen))
    if bad: sys.exit(1)
below = lambda p: p[2] + [i for g in p[1] for i in ins[g]]
for n, l, y, change in lemmas:
    at_time(when[n]); proofs[y] = p = timed(y, l, change); rep = final
    if p: sinks += [*change, *below(p)]
need, st = set(), list(sinks)
while st:
    x = st.pop()
    if x in need: continue
    need.add(x)
    if x in links or x in known: continue
    if x in steps:
        l, w = steps[x]; seen = set(w) | {0}; todo = [x, l // 2]
        while todo:
            y = todo.pop()
            if y in seen: continue
            seen.add(y); st += ins[y]; todo += [R(i) // 2 for i in ins[y]]
        st += w
    if x in hard:
        at_time(when[x]); proofs[x] = timed(x, hard[x]); rep = final
        if proofs[x]: st += below(proofs[x])
with open(sys.argv[3], 'w') as o:
    for q, l in sorted(links.items()): print('K', q, l, file=o)
    for q, (z, y) in guard.items(): print('G', q, z, y, file=o)
    for a, b in H['ties'] if H else []: print('Y', H['ports'][str(a)], b // 4, file=o)
    for p in turns: print('A', *p, file=o)
    for (j, t), z in masks.items(): print('W', *z, file=o)
    for r in rams: print('M', *[r[k] for k in ('i', 'p', 'r', 'c', 'ra', 'wa', 'wd', 'en')], 1 + max(depth[x] for x in r['rad']), *r['reads'], file=o)
    for e in extra: print('E', *e, file=o)
    order = sorted((x for x in [*steps, *hard] if x in need), key=when.get); d = 0; after = {n: y for n, _, y, _ in lemmas}
    order = sorted([*order, *(n for n in after if n not in order)], key=when.get)
    for x in order + [None]:
        while d < (depth[x] if x is not None else max((depth[n] for n in ram_of), default=0)): d += 1; print('R', d, file=o)
        if x in hard: [print(*z, file=o) for z in (proofs[x] or [[]])[0]]
        elif x in steps and x in need: print('S', x, steps[x][0], *steps[x][1], file=o)
        if x in after: [print(*z, file=o) for z in (proofs[after[x]] or [[]])[0]]
say(f'{len(links)} registers, {len(order)} steps, {len(extra)} gates for diagrams')
sys.exit(bool(bad) or None in proofs.values())
