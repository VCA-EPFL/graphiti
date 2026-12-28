"""Token-level interpreter for the DOT graphs, without any notion of time.

Every edge is an unbounded queue, and nodes fire in random order (--seed), so merges and taggers see many interleavings.
It reads the original graphs of Dynamatic and the typed graphs of `graphiti --bluespec-dot`, takes its data from a
directory written by gen.py, and prints the result in the format of the C references and of the testbench.

It is an independent check of the C references, and tells a wrong graph from wrong hardware.
"""
import argparse
import math
import random
import re
import struct
from collections import deque
from pathlib import Path

import pydot

MASK = 0xFFFFFFFF


def f32(x):
    return struct.unpack('<f', struct.pack('<I', x))[0]


def bits(x):
    # The double sum or product of two floats, rounded once more to binary32, is correctly rounded.
    try:
        return struct.unpack('<I', struct.pack('<f', x))[0]
    except OverflowError:
        return 0xFF800000 if x < 0 else 0x7F800000


OPERATORS = {
    'add_op': lambda a, b: (a + b) & MASK,
    'fadd_op': lambda a, b: bits(f32(a) + f32(b)),
    'fmul_op': lambda a, b: bits(f32(a) * f32(b)),
    'icmp_ult_op': lambda a, b: int(a < b),
    'fcmp_ult_op': lambda a, b: int(not f32(a) >= f32(b)),
    'getelementptr_op': lambda a, b, c: (a * c + b) & MASK,
    'zext_op': lambda a: a,
    'ret_op': lambda a: a,
}


def unquote(s):
    return (s or '').strip().strip('"').strip()


class Circuit:
    def __init__(self, dot, data, tags, rng, init_merges=False):
        self.rng, self.tags = rng, tags
        self.nodes, self.ins, self.outs, self.state = {}, {}, {}, {}
        self.read(pydot.graph_from_dot_file(dot)[0])
        self.memories = {f.stem: [int(x, 16) for x in f.read_text().split()] for f in Path(data).glob('*.hex')}
        if init_merges:
            self.use_init()
        self.args = dict(zip(('alpha', 'beta'), self.memories.pop('args')))
        self.stored, self.announced, self.results = {}, 0, []

    def read(self, graph):
        for n in graph.get_nodes():
            attrs = {k: unquote(v) for k, v in n.get_attributes().items()}
            if 'type' in attrs:
                name = unquote(n.get_name())
                kind = attrs['type'].replace('_graphiti_', '').lower()
                kind = re.sub(r'(nat|bool)?\d*$', '', kind)
                attrs['kind'] = {'entry': 'input', 'exit': 'output', 'cond_operator': 'operator'}.get(kind, kind)
                if attrs.get('op') in ('mc_load_op', 'mc_store_op'):
                    attrs['kind'] = 'memory_port'
                self.nodes[name] = attrs
        for e in graph.get_edges():
            src, dst = (unquote(e.get_source()), unquote(e.get('from'))), (unquote(e.get_destination()), unquote(e.get('to')))
            assert src not in self.outs and dst[1] not in self.ins.get(dst[0], {}), f'port connected twice: {src} {dst}'
            queue = deque()
            self.outs[src] = (queue, dst[0])
            self.ins.setdefault(dst[0], {})[dst[1]] = (queue, *src)
        for sub in graph.get_subgraphs():
            self.read(sub)

    def use_init(self):
        """Turn each merge of a constant and a loop condition into an Init node, as dynamatic-to-graphiti.py does."""
        for name, attrs in list(self.nodes.items()):
            if attrs['kind'] == 'merge':
                constants = [p for p, (_, src, _) in self.ins[name].items() if self.nodes[src]['kind'] == 'constant']
                if constants:
                    attrs['kind'] = 'init'
                    unused = self.ins[name].pop(constants[0])
                    self.ins[name] = {'in1': self.ins[name].popitem()[1]}
                    sink = f'sink_{name}_{constants[0]}'
                    self.nodes[sink] = {'kind': 'sink'}
                    self.ins[sink] = {'in1': unused}
                    self.outs[unused[1:]] = (unused[0], sink)

    def put(self, node, port, value):
        queue, dst = self.outs[node, port]
        queue.append(value)
        self.ready.append(dst)

    def take(self, node, *ports):
        """One token from each of the ports, or None if one is missing."""
        queues = [self.ins[node][p][0] for p in ports]
        return [q.popleft() for q in queues] if all(queues) else None

    def fire(self, node):
        """Let a node make one step, and say whether it could."""
        kind, ins = self.nodes[node]['kind'], self.ins.get(node, {})
        if kind == 'input':
            if self.state.setdefault(node, False):
                return False
            self.state[node] = True
            self.put(node, 'out1', self.args.get(node))
        elif kind == 'mux':
            select = ins['in1'][0]
            if not select or not (t := self.take(node, 'in1', 'in3' if select[0] else 'in2')):
                return False
            self.put(node, 'out1', t[1])
        elif kind == 'merge':
            full = [p for p in ins if ins[p][0]]
            if not full:
                return False
            self.put(node, 'out1', *self.take(node, self.rng.choice(full)))
        elif kind == 'init':
            if node not in self.state:
                self.state[node] = True
                self.put(node, 'out1', 0)
            elif t := self.take(node, 'in1'):
                self.put(node, 'out1', *t)
            else:
                return False
        elif kind == 'memory_port':
            # in1 -> out1 is the data and in2 -> out2 the address, independent of each other
            full = [p for p in ins if ins[p][0]]
            for p in full:
                self.put(node, p.replace('in', 'out'), *self.take(node, p))
            return bool(full)
        elif kind == 'tag_untagger_val':
            return self.tagger(node)
        elif kind == 'mc':
            return self.memory(node)
        elif kind == 'output':
            full = [p for p in ins if ins[p][0]]
            self.results += [self.take(node, p)[0] for p in full]
            return bool(full)
        else:
            t = self.take(node, *sorted(ins))
            if t is None:
                return False
            if kind == 'constant':
                self.put(node, 'out1', int(self.nodes[node]['value'], 16))
            elif kind == 'operator':
                self.put(node, 'out1', OPERATORS[self.nodes[node]['op']](*t))
            elif kind == 'branch':
                self.put(node, 'out1' if t[1] else 'out2', t[0])
            elif kind == 'join':
                self.put(node, 'out1', tuple(t))
            elif kind == 'split':
                self.put(node, 'out1', t[0][0])
                self.put(node, 'out2', t[0][1])
            elif kind == 'fork':
                for (n, port) in self.fork_ports[node]:
                    self.put(n, port, t[0])
            else:
                assert kind == 'sink', f'unknown node {node}: {self.nodes[node]}'
        return True

    def tagger(self, node):
        """in2 -> out1 hands out a tag, in1 -> out2 returns the values in the order of the tags."""
        order, done = self.state.setdefault(node, (deque(), {}))
        fired = False
        if t := self.take(node, 'in1'):
            tag, value = t[0]
            assert tag in order and tag not in done, f'{node}: tag {tag} is not in flight'
            done[tag] = value
            fired = True
        while order and order[0] in done:
            self.put(node, 'out2', done.pop(order.popleft()))
            fired = True
        if len(order) < self.tags and (t := self.take(node, 'in2')):
            tag = self.rng.choice([i for i in range(self.tags) if i not in order])
            order.append(tag)
            self.put(node, 'out1', (tag, t[0]))
            fired = True
        return fired

    def memory(self, node):
        """The role of a port follows from the node at its other end."""
        name = re.sub(r'^MC_|_shard_\d+$', '', node)
        memory, stored = self.memories[name], self.stored.setdefault(name, set())
        fired, stores = False, {}
        for port, (queue, src, src_port) in self.ins[node].items():
            op = self.nodes[src].get('op')
            if op == 'mc_store_op':
                stores.setdefault(src, {})[src_port] = port
            elif t := self.take(node, port):
                fired = True
                if op == 'mc_load_op':
                    assert t[0] not in stored, f'{node}: load from {t[0]} after a store'
                    back = next(p for (n, p), (_, dst) in self.outs.items() if n == node and dst == src)
                    self.put(node, back, memory[t[0]])
                else:
                    self.announced += t[0]
        for ports in stores.values():
            if t := self.take(node, ports['out1'], ports['out2']):
                value, address = t
                assert address not in stored, f'{node}: two stores to {address}'
                stored.add(address)
                memory[address] = value
                fired = True
        return fired

    def run(self):
        self.ready = [n for n in self.nodes if self.nodes[n]['kind'] in ('input', 'init')]
        self.fork_ports = {n: [k for k in self.outs if k[0] == n] for n in self.nodes}
        while self.ready:
            i = self.rng.randrange(len(self.ready))
            self.ready[i], self.ready[-1] = self.ready[-1], self.ready[i]
            node = self.ready.pop()
            if self.fire(node):
                self.ready.append(node)
        count = sum(len(s) for s in self.stored.values())
        assert len(self.results) == 1, f'results: {self.results}'
        assert count == self.announced, f'{count} stores, but {self.announced} announced'


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('dot')
    parser.add_argument('data', help='directory with NAME.hex and args.hex')
    parser.add_argument('--tags', type=int, default=10)
    parser.add_argument('--seed', type=int, default=0)
    parser.add_argument('--init-merges', action='store_true',
                        help='read a merge of a constant and a loop condition as an Init node (see README.md)')
    args = parser.parse_args()
    circuit = Circuit(args.dot, args.data, args.tags, random.Random(args.seed), args.init_merges)
    circuit.run()
    print(f'RESULT {circuit.results[0]:08x}')
    for name, stored in sorted(circuit.stored.items()):
        if stored:
            for i, word in enumerate(circuit.memories[name]):
                print(f'MEM {name} {i:04x} {word:08x}')
