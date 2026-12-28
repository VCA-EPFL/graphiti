#!/usr/bin/env python3
"""Run a dataflow circuit in DOT on a stream of calls, and print one result per line in the order in which they leave.

  simulate-dot.py fib.dot --args "x1=5" --args "x1=7"
  simulate-dot.py gcd-ooo.dot --args "x2=12 x1=18" --args "x2=7 x1=21" --schedule random --seed 3 --stats

This is an independent check of `graphiti` and `graphiti-cfg`, and does not share any code with them.  It reads the DOT that
goes into `graphiti` and the DOT that comes out of it, with and without `--no-python`.

A node executes when it has the tokens that it needs, and the connections are unbounded queues.  A circuit has to return the
results in the order of the calls for every schedule, so try `--schedule random` with several seeds:

  fifo     the node that has been waiting for the longest time is next, and a merge takes the oldest token
  random   any node that can execute is next, and a merge takes a token from any of its inputs

`--cycles` counts clock cycles instead.  In this model, an operator takes `latency` cycles, a mux or a merge takes one cycle,
and all other nodes are combinational.  Every node accepts at most one set of inputs per cycle, and one call can start in
every cycle.

Integers have 32 bits and wrap around.  It is an error if tokens are left but no node can execute (a deadlock), if a node
combines tokens of different calls, and if the circuit has nodes that are unknown.
"""

import argparse
import heapq
import random
import re
import sys
from collections import deque, namedtuple


class CircuitError(Exception):
    pass


# Reading DOT

TOKEN = re.compile(r'(?P<skip>\s+|//[^\n]*|/\*.*?\*/)|(?P<symbol>->|[{}\[\]=;,])|"(?P<string>(?:[^"\\]|\\.)*)"|(?P<word>[\w.+-]+)', re.S)


def tokenize(text):
    pos = 0
    while pos < len(text):
        m = TOKEN.match(text, pos)
        if not m:
            raise CircuitError(f"cannot read the DOT file at: {text[pos:pos + 30]!r}")
        pos = m.end()
        if m["symbol"]:
            yield m["symbol"], True
        elif not m["skip"]:
            yield (m["string"] if m["string"] is not None else m["word"]), False
    yield "", True


def parse_dot(text):
    """Return the attributes of all nodes, and the edges as pairs of a node with its attributes."""
    tokens = list(tokenize(text))
    nodes, edges, pos = {}, [], 0

    def take(symbol):
        nonlocal pos
        found = tokens[pos] == (symbol, True)
        pos += found
        return found

    def name():
        nonlocal pos
        word, is_symbol = tokens[pos]
        if is_symbol:
            raise CircuitError(f"unexpected {word!r} in the DOT file")
        pos += 1
        return word

    def attributes():
        attrs = {}
        while take("["):
            while not take("]"):
                key = name()
                attrs[key] = name().strip() if take("=") else ""
                take(",") or take(";")
        return attrs

    while pos < len(tokens) - 1:
        if take("{") or take("}") or take(";"):
            continue
        first = name()
        if first.lower() in ("strict", "digraph", "subgraph"):
            if not tokens[pos][1] and first.lower() != "strict":
                name()
        elif take("="):
            name()
        elif take("->"):
            second = name()
            edges.append((first, second, attributes()))
        else:
            attrs = attributes()
            if first not in ("graph", "node", "edge"):
                nodes[first] = attrs
    return nodes, edges


def ports(attribute):
    """The names and widths of ports, for example `in1:32 in2?:1`."""
    return {m[1]: int(m[2]) for m in re.finditer(r"((?:in|out)\d+)[^\s:]*:(\d+)", attribute)}


# Values: integers from 0 to 2^32 - 1, booleans, `None` for a control token, and pairs of values

def signed(x):
    return x - 2**32 if x >= 2**31 else x


def divide(a, b):
    """Division that rounds towards zero as in C, with the remainder."""
    if b == 0:
        raise CircuitError("division by zero")
    q = abs(a) // abs(b) * (1 if (a < 0) == (b < 0) else -1)
    return q, a - q * b


OPERATORS = {
    "add_op": lambda a, b: a + b,
    "sub_op": lambda a, b: a - b,
    "mul_op": lambda a, b: a * b,
    "sdiv_op": lambda a, b: divide(signed(a), signed(b))[0],
    "udiv_op": lambda a, b: divide(a, b)[0],
    "srem_op": lambda a, b: divide(signed(a), signed(b))[1],
    "urem_op": lambda a, b: divide(a, b)[1],
    "and_op": lambda a, b: a & b,
    "or_op": lambda a, b: a | b,
    "xor_op": lambda a, b: a ^ b,
    "shl_op": lambda a, b: a << (b & 31),
    "ashr_op": lambda a, b: signed(a) >> (b & 31),
    "lshr_op": lambda a, b: a >> (b & 31),
    "icmp_eq_op": lambda a, b: a == b,
    "icmp_ne_op": lambda a, b: a != b,
    "icmp_slt_op": lambda a, b: signed(a) < signed(b),
    "icmp_sle_op": lambda a, b: signed(a) <= signed(b),
    "icmp_sgt_op": lambda a, b: signed(a) > signed(b),
    "icmp_sge_op": lambda a, b: signed(a) >= signed(b),
    "icmp_ult_op": lambda a, b: a < b,
    "icmp_ule_op": lambda a, b: a <= b,
    "icmp_ugt_op": lambda a, b: a > b,
    "icmp_uge_op": lambda a, b: a >= b,
    "zext_op": lambda a: a,
    "ret_op": lambda a: a,
}

# `call` is the number of the call that a token belongs to, which is only used to check the circuit.  `tag` is only used for
# the circuits that the Python scripts of Graphiti print, where the tag is not a part of the value.
Token = namedtuple("Token", "value call tag time seq")


# Nodes

class Node:
    """A node that takes one token from every input at the same time."""

    delay = 0
    actions = ("fire",)

    def __init__(self, name, attrs, circuit):
        self.name, self.attrs, self.circuit = name, attrs, circuit
        self.inputs = {p: deque() for p in ports(attrs.get("in", ""))}
        self.outputs = ports(attrs.get("out", ""))
        self.readers = {}
        self.setup()

    def setup(self):
        pass

    def start(self):
        pass

    def compute(self, *values):
        """The values of the outputs for the values of the inputs."""
        raise NotImplementedError

    def head(self, port):
        """The first token of an input, unless it only arrives in a later cycle."""
        queue = self.inputs[port]
        return queue[0] if queue and queue[0].time <= self.circuit.now else None

    def enabled(self):
        """What the node can do now."""
        return self.actions if all(self.head(p) for p in self.inputs) else ()

    def fire(self, action):
        tokens = [self.inputs[p].popleft() for p in self.inputs]
        call, tag = self.common(tokens, "call"), self.common(tokens, "tag")
        for port, value in self.compute(*(t.value for t in tokens)).items():
            self.send(port, value, call, tag)

    def common(self, tokens, field):
        found = {getattr(t, field) for t in tokens} - {None}
        if len(found) > 1:
            raise CircuitError(f"node '{self.name}' combines tokens with different {field}s: {sorted(found)}")
        return found.pop() if found else None

    def send(self, port, value, call=None, tag=None, time=None):
        self.circuit.seq += 1
        time = self.circuit.now + self.delay if time is None else time
        reader, reader_port = self.readers[port]
        reader.inputs[reader_port].append(Token(value, call, tag, time if self.circuit.timed else 0, self.circuit.seq))

    def state(self):
        return ", ".join(f"{p} has {len(q)} token{'s' * (len(q) != 1)}" for p, q in self.inputs.items())


class Entry(Node):
    def setup(self):
        self.inputs = {}

    def start(self):
        for call, args in enumerate(self.circuit.calls):
            value = None if self.outputs["out1"] == 0 else args[self.name]
            self.send("out1", value, call, time=call)

    def enabled(self):
        return ()


class Exit(Node):
    def compute(self, *values):
        self.circuit.results.append(signed(values[-1]))
        return {}


class Fork(Node):
    def compute(self, value):
        return {p: value for p in self.outputs}


class Sink(Node):
    def compute(self, value):
        return {}


class Queue(Node):
    def compute(self, value):
        return {"out1": value}


class Split(Node):
    def compute(self, value):
        if not isinstance(value, tuple):
            raise CircuitError(f"node '{self.name}' splits the value {value}, which is not a pair")
        return {"out1": value[0], "out2": value[1]}


class Concat(Node):
    def compute(self, a, b):
        return {"out1": (a, b)}


class Branch(Node):
    def compute(self, value, condition):
        return {"out1" if condition else "out2": value}


class Constant(Node):
    def setup(self):
        self.value = int(self.attrs["value"], 0) % 2 ** self.outputs["out1"]

    def compute(self, trigger):
        return {"out1": self.value}


class Operator(Node):
    def setup(self):
        op = self.attrs.get("op", "").strip()
        if op not in OPERATORS:
            raise CircuitError(f"node '{self.name}' has the unknown operator '{op}'")
        self.function = OPERATORS[op]
        if self.function.__code__.co_argcount != len(self.inputs):
            raise CircuitError(f"node '{self.name}' has the wrong number of inputs for '{op}'")
        self.delay = self.circuit.latencies.get(op, int(self.attrs.get("latency", 0)))

    def compute(self, *values):
        return {"out1": int(self.function(*values)) % 2 ** self.outputs["out1"]}


class Init(Queue):
    """The select signal of the mux at the head of a loop: the first iteration takes the value from outside of the loop."""

    def start(self):
        self.send("out1", 0)


class Mux(Node):
    """Wait for the input that is selected: the last one if the condition is true.  Its select signal is from the call before."""

    delay = 1

    def selected(self):
        select = self.head("in1")
        return select and ("in3" if select.value else "in2")

    def enabled(self):
        port = self.selected()
        return self.actions if port and self.head(port) else ()

    def fire(self, action):
        port = self.selected()
        self.inputs["in1"].popleft()
        token = self.inputs[port].popleft()
        self.circuit.passes.setdefault(self.name, []).append(token.call)
        self.send("out1", token.value, token.call, token.tag)


class Merge(Node):
    """Take a token from any input.  The second output of a `CntrlMerge` is the number of this input."""

    delay = 1

    def enabled(self):
        heads = [(t.time, t.seq, p) for p in self.inputs if (t := self.head(p))]
        return [p for _, _, p in sorted(heads)]

    def fire(self, port):
        token = self.inputs[port].popleft()
        self.circuit.passes.setdefault(self.name, []).append(token.call)
        self.send("out1", token.value, token.call, token.tag)
        if "out2" in self.outputs:
            self.send("out2", int(port[2:]) - 1, token.call, token.tag)


class TaggerUntagger(Node):
    """
    Attach a free tag to the values that arrive at `in2`, and send them to `out1` as a pair of the tag and the value.  The
    values that arrive at `in1` with a tag leave through `out2` in the order in which the tags were attached.
    """

    def setup(self):
        self.free = deque(range(self.circuit.tags))
        self.order = deque()
        self.done = {}

    def enabled(self):
        actions = []
        if self.order and self.order[0] in self.done:
            actions.append("release")
        if self.head("in1"):
            actions.append("collect")
        if self.free and self.head("in2"):
            actions.append("tag")
        return actions

    def fire(self, action):
        if action == "tag":
            token = self.inputs["in2"].popleft()
            if self.circuit.rng:
                self.free.rotate(self.circuit.rng.randrange(len(self.free)))
            tag = self.free.popleft()
            self.order.append(tag)
            self.send("out1", (tag, token.value), token.call)
        elif action == "collect":
            token = self.inputs["in1"].popleft()
            tag, value = token.value
            if tag not in self.order or tag in self.done:
                raise CircuitError(f"node '{self.name}' receives the tag {tag}, which it does not wait for")
            self.done[tag] = token._replace(value=value)
        else:
            tag = self.order.popleft()
            token = self.done.pop(tag)
            self.free.append(tag)
            self.send("out2", token.value, token.call)

    def state(self):
        return f"{super().state()}, {len(self.order)} tags in use, {len(self.done)} values wait for older ones"


# `graphiti` prints a tagger as the following nodes if it runs the Python scripts, and the tag is not a part of the value.

class FreeTags(Queue):
    def start(self):
        for tag in range(self.circuit.tags):
            self.send("out1", tag)


class Tagger(Node):
    def fire(self, action):
        tag, token = self.inputs["in1"].popleft(), self.inputs["in2"].popleft()
        self.send("out1", token.value, token.call, tag.value)


class UnTagger(Node):
    def fire(self, action):
        token = self.inputs["in1"].popleft()
        self.send("out1", token.tag)
        self.send("out2", token.value, token.call)


class AlignerBranch(Node):
    """Send a value to the output for its tag."""

    def fire(self, action):
        token, tag = self.inputs["in1"].popleft(), self.inputs["in2"].popleft()
        self.common([token, tag], "tag")
        self.send(f"out{token.tag + 1}", token.value, token.call, token.tag)


class AlignerMux(Mux):
    """Wait for the value with the tag that was attached first."""

    delay = 0

    def selected(self):
        select = self.head("in1")
        return select and f"in{select.tag + 2}"

    def fire(self, action):
        port = self.selected()
        self.inputs["in1"].popleft()
        token = self.inputs[port].popleft()
        self.send("out1", token.value, token.call, token.tag)


TYPES = {
    "Entry": Entry, "Exit": Exit, "Fork": Fork, "Sink": Sink, "Split": Split, "Concat": Concat, "Branch": Branch,
    "Constant": Constant, "Operator": Operator, "Init": Init, "Mux": Mux, "Merge": Merge, "CntrlMerge": Merge,
    "TaggerUntagger": TaggerUntagger, "Queue": Queue, "__unknown__queue": Queue,
    "Free_Tags_Fifo": FreeTags, "Tagger": Tagger, "Un_Tagger": UnTagger,
    "Aligner_Branch": AlignerBranch, "Aligner_Mux": AlignerMux,
}


# Circuits

class Circuit:
    def __init__(self, text, calls, tags, rng=None, timed=False, latencies={}):
        self.calls, self.tags, self.rng, self.timed, self.latencies = calls, tags, rng, timed, latencies
        self.now = self.seq = self.steps = 0
        self.results, self.passes = [], {}
        nodes, edges = parse_dot(text)
        for name, attrs in nodes.items():
            if attrs.get("type") not in TYPES:
                raise CircuitError(f"node '{name}' has the unknown type '{attrs.get('type')}'")
            if attrs["type"] == "Aligner_Branch":
                self.tags = min(self.tags, len(ports(attrs["out"])))
        self.nodes = {name: TYPES[attrs["type"]](name, attrs, self) for name, attrs in nodes.items()}
        self.connect(edges, check_widths=not any(isinstance(n, UnTagger) for n in self.nodes.values()))
        self.check_arguments()

    def connect(self, edges, check_widths):
        """Connect the nodes, and check that there is exactly one connection for every port."""
        written = set()
        for source, target, attrs in edges:
            out, inp = attrs.get("from"), attrs.get("to")
            for name, port, all_ports in ((source, out, "outputs"), (target, inp, "inputs")):
                if name not in self.nodes or port not in getattr(self.nodes[name], all_ports):
                    raise CircuitError(f"the edge from '{source}' to '{target}' uses the port '{name}/{port}', which does not exist")
            a, b = self.nodes[source], self.nodes[target]
            if out in a.readers or (target, inp) in written:
                raise CircuitError(f"a port of the edge from '{source}/{out}' to '{target}/{inp}' is already connected")
            widths = a.outputs[out], ports(b.attrs["in"])[inp]
            # The scripts of Graphiti replace a split of a value and a control token by a fork.
            if check_widths and widths[0] != widths[1] and not (isinstance(a, Fork) and widths[1] == 0):
                raise CircuitError(f"the edge from '{source}/{out}' to '{target}/{inp}' connects the widths {widths[0]} and {widths[1]}")
            a.readers[out] = b, inp
            written.add((target, inp))
        for name, node in self.nodes.items():
            missing = [p for p in node.inputs if (name, p) not in written]
            if not isinstance(node, Exit):
                missing += [p for p in node.outputs if p not in node.readers]
            if missing:
                raise CircuitError(f"node '{name}' has ports without a connection: {', '.join(missing)}")

    def check_arguments(self):
        expected = {n.name for n in self.nodes.values() if isinstance(n, Entry) and n.outputs["out1"] != 0}
        for args in self.calls:
            if set(args) != expected:
                raise CircuitError(f"the circuit has the arguments {sorted(expected)}, but a call has {sorted(args)}")

    def run(self, max_steps):
        for node in self.nodes.values():
            node.start()
        self.max_steps = max_steps
        (self.run_cycles if self.timed else self.run_steps)()
        waiting = [n for n in self.nodes.values() if any(n.inputs.values()) or getattr(n, "order", None)]
        if len(self.results) != len(self.calls):
            holders = "".join(f"\n  {n.name} ({n.attrs['type']}): {n.state()}" for n in waiting)
            raise CircuitError(f"deadlock: only {len(self.results)} of {len(self.calls)} results; these nodes hold tokens:{holders}"
                               if len(self.results) < len(self.calls) else "there are more results than calls")
        return self.results

    def step(self, node, action):
        self.steps += 1
        if self.steps > self.max_steps:
            raise CircuitError(f"there is no end after {self.max_steps} steps")
        node.fire(action)

    def run_steps(self):
        """Execute one node after the other."""
        pool = deque(self.nodes.values())
        while pool:
            if self.rng:
                pool.rotate(self.rng.randrange(len(pool)))
            node = pool.popleft()
            actions = node.enabled()
            if actions:
                self.step(node, self.rng.choice(actions) if self.rng else actions[0])
                pool.extend(n for n in dict.fromkeys([node, *(r for r, _ in node.readers.values())]) if n not in pool)

    def run_cycles(self):
        """Wake up nodes when a token arrives, or in the next cycle if they have more to do than they can do in one cycle."""
        events, fired, count = [], {}, 0

        def wake(node, time):
            nonlocal count
            count += 1
            heapq.heappush(events, (time, count, node))

        for node in self.nodes.values():
            wake(node, 0)
            for queue in node.inputs.values():
                for token in queue:
                    wake(node, token.time)
        while events:
            self.now, _, node = heapq.heappop(events)
            for action in node.enabled()[:1] if isinstance(node, Merge) else node.enabled():
                key = node.name if isinstance(node, Merge) else (node.name, action)
                if fired.get(key) == self.now:
                    wake(node, self.now + 1)
                    continue
                fired[key] = self.now
                self.step(node, action)
                if node.enabled():
                    wake(node, self.now)
                for reader, _ in node.readers.values():
                    wake(reader, self.now + node.delay)

    def interleaving(self):
        """
        For every loop, how often its head passes on a token, how often this token is followed by one of another call although
        the first call is not finished, and how many calls are in the loop at the same time.
        """
        for name, calls in self.passes.items():
            node = self.nodes[name]
            select = [n for n in self.nodes.values() if isinstance(n, Init) and n.readers["out1"][0] is node]
            if isinstance(node, Merge) or select:
                last = {call: i for i, call in enumerate(calls)}
                interleaved = sum(a != b and last[a] > i for i, (a, b) in enumerate(zip(calls, calls[1:])))
                active, most = set(), 0
                for i, call in enumerate(calls):
                    active.add(call)
                    most = max(most, len(active))
                    if last[call] == i:
                        active.remove(call)
                yield name, len(calls), interleaved, most


def parse_call(text):
    args = {}
    for part in re.split(r"[,\s]+", text.strip()):
        if part:
            name, _, value = part.partition("=")
            args[name] = int(value, 0) % 2**32
    return args


def parse_latency(text):
    op, _, value = text.partition("=")
    return op, int(value)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("file", help="the circuit in DOT")
    parser.add_argument("--args", action="append", type=parse_call, default=[], metavar="'x1=5 x2=7'",
                        help="the arguments of a call, may be repeated")
    parser.add_argument("--schedule", choices=["fifo", "random"], default="fifo", help="which node is next (default: fifo)")
    parser.add_argument("--seed", type=int, default=0, help="seed of the random schedule (default: 0)")
    parser.add_argument("--tags", type=int, default=8, help="number of tags of every tagger (default: 8)")
    parser.add_argument("--cycles", action="store_true", help="count clock cycles, see above; ignores --schedule")
    parser.add_argument("--latency", action="append", type=parse_latency, default=[], metavar="add_op=3",
                        help="with --cycles: use another latency for an operator, may be repeated")
    parser.add_argument("--stats", action="store_true", help="print statistics to stderr")
    parser.add_argument("--max-steps", type=int, default=10**7, help="stop if there is no end (default: 10000000)")
    args = parser.parse_args()
    try:
        with open(args.file) as f:
            text = f.read()
        rng = random.Random(args.seed) if args.schedule == "random" and not args.cycles else None
        circuit = Circuit(text, args.args, args.tags, rng, args.cycles, dict(args.latency))
        for result in circuit.run(args.max_steps):
            print(result)
    except (CircuitError, OSError) as e:
        sys.exit(f"error: {e}")
    if args.stats:
        print(f"steps: {circuit.steps}", file=sys.stderr)
        for name, passes, interleaved, most in circuit.interleaving():
            print(f"loop '{name}': {passes} iterations, {interleaved} interleaved with another call, "
                  f"at most {most} calls at the same time", file=sys.stderr)
    if args.cycles:
        print(f"cycles: {circuit.now}", file=sys.stderr)


if __name__ == "__main__":
    main()
