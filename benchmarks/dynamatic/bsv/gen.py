"""Write the input data of one benchmark: NAME.hex for each memory, args.hex (alpha, beta) and tb.hex (see Testbench.bsv).

The data sets are
  mixed    magnitudes around 1. For gsum, the numbers are chosen such that the sum stays small, because a large sum absorbs
           errors in the last bits of its terms
  uneven   the gsum loops skip nearly all of the first half and compute nearly all of the second; elsewhere, rows of very
           different magnitude
  special  zeros of both signs, subnormals and values around the smallest normal number, where many results are subnormal as
           well; for gsum also NaN and infinities at places where only the comparison sees them
  wide     magnitudes from 2^-60 to 2^20
"""
import argparse
import math
import random
import struct
from pathlib import Path

# Memories, address of the last store (Testbench.bsv reads from there first), and a bound for the number of cycles:
# 300 cycles for each iteration of the inner loop, which is several times what a strictly sequential loop needs.
BENCHMARKS = {
    'gsum_single': (['a'], 0, 999 * 300),
    'gsum_many': (['a', 'c'], 9, 10 * 1000 * 300),
    'matvec': (['M', 'V', 'Out'], 29, 30 * 30 * 300),
    'gemm': (['A', 'B', 'C'], 19 * 30 + 19, 20 * 20 * 20 * 300),
    'mvt': (['A', 'x1', 'x2', 'y1', 'y2'], 29, 2 * 30 * 30 * 300),
}
BENCHMARKS['gsum_single_sum'] = BENCHMARKS['gsum_single']
# Memories whose values are only multiplied with those of others
FACTORS = ('B', 'V', 'y1', 'y2')
ROW = 30
DRAIN = 4000

NAN, INF, SMALLEST_NORMAL = 0x7FC00000, 0x7F800000, 0x00800000


def bits(x):
    return struct.unpack('<I', struct.pack('<f', x))[0]


def sign(rng):
    return rng.choice((0, 0x80000000))


def mixed(rng, i, size):
    return bits(rng.uniform(-1, 1))


def wide(rng, i, size):
    return bits(math.ldexp(rng.uniform(1, 2), rng.randrange(-60, 20))) | sign(rng)


def uneven_sign(rng, i, size):
    negative = rng.random() < (0.97 if i < size // 2 else 0.03)
    return bits(rng.uniform(0, 1.5) * (-1 if negative else 1))


def uneven_rows(rng, i, size):
    return bits(math.ldexp(rng.uniform(-1, 1), (i // ROW) % 7 * 5 - 15))


def tiny(rng):
    return rng.choice((
        lambda: 0,
        lambda: rng.randrange(1, SMALLEST_NORMAL),
        lambda: SMALLEST_NORMAL + rng.randrange(-3, 4),
        lambda: bits(math.ldexp(rng.uniform(1, 2), rng.randrange(-126, -120))),
    ))() | sign(rng)


def special_matrix(rng, i, size):
    """Tiny in every other row and column, so that the results there are tiny as well."""
    if i // ROW % 2 == 0 or i % ROW % 2 == 0:
        return tiny(rng)
    return rng.choice((tiny(rng), bits(rng.uniform(-2, 2)), bits(math.ldexp(rng.uniform(-1, 1), 30))))


def special_factor(rng, i, size):
    """What the tiny values are multiplied with."""
    return rng.choice((bits(rng.uniform(-2, 2)), bits(rng.uniform(-2, 2)), bits(rng.uniform(-8, 8)), sign(rng), tiny(rng)))


def special_gsum(rng, size):
    """Element i + 1 is only used in arithmetic if element i is not less than 0, so NaN and infinity are harmless after a
    negative number, and test that the comparison is unordered."""
    a = [tiny(rng) for _ in range(size)]
    for i in range(1, size, 37):
        a[i - 1] = 0x80000000 + rng.randrange(1, SMALLEST_NORMAL)
        a[i] = rng.choice((NAN, INF, INF | 0x80000000, 0x80000000))
    return a


def balanced_gsum(rng, size):
    """The terms of the sum have the sign of x, so choose that of the next x against the sum so far."""
    a, total = [rng.uniform(0, 1)], 0.0
    while len(a) < size:
        x = rng.uniform(0.2, 1)
        if a[-1] >= 0:
            x = -x if total > 0 else x
            total += ((((x + 0.64) * x + 0.7) * x + 0.21) * x + 0.33) * x
        else:
            x *= rng.choice((-1, 1))
        a.append(x)
    return [bits(x) for x in a]


def contents(benchmark, dataset, name, rng, size):
    gsum = benchmark.startswith('gsum')
    if gsum and dataset == 'special':
        return special_gsum(rng, size)
    if gsum and dataset == 'mixed':
        return balanced_gsum(rng, size)
    word = {
        'mixed': mixed,
        'wide': wide,
        'uneven': uneven_sign if gsum else uneven_rows,
        'special': special_factor if name in FACTORS else special_matrix,
    }[dataset]
    return [word(rng, i, 1000 if gsum else size) for i in range(size)]


def write_hex(path, words):
    path.write_text(''.join(f'{w:08x}\n' for w in words))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('benchmark', choices=BENCHMARKS)
    parser.add_argument('dataset', choices=('mixed', 'uneven', 'special', 'wide'))
    parser.add_argument('output', type=Path)
    parser.add_argument('--mem-size', type=int, default=1024)
    parser.add_argument('--seed', type=int, default=2026)
    args = parser.parse_args()
    # A string as the seed does not depend on PYTHONHASHSEED.
    rng = random.Random(f'{args.seed} {args.benchmark} {args.dataset}')
    memories, last_store, timeout = BENCHMARKS[args.benchmark]
    args.output.mkdir(parents=True, exist_ok=True)
    for name in memories:
        write_hex(args.output / f'{name}.hex', contents(args.benchmark, args.dataset, name, rng, args.mem_size))
    write_hex(args.output / 'args.hex', [bits(rng.uniform(-2, 2)) for _ in ('alpha', 'beta')])
    write_hex(args.output / 'tb.hex', [timeout, DRAIN, args.mem_size, last_store])
