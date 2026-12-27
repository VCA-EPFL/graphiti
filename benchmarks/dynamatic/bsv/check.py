"""Compare the logs of the simulations with the C references, bit for bit, and print a table of all runs.

A run passes if the testbench reported no failure and got to its end (DONE, exit code 0), and if the return value and every
word of the written memories are equal to those of the reference.
"""
import argparse
import re
import sys
from pathlib import Path


def words(text):
    """The return value and the memories, from RESULT and MEM lines."""
    found = {}
    for line in text.splitlines():
        match line.split():
            case ['RESULT', value]:
                key = 'result'
            case ['MEM', name, address, value]:
                key = f'{name}[{int(address, 16)}]'
            case _:
                continue
        if key in found:
            raise ValueError(f'{key} is there twice')
        found[key] = value
    return found


def check(log, reference):
    """The number of cycles (or None), and why the run fails (or None)."""
    if not log.exists():
        return None, 'not simulated, see the output of make'
    text = log.read_text()
    lines = text.splitlines()
    cycles = next((int(x.split()[1]) for x in lines if x.startswith('CYCLES ')), None)
    failures = [x.removeprefix('FAIL ') for x in lines if x.startswith('FAIL ')]
    if failures:
        return cycles, failures[0]
    if lines[-1:] != ['EXIT 0']:
        return cycles, f'the simulation stopped with {lines[-1].lower() if lines else "no output"}'
    if 'DONE' not in lines or cycles is None:
        return cycles, 'the simulation stopped before its end'
    # Bluesim goes on without the contents of a memory if its file is missing or too short.
    if problem := next((x for x in lines if x.startswith(('Error', 'Warning'))), None):
        return cycles, problem
    expected, actual = words(reference.read_text()), words(text)
    if 'result' not in expected:
        raise ValueError(f'{reference} has no result')
    if expected.keys() != actual.keys():
        return cycles, f'{len(expected.keys() ^ actual.keys())} words are only in one of simulation and reference'
    wrong = [k for k in expected if expected[k] != actual[k]]
    if wrong:
        k = wrong[0]
        return cycles, f'{len(wrong)} wrong words, first {k}: {actual[k]} instead of {expected[k]}'
    return cycles, None


def blocked_rules(schedule):
    """The rules that bsc blocks because of a conflict, with those that block them, from the output of -show-schedule."""
    found = re.findall(r'^Rule: (\S+)$.*?^Blocking rules: (.*?)^\s*$', schedule.read_text(), re.M | re.S)
    return {rule: re.split(r'[,\s]+', blockers.strip()) for rule, blockers in found if blockers.strip() != '(none)'}


def print_blocked_rules(build, circuits, variants):
    """bsc gives no warning if the conflict goes through a CReg. The results are right, but the rule can cost cycles or starve."""
    notes = []
    for circuit in circuits:
        for variant in variants:
            schedules = [p for p in (build / variant / circuit / 'obj').glob('*.sched') if not p.stem.startswith('mkTb_')]
            if not schedules:
                notes.append(f'{circuit} {variant}: no schedule')
            for path in sorted(schedules):
                for rule, blockers in blocked_rules(path).items():
                    notes.append(f'{circuit} {variant}: {path.stem}.{rule} by {" ".join(blockers)}')
    print('\nBlocked rules (a note, not a failure):' + ''.join(f'\n  {n}' for n in notes or ['none']))


def table(build, benchmarks, variants, datasets):
    failed = 0
    row = '{:<16} {:<8} {:<8} {:<5} {:>8}  {}'
    print(row.format('benchmark', 'variant', 'data set', '', 'cycles', '').rstrip())
    for benchmark in benchmarks:
        for variant in variants:
            for dataset in datasets:
                cycles, failure = check(build / variant / benchmark / f'{dataset}.log',
                                        build / 'data' / benchmark / dataset / 'ref.txt')
                failed += failure is not None
                print(row.format(benchmark, variant, dataset, 'FAIL' if failure else 'pass',
                                 '-' if cycles is None else cycles, failure or '').rstrip())
    return failed


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('build', type=Path)
    parser.add_argument('--benchmarks', nargs='*', default=[])
    parser.add_argument('--extra', nargs='*', default=[], help='derived circuits, in a table of their own')
    parser.add_argument('--variants', nargs='+', required=True)
    parser.add_argument('--datasets', nargs='+', required=True)
    args = parser.parse_args()
    failed = 0
    if args.benchmarks:
        failed += table(args.build, args.benchmarks, args.variants, args.datasets)
    if args.extra:
        print('\nNot a benchmark of the repository, see README.md:')
        failed += table(args.build, args.extra, args.variants, args.datasets)
    print_blocked_rules(args.build, args.benchmarks + args.extra, args.variants)
    total = (len(args.benchmarks) + len(args.extra)) * len(args.variants) * len(args.datasets)
    print(f'\n{total - failed} of {total} runs passed')
    sys.exit(failed > 0)
