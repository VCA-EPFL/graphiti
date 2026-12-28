"""Run the stand-in gsum_many.bsv with one fault after the other, and make sure that each is reported for the right reason."""
import re
import shutil
import subprocess
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).parent.parent))
from check import blocked_rules, check

# `not_a_fault` means nothing to the stand-in, so this run has to pass.
EXPECTED = {
    'not_a_fault': None,
    'wrong_word': r'1 wrong words, first c\[3\]',
    'wrong_result': r'1 wrong words, first result',
    'stray_store': r'1 wrong words, first c\[1000\]',
    'late_store': r'late store: c\[9\] changed',
    'next_cycle_store': r'late store: c\[9\] changed',
    'late_announcement': r'late store: announced 30 cycles after',
    'no_result': r'timeout: no result after',
    'second_result': r'second result 501 cycles after',
    'not_ready': r'timeout: the inputs were not accepted',
    'early_finish': r'the simulation stopped before its end',
    'killed': r'the simulation stopped with exit',
}

simulation, data, directory = (Path(p).resolve() for p in sys.argv[1:])
directory.mkdir(parents=True, exist_ok=True)
for name in ('c.hex', 'args.hex', 'tb.hex'):
    shutil.copy(data / name, directory)
settings = (directory / 'tb.hex').read_text().split()
(directory / 'tb.hex').write_text('\n'.join(['00002710', *settings[1:]]) + '\n')
reference = (data / 'ref.txt').read_text()
stored = re.findall(r'^MEM c 000[0-9] (\w+)$', reference, re.M) + re.findall(r'^RESULT (\w+)$', reference, re.M)
(directory / 'stub.hex').write_text('\n'.join(stored) + '\n')

failed = 0
for fault, expected in EXPECTED.items():
    log = directory / f'{fault}.log'
    run = subprocess.run([simulation, f'+{fault}'], cwd=directory, capture_output=True, text=True)
    code = 137 if fault == 'killed' else run.returncode
    log.write_text(f'{run.stdout}{run.stderr}EXIT {code}\n')
    _, reason = check(log, data / 'ref.txt')
    ok = reason is None if expected is None else reason is not None and re.match(expected, reason)
    failed += not ok
    print(f'{fault:<18} {"ok " if ok else "BAD"} {reason or "pass"}')

blocked = blocked_rules(simulation.parent / 'obj' / 'mkgsum_many.sched')
ok = blocked == {'loser': ['winner']}
failed += not ok
print(f'{"blocked rule":<18} {"ok " if ok else "BAD"} {blocked}')
sys.exit(failed > 0)
