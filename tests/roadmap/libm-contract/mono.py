#!/usr/bin/env python3
"""Are the native transcendental routines monotone (`LibmMono`)? (rows of mono.zig, mono.json)

  mono.py build ZIG OUT --target ARCH-OS --libc none|musl|gnu|system --mode MODE [-- FLAGS]
  mono.py record ROWS --zig VERSION --target ARCH-OS --libc LIBC --mode MODE
  mono.py run ZIG            the records of this host and compiler, mono.json compared
  mono.py table              the table of docs/floats.md

mono.json records for each build and operation the digest of its results, and for each digest the number
of pairs of neighbours, of violations, and the violation at the least operand. `f16` and `f32` have every
pair on which the operation is monotone. `f64`, `f80` and `f128` have the windows of `windows()`: a sample,
which can refute the contract and prove nothing. The commands are those of bounds.py.
"""
from fractions import Fraction
import functools
from pathlib import Path
import random
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import bounds  # noqa: E402
import native  # noqa: E402
from bounds import FORMATS, SAMPLED  # noqa: E402

RECORDS = HERE / 'mono.json'
SOURCES = ('mono.zig', 'bounds.zig')
OPS = ('sin', 'cos', 'tan', 'sin+', 'cos+', 'exp', 'exp2', 'log', 'log2', 'log10')
PAIRS = {'f64': 1024, 'f80': 256, 'f128': 64}  # the length of a window
RIGHT, LN2 = Fraction(native.pi(400)) / 2, Fraction(native.LN2)


def floor(name, value):
    """The ordinal of the greatest float at most a number `>= 0` below the greatest float."""
    fmt = FORMATS[name]
    least = Fraction(2) ** fmt.minimum
    if value < least * (1 << (fmt.precision - 1)):
        return int(value / least)
    at = bounds.encode(name, value)
    return at if magnitude(name, at) <= value else at - 1


def magnitude(name, ordinal):
    """The exact value of an ordinal `>= 0`."""
    precision = FORMATS[name].precision
    exponent, fraction = ordinal >> (precision - 1), ordinal & ((1 << (precision - 1)) - 1)
    if exponent:
        fraction, exponent = fraction | 1 << (precision - 1), exponent - 1
    return fraction * Fraction(2) ** (exponent + FORMATS[name].minimum)


def window(name, family, center, negative, low=0, high=None):
    """The pairs around an ordinal between the ordinals `low` and `high`."""
    high = min(high, FORMATS[name].infinity - 1) if high is not None else FORMATS[name].infinity - 1
    start = max(low, center - PAIRS[name] // 2)
    count = min(high, start + PAIRS[name]) - start
    return (f'{name} {family} {start:x} {count} ', negative) if count > 0 else None


def trig_windows(name):
    """Windows at the operands of bounds.py, cut at the multiples of `pi / 2`: the hardest reductions and the
    turning points are at their ends. More at the small powers of 2, where a routine changes to a shorter
    formula. No window where neighbours are more than 1 apart."""
    fmt = FORMATS[name]
    last = floor(name, Fraction(1 << fmt.precision))
    operands = [bounds.ieee(name, line.split()[1]) for line in bounds.operands() if line.startswith(name + ' ')]
    operands += [floor(name, Fraction(1, 1 << e)) | sign for e in range(fmt.precision + 4) for sign in (0, fmt.sign)]
    for bits in operands:
        at = bits & ~fmt.sign
        if at >= last:
            continue
        turns = magnitude(name, at) // RIGHT
        low = floor(name, turns * RIGHT) + (turns > 0)
        found = window(name, 'trig', at, bits & fmt.sign, low, floor(name, (turns + 1) * RIGHT))
        if found:
            yield found[0] + f'{turns % 4} ' + '+-'[bool(found[1])]


def exp_windows(name, family, unit):
    """Windows where a routine changes its table entry or its reduction (`k + 1/2` steps of `2^-t`), at the ends of
    the ranges of all formats, and at random operands. `unit`: the operand whose result is 2."""
    rng = random.Random(f'F02 mono {name} {family}')
    fmt = FORMATS[name]
    limit = 1 - fmt.minimum
    edges = [Fraction(k) for f in FORMATS.values() for k in
             (2 - f.minimum - f.precision, f.minimum, f.minimum - 1, f.minimum + f.precision - 1)]
    steps = []
    for t in (0, 1, 4, 5, 6, 7, 8):
        for bits in range(1, limit.bit_length() + t):
            steps += [Fraction(2 * rng.getrandbits(bits) + 1, 2 << t) * rng.choice((1, -1)) for _ in range(8)]
    tiny = [Fraction(m) / 2 ** e * s for e in range(fmt.precision + 4) for s in (1, -1) for m in (1, 1 + rng.random())]
    anywhere = [Fraction(rng.random()) * 2 ** rng.randrange(limit.bit_length()) * rng.choice((1, -1)) for _ in range(500)]
    for power in [Fraction(0)] + edges + steps + tiny + anywhere:
        if abs(power) <= limit:
            yield window(name, family, floor(name, abs(power * unit)), power < 0)


def log_windows(name):
    """Windows where a routine changes its table entry (`j / 2^t` steps of the significand, `sqrt 2`), near 1,
    at the subnormals, and at random operands."""
    rng = random.Random(f'F02 mono {name} log')
    fmt = FORMATS[name]
    top = -(fmt.minimum + fmt.precision - 2)
    root = Fraction(native.TWO.sqrt())
    found = []
    for t in range(9):
        for _ in range(60):
            exponent = rng.choice((0, -1, rng.randrange(-top + 1, top)))
            found.append((1 + Fraction(rng.randrange(1 << t), 1 << t)) * Fraction(2) ** exponent)
    found += [root * Fraction(2) ** rng.randrange(-top + 1, top) for _ in range(60)] + [root / 2, root]
    found += [1 + s * Fraction(m) / 2 ** e for e in range(2, fmt.precision + 4) for s in (1, -1)
              for m in (1, 1 + rng.random())]
    ordinals = [floor(name, v) for v in found] + [0, 1 << (fmt.precision - 1), fmt.infinity - 1]
    ordinals += [rng.randrange(fmt.infinity) for _ in range(300)]
    ordinals += [rng.getrandbits(rng.randrange(1, fmt.precision)) for _ in range(300)]  # subnormals
    for at in ordinals:
        yield window(name, 'log', at, False)


@functools.cache
def windows():
    """The lines of windows.txt: fixed, so a record can be compared."""
    out = []
    for name in SAMPLED:
        out += trig_windows(name)
        for found in (exp_windows(name, 'exp', LN2), exp_windows(name, 'exp2', Fraction(1)), log_windows(name)):
            out += [text + '0 ' + '+-'[negative] for text, negative in filter(None, found)]
    return list(dict.fromkeys(out))


def data():
    """The file that mono.zig embeds."""
    return 'windows.txt', windows()


@functools.cache
def pairs(name, op):
    """How many pairs mono.zig runs: a build that skips one has no record."""
    family = 'trig' if op[:3] in native.TRIG else 'log' if op.startswith('log') else op
    if name in SAMPLED:
        return sum(int(line.split()[3]) for line in windows() if line.startswith(f'{name} {family} '))
    last = FORMATS[name].infinity - 1
    if family == 'log':
        return last + 2  # with the two zeros, in both orders
    if family != 'trig':
        return 2 * last + 2
    shift = RIGHT if op[:3] != 'cos' else 0
    if name == 'f32':  # neighbours up to 2^25 are at most 2 apart, so each turning point is between two of its own
        limit = Fraction(1 << 25)
        return 2 * (floor(name, limit) - (limit + shift) // (2 * RIGHT)) + 2
    parts = [(magnitude(name, at) + shift) // (2 * RIGHT) for at in range(last + 1)]
    return 2 * sum(a == b for a, b in zip(parts, parts[1:])) + 2


def refutes(op, name, row):
    """Does a row `x y f(x) f(y)` break `LibmMono`: `x <= y` on an interval where the exact function is monotone,
    and the results in the other order? By exact arithmetic, not by the program that found the row."""
    fmt = FORMATS[name]
    x, y, fx, fy = (bounds.ieee(name, bits) for bits in row)
    low, high = (Fraction(-1 if bits & fmt.sign else 1) * magnitude(name, bits & ~fmt.sign) for bits in (x, y))
    if low > high:
        return False
    if op.startswith('log'):
        rises = low >= 0
        if not rises:
            return False
    elif op[:3] in native.TRIG:
        turns = low // RIGHT
        if high > (turns + 1) * RIGHT:  # `RIGHT` is not a float, so no operand is on a multiple but zero
            return False
        rises = op == 'tan' or turns % 4 in ((0, 3) if op[:3] == 'sin' else (2, 3))
    else:
        rises = True
    if fmt.nan(fx) or fmt.nan(fy):
        return True
    return fmt.ordinal(fx) > fmt.ordinal(fy) if rises else fmt.ordinal(fx) < fmt.ordinal(fy)


def record(lines, key, records):
    entry = dict(key, results={})
    for line in lines:
        _, name, op, count, digest, violations, *row = line.split()
        if int(count) != pairs(name, op):
            raise SystemExit(f'mono: not all pairs of {name} {op}: {count} for {pairs(name, op)}')
        verdict = {'pairs': int(count), 'violations': int(violations)}
        if verdict['violations']:
            if not refutes(op, name, row):
                raise SystemExit(f'mono: no violation of {name} {op}: {row}')
            x, y, fx, fy = row
            verdict['row'] = f'{x} {y} -> {fx} {fy}'
        if records['results'].setdefault(f'{name} {op}', {}).setdefault(digest, verdict) != verdict:
            raise SystemExit(f'mono: two verdicts for the results {digest} of {name} {op}')
        entry['results'][f'{name} {op}'] = digest
    if set(entry['results']) != {f'{name} {op}' for name in FORMATS for op in OPS}:
        raise SystemExit('mono: the rows miss an operation or a format')
    refuted = [f'{o}: {found["violations"]} of {found["pairs"]}' for o, d in entry['results'].items()
               if (found := records['results'][o][d])['violations']]
    print(' '.join(key.values()) + ': not monotone: ' + (', '.join(refuted) or 'nothing'))
    return entry


def table(records):
    """The table of docs/floats.md: the operations with a violation in each format."""
    def cell(r, name, beside):
        ops = ['sin' + beside, 'cos' + beside, *(op for op in OPS if op[:3] not in ('sin', 'cos'))]
        found = [op.rstrip('+') for op in ops if records['results'][f'{name} {op}'][r['results'][f'{name} {op}']]['violations']]
        return ', '.join(f'`{op}`' for op in found) or 'none'
    return bounds.table_of(records, 'Operations with a violation', cell)


if __name__ == '__main__':
    sys.exit(bounds.main(sys.modules[__name__]))
