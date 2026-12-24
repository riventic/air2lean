#!/usr/bin/env python3
"""Check native transcendental results (the rows of native.zig) against `LibmContract`.

  native.py build ZIG OUT [--target T] [--libc none|musl|gnu|system] [-- FLAGS]
  native.py record ROWS --zig VERSION --target ARCH-OS --libc LIBC [--compiler-rt ROWS]
  native.py run ZIG             the records of this host and compiler, native.json compared

The reference is this file's own multi-precision arithmetic, not a libm. An operation violates the
contract when some result is not acceptable by `Zig.LibmOp.Accepts` (special values, domain,
finiteness, faithful rounding) or its error passes the bound that `BOUNDS` declares. native.json
records, per compiler, target and libc, the greatest error of each operation, the operations that
violate, and whether the program runs compiler_rt's `f32` and `f64` routines: its results are then
bit for bit those of the program without libc. This is evidence for a sample; it proves nothing
about a routine.
"""
import argparse
import collections
import decimal
from decimal import Decimal
import functools
import json
from pathlib import Path
import platform
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RECORDS = HERE / 'native.json'
# format: (significand bits with the leading one, exponent bits)
FORMATS = {'f16': (11, 5), 'f32': (24, 8), 'f64': (53, 11), 'f80': (64, 15), 'f128': (113, 15)}
ROWS = ('f32', 'f64', 'f128')  # the formats of native.zig
TRIG = ('sin', 'cos', 'tan')
OPS = TRIG + ('exp', 'exp2', 'log', 'log2', 'log10')
# Declared error bounds in units in the last place of the exact value. The contract bounds the
# error of the exponentials and logarithms by faithful rounding (below one unit). For the others
# it bounds nothing, and these rows are only a measurement (libSystem's `f64` `tan` passes 2).
BOUNDS = {op: Decimal(1) for op in OPS}
BOUNDS['tan'] = Decimal(3)
DIGITS = 200  # exact for every operand that a logarithm or a small argument depends on
CLOSE = Decimal(10) ** -60  # below this relative distance the exact value is a float

decimal.getcontext().prec = DIGITS
decimal.getcontext().Emax = decimal.MAX_EMAX
decimal.getcontext().Emin = decimal.MIN_EMIN
TWO = Decimal(2)
LN2, LN10 = TWO.ln(), Decimal(10).ln()


class Format:
    """The encodings of a format in IEEE form: an `f80` without its explicit integer bit (`pack`)."""
    def __init__(self, name):
        self.precision, exponent = FORMATS[name]
        self.width = self.precision + exponent
        self.sign = 1 << (self.width - 1)
        self.infinity = ((1 << exponent) - 1) << (self.precision - 1)
        self.minimum = 3 - (1 << (exponent - 1)) - self.precision  # the smallest float is 2^minimum
        self.maximum = self.value(self.infinity - 1)

    def nan(self, bits):
        return bits & ~self.sign > self.infinity

    def infinite(self, bits):
        return bits & ~self.sign == self.infinity

    def value(self, bits):
        """The value of a finite encoding: exact for an integer, else to `DIGITS`."""
        magnitude = bits & ~self.sign
        exponent, fraction = magnitude >> (self.precision - 1), magnitude & ((1 << (self.precision - 1)) - 1)
        if exponent:
            fraction, exponent = fraction | 1 << (self.precision - 1), exponent - 1
        exponent += self.minimum
        value = Decimal(fraction << exponent) if exponent >= 0 else fraction * TWO ** exponent
        return value.copy_negate() if bits & self.sign else value

    def ordinal(self, bits):
        """The encodings in numeric order; both zeros are 0."""
        magnitude = bits & ~self.sign
        return -magnitude if bits & self.sign else magnitude

    def at(self, ordinal):
        """The value at an ordinal, or an infinity past the largest float."""
        if abs(ordinal) >= self.infinity:
            return Decimal('Infinity').copy_sign(Decimal(ordinal))
        value = self.value(abs(ordinal))
        return -value if ordinal < 0 else value

    def ulp(self, exact):
        """The unit in the last place at a real number."""
        exponent = int((abs(exact).ln() / LN2).to_integral_value(decimal.ROUND_FLOOR)) if exact else self.minimum
        return TWO ** max(exponent - self.precision + 1, self.minimum)


@functools.cache
def pi(digits):
    """Machin's formula in integers."""
    unit = 10 ** (digits + 10)

    def arctan(n):
        term = total = unit // n
        k = 1
        while term:
            term //= -n * n
            k += 2
            total += term // k
        return total
    with decimal.localcontext() as context:
        context.prec = digits + 20  # not the caller's: the result is cached
        return Decimal(4 * (4 * arctan(5) - arctan(239))).scaleb(-(digits + 10))


def trig(op, x):
    with decimal.localcontext() as context:
        context.prec = digits = DIGITS + 10 + max(0, x.adjusted())
        right = pi(-(-digits // 500) * 500) / 2  # few distinct values: each is computed once
        turns = int((x / right).to_integral_value(decimal.ROUND_HALF_EVEN))
        y = x - turns * right
        context.prec = DIGITS

        def series(term, k):
            total = Decimal(0)
            while term and term.adjusted() > -DIGITS - 5 + min(0, y.adjusted()):
                total += term
                term *= -y * y / ((k + 1) * (k + 2))
                k += 2
            return total
        sine, cosine = series(y, 1), series(Decimal(1), 0)
        if op == 'tan':
            return sine / cosine if turns % 2 == 0 else -cosine / sine
        return (sine, cosine, -sine, -cosine)[(turns + (op == 'cos')) % 4]


def exact(op, x, fmt):
    """The real value at a finite operand inside the domain, clamped far outside the format."""
    if op in TRIG:
        return trig(op, x)
    if op in ('exp', 'exp2'):
        limit = Decimal(1 << 20)
        x = max(-limit, min(limit, x))
        return (x if op == 'exp' else x * LN2).exp()
    return x.ln() / {'log': 1, 'log2': LN2, 'log10': LN10}[op]


def judge(op, fmt, x, r):
    """(what is wrong with the result `r` at `x` or None, the error in units or None)."""
    negative = bool(x & fmt.sign)
    if fmt.nan(x):
        return (None if fmt.nan(r) else 'a NaN operand gives a number'), None
    if fmt.infinite(x):
        if op in TRIG or (op.startswith('log') and negative):
            return (None if fmt.nan(r) else 'expected a NaN'), None
        want = 0 if negative else fmt.infinity
        return (None if r == want else 'wrong value at an infinity'), None
    value = fmt.value(x)
    if op.startswith('log') and value < 0:
        return (None if fmt.nan(r) else 'expected a NaN outside the domain'), None
    if fmt.nan(r):
        return 'a NaN inside the domain', None
    if not value:
        if op in ('sin', 'tan'):
            return (None if r == x else 'expected the zero operand'), None
        if op.startswith('log'):
            return (None if r == fmt.sign | fmt.infinity else 'expected -inf'), None
    real = exact(op, value, fmt)
    if fmt.infinite(r) and (real >= -fmt.maximum if r & fmt.sign else real <= fmt.maximum):
        return 'infinite result', None
    at = fmt.ordinal(r)
    below, here, above = fmt.at(at - 1), fmt.at(at), fmt.at(at + 1)
    for neighbour in (below, here, above):
        if neighbour.is_finite() and abs(neighbour - real) <= abs(real) * CLOSE:
            real = neighbour  # an exact case, such as `@exp2` of an integer
    error = None if fmt.infinite(r) or real > fmt.maximum else abs(here - real) / fmt.ulp(real)
    faithful = real == here or below < real < above
    if op not in TRIG and not faithful:
        return 'not faithfully rounded', error
    if error is not None and error > BOUNDS[op]:
        return f'error above {BOUNDS[op]} units', error
    return None, error


def measure(rows):
    """(greatest error per format and op, the violating rows per `format op`)."""
    formats = {name: Format(name) for name in ROWS}
    worst = {name: {op: Decimal(0) for op in OPS} for name in ROWS}
    violations, seen = collections.defaultdict(list), set()
    for op, name, x, r in rows:
        seen.add((name, op))
        wrong, error = judge(op, formats[name], int(x, 16), int(r, 16))
        worst[name][op] = max(worst[name][op], error or 0)
        if wrong:
            violations[f'{name} {op}'].append(f'{x} -> {r}: {wrong}')
    if len(seen) != len(ROWS) * len(OPS):
        raise SystemExit('native: the rows miss an operation or a format')
    return worst, violations


def load(path):
    return [line.split() for line in Path(path).read_text().splitlines()]


def narrow(rows):
    return [row for row in rows if row[1] != 'f128']


def record(rows, key, reference):
    worst, violations = measure(rows)
    entry = dict(key, compiler_rt=None if reference is None else narrow(rows) == narrow(reference),
                 violates={name: found[0] for name, found in sorted(violations.items())},
                 greatest_error={name: {op: f'{error:.3g}' for op, error in errors.items()}
                                 for name, errors in worst.items()})
    print(f"{key['zig']} {key['target']} libc {key['libc']}: compiler_rt {entry['compiler_rt']}, violates "
          + (', '.join(entry['violates']) or 'nothing'))
    return entry


def build(zig, out, target, libc, flags=()):
    """A program with libc is a Debug build, as premise MTH-08 needs; the operands are run-time values."""
    triple = target if libc in ('none', 'system') else f'{target}-{libc}'
    mode = ['-OReleaseSafe'] if libc == 'none' else ['-ODebug', '-fllvm', '-lc']
    subprocess.run([zig, 'build-exe', *mode, '-target', triple, '-mcpu=baseline', *flags,
                    f'-femit-bin={out}', '--name', 'probe', str(HERE / 'native.zig')], check=True, cwd=Path(out).parent)


def run(zig):
    version = subprocess.run([zig, 'version'], check=True, text=True, capture_output=True).stdout.strip()
    target = {'arm64': 'aarch64'}.get(platform.machine(), platform.machine()) + '-' + \
        {'Darwin': 'macos'}.get(platform.system(), platform.system().lower())
    wanted = [r for r in json.loads(RECORDS.read_text()) if (r['zig'], r['target']) == (version, target)]
    if not wanted:
        raise SystemExit(f'native: no record for Zig {version} on {target}')
    status, reference = 0, None
    with tempfile.TemporaryDirectory(prefix='air2lean-libm-') as directory:
        for old in sorted(wanted, key=lambda r: r['libc'] != 'none'):
            binary = Path(directory) / old['libc']
            build(str(Path(zig).resolve()), binary, target, old['libc'])
            rows = [line.split() for line in
                    subprocess.run([binary], check=True, text=True, stderr=subprocess.PIPE).stderr.splitlines()]
            reference = rows if old['libc'] == 'none' else reference
            new = record(rows, {k: old[k] for k in ('zig', 'target', 'libc')}, reference)
            if reference is None:
                # No program of this target is a compiler_rt reference (on macOS even one without
                # libc links libSystem): `record --compiler-rt` compared with another target's rows.
                print(f"native: compiler_rt {old['compiler_rt']} is the recorded value, not measured here")
                new['compiler_rt'] = old['compiler_rt']
            if new != old:
                print(f'native: differs from native.json: {json.dumps(new)}', file=sys.stderr)
                status = 1
    return status


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    sub = commands.add_parser('build')
    sub.add_argument('zig')
    sub.add_argument('out', type=Path)
    sub.add_argument('flags', nargs='*')
    sub.add_argument('--target', required=True)
    sub.add_argument('--libc', required=True, choices=['none', 'musl', 'gnu', 'system'])
    sub = commands.add_parser('record')
    sub.add_argument('rows')
    sub.add_argument('--compiler-rt')
    for name in ('zig', 'target', 'libc'):
        sub.add_argument('--' + name, required=True)
    commands.add_parser('run').add_argument('zig')
    args = parser.parse_args()
    if args.command == 'run':
        return run(args.zig)
    if args.command == 'build':
        build(args.zig, args.out.resolve(), args.target, args.libc, args.flags)
        return 0
    key = {'zig': args.zig, 'target': args.target, 'libc': args.libc}
    rows = load(args.rows)
    new = record(rows, key, rows if args.libc == 'none' else args.compiler_rt and load(args.compiler_rt))
    records = json.loads(RECORDS.read_text()) if RECORDS.is_file() else []
    records = [r for r in records if any(r[k] != key[k] for k in key)] + [new]
    records.sort(key=lambda r: ([-int(n) for n in r['zig'].split('.')], r['target'], r['libc']))
    RECORDS.write_text(json.dumps(records, indent=2) + '\n')
    return 0


if __name__ == '__main__':
    sys.exit(main())
