#!/usr/bin/env python3
"""Which `LibmBound` do the native transcendental operations meet? (rows of bounds.zig, bounds.json)

  bounds.py build ZIG OUT --target ARCH-OS --libc none|musl|gnu|system --mode MODE [--family trig|exp|log]... [-- FLAGS]
  bounds.py record ROWS --zig VERSION --target ARCH-OS --libc LIBC --mode MODE
  bounds.py run ZIG            the records of this host and compiler, bounds.json compared
  bounds.py table              the tables of docs/floats.md

A row meets the bound `k` (`Zig.LibmOp.Near`) unless a float at least `k` units past the exact value lies
before the result. An exponential or a logarithm meets the bound 0 at a row exactly if it meets `LibmContract`
there. The reference is native.py's multi-precision arithmetic. bounds.json records for each
build and operation the digest of its results, and for each digest the least bound that no row refutes
(`null`: none up to LIMIT, so no bound is claimed) with the row that decides it. Every `f16` is an operand of
all operations, and every `f32` one of `@sin`, `@cos` and `@tan`. The other rows are at the operands of
`operands()`: a sample, which can refute a bound and prove none.

A program built for some families (`--family`) prints their rows only, and `record` then keeps the recorded
results of the others: the `f32` sweeps of `trig` take minutes, the rest seconds.
"""
import argparse
import collections
import functools
import hashlib
import json
from decimal import Decimal
from fractions import Fraction
from pathlib import Path
import platform
import random
import shutil
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import native  # noqa: E402

RECORDS = HERE / 'bounds.json'
SOURCES = ('bounds.zig',)
FAMILIES = {'trig': ('sin', 'cos', 'tan', 'sin+', 'cos+'), 'exp': ('exp', 'exp2'), 'log': ('log', 'log2', 'log10')}
OPS = sum(FAMILIES.values(), ())
SWEPT, SAMPLED = ('f16', 'f32'), ('f64', 'f80', 'f128')  # of `trig`; the other families have rows in all formats
LIMIT = 8  # the greatest bound that a record states
KEYS = ('zig', 'target', 'libc', 'mode')
FORMATS = {name: native.Format(name) for name in SWEPT + SAMPLED}
# Operands of the greatest errors that random searches found: 10^8 `f64` operands per routine, and
# 3 * 10^8 for libSystem's `tan`, whose errors pass 3 units in the last place.
HARD = ['75ba75f0659cfd53', '6a913ef173ef7f5f', '474f2f541a44b35e', '403d0f8dbf24df7a', '56181a88caffea8c',
        '405a82af03c52560', '402dd9cbdf639d5c', '407f76d05e4991d7', '407203f4ee0aac68', '7f29659ef6d88e56',
        '402ddd0c60bc33d2', '40612e409296d1ef', '4064e90a6cfa1865', '405a81f04cfd403b', '3fe57cabeb6d1d67']


def ieee(name, text):
    """The encoding as `native.Format` reads it: an `f80` loses its integer bit."""
    bits = int(text, 16)
    return bits if name != 'f80' else (bits >> 64) << 63 | bits & ((1 << 63) - 1)


def text(name, bits):
    if name == 'f80':
        exponent = bits >> 63
        bits = exponent << 64 | (1 << 63 if exponent & 0x7fff else 0) | bits & ((1 << 63) - 1)
    return f'{bits:x}'


def encode(name, value):
    """The float nearest to a positive number of the normal range, by its fraction."""
    fmt = FORMATS[name]
    value = Fraction(value)
    exponent = value.numerator.bit_length() - value.denominator.bit_length() - fmt.precision
    scaled = value / Fraction(2) ** exponent
    while scaled >= 1 << fmt.precision:
        scaled, exponent = scaled / 2, exponent + 1
    while scaled < 1 << (fmt.precision - 1):
        scaled, exponent = scaled * 2, exponent - 1
    mantissa = round(scaled)
    return ((exponent - fmt.minimum + 1) << (fmt.precision - 1)) + mantissa - (1 << (fmt.precision - 1))


def floor(name, value):
    """The ordinal of the greatest float at most a number `>= 0` below the greatest float."""
    fmt = FORMATS[name]
    least = Fraction(2) ** fmt.minimum
    if value < least * (1 << (fmt.precision - 1)):
        return int(value / least)
    at = encode(name, value)
    return at if magnitude(name, at) <= value else at - 1


def magnitude(name, ordinal):
    """The exact value of an ordinal `>= 0`."""
    precision = FORMATS[name].precision
    exponent, fraction = ordinal >> (precision - 1), ordinal & ((1 << (precision - 1)) - 1)
    if exponent:
        fraction, exponent = fraction | 1 << (precision - 1), exponent - 1
    return fraction * Fraction(2) ** (exponent + FORMATS[name].minimum)


def near_multiples(name, exponents):
    """The operands `m * 2^e` nearest to a multiple of `pi / 2`: `m` is the denominator of a convergent of
    `2^e / (pi / 2)`. They cancel the most digits in the reduction of the operand."""
    fmt = FORMATS[name]
    for exponent in exponents:
        digits = 80 + 2 * fmt.precision // 3 + max(0, exponent) * 302 // 1000
        ratio = 2 * Fraction(2) ** exponent / Fraction(native.pi(digits))
        a, b = ratio.numerator, ratio.denominator
        before, last = 1, 0
        best = []
        while b:
            quotient = a // b
            a, b = b, a - quotient * b
            before, last = last, quotient * last + before
            if last >= 1 << fmt.precision:
                break
            best.append(last)
        for m in best[-2:]:
            yield encode(name, m * Fraction(2) ** exponent)


@functools.cache
def operands():
    """`format operand` of every sampled operand of `@sin`, `@cos` and `@tan`: fixed, so a record can be compared."""
    out = []
    for name in SAMPLED:
        fmt = FORMATS[name]
        bias = -(fmt.minimum + fmt.precision - 2)
        rng = random.Random(f'F02 {name}')
        bits = [0, 1, 2, fmt.infinity, fmt.infinity + 1, fmt.infinity - 1, 1 << (fmt.precision - 1),
                (1 << (fmt.precision - 1)) - 1]
        top = bias - fmt.precision + 1  # the exponent of the greatest floats' last place
        bits += near_multiples(name, range(-fmt.precision, 65))
        bits += near_multiples(name, range(65, top + 1, max(1, top // (400 if name == 'f64' else 40))))
        quarter = Fraction(native.pi(60)) / 4
        for k in list(range(1, 41)) + [2 ** j + d for j in range(6, 30) for d in (-1, 0, 1)]:
            nearest = encode(name, k * quarter)
            bits += range(nearest - 2, nearest + 3)
        for low, high, count in ((-40, -1, 1000), (-1, 5, 5000), (5, 40, 1500), (40, bias, 1500)):
            for _ in range(count):
                exponent = rng.randrange(low, high) + bias
                bits.append(exponent << (fmt.precision - 1) | rng.getrandbits(fmt.precision - 1))
        if name == 'f64':
            bits += [int(x, 16) for x in HARD]
        sign = fmt.sign
        bits = [b | (sign if i % 4 == 3 else 0) for i, b in enumerate(bits)] + [sign, sign | fmt.infinity]
        out += [f'{name} {text(name, b)}' for b in bits]
    return out


def exp_values(fmt, rng):
    """Operands of `@exp2`, and in units of `ln 2` of `@exp`: the ends of the ranges of all formats, integers (exact
    results), the points `k + 1/2` steps of `2^-t` where a routine changes its table entry, tiny ones and random ones."""
    limit = 1 - fmt.minimum
    for f in FORMATS.values():
        yield from (Fraction(k) for k in (2 - f.minimum - f.precision, f.minimum, f.minimum - 1, f.minimum + f.precision - 1))
    yield from (Fraction(s * k) for k in range(1, 65) for s in (1, -1))
    for t in (0, 1, 4, 5, 6, 7, 8):
        for bits in range(1, limit.bit_length() + t):
            yield from (Fraction(2 * rng.getrandbits(bits) + 1, 2 << t) * rng.choice((1, -1)) for _ in range(3))
    yield from (s * Fraction(1 + rng.random() * d) / 2 ** e for e in range(fmt.precision + 4) for s in (1, -1) for d in (0, 1))
    for _ in range(500):
        yield Fraction(rng.random()) * 2 ** rng.randrange(limit.bit_length()) * rng.choice((1, -1))


def log_values(fmt, rng):
    """Operands of the logarithms: around 1, powers of 2 and 10 (exact results), the steps `j / 2^t` of a table over the
    significand, and random ones. Positive but for a few, whose results are NaNs."""
    top = 2 - fmt.minimum - fmt.precision
    yield from (1 + s * Fraction(1 + rng.random() * d) / 2 ** e for e in range(1, fmt.precision + 4) for s in (1, -1)
                for d in (0, 1, 1))
    yield from (Fraction(2) ** e for e in range(-top, top) if abs(e) < 40 or rng.randrange(top) < 100)
    yield from (Fraction(10) ** e for e in range(50) if 10 ** e < 1 << top)
    for t in range(9):
        for _ in range(60):
            yield (1 + Fraction(rng.randrange(1 << t), 1 << t)) * Fraction(2) ** rng.choice((0, -1, rng.randrange(-top, top)))
    yield from ((1 + Fraction(rng.random())) * Fraction(2) ** rng.randrange(-top, top) for _ in range(500))
    yield from (-Fraction(rng.random()) * Fraction(2) ** rng.randrange(-top, top) for _ in range(20))


@functools.cache
def rows(family, name):
    """The operands of a family's rows in a format."""
    if family == 'trig':
        return [line.split()[1] for line in operands() if line.startswith(name + ' ')]
    fmt = FORMATS[name]
    if name == 'f16':
        return [text(name, bits) for bits in range(1 << fmt.width)]
    rng = random.Random(f'F02 {name} {family}')
    least = 1 << (fmt.precision - 1)
    bits = [b | sign for sign in (0, fmt.sign) for b in
            (0, 1, 2, least - 1, least, least + 1, fmt.infinity - 1, fmt.infinity, fmt.infinity + 1, fmt.infinity + least // 2)]
    if family == 'exp':
        values = [v * unit for v in exp_values(fmt, rng) for unit in (1, Fraction(native.LN2))]
    else:
        values = list(log_values(fmt, rng))
        bits += [rng.getrandbits(rng.randrange(1, fmt.precision)) for _ in range(300)]  # subnormals
    for value in values:
        at = floor(name, abs(value))
        bits += [b | (fmt.sign if value < 0 else 0) for b in (at - 1, at, at + 1) if 0 <= b < fmt.infinity]
    return [text(name, b) for b in dict.fromkeys(bits)]


def data(families=None):
    """The file that bounds.zig embeds."""
    families = families or FAMILIES
    return 'operands.txt', ['sweep'] * ('trig' in families) + [
        f'{family} {name} {x}' for family in families for name in FORMATS for x in rows(family, name)]


@functools.cache
def exact(op, name, x):
    """The real value at an operand that has one. An exponential or a logarithm of a rational number is rational only
    in the cases named here; there it is a float, or outside the format."""
    fmt = FORMATS[name]
    value = fmt.value(x)
    real = native.exact(op.rstrip('+'), value, fmt)
    near = real.to_integral_value()
    if op in ('log2', 'log10') and abs(real - near) < native.CLOSE:
        if magnitude(name, x) == Fraction(int(op[3:])) ** int(near):
            return near
    if op == 'exp2' and value == value.to_integral_value() and fmt.minimum <= value < 3 - fmt.minimum - fmt.precision:
        return fmt.at(floor(name, Fraction(2) ** int(value)))
    # Nearer to 0 than the arithmetic resolves, or to the float `lead`: another number on the same side of it.
    tiny = native.TWO.scaleb(-native.DIGITS + 5)
    if op.startswith('exp') and real < fmt.at(1) * tiny:
        return fmt.at(1) * tiny
    lead, side = {'sin': (value, -1), 'tan': (value, 1), 'cos': (Decimal(1), -1),
                  'exp': (Decimal(1), 1 if value > 0 else -1)}.get(op[:3], (None, 0))
    return real * (1 + side * tiny) if value and real == lead else real


def limit(op, fmt, x):
    """The result where the exact function has no real value (`LibmOp.AtInf`, `AtZero`, `DomainError`), else None."""
    nan = fmt.infinity + 1
    if fmt.nan(x):
        return nan
    if op.startswith('log'):
        if not x & ~fmt.sign:
            return fmt.sign | fmt.infinity
        return nan if x & fmt.sign else x if fmt.infinite(x) else None
    if fmt.infinite(x):
        return nan if op[:3] in native.TRIG else 0 if x & fmt.sign else x
    return None


def least_bound(op, name, x, r):
    """The least `k` that the result `r` at `x` does not refute, or None if it breaks a condition of
    `LibmOp.Accepts` other than finiteness (NaN, a value at zero or an infinity)."""
    fmt = FORMATS[name]
    want = limit(op, fmt, x)
    if want is not None:
        return 0 if r == want or fmt.nan(want) and fmt.nan(r) else None
    if fmt.nan(r) or (not x & ~fmt.sign and op[:3] in ('sin', 'tan') and r != x):
        return None
    real, at = exact(op, name, x), fmt.ordinal(r)
    here = fmt.at(at)
    if here == real:
        return 0
    before = fmt.at(at - 1 if here > real else at + 1)
    distance = before - real if here > real else real - before
    unit = abs(real) * native.TWO ** (1 - fmt.precision) + native.TWO ** fmt.minimum
    return 0 if distance < 0 else int(distance / unit) + 1


def judge(op, name, rows):
    """The result of an operation: its least bound, and the row with the greatest one or error."""
    worst = None
    for x, r in rows:
        bound = least_bound(op, name, ieee(name, x), ieee(name, r))
        fmt = FORMATS[name]
        at, value = ieee(name, x), fmt.at(fmt.ordinal(ieee(name, r)))
        error = Decimal(0)
        if bound is not None and limit(op, fmt, at) is None and value.is_finite():
            real = exact(op, name, at)
            error = abs(value - real) / fmt.ulp(real)
        key = (bound is None, bound or 0, error)
        if worst is None or key > worst[0]:
            worst = key, x, r
    (broken, bound, error), x, r = worst
    return {'bound': None if broken or bound > LIMIT else bound, 'row': f'{x} -> {r}', 'error': f'{error:.3g}'}


def record(lines, key, records):
    results = records['results']
    found, entry = {}, dict(key, results={})
    for line in lines:
        kind, name, op, *rest = line.split()
        if kind == 'sweep':
            count, digest, x, r = rest
            if int(count) != 2 * FORMATS[name].infinity:
                raise SystemExit(f'bounds: the {name} sweep of {op} is not complete')
            found[name, op] = (digest, [(x, r)])
        else:
            found.setdefault((name, op), (None, []))[1].append(rest)
    old = next((r['results'] for r in records['builds'] if all(r[k] == key[k] for k in KEYS)), {})
    for family, ops in FAMILIES.items():
        wanted = {(name, op) for name in FORMATS for op in ops}
        if wanted.isdisjoint(found) and old:  # a program without this family
            entry['results'] |= {f'{name} {op}': old[f'{name} {op}'] for name, op in wanted}
            continue
        if not wanted <= found.keys():
            raise SystemExit(f'bounds: the rows miss an operation or a format of {family}')
        for name, op in wanted:
            digest, pairs = found[name, op]
            if digest is None and [x for x, _ in pairs] != rows(family, name):
                raise SystemExit(f'bounds: not the operands of {name} {op}')
    for (name, op), (digest, pairs) in found.items():
        digest = digest or hashlib.sha256('\n'.join(r for _, r in pairs).encode()).hexdigest()[:16]
        known = results.setdefault(f'{name} {op}', {})
        if digest not in known:  # one digest, the same results
            known[digest] = judge(op, name, pairs)
        entry['results'][f'{name} {op}'] = digest
    entry['results'] = dict(sorted(entry['results'].items()))
    refuted = [f'{o}: {results[o][d]["bound"]}' for o, d in entry['results'].items() if results[o][d]['bound'] != 0]
    print(' '.join(key.values()) + ': bound 0 refuted for ' + (', '.join(refuted) or 'nothing'))
    return entry


def build(this, zig, out, target, libc, mode, flags=(), families=None):
    triple = target if libc in ('none', 'system') else f'{target}-{libc}'
    with tempfile.TemporaryDirectory(prefix='air2lean-bounds-') as directory:
        for source in this.SOURCES:
            shutil.copy(HERE / source, directory)
        name, lines = this.data(families) if families else this.data()
        (Path(directory) / name).write_text('\n'.join(lines) + '\n')
        subprocess.run([zig, 'build-exe', f'-O{mode}', '-fllvm', *([] if libc == 'none' else ['-lc']), '-target', triple,
                        '-mcpu=baseline', *flags, f'-femit-bin={out}', '--name', 'bounds', this.SOURCES[0]],
                       check=True, cwd=directory)


def load(path=RECORDS):
    return json.loads(path.read_text()) if path.is_file() else {'results': {}, 'builds': []}


def save(records, path):
    used = collections.defaultdict(set)
    for entry in records['builds']:
        for name, digest in entry['results'].items():
            used[name].add(digest)
    records['results'] = {name: {d: v for d, v in sorted(records['results'][name].items()) if d in used[name]}
                          for name in sorted(used)}
    records['builds'].sort(key=lambda r: ([-int(n) for n in r['zig'].split('.')], r['target'], r['libc'], r['mode']))
    path.write_text(json.dumps(records, indent=1) + '\n')


def table(records):
    """The tables of docs/floats.md: the least bounds in each format."""
    def cells(*ops):
        def cell(r, name, beside):
            found = [records['results'][o][r['results'][o]]['bound'] for o in
                     (f'{name} {op}{beside if op in ("sin", "cos") else ""}' for op in ops)]
            return ' '.join('–' if k is None else str(k) for k in found)
        return table_of(records, 'Bounds of ' + ' '.join(f'`@{op}`' for op in ops), cell)
    return cells('sin', 'cos', 'tan') + '\n\n' + cells(*FAMILIES['exp'], *FAMILIES['log'])


def table_of(records, title, cell):
    """One line for all builds that share the cells of all formats. A joined `sin` and `cos` gets lines of its
    own where its cells differ."""
    lines = collections.defaultdict(lambda: collections.defaultdict(list))
    for r in records['builds']:
        cells = [tuple(cell(r, name, beside) for name in FORMATS) for beside in ('', '+')]
        for cell_, joined in {cells[1]: ', `@sin` beside `@cos`', cells[0]: ''}.items():
            libc = {'none': 'without libc', 'system': ''}.get(r['libc'], 'with ' + r['libc'])
            lines[cell_][f"{r['target']} {libc}".strip() + joined, r['zig']].append(r['mode'])
    out = [f'| {title} | ' + ' | '.join(f'`{name}`' for name in FORMATS) + ' |', '|---' * (len(FORMATS) + 1) + '|']
    for cells, builds in lines.items():
        by_version, versions = collections.defaultdict(list), collections.defaultdict(list)
        for (target, zig), modes in builds.items():
            only = '' if len(modes) == 2 else f' ({modes[0]})'
            by_version[zig].append(target + only)
        for zig, targets in by_version.items():
            versions[', '.join(targets)].append(zig)
        out.append('| ' + '; '.join(f"{', '.join(zigs)}: {targets}" for targets, zigs in versions.items()) + ' | '
                   + ' | '.join(cells) + ' |')
    return '\n'.join(out)


def run(this, zig):
    version = subprocess.run([zig, 'version'], check=True, text=True, capture_output=True).stdout.strip()
    target = {'arm64': 'aarch64'}.get(platform.machine(), platform.machine()) + '-' + \
        {'Darwin': 'macos'}.get(platform.system(), platform.system().lower())
    records = load(this.RECORDS)
    wanted = [r for r in records['builds'] if (r['zig'], r['target']) == (version, target)]
    if not wanted:
        raise SystemExit(f'{this.RECORDS.name}: no record for Zig {version} on {target}')
    status = 0
    with tempfile.TemporaryDirectory(prefix='air2lean-bounds-') as directory:
        for old in wanted:
            binary = Path(directory) / 'bounds'
            build(this, str(Path(zig).resolve()), binary, target, old['libc'], old['mode'])
            done = subprocess.run([binary], check=True, text=True, stderr=subprocess.PIPE)
            new = {'results': {}, 'builds': []}
            entry = this.record(done.stderr.splitlines(), {k: old[k] for k in KEYS}, new)
            if entry != old or any(records['results'][o][d] != new['results'][o][d] for o, d in old['results'].items()):
                print(f'bounds: differs from {this.RECORDS.name}', file=sys.stderr)
                status = 1
    return status


def main(this):
    """The commands for a program `this`: a module with `SOURCES`, `RECORDS`, `data`, `record` and `table`."""
    parser = argparse.ArgumentParser(description=this.__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    commands = parser.add_subparsers(dest='command', required=True)
    for command in ('build', 'record'):
        sub = commands.add_parser(command)
        if command == 'build':
            sub.add_argument('zig')
            sub.add_argument('out', type=Path)
            sub.add_argument('flags', nargs='*')
            sub.add_argument('--family', action='append', choices=getattr(this, 'FAMILIES', ()), help='default: all')
        else:
            sub.add_argument('rows', type=Path)
            sub.add_argument('--zig', required=True)
        sub.add_argument('--target', required=True)
        sub.add_argument('--libc', required=True, choices=['none', 'musl', 'gnu', 'system'])
        sub.add_argument('--mode', required=True, choices=['Debug', 'ReleaseSafe'])
    commands.add_parser('run').add_argument('zig')
    commands.add_parser('table')
    args = parser.parse_args()
    if args.command == 'table':
        print(this.table(load(this.RECORDS)))
        return 0
    if args.command == 'run':
        return run(this, args.zig)
    if args.command == 'build':
        build(this, args.zig, args.out.resolve(), args.target, args.libc, args.mode, args.flags, args.family)
        return 0
    key = {k: getattr(args, k) for k in KEYS}
    records = load(this.RECORDS)
    entry = this.record(args.rows.read_text().splitlines(), key, records)
    records['builds'] = [r for r in records['builds'] if any(r[k] != key[k] for k in KEYS)] + [entry]
    save(records, this.RECORDS)
    return 0


if __name__ == '__main__':
    sys.exit(main(sys.modules[__name__]))
