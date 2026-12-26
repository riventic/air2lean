#!/usr/bin/env python3
"""F03 native observation: run probe.zig's strict/fast case pairs and print the results as JSON.

  observe.py ZIG [--mcpu CPU] [--optimize MODE ...] [--operands FILE]
  observe.py --generate N > operands.json

Builds probe.zig as a shared library with ZIG for the host (the script must run on the target:
x86_64-linux in a `--platform linux/amd64` container, aarch64-macos on the host) and runs each case
in a forked child. A result is the 64-bit result word in hex, or `trap` for a child that died on a
signal (a safety panic). Output: {"zig": ..., "target": ..., "mcpu": ...,
"results": {mode: {case: word|"trap"}}, "regions": {mode: {region: [words|"trap"]}},
"alone": {mode: {function: word}}}, one entry per --optimize mode. `alone` has the functions of remainder.zig,
an object of its own, at ALONE. `regions` has one result for each operand vector of the region in FILE (default
operands.json), which --generate writes; Membership.lean checks them against the model. docs/research/F03.md tabulates the committed records.
"""
import argparse
import ctypes
import json
import os
import platform
import random
import re
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

PROBE = Path(__file__).with_name('probe.zig')
OPERANDS = Path(__file__).with_name('operands.json')
REMAINDER = Path(__file__).with_name('remainder.zig')
ALONE = 51.0

# The stored fraction bits and the exponent bias of each format.
FORMATS = {'f16': (10, 15), 'f32': (23, 127), 'f64': (52, 1023), 'f80': (63, 16383)}
# The operands that each shape of probe.zig reads.
SHAPES = {
    'madd': 3, 'horner': 4, 'factor': 3, 'cancel': 2, 'neg_sub_mul': 3, 'add_consts': 1, 'mul_consts': 1,
    'dot': 16, 'div': 2, 'div_const': 1, 'div_chain': 3, 'div_mul': 3, 'div_sum': 3, 'div_div': 3,
    'div_vec': 16, 'div_trunc': 2, 'div_floor': 2, 'div_exact': 2, 'rem': 2, 'mod': 2, 'rem_two': 1,
    'mod_two': 1, 'reduce_add': 8,
    'reduce_mul': 8, 'reduce_min': 8, 'reduce_max': 8, 'to_int': 3, 'div_to_int': 2, 'less': 4,
    'strict_add': 1, 'strict_mul': 1, 'strict_div': 3, 'strict_sqrt': 1,
    'select_min': 2, 'select_max': 2, 'select_ne': 2, 'select_pos': 1, 'select_zero': 1,
}

# Operands with a purpose. They refute a statement about the flags: a result outside the envelope of the strict
# quotient (E4; one of the first 1000 does), and a remainder by 8 that is 8 (E7; the dividend is 51 / 3 - 1).
# The dividend 3 / 3 - 1 is a zero, which the compare of `@mod` ties with.
WITNESS = {'strict_div.f64': ['400658c3bf6fadf2 c002313c7baab09d bfdd3dbce1dc16f2'],
           'rem_two.f64': ['4049800000000000', '4008000000000000'],
           'mod_two.f64': ['4049800000000000', '4008000000000000']}


def encode(fmt: str, negative: bool, exponent: int, fraction: int) -> int:
    """The word of the normal float +-(1 + fraction / 2^bits) * 2^exponent."""
    bits, bias = FORMATS[fmt]
    word = (exponent + bias) << bits | fraction
    if fmt == 'f80':  # the integer bit is stored
        word = (exponent + bias) << 64 | 1 << 63 | fraction
        return word | negative << 79
    return word | negative << (bits + bits_of_exponent(bias))


def bits_of_exponent(bias: int) -> int:
    return (2 * bias + 1).bit_length()


def integer(fmt: str, negative: bool, value: int) -> int:
    exponent = value.bit_length() - 1
    return encode(fmt, negative, exponent, (value - (1 << exponent)) << (FORMATS[fmt][0] - exponent))


def vector(rng: random.Random, shape: str, fmt: str, index: int) -> list[int]:
    """Operands of one call: small integers, floats of similar size, or floats of a wide range. The
    model is `.illegal` for some of them; Membership.lean skips those."""
    bits, bias = FORMATS[fmt]
    if shape == 'div_exact':
        divisor = rng.randrange(1, 32)
        return [integer(fmt, rng.random() < 0.5, divisor * rng.randrange(1, 32)), integer(fmt, False, divisor)]
    if shape.startswith('select_') and index % 2 == 0:  # zeros of each sign (E6)
        sign = {'f16': 15, 'f32': 31, 'f64': 63, 'f80': 79}[fmt]
        return [(index >> i + 1 & 1) << sign for i in range(SHAPES[shape])]
    integers = index % 4 == 0
    narrow = integers or index % 4 != 3 or shape in (
        'to_int', 'div_to_int', 'rem', 'mod', 'rem_two', 'mod_two')
    span = 2 if narrow else max(3, bias // 8)
    word = []
    for i in range(SHAPES[shape]):
        negative = rng.random() < 0.5 and shape != 'strict_sqrt' and not (shape in ('rem', 'mod') and i == 1)
        word.append(integer(fmt, negative, rng.randrange(1, 100)) if integers else
                    encode(fmt, negative, rng.randrange(-span, span + 1), rng.getrandbits(bits)))
    return word


def generate(count: int) -> dict[str, list[str]]:
    operands = {f'{shape}.{fmt}': [' '.join(f'{w:x}' for w in vector(rng, shape, fmt, i)) for i in range(count)]
                for shape in SHAPES for fmt in FORMATS for rng in [random.Random(f'{shape}.{fmt}')]}
    for name, witnesses in WITNESS.items():
        operands[name] += witnesses
    return operands


def show(data: dict) -> None:
    """Print DATA as JSON with one line for each list."""
    print(re.sub(r'\[[^\[\]]*\]', lambda m: ' '.join(m[0].split()), json.dumps(data, indent=1, sort_keys=True)))


def host_target() -> str:
    arch = {'x86_64': 'x86_64', 'AMD64': 'x86_64', 'arm64': 'aarch64', 'aarch64': 'aarch64'}[platform.machine()]
    return f'{arch}-{ {"Darwin": "macos", "Linux": "linux"}[platform.system()]}'


def build(zig: str, optimize: str, mcpu: str, out: Path, source: Path = PROBE) -> Path:
    darwin = platform.system() == 'Darwin'
    binary = out / (source.stem + ('.dylib' if darwin else '.so'))
    # Old versions cannot read the SDK of a new macOS, so the system linker links there.
    target, command = (out / f'{source.stem}.o', ['build-obj', '-fcompiler-rt', '-lc']) if darwin else \
        (binary, ['build-lib', '-dynamic'])
    command = [zig, *command, f'-O{optimize}', '--cache-dir', str(out / 'cache'),
               '--global-cache-dir', str(out / 'gcache'), f'-femit-bin={target}', f'-mcpu={mcpu}', str(source)]
    subprocess.run(command, check=True, cwd=out)
    if darwin:
        subprocess.run(['cc', '-dynamiclib', '-o', str(binary), str(target)], check=True)
    return binary


Word = ctypes.c_uint64 * 2  # u128, little endian
UNSET = 0xffffffffffffffff


def run_case(lib: ctypes.CDLL, index: int) -> str:
    """One case in a forked child; the panic report is not part of the observation."""
    read, write = os.pipe()
    pid = os.fork()
    if pid == 0:
        os.close(read)
        os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
        with os.fdopen(write, 'w') as pipe:
            pipe.write(f'{lib.fm_run(index):016x}\n')
        os._exit(0)
    os.close(write)
    with os.fdopen(read) as pipe:
        text = pipe.read().strip()
    _, status = os.waitpid(pid, 0)
    if os.WIFSIGNALED(status) or (os.WIFEXITED(status) and os.WEXITSTATUS(status) != 0 and not text):
        return 'trap'
    return text


def run_region(lib: ctypes.CDLL, index: int, vectors: list[str]) -> list[str]:
    """The result of the region on each vector. A child runs vectors until one traps."""
    size = lib.fm_region_words()
    results: list[str] = []
    while len(results) < len(vectors):
        read, write = os.pipe()
        pid = os.fork()
        if pid == 0:
            os.close(read)
            os.dup2(os.open(os.devnull, os.O_WRONLY), 2)
            with os.fdopen(write, 'w', buffering=1) as pipe:
                for text in vectors[len(results):]:
                    words = [int(w, 16) for w in text.split()]
                    operands, out = (Word * size)(), (Word * size)()
                    for i, w in enumerate(words):
                        operands[i][:] = w & 0xffffffffffffffff, w >> 64
                    for word in out:
                        word[:] = UNSET, UNSET
                    lib.fm_region_run(index, operands, out)
                    pipe.write(' '.join(f'{hi << 64 | lo:x}' for lo, hi in out if hi != UNSET) + '\n')
            os._exit(0)
        os.close(write)
        with os.fdopen(read) as pipe:
            lines = pipe.read().split('\n')
        _, status = os.waitpid(pid, 0)
        results += lines[:-1]
        if status != 0:
            results.append('trap')
    return results


def run_alone(lib: ctypes.CDLL) -> dict[str, str]:
    """The results of remainder.zig as 64-bit words."""
    results = {}
    for name in ('fm_rem_alone', 'fm_mod_alone'):
        call = getattr(lib, name)
        call.restype, call.argtypes = ctypes.c_double, [ctypes.c_double, ctypes.c_void_p]
        results[name] = struct.pack('>d', call(ALONE, ctypes.byref(ctypes.c_double()))).hex()
    return results


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument('zig', nargs='?')
    parser.add_argument('--generate', type=int, metavar='N')
    parser.add_argument('--operands', type=Path, default=OPERANDS)
    # Always passed on: without it Zig builds for the CPU of the host.
    parser.add_argument('--mcpu', default='baseline')
    parser.add_argument('--optimize', nargs='+', default=['Debug', 'ReleaseSafe', 'ReleaseFast'])
    args = parser.parse_args()
    if args.generate:
        show(generate(args.generate))
        return
    if not args.zig:
        parser.error('ZIG is required')
    operands = json.loads(args.operands.read_text())
    version = subprocess.run([args.zig, 'version'], capture_output=True, text=True, check=True).stdout.strip()
    results, regions, alone = {}, {}, {}
    for optimize in args.optimize:
        with tempfile.TemporaryDirectory() as tmp:
            lib = ctypes.CDLL(str(build(args.zig, optimize, args.mcpu, Path(tmp))))
            alone[optimize] = run_alone(ctypes.CDLL(str(build(args.zig, optimize, args.mcpu, Path(tmp), REMAINDER))))
            lib.fm_count.restype = ctypes.c_size_t
            lib.fm_name.restype = ctypes.c_char_p
            lib.fm_name.argtypes = [ctypes.c_size_t]
            lib.fm_run.restype = ctypes.c_uint64
            lib.fm_run.argtypes = [ctypes.c_size_t]
            lib.fm_region_words.restype = ctypes.c_size_t
            lib.fm_region_count.restype = ctypes.c_size_t
            lib.fm_region_name.restype = ctypes.c_char_p
            lib.fm_region_name.argtypes = [ctypes.c_size_t]
            lib.fm_region_run.argtypes = [ctypes.c_size_t, ctypes.c_void_p, ctypes.c_void_p]
            lib.fm_region_run.restype = None
            names = [lib.fm_region_name(i).decode() for i in range(lib.fm_region_count())]
            regions[optimize] = {name: run_region(lib, i, operands[name]) for i, name in enumerate(names)}
            results[optimize] = {lib.fm_name(i).decode(): run_case(lib, i) for i in range(lib.fm_count())}
    show({'zig': version, 'target': host_target(), 'mcpu': args.mcpu,
          'results': results, 'regions': regions, 'alone': alone})


if __name__ == '__main__':
    main()
