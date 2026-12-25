#!/usr/bin/env python3
"""Rewrite provenance.json after a re-export: source, compiler and per-file AIR hashes.

usage: provenance.py <patched zig (zig-unlocked)> <stock zig 0.16.0>
       provenance.py --prepare-fixed <lib directory> <new directory>
"""
import hashlib
import json
import pathlib
import subprocess
import sys

here = pathlib.Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(pathlib.Path(path).read_bytes()).hexdigest()


def fixed_client(source):
    """Only direct calls to the standard arena constructor may be substituted."""
    constructor = 'std.heap.ArenaAllocator.init('
    if not source.count(constructor) or source.count('ArenaAllocator') != source.count(constructor):
        raise ValueError('expected only direct std.heap.ArenaAllocator.init calls in arena.zig')
    return source.replace(constructor, '@import("heap_ArenaAllocator.zig").init(')


def prepare_fixed(lib, out):
    # Keep the reviewed standard library intact. The patch is an ordinary client module.
    original = lib / 'std/heap/ArenaAllocator.zig'
    if sha(original) != '539e20f7faa7d7267305b7a51c829bd86d914a2175d92415399dc27b18883a3a':
        raise ValueError('expected Zig 0.16.0 std/heap/ArenaAllocator.zig')
    client = fixed_client((here / 'arena.zig').read_text())
    out.mkdir()
    arena = out / 'heap_ArenaAllocator.zig'
    arena.write_bytes(original.read_bytes())
    with (here / 'upstream/arena-fix.patch').open('rb') as patch:
        subprocess.run(['patch', '-s', '-F', '0', arena.name], cwd=out, stdin=patch, check=True)
    # The session client (`session.zig`) uses the patched arena alone, so only this program has it.
    (out / 'arena.zig').write_text(client + '\ncomptime {\n    _ = @import("session.zig");\n}\n')
    for name in ('native.zig', 'native_edge.zig', 'session.zig', 'native_session.zig'):
        (out / name).write_bytes((here / name).read_bytes())


def record_export(patched, stock):
    return {
        'source_sha256': {n: sha(here / n) for n in ('arena.zig', 'native.zig', 'native_edge.zig',
                                                      'session.zig', 'native_session.zig',
                                                      'provenance.py', 'upstream/oob_gep.zig',
                                                      'upstream/arena-fix.patch')},
        'air': {
            'zig_version': '0.16.0', 'schema': 12,
            'targets': {'linux': 'x86_64-linux', 'macos': 'aarch64-macos'},
            'cpu': 'baseline', 'optimization': 'ReleaseSafe', 'error_tracing': False,
            'command': 'ZIG_AIR_JSON_DIR=<dir> ZIG_AIR_JSON_FILTER=arena.,heap.,mem.,math.,debug.assert '
                       'zig build-obj -fno-emit-bin -OReleaseSafe '
                       '-fno-error-tracing -target <triple> -mcpu=baseline arena.zig',
            'selection': 'call/function-value closure of the arena.* and session.* functions, stopping '
                         'at debug.FullPanic and posix.mmap/munmap/mremap (the trusted OS boundary)',
            'patched': 'arena-fixed-linux: run provenance.py --prepare-fixed <lib> <dir>, then run '
                       'the same command there with ,heap_ArenaAllocator.,session. appended to the filter',
        },
        'patched_compiler': 'Zig 0.16.0 with the repository zig-patch AIR exporter (schema 12)',
        'patched_compiler_sha256': sha(patched),
        'stock_compiler_sha256': sha(stock),
        # Zig 0.16.0's AIR; 0.17.1's is exports.json's (scripts/fixture-exports.py, exports.lock.json).
        'air_sha256': {str(p.relative_to(here / 'air')): sha(p)
                       for p in sorted((here / 'air' / '0.16.0').rglob('*.json'))},
    }


if __name__ == '__main__':
    if len(sys.argv) == 4 and sys.argv[1] == '--prepare-fixed':
        prepare_fixed(*map(pathlib.Path, sys.argv[2:]))
    elif len(sys.argv) == 3:
        record = record_export(*sys.argv[1:])
        (here / 'provenance.json').write_text(json.dumps(record, indent=2) + '\n')
    else:
        sys.exit(__doc__)
