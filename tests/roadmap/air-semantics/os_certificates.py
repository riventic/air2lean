#!/usr/bin/env python3
"""Certificates of calls of the OS rows (`Air2Lean/CertOs.lean`, V02).

    python3 -B tests/roadmap/air-semantics/os_certificates.py BINARY [--jobs N]

fixtures/osrows, a function per row of the OS model (osrows/*.zig): at every exported Zig version and target, each
function but those of `EXCLUDED` has a certificate. Lean checks those of `CHECKED`: mappings over memory and in a
concurrent function, `sched_yield`, the `errno` cell, clocks (also in a spawned function), futex and ulock calls and
`os_unfair_lock`, with flags that are constant and computed, on Linux (little and big-endian), macOS and with libc.
Each mutant of a generated module must fail the certificate at the step theorem of its function, and nowhere else.
The runner is test_lean.py's.
"""
import argparse
from pathlib import Path
import re
import sys
import tempfile
import threading

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parent))
import test_lean  # noqa: E402

OSROWS = test_lean.ROOT / 'tests/roadmap/air-semantics/fixtures/osrows'
# The functions without a certificate, and why: a word of the reason.
EXCLUDED = {'oslibc.affinity': r'calls `extern:sched_getaffinity`: the CPU mask'}
CHECKED = ['0.17.1/x86_64-linux', '0.17.1/aarch64-macos', '0.17.1/x86_64-linux-musl', '0.17.1/mips64-linux',
           '0.14.1/x86_64-linux', '0.15.2/aarch64-macos']

# name -> (function, text of the generated module, its replacement), of the export in the dictionary's name.
LINUX = {
    'os-operands-swapped': ('remapWith', 'mremap Zig.Os.Target.linux i6 p1 p2', 'mremap Zig.Os.Target.linux i6 p2 p1'),
    'os-flags-other-constant': ('remap', 'i4 p1 p2 (Zig.Packed.toBits (Zig.Packed.ofBits (1 ',
                                'i4 p1 p2 (Zig.Packed.toBits (Zig.Packed.ofBits (0 '),
    'os-flags-computed-dropped': ('mapWith', '(Zig.Packed.toBits p2) (-(1', '(34 : BitVec 32) (-(1'),
    'os-other-target': ('map', 'let i2 ← Zig.callM (Zig.Os.mmap Zig.Os.Target.linux',
                        'let i2 ← Zig.callM (Zig.Os.mmap Zig.Os.Target.macos'),
    'os-call-dropped': ('unmap', 'let _i2 ← Zig.callM (Zig.Os.munmap Zig.Os.Target.linux i1)', 'let _i2 ← pure i1'),
    'os-result-dropped': ('clock', 'os_linux_clockid_t.MONOTONIC) p0)\n    pure (.ret i1)',
                          'os_linux_clockid_t.MONOTONIC) p0)\n    pure (.ret (0 : BitVec 64))'),
    'os-other-clock': ('tick', 'os_linux_clockid_t.REALTIME) p0)', 'os_linux_clockid_t.BOOTTIME) p0)'),
    'os-clock-operand-dropped': ('clockWith', '(os_linux_clockid_t.toBits p0)', '(0 : BitVec 32)'),
    'os-other-row': ('wakeOp', 'futex_3arg i3 (Zig.Packed.toBits p1) p2', 'futex_4arg i3 (Zig.Packed.toBits p1) p2 none'),
    'os-timeout-dropped': ('waitOp', 'futex_4arg i4 (Zig.Packed.toBits p1) p2 p3',
                           'futex_4arg i4 (Zig.Packed.toBits p1) p2 none'),
    'os-mapping-not-shared': ('yieldThenMap', 'Zig.callSharedC (Zig.Os.mmap', 'Zig.callMC (Zig.Os.mmap'),
}
MACOS = {
    'os-errno-other-cell': ('errno', 'Zig.callM (Zig.Os.Darwin.__error)', 'pure (⟨some 0, 0⟩ : Zig.Ptr)'),
    'os-ulock-other-row': ('wakeWith', '__ulock_wake (Zig.Packed.toBits p0) p1 p2)',
                           '__ulock_wait (Zig.Packed.toBits p0) p1 p2 0)'),
    'os-ulock-operands-swapped': ('wait2', 'p0 p1 p2 (0 : BitVec 64)', 'p0 p2 p1 (0 : BitVec 64)'),
    'os-unfair-lock-as-unlock': ('lock', 'os_unfair_lock_lock p0', 'os_unfair_lock_unlock p0'),
    'os-unfair-try-negated': ('tryLock', 'os_unfair_lock_trylock p0)\n    pure (.ret i1)',
                              'os_unfair_lock_trylock p0)\n    pure (.ret !i1)'),
    'os-yield-dropped': ('yield', 'Zig.callC Zig.Os.Darwin.sched_yield', 'pure (0 : BitVec 32)'),
}
BIG_ENDIAN = {
    # The error numbers of MIPS, and where its kernel half starts.
    'os-errno-other-numbers': ('waitOp', 'p2 p3 (abi := { order := .big, errnos := .mips,',
                               'p2 p3 (abi := { order := .big, errnos := .generic,'),
    'os-futex-other-order': ('wake', '(1 : BitVec 32) (abi := { order := .big,', '(1 : BitVec 32) (abi := { order := .little,'),
    'os-futex-other-half': ('wakeOp', 'p1) p2 (abi := { order := .big, errnos := .mips, kernelHigh := true }',
                            'p1) p2 (abi := { order := .big, errnos := .mips, kernelHigh := false }'),
}
MUTANTS = {'0.17.1/x86_64-linux': LINUX, '0.17.1/aarch64-macos': MACOS, '0.17.1/mips64-linux': BIG_ENDIAN}

test_lean.SELF = 'tests/roadmap/air-semantics/os_certificates.py'


def check(gen, cert, here, export):
    test_lean.check_module(gen, cert, here)
    print(f'OS rows {export}: the certificates check')
    if export in MUTANTS:
        test_lean.reject_together(MUTANTS[export], gen, cert, here)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument('binary', type=Path)
    parser.add_argument('--jobs', type=int, default=1, help='Lean processes at once')
    args = parser.parse_args()
    test_lean.LEAN_SLOTS = threading.Semaphore(args.jobs)
    with tempfile.TemporaryDirectory() as tmp:
        checks = []
        for air in sorted(p for p in OSROWS.glob('*/*') if p.is_dir()):
            export = f'{air.parent.name}/{air.name}'
            here = Path(tmp) / export
            here.mkdir(parents=True)
            names = {p.stem for p in air.glob('*.json')}
            prefix = f'{min(names).split(".")[0]}.'
            gen, cert, certified = test_lean.certify(args.binary, air, here, 'OsRows', prefix)
            assert set(certified) == names - set(EXCLUDED), (export, certified)
            for name in names & set(EXCLUDED):
                assert re.search(rf'^\* `{re.escape(name)}`: .*{EXCLUDED[name]}', cert.read_text(), re.M), (export, name)
            print(f'OS rows {export}: {len(certified)} functions have a certificate')
            if export in CHECKED:
                checks.append((check, gen, cert, here, export))
        assert len(checks) == len(CHECKED), 'an export of CHECKED is gone'
        test_lean.together(checks)
    print('certificates of calls of OS rows: passed')


if __name__ == '__main__':
    main()
