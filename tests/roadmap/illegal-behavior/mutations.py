#!/usr/bin/env python3
"""Emitter-output mutants of the illegal-behaviour fixture (docs/illegal-behavior.md).

Each mutant rewrites the retained translation (`Gen.lean`) back to an emission that drops an op's
own illegal-behaviour check, as the translator did before. `check.sh` compiles each one and runs
`Cases.lean`, which must fail.

  python3 tests/roadmap/illegal-behavior/mutations.py GEN_LEAN OUT_DIR [NAME...]   # OUT_DIR/<name>/Gen.lean

Without NAMEs, every mutant of `Gen.lean`; with NAMEs, those mutants of another translation
(`check.sh`'s parent, `@memcpy` and `@memmove` translations). A mutant is one rewrite or a list
of them, applied in order.
"""
import re
import sys
from pathlib import Path

sys.dont_write_bytecode = True

# A patched Sema's unchecked-IB check (`if (!ok) unreachable`, docs/air-json.md `unchecked_ib`)
# branches to its block exit; the mutant lets the failing side exit too.
UNCHECKED_IB = (r'(if i\d+ then \(do\n\s+pure (\.br\d+)\)\n\s+else \(do\n\s+)throw \(\.site \w+ \d+ \.illegal\)\)',
                r'\1pure \2)')


def in_def(name):
    """UNCHECKED_IB in the generated function NAME only (up to the next `def`)."""
    return (rf'(def {name}\b(?:(?!\ndef )[\s\S])*?)' + UNCHECKED_IB[0], r'\1\2pure \3)')


# name -> (pattern, replacement): every one must match at least once.
MUTANTS = {
    'divexact-safe-truncates': (r'Zig\.Float\.divExactTrunc (\w+) (\w+) \(Zig\.Float\.div \1 \2\)',
                                r'pure (Zig.Float.divTrunc \1 \2)'),
    'divexact-unsafe-divides': (r'Zig\.Float\.divExactChk (\w+) (\w+) \(Zig\.Float\.div \1 \2\)',
                                r'pure (Zig.Float.div \1 \2)'),
    'memcpy-as-memmove': (r'Zig\.memcpy (\d+ \d+ \d+ \S+ \S+ \S+) \S+\)', r'Zig.memmove \1)'),
    'item-read-unchecked': (r'Zig\.check(?:Sentinel)?Index (?:\([^)]*\)|[\w.]+) [\w.]+ >>= fun _ => ', ''),
    'item-pointer-unchecked': (r'Zig\.callM \(Zig\.check(?:Sentinel)?Index (?:\([^)]*\)|[\w.]+) [\w.]+\) >>= fun _ => ', ''),
    'shift-count-unchecked': (r'Zig\.shlChk (\w+) (\w+)', r'pure (Zig.shl \1 \2)'),
    'shrexact-unchecked': (r'Zig\.shrExact (\w+) (\w+) (\w+)', r'pure (Zig.shr \1 \2 \3)'),
    'slice-end-unchecked': (r'Zig\.checkSliceEnd \S+ \S+ \S+ \d+ >>= fun _ => ', ''),
    'sentinel-unchecked': (r'Zig\.checkSentinelByte \S+ \S+ \(\d+ : BitVec 8\) >>= fun _ => ', ''),
    # The patched Sema's `for` length check.
    'for-length-unchecked': UNCHECKED_IB,
    # A cast to a pointer to a function without the check of the target's function alignment
    # (`fnAlign?`), as the translator emitted it before: `check.sh` names it for the translations of
    # fnalign.zig, where 16 is the exported alignment of another cast.
    'fn-align-unchecked': (r'\bZig\.check(Align|Addr) [248] ', r'Zig.check\1 1 '),
    'parent-unchecked': (r'Zig\.checkParent \d+ \d+ q >>= fun _ => ', ''),
    # The patched Sema's copy length check (`copy_len`), the model before it: only for the
    # translations of copylen.zig and movelen.zig, `check.sh` names it.
    'copy-length-unchecked': UNCHECKED_IB,
    # `@memmove` with no count check at all: the emitter's `Zig.checkCopyLen` (two runtime lengths)
    # is defense in depth behind the `copy_len` check, so the mutant drops both. Only for the
    # translations of movelen.zig (ib.zig has no `@memmove`): `check.sh` names it.
    'memmove-length-unchecked': [(r'Zig\.checkCopyLen \S+ \S+ >>= fun _ => ', ''), UNCHECKED_IB],
    # The patched Sema's checks of a slicing with a comptime-known length, each in the function of
    # slicelen.zig that has only that one: `check.sh` names them.
    'slice-end-fact-unchecked': in_def('readPrefix'),
    'slice-sentinel-fact-unchecked': in_def('readSentinel'),
    'slice-nonnull-fact-unchecked': in_def('cPrefixPtr'),
}
# The mutants of other translations than Gen.lean (ib.zig).
OTHER = ('fn-align-unchecked', 'memmove-length-unchecked', 'copy-length-unchecked', 'slice-end-fact-unchecked',
         'slice-sentinel-fact-unchecked', 'slice-nonnull-fact-unchecked')
GEN = [name for name in MUTANTS if name not in OTHER]


def main():
    gen, out = Path(sys.argv[1]), Path(sys.argv[2])
    names = sys.argv[3:] or GEN
    text = gen.read_text()
    for name in names:
        mutated = text
        if name == 'slice-nonnull-fact-unchecked':
            # The C-to-single-pointer cast checks null independently. Run the
            # control without that guard before dropping the slice fact itself.
            mutated, count = re.subn(
                r'(def cPrefixPtr\b(?:(?!\ndef )[\s\S])*?)Zig\.callM \(Zig\.ptrRequireNonNull (i\d+)\)',
                r'\1pure \2', text)
            if count != 1:
                raise SystemExit(f'expected one C pointer cast in cPrefixPtr in {gen}')
            (out / name).mkdir(parents=True, exist_ok=True)
            (out / name / 'Control.lean').write_text(mutated)
        for pattern, repl in [MUTANTS[name]] if isinstance(MUTANTS[name], tuple) else MUTANTS[name]:
            mutated, n = re.subn(pattern, repl, mutated)
            if n == 0:
                raise SystemExit(f'mutant {name}: pattern {pattern!r} not found in {gen}')
        (out / name).mkdir(parents=True, exist_ok=True)
        (out / name / 'Gen.lean').write_text(mutated)
    return 0


if __name__ == '__main__':
    sys.exit(main())
