#!/usr/bin/env python3
"""Mutants of the start bytes of a global (`FCtx.globalBytes`, Air2Lean/Emit.lean).

`mutants.py WORK` takes a translation that check.sh left in WORK (`<stem>-<version>-<target>`),
changes the initial bytes of one global, runs the rows of the mutated translation (Rows.lean) and
requires the changed row that expected-*.txt rejects. Run from the repository root by check.sh.

- `undef-part-as-zero`: an `undefined` field gets the filler 0, a value that Zig does not promise.
- `undef-part-misplaced`: the undefined bytes lie one byte after the field.
- `undef-bits-host-order`: the undefined bits of a packed constant are counted in little-endian
  byte order on a big-endian target, so they cover a defined field.
- `error-code-as-number`: the code of an error is a number that the program can read, although the
  compiler numbers the errors per compilation.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import build_gen, edit, run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

PAIR = "({ a := (1 : BitVec 32), b := (0#8) } : Pair) : Pair)) 4 (Array.replicate 1 .undef)"
BITS = ("bs 0 (Zig.ByteOrder.arrange .big (Zig.writeField (Zig.ByteOrder.arrange .big "
        "(bs.extract 0 2)) 3 (none : Option (BitVec 8))))), 2, .global)")
PLAIN = 'Zig.Enc.encode ((.error "High" : Except Zig.ErrName (BitVec 32)) : Except Zig.ErrName (BitVec 32))'
# name: (translation, (old, new), the row of the mutant)
MUTANTS = {
    "undef-part-as-zero": ("parts-0.17.1-x86_64-linux", (PAIR, PAIR.replace(".undef", "(.int 0)")),
                           "uPairB 0"),
    "undef-part-misplaced": ("parts-0.17.1-x86_64-linux", (PAIR, PAIR.replace(")) 4 (", ")) 5 (")),
                             "uPairB 0"),
    "undef-bits-host-order": ("parts-0.14.1-s390x-linux", (BITS, BITS.replace(".big", ".little")),
                              "bitsA error Zig.Error.unspecified"),
    "error-code-as-number": ("escape-0.17.1-x86_64-linux",
                             (PLAIN, "(Array.replicate 4 .undef ++ #[.int 1, .int 0, .undef, .undef])"),
                             "uPlainCode 1"),
}


def main():
    work = Path(sys.argv[1])
    for name, (base, change, row) in MUTANTS.items():
        source, target = work / base, work / f"mutant-{name}"
        assert row not in (source / "rows.txt").read_text().splitlines(), name
        target.mkdir()
        text = (source / "Global/Gen.lean").read_text(encoding="utf-8")
        build_gen(name, target, "Global/Gen.lean", edit(text, [change], name), work)
        shutil.copy(source / "Run.lean", target)
        code, rows = run(["--run", target / "Run.lean"], target, work)
        if code != 0 or row not in rows.splitlines():
            sys.stderr.write(rows[-4000:])
            raise SystemExit(f"{name}: SURVIVED (no row {row!r})")
        killed("tests/roadmap/global-init/mutants.py", name, "tests/roadmap/global-init/check.sh")
        print(f"{name}: killed ({row})")


if __name__ == "__main__":
    main()
