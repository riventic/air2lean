#!/usr/bin/env python3
"""Mutants of the retained 0.17.1 translation of `union_field_write.zig`.

`generate OUT` copies the Lake library UnionFieldWrite to `OUT/<name>/UnionFieldWrite` with one
mutation applied to `UnionFieldWrite/V0_17_1/Gen.lean` and prints `<name> <module>`: the module
whose theorems must fail on it (`UnionFieldWrite.V0_17_1.Model`). Each mutant is well-typed Lean:

* `decode-then-default`: `externByte`'s write of `u.w.lo` decodes the whole field `w`, takes
  `default` where its bytes are no `W` (the `bool` byte `2`), and stores it back with `lo`
  replaced: the finding's mechanism (`externByte_keeps` fails);
* `store-wrong-width`: the same write as a whole `u64` store, over the bytes after `lo`
  (`externByte_keeps` fails);
* `packed-wrong-offset`: `packedBits`'s bit-pointer store of `s.c` at bit 0, not bit 8
  (`packedBits_keeps` fails).

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`:
the translation builds and the module fails on it. Only then it reports the kill (`kill NAME`).
`--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402
LIBRARY = "UnionFieldWrite"
GEN = "UnionFieldWrite/V0_17_1/Gen.lean"
MODEL = "UnionFieldWrite.V0_17_1.Model"
EXTERN_TAIL = ("    let i8 ← pure i2\n    let i9 ← Zig.load (BitVec 64) 8 i8\n"
               "    pure (.ret i9)) : Zig.MM externByteLocals")
EXTERN_STORE = "    let _i7 ← Zig.store (α := BitVec 32) 8 i6 p1\n" + EXTERN_TAIL

# name -> (old, new): each `old` occurs exactly once in the retained translation GEN.
MUTANTS = {
    "decode-then-default": (
        EXTERN_STORE,
        "    let w ← tryCatchThe Zig.Error (Zig.load (W) 8 i6) (fun _ => pure default)\n"
        "    Zig.store (α := W) 8 i6 { w with lo := p1 }\n" + EXTERN_TAIL),
    "store-wrong-width": (
        EXTERN_STORE, "    Zig.store (α := BitVec 64) 8 i6 (p1.setWidth 64)\n" + EXTERN_TAIL),
    "packed-wrong-offset": (
        "Zig.storeBits (α := BitVec 8) 2 2 8 i6 p1", "Zig.storeBits (α := BitVec 8) 2 2 0 i6 p1"),
}


def mutate(source, name):
    old, new = MUTANTS[name]
    if source.count(old) != 1:
        raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
    return source.replace(old, new)


def generate(out):
    for name in MUTANTS:
        target = Path(out) / name
        shutil.copytree(HERE / LIBRARY, target / LIBRARY)
        (target / GEN).write_text(mutate((HERE / GEN).read_text(encoding="utf-8"), name),
                                  encoding="utf-8")
        print(name, MODEL)


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/union-field-write/mutations.py", name,
             "tests/roadmap/union-field-write/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            assert mutate(source, name) != source, name
        print(f"union-field-write mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
