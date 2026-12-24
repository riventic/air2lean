#!/usr/bin/env python3
"""L04 mutants of the retained 0.17.1 translations (`TryLifetimes/V0_17_1/`).

`generate OUT` writes for each mutant `OUT/<name>/TryLifetimes/V0_17_1/` with one translation
mutated and the module over it unchanged, and prints `<name> <module>`: the module that must fail.
Each mutant is well-typed Lean.

`Payloads` (over `PayloadsGen`), in its kernel-checked native values:
* `payload-byte-index-moved`: `payloadBytes32` writes byte 2, not byte 1 (the union holds
  `0x01aa0304`, not `0x0102aa04`);
* `payload-write-into-error-code`: it writes byte 4, the first byte of the error code after the
  payload of a `Failure!u32` (`errUnionOffsets 4 4 = (4, 0)`; `Ptr.elem` does no bounds check), so
  the write changes the tag, not the payload;
* `union-code-not-cleared`: `unionClearCode` stores 1, not 0, in the first code byte (a code that
  is no error the model knows).

`HeapUnion` (over `HeapGen`):
* `heap-union-cleanup-dropped`: the `errdefer` of `freeOnError` does not free the union, so its
  grant does not go back to the allocator (`freeOnError_spec`).

`Lifetimes` (over `Gen`):
* `concurrent-writes-one-union`: the second thread of `concurrentWrites` gets the first union, a
  data race (`concurrentWrites_every`).

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`: the
translation builds and only that module fails. Only then it reports the kill (`kill NAME`).
`--self-test` checks the anchors.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

DIR = "TryLifetimes/V0_17_1"
# The projection of `bytes[1]` in `payloadBytes32`; two mutants replace the index.
BYTE = "Zig.ptrProject i7 (·.elem 1 ({} : BitVec 64))"
# Mutant: (translation, module over it, old text, new text).
MUTANTS = {
    "payload-byte-index-moved": ("PayloadsGen", "Payloads", BYTE.format(1), BYTE.format(2)),
    "payload-write-into-error-code": ("PayloadsGen", "Payloads", BYTE.format(1), BYTE.format(4)),
    "union-code-not-cleared": (
        "PayloadsGen", "Payloads",
        "let _i4 ← Zig.store (α := BitVec 8) 1 i3 (0 : BitVec 8)",
        "let _i4 ← Zig.store (α := BitVec 8) 1 i3 (1 : BitVec 8)"),
    "heap-union-cleanup-dropped": (
        "HeapGen", "HeapUnion",
        "          let _i18 ← Zig.callC (mem_Allocator_destroy__anon_0eb755c770d7 p0 v4)\n", ""),
    "concurrent-writes-one-union": (
        "Gen", "Lifetimes", "let i13 ← pure (i4, p1)", "let i13 ← pure (i2, p1)"),
}


def mutate(name):
    gen, _, old, new = MUTANTS[name]
    return edit((HERE / DIR / f"{gen}.lean").read_text(encoding="utf-8"), [(old, new)], name)


def generate(out):
    for name, (gen, module, _, _) in MUTANTS.items():
        # The module imports only its translation (and ZigLean): the mutant tree holds just these.
        target = Path(out) / name / DIR
        target.mkdir(parents=True)
        shutil.copy(HERE / DIR / f"{module}.lean", target)
        (target / f"{gen}.lean").write_text(mutate(name), encoding="utf-8")
        print(name, f"{DIR}/{module}".replace("/", "."))


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/try-pointers/lifetimes/mutations.py", name,
             "tests/roadmap/try-pointers/lifetimes/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name in MUTANTS:
            mutate(name)
        print(f"try-pointers lifetimes mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
