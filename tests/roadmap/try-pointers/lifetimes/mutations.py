#!/usr/bin/env python3
"""L04 mutants of the retained 0.17.1 payload-shape translation (`TryLifetimes/V0_17_1/PayloadsGen.lean`).

`generate OUT` copies the Lake library TryLifetimes to `OUT/<name>/TryLifetimes` with one mutation
applied and prints `<name> <module>`: the module whose kernel-checked native values must fail on
it (`TryLifetimes.V0_17_1.Payloads`). Each mutant is well-typed Lean that changes one access of a
payload at another element type (`payloadBytes32`: `*u32` as `*[4]u8`):

* `payload-byte-index-moved`: the element written is byte 2, not byte 1 (`payloadBytes32_native`
  fails: the union holds `0x01aa0304`, not `0x0102aa04`);
* `payload-write-into-error-code`: the element written is byte 4, the first byte of the error
  code after the payload, so the write changes the tag, not the payload (`payloadBytes32_native`
  fails: the union no longer reads as `.ok 0x0102aa04`).

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE
--expect DECL`: the translation builds and the module fails in that theorem. Only then it reports
the kill (`kill NAME`). `--self-test` checks every anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402

LIBRARY = "TryLifetimes"
GEN = "TryLifetimes/V0_17_1/PayloadsGen.lean"
MODULE = "TryLifetimes.V0_17_1.Payloads"

# name -> (old, new, the theorem of MODULE that must fail). Each `old` occurs exactly once in GEN.
MUTANTS = {
    "payload-byte-index-moved": ("(·.elem 1 (1 : BitVec 64))", "(·.elem 1 (2 : BitVec 64))",
                                 "payloadBytes32_native"),
    "payload-write-into-error-code": ("(·.elem 1 (1 : BitVec 64))", "(·.elem 1 (4 : BitVec 64))",
                                      "payloadBytes32_native"),
}


def mutate(source, name):
    old, new, _ = MUTANTS[name]
    if source.count(old) != 1:
        raise SystemExit(f"{name}: mutation anchor not found exactly once: {old!r}")
    return source.replace(old, new)


def generate(out):
    for name, (_, _, theorem) in MUTANTS.items():
        target = Path(out) / name
        shutil.copytree(HERE / LIBRARY, target / LIBRARY)
        (target / GEN).write_text(mutate((HERE / GEN).read_text(encoding="utf-8"), name),
                                  encoding="utf-8")
        print(name, MODULE, theorem)


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/try-pointers/lifetimes/mutations.py", name,
             "tests/roadmap/try-pointers/lifetimes/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            assert mutate(source, name) != source, name
        print(f"try-pointers lifetimes mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
