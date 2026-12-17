#!/usr/bin/env python3
"""L04 mutants of the retained 0.17.1 payload-shape translation (`TryLifetimes/V0_17_1/PayloadsGen.lean`).

`generate OUT` writes `OUT/<name>/TryLifetimes/V0_17_1/{Payloads,PayloadsGen}.lean` (the module
and the one translation it imports) with one mutation applied to the translation and prints `<name> <module>`: the module whose kernel-checked native values must fail on
it (`TryLifetimes.V0_17_1.Payloads`, in `payloadBytes32_native`). Each mutant is well-typed Lean
that moves the element `payloadBytes32` writes (`*u32` as `*[4]u8`, `bytes[1] = value`):

* `payload-byte-index-moved`: byte 2, not byte 1 (the union holds `0x01aa0304`, not `0x0102aa04`);
* `payload-write-into-error-code`: byte 4, the first byte of the error code after the payload of
  a `Failure!u32` (`errUnionOffsets 4 4 = (4, 0)`; `Ptr.elem` does no bounds check), so the write
  changes the tag, not the payload (the union no longer reads as `.ok 0x0102aa04`).

check.sh builds each copy with `scripts/fixtures.py mutant NAME --src OUT/NAME --fails MODULE`: the
translation builds and only that module fails. Only then it reports the kill (`kill NAME`).
`--self-test` checks the anchor.
"""
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[3] / "scripts"))
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

GEN = "TryLifetimes/V0_17_1/PayloadsGen.lean"
PAYLOADS = "TryLifetimes/V0_17_1/Payloads.lean"
MODULE = "TryLifetimes.V0_17_1.Payloads"
# The projection of `bytes[1]` in `payloadBytes32`; each mutant replaces the index.
ANCHOR = "(·.elem 1 (1 : BitVec 64))"
MUTANTS = {
    "payload-byte-index-moved": "(·.elem 1 (2 : BitVec 64))",
    "payload-write-into-error-code": "(·.elem 1 (4 : BitVec 64))",
}


def mutate(source, name):
    return edit(source, [(ANCHOR, MUTANTS[name])], name)


def generate(out):
    source = (HERE / GEN).read_text(encoding="utf-8")
    for name in MUTANTS:
        target = Path(out) / name
        # MODULE imports only GEN (and ZigLean): the mutant tree holds just these two.
        (target / GEN).parent.mkdir(parents=True)
        shutil.copy(HERE / PAYLOADS, target / PAYLOADS)
        (target / GEN).write_text(mutate(source, name), encoding="utf-8")
        print(name, MODULE)


def kill(name):
    if name not in MUTANTS:
        raise SystemExit(f"unknown mutant {name}")
    log_kill("tests/roadmap/try-pointers/lifetimes/mutations.py", name,
             "tests/roadmap/try-pointers/lifetimes/check.sh")


def main(argv):
    if argv[1:] == ["--self-test"]:
        source = (HERE / GEN).read_text(encoding="utf-8")
        for name in MUTANTS:
            mutate(source, name)
        print(f"try-pointers lifetimes mutant self-test: {len(MUTANTS)}")
    elif len(argv) == 3 and argv[1] == "generate":
        generate(argv[2])
    elif len(argv) == 3 and argv[1] == "kill":
        kill(argv[2])
    else:
        raise SystemExit("usage: mutations.py --self-test | generate OUT | kill NAME")


if __name__ == "__main__":
    main(sys.argv)
