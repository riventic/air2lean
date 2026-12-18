#!/usr/bin/env python3
"""Designated mutants of the pointer decode of integer bytes (MM-11, docs/mutation-map.md).

`mutations.py GEN WORK`: GEN is the 0.17.1 translation with Kernel.lean appended
(check.sh). Each mutant binds, at `probe`'s load of its `*u8`, a pointer decode that reads some
integer bytes as a pointer, writes the copy below WORK and elaborates it; it is killed only when
Lean fails in exactly the kernel theorems that state the rule (`scripts/lean_mutant.py`), then the
kill is logged (`scripts/mutation_kill_log.py`). `--self-test GEN` checks every anchor only.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import edit, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402


def decode(arm):
    """`Enc Ptr` whose decode of integer bytes is ARM (a `Zig.Result Zig.Ptr` of `n`)."""
    return ("{ (inferInstance : Zig.Enc Zig.Ptr) with decode := fun bs => "
            "match (bs[0]? : Option Zig.Byte) with "
            f"| some (.int _) => (do let n ← Zig.intOfBytes 64 bs; {arm} : Zig.Result Zig.Ptr) "
            "| _ => Zig.Enc.decode bs }")


ANCHOR = "    let i2 ← Zig.load (Zig.Ptr) 8 i1\n    let i3 ← Zig.callM (isZero i2)"


def at_probe(enc):
    return [(ANCHOR, f"    let i2 ← (letI : Zig.Enc Zig.Ptr := {enc}; Zig.load (Zig.Ptr) 8 i1)\n"
                     "    let i3 ← Zig.callM (isZero i2)")]


# name -> (edits, kernel theorems that must fail). Each `old` occurs exactly once.
MUTANTS = {
    # Nonzero integer bytes decode as the blockless pointer to that address (MM-11 before R1).
    "integer-bytes-decode-as-pointer": (at_probe(decode(
        "if n = 0 then throw .illegal else pure ⟨none, n.toNat⟩")), ["probe_nonzero_illegal"]),
    # Zero bytes decode as the null of a non-nullable pointer type.
    "zero-bytes-decode-as-non-nullable-pointer": (at_probe(decode(
        "if n = 0 then pure Zig.Ptr.null else throw .illegal")), ["probe_null_illegal"]),
}


def main(argv):
    if len(argv) == 3 and argv[1] == "--self-test":
        text = Path(argv[2]).read_text(encoding="utf-8")
        for name, (edits, _) in MUTANTS.items():
            edit(text, edits, name)
        print(f"pointer-bytes mutants: {len(MUTANTS)} anchors found once")
        return
    if len(argv) != 3:
        raise SystemExit("usage: mutations.py GEN WORK | --self-test GEN")
    gen, work = Path(argv[1]), Path(argv[2])
    text = gen.read_text(encoding="utf-8")
    work.mkdir(parents=True, exist_ok=True)
    for name, (edits, broken) in MUTANTS.items():
        source = work / f"{name}.lean"
        source.write_text(edit(text, edits, name), encoding="utf-8")
        rc, out = run_lean([source])
        reject(name, rc, out, source, broken)
        log_kill("tests/roadmap/pointer-bytes/mutations.py", name, "tests/roadmap/pointer-bytes/check.sh")


if __name__ == "__main__":
    main(sys.argv)
