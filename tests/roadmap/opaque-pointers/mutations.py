#!/usr/bin/env python3
"""Designated mutants of the foreign read of the opaque round trip (L10, docs/mutation-map.md).

`mutations.py GEN WORK`: GEN is the 0.17.1 std-model Roundtrip translation with
KernelRoundtrip.lean and RunnerRoundtrip.lean appended (check.sh). Each mutant binds, at `peekCode`'s load of its `*const u16`, a `u16` decoder
that reads an error fragment as a number, writes the copy below WORK and elaborates it; it is
killed only when Lean fails in the kernel theorems that state the rule and not in `peekCode` or
the zero-code theorem (`scripts/lean_mutant.py`), then the kill is logged (`scripts/mutation_kill_log.py`).
`--self-test GEN` checks every anchor only.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2] / "scripts"))
from lean_mutant import edit, error_decls, reject, run as run_lean  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

ANCHOR = "        let i16 ← Zig.load (BitVec 16) 2 i15\n"


def at_peek(arm):
    """`peekCode`'s load with a `u16` decoder that reads an error fragment `e` as ARM."""
    enc = ("{ (inferInstance : Zig.Enc (BitVec 16)) with decode := fun bs => "
           "match (bs[0]? : Option Zig.Byte) with "
           f"| some (.errFrag e _) => (pure ({arm}) : Zig.Result (BitVec 16)) "
           "| _ => Zig.Enc.decode bs }")
    return [(ANCHOR, f"        let i16 ← (letI : Zig.Enc (BitVec 16) := {enc}; "
                     "Zig.load (BitVec 16) 2 i15)\n")]


BROKEN = ["peekCode_busy_unspecified", "peekCode_gone_unspecified"]

# name -> (edits, kernel theorems that must fail). Each anchor occurs exactly once.
MUTANTS = {
    # The error's bytes read as the integer 0: "no error" for a stored error.
    "error-fragment-read-as-zero": (at_peek("(0 : BitVec 16)"), BROKEN),
    # The error's bytes read as an ordinal of its domain (a guessed numbering).
    "error-fragment-read-as-ordinal": (at_peek(
        "if e = \"Busy\" then (1 : BitVec 16) else (2 : BitVec 16)"), BROKEN),
}


def main(argv):
    if len(argv) == 3 and argv[1] == "--self-test":
        text = Path(argv[2]).read_text(encoding="utf-8")
        for name, (edits, _) in MUTANTS.items():
            edit(text, edits, name)
        print(f"opaque round-trip mutants: {len(MUTANTS)} anchors found once")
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
        # Killed by the rule, not by a mutant that does not elaborate: `peekCode` itself and the
        # zero-code theorem must still hold.
        intact = {"peekCode", "peekCode_none"} & error_decls(out, source)[0]
        if intact:
            raise SystemExit(f"{name}: rejected for another reason: errors in {sorted(intact)}")
        log_kill("tests/roadmap/opaque-pointers/mutations.py", name, "tests/roadmap/opaque-pointers/check.sh")


if __name__ == "__main__":
    main(sys.argv)
