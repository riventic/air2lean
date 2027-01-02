#!/usr/bin/env python3
"""Mutants of the block key of a constant and of its placement (SEM-07).

`mutants.py WORK`, run from the repository root by check.sh. Each mutant is one change of a module, built beside the
repository's other modules:

- of `Air2Lean/Program.lean` (`Func.constKey?`): Key.lean over the 0.17.1 export must give another row than keys.txt,
  one that says that two constants share a block although they are two objects in some build, or the reverse.
- of `ZigLean/Mem/Basic.lean` (`Mem.sharedPlace?`): the named theorem of Rule.lean must fail.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, reject, run, shadow  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

LIB = ROOT / ".lake/build/lib/lean"
KEY = "some (f.zigTyKey g.ty, init.blockValue ids)"
INT = 'else s!"{if signed then "i" else "u"}{bits}"'
OWN = "if [16, 32, 64].contains bits ||"
CONST = "decide (blk.kind = .constGlobal) &&"
# name: (module, [(old, new)], the row of Key.lean or the theorem of Rule.lean)
MUTANTS = {
    # The interpreter's old key, and the emitter's: a Lean type, which has no sign.
    "key-type-ignored": ("Air2Lean/Program.lean", [(KEY, 'some ("", init.blockValue ids)')], "structs 1"),
    "key-sign-ignored": ("Air2Lean/Program.lean", [(OWN, "if false &&"), (INT, 'else s!"{bits}"')], "signs 1"),
    "key-word-alias-ignored": ("Air2Lean/Program.lean", [(OWN, "if false &&")], "words 1"),
    "key-value-ignored": ("Air2Lean/Program.lean", [(KEY, "some (f.zigTyKey g.ty, .void)")], "other 1"),
    "key-empty-shared": ("Air2Lean/Program.lean", [("  guard (size != 0)\n", "")], "emptyAligned 1"),
    "key-never-shared": ("Air2Lean/Program.lean", [("  guard (size != 0)\n", "  guard (size == 0)\n")], "across 0"),
    "overlap-refused": ("ZigLean/Mem/Basic.lean", [(CONST, "false &&")], "equal_shared"),
    "overlap-differing-bytes": (
        "ZigLean/Mem/Basic.lean", [("&&& (x.knownBits.2 ^^^ y.knownBits.2) == 0", "&&& (x.knownBits.2 ^^^ y.knownBits.2) == 0 || true")],
        "differing_apart"),
    "overlap-onto-writable": ("ZigLean/Mem/Basic.lean", [(CONST, "true &&")], "writable_first_apart"),
    "overlap-of-writable": ("ZigLean/Mem/Basic.lean", [
        ("(align : Nat) : BlockKind → Option Nat\n  | .constGlobal =>", "(align : Nat) : BlockKind → Option Nat\n  | .constGlobal | .global =>")],
        "writable_second_apart"),
}


def main():
    work = Path(sys.argv[1])
    keys = (HERE / "keys.txt").read_text().splitlines()
    for name, (module, changes, broken) in MUTANTS.items():
        target = work / f"mutant-{name}"
        shadow(LIB, module, target)
        source = work / f"{name}.lean"
        source.write_text(edit((ROOT / module).read_text(encoding="utf-8"), changes, name), encoding="utf-8")
        code, out = run(["-R", work, "-o", (target / module).with_suffix(".olean"), source], target)
        if code != 0:
            raise SystemExit(f"{name}: the mutated module does not build (an invalid mutant)\n{out[-4000:]}")
        if module.startswith("Air2Lean"):
            assert broken not in keys, name
            code, out = run(["--run", HERE / "Key.lean", HERE / "air/0.17.1"], target)
            if code != 0 or broken not in out.splitlines():
                raise SystemExit(f"{name}: SURVIVED (no row {broken!r})\n{out[-4000:]}")
        else:
            code, out = run([HERE / "Rule.lean"], target)
            reject(name, code, out, HERE / "Rule.lean", [broken])
        killed("tests/roadmap/constant-addresses/mutants.py", name, "tests/roadmap/constant-addresses/check.sh")
        print(f"{name}: killed ({broken})")


if __name__ == "__main__":
    main()
