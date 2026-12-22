#!/usr/bin/env python3
"""F02: mutants of `Zig.LibmContract` (Q02, docs/mutation-map.md).

    mutations.py WORK     (check.sh; needs the built imports of LibmContract.lean)

Each mutant changes one clause of ZigLean/Float/LibmContract.lean. It is killed when the theorem
that needs the clause no longer elaborates: the bound a client reads, or the proof that the
contract has an implementation. Kills are reported to AIR2LEAN_MUTATION_KILL_LOG.
"""
from pathlib import Path
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit, reject, run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = "tests/roadmap/libm-contract/mutations.py"
CHECK = "tests/roadmap/libm-contract/check.sh"
CONTRACT = ROOT / "ZigLean/Float/LibmContract.lean"

# name -> (edits, the theorems that must fail)
MUTANTS = {
    # The error bound widened to a factor of two: `exp x <= 1` for `x <= 0` is lost.
    "exp-upper-bound-widened": ([("  | .exp, q, b => ExpLe q b", "  | .exp, q, b => ExpLe q (b / 2)")],
                                ["LibmContract.exp_nonpos"]),
    # Zero counted as outside the logarithm's domain: a NaN and `-inf` at once, so no routine
    # has the contract.
    "log-domain-includes-zero": ([("| .log10, q => q < 0", "| .log10, q => q ≤ 0")],
                                 ["LibmOp.exists_accepts"]),
}


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    work = Path(argv[1])
    source = CONTRACT.read_text(encoding="utf-8")
    for name, (edits, broken) in MUTANTS.items():
        mutant = work / f"{name}.lean"
        mutant.write_text(edit(source, edits, name), encoding="utf-8")
        reject(name, *run([mutant]), mutant, broken)
        killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
