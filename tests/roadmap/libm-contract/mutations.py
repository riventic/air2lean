#!/usr/bin/env python3
"""F02: mutants of `Zig.LibmContract` and of the calls that it is about (Q02, docs/mutation-map.md).

    mutations.py WORK     (check.sh; needs the built imports of the mutated files)

Each mutant changes one clause of one file. It is killed when the theorem of that file that needs
the clause no longer elaborates: the bound a client reads, the proof that the contract has an
implementation, or what a call may return. Kills are reported to AIR2LEAN_MUTATION_KILL_LOG.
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
CONTRACT = "ZigLean/Float/LibmContract.lean"
LIBM = "ZigLean/Float/Libm.lean"
CALL = "ZigLean/Float/LibmCall.lean"
RULE = "ZigLean/Sep/Alloc/Wrappers.lean"
DIALECT = "Air2Lean/Air/Dialect.lean"
RULE_POST = "(fun r => ⟪∃ s, impl.Uses s ∧ r = Float.libm impl op s x⟫ ⋆ P)"

# name -> (file, edits, the theorems that must fail)
MUTANTS = {
    # The error bound widened to a factor of two: `exp x <= 1` for `x <= 0` is lost.
    "exp-upper-bound-widened": (CONTRACT, [("  | .exp, q, b => ExpLe q b", "  | .exp, q, b => ExpLe q (b / 2)")],
                                ["LibmContract.exp_nonpos"]),
    # Zero counted as outside the logarithm's domain: a NaN and `-inf` at once, so no routine
    # has the contract.
    "log-domain-includes-zero": (CONTRACT, [("| .log10, q => q < 0", "| .log10, q => q ≤ 0")],
                                 ["LibmOp.exists_accepts"]),
    # The linked routine only: a folded constant is no run of the model.
    "libm-pick-never-compiler": (LIBM, [("if impl.folds && w.getLsbD 0 then", "if false && w.getLsbD 0 then")],
                                 ["LibmImpl.pick_one"]),
    # The compiler's results also where the profile excludes them.
    "libm-pick-ignores-folds": (LIBM, [("if impl.folds && w.getLsbD 0 then", "if w.getLsbD 0 then")],
                                ["LibmImpl.uses_pick"]),
    # Every call answered by the word 0: two calls agree again.
    "libm-call-ignores-oracle": (CALL, [("(impl.pick (← arbitraryWord))", "(impl.pick ((← arbitraryWord) &&& 0))")],
                                 ["Float.libmCall_run"]),
    # The rule claims the named routine's result for every call.
    "libm-rule-named-routine": (RULE, [(RULE_POST, "(fun r => ⟪∃ s, s = .linked 0 ∧ r = Float.libm impl op s x⟫ ⋆ P)")],
                                ["libmCall"]),
    # An unknown backend or build mode, or the C backend, counts as one that never computes a call.
    "libm-folds-unknown-excluded": (DIALECT, [("  | .c | .unrecorded | .legacy => true\n\n/-- The only builds",
                                               "  | .c | .unrecorded | .legacy => false\n\n/-- The only builds")],
                                    ["libmFolds_eq_false_iff"]),
    # Only ReleaseFast counts as optimized.
    "libm-folds-one-mode": (DIALECT, [('  | .llvm => d.buildMode != "Debug"', '  | .llvm => d.buildMode == "ReleaseFast"')],
                            ["libmFolds_eq_false_iff"]),
}


def main(argv):
    if len(argv) != 2:
        raise SystemExit(__doc__)
    work = Path(argv[1])
    for name, (file, edits, broken) in MUTANTS.items():
        source = (ROOT / file).read_text(encoding="utf-8")
        mutant = work / f"{name}.lean"
        mutant.write_text(edit(source, edits, name), encoding="utf-8")
        reject(name, *run([mutant]), mutant, broken)
        killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
