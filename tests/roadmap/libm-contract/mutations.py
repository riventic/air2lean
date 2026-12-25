#!/usr/bin/env python3
"""F02: mutants of `Zig.LibmContract`, `Zig.LibmBound` and `Zig.LibmMono`, of their certificates, and of the
calls that they are about (Q02, docs/mutation-map.md).

    mutations.py WORK     (check.sh; needs the built imports of the mutated files)

Each mutant changes one clause of one file. It is killed when the theorem of that file that needs
the clause no longer elaborates: the bound a client reads, the proof that the certificates agree or
that the contract has an implementation, what a call may return, or the refutation of a false bound.
Kills are reported to AIR2LEAN_MUTATION_KILL_LOG.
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
TRIG = "ZigLean/Float/TrigEnclosure.lean"
BOUND = "ZigLean/Float/LibmBound.lean"
MONO = "ZigLean/Float/LibmMono.lean"
REFUTE = "tests/roadmap/libm-contract/LibmClient/Refute.lean"
HANN = "tests/roadmap/libm-contract/LibmClient/Hann.lean"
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
    # No `-inf` at all, also where the exact value is none: the pole of a logarithm has no result.
    "overflow-never-negative": (CONTRACT, [("(op.Below q c → r.classify ≠ .inf true)", "(True → r.classify ≠ .inf true)")],
                                ["LibmOp.exists_accepts"]),
    # An overflow with the wrong sign: a value certified inside the format no longer gives a finite result.
    "overflow-sides-swapped": (CONTRACT, [("(op.Above q c → r.classify ≠ .inf false) ∧ (op.Below q c →",
                                           "(op.Below q c → r.classify ≠ .inf false) ∧ (op.Above q c →")],
                               ["LibmOp.Accepts.finite"]),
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
    # A box also from terms that still increase: the partial sums do not enclose the value.
    "trig-index-early": (TRIG, [("q * q ≤ ((4 * m + 1) * (4 * m + 2) : Nat)", "q * q ≤ ((4 * m + 2) * (4 * m + 2) : Nat)")],
                         ["nested"]),
    # The sine's box without its range: `sin q <= 1` has no certificate.
    "trig-box-range-dropped": (TRIG, [("  sin_range : -1 ≤ s ∧ s ≤ 1", "  sin_range : -1 ≤ s ∧ s ≤ 2")], ["TrigCert.of_range"]),
    # A range that the sine passes: some box has no point and would certify everything.
    "trig-box-empty": (TRIG, [("  sin_range : -1 ≤ s ∧ s ≤ 1", "  sin_range : -1 ≤ s ∧ s ≤ 1 / 2")], ["TrigBox.exists"]),
    "sin-certificate-shifted": (TRIG, [("TrigCert q fun s _ => b ≤ s", "TrigCert q fun s _ => b ≤ s + 1")],
                                ["SinGe.consistent"]),
    "cos-certificate-shifted": (TRIG, [("TrigCert q fun _ c => c ≤ b", "TrigCert q fun _ c => c ≤ b + 1")],
                                ["CosGe.consistent"]),
    # The sign of the cosine forgotten: `b cos q <= sin q` is no lower bound of the tangent past pi / 2.
    "tan-certificate-one-sign": (TRIG, [("0 < c ∧ b * c ≤ s ∨ c < 0 ∧ s ≤ b * c", "0 < c ∧ b * c ≤ s ∨ c < 0 ∧ b * c ≤ s")],
                                 ["TanGe.consistent"]),
    # Each side of the bound with the slack on the wrong side: a weaker bound no longer follows.
    "bound-below-slack-flipped": (BOUND, [("d ≤ c - fmt.slack k c → Float.le b r", "d ≤ c + fmt.slack k c → Float.le b r")],
                                  ["LibmBound.mono"]),
    "bound-above-slack-flipped": (BOUND, [("c + fmt.slack k c ≤ d → Float.le r b", "c - fmt.slack k c ≤ d → Float.le r b")],
                                  ["LibmBound.mono"]),
    # The upper side about lower bounds: no routine has the contract.
    "bound-above-from-below": (BOUND, [("op.Above q c →\n    c + fmt.slack k c ≤ d", "op.Below q c →\n    c + fmt.slack k c ≤ d")],
                               ["LibmOp.Near.zero_iff"]),
    # The bound `0` allows a unit: the sine can leave `[-1, 1]`.
    "bound-zero-is-one": (BOUND, [("  k * (2 * (fmt.unitRoundoff * c.abs", "  (k + 1) * (2 * (fmt.unitRoundoff * c.abs")],
                          ["FloatFmt.slack_zero"]),
    # A client's hypothesis about the routines that the profile excludes too.
    "every-ignores-profile": (CONTRACT, [("impl.Uses s → C (Float.libm impl op s)", "True → C (Float.libm impl op s)")],
                              ["LibmImpl.Every.of_linked"]),
    # The recorded row of libSystem's `tan` refutes the bound 1 and not 2.
    "libsystem-tan-bound-two": (REFUTE, [("¬ LibmBound 1 .tan .f64 f", "¬ LibmBound 2 .tan .f64 f")], ["tan_f64_libSystem"]),
    # The sine rises where the cosine is negative: no interval around zero is left, and no routine rises there.
    "mono-sin-falls": (MONO, [("| .sin, p, q => ∀ t, p ≤ t → t ≤ q → CosGe t 0", "| .sin, p, q => ∀ t, p ≤ t → t ≤ q → CosLe t 0")],
                       ["LibmOp.Rises.sin", "LibmOp.Under.rises"]),
    # A logarithm that rises from a negative operand: the result there is a NaN, so no routine has both contracts.
    "mono-log-outside-domain": (MONO, [("| .log10, p, _ => 0 ≤ p", "| .log10, p, _ => 0 ≤ p ∨ p < 0")], ["LibmMono.exists"]),
    # The cosine nonzero at each point only: an interval across a pole has no common sign, and no tangent rises on it.
    "mono-tan-across-pole": (MONO, [("(∀ t, p ≤ t → t ≤ q → TrigCert t fun _ c => 0 < c) ∨\n      ∀ t, p ≤ t → t ≤ q → TrigCert t fun _ c => c < 0",
                                     "∀ t, p ≤ t → t ≤ q → (TrigCert t fun _ c => 0 < c) ∨ TrigCert t fun _ c => c < 0")],
                             ["LibmOp.Rises.tan_sign"]),
    # Where the function falls, the results in the order of the operands.
    "mono-falls-not-reversed": (MONO, [("∧ (op.Falls p q → Float.le (f y) (f x) = true)", "∧ (op.Falls p q → Float.le (f x) (f y) = true)")],
                                ["LibmBound.mono_iff", "LibmMono.exists"]),
    # The float on the outer sides of both exact values: a faithful routine need not order the results.
    "mono-separated-outside": (MONO, [("op.Above p c ∧ op.Below q c", "op.Below p c ∧ op.Above q c")], ["LibmBound.le_of_separated"]),
    # The row of `@cos` with the result 1 at both operands is monotone.
    "cos-f128-row-monotone": (REFUTE, [("f ⟨0x3f8e0000000000000000000000000001⟩ = ⟨0x3fff0000000000000000000000000001⟩) :\n    ¬ LibmMono",
                                        "f ⟨0x3f8e0000000000000000000000000001⟩ = ⟨0x3fff0000000000000000000000000000⟩) :\n    ¬ LibmMono")],
                              ["cos_f128_not_mono"]),
    # The squares rounded up: no lower bound of the power, so an estimate would certify too much.
    "exp-squares-rounded-up": (REFUTE, [("sqrDown P k ((x * x * 2 ^ P).floor / 2 ^ P)\n", "sqrDown P k ((x * x * 2 ^ P).ceil / 2 ^ P)\n")],
                               ["sqrDown_le"]),
    # The faithful result at the subnormal operand refutes nothing.
    "log2-f64-row-faithful": (REFUTE, [("⟨0xc0902eb720810ee9⟩", "⟨0xc0902eb720c64925⟩")], ["log2_f64_subnormal"]),
    # musl's `f80` `@exp` breaks faithful rounding by less than the bound 1 allows.
    "exp-f80-musl-bound-one": (REFUTE, [("¬ LibmBound 0 .exp .f80 f", "¬ LibmBound 1 .exp .f80 f")], ["exp_f80_musl"]),
    # A cosine one unit off can pass 1, and then the window is negative.
    "hann-cos-not-faithful": (HANN, [("(B : LibmBound 0 .cos fmt f)", "(B : LibmBound 1 .cos fmt f)")], ["hann_post"]),
    # The stated error without the rounding of the subtraction.
    "hann-error-too-small": (HANN, [("(1 - c) / 2 ≤ v + 3 * δ", "(1 - c) / 2 ≤ v + 2 * δ")], ["hann_post"]),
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
