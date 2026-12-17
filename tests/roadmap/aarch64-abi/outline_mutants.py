#!/usr/bin/env python3
"""Designated mutants of aarch64 CPU-feature rejections and float alignment caps.

The probes cover the outline-atomics `cmpxchg`
(`CheckCtx.checkOutlineAtomic`, `Dialect.cas16ViaHelper`), the `seq_cst` load with `lse2`
(`CheckCtx.checkSeqCstLowering`, `Dialect.scLoad16ViaLdp`), CPU features without
evidence (`BuildProfile.collect`, `Target.sweptFeatures`) and float alignment caps
(`Dialect.floatAlignCap`, `Target.floatAlign8`).

`run WORK --zig-air ZIG...` builds, per mutant, a check tree (scripts/check-tree.py) whose
mutated translator source carries the mutant, builds the translator there with Lake and runs
its killer's check with it (`KILLERS`; default `test_outline_atomics.py`'s real-export check).
The mutated translator must build, and the
check must fail with an assertion (a wrong report or translation); a mutant that passes, or fails
for another reason, aborts the run: a survivor is a finding. Only a rejected mutant reports its
kill. Run it under scripts/build-guard.py. `--self-test` checks every anchor.

- `outline-atomic-ignores-features`: the rejection ignores the feature set (every aarch64 CPU,
  `lse` included, rejects a 16-byte `cmpxchg`); killed at the baseline and `lse` CPUs.
- `outline-atomic-strong-only`: the rejection covers only `@cmpxchgStrong`; killed by the
  accepted `@cmpxchgWeak`s on the outline-atomics CPU.
- `sc-load16-ignores-features`: every aarch64 CPU rejects a 16-byte `seq_cst` load; killed at the
  baseline Linux CPU (an `ldaxp`/`stlxp` loop, accepted).
- `sc-load16-lse2-ignored`: only a profile without CPU features rejects it (the finding back);
  killed by the accepted `seq_cst` load at `neoverse_v1` and aarch64-macos's `apple_m1`.
- `sc-load16-any-order`: the rejection ignores the ordering; killed by the rejected `.acquire`
  and `.monotonic` 16-byte loads on an `lse2` CPU.
- `cpu-feature-admission-dropped`: a profile with a CPU feature the sweep records give no
  evidence for (`lse128`, `rcpc3`, an unknown name) is admitted (the finding of
  docs/architecture-audit/unprobed-cpu-feature-sets.md back); killed by `test_cpu_features.py`'s
  check.
- `float-align-cap-dropped`: `normalize` gives a float no alignment cap; killed by
  `test_float_align.py` at Zig 0.17.1 (the 8-aligned `f80` export is rejected).
- `float-align8-every-version`: the `floatAlign8` caps hold at every Zig version; killed by
  `test_float_align.py` at Zig 0.16.0 and older (the 16-aligned `f80` export is rejected).
  The two float mutants are killed at different versions: run them with a 0.17.1 compiler and an
  older one (`--zig-air` twice).
"""
import argparse
import importlib.util
from pathlib import Path
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = "tests/roadmap/aarch64-abi/outline_mutants.py"
KILLER = "tests/roadmap/aarch64-abi/test_outline_atomics.py"
FEATURES = '  d.aarch64Lowers (d.features.contains "outline_atomics" && !d.features.contains "lse")\n'
KIND = "  let .cmpxchg weak ptr .. := op | return\n"
LSE2 = '  d.aarch64Lowers (d.features.contains "lse2")\n'
SC_LOAD = "  let .atomicLoad ptr .seqCst := op | return\n"
ADMITTED = "          unless admitted.contains f do\n"
FLOAT_CAP = "      let l := { l with alignCap := dialect.floatAlignCap bits }\n"
FLOAT_VERSIONS = "    else if t.floatAlign8.any fun (b, vs) => b == bits && vs.contains d.version then some 8\n"
# mutant -> (file, [(old, new)])
MUTANTS = {
    "outline-atomic-ignores-features": ("Air2Lean/Air/Dialect.lean",
                                        [(FEATURES, "  d.aarch64Lowers true\n")]),
    "outline-atomic-strong-only": ("Air2Lean/Check.lean", [(KIND, KIND + "  if weak then return\n")]),
    "sc-load16-ignores-features": ("Air2Lean/Air/Dialect.lean", [(LSE2, "  d.aarch64Lowers true\n")]),
    "sc-load16-lse2-ignored": ("Air2Lean/Air/Dialect.lean", [(LSE2, "  d.aarch64Lowers false\n")]),
    "sc-load16-any-order": ("Air2Lean/Check.lean", [(SC_LOAD, "  let .atomicLoad ptr _ := op | return\n")]),
    "cpu-feature-admission-dropped": ("Air2Lean/Air/Profile.lean",
                                      [(ADMITTED, "          unless true do\n")]),
    "float-align-cap-dropped": ("Air2Lean/Air/Normalize.lean",
                                [(FLOAT_CAP, "      let l := { l with alignCap := none }\n")]),
    "float-align8-every-version": ("Air2Lean/Air/Dialect.lean",
                                   [(FLOAT_VERSIONS, FLOAT_VERSIONS.replace("vs.contains d.version", "!vs.isEmpty"))]),
}
# mutant -> its killer, when not KILLER
KILLERS = {"float-align-cap-dropped": "tests/roadmap/aarch64-abi/test_float_align.py",
           "float-align8-every-version": "tests/roadmap/aarch64-abi/test_float_align.py",
           "cpu-feature-admission-dropped": "tests/roadmap/aarch64-abi/test_cpu_features.py"}


def load_test(killer):
    spec = importlib.util.spec_from_file_location(Path(killer).stem, ROOT / killer)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run(work, compilers, only=()):
    work = Path(work)
    unknown = set(only) - set(MUTANTS)
    if unknown:
        raise SystemExit(f"unknown mutants: {', '.join(sorted(unknown))}")
    for name, (path, edits) in MUTANTS.items():
        if only and name not in only:
            continue
        mutated = work / f"{name}.lean"
        mutated.write_text(edit((ROOT / path).read_text(encoding="utf-8"), edits, name), encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"outline-atomics-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{path}={mutated}"], cwd=ROOT, check=True)
        built = subprocess.run(["lake", "build", "air2lean"], cwd=tree, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        if built.returncode != 0:
            sys.stderr.write(built.stdout[-4000:])
            raise SystemExit(f"{name}: the mutated translator does not build (an invalid mutant)")
        binary = tree / ".lake/build/bin/air2lean"
        killer = KILLERS.get(name, KILLER)
        test = load_test(killer)
        failure = None
        for zig in compilers:
            with tempfile.TemporaryDirectory(prefix="air2lean-outline-mutant-") as tmp:
                try:
                    test.check(binary, Path(zig).resolve(strict=True), Path(tmp))
                except AssertionError as error:
                    failure = str(error)[:300]
                    break
        if failure is None:
            raise SystemExit(f"{name}: SURVIVED (the real-export check passes on the mutant)")
        print(f"{name}: rejected: {failure}")
        log_kill(SELF, name, killer)


def self_test():
    for name, (path, edits) in MUTANTS.items():
        source = (ROOT / path).read_text(encoding="utf-8")
        assert edit(source, edits, name) != source, name
    print(f"outline-atomics mutant self-test: {len(MUTANTS)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("command", nargs="?", choices=["run"])
    parser.add_argument("work", type=Path, nargs="?")
    parser.add_argument("--zig-air", type=Path, action="append", default=[])
    parser.add_argument("--only", action="append", default=[], help="run this mutant (repeat)")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.command == "run" and args.work and args.zig_air:
        run(args.work, args.zig_air, args.only)
    else:
        parser.error("usage: outline_mutants.py --self-test | run WORK --zig-air ZIG... [--only NAME]")


if __name__ == "__main__":
    main()
