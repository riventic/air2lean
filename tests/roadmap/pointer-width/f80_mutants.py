#!/usr/bin/env python3
"""Designated mutants of the `f80`-arithmetic rejection on targets whose `f80` lowering is not
modelled (`Dialect.f80Arith`, `checkF80Arith`;
docs/architecture-audit/2026-12-17-f80-arithmetic-unmodelled-targets.md).

`run WORK` builds, per mutant, a check tree (scripts/check-tree.py) whose translator source
carries the mutant, builds the translator there with Lake and runs `test_cli.py`'s `check_f80`
(the real wasm32, x86_64-linux and x86_64-linux `+soft_float` exports of `f80_ops.zig` and
`big-endian/f80.zig`, which check.sh runs) with it. The mutated translator must build and the
check must fail on an expected `f80` rejection that did not happen; a mutant that passes, or fails
for another reason, aborts the run: a survivor is a finding. Only a rejected mutant reports its
kill. Run it under scripts/build-guard.py. `--self-test` checks every anchor.

- `f80-arith-every-target`: an unmodelled target admits `f80` arithmetic (the finding back:
  wasm32 reads the x87 rules where it runs compiler_rt's soft float); killed by wasm32's `lt`.
- `f80-arith-soft-float`: x86_64 admits it whatever its CPU features; killed by `+soft_float`'s `lt`.
- `f80-arith-big-endian-only`: the rejection runs on big-endian targets only, as before the fix;
  killed by wasm32's `lt`.
- `f80-narrowing-admitted`: every `@floatCast` to `f80` passes as a widening; killed by `narrow`.
"""
import argparse
import importlib.util
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import edit  # noqa: E402
from mutation_kill_log import killed as log_kill  # noqa: E402

SELF = "tests/roadmap/pointer-width/f80_mutants.py"
KILLER = "tests/roadmap/pointer-width/check.sh"
TEST = HERE / "test_cli.py"
UNMODELLED = "  | some .unmodelled => false\n"
X87 = '  | some .x87 => d.features.contains "x87" && !d.features.contains "soft_float"\n'
CALL = "  unless f.dialect.f80Arith do checkF80Arith f f.allInsts\n"
WIDENING = "      | .floatConv a => narrower (tyOf a)\n"
# mutant -> (file, [(old, new)])
MUTANTS = {
    "f80-arith-every-target": ("Air2Lean/Air/Dialect.lean",
                               [(UNMODELLED, "  | some .unmodelled => true\n")]),
    "f80-arith-soft-float": ("Air2Lean/Air/Dialect.lean", [(X87, "  | some .x87 => true\n")]),
    "f80-arith-big-endian-only": ("Air2Lean/Check.lean",
                                  [(CALL, "  if f.dialect.bigEndian then checkF80Arith f f.allInsts\n")]),
    "f80-narrowing-admitted": ("Air2Lean/Check.lean", [(WIDENING, "      | .floatConv _ => true\n")]),
}


def load_test():
    spec = importlib.util.spec_from_file_location("pointer_width_test_cli", TEST)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def run(work, only=()):
    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    test = load_test()
    unknown = set(only) - set(MUTANTS)
    if unknown:
        raise SystemExit(f"unknown mutants: {', '.join(sorted(unknown))}")
    for name, (path, edits) in MUTANTS.items():
        if only and name not in only:
            continue
        mutated = work / f"{name}.lean"
        mutated.write_text(edit((ROOT / path).read_text(encoding="utf-8"), edits, name), encoding="utf-8")
        tree = ROOT / ".lake/check-tree" / f"f80-arith-{name}"
        subprocess.run([sys.executable, "-B", str(ROOT / "scripts/check-tree.py"), "create", str(tree),
                        "--replace", f"{path}={mutated}"], cwd=ROOT, check=True)
        built = subprocess.run(["lake", "build", "air2lean"], cwd=tree, text=True,
                               stdout=subprocess.PIPE, stderr=subprocess.STDOUT, check=False)
        if built.returncode != 0:
            sys.stderr.write(built.stdout[-4000:])
            raise SystemExit(f"{name}: the mutated translator does not build (an invalid mutant)")
        try:
            test.check_f80(tree / ".lake/build/bin/air2lean")
        except AssertionError as error:
            # `run(..., error=F80_OP)` asserts the rejection with `(error, stdout)`: only that counts.
            missed = bool(error.args) and isinstance(error.args[0], tuple) and error.args[0][:1] == (test.F80_OP,)
            if not missed:
                raise SystemExit(f"{name}: failed for another reason than a missed rejection: {error}")
            print(f"{name}: rejected: {str(error)[:300]}")
            log_kill(SELF, name, KILLER)
            continue
        raise SystemExit(f"{name}: SURVIVED (the real-export check passes on the mutant)")


def self_test():
    for name, (path, edits) in MUTANTS.items():
        source = (ROOT / path).read_text(encoding="utf-8")
        assert edit(source, edits, name) != source, name
    print(f"f80-arithmetic mutant self-test: {len(MUTANTS)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n", 1)[0])
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("command", nargs="?", choices=["run"])
    parser.add_argument("work", type=Path, nargs="?")
    parser.add_argument("--only", action="append", default=[], help="run this mutant (repeat)")
    args = parser.parse_args()
    if args.self_test:
        self_test()
    elif args.command == "run" and args.work:
        run(args.work, args.only)
    else:
        parser.error("usage: f80_mutants.py --self-test | run WORK [--only NAME]")


if __name__ == "__main__":
    main()
