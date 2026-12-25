#!/usr/bin/env python3
"""E03 mutants of a registry model at 32-bit pointers (check.sh).

`run ROOT` makes one change per mutant, all on the Zig 0.17.1 wasm32 translation that check.sh built
in ROOT/0.17.1-wasm32. A row that names the 64-bit declarations must not elaborate: Lean refuses the
generated bindings themselves. A changed translation elaborates and the named theorem of WidthProofs.lean
must fail (scripts/lean_mutant.py).
`--self-test` checks every anchor that does not need ROOT.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = "tests/roadmap/registry-width/mutations.py"
CHECK = "tests/roadmap/registry-width/check.sh"
UNIT = "0.17.1-wasm32"
GEN = Path("RegistryWidth/Gen.lean")

# The binding of `fill_bytes` at the 64-bit width: name -> (declaration, the generated declarations
# that must fail).
WIDTHS = {
    "contract-64-bit": ("fillBytesContract", "contract"),
    "implementation-64-bit": ("fillBytes", ""),
    "evidence-64-bit": ("fillBytesEvidence", "evidence"),
}
# A changed model: name -> (its change in FillModel.lean, the declaration that must fail).
MODELS = {
    # The model fills one byte less than the length.
    "last-byte-kept": (("  memsetOf 1 a.1 a.2.1 (some a.2.2)\n",
                        "  memsetOf 1 a.1 (a.2.1 - 1) (some a.2.2)\n"), "fillBytesEvidence"),
}


def model_mutant(name):
    return edit((HERE / "FillModel.lean").read_text(encoding="utf-8"), [MODELS[name][0]], name)


def main(argv):
    if argv[1:] == ["--self-test"]:
        for name in MODELS:
            model_mutant(name)
        print(f"registry-width mutant self-test: {len(MODELS)}")
        return
    if len(argv) != 3 or argv[1] != "run":
        raise SystemExit("usage: mutations.py --self-test | run ROOT")
    work = Path(argv[2])
    unit, models = work / UNIT, work / "models"
    text = (unit / GEN).read_text(encoding="utf-8")
    index = text.split("_contract.Holds .total [Zig.Error.illegal] .tracked "
                       "(_root_.FillModel.fillBytes ")[0].rsplit("air2lean_model_", 1)[1]
    for name, (declaration, suffix) in WIDTHS.items():
        anchor = f"(_root_.FillModel.{declaration} Zig.PtrWidth.w32)"
        target = work / "mutants" / name / GEN
        target.parent.mkdir(parents=True)
        target.write_text(text.replace(anchor, anchor.replace("w32", "w64")), encoding="utf-8")
        broken = f"air2lean_model_{index}" + (f"_{suffix}" if suffix else "")
        reject(name, *run([target], models), target, [broken])
        killed(SELF, name, CHECK)
    for name, (_, broken) in MODELS.items():
        target = work / "mutants" / f"{name}.lean"
        target.write_text(model_mutant(name), encoding="utf-8")
        reject(name, *run([target], models), target, [broken])
        killed(SELF, name, CHECK)
    # The translation passes the whole length for what is left after `keep`.
    name = "length-of-the-whole-buffer"
    target = work / "mutants" / name
    start = text.index("def clearTail ")
    end = text.index("\n\n", start)
    build_gen(name, target, GEN, text[:start] + edit(text[start:end], [LENGTH], name) + text[end:], models)
    reject(name, *run([HERE / "WidthProofs.lean"], target, models), HERE / "WidthProofs.lean", ["clearTail_spec"])
    killed(SELF, name, CHECK)


LENGTH = ("Zig.sub false p1 p2", "pure p1")

if __name__ == "__main__":
    main(sys.argv)
