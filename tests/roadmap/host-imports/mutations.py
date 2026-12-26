#!/usr/bin/env python3
"""E03 mutants of the host imports of ENV-04 (check.sh).

`run ROOT` makes one change per mutant. A changed translation (Zig 0.17.1, which check.sh built in
ROOT/0.17.1) elaborates and the named theorems of HostProofs.lean must fail; a translation that names
the 64-bit rows must not elaborate; the changed model is a copy of ZigLean/Env/Import.lean whose
registry evidence must fail (scripts/lean_mutant.py).
`--self-test` checks every anchor that does not need ROOT.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import build_gen, edit, reject, run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

SELF = "tests/roadmap/host-imports/mutations.py"
CHECK = "tests/roadmap/host-imports/check.sh"
UNIT = "0.17.1"
GEN = Path("HostImports/Gen.lean")
PROOFS = HERE / "HostProofs.lean"
MODEL = ROOT / "ZigLean/Env/Import.lean"

# The translation: name -> (function, its change, the theorems that must fail).
CLIENTS = {
    # The panic handler gives the host an empty message.
    "panic-message-dropped": ("fail", ("(air2lean_model_0 p0 p1)", "(air2lean_model_0 p0 0)"),
                              ["fail_spec"]),
    # The module relies on the host to stop: without the program's @trap(), it logs the long message.
    "trap-after-panic-dropped": ("logShort", ("throw (.site logShortLocals 9 .panic)", "pure .br3"),
                                 ["logShort_long"]),
    # The limit is not checked.
    "limit-ignored": ("logShort", ("Zig.gt false i4 i5", "false"), ["logShort_long"]),
    # The record is sent with the length of its scope alone.
    "record-cut-after-scope": ("logRecord", ("Zig.add false p2 p4\n", "pure p2\n"), ["logRecord_spec"]),
    # The record is not sent at all.
    "record-not-sent": ("logRecord", ("Zig.callM (air2lean_model_1 p0 i90 i91)", "pure ()"),
                        ["logRecord_spec"]),
}
# The model: a returning import changes the module's memory (here: it frees every block).
IMPORT_CHANGES_MEMORY = (
    "pure ((), m.hostStep (m.host.afterCall ⟨name, args, buf⟩).2)",
    "pure ((), { m.hostStep (m.host.afterCall ⟨name, args, buf⟩).2 with blocks := #[] })")


def model_mutant():
    return edit(MODEL.read_text(encoding="utf-8"), [IMPORT_CHANGES_MEMORY], "import-changes-memory")


def client_mutant(text, name):
    function, change, _ = CLIENTS[name]
    start = text.index(f"\ndef {function} ")
    end = text.index("\nattribute [zig_run]", start)
    return text[:start] + edit(text[start:end], [change], name) + text[end:]


def main(argv):
    if argv[1:] == ["--self-test"]:
        model_mutant()
        print("host-imports mutant self-test: 1")
        return
    if len(argv) != 3 or argv[1] != "run":
        raise SystemExit("usage: mutations.py --self-test | run ROOT")
    work = Path(argv[2])
    text = (work / UNIT / GEN).read_text(encoding="utf-8")

    name = "import-changes-memory"
    target = work / "mutants" / name / "Import.lean"
    target.parent.mkdir(parents=True)
    target.write_text(model_mutant(), encoding="utf-8")
    reject(name, *run([target]), target, ["evidence"])
    killed(SELF, name, CHECK)

    name = "rows-64-bit"
    target = work / "mutants" / name / GEN
    target.parent.mkdir(parents=True)
    target.write_text(text.replace("PtrWidth.w32", "PtrWidth.w64"), encoding="utf-8")
    broken = [f"air2lean_model_{i}{suffix}" for i in (0, 1) for suffix in ("", "_contract", "_evidence")]
    reject(name, *run([target]), target, broken)
    killed(SELF, name, CHECK)

    for name, (_, _, broken) in CLIENTS.items():
        target = work / "mutants" / name
        build_gen(name, target, GEN, client_mutant(text, name), work / UNIT)
        reject(name, *run([PROOFS], target), PROOFS, broken)
        killed(SELF, name, CHECK)


if __name__ == "__main__":
    main(sys.argv)
