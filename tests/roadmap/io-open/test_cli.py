#!/usr/bin/env python3
"""CLI regressions for `std.Io` as an open interface (docs/interfaces.md, "std.Io").

Usage: test_cli.py <air2lean>. `air*/<version>` are the closure exports of `exports.json`. Never invokes a compiler."""
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent.parent
VERSIONS = ("0.17.1", "0.16.0")
REGISTRY = HERE / "registry.json"
NO_CONTRACT = "no contract for std.Io.clockResolution"
REGISTRY_FUTEX = HERE / "registry-futex.json"
FUTEX_SLOTS = {"futexWait", "futexWaitUncancelable", "futexWake"}


def run(exe, air, out, *extra, prefix="ioslot."):
    return subprocess.run([str(exe), str(air), "-o", str(out), "--namespace", "T",
                           "--prefix", prefix, "--profile", "abi64-le-v1", *extra],
                          capture_output=True, text=True, timeout=300)


def rejects(result, message):
    assert result.returncode == 1 and message in result.stderr, (message, result.stderr)


def lean_slots():
    """The slots of `ioSlotContracts` (Air2Lean/StdModels.lean)."""
    text = (ROOT / "Air2Lean" / "StdModels.lean").read_text()
    table = re.search(r"def ioSlotContracts[^\n]*:=\s*#\[(.*?)\]", text, re.S).group(1)
    return dict(re.findall(r'\("([^"]+)",\s*"([^"]+)"\)', table))


def main(exe):
    checks = 0
    translated = ("--io-model", "translated")
    # The closure cut of scripts/fixture-exports.py reads the same table as the translator.
    exports = runpy.run_path(str(ROOT / "scripts" / "fixture-exports.py"), run_name="fixture_exports")
    assert set(exports["io_slot_contracts"]()) == set(lean_slots()) == \
        {"random", "now", "operate", "fileClose"} | FUTEX_SLOTS, \
        lean_slots()
    checks += 1
    with tempfile.TemporaryDirectory(prefix="air2lean-io-open-") as tmp:
        out = Path(tmp) / "Out.lean"
        for version in VERSIONS:
            air, resolution = HERE / "air" / version, HERE / "air-resolution" / version
            # The default (`--io-model std`) keeps `Io` the hand model's handle: the std struct's
            # fields are outside it, so `Io.random`'s body is rejected.
            rejects(run(exe, air, out), "`struct_field_val` of a value of type 0 (`std.Io`)")
            # Translated and closed: the calls through the `random` and `now` slots dispatch to the
            # program's `Toy.random` and `Toy.now` and are `.illegal` for any other pointer.
            result = run(exe, air, out, *translated)
            assert result.returncode == 0, result.stderr
            text = out.read_text()
            assert "structure Io where\n  userdata : Option (Zig.Ptr)\n  vtable : Zig.Ptr\n" in text
            assert not re.search(r"\bExt\b", text) and "then Zig.callM (Toy_random i5 p1) else throw .illegal" in text
            assert "then Zig.callM (Toy_now i4 Io_Clock.awake) else throw .illegal" in text
            assert '"io_model":"translated"' in text.splitlines()[0]
            # Open: the environment's arm (`Ext.call<i>`) for every pointer the program has no
            # function at.
            result = run(exe, air, out, *translated, "--model-registry", str(REGISTRY))
            assert result.returncode == 0, result.stderr
            text = out.read_text()
            assert "\nclass Ext where\n" in text and \
                "Zig.callMC (Toy_random i5 p1) else Zig.callC (Zig.extCall (Ext.call1 i4 i5 p1))" in text
            # The slots without a contract hold std's failing functions, cut at the interface:
            # globals without AIR, never in a dispatch.
            assert "-- 1: Io.noCrashHandler\n  (#[.undef], 1, .constGlobal)," in text
            # A call through a slot without a contract is rejected at its call site, open or not,
            # by the translation and by the diagnostics.
            for extra in ((), ("--model-registry", str(REGISTRY))):
                rejects(run(exe, resolution, out, *translated, *extra), NO_CONTRACT)
            diag = subprocess.run([str(exe), "--diagnostics-json", str(resolution), "--profile",
                                   "abi64-le-v1", *translated], capture_output=True, text=True, timeout=300)
            report = json.loads(diag.stdout)
            assert [d["message"] for d in report["diagnostics"]] and \
                all(NO_CONTRACT in d["message"] for d in report["diagnostics"]), diag.stdout
            # The slot's function passed on as a plain function pointer: the call site sees no
            # slot, and the call is rejected by its type.
            passed = HERE / "air-resolution-passed" / version
            for extra in ((), ("--model-registry", str(REGISTRY))):
                rejects(run(exe, passed, out, *translated, *extra),
                        "ioslot.callResolution: inst 3: " + NO_CONTRACT + ": the indirect callee has the function type")
            # The file slots: std's `operate` and `close` dispatch to the program's functions and the
            # environment's; std's streaming wrappers (`save`, `fetch`) translate over them.
            files = HERE / "air-file" / version
            result = run(exe, files, out, *translated, "--model-registry", str(REGISTRY), prefix="iofile.")
            assert result.returncode == 0, result.stderr
            text = out.read_text()
            assert "Zig.callMC (Halted_operate i5 p1) else Zig.callC (Zig.extCall (Ext.call0 i4 i5 p1))" in text
            assert "Zig.callMC (Halted_fileClose i8 i12) else Zig.callC (Zig.extCall (Ext.call1 i7 i8 i12))" in text
            assert all(f"def {name} [Ext]" in text for name in
                       ("Io_File_writeStreaming", "Io_File_writeStreamingAll", "Io_File_readStreaming"))
            # The futex slots: std's wrappers read the slot and call it through the environment, or
            # throw `.illegal` in a closed program, which has no function of the slots' type. In
            # 0.16.0 `Io.Condition.waitInner` also calls through `futexWait`, whose type comes first.
            arm = "call1" if version == "0.16.0" else "call0"
            for air, prefix, calls in (
                    ("air-futex", "sync.", (f"Ext.{arm} i7 i8 i9 i4)", f"Ext.{arm} i10 i11 i12 p2)")),
                    ("air-park", "iopark.", ("Ext.call0 i7 i8 i9 i4 p3)",))):
                air = HERE / air / version
                result = run(exe, air, out, *translated, "--model-registry", str(REGISTRY_FUTEX),
                             prefix=prefix)
                assert result.returncode == 0, result.stderr
                text = out.read_text()
                assert all(call in text for call in calls), calls
                result = run(exe, air, out, *translated, prefix=prefix)
                assert result.returncode == 0, result.stderr
                assert "Ext" not in out.read_text()
            checks += 12
    print(f"io-open: {checks} CLI checks passed")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("usage: test_cli.py <air2lean>")
    main(Path(sys.argv[1]).resolve())
