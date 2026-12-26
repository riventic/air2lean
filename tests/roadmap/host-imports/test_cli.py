#!/usr/bin/env python3
"""The registry rows of the two host imports of ENV-04 through the CLI, and the calls that stay
rejected: a third import, and CPython's C API (docs/env-boundaries.md). Needs the committed AIR; runs
no Lean.
Usage: test_cli.py <air2lean>."""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "models"))
from fill_registry import fill  # noqa: E402

BINDINGS = json.loads((HERE / "bindings.json").read_text())
SYMBOLS = {row["symbol"] for row in BINDINGS["models"]}
VERSIONS = ("0.17.1", "0.16.0", "0.15.2", "0.14.1")


def air2lean(exe, air, *flags):
    return subprocess.run([exe, *map(str, flags), str(HERE / "air" / air)], capture_output=True,
                          text=True, timeout=120, check=False)


def template(exe, tmp, air):
    out = Path(tmp) / "template.json"
    done = air2lean(exe, air, "-o", out, "--namespace", "T", "--model-registry-template")
    assert done.returncode == 0, done.stderr
    return json.loads(out.read_text())


def translate(exe, tmp, air, registry=None):
    out, flags = Path(tmp) / "Out.lean", []
    if registry is not None:
        path = Path(tmp) / "registry.json"
        path.write_text(json.dumps(registry))
        flags = ["--model-registry", path]
    done = air2lean(exe, air, "-o", out, "--namespace", "T", *flags)
    return done, out.read_text() if done.returncode == 0 else ""


def unbound(exe, air):
    """The extern functions that the program's own findings name, and their messages."""
    report = air2lean(exe, air, "--diagnostics-json")
    found = [d for d in json.loads(report.stdout)["diagnostics"] if d["code"] == "CALLEE_EXTERN_UNBOUND"]
    assert report.returncode == 1 and found, (air, report.stdout)
    return {d["message"].split("extern function '")[1].split("'")[0]: d["message"] for d in found}


def binding_cases(exe, tmp, version):
    """Both imports bind at 32 bits under ENV-04, and nothing binds without its row."""
    air = f"{version}/wasm32"
    rows = fill(BINDINGS, template(exe, tmp, air))
    assert {m["symbol"] for m in rows["models"]} == SYMBOLS, rows["models"]
    done, text = translate(exe, tmp, air, rows)
    assert done.returncode == 0, done.stderr
    for name in ("log", "logContract", "logEvidence", "panic", "panicContract", "panicEvidence"):
        assert f"(_root_.Zig.Env.Boxhub.{name} Zig.PtrWidth.w32)" in text, (air, name)
    assert '"premise":"ENV-04"' in text and "PtrWidth.w64" not in text, air
    assert set(unbound(exe, air)) == {"boxhub_log", "boxhub_panic"}, air
    for symbol in SYMBOLS:
        # Without its row, the other import's row does not bind it.
        one = {**rows, "models": [m for m in rows["models"] if m["symbol"] != symbol]}
        done, _ = translate(exe, tmp, air, one)
        name = symbol.removeprefix("extern:")
        assert done.returncode == 1 and "CALLEE_EXTERN_UNBOUND" in done.stderr and \
            name in done.stderr, (air, symbol, done.stderr)
        # The import comes from the module `env`.
        other = copy.deepcopy(rows)
        next(m for m in other["models"] if m["symbol"] == symbol)["extern"]["library"] = "wasi"
        done, _ = translate(exe, tmp, air, other)
        assert done.returncode == 1 and "library" in done.stderr, (air, symbol, done.stderr)


def rule_import_cases(exe, tmp, version):
    """A third import stays unbound beside a bound one, and its empty row is no registry."""
    air = f"{version}/rule-import"
    assert set(unbound(exe, air)) == {"boxhub_log", "boxhub_rule_decide"}, air
    rows = fill(BINDINGS, template(exe, tmp, air))
    done, _ = translate(exe, tmp, air, rows)
    assert done.returncode == 1, "the empty row of boxhub_rule_decide was accepted"
    rows["models"] = [m for m in rows["models"] if m["symbol"] in SYMBOLS]
    assert [m["symbol"] for m in rows["models"]] == ["extern:boxhub_log"], rows["models"]
    done, _ = translate(exe, tmp, air, rows)
    assert done.returncode == 1 and "CALLEE_EXTERN_UNBOUND" in done.stderr and \
        "boxhub_rule_decide" in done.stderr and "'boxhub_log'" not in done.stderr, done.stderr


def python_call_cases(exe, tmp, version):
    """CPython's C API is outside the boundary: each function is rejected, a variadic one as such."""
    air = f"{version}/python-call"
    found = unbound(exe, air)
    assert set(found) == {"Py_DecRef", "PyErr_Format"}, (air, found)
    assert "variadic" in found["PyErr_Format"] and "no registry model" in found["Py_DecRef"], found
    done, _ = translate(exe, tmp, air)
    assert done.returncode == 1 and "CALLEE_EXTERN_UNBOUND" in done.stderr, done.stderr


def main(exe):
    with tempfile.TemporaryDirectory() as tmp:
        for version in VERSIONS:
            binding_cases(exe, tmp, version)
            rule_import_cases(exe, tmp, version)
            python_call_cases(exe, tmp, version)
    print(f"host-imports cli: {len(VERSIONS)} versions, two imports bound, every other call rejected")


if __name__ == "__main__":
    main(sys.argv[1])
