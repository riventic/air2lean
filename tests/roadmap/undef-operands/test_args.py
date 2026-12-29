#!/usr/bin/env python3
"""`undefined` call arguments (args.zig), for a root-built translator: the rule is per program, so
each case translates a root of an export with the functions it reaches.

* `arg*`, all value kinds: `Zig.undefArg` is passed (`Zig.undefPtr` for a pointer). With
  `--emit DIR`, their translation is written to DIR/args/<version>/UndefArgs/Gen.lean
  (check.sh evaluates it).
* `reads*`: a function that the call can reach may read the argument. Where each reached function returns,
  stores or passes it on, or decodes it, it is `Zig.Bytes` with undefined bytes (../undef-values), and
  DIR/reads/<version>/UndefArgs/Gen.lean is their translation. Where one computes with the parameter itself:
  rejected, naming it.
* A callee that is not translated (an extern function, or none in the program): rejected.
* `ptrBit`: an observed pointer is `Zig.undefPtr`, whose address is `.unspecified` (the `#guard`
  of EvalArgs.lean).
* `undef*` of observe.zig: `--emit DIR` writes DIR/observe/<version>/UndefObserve/Gen.lean, which
  check.sh evaluates. Its null tests are `Zig.optPtrIsSome`/`optPtrIsNull`, never the test of the
  option.
* words.zig: `--emit DIR` writes DIR/words/<export>/UndefWords/Gen.lean, which check.sh evaluates.
"""
import argparse
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RULE = "is outside the subset (`undefined` is never read as a default"
# Each rejected root: the argument and the function that may read it.
READERS = {"readsIndirect": "argument 0 that 'args.sum' may read"}
# The roots whose argument is carried as bytes, and the function that gets it.
CARRIED = {"readsValue": "value", "readsIf": "valueIf", "readsStore": "keep", "readsLater": "valueLater",
           "readsThrough": "valueThrough", "readsAddress": "addressOf"}


def references(node):
    if isinstance(node, dict):
        if isinstance(node.get("func"), str):
            yield node["func"]
        for value in node.values():
            yield from references(value)
    elif isinstance(node, list):
        for value in node:
            yield from references(value)


def closure(documents, roots, prefix="args."):
    reached, pending = {}, [prefix + r for r in roots]
    while pending:
        name = pending.pop()
        if name in documents and name not in reached:
            reached[name] = documents[name]
            pending.extend(references(documents[name]))
    return reached


def run(binary, documents, directory, namespace="UndefArgs", prefix="args."):
    air = directory / "air"
    air.mkdir()
    for name, document in documents.items():
        (air / f"{name}.json").write_text(json.dumps(document))
    out = directory / "Gen.lean"
    result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", namespace,
                             "--prefix", prefix], text=True, capture_output=True, check=False, timeout=120)
    report = subprocess.run([str(binary), "--diagnostics-json", str(air)],
                            text=True, capture_output=True, check=False, timeout=120)
    return result, out, json.loads(report.stdout)


def accept(binary, documents, *names):
    with tempfile.TemporaryDirectory(prefix="air2lean-undef-args-") as d:
        result, out, report = run(binary, documents, Path(d), *names)
        assert result.returncode == 0, result.stderr
        assert report["status"] == "checked", report
        return out.read_text()


def reject(binary, documents, marker, stderr=None):
    """Rejected with `marker` in the diagnostics; the translation's message is `stderr` or the same."""
    with tempfile.TemporaryDirectory(prefix="air2lean-undef-args-") as d:
        result, out, report = run(binary, documents, Path(d))
        assert result.returncode == 1 and not out.exists(), (marker, result.stderr)
        assert (stderr or marker) in result.stderr, (marker, result.stderr)
        hits = [e for e in report["diagnostics"] if marker in e["message"]]
        assert hits and all(RULE in e["message"] and e["code"] == "CONSTANT_FAILURE" and e["category"] == "unsupported_semantics"
                            for e in hits), (marker, report)
    return 1


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("binary", type=Path)
    parser.add_argument("--emit", type=Path)
    options = parser.parse_args()
    binary, checks = options.binary, 0
    for export in sorted((HERE / "air-args").iterdir()):
        documents = {p.stem: json.loads(p.read_text()) for p in export.glob("*.json")}
        roots = sorted(n.removeprefix("args.") for n in documents if n.startswith("args.arg"))
        assert len(roots) == 22, roots
        text = accept(binary, closure(documents, roots))
        # One argument per root and per arm of the two indirect calls (24). A `*u32` is
        # `Zig.undefPtr` (`argPointer`, the two arms of `argIndirectPtr`).
        # `passed` and `around` pass their parameter on.
        assert text.count("Zig.undefArg") == 21, (export.name, text.count("Zig.undefArg"))
        assert text.count("Zig.undefPtr") >= 3
        checks += 1
        for root, marker in READERS.items():
            checks += reject(binary, closure(documents, [root]), marker)
        for root, callee in CARRIED.items():
            text = accept(binary, closure(documents, [root]))
            assert f"def {callee} (p0 : Zig.Bytes (BitVec 64))" in text, (export.name, root)
            assert f"{callee} (Zig.writeBytes " in text and "(Array.replicate 8 .undef)" in text, (export.name, root)
            checks += 1
        # The callee without AIR, and as an extern function.
        alone = closure(documents, ["argInt"])
        del alone["args.int"]
        checks += reject(binary, alone, "argument 0 of a call that can run code that is not translated",
                         stderr="the callee 'args.int' has no AIR file")
        assert "Zig.undefPtr" in accept(binary, closure(documents, ["ptrBit"]))
        checks += 1
        if options.emit:
            gen = options.emit / "args" / export.name / "UndefArgs" / "Gen.lean"
            gen.parent.mkdir(parents=True)
            gen.write_text(accept(binary, closure(documents, [*roots, "ptrBit"])))
            gen = options.emit / "reads" / export.name / "UndefArgs" / "Gen.lean"
            gen.parent.mkdir(parents=True)
            gen.write_text(accept(binary, closure(documents, list(CARRIED))))
    for export in sorted((HERE / "air-observe").iterdir()):
        documents = {p.stem: json.loads(p.read_text()) for p in export.glob("*.json")}
        roots = sorted(n.removeprefix("observe.") for n in documents if n.startswith(("observe.undef", "observe.real")))
        assert len(roots) == 32, roots
        text = accept(binary, closure(documents, roots, "observe."), "UndefObserve", "observe.")
        assert ".isSome)" not in text and ".isNone)" not in text, export.name
        assert "Zig.optPtrIsSome" in text and "Zig.optPtrIsNull" in text, export.name
        checks += 1
        if options.emit:
            gen = options.emit / "observe" / export.name / "UndefObserve" / "Gen.lean"
            gen.parent.mkdir(parents=True)
            gen.write_text(text)
    # Every operand position of an `undefined` pointer (words.zig), at both pointer widths.
    for directory in ("air-words", "air-words-wasm32"):
        for export in sorted((HERE / directory).iterdir()):
            documents = {p.stem: json.loads(p.read_text()) for p in export.glob("*.json")}
            text = accept(binary, documents, "UndefWords", "words.")
            checks += 1
            if options.emit:
                gen = options.emit / "words" / f"{directory}-{export.name}" / "UndefWords" / "Gen.lean"
                gen.parent.mkdir(parents=True)
                gen.write_text(text)
    print(f"{checks} undefined-argument CLI checks passed")


if __name__ == "__main__":
    sys.exit(main())
