#!/usr/bin/env python3
"""Undefined constants in values that the translation cannot carry as bytes (rejected.zig): the translation
stops with the reason, and the diagnostics have it as `CONSTANT_FAILURE`, for every Zig version."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
RULE = "is outside the subset (`undefined` is never read as a default"
WHOLE = "that some use needs as a whole value"
ROOTS = {"computed": f"a block's result {WHOLE}", "tested": f"a block's result {WHOLE}"}


def main():
    binary = Path(sys.argv[1]).resolve()
    checks = 0
    for export in sorted((HERE / "air-rejected").iterdir()):
        for root, reason in ROOTS.items():
            with tempfile.TemporaryDirectory(prefix="air2lean-undef-values-") as d:
                air = Path(d) / "air"
                air.mkdir()
                name = f"rejected.{root}.json"
                (air / name).write_bytes((export / name).read_bytes())
                out = Path(d) / "Gen.lean"
                result = subprocess.run([str(binary), str(air), "-o", str(out), "--namespace", "N"],
                                        text=True, capture_output=True, check=False, timeout=120)
                assert result.returncode == 1 and not out.exists(), (export.name, root, result.stderr)
                assert reason in result.stderr and RULE in result.stderr, (export.name, root, result.stderr)
                report = subprocess.run([str(binary), "--diagnostics-json", str(air)],
                                        text=True, capture_output=True, check=False, timeout=120)
                hits = [e for e in json.loads(report.stdout)["diagnostics"] if reason in e["message"]]
                assert hits and all(e["code"] == "CONSTANT_FAILURE" for e in hits), (root, report.stdout)
                checks += 1
    print(f"undef-values: {checks} rejected roots")


if __name__ == "__main__":
    main()
