#!/usr/bin/env python3
"""The registry of `registry_width.zig`: `--model-registry-template` output with the width families of
FillModel.lean. The template gives every row the target's signature and, on a 32-bit target, the
field `pointer_width`; the same declarations serve every target.

    fill_registry.py TEMPLATE OUT
"""
import json
from pathlib import Path
import sys

# symbol -> the declarations of FillModel.lean: implementation, contract, evidence
BINDINGS = {
    "extern:fill_bytes": ("fillBytes", "fillBytesContract", "fillBytesEvidence"),
    "filler.fill": ("fillSlice", "fillSliceContract", "fillSliceEvidence"),
}


def fill(template):
    """The registry: a row for every template entry, and an error for one that BINDINGS lacks."""
    for row in template["models"]:
        implementation, contract, proof = BINDINGS[row["symbol"]]
        row.update({
            "import": "FillModel", "implementation": f"FillModel.{implementation}",
            "contract": f"FillModel.{contract}", "trust": "proved", "proof": f"FillModel.{proof}",
            "termination": "total", "errors": ["illegal"], "effects": "tracked",
            "dependencies": [], "footprint": {"reads": [], "writes": [0]},
            "pointer_width": "target"})
        if "extern" in row:
            row["extern"]["premise"] = "EXT-03"
    return template


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:])
    target.write_text(json.dumps(fill(json.loads(source.read_text())), indent=1) + "\n")
