#!/usr/bin/env python3
"""The registry of `host_imports.zig`: `--model-registry-template` output with the models of the two
host imports of premise ENV-04 (ZigLean/Env/Boxhub.lean). Any other import keeps an empty row, which
the translator refuses.

    fill_registry.py TEMPLATE OUT
"""
import json
from pathlib import Path
import sys

# symbol -> (declaration prefix of Zig.Env.Boxhub, the errors of its evidence, the pointer argument)
BINDINGS = {
    "extern:boxhub_log": ("log", ["illegal", "unspecified"], 1),
    "extern:boxhub_panic": ("panic", ["illegal", "unspecified", "trap"], 0),
}


def fill(template):
    """The registry: the rows of BINDINGS filled, every other row as the template has it."""
    for row in template["models"]:
        if row["symbol"] not in BINDINGS:
            continue
        name, errors, pointer = BINDINGS[row["symbol"]]
        row.update({
            "import": "ZigLean.Env.Boxhub", "implementation": f"Zig.Env.Boxhub.{name}",
            "contract": f"Zig.Env.Boxhub.{name}Contract", "trust": "proved",
            "proof": f"Zig.Env.Boxhub.{name}Evidence", "termination": "total", "errors": errors,
            "effects": "tracked", "dependencies": [],
            "footprint": {"reads": [pointer], "writes": []}, "pointer_width": "target"})
        row["extern"]["premise"] = "ENV-04"
    return template


if __name__ == "__main__":
    source, target = map(Path, sys.argv[1:])
    target.write_text(json.dumps(fill(json.loads(source.read_text())), indent=1) + "\n")
