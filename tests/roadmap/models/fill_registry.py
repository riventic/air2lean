#!/usr/bin/env python3
"""A model registry from an `air2lean --model-registry-template` output and the rows of a bindings file.

The template gives each row its target's signature and profile; BINDINGS, a registry without those
fields, gives the declarations and the premise, and serves every version and target of a fixture.
assurance/premises.json names it, so the premise index reads what the translation binds. An entry
without a row stays empty, and the translator refuses it.

    fill_registry.py BINDINGS TEMPLATE OUT
"""
import json
from pathlib import Path
import sys


def fill(bindings, template):
    rows = {row["symbol"]: row for row in bindings["models"]}
    for entry in template["models"]:
        row = dict(rows.get(entry["symbol"], {}))
        if "extern" in row:
            row["extern"] = {**entry["extern"], **row["extern"]}
        entry.update(row)
    return template


if __name__ == "__main__":
    bindings, source, target = map(Path, sys.argv[1:])
    registry = fill(json.loads(bindings.read_text()), json.loads(source.read_text()))
    target.write_text(json.dumps(registry, indent=1) + "\n")
