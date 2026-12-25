#!/usr/bin/env python3
"""The rows of slice_fields.zig in the model, and mutants of the offsets of constant pointers.

`slice_mutants.py rows TRANSLATOR AIR DIR` translates the export AIR into DIR and writes the rows of
its roots (SliceRows.lean) to DIR/rows.txt. `slice_mutants.py mutants TRANSLATOR WORK` changes the
offsets in committed exports and requires that each change is found:

- `slice-len-at-8`: the exporter's constant until 2026-12-25 on wasm32: the `len` of a slice is 8
  bytes after its start. The translator recomputes the offset from the projections and rejects it.
- `slice-len-at-8-unlisted`: the same without the `projections` table, as the old exporter wrote it:
  the translator rejects an offset that nothing explains.
- `slice-len-at-8-hidden`: the same, with a table that claims a plain byte offset, which the
  translator has to believe. The rows differ from the native ones (expected-slices-32.txt).
- `projection-offset-shifted`: one byte less (at offset 0 more) for each projected constant of
  const_bases.zig and union_bases.zig (fields, optional, error-union and union payloads); the
  translator rejects each.
"""
import copy
import json
from pathlib import Path
import re
import subprocess
import sys

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from lean_mutant import run  # noqa: E402
from mutation_kill_log import killed  # noqa: E402

WASM = HERE / "air-slices/0.17.1/wasm32-wasi"
MISMATCH = "but its projections give offset"
UNLISTED = "has no `projections` entry"


def translate(translator, air, gen):
    return subprocess.run([translator, air, "-o", gen, "--namespace", "Slices", "--prefix", "slice_fields.",
                           "--allow-unqualified-build-mode"], text=True, capture_output=True, check=False)


def rows(translator, air, target):
    (target / "Slices").mkdir(parents=True)
    gen = target / "Slices/Gen.lean"
    done = translate(translator, air, gen)
    if done.returncode != 0:
        raise SystemExit(f"{air}: {done.stderr}")
    roots = re.findall(r"^pub export fn (\w+)\(\) u32 \{$", (HERE / "slice_fields.zig").read_text(), re.M)
    names = ", ".join(f'("{r}", Slices.{r})' for r in roots)
    (target / "Run.lean").write_text((HERE / "SliceRows.lean").read_text() +
                                     f"\ndef main : IO Unit := printRows [{names}] (Slices.mem0 .fresh)\n")
    for args in (["-R", target, "-o", target / "Slices/Gen.olean", gen], ["--run", target / "Run.lean"]):
        code, out = run(args, target)
        if code != 0:
            raise SystemExit(f"{air}: {out[-4000:]}")
    (target / "rows.txt").write_text(out)
    return out


def constants(value):
    """Every pointer constant into a global."""
    if isinstance(value, dict):
        if isinstance(value.get("ptr"), dict) and "global" in value["ptr"]:
            yield value["ptr"]
        for child in value.values():
            yield from constants(child)
    elif isinstance(value, list):
        for child in value:
            yield from constants(child)


def move(document, shift):
    """Move each constant and its `projections` entry by `shift(entry)` bytes; the number moved."""
    moves = {(p["global"], p["off"]): shift(p) for p in document.get("projections", [])}
    for place in [*constants(document), *document.get("projections", [])]:
        place["off"] += moves.get((place["global"], place["off"]), 0)
    return sum(1 for by in moves.values() if by)


def len_at_8(document):
    """The offsets with a slice's `len` at 8 on a 32-bit target."""
    def is_len(step):
        ty = document["types"][step["ty"]]
        return ty["k"] == "ptr" and step.get("field") == 1
    return move(document, lambda p: 4 * sum(map(is_len, p["path"])))


def write(directory, documents):
    directory.mkdir(parents=True)
    for name, document in documents.items():
        (directory / name).write_text(json.dumps(document))
    return directory


def load(directory):
    return {p.name: json.loads(p.read_text()) for p in sorted(directory.glob("*.json"))}


def expect_rejection(translator, name, air, message, gen):
    done = translate(translator, air, gen)
    if done.returncode == 0 or message not in done.stderr:
        raise SystemExit(f"{name}: SURVIVED ({air}): {done.stderr or 'translated'}")


def mutants(translator, work):
    def done(name, what):
        killed("tests/roadmap/const-bases/slice_mutants.py", name, "tests/roadmap/const-bases/check.sh")
        print(f"{name}: killed ({what})")

    gen = work / "Mutant.lean"
    original = load(WASM)
    moved = copy.deepcopy(original)
    wrong = {name for name, document in moved.items() if len_at_8(document)}
    assert len(wrong) >= 10, wrong
    unlisted, hidden = copy.deepcopy(moved), copy.deepcopy(moved)
    for document in unlisted.values():
        document.pop("projections", None)
    for document in hidden.values():
        for p in document.get("projections", []):
            p["path"], p["tail"] = [], p["off"]

    for name, documents, message in (("slice-len-at-8", moved, MISMATCH),
                                     ("slice-len-at-8-unlisted", unlisted, UNLISTED)):
        for file in sorted(wrong):
            air = write(work / name / file, {file: documents[file]})
            expect_rejection(translator, name, air, message, gen)
        done(name, f"{len(wrong)} functions rejected")

    name = "slice-len-at-8-hidden"
    found = rows(translator, write(work / name / "air", hidden), work / name / "lean").splitlines()
    native = (HERE / "expected-slices-32.txt").read_text().splitlines()
    if "itemLen 7" not in found or "itemLen 3" not in native:
        raise SystemExit(f"{name}: SURVIVED: {found}")
    done(name, f"{len(set(native) - set(found))} rows differ, itemLen 7 instead of 3")

    name, count = "projection-offset-shifted", 0
    for source in (HERE / "air-fresh/0.17.1", ROOT / "tests/roadmap/union-bases/air/0.17.1"):
        for file, document in load(source).items():
            for k, entry in enumerate(document.get("projections", [])):
                if not entry["path"]:
                    continue
                mutant = copy.deepcopy(document)
                target = (entry["global"], entry["off"])
                by = -1 if entry["off"] else 1  # still inside the global
                assert move(mutant, lambda p: by * ((p["global"], p["off"]) == target)) == 1
                air = write(work / name / f"{file}-{k}", {file: mutant})
                expect_rejection(translator, name, air, MISMATCH, gen)
                count += 1
    assert count >= 15, count
    done(name, f"{count} constants rejected")


if __name__ == "__main__":
    if len(sys.argv) == 5 and sys.argv[1] == "rows":
        rows(sys.argv[2], sys.argv[3], Path(sys.argv[4]))
    elif len(sys.argv) == 4 and sys.argv[1] == "mutants":
        mutants(sys.argv[2], Path(sys.argv[3]))
    else:
        raise SystemExit(__doc__)
