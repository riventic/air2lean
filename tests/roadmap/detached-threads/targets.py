#!/usr/bin/env python3
"""C07: `Thread.detach` per Zig version and target (premise STD-03, README.md "Versions and targets").

`targets.py TRANSLATOR` translates the export of `detached.zig` of every version for Linux
without libc (`air`), Linux with libc (`air-libc`) and macOS (`air-macos`). An admitted export
gives the retained `Detached/Gen.lean`, apart from the profile header (its first line), so the
proof and the witnesses hold for each. Linux without libc on 0.15.2 and 0.14.1 is rejected with
its own diagnostic and no output, and so is an export that does not record `link_libc`.
"""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERSIONS = ("0.17.1", "0.16.0", "0.15.2", "0.14.1")
EXPORTS = ("air", "air-libc", "air-macos")
# The versions whose LinuxThreadImpl exits a detached thread with CHILD_CLEARTID set.
CLEAR_TID = ("0.15.2", "0.14.1")
GAP = ("model callee 'Thread.detach' is not qualified for this target with Zig {}: a detached "
       "thread of std's LinuxThreadImpl unmaps its own block and exits with CHILD_CLEARTID set")
HEADER = "-- air2lean-profile: "


class Admitted(AssertionError):
    """An export that must be rejected was translated."""


def translate(translator, air, out):
    done = subprocess.run([str(translator), str(air), "-o", str(out), "--namespace", "Detached",
                           "--prefix", "detached."], text=True, capture_output=True, check=False)
    return done.returncode, done.stderr


def body(path):
    header, rest = path.read_text(encoding="utf-8").split("\n", 1)
    assert header.startswith(HEADER), f"{path}: no profile header"
    return rest


def rejected(translator, air, version, out):
    rc, err = translate(translator, air, out)
    if rc == 0:
        raise Admitted(f"{air}: Thread.detach was admitted")
    assert GAP.format(version) in err, f"{air}: another diagnostic than the target's: {err}"
    assert not out.exists(), f"{air}: a rejected export wrote output"


def without_libc_fact(air, out):
    """A copy of the export AIR whose profile does not record `link_libc`."""
    out.mkdir()
    for path in sorted(air.glob("*.json")):
        document = json.loads(path.read_text(encoding="utf-8"))
        assert document["profile"].pop("link_libc") is True, f"{path}: link_libc is not true"
        (out / path.name).write_text(json.dumps(document), encoding="utf-8")
    return out


def check(translator):
    retained = body(HERE / "Detached/Gen.lean")
    with tempfile.TemporaryDirectory(prefix="air2lean-detach-targets-") as tmp:
        work = Path(tmp)
        for export in EXPORTS:
            for version in VERSIONS:
                air, out = HERE / export / version, work / f"{export}-{version}.lean"
                if export == "air" and version in CLEAR_TID:
                    rejected(translator, air, version, out)
                    continue
                rc, err = translate(translator, air, out)
                assert rc == 0, f"{air}: rejected: {err}"
                assert body(out) == retained, f"{air}: not the retained translation"
        for version in CLEAR_TID:
            unrecorded = without_libc_fact(HERE / "air-libc" / version, work / f"unrecorded-{version}")
            rejected(translator, unrecorded, version, work / f"unrecorded-{version}.lean")
    return len(EXPORTS) * len(VERSIONS) - len(CLEAR_TID), 2 * len(CLEAR_TID)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        raise SystemExit("usage: targets.py TRANSLATOR")
    print("detach targets: %d exports translated alike, %d rejected" % check(Path(sys.argv[1]).resolve()))
