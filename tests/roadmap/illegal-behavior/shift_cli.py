#!/usr/bin/env python3
"""CLI regression: shifts that no Zig source gives, as hand-made AIR (docs/illegal-behavior.md
row 14).

Each case edits a committed export of `shiftguard.zig` for every supported version:

* a signed count: `safe` (`(x << c) >> c` of a `u24`, both shifts with Sema's check) with the
  count type `i6`. Rejected. Before the checker had a rule for shifts, the translation was
  `Zig.lt true c 24`, then `pure (Zig.shl x c)`: a count of -1 passes the signed comparison and
  the model shifts by 63, a value, where the native shift is poison.
* a count wider than `Log2Int`: `unsafeOnly` (`x << c` without a check) as a `u32` by a `u8`.
  Rejected. It was `pure (Zig.shl x c)`, as for every power-of-two width: a value for a count
  of 40, natively poison. Also `safe` with a `u8` count.
* a late check: `mixedShr` with an instruction between its checked `>>` and the check of the
  count. The check does not guard that shift, which checks its count itself (`Zig.shrChk`).
* `<<|`: `unsafeOnly` with `shl_sat`. A `u8` count is accepted (`Zig.shlSat`), an `i6` one is
  rejected.

Never builds or invokes compilers.
"""
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
VERSIONS = ["0.17.1", "0.16.0", "0.15.2", "0.14.1"]
ARGS = ["--namespace", "ShiftGuard", "--prefix", "shiftguard."]


def translate(binary, name, doc):
    """The translator's result and output for the one function `doc`."""
    with tempfile.TemporaryDirectory(prefix="air2lean-shift-cli-") as d:
        air = Path(d) / "air"
        air.mkdir()
        (air / f"shiftguard.{name}.json").write_text(json.dumps(doc))
        out = Path(d) / "Gen.lean"
        out.write_text("sentinel\n")
        result = subprocess.run([str(binary), str(air), "-o", str(out), *ARGS], text=True,
                                capture_output=True, check=False, timeout=60)
        return result, out.read_text()


def unsigned(doc, bits):
    """The unsigned integer type of `bits` bits."""
    [ty] = [t for t in doc["types"] if t.get("k") == "int" and t["bits"] == bits and not t["signed"]]
    return ty


def signed_count(doc):
    """`i6`, the smallest signed type that holds the width 24 of the check's comparison."""
    unsigned(doc, 5).update(signed=True, bits=6)


def wide_count(doc):
    unsigned(doc, 5)["bits"] = 8


def wide_count_power_of_two(doc):
    """`u32` by `u8`: no check guards a shift of a power-of-two width."""
    unsigned(doc, 5)["bits"] = 8
    unsigned(doc, 24)["bits"] = 32


def saturating(doc):
    """The function's one `<<` as `<<|`."""
    [shl] = [inst for inst in doc["body"] if inst["tag"] == "shl"]
    shl["tag"] = "shl_sat"


def late_check(doc):
    """A second `>>` between the function's checked one and the check of the count."""
    body = doc["body"]
    [at] = [k for k, inst in enumerate(body) if inst["tag"] == "shr"]
    assert [inst["tag"] for inst in body[at + 1:at + 3]] == ["cmp_lt", "block"], body
    extra = copy.deepcopy(body[at])
    extra["id"] = 1 + max(ids(body))
    body.insert(at + 1, extra)


def ids(insts):
    for inst in insts:
        yield inst["id"]
        for key in ("body", "then", "else"):
            yield from ids(inst.get(key, []))


REJECTED = [
    ("safe", signed_count, "shift count must be an unsigned integer or integer vector"),
    ("safe", wide_count, "shift count must have the unsigned Log2Int width"),
    ("unsafeOnly", wide_count_power_of_two, "shift count must have the unsigned Log2Int width"),
]


def main():
    binary = Path(sys.argv[1] if len(sys.argv) > 1 else HERE.parents[2] / ".lake/build/bin/air2lean")
    checks = 0
    for version in VERSIONS:
        def load(name):
            return json.loads((HERE / "shift-air" / version / f"shiftguard.{name}.json").read_text())

        for name, edit, message in REJECTED:
            doc = load(name)
            result, gen = translate(binary, name, doc)
            assert result.returncode == 0, (version, name, result.stderr)
            edit(doc)
            result, gen = translate(binary, name, doc)
            assert result.returncode == 1, (version, edit.__name__, result.returncode, gen)
            assert message in result.stderr, (version, edit.__name__, result.stderr)
            assert gen == "sentinel\n", "a rejected input replaced the output"
            checks += 1

        # `<<|` takes an unsigned count of any width (`Zig.shlSat` saturates), never a signed one.
        doc = load("unsafeOnly")
        saturating(doc)
        wide_count(doc)
        result, gen = translate(binary, "unsafeOnly", doc)
        assert result.returncode == 0 and "Zig.shlSat false " in gen, (version, result.stderr, gen)
        doc = load("unsafeOnly")
        saturating(doc)
        signed_count(doc)
        result, gen = translate(binary, "unsafeOnly", doc)
        assert result.returncode == 1 and REJECTED[0][2] in result.stderr, (version, result.stderr)
        checks += 2

        # `mixedShr`: the `>>` of the scope without safety checks its count, the other one is
        # guarded by the check that follows it.
        doc = load("mixedShr")
        result, gen = translate(binary, "mixedShr", doc)
        assert result.returncode == 0, (version, result.stderr)
        assert (gen.count("Zig.shrChk "), gen.count("Zig.shr ")) == (1, 1), (version, gen)
        late_check(doc)
        result, gen = translate(binary, "mixedShr", doc)
        assert result.returncode == 0, (version, result.stderr)
        # Only the inserted `>>` is next to the check now.
        assert (gen.count("Zig.shrChk "), gen.count("Zig.shr ")) == (2, 1), (version, gen)
        assert gen.rindex("Zig.shrChk ") < gen.index("Zig.shr "), (version, gen)
        checks += 2
    print(f"shift CLI regression: {checks} checks passed")


if __name__ == "__main__":
    main()
