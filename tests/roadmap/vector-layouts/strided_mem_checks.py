#!/usr/bin/env python3
"""Write StridedChecks.lean: the results that `strided_mem_main.zig` printed natively
(`strided-mem-x86_64-linux.txt`, the self-hosted x86_64 backend), as kernel-checked runs of the
functions translated from `strided_mem.zig`'s AIR. `--check` compares with the committed file."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
OBSERVED = HERE / "strided-mem-x86_64-linux.txt"
# Outside `StridedMem/`: Lean resolves `StridedMem.Gen` in the first search-path entry that has a
# `StridedMem` directory, so the gate's compiled checks must not create one.
OUT = HERE / "StridedChecks.lean"

# Each function's parameter widths and signedness, in order, and its result width.
SIGNATURES = {
    "u9Image": ([(16, False)] * 3, 64),
    "i9Image": ([(16, True)] * 2, 32),
    "i24Image": ([(32, True)] * 2, 64),
    "u8Pair": ([(8, False)] * 2, 16),
    "u32Last": ([(32, False)], 32),
    "f80Image": ([(64, "f64")], 64),
    "bool70": ([(64, False), (8, False)], 64),
    "u24Load": ([(64, False)], 32),
    "fields": ([(16, False)] * 2, 64),
}


def arg(text, kind):
    width, signed = kind
    value = int(text)
    if signed == "f64":
        return f"(Zig.Float.ofBits ({value:#x} : BitVec 64))"
    if signed and value < 0:
        value += 1 << width
    return f"({value:#x} : BitVec {width})"


def checks():
    lines = [
        "import StridedMem.Gen",
        "",
        "/-! The results of `strided_mem_main.zig` on the self-hosted x86_64 backend",
        "(`strided-mem-x86_64-linux.txt`), as kernel-checked runs of the functions translated from",
        "`strided_mem.zig`'s AIR (`strided_mem_checks.py` writes this file). -/",
        "",
        "private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=",
        "  ((r.run {}).run.bind Except.toOption).map Prod.fst",
        "",
    ]
    for k, line in enumerate(OBSERVED.read_text().splitlines()):
        name, *fields = line.split()
        params, _ = SIGNATURES[name]
        if len(fields) != len(params) + 1:
            raise SystemExit(f"strided_mem_checks: malformed line {line!r}")
        args = " ".join(arg(t, kind) for t, kind in zip(fields, params))
        lines.append(f"theorem native_{k}_{name} : (memoryValue (StridedMem.{name} {args})).map "
                     f"BitVec.toNat = some {int(fields[-1])} := by")
        lines.append("  decide +kernel")
    return "\n".join(lines) + "\n"


def main():
    text = checks()
    if sys.argv[1:] == ["--check"]:
        if OUT.read_text() != text:
            raise SystemExit(f"{OUT} is stale: run {Path(__file__).name}")
        return
    if sys.argv[1:]:
        raise SystemExit("usage: strided_mem_checks.py [--check]")
    OUT.write_text(text)


if __name__ == "__main__":
    main()
