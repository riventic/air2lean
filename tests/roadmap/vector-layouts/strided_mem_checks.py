#!/usr/bin/env python3
"""Write the kernel-checked native results of the element-stride fixtures: the results that a
fixture's `<source>_main.zig` printed natively (the self-hosted x86_64 backend), as kernel-checked
runs of the functions translated from the fixture's AIR.

  strided_mem_checks.py [FIXTURE] [--check]

FIXTURE is `mem` (default: `strided_mem.zig`, `StridedChecks.lean`), `lanes` (`strided_lanes.zig`,
`StridedLanesChecks.lean`), `runtime` (`strided_runtime.zig`, `StridedRuntimeChecks.lean`),
`avx-<cpu>` (`strided_avx.zig` at an AVX CPU, `StridedAvx<Cpu>Checks.lean`), `c` (`c_mem.zig`, the
C backend, `CChecks.lean`), or `all`. `--check` compares with the committed file."""
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent

U16, I16, U32, I32, U64 = (16, False), (16, True), (32, False), (32, True), (64, False)
U8, BOOL, F64 = (8, False), (1, "bool"), (64, "f64")

# Each fixture: its source, the native output, the checks file (outside the namespace's directory:
# Lean resolves `<Namespace>.Gen` in the first search-path entry that has that directory, so the
# gate's compiled checks must not create one), the namespace, and each function's parameter kinds.
FIXTURES = {
    "mem": ("strided_mem", "strided-mem-x86_64-linux.txt", "StridedChecks.lean", "StridedMem", {
        "u9Image": [U16] * 3,
        "i9Image": [I16] * 2,
        "i24Image": [I32] * 2,
        "u8Pair": [U8] * 2,
        "u32Last": [U32],
        "f80Image": [F64],
        "bool70": [U64, U8],
        "u24Load": [U64],
        "fields": [U16] * 2,
    }),
    "lanes": ("strided_lanes", "strided-lanes-x86_64-linux.txt", "StridedLanesChecks.lean",
              "StridedLanes", {
        "u9Lanes": [U16] * 3,
        "i9Lanes": [I16] * 2,
        "i24Lanes": [I32] * 2,
        "u24Lanes": [U32] * 2,
        "u1Lanes": [U8] * 2,
        "u8Lanes": [U8] * 2,
        "i16Lanes": [I16] * 2,
        "u32Lanes": [U32] * 2,
        "u64Lanes": [U64] * 2,
        "u65Lanes": [U64] * 2,
        "u128Lanes": [U64] * 2,
        "f16Lanes": [U16] * 2,
        "f32Lanes": [U32] * 2,
        "f64Lanes": [U64] * 2,
        "f80Lanes": [F64] * 2,
        "f128Lanes": [F64] * 2,
        "bool5Lanes": [BOOL] * 2,
        "bool17Lanes": [BOOL] * 2,
        "bool40Lanes": [U64, BOOL],
        "globalLane": [U32],
    }),
    "runtime": ("strided_runtime", "strided-runtime-x86_64-linux.txt", "StridedRuntimeChecks.lean",
                "StridedRuntime", {
        "u9At": [U64, U16],
        "i24At": [U64, I32],
        "f80At": [U64, F64],
        "boolAt": [U64, BOOL],
    }),
    # The C backend's array layout (`c_mem.zig`, `air-c/<version>`).
    "c": ("c_mem", "c-mem-x86_64-linux.txt", "CChecks.lean", "CMem", {
        "u8Pair": [U8] * 2,
        "u32Second": [U32],
        "f80Image": [F64],
        "f64Second": [F64],
        "bool5Pair": [U8],
        "boolLoad": [U64],
        "u16Load": [U64],
        "fields": [U16] * 2,
    }),
}
# The backend whose native results each fixture's checks file holds.
BACKEND = {"c": "the C backend"}
# `strided_avx.zig` at each AVX CPU (its exports `air-strided-avx/<cpu>/<version>`): one native
# output per CPU, Zig 0.14.1 at `sandybridge` its own (its `bool` rule needs AVX2).
AVX_SIGNATURES = {
    "f80x5Second": [F64],
    "u64x5Second": [U64],
    "bool300Second": [U64],
    "bool520Second": [U64],
    "u64x5Lanes": [U64],
    "f80x5Lanes": [F64],
    "bool300Lanes": [U64],
}
for cpu, checks_name in (("sandybridge", "Sandybridge"), ("sandybridge-0.14.1", "Sandybridge0141"),
                         ("x86_64_v3", "V3"), ("x86_64_v4", "V4")):
    FIXTURES[f"avx-{cpu}"] = ("strided_avx", f"strided-avx-x86_64-linux-{cpu}.txt",
                              f"StridedAvx{checks_name}Checks.lean", "StridedAvx", AVX_SIGNATURES)


def arg(text, kind):
    width, signed = kind
    value = int(text)
    if signed == "f64":
        return f"(Zig.Float.ofBits ({value:#x} : BitVec 64))"
    if signed == "bool":
        return "true" if value else "false"
    if signed and value < 0:
        value += 1 << width
    return f"({value:#x} : BitVec {width})"


def checks(fixture):
    source, observed, _, namespace, signatures = FIXTURES[fixture]
    lines = [
        f"import {namespace}.Gen",
        "",
        f"/-! The results of `{source}_main.zig` on {BACKEND.get(fixture, 'the self-hosted x86_64 backend')}",
        f"(`{observed}`), as kernel-checked runs of the functions translated from",
        f"`{source}.zig`'s AIR (`strided_mem_checks.py` writes this file). -/",
        "",
        "/-- The result of `r` run from the program's start memory (its globals). -/",
        "private def memoryValue {α : Type} (r : Zig.MemM α) : Option α :=",
        f"  ((r.run ({namespace}.mem0 .fresh)).run.bind Except.toOption).map Prod.fst",
        "",
    ]
    for k, line in enumerate((HERE / observed).read_text().splitlines()):
        name, *fields = line.split()
        params = signatures[name]
        if len(fields) != len(params) + 1:
            raise SystemExit(f"strided_mem_checks: malformed line {line!r}")
        args = " ".join(arg(t, kind) for t, kind in zip(fields, params))
        lines.append(f"theorem native_{k}_{name} : (memoryValue ({namespace}.{name} {args})).map "
                     f"BitVec.toNat = some {int(fields[-1])} := by")
        lines.append("  decide +kernel")
    return "\n".join(lines) + "\n"


def main():
    args = sys.argv[1:]
    check = "--check" in args
    args = [a for a in args if a != "--check"]
    if len(args) > 1 or (args and args[0] not in (*FIXTURES, "all")):
        raise SystemExit(f"usage: strided_mem_checks.py [{'|'.join(FIXTURES)}|all] [--check]")
    fixtures = list(FIXTURES) if args == ["all"] else args or ["mem"]
    for fixture in fixtures:
        out = HERE / FIXTURES[fixture][2]
        text = checks(fixture)
        if check:
            if not out.is_file() or out.read_text() != text:
                raise SystemExit(f"{out} is stale: run {Path(__file__).name} {fixture}")
        else:
            out.write_text(text)


if __name__ == "__main__":
    main()
