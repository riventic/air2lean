#!/usr/bin/env python3
"""Designated L09 mutants of the element-stride translations (`strided_mutants.py WORK`).

`WORK/VERSION/NAMESPACE/Gen.lean` is a translation of a fixture's AIR (`strided.sh` writes it).
Each mutant changes one rule of the emitted code (a storage encoding, a lane's cell), elaborates
the module again and runs the fixture's checks file, the native results, against it. A mutant is
killed only when the mutated module elaborates and the checks fail; a mutation that matches
nothing or a module that no longer elaborates is an error, never a kill. Run from the repository
root with the translator's Lean libraries built.
"""
from pathlib import Path
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "scripts"))
from mutation_kill_log import killed as log_kill  # noqa: E402

# name: (namespace, version, checks file, pattern, replacement)
MUTANTS = {
    # The LLVM backend's bit-packed layout instead of the element stride for `u9` lanes.
    "stride_as_packed": ("StridedMem", "0.17.1", "StridedChecks.lean",
                         r"@Zig\.Vec\.stridedEnc \(BitVec 9\) \(Zig\.intEncExt \.little false 9\) 3 16",
                         "Zig.Vec.packedEnc 3 9 id id"),
    # A padded lane stored without its extension (LLVM ≤0.16's loose padding) at the stride.
    "stride_lane_loose": ("StridedMem", "0.17.1", "StridedChecks.lean",
                          r"\(Zig\.intEncExt \.little true 24\) 2 16",
                          "(inferInstance : Zig.Enc (BitVec 24)) 2 16"),
    # Every access through a lane pointer at the vector's address (the pointer's value), without
    # the lane's cell offset `i * @sizeOf(T)`.
    "lane_cell_base": ("StridedLanes", "0.17.1", "StridedLanesChecks.lean",
                       r"\(([ip]\d+)\.add \d+\)", r"\1"),
    # A `u24` lane's cell at its 3 bytes of bits (a tight stride) instead of its 4-byte ABI size.
    "lane_cell_tight": ("StridedLanes", "0.17.1", "StridedLanesChecks.lean",
                        r"\(α := BitVec 24\) 4 \(([ip]\d+)\.add (\d+)\)",
                        lambda m: f"(α := BitVec 24) 1 ({m[1]}.add {int(m[2]) * 3 // 4})"),
    # A runtime-index `u9` lane store at the bit-packed lane's bits instead of its cell.
    "runtime_cell_packed": ("StridedRuntime", "0.15.2", "StridedRuntimeChecks.lean",
                            r"\(letI : Zig\.Enc \(BitVec 9\) := [^;]*; Zig\.storeCellAt \(α := BitVec 9\) 4 2 2 ",
                            "(Zig.storeLaneAt (α := BitVec 9) 4 5 2 "),
    # AVX-512F dropped from an array of vectors at `x86_64_v4`: the items 96 bytes apart (the
    # AVX size of an `f80`x5 or `bool`x520 vector) instead of 128. `strided.sh` writes the
    # `x86_64_v4` translation last into WORK/0.17.1/StridedAvx.
    "avx512_item_stride": ("StridedAvx", "0.17.1", "StridedAvxV4Checks.lean",
                           r"\.elem 128 ", ".elem 96 "),
    # The C backend's `u32`x3 vector padded to 16 bytes (the x86_64 backend's alignment) instead
    # of the array's 12 bytes at the lane's alignment 4.
    "c_array_padded": ("CMem", "0.17.1", "CChecks.lean",
                       r"(@Zig\.Vec\.stridedEnc \(BitVec 32\) \(.*?\) 3) 4\b", r"\1 16"),
    # The C backend's `bool` lanes bit-packed (the x86_64 backend's rule) instead of a byte each.
    "c_bool_packed": ("CMem", "0.17.1", "CChecks.lean",
                      r"@Zig\.Vec\.stridedEnc Bool \(inferInstance : Zig\.Enc Bool\) 5 1",
                      "Zig.Vec.x86BoolEnc 5 1"),
}


def lean(*args, env):
    return subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, env=env,
                          capture_output=True, text=True)


def main():
    if len(sys.argv) != 2:
        raise SystemExit("usage: strided_mutants.py WORK")
    work_root = Path(sys.argv[1]).resolve()
    killed = []
    for name, (namespace, version, checks, pattern, replacement) in MUTANTS.items():
        work = work_root / version
        gen = work / namespace / "Gen.lean"
        original = gen.read_text()
        env = dict(os.environ)
        env["LEAN_PATH"] = f"{work}:{ROOT / '.lake/build/lib/lean'}" + (
            f":{os.environ['LEAN_PATH']}" if os.environ.get("LEAN_PATH") else "")
        try:
            mutated, count = re.subn(pattern, replacement, original)
            if count == 0:
                raise SystemExit(f"strided_mutants: {name} matches nothing in {gen}")
            gen.write_text(mutated)
            built = lean("-R", str(work), "-o", str(gen.with_suffix(".olean")), str(gen), env=env)
            if built.returncode != 0:
                raise SystemExit(f"strided_mutants: {name} does not elaborate:\n{built.stdout}{built.stderr}")
            checked = lean("-R", str(HERE), str(HERE / checks), env=env)
            if checked.returncode == 0:
                raise SystemExit(f"strided_mutants: {name} survived")
            if checks not in checked.stdout + checked.stderr:
                raise SystemExit(f"strided_mutants: {name} failed outside {checks}:\n{checked.stdout}{checked.stderr}")
            killed.append(name)
            print(f"strided_mutants: {name} killed")
        finally:
            gen.write_text(original)
            lean("-R", str(work), "-o", str(gen.with_suffix(".olean")), str(gen), env=env)
    log_kill("tests/roadmap/vector-layouts/strided_mutants.py", killed,
             "tests/roadmap/vector-layouts/strided.sh")


if __name__ == "__main__":
    main()
