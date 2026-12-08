#!/usr/bin/env python3
"""Designated L09 mutants of the element-stride translation (`strided_mutants.py WORK VERSION`).

`WORK/VERSION/StridedMem/Gen.lean` is a translation of `air-strided/VERSION` (`strided.sh`
writes it). Each mutant changes one rule of its emitted storage encodings, elaborates the module
again and runs `StridedChecks.lean`, the native results, against it. A mutant is killed only
when the mutated module elaborates and `StridedChecks.lean` fails; a mutation that matches nothing or a
module that no longer elaborates is an error, never a kill. Run from the repository root with the
translator's Lean libraries built.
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

MUTANTS = {
    # The LLVM backend's bit-packed layout instead of the element stride for `u9` lanes.
    "stride_as_packed": (r"@Zig\.Vec\.stridedEnc \(BitVec 9\) \(Zig\.intEncExt \.little false 9\) 3 16",
                         "Zig.Vec.packedEnc 3 9 id id"),
    # A padded lane stored without its extension (LLVM ≤0.16's loose padding) at the stride.
    "stride_lane_loose": (r"\(Zig\.intEncExt \.little true 24\) 2 16",
                          "(inferInstance : Zig.Enc (BitVec 24)) 2 16"),
}


def lean(*args, env):
    return subprocess.run(["lake", "env", "lean", *args], cwd=ROOT, env=env,
                          capture_output=True, text=True)


def main():
    if len(sys.argv) != 3:
        raise SystemExit("usage: strided_mutants.py WORK VERSION")
    work = Path(sys.argv[1]).resolve() / sys.argv[2]
    gen = work / "StridedMem" / "Gen.lean"
    original = gen.read_text()
    env = dict(os.environ)
    env["LEAN_PATH"] = f"{work}:{ROOT / '.lake/build/lib/lean'}" + (
        f":{os.environ['LEAN_PATH']}" if os.environ.get("LEAN_PATH") else "")
    killed = []
    try:
        for name, (pattern, replacement) in MUTANTS.items():
            mutated, count = re.subn(pattern, replacement, original)
            if count == 0:
                raise SystemExit(f"strided_mutants: {name} matches nothing in {gen}")
            gen.write_text(mutated)
            built = lean("-R", str(work), "-o", str(gen.with_suffix(".olean")), str(gen), env=env)
            if built.returncode != 0:
                raise SystemExit(f"strided_mutants: {name} does not elaborate:\n{built.stdout}{built.stderr}")
            checked = lean("-R", str(HERE), str(HERE / "StridedChecks.lean"), env=env)
            if checked.returncode == 0:
                raise SystemExit(f"strided_mutants: {name} survived")
            if "StridedChecks.lean" not in checked.stdout + checked.stderr:
                raise SystemExit(f"strided_mutants: {name} failed outside StridedChecks.lean:\n{checked.stdout}{checked.stderr}")
            killed.append(name)
            print(f"strided_mutants: {name} killed")
    finally:
        gen.write_text(original)
        lean("-R", str(work), "-o", str(gen.with_suffix(".olean")), str(gen), env=env)
    log_kill("tests/roadmap/vector-layouts/strided_mutants.py", killed,
             "tests/roadmap/vector-layouts/strided.sh")


if __name__ == "__main__":
    main()
