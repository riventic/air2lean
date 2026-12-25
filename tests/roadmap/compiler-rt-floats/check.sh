#!/usr/bin/env bash
# Q02: compiler_rt's software float routines (docs/floats.md, `--float-semantics compiler-rt`):
# RtFloats.lean, the kernel check of the model on the retained native rows of every Zig version, is
# rendered from them and passes; every mutant of mutations.py fails it. Runs no Zig;
# `rt_floats.py native ZIG` repeats the native rows.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
dir=tests/roadmap/compiler-rt-floats
python3 -B scripts/lean-deps.py --build tests/roadmap/compiler-rt-floats
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
python3 -B "$dir/rt_floats.py" lean
"${lean_cmd[@]}" "$dir/RtFloats.lean"
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py"
echo 'compiler-rt-floats native rows and mutant gates passed'
