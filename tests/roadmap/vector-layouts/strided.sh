#!/usr/bin/env bash
# L09 element-stride vector layout (tests/roadmap/vector-layouts/README.md §Element stride).
#
#   strided.sh [--native]
#
# The model's lines (ModelStrided.lean) equal the recorded probe outputs
# (stage2-x86_64-linux*.txt: the baseline CPU and three AVX CPUs; stage2-c-x86_64-linux.txt: the
# C backend). The committed AIR of c_mem.zig (air-c/<version>, the C backend) and of
# strided_mem.zig (air-strided/<version>, the
# self-hosted x86_64 backend), of strided_lanes.zig (air-strided-lanes/<version>: lane
# pointers), of strided_runtime.zig (air-strided-runtime/0.15.2: runtime-index lane stores) and of
# strided_avx.zig (air-strided-avx/<cpu>/<version>: the AVX CPUs) translates for every version,
# and the translated functions give the recorded native results
# (strided-{mem,lanes,runtime}-x86_64-linux.txt, strided-avx-x86_64-linux-<cpu>.txt,
# c-mem-x86_64-linux.txt; StridedChecks.lean, StridedLanesChecks.lean, StridedRuntimeChecks.lean,
# StridedAvx<Cpu>Checks.lean, CChecks.lean), which the designated mutants of strided_mutants.py
# fail; c_padded.zig (air-c-padded/0.17.1) is rejected. `--native`
# also builds probe_strided.zig and the fixtures' `_main.zig` programs with the self-hosted x86_64
# backend (and probe_strided.zig and c_mem_main.zig with the C backend) of each stock Zig compiler
# that is set (AIR2LEAN_ZIG_NATIVE_<major>_<minor>, for example
# AIR2LEAN_ZIG_NATIVE_0_16, or AIR2LEAN_ZIG_NATIVE for one compiler of any version), in Debug and
# ReleaseSafe, runs them (an x86_64-linux host, or a linux/amd64 container) and requires the
# recorded outputs byte for byte (strided_runtime_main.zig with Zig 0.15.2 only).
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/vector-layouts
python3 -B scripts/lean-deps.py --build "$here/ModelStrided.lean"
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
# Each recorded probe output with its CPU's vector features (ModelStrided.lean's arguments):
# the baseline CPU, sandybridge (AVX; Zig 0.14.1's `bool` rule needs AVX2), x86_64_v3 (AVX2) and
# x86_64_v4 (AVX-512F).
models=(
  "stage2-x86_64-linux.txt"
  "stage2-x86_64-linux-sandybridge.txt avx bool-avx"
  "stage2-x86_64-linux-sandybridge-0.14.1.txt avx"
  "stage2-x86_64-linux-x86_64_v3.txt avx bool-avx"
  "stage2-x86_64-linux-x86_64_v4.txt avx bool-avx avx512f"
  # The C backend (`-ofmt=c`): the array `[n]T`, a `bool` lane in a byte.
  "stage2-c-x86_64-linux.txt c"
)
for model in "${models[@]}"; do
  read -r observed features <<< "$model"
  # shellcheck disable=SC2086 # the features are separate arguments
  "${lean_cmd[@]}" --run "$here/ModelStrided.lean" "$here/$observed" $features
done
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-vector-strided.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B "$here/strided_mem_checks.py" all --check
base_path="$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# Each fixture: AIR directory, function prefix, namespace, checks file, versions.
fixtures=(
  "air-strided strided_mem. StridedMem StridedChecks.lean 0.17.1,0.16.0,0.15.2,0.14.1"
  "air-strided-lanes strided_lanes. StridedLanes StridedLanesChecks.lean 0.17.1,0.16.0,0.15.2,0.14.1"
  "air-strided-runtime strided_runtime. StridedRuntime StridedRuntimeChecks.lean 0.15.2"
  "air-strided-avx/sandybridge strided_avx. StridedAvx StridedAvxSandybridgeChecks.lean 0.17.1,0.16.0,0.15.2"
  "air-strided-avx/sandybridge strided_avx. StridedAvx StridedAvxSandybridge0141Checks.lean 0.14.1"
  "air-strided-avx/x86_64_v3 strided_avx. StridedAvx StridedAvxV3Checks.lean 0.17.1,0.14.1"
  "air-c c_mem. CMem CChecks.lean 0.17.1,0.16.0,0.15.2,0.14.1"
  # Last: strided_mutants.py's avx512_item_stride mutates the 0.17.1 StridedAvx translation this
  # row leaves in the work directory.
  "air-strided-avx/x86_64_v4 strided_avx. StridedAvx StridedAvxV4Checks.lean 0.17.1,0.16.0,0.15.2,0.14.1"
)
for fixture in "${fixtures[@]}"; do
  read -r dir prefix namespace checks versions <<< "$fixture"
  for version in ${versions//,/ }; do
    mkdir -p "$work/$version/$namespace"
    .lake/build/bin/air2lean "$here/$dir/$version" -o "$work/$version/$namespace/Gen.lean" \
      --namespace "$namespace" --prefix "$prefix" --allow-unqualified-build-mode
    LEAN_PATH="$work/$version:$base_path" "${lean_cmd[@]}" -R "$work/$version" \
      -o "$work/$version/$namespace/Gen.olean" "$work/$version/$namespace/Gen.lean"
    # Compiled and audited (axioms, sorry, kernel replay) against this version's translation.
    python3 -B scripts/theorem_universe.py gate "$here/$checks" --root "$here" \
      --lean-path "$work/$version" --output-dir "$work/universe/$dir/$version" \
      --replay-cache "$work/replay-cache.json"
  done
  echo "vector-layouts strided: translations of $dir ($versions) give the native results"
done
# 0.14.1's self-hosted backend has no runtime-index lane store (`ZigVersion.stridedStoreElem`):
# relabelled 0.14.1, the 0.15.2 export is rejected.
mkdir -p "$work/relabel-0.14.1"
python3 -B - "$here/air-strided-runtime/0.15.2" "$work/relabel-0.14.1" <<'EOF'
import json, pathlib, sys
for src in pathlib.Path(sys.argv[1]).glob("*.json"):
    doc = json.loads(src.read_text())
    doc["zig_version"] = doc["profile"]["zig_version"] = "0.14.1"
    (pathlib.Path(sys.argv[2]) / src.name).write_text(json.dumps(doc))
EOF
if .lake/build/bin/air2lean "$work/relabel-0.14.1" -o "$work/relabel.lean" --namespace R \
    --prefix strided_runtime. --allow-unqualified-build-mode 2> "$work/relabel.err"; then
  echo "error: a 0.14.1 stage2_x86_64 runtime-index lane store is accepted" >&2; exit 1
fi
grep -q "runtime-index vector lane store is outside the subset" "$work/relabel.err"
echo "vector-layouts strided: a 0.14.1 runtime-index lane store is rejected"
# The C backend: a vector of padded integer lanes in memory is rejected (its integer padding is
# not modelled, `Dialect.intPadding`), and so is every vector in memory of a build mode without a
# probe record (`Dialect.vectorLayoutUnprobed`): the c_mem.zig export relabelled ReleaseFast.
if .lake/build/bin/air2lean "$here/air-c-padded/0.17.1" -o "$work/c-padded.lean" --namespace P \
    --prefix c_padded. --allow-unqualified-build-mode 2> "$work/c-padded.err"; then
  echo "error: a C-backend vector of u9 lanes in memory is accepted" >&2; exit 1
fi
grep -q "an integer with padding bits in memory" "$work/c-padded.err"
mkdir -p "$work/relabel-fast"
python3 -B - "$here/air-c/0.17.1" "$work/relabel-fast" <<'EOF'
import json, pathlib, sys
for src in pathlib.Path(sys.argv[1]).glob("*.json"):
    doc = json.loads(src.read_text())
    doc["profile"]["build_mode"] = "ReleaseFast"
    (pathlib.Path(sys.argv[2]) / src.name).write_text(json.dumps(doc))
EOF
if .lake/build/bin/air2lean "$work/relabel-fast" -o "$work/relabel-fast.lean" --namespace F \
    --prefix c_mem. --allow-unqualified-build-mode 2> "$work/relabel-fast.err"; then
  echo "error: a ReleaseFast C-backend vector in memory is accepted" >&2; exit 1
fi
grep -q "a vector in memory with the C backend (stage2_c) is outside the subset" "$work/relabel-fast.err"
echo "vector-layouts strided: C-backend padded lanes and unprobed build modes are rejected"
# The designated mutants (another layout, lane encoding or lane cell at the stride) fail those
# results.
python3 -B "$here/strided_mutants.py" "$work"
if [ "${1:-}" = --native ]; then
  # shellcheck source=scripts/rosetta.sh
  source scripts/rosetta.sh
  ran=0
  for var in AIR2LEAN_ZIG_NATIVE AIR2LEAN_ZIG_NATIVE_0_17 AIR2LEAN_ZIG_NATIVE_0_16 \
      AIR2LEAN_ZIG_NATIVE_0_15 AIR2LEAN_ZIG_NATIVE_0_14; do
    zig=${!var:-}
    [ -n "$zig" ] || continue
    probes=(probe_strided:stage2-x86_64-linux strided_mem_main:strided-mem-x86_64-linux
      strided_lanes_main:strided-lanes-x86_64-linux)
    # Only 0.15.2's self-hosted backend has a runtime-index lane store (`vector_store_elem`).
    if [ "$("$zig" version)" = 0.15.2 ]; then
      probes+=(strided_runtime_main:strided-runtime-x86_64-linux)
    fi
    for mode in Debug ReleaseSafe; do
      for probe in "${probes[@]}"; do
        src=${probe%%:*} expected=${probe#*:}
        # shellcheck disable=SC2086 # the Rosetta link flags (scripts/rosetta.sh) are whitespace-separated
        "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -fno-llvm -fno-lld -O"$mode" \
          -target x86_64-linux -mcpu=baseline "$here/$src.zig" \
          -femit-bin="$work/$src-$var-$mode"
        "$work/$src-$var-$mode" 2> "$work/$src-$var-$mode.txt"
        cmp "$work/$src-$var-$mode.txt" "$here/$expected.txt"
      done
      # The probe at the AVX CPUs (Zig 0.14.1's sandybridge output: its `bool` rule needs AVX2).
      for cpu in sandybridge x86_64_v3 x86_64_v4; do
        expected=stage2-x86_64-linux-$cpu
        if [ "$cpu" = sandybridge ] && [ "$("$zig" version)" = 0.14.1 ]; then
          expected=$expected-0.14.1
        fi
        # shellcheck disable=SC2086 # the Rosetta link flags (scripts/rosetta.sh) are whitespace-separated
        "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -fno-llvm -fno-lld -O"$mode" \
          -target x86_64-linux -mcpu="$cpu" "$here/probe_strided.zig" \
          -femit-bin="$work/probe-$cpu-$var-$mode"
        "$work/probe-$cpu-$var-$mode" 2> "$work/probe-$cpu-$var-$mode.txt"
        cmp "$work/probe-$cpu-$var-$mode.txt" "$here/$expected.txt"
        expected=strided-avx-x86_64-linux-${expected#stage2-x86_64-linux-}
        # shellcheck disable=SC2086 # the Rosetta link flags (scripts/rosetta.sh) are whitespace-separated
        "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -fno-llvm -fno-lld -O"$mode" \
          -target x86_64-linux -mcpu="$cpu" "$here/strided_avx_main.zig" \
          -femit-bin="$work/avx-$cpu-$var-$mode"
        "$work/avx-$cpu-$var-$mode" 2> "$work/avx-$cpu-$var-$mode.txt"
        cmp "$work/avx-$cpu-$var-$mode.txt" "$here/$expected.txt"
      done
      # The C backend: the C file that `-ofmt=c` emits, compiled with the compiler's `zig cc`
      # and its `zig.h` (`lib/`), on x86_64-linux-musl.
      for probe in probe_strided:stage2-c-x86_64-linux c_mem_main:c-mem-x86_64-linux; do
        src=${probe%%:*} expected=${probe#*:}
        "$zig" build-exe -ofmt=c -lc -O"$mode" -target x86_64-linux-musl "$here/$src.zig" \
          -femit-bin="$work/c-$src-$var-$mode.c"
        "$zig" cc -target x86_64-linux-musl -O0 -w -fno-sanitize=undefined \
          -I "$(dirname -- "$zig")/lib" "$work/c-$src-$var-$mode.c" -o "$work/c-$src-$var-$mode"
        "$work/c-$src-$var-$mode" 2> "$work/c-$src-$var-$mode.txt"
        cmp "$work/c-$src-$var-$mode.txt" "$here/$expected.txt"
      done
      ran=1
    done
  done
  [ "$ran" = 1 ] || { echo "error: --native needs AIR2LEAN_ZIG_NATIVE or AIR2LEAN_ZIG_NATIVE_<major>_<minor>" >&2; exit 1; }
fi
echo "vector-layouts strided: ok"
