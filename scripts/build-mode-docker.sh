#!/usr/bin/env bash
# Native x86_64-linux differential run of one (optimize mode, backend) pair in the pinned
# linux/amd64 local-CI image (emulated on an arm64 host), with its existing cache volumes.
# Stock Zig, the Lean model side and the comparison all run inside the container, so the
# float model's reference host (Linux x86_64) applies. Writes the differential summary and cases
# next to the requested output directory (docs/build-modes.md).
#
# The native side (harnesses, the libm archive) is cross-compiled on the host for
# x86_64-linux by the host's stock Zig of the same version (`scripts/cas.py host-zig`; with
# AIR2LEAN_CAS_DIR set, through the shared cache) and only run in the container, so no compiler
# runs emulated (`diff.sh --build-only`, AIR2LEAN_DIFF_PREBUILT). AIR2LEAN_BUILD_MODE_CROSS=0 builds
# inside the container instead; both build with `-target x86_64-linux`. zig.sha256 names the
# compiler that built the binaries.
#
# usage: scripts/build-mode-docker.sh <version> <Debug|ReleaseSafe|ReleaseFast|ReleaseSmall> \
#          <llvm|stage2_x86_64> <output-dir> ["<examples>"]
# Run it under scripts/build-guard.py (AIR2LEAN_BUILD_LOCK) like every other Zig/Docker workload.
set -euo pipefail

if [ "${1:-}" = --inside ]; then
  shift
  version=$1 optimize=$2 backend=$3 examples=$4
  mkdir -p /artifacts /work
  cd /work
  tar -xf /snapshot/source.tar -C /work
  # This target's committed translations of <version>, as scripts/build-mode-native.sh tests them.
  python3 -B scripts/check-tree.py host-goldens "$version" | while IFS='=' read -r module source; do
    cp "$source" "$module"
  done
  # A stage2_x86_64 run builds the backend's own translations (scripts/run-translations.py).
  if [ -d /snapshot/replace ]; then cp -R /snapshot/replace/. /work/; fi
  # Serialize the existing shared tool volume, including its first pinned install.
  exec 7>/cache/local-ci.lock
  flock -n 7 || { echo 'error: another build-mode run owns the tool cache' >&2; exit 1; }
  # Match local-CI's root-then-diff lock order on the same shared Lake volumes.
  exec 9>/work/.lake/local-ci.lock
  flock -n 9 || { echo 'error: another local CI run owns the root cache' >&2; exit 1; }
  exec 8>/work/tests/diff/.lake/local-ci.lock
  flock -n 8 || { echo 'error: another local CI run owns the diff cache' >&2; exit 1; }
  source scripts/linux-ci-tools.sh
  air2lean_linux_ci_elan
  host_zig=$(air2lean_linux_ci_host_zig "$version")
  export LEAN_NUM_THREADS=2
  export ZIG_GLOBAL_CACHE_DIR=/cache/zig-global
  zig=$host_zig/zig
  [ -x "$zig" ] || { echo "error: pinned stock zig is not executable: $zig" >&2; exit 1; }
  export PATH="$ELAN_HOME/bin:/usr/local/sbin:/usr/local/bin:/usr/sbin:/usr/bin:/sbin:/bin"
  lake build
  export AIR2LEAN_ZIG=$zig AIR2LEAN_DIFF_OPTIMIZE=$optimize AIR2LEAN_DIFF_BACKEND=$backend
  export AIR2LEAN_DIFF_REPORT=/work/tests/diff/out/report.json AIR2LEAN_EXAMPLES=$examples
  # Under Rosetta: AIR2LEAN_ROSETTA_LINK_FLAGS (docs/rosetta.md).
  source scripts/rosetta.sh
  export AIR2LEAN_DIFF_TARGET=x86_64-linux
  if [ -d /snapshot/native ]; then
    export AIR2LEAN_DIFF_PREBUILT=/snapshot/native
    cp /snapshot/native/zig.sha256 /artifacts/zig.sha256
  else
    sha256sum "$zig" | cut -d' ' -f1 >/artifacts/zig.sha256
  fi
  status=0
  bash scripts/diff.sh >/artifacts/diff.log 2>&1 || status=$?
  cp -a /work/tests/diff/out/report.json /work/tests/diff/out/report.json.jsonl /artifacts/ 2>/dev/null || true
  echo "$status" >/artifacts/exit-status
  tail -n 40 /artifacts/diff.log >&2
  exit 0
fi

[ "$#" -ge 4 ] || { sed -n 17,19p "$0" >&2; exit 2; }
version=$1 optimize=$2 backend=$3 out=$4 examples=${5:-}
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd "$repo"
if [ -z "$examples" ]; then
  source scripts/example-selection.sh
  examples=$(air2lean_default_examples "$repo" "$version" x86_64)
fi
[ -n "${examples// /}" ] || { echo "error: no examples selected" >&2; exit 1; }
snapshot=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-build-mode.XXXXXX")
container=
cleanup() {
  status=$?
  trap - EXIT
  if [ -n "$container" ]; then
    mkdir -p "$out"
    docker cp "$container:/artifacts/." "$out" || status=1
    if [ -f "$snapshot/stage2/excluded-examples.json" ]; then cp "$snapshot/stage2/excluded-examples.json" "$out/"; fi
    # The container always exits 0 so its artifacts are kept; the diff status is the result.
    if [ "$status" -eq 0 ] && [ -f "$out/exit-status" ]; then status=$(cat "$out/exit-status"); fi
    docker rm -f "$container" >/dev/null 2>&1 || true
  fi
  rm -rf "$snapshot"
  exit "$status"
}
trap cleanup EXIT
if [ "$backend" = stage2_x86_64 ]; then
  # The self-hosted backend's own translations (scripts/run-translations.py): its AIR export
  # under the stage2_x86_64 profile, translated, is the translation the run's Lean side builds
  # (copied over the committed module in the container); an example the stage2_x86_64 rules
  # reject, or that the backend cannot compile (examples/asm), is left out and listed in
  # <output-dir>/excluded-examples.json.
  # ReleaseFast and ReleaseSmall use the ReleaseSafe model.
  model_mode=ReleaseSafe
  if [ "$optimize" = Debug ]; then model_mode=Debug; fi
  python3 -B scripts/run-translations.py --version "$version" --backend "$backend" --mode "$model_mode" \
    --examples "$examples" --out "$snapshot/stage2"
  while IFS='=' read -r module source; do
    mkdir -p "$snapshot/replace/$(dirname "$module")"
    cp "$source" "$snapshot/replace/$module"
  done <"$snapshot/stage2/replacements"
  examples=$(cat "$snapshot/stage2/examples")
  # An empty AIR2LEAN_EXAMPLES means every example to scripts/diff.sh, the excluded ones too.
  [ -n "${examples//[[:space:]]/}" ] || { echo "error: every selected example is excluded on stage2_x86_64" >&2; exit 1; }
fi
git ls-files -z | while IFS= read -r -d '' path; do
  case "$path" in
    .git|.git/*|.lake|.lake/*|*/.lake|*/.lake/*|zig-air-*/*|host-zig/*) continue ;;
  esac
  if [ -e "$path" ] || [ -L "$path" ]; then printf '%s\0' "$path"; fi
done >"$snapshot/files"
COPYFILE_DISABLE=1 tar -cf "$snapshot/source.tar" --null -T "$snapshot/files"
if [ "${AIR2LEAN_BUILD_MODE_CROSS:-1}" != 0 ]; then
  host_zig=$(python3 -B scripts/cas.py host-zig "$version")
  # The Mac cannot tell whether the Docker engine runs the harness under Rosetta: link it for it
  # (the flags are harmless elsewhere, docs/rosetta.md).
  (
    AIR2LEAN_ROSETTA=1 source scripts/rosetta.sh
    AIR2LEAN_ZIG=$host_zig AIR2LEAN_DIFF_OPTIMIZE=$optimize AIR2LEAN_DIFF_BACKEND=$backend \
      AIR2LEAN_DIFF_TARGET=x86_64-linux AIR2LEAN_EXAMPLES=$examples \
      bash scripts/diff.sh --build-only "$snapshot/native"
  )
  shasum -a 256 "$host_zig" | cut -d' ' -f1 >"$snapshot/native/zig.sha256"
fi
case "$(docker info --format '{{.Architecture}}')" in
  aarch64|arm64) python_arch=arm64 ;;
  x86_64|amd64) python_arch=amd64 ;;
  *) echo 'error: unsupported Docker engine architecture' >&2; exit 1 ;;
esac
image="air2lean-local-ci:ubuntu24-amd64-python-$python_arch"
lake_key=$(cat lean-toolchain lake-manifest.json | shasum -a 256 | cut -c1-16)
diff_key=$(cat tests/diff/lean-toolchain tests/diff/lake-manifest.json | shasum -a 256 | cut -c1-16)
if [ -n "${AIR2LEAN_LOCAL_TOOL_VOLUME:-}" ]; then
  tool_volume=$AIR2LEAN_LOCAL_TOOL_VOLUME-amd64
else
  tool_volume=air2lean-local-linux-toolchains
fi
cache_namespace=$(printf '%s' "$tool_volume" | shasum -a 256 | cut -c1-16)
# Sized like scripts/local-ci.sh (AIR2LEAN_LOCAL_CPUS, AIR2LEAN_LOCAL_MEMORY); scripts/diff.sh
# builds and runs that many harnesses at once.
container=$(docker create --platform linux/amd64 --memory="${AIR2LEAN_LOCAL_MEMORY:-8g}" \
  --memory-swap="${AIR2LEAN_LOCAL_MEMORY:-8g}" --cpus="${AIR2LEAN_LOCAL_CPUS:-2}" --pids-limit=512 --init \
  --mount "type=bind,src=$snapshot,dst=/snapshot,readonly" \
  --mount "type=volume,src=$tool_volume,dst=/cache" \
  --mount "type=volume,src=air2lean-linux-amd64-$cache_namespace-lake-$lake_key,dst=/work/.lake" \
  --mount "type=volume,src=air2lean-linux-amd64-$cache_namespace-diff-$diff_key,dst=/work/tests/diff/.lake" \
  "$image" bash -c 'tar -xOf /snapshot/source.tar scripts/build-mode-docker.sh > /tmp/bm.sh; exec bash /tmp/bm.sh --inside "$@"' \
  build-mode "$version" "$optimize" "$backend" "$examples")
docker start -a "$container"
