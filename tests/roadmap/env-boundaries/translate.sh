#!/usr/bin/env bash
# E03 std I/O fixtures: committed AIR -> registry template -> ENV-03 registry -> Lean.
# No compiler or Lean runs here; check.sh elaborates the result.
# usage: translate.sh OUTPUT_DIR [--update]
#   OUTPUT_DIR gets <NS>/Gen.lean for every namespace of `namespaces` below; without --update
#   they must equal the committed translation (`committed`) and registry/<registry>.json byte for
#   byte; with --update those are rewritten.
#   EnvStd17 is std_io16.zig exported by Zig 0.17.1 (the same `posix.read`/`Io.Threaded.closeFd`
#   API as 0.16.0). EnvIov* is std_iov.zig (`writev`/`readv`). The `A64` namespaces are the same
#   sources exported for aarch64-linux: the same five bindings, the target's own profile.
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
here="$repo/tests/roadmap/env-boundaries"
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
[ "$#" -ge 1 ] || { echo 'usage: translate.sh OUTPUT_DIR [--update]' >&2; exit 2; }
out=$1
update=${2:-}
# The committed translation of a namespace: expected/<NS>.lean, or the module <NS>/Gen.lean of a program
# with generated invariants (<NS>/Inv.lean, scripts/invgen.py).
committed() { if [ -d "$here/$1" ]; then echo "$here/$1/Gen.lean"; else echo "$here/expected/$1.lean"; fi; }
# namespace, AIR directory, source prefix, registry file
namespaces=(
  "EnvStd14 air/0.14.1 std_io15 std14"
  "EnvStd15 air/0.15.2 std_io15 std15"
  "EnvStd16 air/0.16.0 std_io16 std16"
  "EnvStd17 air/0.17.1 std_io16 std17"
  "EnvStdA64v14 air-a64/0.14.1 std_io15 a64-std14"
  "EnvStdA64v15 air-a64/0.15.2 std_io15 a64-std15"
  "EnvStdA64v16 air-a64/0.16.0 std_io16 a64-std16"
  "EnvStdA64v17 air-a64/0.17.1 std_io16 a64-std17"
  "EnvIov15 air-iov/0.15.2 std_iov iov15"
  "EnvIov16 air-iov/0.16.0 std_iov iov16"
  "EnvIov17 air-iov/0.17.1 std_iov iov17"
  "EnvIovA64v15 air-iov-a64/0.15.2 std_iov a64-iov15"
  "EnvIovA64v16 air-iov-a64/0.16.0 std_iov a64-iov16"
  "EnvIovA64v17 air-iov-a64/0.17.1 std_iov a64-iov17"
)
# The slot `fileClose` of `Io.Threaded` (std_thrfile.zig), with `std.Io` as translated code: a
# program with one thread (`closeFile`), and a concurrent one (`closeCounted`, `EnvThrConc*`), whose
# functions stop before each call of `os.linux.close`.
threaded=(
  "EnvThr16 air-thr/0.16.0 std_thrfile thr16"
  "EnvThr17 air-thr/0.17.1 std_thrfile thr17"
  "EnvThrA64v16 air-thr-a64/0.16.0 std_thrfile a64-thr16"
  "EnvThrA64v17 air-thr-a64/0.17.1 std_thrfile a64-thr17"
  "EnvThrConc16 air-thrconc/0.16.0 std_thrfile thr16"
  "EnvThrConc17 air-thrconc/0.17.1 std_thrfile thr17"
  "EnvThrConcA64v16 air-thrconc-a64/0.16.0 std_thrfile a64-thr16"
  "EnvThrConcA64v17 air-thrconc-a64/0.17.1 std_thrfile a64-thr17"
)
for row in "${namespaces[@]}" "${threaded[@]}"; do
  read -r ns air src reg <<<"$row"
  flags=(); [ "$src" != std_thrfile ] || flags=(--io-model translated)
  mkdir -p "$out/$ns"
  "$translator" "$here/$air" -o "$out/$ns/template.json" --namespace "$ns" \
    ${flags[@]+"${flags[@]}"} --model-registry-template
  # Require each exported profile to establish ENV-03's no-libc condition.
  python3 -B "$here/fill_registry.py" "$out/$ns/template.json" "$out/$ns/registry.json"
  "$translator" "$here/$air" -o "$out/$ns/Gen.lean" --namespace "$ns" --prefix "$src." \
    ${flags[@]+"${flags[@]}"} --model-registry "$out/$ns/registry.json"
  if [ "$update" = --update ]; then
    cp "$out/$ns/registry.json" "$here/registry/$reg.json"
    cp "$out/$ns/Gen.lean" "$(committed "$ns")"
  fi
  cmp "$out/$ns/registry.json" "$here/registry/$reg.json"
  cmp "$out/$ns/Gen.lean" "$(committed "$ns")"
done
# `std_writer.zig`'s `Io.Writer` client with `Io.Writer.VTable` opened (EXT-05): every
# implementation's drain and flush are the environment's.
for v in 16 17; do
  ns=EnvWriter$v
  case $v in
    16) zv=0.16.0 ;;
    17) zv=0.17.1 ;;
  esac
  mkdir -p "$out/$ns"
  "$translator" "$here/air-writer/$zv" -o "$out/$ns/Gen.lean" --namespace "$ns" --prefix std_writer. \
    --model-registry "$here/registry-writer.json"
  if [ "$update" = --update ]; then cp "$out/$ns/Gen.lean" "$(committed "$ns")"; fi
  cmp "$out/$ns/Gen.lean" "$(committed "$ns")"
done
# Translate the candidate drain implementation. Its checked arithmetic limits the
# admissible calls (docs/architecture-audit/2026-12-18-writer-discarding.md).
for v in 16 17; do
  ns=EnvDiscard$v
  case $v in
    16) zv=0.16.0 ;;
    17) zv=0.17.1 ;;
  esac
  mkdir -p "$out/$ns"
  "$translator" "$here/air-discard/$zv" -o "$out/$ns/Gen.lean" --namespace "$ns" \
    --prefix Io.Writer.Discarding.
  if [ "$update" = --update ]; then cp "$out/$ns/Gen.lean" "$(committed "$ns")"; fi
  cmp "$out/$ns/Gen.lean" "$(committed "$ns")"
done
echo "env-boundaries: $((${#namespaces[@]} + ${#threaded[@]})) ENV-03 closures plus Io.Writer and Discarding.drain match the committed translations"
