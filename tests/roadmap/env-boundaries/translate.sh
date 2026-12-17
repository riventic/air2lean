#!/usr/bin/env bash
# E03 std I/O fixtures: committed AIR -> registry template -> ENV-03 registry -> Lean.
# No compiler or Lean runs here; check.sh elaborates the result.
# usage: translate.sh OUTPUT_DIR [--update]
#   OUTPUT_DIR gets EnvStd15/Gen.lean, EnvStd16/Gen.lean and EnvStd17/Gen.lean; without --update
#   they must equal expected/ and registry/ byte for byte; with --update those are rewritten.
#   EnvStd17 is std_io16.zig exported by Zig 0.17.1 (the same `posix.read`/`Io.Threaded.closeFd`
#   API as 0.16.0).
set -euo pipefail
repo=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
here="$repo/tests/roadmap/env-boundaries"
translator=${AIR2LEAN_TRANSLATOR:-"$repo/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
[ "$#" -ge 1 ] || { echo 'usage: translate.sh OUTPUT_DIR [--update]' >&2; exit 2; }
out=$1
update=${2:-}
for v in 15 16 17; do
  ns=EnvStd$v
  case $v in
    15) zv=0.15.2 src=std_io15 ;;
    16) zv=0.16.0 src=std_io16 ;;
    17) zv=0.17.1 src=std_io16 ;;
  esac
  mkdir -p "$out/$ns"
  "$translator" "$here/air/$zv" -o "$out/$ns/template.json" --namespace "$ns" --model-registry-template
  python3 -B "$here/fill_registry.py" "$out/$ns/template.json" "$out/$ns/registry.json"
  "$translator" "$here/air/$zv" -o "$out/$ns/Gen.lean" --namespace "$ns" --prefix "$src." \
    --model-registry "$out/$ns/registry.json"
  if [ "$update" = --update ]; then
    cp "$out/$ns/registry.json" "$here/registry/std$v.json"
    cp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
  fi
  cmp "$out/$ns/registry.json" "$here/registry/std$v.json"
  cmp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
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
  if [ "$update" = --update ]; then cp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"; fi
  cmp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
done
# `std_writer_discard.zig`'s implementation `Io.Writer.Discarding.drain`: a writer of the program
# that proves the drain contract (`FnSpec.writerDrain`), the client's non-vacuity instance.
for v in 16 17; do
  ns=EnvDiscard$v
  case $v in
    16) zv=0.16.0 ;;
    17) zv=0.17.1 ;;
  esac
  mkdir -p "$out/$ns"
  "$translator" "$here/air-discard/$zv" -o "$out/$ns/Gen.lean" --namespace "$ns" \
    --prefix Io.Writer.Discarding.
  if [ "$update" = --update ]; then cp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"; fi
  cmp "$out/$ns/Gen.lean" "$here/expected/$ns.lean"
done
echo "env-boundaries: std15/std16/std17 translated with the ENV-03 registry, the Io.Writer client with its vtable open and Io.Writer.Discarding.drain; output matches expected/"
