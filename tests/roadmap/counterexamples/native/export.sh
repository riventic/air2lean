#!/usr/bin/env bash
# Export a fixture (default loops.zig of this directory; a path names any other Zig file) with a
# patched compiler (one with the I05 exporter change: `src`/`column` provenance) into
# <out>/<zig version>/. Runs only the supplied compiler, with -fno-emit-bin.
#   usage: export.sh <patched zig> <out> [<fixture>.zig | <path>/<file>.zig]
set -euo pipefail
zig=${1:?usage: export.sh <patched zig> <out> [<fixture>.zig]}
out=${2:?usage: export.sh <patched zig> <out> [<fixture>.zig]}
source=${3:-loops.zig}
here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
case $source in */*) ;; *) source=$here/$source ;; esac
name=$(basename -- "$source")
version=$("$zig" version)
air="$out/$version"
mkdir -p "$air"
cache=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-p08-cache.XXXXXX")
trap 'rm -rf "$cache"' EXIT
ZIG_AIR_JSON_DIR="$air" ZIG_AIR_JSON_FILTER="${name%.zig}." \
  "$zig" build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
  --cache-dir "$cache/local" --global-cache-dir "$cache/global" "$source"
ls "$air"/*.json >/dev/null
