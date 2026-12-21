#!/usr/bin/env bash
# WABT (`wasm-objdump`) without root, from the pinned release in zig-patch/versions.toml
# ([ci.wabt], [ci.wabt-aarch64]; sha256-checked), kept under
# ${AIR2LEAN_TOOLS_DIR:-$HOME/.cache/air2lean/tools}/wabt-<sha256>/ (not the
# content-addressed cache: nothing there may be pruned from under a user)..
#
#   scripts/wabt.sh install   download and verify once (idempotent); print the bin directory
#   scripts/wabt.sh path      print the bin directory if installed (exit 1 if not)
#
# `tests/roadmap/pointer-width/wasm_threads.py` uses a `wasm-objdump` on PATH first, then this
# directory. A system wabt (CI: apt) needs none of this. Linux x86_64 and aarch64 only.
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/.."
case $(uname -s)-$(uname -m) in
  Linux-x86_64) table='[ci.wabt]' ;;
  Linux-aarch64|Linux-arm64) table='[ci.wabt-aarch64]' ;;
  *) echo "wabt.sh: no pinned wabt for $(uname -s)-$(uname -m); install wabt with the system package manager" >&2; exit 2 ;;
esac
sha=$(zig-patch/toml-get.sh "$table" sha256)
root=${AIR2LEAN_TOOLS_DIR:-$HOME/.cache/air2lean/tools}/wabt-$sha
case ${1:-} in
  path) [ -x "$root/bin/wasm-objdump" ] || { echo "wabt.sh: not installed (run scripts/wabt.sh install)" >&2; exit 1; } ;;
  install)
    if [ ! -x "$root/bin/wasm-objdump" ]; then
      mkdir -p "$(dirname -- "$root")"
      stage=$(mktemp -d "$(dirname -- "$root")/.wabt.XXXXXX")
      trap 'rm -rf "$stage"' EXIT
      curl -fsSL --output "$stage/wabt.tar.gz" "$(zig-patch/toml-get.sh "$table" url)"
      echo "$sha  $stage/wabt.tar.gz" | sha256sum -c - >&2
      mkdir "$stage/x"
      tar -xzf "$stage/wabt.tar.gz" -C "$stage/x" --strip-components=1
      [ -x "$stage/x/bin/wasm-objdump" ]
      rm -rf "$root"
      mv "$stage/x" "$root"
    fi ;;
  *) echo "usage: scripts/wabt.sh install|path" >&2; exit 2 ;;
esac
printf '%s\n' "$root/bin"
