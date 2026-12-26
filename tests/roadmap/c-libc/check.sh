#!/usr/bin/env bash
# X01: a C program's libc calls run on the translations of their definitions (docs/c-frontend.md
# §libc boundary). Needs a built translator and `lake build ZigLean`; runs no compiler. strfns.c's
# translate-c output (strfns.zig: `zig translate-c -target x86_64-linux-musl -lc strfns.c` of
# stock Zig 0.17.1, its host paths written `$ZIG_LIB_DIR/`) is exported with Zig's libc as the
# module `zigc` and `-fcompiler-rt` (exports.json), so `memset`, `strlen` and `memcmp` (compiler_rt)
# and `strcmp`, `strchr` (zigc) are functions of the program's own compilation, bound under
# EXT-07 (`--assume-weak-exports`: Zig's libc exports them weakly). The translation evaluates to
# expected.txt (Eval.lean), and `memcmp` and `strlen` are proved for every input over their generated
# loop invariants (CLibc/Inv.lean, Proof.lean). `nomem` of Zig's malloc is exported too, for its store
# to `errno` (Errno.lean). The AIR is pinned by exports.lock.json (scripts/fixture-exports.py).
# `--native` runs native.zig with a stock Zig 0.17.1 (AIR2LEAN_ZIG_NATIVE) on x86_64-linux against
# expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/c-libc
if [ "${1:-}" = --native ]; then
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig 0.17.1 on x86_64-linux}"
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-c-libc.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  source scripts/rosetta.sh
  # Keep compiler_rt in the ReleaseSafe object as in the export. An executable
  # built directly from Zig source would build it separately in ReleaseFast.
  flags=(-OReleaseSafe -target x86_64-linux-musl -mcpu=baseline -lc
         --cache-dir "$work/cache" --global-cache-dir "$work/cache")
  "$AIR2LEAN_ZIG_NATIVE" build-obj "${flags[@]}" -fcompiler-rt -fno-error-tracing \
    "$here/native.zig" -femit-bin="$work/native.o"
  "$AIR2LEAN_ZIG_NATIVE" build-exe "${flags[@]}" -fno-compiler-rt "$work/native.o" \
    -femit-bin="$work/native" ${AIR2LEAN_ROSETTA_LINK_FLAGS:-}
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
  echo "c-libc native: ok"
  exit 0
fi
python3 -B scripts/lean-deps.py --build tests/roadmap/c-libc
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-c-libc.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/CLibc"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
python3 -B scripts/fixture-exports.py check c-libc
# The retained translation is the fresh one, byte for byte.
"$translator" "$here/air/0.17.1" -o "$work/CLibc/Gen.lean" --allocator-model translated \
  --assume-weak-exports --namespace CLibc --prefix strfns.
cmp "$work/CLibc/Gen.lean" "$here/CLibc/Gen.lean"
"${lean_cmd[@]}" -R "$work" -o "$work/CLibc/Gen.olean" "$work/CLibc/Gen.lean"
"${lean_cmd[@]}" "$here/Eval.lean"
# `memcmp` and `strlen` in the full-state framework (Proof.lean), with the loop invariants that
# air2lean-invgen generates from the translation (P09, docs/invariant-synthesis.md), regenerated
# byte for byte with the network disabled.
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/CLibc/Inv.lean"
"${lean_cmd[@]}" -R "$here" -o "$work/CLibc/Inv.olean" "$here/CLibc/Inv.lean"
python3 -B scripts/lean-deps.py --lean -R "$here" -o "$work/Proof.olean" "$here/Proof.lean"
# `nomem` of Zig 0.17.1's malloc: its store to `errno` (OSK-02), for a sequential program and a thread.
python3 -B scripts/lean-deps.py --lean -R "$here" -o "$work/Errno.olean" "$here/Errno.lean"
# The same proofs over Zig 0.16.0's compiler_rt (its `memcmp` and `strlen` only), whose translation and
# invariants are generated again (docs/invariant-synthesis.md, "Retranslation").
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$here/CLibc/Inv.lean" \
  "$here/air/0.16.0" "$work/0.16.0"
for module in Gen Inv; do
  LEAN_PATH="$work/0.16.0:$LEAN_PATH" "${lean_cmd[@]}" -R "$work/0.16.0" \
    -o "$work/0.16.0/CLibc/$module.olean" "$work/0.16.0/CLibc/$module.lean"
done
LEAN_PATH="$work/0.16.0:$LEAN_PATH" python3 -B scripts/lean-deps.py --lean -R "$here" "$here/Proof.lean"
echo "c-libc: ok"
