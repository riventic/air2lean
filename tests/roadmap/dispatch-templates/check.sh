#!/usr/bin/env bash
# Dispatch loops in the full-state logic: regressions on small machines, and the proof about a
# compiler-exported tokenizer state machine. Its translation (Tok/Gen.lean, Zig 0.17.1, and
# variants/0.16.0) and the loop invariant generated from it (Tok/Inv.lean, air2lean-invgen) are
# committed: a fresh export gives the same translation, and the generator the same invariant.
# Run only under the root's serialized compiler guard.
#   --template-only  small-machine regressions only (no Zig)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
native=1
case "$#" in
  0) ;;
  1) case "$1" in
    --template-only) native=0 ;;
    *) echo 'usage: dispatch-templates/check.sh [--template-only]' >&2; exit 2 ;;
  esac ;;
  *) echo 'too many arguments' >&2; exit 2 ;;
esac
here=tests/roadmap/dispatch-templates
python3 -B scripts/lean-deps.py --build tests/roadmap/dispatch-templates
lake build ZigLean.Sep.Core.Loop ZigLean.Sep.Fsym.AutoAll ZigLean.Sep.Core.Strength air2lean
# The small machines (DispatchTemplate/Template.lean): the fixture library DispatchTemplate
# (tests/roadmap/lakefile.toml), built by Lake (scripts/fixtures.py).
python3 -B scripts/fixtures.py build DispatchTemplate
if [ "$native" = 0 ]; then echo 'dispatch loop regressions passed'; exit 0; fi

version=${AIR2LEAN_DISPATCH_ZIG_VERSION:-$(python3 -B scripts/compat.py default)}
zig_air=${AIR2LEAN_DISPATCH_ZIG_AIR:-"$repo_root/zig-air-$version/bin/zig"}
zig_stock=${AIR2LEAN_DISPATCH_ZIG_STOCK:-zig}
# The committed translations.
case "$version" in 0.17.1) root=$here ;; 0.16.0) root=$here/variants/0.16.0 ;; *) echo "dispatch-template proof is qualified on 0.17.1 and 0.16.0, not $version" >&2; exit 2;; esac
[ "$("$zig_stock" version)" = "$version" ] || { echo 'stock compiler version mismatch' >&2; exit 1; }
[ "$("$zig_air" version)" = "$version" ] || { echo 'exporter version mismatch' >&2; exit 1; }
work=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-dispatch-templates.XXXXXX")
case "${AIR2LEAN_DISPATCH_KEEP_WORK:-0}" in
  0) trap 'rm -rf "$work"' EXIT ;;
  1) trap 'echo "retained dispatch-template artifacts: $work"' EXIT ;;
  *) rm -rf "$work"; echo 'AIR2LEAN_DISPATCH_KEEP_WORK must be 0 or 1' >&2; exit 2 ;;
esac

# Native behavior of the very source that is exported.
"$zig_stock" test "$here/source.zig" -OReleaseSafe
mkdir -p "$work/air" "$work/gen/Tok"
ZIG_AIR_JSON_DIR="$work/air" ZIG_AIR_JSON_FILTER=source. "$zig_air" \
  build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/source.zig"
python3 -B "$here/native_checks.py" "$work/air" "$version" "$work/checks.lean" "$work/mutants"

# Malformed dispatch targets in the real AIR are rejected before emission.
for mutant in "$work/mutants/"*/; do
  target=$(cat "$mutant/target")
  rm "$mutant/target"
  if .lake/build/bin/air2lean "$mutant" -o "$work/mutant.lean" --namespace Tok --prefix source. \
      2> "$work/mutant.err"; then
    echo "accepted a dispatch to $target ($mutant)" >&2; exit 1
  fi
  grep -q "target $target is not an enclosing loop-switch" "$work/mutant.err" ||
    { echo "wrong diagnostic for $mutant:" >&2; cat "$work/mutant.err" >&2; exit 1; }
done

.lake/build/bin/air2lean "$work/air" -o "$work/Gen.lean" --namespace Tok --prefix source.
cmp "$work/Gen.lean" "$root/Tok/Gen.lean"
python3 -B scripts/invgen.py check --offline "$root/Tok/Inv.lean"
export LEAN_PATH="$work/gen:$PWD/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
lake env lean -R "$root" -o "$work/gen/Tok/Gen.olean" "$root/Tok/Gen.lean"
# The translation computes the native results.
lake env lean "$work/checks.lean"
python3 -B scripts/lean-deps.py --lean -R "$here" -o "$work/gen/TokenizerSpec.olean" "$here/TokenizerSpec.lean"
lake env lean -R "$root" -o "$work/gen/Tok/Inv.olean" "$root/Tok/Inv.lean"
python3 -B scripts/lean-deps.py --lean -R "$here" -o "$work/gen/TokenizerProof.olean" "$here/TokenizerProof.lean"
# The strength log of the proof (tests/roadmap/strength-log).
lake env lean tests/roadmap/strength-log/DispatchTemplates.lean
echo "dispatch loop regressions and generated tokenizer proof passed: Zig $version"
