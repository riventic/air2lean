#!/usr/bin/env bash
# C07 detached threads (README.md): the retained 0.16.0 translation, the rejections of the other
# versions, the proof, the witnesses on the translated code, the hand-written witnesses and the
# synthetic pipeline test, and the detach mutants (mutations.py). Needs `lake build air2lean`
# and the library modules the fixture imports (built below); no Zig.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
python3 -B scripts/lean-deps.py --build tests/roadmap/detached-threads
dir=tests/roadmap/detached-threads
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first: lake build air2lean' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-detached-threads.XXXXXX")
trap 'rm -rf "$work"' EXIT
args=(--namespace Detached --prefix detached.)

# The retained translation.
"$translator" "$dir/air/0.16.0" -o "$work/Gen.lean" "${args[@]}"
cmp "$work/Gen.lean" "$dir/Detached/Gen.lean"

# Every other version rejects `Thread.detach` (fail closed, no output).
for version in 0.17.1 0.15.2 0.14.1; do
  if "$translator" "$dir/air/$version" -o "$work/Gen-$version.lean" "${args[@]}" 2>"$work/err-$version"; then
    echo "error: Zig $version: Thread.detach was admitted" >&2
    exit 1
  fi
  grep -qF "Thread.detach qualified Zig 0.16.0; no reviewed std source for Zig $version" "$work/err-$version" || {
    cat "$work/err-$version" >&2
    echo "error: Zig $version: no version diagnostic for Thread.detach" >&2
    exit 1
  }
  [ ! -e "$work/Gen-$version.lean" ] || { echo "error: Zig $version: a rejected input wrote output" >&2; exit 1; }
done

# Moved join handles (handles.zig): every version admits it; 0.17.1's translation is retained.
"$translator" "$dir/air-handles/0.17.1" -o "$work/Handles.lean" --namespace Handles --prefix handles.
cmp "$work/Handles.lean" "$dir/Handles/Gen.lean"
for version in 0.16.0 0.15.2 0.14.1; do
  "$translator" "$dir/air-handles/$version" -o "$work/Handles-$version.lean" --namespace Handles --prefix handles.
done

# The proof and the witnesses, with Lake's native fsym where a module reaches it.
mkdir -p "$work/olean/Detached" "$work/olean/Handles"
export LEAN_PATH="$work/olean:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for mod in Gen Global; do
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/Detached/$mod.olean" "$dir/Detached/$mod.lean"
done
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Detached/Witness.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/Handles/Gen.olean" "$dir/Handles/Gen.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Handles/Witness.lean"

# The hand-written run-level witnesses and the synthetic admission/emission test.
lake env lean "$dir/Runtime.lean"
mkdir -p "$work/pipeline"
lake env lean --run "$dir/Pipeline.lean" "$work/pipeline/Detached.lean"
lake env lean -R "$work/pipeline" "$work/pipeline/Detached.lean"

# Designated mutants of `Thread.detach`: each breaks its witnesses.
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py" run "$work/olean"
echo 'detached-thread translation, proof, witnesses, rejections and mutants passed'
