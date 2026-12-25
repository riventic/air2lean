#!/usr/bin/env bash
# C07 detached threads (README.md): the exports, the retained 0.17.1 translation, every other
# version and target (targets.py), the proof, the witnesses on the translated code, the
# hand-written witnesses, the synthetic pipeline test and the detach mutants (mutations.py). Needs `lake build air2lean`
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

# The committed exports are what exports.json and the exporter give (no compiler).
python3 -B scripts/fixture-exports.py check detached-threads

# The retained translation, then every version and target: the same translation, or the rejection
# of Linux without libc on 0.15.2 and 0.14.1 (targets.py).
"$translator" "$dir/air/0.17.1" -o "$work/Gen.lean" "${args[@]}"
cmp "$work/Gen.lean" "$dir/Detached/Gen.lean"
python3 -B "$dir/targets.py" "$translator"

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
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Detached/Rights.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Detached/Witness.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/Handles/Gen.olean" "$dir/Handles/Gen.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Handles/Witness.lean"
python3 -B scripts/lean-deps.py --lean -R "$dir" "$dir/Handles/Moved.lean"

# The hand-written run-level witnesses and the synthetic admission/emission test.
lake env lean "$dir/Runtime.lean"
mkdir -p "$work/pipeline"
lake env lean --run "$dir/Pipeline.lean" "$work/pipeline/Detached.lean"
lake env lean -R "$work/pipeline" "$work/pipeline/Detached.lean"

# Designated mutants of `Thread.detach`: each breaks its witnesses.
python3 -B "$dir/mutations.py" --self-test
python3 -B "$dir/mutations.py" run "$work/olean"
# The gate's translator mutants (gate_mutants.py `run`, a translator build each, killed by
# targets.py): here only their anchors.
python3 -B "$dir/gate_mutants.py" --self-test
echo 'detached-thread translation, proof, witnesses, rejections and mutants passed'
