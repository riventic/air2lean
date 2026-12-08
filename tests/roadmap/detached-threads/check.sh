#!/usr/bin/env bash
# C07 detached threads (README.md): retranslate the retained 0.16.0 export and compare it with
# Detached/Gen.lean; require the 0.17.1, 0.15.2 and 0.14.1 exports to be rejected (`Thread.detach`
# is qualified for 0.16.0 only, STD-03); kernel-check the all-schedules proof and the witnesses;
# run the synthetic admission/emission test and the hand-written witnesses; and require each
# designated mutant of `Thread.detach` (Detached/Mutants.lean) to break a witness. Needs
# `lake build air2lean ZigLean.Conc.Detach ZigLean.Sep.Full.ThreadOwned ZigLean.Sep.Full.ThreadFacts`;
# no Zig.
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

# The proof and the witnesses, with Lake's native fsym where a module reaches it.
mkdir -p "$work/olean/Detached"
export LEAN_PATH="$work/olean:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
for mod in Gen Mutants Global Witness; do
  python3 -B scripts/lean-deps.py --lean -R "$dir" -o "$work/olean/Detached/$mod.olean" "$dir/Detached/$mod.lean"
done

# The synthetic admission/emission test and the hand-written run-level witnesses.
lake env lean "$dir/Runtime.lean"
mkdir -p "$work/pipeline"
lake env lean --run "$dir/Pipeline.lean" "$work/pipeline/Detached.lean"
lake env lean -R "$work/pipeline" "$work/pipeline/Detached.lean"

# Designated mutants: `Zig.detachC` of the translation replaced by a mutant detach; the
# witnesses, rebuilt against the mutated translation, must fail.
for mutant in keep-handle:keepHandle not-released:notReleased; do
  name=${mutant%%:*}
  def=${mutant#*:}
  m="$work/mutant-$name"
  mkdir -p "$m/src/Detached" "$m/olean/Detached"
  { echo 'import Detached.Mutants'; sed "s/Zig\\.detachC /Detached.Mutant.$def /" "$dir/Detached/Gen.lean"; } \
    > "$m/src/Detached/Gen.lean"
  [ "$(grep -c "Detached\\.Mutant\\.$def " "$m/src/Detached/Gen.lean")" -eq 3 ] || {
    echo "error: mutant $name: expected three detach calls in the translation" >&2
    exit 1
  }
  python3 -B scripts/lean-deps.py --lean -R "$m/src" -o "$m/olean/Detached/Gen.olean" "$m/src/Detached/Gen.lean"
  if LEAN_PATH="$m/olean:$LEAN_PATH" lake env lean "$dir/Detached/Witness.lean" >"$m/out" 2>&1; then
    echo "error: mutant $name survived: every witness still holds" >&2
    exit 1
  fi
  # A kill is a witness whose `decide` fails, not an elaboration failure of the file.
  grep -qE 'Witness\.lean:[0-9]+:[0-9]+: error' "$m/out" && grep -qF 'Tactic `decide`' "$m/out" || {
    cat "$m/out" >&2
    echo "error: mutant $name: no witness was refuted (the mutant did not run, or the file failed otherwise)" >&2
    exit 1
  }
  echo "mutant $name: killed"
done
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/detached-threads/check.sh \
  tests/roadmap/detached-threads/Detached/Mutants.lean keep-handle not-released
echo 'detached-thread translation, proof, witnesses, rejections and mutants passed'
