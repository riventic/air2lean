#!/usr/bin/env bash
# C14 condition broadcast (README.md): every version's committed export translates to the
# broadcast that the condition contract's implementations prove, function for function; and the
# broadcast clients (`threadsync.handoffAll`, `sync.handoffAll`, `sync.gatePair`) are checked,
# and their mutants (mutations.py) are not.
#   check.sh                 the gate above (needs a built translator and Lake; no compiler). It
#                            builds the clients' proofs and five check trees with Lake: run it
#                            under scripts/build-guard.py
#   check.sh --export [V..]  scripts/fixture-exports.py verify: a fresh export with the patched
#                            compilers of versions V (default all) equals the committed one
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/cond-broadcast
if [ "${1:-}" = --export ]; then
  shift
  versions=()
  for version in "$@"; do versions+=(--version "$version"); done
  exec python3 -B scripts/fixture-exports.py verify cond-broadcast ${versions[@]+"${versions[@]}"}
fi
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first: lake build air2lean' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-cond-broadcast.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check cond-broadcast
# 0.14.1: `Thread.Futex.LinuxImpl.wake` calls `math.cast`, unlike 0.15.2's proved wake; the
# export holds no `math.cast`, so the translator must reject it (no contract for 0.14.1).
if "$translator" "$here/air/0.14.1" -o "$work/Gen-0.14.1.lean" --namespace CondBroadcast \
    --prefix cond_broadcast. > "$work/0.14.1.log" 2>&1; then
  echo '0.14.1: the translation was expected to be rejected (math.cast in Thread.Futex.wake)' >&2
  exit 1
fi
grep -q "Thread.Futex.LinuxImpl.wake: the callee 'math.cast" "$work/0.14.1.log" || {
  cat "$work/0.14.1.log" >&2; echo '0.14.1: rejected for another reason' >&2; exit 1; }
echo 'cond-broadcast 0.14.1: rejected (Thread.Futex.LinuxImpl.wake calls math.cast; not the proved wake)'
for pair in 0.15.2:Proofs/Threadsync/Gen.lean \
    0.16.0:Proofs/Sync/Gen.lean 0.17.1:tests/golden/0.17.1/sync/Gen.lean; do
  version=${pair%%:*} proved=${pair#*:}
  "$translator" "$here/air/$version" -o "$work/Gen-$version.lean" --namespace CondBroadcast \
    --prefix cond_broadcast.
  python3 -B - "$work/Gen-$version.lean" "$proved" "$version" <<'PY'
import re
import sys

fresh, proved, version = sys.argv[1], sys.argv[2], sys.argv[3]


def block(lines, name):
    """A translated function's declarations: from its `<name>Locals` structure to the
    `attribute [zig_run]` line that ends with its name."""
    start = next((i for i, line in enumerate(lines) if line == f'structure {name}Locals where'), None)
    if start is None:
        return None
    for end in range(start, len(lines)):
        if lines[end].startswith('attribute [zig_run] ') and lines[end].split()[-1] == name:
            return lines[start:end + 1]
    return None


fresh_lines = open(fresh, encoding='utf-8').read().splitlines()
proved_lines = open(proved, encoding='utf-8').read().splitlines()
names = sorted({m.group(1) for line in fresh_lines
                for m in [re.match(r'def ([A-Za-z0-9_]+) \(p0 : Zig\.Ptr\)', line)] if m})
broadcast = [n for n in names if n.endswith('Condition_broadcast')]
if len(broadcast) != 1:
    sys.exit(f'{version}: expected one broadcast function in the translation, got {names}')
for name in names:
    mine, theirs = block(fresh_lines, name), block(proved_lines, name)
    if mine is None:
        sys.exit(f'{version}: no declarations of {name} in the translation')
    if theirs is None:
        sys.exit(f'{version}: {name} is not in {proved}')
    if mine != theirs:
        sys.exit(f'{version}: {name} differs from {proved}')
print(f'cond-broadcast {version}: {", ".join(names)} equal {proved}')
PY
done
echo 'condition broadcast gate passed: 0.15.2, 0.16.0 and 0.17.1 translate to the proved broadcast; 0.14.1 is rejected'
# The clients: `threadsync.handoffAll` (0.15.2) calls `Thread.Condition.broadcast` and
# `sync.handoffAll` (0.16.0; 0.17.1 through its case theorems) `Io.Condition.broadcast`; each is
# proved from the condition contract (`CondImpl.broadcast_wp`), `sync`'s once for every
# translation and implementation (`Proofs/Shared/Handoff/IoCode.lean`). `sync.gatePair` (two waiters, one
# broadcast; 0.16.0, 0.17.1 through its case theorems) is proved the same way
# (`Proofs/Sync/Gate/IoCode.lean`) and has the kernel-computed run `gatePair_completes`, under a
# schedule in which both waiters sleep before the gate opens. Their mutants are each built in a
# check tree and rejected in the client's module. Lake's own search path only (as the check trees).
python3 -B "$here/mutations.py" --self-test
env -u LEAN_PATH lake build Proofs.Threadsync.Handoff Proofs.Sync.Handoff Proofs.Sync.HandoffCases \
  Proofs.Sync.Gate Proofs.Sync.GateCases
env -u LEAN_PATH python3 -B "$here/mutations.py" run "$work"
echo 'condition broadcast client gate passed: the handoffAll and gatePair clients are proved, gatePair completes; their mutants are rejected'
