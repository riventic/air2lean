#!/usr/bin/env bash
# All tool invocations must run in the root's exclusive serialized validation queue.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
case "${1:---check-artifacts}" in
  --native)
    [ "$#" -eq 1 ] || { echo 'usage: check.sh --native' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a qualified stock host Zig}"
    "$AIR2LEAN_ZIG_NATIVE" test tests/roadmap/try-pointers/try_pointers.zig -OReleaseSafe
    exit ;;
  --check-qualification)
    # The retained fresh exports (air-fresh, aliases/air-fresh, lifetimes/air; exports.json): the
    # lock (sources, exporter, every file), inventory, profile, tags, and that they translate to
    # the retained Gen modules up to the profile header. Runs no compiler.
    [ "$#" -eq 1 ] || { echo 'usage: check.sh --check-qualification' >&2; exit 2; }
    translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
    [ -x "$translator" ] || { echo 'build translator first' >&2; exit 1; }
    python3 -B scripts/fixture-exports.py check try-pointers
    PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/try-pointers/compiler-qualification.py --translator "$translator"
    # The gate's own regressions: a record that does not match its export or translation is rejected.
    AIR2LEAN_TRANSLATOR="$translator" PYTHONDONTWRITEBYTECODE=1 python3 tests/roadmap/try-pointers/test_compiler_qualification.py
    exit ;;
  --check-artifacts) [ "$#" -le 1 ] || { echo 'usage: check.sh [--check-artifacts]' >&2; exit 2; } ;;
  *) echo 'usage: check.sh [--check-artifacts|--check-qualification|--native]' >&2; exit 2 ;;
esac
python3 -B scripts/lean-deps.py --build tests/roadmap/try-pointers
python3 tests/roadmap/try-pointers/check-artifacts.py
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build translator first' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-try-pointers.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/TryPointers"
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
"$translator" tests/roadmap/try-pointers/air/0.16.0 --profile legacy-abi64-le -o "$work/TryPointers/Gen.lean" \
  --namespace TryPointers --prefix try_pointers.
if [ -f tests/roadmap/try-pointers/integration-qualification.json ]; then
  python3 scripts/normalize-generated.py report "$work/TryPointers/Gen.lean" \
    tests/roadmap/try-pointers/air/0.16.0 "$work/generated-report.json"
  python3 scripts/normalize-generated.py compare tests/roadmap/try-pointers/TryPointers/Gen.lean \
    "$work/TryPointers/Gen.lean" "$work/generated-report.json"
else
  cmp "$work/TryPointers/Gen.lean" tests/roadmap/try-pointers/TryPointers/Gen.lean
fi
"${lean_cmd[@]}" -R "$work" -o "$work/TryPointers/Gen.olean" "$work/TryPointers/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/try-pointers tests/roadmap/try-pointers/TryPointers/Proofs.lean
"${lean_cmd[@]}" -R tests/roadmap/try-pointers --run tests/roadmap/try-pointers/TryPointers/Runtime.lean
"${lean_cmd[@]}" --run tests/roadmap/try-pointers/Pipeline.lean "$work/Synthetic.lean"
"${lean_cmd[@]}" --run "$work/Synthetic.lean"
"${lean_cmd[@]}" --run "$work/Synthetic.lean.loads.lean"
"${lean_cmd[@]}" --run "$work/Synthetic.lean.memory.lean"
"${lean_cmd[@]}" --run tests/roadmap/try-pointers/CacheContexts.lean "$work/BareLoads.lean"
"${lean_cmd[@]}" --run "$work/BareLoads.lean"
# Compile a well-typed offset mutant first; only the same proof's located equality
# failure counts. Import, syntax, tool, unrelated proof and signal failures do not.
mutant="$work/offset-mutant"
mkdir -p "$mutant/TryPointers"
python3 tests/roadmap/try-pointers/mutate-offset.py create \
  --source "$work/TryPointers/Gen.lean" --output "$mutant/TryPointers/Gen.lean"
cp tests/roadmap/try-pointers/TryPointers/Proofs.lean "$mutant/TryPointers/Proofs.lean"
LEAN_PATH="$mutant:$LEAN_PATH" "${lean_cmd[@]}" -R "$mutant" \
  -o "$mutant/TryPointers/Gen.olean" "$mutant/TryPointers/Gen.lean"
mutant_status=0
LEAN_PATH="$mutant:$LEAN_PATH" "${lean_cmd[@]}" -R "$mutant" \
  "$mutant/TryPointers/Proofs.lean" >"$mutant/proof.log" 2>&1 || mutant_status=$?
if ! python3 tests/roadmap/try-pointers/mutate-offset.py classify \
  --status "$mutant_status" --proof "$mutant/TryPointers/Proofs.lean" --log "$mutant/proof.log"; then
  # The outer validation log retains the exact diagnostics before EXIT cleans the
  # temporary tree. Classification stays strict; evidence is ordinary runner output.
  cat "$mutant/proof.log" >&2
  exit 1
fi
python3 -B scripts/mutation_kill_log.py --check tests/roadmap/try-pointers/check.sh \
  tests/roadmap/try-pointers/mutate-offset.py payload8-success-offset
echo 'pointer-try artifact, ownership, generated runtime, malformed-AIR and offset-mutant gates passed'
