#!/usr/bin/env bash
# Pointers to opaque types (`*anyopaque`, `*T` of a declared `opaque {}`): the checker controls
# (Checker.lean), then the committed compiler exports of every supported version
# (exports.lock.json): air/<version> translates in the default allocator model and
# air-recover, air-literal and air-roundtrip in both allocator models. The transcripts match
# the corresponding expected files (excluding native-only lines). Rejection roots
# (air-reject/<version>) exercise the negative paths, as do the changed type tables
# of negatives.py. The fields of a std model handle
# (air-fields/<version>, air-io-fields/<version>): rejected as fields of the handle's value,
# translated and compiled as addresses in memory. The opaque types that std declares
# (air-std/<version>, and the C handles of air-c-{linux,macos}/<version>) run like any other.
#   check.sh                 the gate above (needs a built translator and `lake`; no compiler)
#   check.sh --export [V..]  scripts/fixture-exports.py verify: a fresh export with the patched
#                            compilers of versions V (default all) equals the committed one
#   check.sh --mutant        the designated mutant `opaque-alias-admits-all`
#                            (mutant-opaque-alias.sh; rebuilds the translator in a check tree)
#   check.sh --native ZIG    compare all three transcripts with a stock Zig on this host
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/opaque-pointers
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-opaque-pointers.XXXXXX")
trap 'rm -rf "$work"' EXIT
case "${1:-}" in
  --export)
    shift
    versions=()
    for version in "$@"; do versions+=(--version "$version"); done
    exec python3 -B scripts/fixture-exports.py verify opaque-pointers ${versions[@]+"${versions[@]}"} ;;
  --mutant)
    exec bash "$here/mutant-opaque-alias.sh" ;;
  --native)
    zig=${2:?usage: check.sh --native ZIG}
    # shellcheck source=scripts/rosetta.sh
    . scripts/rosetta.sh
    lines=0
    for spec in opaque_ptrs:expected.txt roundtrip:expected-roundtrip.txt literal_ptrs:expected-literal.txt; do
      stem=${spec%%:*} expected=${spec#*:}
      "$zig" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe -fno-error-tracing "$here/$stem.zig" \
        -femit-bin="$work/$stem" --cache-dir "$work/cache" --global-cache-dir "$work/global-cache"
      "$work/$stem" > "$work/stdout" 2> "$work/$stem.txt"
      [ ! -s "$work/stdout" ] || { echo "unexpected native stdout ($stem)" >&2; exit 1; }
      # `model ` lines are the model's alone; a `native ` line is a value the model does not
      # claim (it is `.unspecified` there).
      grep -v '^model ' "$here/$expected" | sed 's/^native //' | diff -u - "$work/$stem.txt"
      lines=$((lines + $(wc -l < "$work/$stem.txt")))
    done
    echo "opaque pointer native: Zig $("$zig" version), $lines lines match"
    exit 0 ;;
esac
python3 -B scripts/lean-deps.py --build tests/roadmap/opaque-pointers
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(lake env lean)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
# The committed exports are the recorded compiler outputs (no compiler runs here).
python3 -B scripts/fixture-exports.py check opaque-pointers
"${lean_cmd[@]}" --run "$here/Checker.lean"
rejected() { # rejected WHAT MESSAGE TRANSLATOR-ARGS...: the translation fails with MESSAGE
  local what=$1 message=$2
  shift 2
  if "$translator" "$@" -o "$work/rejected.lean" --namespace Rejected > "$work/reject.log" 2>&1; then
    echo "accepted: $what" >&2; exit 1
  fi
  grep -qF -- "$message" "$work/reject.log" || { echo "wrong rejection ($what): $(cat "$work/reject.log")" >&2; exit 1; }
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  "$translator" "$here/air/$version" -o "$work/Gen-$version.lean" --namespace OpaquePtrs \
    --prefix opaque_ptrs. --profile abi64-le-v1
  cat "$here/Runner.lean" >> "$work/Gen-$version.lean"
  "${lean_cmd[@]}" --run "$work/Gen-$version.lean" > "$work/lean-$version.txt"
  # The opaque round trip in every allocator model: the recovery of a typed pointer
  # (air-recover) and the interface over a context with error storage (air-roundtrip).
  for model in std translated; do
    "$translator" "$here/air-recover/$version" -o "$work/Recover-$version-$model.lean" \
      --namespace OpaquePtrs --prefix opaque_ptrs. --profile abi64-le-v1 --allocator-model "$model"
    cat "$here/RunnerRecover.lean" >> "$work/Recover-$version-$model.lean"
    "${lean_cmd[@]}" --run "$work/Recover-$version-$model.lean" > "$work/recover-$version-$model.txt"
    cat "$work/lean-$version.txt" "$work/recover-$version-$model.txt" | diff -u "$here/expected.txt" -
    # The literal's bytes can be read through the recovered pointer. A write is illegal.
    "$translator" "$here/air-literal/$version" -o "$work/Literal-$version-$model.lean" \
      --namespace LiteralPtrs --prefix literal_ptrs. --profile abi64-le-v1 --allocator-model "$model"
    cat "$here/RunnerLiteral.lean" >> "$work/Literal-$version-$model.lean"
    "${lean_cmd[@]}" --run "$work/Literal-$version-$model.lean" | diff -u "$here/expected-literal.txt" -
    "$translator" "$here/air-roundtrip/$version" -o "$work/Roundtrip-$version-$model.lean" \
      --namespace Roundtrip --prefix roundtrip. --profile abi64-le-v1 --allocator-model "$model"
    # The foreign read decided by the kernel (KernelRoundtrip.lean) rides in one run's file.
    [ "$version-$model" != 0.17.1-std ] ||
      cat "$here/KernelRoundtrip.lean" >> "$work/Roundtrip-$version-$model.lean"
    cat "$here/RunnerRoundtrip.lean" >> "$work/Roundtrip-$version-$model.lean"
    "${lean_cmd[@]}" --run "$work/Roundtrip-$version-$model.lean" \
      | diff -u <(grep -v '^native ' "$here/expected-roundtrip.txt") -
  done
  # The designated mutants of the kernel-decided read.
  [ "$version" != 0.17.1 ] ||
    python3 -B "$here/mutations.py" "$work/Roundtrip-0.17.1-std.lean" "$work/mutants"
  # A handle constant over an error-free global, a global that holds a handle, and the erasure of
  # error storage translate, and Lean accepts the translation.
  mkdir -p "$work/admitted-$version"
  for name in globalHandle setGlobal getGlobal eraseError; do
    cp "$here/air-reject/$version/reject.$name.json" "$work/admitted-$version/"
  done
  for model in std translated; do
    "$translator" "$work/admitted-$version" -o "$work/Admitted-$version-$model.lean" \
      --namespace Admitted --prefix reject. --profile abi64-le-v1 --allocator-model "$model"
    "${lean_cmd[@]}" "$work/Admitted-$version-$model.lean"
  done
  for spec in 'externHandle|`extern` global global_handle: its type can hold' \
      'fromInt|recovering a symbolic error pointer from an integer value' \
      'errorHandle|an escaping, arithmetic or unresolved pointer alias into an error-bearing global' \
      'errorAddr|an escaping, arithmetic or unresolved pointer alias into an error-bearing global' \
      'errorEq|would erase symbolic error storage'; do
    name=${spec%%|*} expected=${spec#*|}
    mkdir -p "$work/reject-$version-$name"
    cp "$here/air-reject/$version/reject.$name.json" "$work/reject-$version-$name/"
    for model in std translated; do
      rejected "$version: $name ($model)" "$expected" "$work/reject-$version-$name" \
        --profile abi64-le-v1 --allocator-model "$model"
    done
  done
done
# Fields of a std model handle (handle_fields.zig, io_fields.zig): a field of the handle's value
# has no translation (the emitted projection or record would not type in Lean), so it is a
# checker diagnostic; the fields' addresses in memory and the other functions translate, and
# their translation compiles. Under `--allocator-model translated` `mem.Allocator` is the ordinary
# struct, so all of handle_fields.zig translates and compiles there.
no_fields='which has no fields in the model'
pick() { # pick DIR SOURCE-DIR STEM NAME...: DIR holds the exports of the named functions
  local dir=$1 from=$2 stem=$3 name
  shift 3
  mkdir -p "$dir"
  for name in "$@"; do cp "$from/$stem.$name.json" "$dir/"; done
}
compiles() { # compiles OUT TRANSLATOR-ARGS...: the translation succeeds and Lean accepts it
  local out=$1
  shift
  "$translator" "$@" -o "$out" --namespace HandleFields --profile abi64-le-v1
  "${lean_cmd[@]}" "$out"
}
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  from=$here/air-fields/$version
  for name in ctxOf vtableOf nested localCtx localNested make; do
    pick "$work/fields-$version-$name" "$from" handle_fields "$name"
    rejected "$version: field of an Allocator value ($name)" "(\`std.mem.Allocator\`), $no_fields" \
      "$work/fields-$version-$name" --profile abi64-le-v1
  done
  pick "$work/fields-$version-std" "$from" handle_fields vtableAddr implAddr count pass
  compiles "$work/Fields-$version.lean" "$work/fields-$version-std" --prefix handle_fields.
  compiles "$work/FieldsTranslated-$version.lean" "$from" --prefix handle_fields. \
    --allocator-model translated
done
for version in 0.17.1 0.16.0; do
  from=$here/air-io-fields/$version
  for spec in 'userdata|std.Io' 'vtableOf|std.Io' 'make|std.Io' 'resultOf|std.Io.Future' \
      'localResult|std.Io.Future'; do
    name=${spec%%|*} handle=${spec#*|}
    pick "$work/io-fields-$version-$name" "$from" io_fields "$name"
    for model in std translated; do
      rejected "$version: field of an Io handle value ($name, $model)" "(\`$handle\`), $no_fields" \
        "$work/io-fields-$version-$name" --profile abi64-le-v1 --allocator-model "$model"
    done
  done
  pick "$work/io-fields-$version-std" "$from" io_fields vtableAddr resultAddr
  compiles "$work/IoFields-$version.lean" "$work/io-fields-$version-std" --prefix io_fields.
done
# The bytes of a model-owned object (group_handles.zig, future_handles.zig; the rows of
# docs/architecture-audit/2026-11-26-std-model-handles.md): an `Io.Group` and the `any_future`
# word of an `Io.Future` are model handles. Every row is either rejected or, over every schedule
# and environment choice of the model, `.unspecified`/`.illegal`: never a value. The controls
# (the API only) keep their native results.
runs() { # runs OUT NAMESPACE PREFIX TAIL-FILE... -- TRANSLATOR-ARGS...: translate, append, run
  local out=$1 namespace=$2 prefix=$3 tails=()
  shift 3
  while [ "$1" != -- ]; do tails+=("$1"); shift; done
  shift
  "$translator" "$@" -o "$out" --namespace "$namespace" --prefix "$prefix" --profile abi64-le-v1
  cat "$here/RunnerHandles.lean" "${tails[@]}" >> "$out"
  "${lean_cmd[@]}" --run "$out"
}
# An opaque type that std declares, behind which a hand model keeps its record (std_handles.zig;
# `Io` is 0.16.0 and later).
for version in 0.17.1 0.16.0; do
  for model in std translated; do
    runs "$work/Std-$version-$model.lean" StdHandles std_handles. "$here/RunnerStd.lean" -- \
      "$here/air-std/$version" --allocator-model "$model"
  done
done
# The opaque types of C handles that std declares (c_handles.zig), per target. `self` calls
# libc's `pthread_self`, which needs a binding.
c_functions=(sameFile dirOr put handleIn hasLog address erase recover handleOf)
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  for target in linux macos; do
    from=$here/air-c-$target/$version
    pick "$work/c-$target-$version" "$from" c_handles "${c_functions[@]}"
    pick "$work/c-self-$target-$version" "$from" c_handles self
    for model in std translated; do
      "$translator" "$work/c-$target-$version" -o "$work/C-$target-$version-$model.lean" \
        --namespace CHandles --prefix c_handles. --profile abi64-le-v1 --allocator-model "$model"
      cat "$here/RunnerC.lean" >> "$work/C-$target-$version-$model.lean"
      "${lean_cmd[@]}" --run "$work/C-$target-$version-$model.lean"
      rejected "$version: an unbound pthread_self ($target, $model)" \
        "extern function 'pthread_self'" "$work/c-self-$target-$version" \
        --profile abi64-le-v1 --allocator-model "$model"
    done
  done
done
group_common=(hasToken tokenInt stateWord castWords asBytes viaInt sibling siblingInt control
  controlNested controlPass controlGlobal task run)
for version in 0.17.1 0.16.0; do
  from=$here/air-group/$version
  for spec in "copyField|(\`std.Io.Group\`), $no_fields" \
      'otherConstant|a constant of `std.Io.Group` other than `Io.Group.init` is outside the subset'; do
    name=${spec%%|*} expected=${spec#*|}
    pick "$work/group-$version-$name" "$from" group_handles "$name" task
    for model in std translated; do
      rejected "$version: Io.Group $name ($model)" "$expected" "$work/group-$version-$name" \
        --profile abi64-le-v1 --allocator-model "$model"
    done
  done
  # Also the recovery of a typed pointer from `*anyopaque` (`peekGroup`, `viaOpaque`).
  pick "$work/group-$version" "$from" group_handles "${group_common[@]}" peekGroup viaOpaque
  for model in std translated; do
    runs "$work/Group-$version-$model.lean" GroupHandles group_handles. "$here/RunnerGroup.lean" \
      "$here/RunnerGroupMain.lean" -- "$work/group-$version" --allocator-model "$model"
  done
done
for version in 0.17.1 0.16.0; do
  for model in std translated; do
    runs "$work/Future-$version-$model.lean" FutureHandles future_handles. "$here/RunnerFuture.lean" -- \
      "$here/air-future/$version" --allocator-model "$model"
  done
done
python3 -B "$here/negatives.py" "$translator"
echo "opaque pointer gate passed: checker controls, 4 versions x $(wc -l < "$here/expected.txt" | tr -d ' ') model lines (expected.txt) in both allocator models, literal and round-trip pointers in both allocator models, 10 compiler rejections and 2 compiled admissions per version, the std handles of 0.17.1 and 0.16.0 (both allocator models: 2 unreadable rows and 2 values per version), the C handles of std (4 versions, Linux and macOS, both allocator models: 5 value rows, 2 unreadable and 1 rejection each), the handle fields (6 rejections and 2 compiled translations per version; Io: 10 rejections and 1 compiled translation for 0.17.1 and 0.16.0), the model-owned bytes of Io.Group (0.17.1 and 0.16.0, both allocator models: 4 rejections, 20 unreadable rows and 8 controls per version) and Io.Future (0.17.1 and 0.16.0, both allocator models: 8 unreadable rows and 4 controls per version), and the negatives per version"
