#!/usr/bin/env bash
# Q01 generated-program and parser fuzzing (docs/fuzzing.md).
#   --light [SEEDS]                 generator/shrinker unit tests + typed generator invariants; no tools
#   --air BINARY [SEEDS] [SAVE_DIR] [ZIG_VERSION]  committed regressions + seeded malformed AIR JSON against a
#                                    built translator (ZIG_VERSION: that version's seeds and AIR only)
#   --heavy OUT_DIR [START] [COUNT] [PROFILE]  generated Zig (PROFILE core|wide|ext|lang|mem|conc, default core):
#                                    native test, AIR export + translation, Lean evaluation. ext, lang, mem and
#                                    conc also compare illegal behaviour: the native safety panic and the model's
#                                    error. Without COUNT (or with '') seeds start for AIR2LEAN_FUZZ_SECONDS (60)
#   --native OUT_DIR [START] [COUNT] [PROFILE]  the native stage only (default PROFILE lang)
#   --campaign OUT_DIR ZIG_VERSION PROFILE START COUNT  --heavy in chunks with that version's compilers
#   --control OUT_DIR                seeded model bugs, each of which must be caught
#   --regressions OUT_DIR            the committed reproducers of generated programs
#   --reproduces CASE_DIR STAGE      exit 1 iff STAGE (native|translate|lean) is the first failing stage
# Limits: AIR2LEAN_FUZZ_STAGE_TIMEOUT (900 s per native compiler, harness or Lean check),
# AIR2LEAN_STAGE_TIMEOUT (scripts/translate.sh's, per stage), and AIR2LEAN_FUZZ_SHRINK_BUDGET (150 probes;
# 0: no shrinking) and AIR2LEAN_FUZZ_SHRINK_SECONDS (900) per failing seed.
# --heavy needs AIR2LEAN_ZIG_NATIVE (stock Zig) and AIR2LEAN_ZIG_AIR (patched Zig), and
# AIR2LEAN_ZIG_VERSION for a version other than the newest (the reference outcomes follow its safety
# checks, zig_gen.py LEGACY_CHECKS; --campaign sets it). It runs compilers and Lean sequentially;
# wrap the whole invocation in one scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/fuzz
export PYTHONDONTWRITEBYTECODE=1

stages=(native translate lean)

# The reference follows AIR2LEAN_ZIG_VERSION's safety checks, and on Zig 0.14.1 accepts any native
# outcome of an unchecked illegal input (`LEGACY_CHECKS`): the stock compiler must be that version.
native_version_ok() {
  local v
  [ -n "${AIR2LEAN_ZIG_VERSION:-}" ] || return 0
  v=$("$AIR2LEAN_ZIG_NATIVE" version)
  if [ "$v" != "$AIR2LEAN_ZIG_VERSION" ]; then
    echo "AIR2LEAN_ZIG_NATIVE is Zig $v, AIR2LEAN_ZIG_VERSION is $AIR2LEAN_ZIG_VERSION" >&2
    exit 2
  fi
  # Match scripts/diff.sh. These compilers cannot link the SDK discovered by
  # xcrun on recent macOS. Use Zig's bundled stubs for this invocation only.
  if [[ "$v" = 0.14.1 || "$v" = 0.15.2 ]] && [ "$(uname -s)" = Darwin ]; then
    fuzz_sdk_dir=$(mktemp -d "${TMPDIR:-/tmp}/air2lean-fuzz-sdk.XXXXXX")
    trap 'rm -f "$fuzz_sdk_dir/xcrun"; rmdir "$fuzz_sdk_dir"' EXIT
    ln -s /usr/bin/false "$fuzz_sdk_dir/xcrun"
    export PATH="$fuzz_sdk_dir:$PATH"
  fi
}

# Every compiler, harness, Lean run and shrinker is a bounded stage (`workflow_run_stage`: its own
# process group, stopped at the time limit and by these traps), so no run leaves a process behind.
. scripts/workflow-common.sh
workflow_stage_timeout=${AIR2LEAN_FUZZ_STAGE_TIMEOUT:-900} workflow_stage_grace=15
case "$workflow_stage_timeout" in *[!0-9]*) echo 'AIR2LEAN_FUZZ_STAGE_TIMEOUT must be whole seconds' >&2; exit 2 ;; esac
trap 'workflow_interrupt 129' HUP
trap 'workflow_interrupt 130' INT
trap 'workflow_interrupt 143' TERM

# Run the stages of one emitted case directory; `failing` is the first failing stage, or empty. (Not
# printed: in a command substitution the traps above would not reach the running stage.)
failing=''
first_failure() {
  local dir=$1 zig module namespace extra=() targs arg
  failing=''
  zig=$(find "$dir" -maxdepth 1 -name 'fuzz_[a-z]*.zig' -print -quit)
  module=$(basename "$zig" .zig)
  namespace="Fuzz${module#fuzz_}"
  if [ -f "$dir/driver.zig" ]; then
    # ext: illegal behaviour is an expected outcome, so a harness runs every input and prints one
    # outcome line each (a panic's safety check by name); `verify` compares them with the reference.
    native_ext "$dir" >"$dir/native.log" 2>&1 || { failing=native; return 0; }
    targs=$(python3 -c 'import json, sys; print("\n".join(json.load(open(sys.argv[1]))["translate_args"]))' \
      "$dir/expected.json") || { echo "error: cannot read translate_args of $dir/expected.json" >"$dir/translate.log"; failing=translate; return 0; }
    while IFS= read -r arg; do [ -z "$arg" ] || extra+=("$arg"); done <<<"$targs"
  elif ! workflow_run_stage "$AIR2LEAN_ZIG_NATIVE" test "$zig" -OReleaseSafe >"$dir/native.log" 2>&1; then
    failing=native; return 0
  fi
  # translate.sh bounds each of its own stages, the first of which builds ZigLean on a fresh tree.
  if ! workflow_stage_timeout=0 workflow_run_stage scripts/translate.sh "$zig" -o "$dir/Gen.lean" --namespace "$namespace" \
      ${extra[@]+"${extra[@]}"} --zig-air "$AIR2LEAN_ZIG_AIR" --overwrite >"$dir/translate.log" 2>&1; then
    failing=translate; return 0
  fi
  if ! python3 "$here/zig_gen.py" lean-checks "$dir/expected.json" "$dir/Gen.lean" "$namespace" \
      "$dir/Check.lean" >"$dir/lean.log" 2>&1 \
      || ! workflow_run_stage lake env lean "$dir/Check.lean" >"$dir/lean.out" 2>>"$dir/lean.log"; then
    cat "$dir/lean.out" >>"$dir/lean.log" 2>/dev/null || true
    failing=lean; return 0
  fi
  if [ -f "$dir/driver.zig" ] && ! python3 "$here/zig_gen.py" verify lean "$dir/expected.json" "$dir/lean.out" \
      >>"$dir/lean.log" 2>&1; then
    failing=lean
  fi
}

# Build an ext case's harness with the stock Zig and compare its outcome lines on the host. With
# AIR2LEAN_FUZZ_X86_IMAGE (a linux/amd64 Docker image without an ENTRYPOINT; the harness is static),
# the harness is also cross-built for x86_64-linux, the translation's target, and run in a
# `--platform linux/amd64` container (Rosetta on Apple silicon, docs/rosetta.md).
# `zig_gen.py harness` runs it: a harness that ends early (a crash after unchecked illegal behaviour,
# Zig 0.14.1's `@intFromFloat`) gets a `FUZZEXIT <status>` line and starts again after that input;
# `verify` accepts a crash only at an input whose reference outcome is unchecked illegal behaviour,
# and only after the run's `FUZZSTART` marker.
native_ext() {
  local dir=$1 cache
  cache=${AIR2LEAN_FUZZ_ZIG_CACHE:-$dir/zig-cache}
  workflow_run_stage "$AIR2LEAN_ZIG_NATIVE" build-exe "$dir/driver.zig" -OReleaseSafe -femit-bin="$dir/driver" \
    --cache-dir "$cache" --global-cache-dir "$cache" || return 1
  workflow_run_stage python3 "$here/zig_gen.py" harness "$dir/expected.json" "$dir/native.out" -- "$dir/driver" || return 1
  python3 "$here/zig_gen.py" verify native "$dir/expected.json" "$dir/native.out" || return 1
  [ -n "${AIR2LEAN_FUZZ_X86_IMAGE:-}" ] || return 0
  # The Mac cannot tell what the Docker engine is; -z norelro is harmless elsewhere.
  AIR2LEAN_ROSETTA=1 . scripts/rosetta.sh
  workflow_run_stage "$AIR2LEAN_ZIG_NATIVE" build-exe "$dir/driver.zig" -OReleaseSafe -target x86_64-linux -mcpu=baseline \
    ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -femit-bin="$dir/driver-x86_64-linux" \
    --cache-dir "$cache" --global-cache-dir "$cache" || return 1
  # 125-127: Docker could not start the harness.
  workflow_run_stage python3 "$here/zig_gen.py" harness "$dir/expected.json" "$dir/native-x86_64-linux.out" --not-started 125,126,127 -- \
    docker run --rm --platform linux/amd64 -v "$dir:/case:ro" "$AIR2LEAN_FUZZ_X86_IMAGE" /case/driver-x86_64-linux || return 1
  python3 "$here/zig_gen.py" verify native "$dir/expected.json" "$dir/native-x86_64-linux.out" || return 1
}

# A failure's normalized first error (paths, function names and numbers removed), so shrinking
# keeps the same failure rather than any failure at the same stage. Which pass of Lean's code
# generator or elaborator runs out of budget depends on the definition's size and on the Zig version
# (`«LCNF»` on 0.17.1, `whnf` for seed 127 on 0.16.0), so the pass name is removed too.
signature() {
  local dir=$1 stage=$2
  # translate.sh ends with its own "error: ..." line; the cause is the line before it.
  { case "$stage" in
      native) grep -E -m1 'error:' "$dir/native.log" ;;
      translate) grep -E -m1 'Gen\.lean:[0-9]+:[0-9]+: error' "$dir/translate.log" \
                   || grep -E -B1 -m1 '^error: ' "$dir/translate.log" | head -1 ;;
      *) grep -E -m1 'error' "$dir/lean.log" ;;
    esac || true; } \
    | sed -E 's#^.*\.(json|zig|lean)(:[0-9]+)*: ##; s#fuzz_[a-z][0-9]+\.[A-Za-z0-9_]+: ##; s#fuzz_[a-z][0-9]+#S#g; s#[0-9]+#N#g; s#timeout at `[^`]*`#timeout at `PASS`#'
}

case "${1:-}" in
  --light)
    python3 -m unittest discover -s "$here" -p 'test_*.py' -v
    python3 "$here/zig_gen.py" light --seeds "${2:-300}"
    python3 "$here/zig_gen.py" light --seeds "${2:-300}" --profile wide
    python3 "$here/zig_gen.py" light --seeds "${2:-300}" --profile ext
    python3 "$here/zig_gen.py" light --seeds "${2:-300}" --profile lang
    python3 "$here/zig_gen.py" light --seeds "${2:-300}" --profile mem
    python3 "$here/zig_gen.py" light --seeds "${2:-300}" --profile conc
    ;;
  --native)
    # The native stage only (the generator and the reference evaluator against stock Zig): no
    # exporter, no Lean. An ext/lang seed's outcomes must equal the reference on every input.
    [ "$#" -ge 2 ] || { echo 'usage: check.sh --native OUT_DIR [START] [COUNT] [PROFILE]' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}"
    native_version_ok
    out=$2 start=${3:-0} count=${4:-5} profile=${5:-lang} failed=0
    case "$start$count" in *[!0-9]*) echo 'START and COUNT must be whole numbers' >&2; exit 2 ;; esac
    mkdir -p "$out"
    out=$(cd -- "$out" && pwd)
    for ((seed = start; seed < start + count; seed++)); do
      case_dir="$out/$profile-seed-$seed"
      rm -rf "$case_dir"
      python3 "$here/zig_gen.py" emit "$seed" "$case_dir" --profile "$profile" >/dev/null
      zig=$(find "$case_dir" -maxdepth 1 -name 'fuzz_[a-z]*.zig' -print -quit)
      if if [ -f "$case_dir/driver.zig" ]; then native_ext "$case_dir"; else workflow_run_stage "$AIR2LEAN_ZIG_NATIVE" test "$zig" -OReleaseSafe; fi \
          >"$case_dir/native.log" 2>&1; then
        echo "$profile seed $seed: native ok"
      else
        failed=1; echo "$profile seed $seed: native FAILED [$(signature "$case_dir" native)] (logs in $case_dir)"
      fi
    done
    exit "$failed"
    ;;
  --air)
    [ "$#" -ge 2 ] || { echo 'usage: check.sh --air BINARY [SEEDS] [SAVE_DIR] [ZIG_VERSION]' >&2; exit 2; }
    python3 "$here/air_fuzz.py" replay "$2"
    extra=()
    if [ -n "${4:-}" ]; then extra=(--save "$4" --report "$4/report.json"); mkdir -p "$4"; fi
    # ZIG_VERSION: that version's seeds and committed AIR only (default: the mixed corpus), after
    # the type sweep over its tags.
    if [ -n "${5:-}" ]; then
      python3 "$here/air_fuzz.py" sweep "$2" --zig-version "$5" ${4:+--save "$4"}
      extra+=(--zig-version "$5")
    fi
    python3 "$here/air_fuzz.py" run "$2" --seeds "${3:-200}" ${extra[@]+"${extra[@]}"}
    ;;
  --reproduces)
    [ "$#" -ge 3 ] || { echo 'usage: check.sh --reproduces CASE_DIR STAGE [SIG]' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}" "${AIR2LEAN_ZIG_AIR:?set the patched Zig}"
    native_version_ok
    first_failure "$2"
    [ "$failing" = "$3" ] || exit 0
    [ -z "${4:-}" ] || [ "$(signature "$2" "$3")" = "$4" ] || exit 0
    exit 1
    ;;
  --heavy)
    [ "$#" -ge 2 ] || { echo 'usage: check.sh --heavy OUT_DIR [START] [COUNT] [PROFILE]' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}" "${AIR2LEAN_ZIG_AIR:?set the patched Zig}"
    native_version_ok
    out=$2 start=${3:-0} count=${4:-} profile=${5:-core} failed=0
    case "$profile" in core|wide|ext|lang|mem|conc) ;; *) echo 'PROFILE must be core, wide, ext, lang, mem or conc' >&2; exit 2 ;; esac
    # Each seed costs an AIR export, a translation and a Lean run; a range is capped unless
    # overridden. Without COUNT the run starts seeds for AIR2LEAN_FUZZ_SECONDS (default 60) and
    # says how many it ran.
    max=${AIR2LEAN_FUZZ_HEAVY_MAX:-50} seconds=0 shrink_seconds=${AIR2LEAN_FUZZ_SHRINK_SECONDS:-900}
    [ -n "$count" ] || { count=$max seconds=${AIR2LEAN_FUZZ_SECONDS:-60}; }
    case "$start$count$seconds$shrink_seconds" in *[!0-9]*)
      echo 'START, COUNT, AIR2LEAN_FUZZ_SECONDS and AIR2LEAN_FUZZ_SHRINK_SECONDS must be whole numbers' >&2; exit 2 ;;
    esac
    [ "$count" -le "$max" ] || { echo "COUNT $count exceeds the cap $max (AIR2LEAN_FUZZ_HEAVY_MAX)" >&2; exit 2; }
    mkdir -p "$out"
    out=$(cd -- "$out" && pwd)
    SECONDS=0
    for ((seed = start; seed < start + count; seed++)); do
      if [ "$seconds" -gt 0 ] && [ "$SECONDS" -ge "$seconds" ]; then break; fi
      case_dir="$out/$profile-seed-$seed"
      rm -rf "$case_dir"
      python3 "$here/zig_gen.py" emit "$seed" "$case_dir" --profile "$profile" >/dev/null
      first_failure "$case_dir"
      stage=$failing
      if [ -z "$stage" ]; then echo "$profile seed $seed: ok"; continue; fi
      failed=1
      sig=$(signature "$case_dir" "$stage")
      if [ "${AIR2LEAN_FUZZ_SHRINK_BUDGET:-150}" = 0 ]; then
        echo "$profile seed $seed: $stage failed [$sig] (logs in $case_dir)"; continue
      fi
      echo "$profile seed $seed: $stage failed [$sig]; shrinking (logs in $case_dir)"
      # A failure that does not reproduce (flaky) is reported, not fatal to the remaining seeds.
      # Every probe is a full pipeline run, so shrinking is capped in probes and in seconds; the
      # smallest reproducer so far is kept. The stage limit only catches a stuck shrinker.
      # A probe stops its own stage first, hence the longer grace.
      if workflow_stage_timeout=$((shrink_seconds + 3 * workflow_stage_timeout)) workflow_stage_grace=40 \
          workflow_run_stage python3 "$here/zig_gen.py" shrink "$case_dir/program.json" \
          --budget "${AIR2LEAN_FUZZ_SHRINK_BUDGET:-150}" --seconds "$shrink_seconds" \
          --command "bash $here/check.sh --reproduces {dir} $stage ${sig:+$(printf '%q' "$sig")}" "$out/shrunk-$profile-$seed"; then
        first_failure "$out/shrunk-$profile-$seed"
      else
        echo "$profile seed $seed: $stage failure did not reproduce for shrinking"
      fi
    done
    [ "$seconds" = 0 ] || echo "$profile: seeds $start-$((seed - 1)) in ${SECONDS}s (time budget ${seconds}s)"
    exit "$failed"
    ;;
  --campaign)
    # A larger heavy run of one Zig version: the version's stock and patched compilers
    # (scripts/cas.py host-zig, scripts/zig-air.sh), seeds in chunks of the --heavy cap, a summary
    # line per seed in OUT_DIR/summary-ZIG_VERSION-PROFILE.txt. Ends with the count of failing seeds;
    # a failing seed does not stop the run or fail it, a seed without a result line does. Wrap it in
    # one scripts/build-guard.py like --heavy.
    [ "$#" -ge 6 ] || { echo 'usage: check.sh --campaign OUT_DIR ZIG_VERSION PROFILE START COUNT' >&2; exit 2; }
    out=$2 version=$3 profile=$4 start=$5 count=$6
    case "$start$count" in *[!0-9]*) echo 'START and COUNT must be whole numbers' >&2; exit 2 ;; esac
    AIR2LEAN_ZIG_NATIVE=$(python3 -B scripts/cas.py host-zig "$version" | tail -1)
    AIR2LEAN_ZIG_AIR=$(scripts/zig-air.sh "$version" | tail -1)
    # Failures are shrunk afterwards, one by one (`zig_gen.py shrink`): a campaign only records them.
    # scripts/translate.sh checks the patched compiler against AIR2LEAN_ZIG_VERSION.
    export AIR2LEAN_ZIG_VERSION=$version AIR2LEAN_ZIG_NATIVE AIR2LEAN_ZIG_AIR AIR2LEAN_FUZZ_SHRINK_BUDGET=${AIR2LEAN_FUZZ_SHRINK_BUDGET:-0} \
      AIR2LEAN_FUZZ_ZIG_CACHE=${AIR2LEAN_FUZZ_ZIG_CACHE:-$out/zig-cache-$version}
    chunk=${AIR2LEAN_FUZZ_HEAVY_MAX:-50}
    mkdir -p "$out"
    out=$(cd -- "$out" && pwd) summary="$out/summary-$version-$profile.txt"
    # The summary accumulates campaigns; this one's count starts after the lines already there.
    before=0
    [ ! -f "$summary" ] || before=$(wc -l <"$summary")
    echo "campaign: Zig $version $profile seeds $start-$((start + count - 1)) at $(git rev-parse HEAD)" | tee -a "$summary"
    for ((first = start; first < start + count; first += chunk)); do
      n=$((start + count - first)); [ "$n" -le "$chunk" ] || n=$chunk
      # A stage without a time limit of its own (each seed's stages have one), so a signal stops it.
      # shellcheck disable=SC2016
      workflow_stage_timeout=0 workflow_stage_grace=40 workflow_run_stage bash -c \
        'summary=$1; shift; bash "$@" 2>&1 | tee -a "$summary" | grep -E "^[a-z]+ seed [0-9]+: "' campaign \
        "$summary" "$here/check.sh" --heavy "$out/$version" "$first" "$n" "$profile" || true
    done
    failed=$(tail -n +"$((before + 1))" "$summary" | grep -cE "^$profile seed [0-9]+: [a-z]+ failed" || true)
    passed=$(tail -n +"$((before + 1))" "$summary" | grep -cE "^$profile seed [0-9]+: ok$" || true)
    # A chunk that died (a tool missing, a killed shell) leaves seeds without a result line.
    missing=$((count - failed - passed))
    echo "campaign done: Zig $version $profile: $failed failing seeds, $missing without a result" | tee -a "$summary"
    [ "$missing" = 0 ]
    ;;
  --control)
    [ "$#" -ge 2 ] || { echo 'usage: check.sh --control OUT_DIR' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}" "${AIR2LEAN_ZIG_AIR:?set the patched Zig}"
    native_version_ok
    mkdir -p "$2"
    missed=0
    # One control program per family of seeded bugs (`zig_gen.py control --profile`).
    for profile in ext mem conc; do
      dir=$(cd -- "$2" && pwd)/control-$profile
      rm -rf "$dir"
      zig=$(python3 "$here/zig_gen.py" control --profile "$profile" "$dir")
      module=$(basename "$zig" .zig)
      namespace="Fuzz${module#fuzz_}"
      first_failure "$dir"
      stage=$failing
      [ -z "$stage" ] || { echo "control $profile: the unchanged program fails at $stage (logs in $dir)"; exit 1; }
      echo "control $profile: the unchanged translation agrees with native on every input"
      bugs=$(python3 "$here/zig_gen.py" control --profile "$profile") && [ -n "$bugs" ] \
        || { echo "control $profile: no seeded bugs listed"; exit 1; }
      # Each seeded model bug must still elaborate (it is a wrong model, not a broken file) and must
      # change an outcome line, which `verify` then reports.
      while IFS= read -r bug; do
        python3 "$here/zig_gen.py" lean-checks "$dir/expected.json" "$dir/Gen.lean" "$namespace" "$dir/Check-$bug.lean" \
          --seed-bug "$bug" >"$dir/$bug.log" 2>&1 && workflow_run_stage lake env lean "$dir/Check-$bug.lean" >"$dir/$bug.out" 2>>"$dir/$bug.log" \
          || { echo "control $bug: the seeded bug could not be applied (logs in $dir)"; missed=1; continue; }
        if python3 "$here/zig_gen.py" verify lean "$dir/expected.json" "$dir/$bug.out" >>"$dir/$bug.log" 2>&1; then
          echo "control $bug: NOT caught"; missed=1
        else
          echo "control $bug: caught [$(grep -m1 '^error: ' "$dir/$bug.log")]"
        fi
      done <<<"$bugs"
    done
    exit "$missed"
    ;;
  --regressions)
    [ "$#" -ge 2 ] || { echo 'usage: check.sh --regressions OUT_DIR' >&2; exit 2; }
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock host Zig}" "${AIR2LEAN_ZIG_AIR:?set the patched Zig}"
    native_version_ok
    mkdir -p "$2"
    out=$(cd -- "$2" && pwd) failed=0
    # A committed generated-program reproducer records the stage it fails at (none once fixed) and
    # the normalized error; a different result means the record is stale or the bug is back.
    for case in "$here"/regressions/zig-*/; do
      [ -f "$case/program.json" ] || continue
      name=$(basename "$case") dir="$out/$(basename "$case")"
      rm -rf "$dir"
      python3 "$here/zig_gen.py" case "$case/program.json" "$dir" >/dev/null
      want=$(python3 "$here/zig_gen.py" recorded "$case/case.json")
      first_failure "$dir"
      stage=$failing
      got="${stage:-pass}${stage:+ [$(signature "$dir" "$stage")]}"
      if [ "$got" = "$want" ]; then echo "$name: $got (as recorded)"; else echo "$name: $got, recorded: $want"; failed=1; fi
    done
    exit "$failed"
    ;;
  *)
    echo 'usage: check.sh --light [SEEDS]|--air BINARY [SEEDS] [SAVE_DIR] [ZIG_VERSION]|--heavy OUT_DIR [START] [COUNT] [PROFILE]|--native OUT_DIR [START] [COUNT] [PROFILE]|--campaign OUT_DIR ZIG_VERSION PROFILE START COUNT|--control OUT_DIR|--regressions OUT_DIR|--reproduces CASE_DIR STAGE' >&2
    exit 2
    ;;
esac
