#!/usr/bin/env bash
# Split bodies (docs/generated-code.md §Split bodies). Needs a built translator and the patched
# Zig 0.17.1 (AIR2LEAN_ZIG_AIR); exports fresh AIR, nothing is retained. Every translation is
# written and its shape checked first; then the modules that must elaborate are built as workspaces
# of the proof-fixture package (scripts/fixtures.py workspace, docs/build-cache.md#proof-fixtures),
# which set no Lean option, so Lean's default limits apply; then the gates and the mutants run
# against those modules.
#   - emit_large.zig: the default translation splits the long bodies (those scale1, scale2 and
#     scale4 call, the 96-arm switch of wide) and keeps small's whole; it elaborates under Lean's
#     default limits; the three scale bodies grow linearly (shape.py --scaling).
#   - The same AIR with --split-weight 4 splits small's too; Agree.lean checks both translations
#     against the values `zig test emit_large.zig` checks natively, compiled (#guard) and in the
#     kernel (decide). Its certificate report excludes the split functions ("a split body")
#     and certifies the rest.
#   - global-init's AIR with --split-weight 2 splits `bump`; its unchanged proofs
#     (tests/roadmap/global-init/GlobalInit/Proofs.lean, `unfold bump; fsym`) elaborate against it.
#   - The Q01 fuzz reproducers (ext seeds 108 and 140, seed 127 of the old profile), whose single
#     translated function exceeded the code generator's heartbeats, translate and elaborate.
#   - Recursive groups: clique.zig's two rings of straight-line recursive functions, each one
#     `mutual` block above the measured group bounds as first lowered, translate with their
#     heads in `prefix` parts outside the block, elaborate and agree with native
#     (CliqueAgree.lean); without the bounds they time out (mutants.sh). tally.zig's one contract
#     (TallySpec.lean, fsym) holds against its whole and its split translation, and both agree with
#     native (TallyAgree.lean); a prefix part returning its values out of order fails it
#     (mutants.sh). Rings of measure_groups.py within the bounds stay whole, rings above them are
#     split, and a ring still above the member bound after splitting is rejected with
#     RECURSIVE_GROUP_LIMIT (CLI and --diagnostics-json).
#   - Large enums (big_enum.py, BigEnum.lean): enums of up to 256 items and non-exhaustive ones of
#     300 names elaborate, and their helpers (one balanced tag tree) agree with Zig's names.
#   --native   zig test emit_large.zig, clique.zig and tally.zig with a stock Zig 0.17.1
#              (AIR2LEAN_ZIG_NATIVE)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/emit-large
case "${1:-}" in
  --native)
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig 0.17.1}"
    "$AIR2LEAN_ZIG_NATIVE" test "$here/emit_large.zig" -OReleaseSafe
    "$AIR2LEAN_ZIG_NATIVE" test "$here/clique.zig" -OReleaseSafe
    "$AIR2LEAN_ZIG_NATIVE" test "$here/tally.zig" -OReleaseSafe
    exit 0 ;;
  '') ;;
  *) echo 'usage: check.sh [--native]' >&2; exit 2 ;;
esac
: "${AIR2LEAN_ZIG_AIR:?set the patched Zig 0.17.1}"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
# Lake runs up to LEAN_NUM_THREADS Lean processes at once (scripts/build-guard.py sets it; unset, it
# is the core count): as many as the memory budget holds, at up to 3.5 GiB for a translation.
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-$(python3 -B scripts/par.py --print-jobs --mem-mib 3584)}
export LEAN_NUM_THREADS
python3 -B scripts/lean-deps.py --build tests/roadmap/emit-large tests/roadmap/global-init
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym (mutants)
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-emit-large.XXXXXX")
trap 'rm -rf "$work"' EXIT
# The sources of the workspace `emit-large`: each translation $gen/NAMESPACE/Gen.lean.
gen=$work/gen
mkdir "$gen"

mkdir "$work/air"
ZIG_AIR_JSON_DIR="$work/air" ZIG_AIR_JSON_FILTER="emit_large." "$AIR2LEAN_ZIG_AIR" build-obj \
  -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/emit_large.zig"
mkdir "$gen/EmitLarge" "$gen/EmitLargeSplit"
"$translator" "$work/air" -o "$gen/EmitLarge/Gen.lean" --namespace EmitLarge --prefix emit_large.
"$translator" "$work/air" -o "$gen/EmitLargeSplit/Gen.lean" --namespace EmitLargeSplit \
  --prefix emit_large. --split-weight 4 \
  --air-certificate "$work/Cert.lean" --air-certificate-import EmitLargeSplit.Gen
# A split function is outside the AIR certificate fragment (Certificate.fragment), with its reason;
# the rest of the program is still certified (the report; the certificate itself is not elaborated).
python3 -B - "$work/Cert.lean" "$gen/EmitLargeSplit/Gen.lean" <<'EOF'
import re, sys
cert, gen = (open(p).read() for p in sys.argv[1:])
excluded = set(re.findall(r"^\* `emit_large\.(\w+)`: a split body ", cert, re.M))
split = set(re.findall(r"^def (\w+)\.part\w* ", gen, re.M))
assert excluded == split and 'wide' in split, (excluded, split)
assert re.search(r"^theorem arm_run ", cert, re.M), 'arm is certified'
EOF
python3 -B "$here/shape.py" --whole "$gen/EmitLarge/Gen.lean" @small
python3 -B "$here/shape.py" --split "$gen/EmitLarge/Gen.lean" wide
python3 -B "$here/shape.py" --split "$gen/EmitLargeSplit/Gen.lean" @small
python3 -B "$here/shape.py" --scaling "$gen/EmitLarge/Gen.lean"

# An existing fsym proof over a split body: global-init's own proofs, unchanged.
mkdir "$gen/GlobalInit"
"$translator" tests/roadmap/global-init/air/0.16.0 --profile legacy-abi64-le -o "$gen/GlobalInit/Gen.lean" \
  --namespace GlobalInit --prefix global_init. --split-weight 2
python3 -B "$here/shape.py" --split "$gen/GlobalInit/Gen.lean" bump
cp tests/roadmap/global-init/GlobalInit/Proofs.lean "$gen/GlobalInit/"

# The fuzz reproducers, from their committed AIR (exports.json: the closure of each `fuzz_e*`).
for seed in 108 140 127; do
  ns=Fuzze$seed
  mkdir "$gen/$ns"
  "$translator" "$here/air/fuzz_e$seed" -o "$gen/$ns/Gen.lean" --namespace "$ns" \
    --prefix "fuzz_e$seed." --allocator-model translated
  python3 -B "$here/shape.py" --split "$gen/$ns/Gen.lean" work
done

# Recursive groups (docs/generated-code.md §Split bodies). A recursive declaration group is one
# `mutual` block. One above the measured bounds (measure_groups.py) as first lowered is lowered
# again with the head of each statement list that calls no group member split off into a
# `prefix` part outside the block; one still above them is rejected before anything is written.
# clique.zig's rings of 4 and 8 straight-line members (`inline for` steps, so a block per step)
# are above the bounds whole: each member's body is now a `prefix` call and the recursive call in
# the block, the translation elaborates under Lean's default limits, and CliqueAgree.lean checks
# the native results.
mkdir "$work/clique-air" "$gen/Clique"
ZIG_AIR_JSON_DIR="$work/clique-air" ZIG_AIR_JSON_FILTER="clique." "$AIR2LEAN_ZIG_AIR" build-obj \
  -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/clique.zig"
"$translator" "$work/clique-air" -o "$gen/Clique/Gen.lean" --namespace Clique --prefix clique.
python3 -B "$here/shape.py" --prefix "$gen/Clique/Gen.lean" 12
cp "$here/CliqueAgree.lean" "$gen/"

# One contract over a whole and a split recursive body: tally.zig translated at the default
# bounds (whole) and with the group weight bound below its body (`tally.prefix0`); TallySpec.lean,
# the same file, elaborates against each (fsym, existing rules), and TallyAgree.lean checks the
# native results. (The proof file is not `Tally.lean`: a module `Tally` beside the gate's
# `Tally.Gen` would make Lean look for `Tally.Gen` in the gate's own output directory.)
mkdir "$work/tally-air"
ZIG_AIR_JSON_DIR="$work/tally-air" ZIG_AIR_JSON_FILTER="tally." "$AIR2LEAN_ZIG_AIR" build-obj \
  -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/tally.zig"
for variant in whole split; do
  mkdir -p "$work/$variant/Tally"
  args=("$work/tally-air" -o "$work/$variant/Tally/Gen.lean" --namespace Tally --prefix tally.)
  [ "$variant" = whole ] || args+=(--split-group-weight 3)
  "$translator" "${args[@]}"
  if [ "$variant" = whole ]; then python3 -B "$here/shape.py" --whole "$work/$variant/Tally/Gen.lean" tally
  else python3 -B "$here/shape.py" --prefix "$work/$variant/Tally/Gen.lean" 1; fi
  cp "$here/TallyAgree.lean" "$work/$variant/"
done

# Rings of measure_groups.py: `ring MODE MEMBERS STEPS SPLIT DEFINITIONS WEIGHT OUTCOME` (SPLIT:
# a --split-weight, or - for the default; DEFINITIONS and WEIGHT: the group the translator reports
# at the smallest group bounds, after splitting; OUTCOME: `whole`, within the bounds as first
# lowered and emitted unchanged; `prefix`, above them and split, a `prefix` part per member; or
# `reject`, above them even split). Each translation elaborates under Lean's default limits.
ring() {
  local mode=$1 members=$2 steps=$3 split=$4 defs=$5 weight=$6 outcome=$7
  local name=Ring$mode$members$steps${split/-/d}
  local d=$work/$name
  mkdir "$d" "$d/air"
  python3 -B "$here/measure_groups.py" --zig "$mode" "$members" "$steps" >"$d/ring.zig"
  (cd "$d" && ZIG_AIR_JSON_DIR="$d/air" ZIG_AIR_JSON_FILTER="ring." \
    "$AIR2LEAN_ZIG_AIR" build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
    -target x86_64-linux -mcpu=baseline ring.zig)
  local args=("$d/air" --namespace "$name" --prefix ring.)
  [ "$split" = - ] || args+=(--split-weight "$split")
  "$translator" "${args[@]}" -o "$d/Size.lean" --split-group-weight 2 \
    --split-group-members 1 >"$d/size.log" 2>&1 || true
  grep -q "\`mutual\` block of $defs definitions of total weight $weight," "$d/size.log" \
    || { cat "$d/size.log" >&2; echo "emit-large: $name is not $defs/$weight" >&2; exit 1; }
  status=0
  "$translator" "${args[@]}" -o "$d/Gen.lean" >"$d/gen.log" 2>&1 || status=$?
  case $outcome in
    whole|prefix)
      [ "$status" -eq 0 ] || { cat "$d/gen.log" >&2; exit 1; }
      if [ "$outcome" = whole ]; then
        ! grep -q '^def [^ ]*\.prefix[0-9]* ' "$d/Gen.lean" \
          || { echo "emit-large: $name is split" >&2; exit 1; }
      else python3 -B "$here/shape.py" --prefix "$d/Gen.lean" "$members"; fi
      mkdir "$gen/$name"
      mv "$d/Gen.lean" "$gen/$name/" ;;
    reject)
      [ "$status" -eq 1 ] && grep -q "^RECURSIVE_GROUP_LIMIT: .* above the bound for one Lean command \
(64 definitions, weight 256)" "$d/gen.log" && [ ! -e "$d/Gen.lean" ] \
        || { cat "$d/gen.log" >&2; echo "emit-large: $name not rejected" >&2; exit 1; }
      status=0
      "$translator" --diagnostics-json "$d/air" >"$d/diag.json" || status=$?
      python3 -B - "$status" "$d/diag.json" <<'EOF' \
        || { echo "emit-large: $name: no RECURSIVE_GROUP_LIMIT diagnostic" >&2; exit 1; }
import json, sys
hits = [d for d in json.load(open(sys.argv[2]))["diagnostics"] if d["code"] == "RECURSIVE_GROUP_LIMIT"]
assert sys.argv[1] == "1" and hits and all(
    (d["phase"], d["category"]) == ("program", "resource_limit") for d in hits), hits
EOF
      ;;
  esac
}
ring mm 1 41 - 1 3 whole         # the weight bound: one member of weight 255 (fails at 298)
ring mm 1 42 - 1 3 prefix        # one step over (261 whole)
ring cm 8 12 - 8 24 whole        # the `Zig.CM` weight bound: eight members of 520 (fail at 608)
ring cm 8 40 - 8 24 prefix       # 1656 whole
ring m 8 200 - 8 24 prefix       # `Zig.M`, an accumulator passed to the call: 6552 whole
ring mm 1 26 3 1 3 prefix        # the member bound alone: 80 definitions whole
ring mm 64 1 - 64 192 prefix     # the member bound after splitting (704 whole)
ring mm 65 1 - 65 195 reject     # above it even split

# Large enums (docs/generated-code.md §Enums and unions; M04): big_enum.py's enums of every size
# up to a full `u8`, dense, sparse and unordered `u16` tags, all 256 `i8` tags declared shuffled,
# and non-exhaustive ones of 200 (`u8`) and 300 (`u16`) names, each with the functions that use
# every emitted helper (`ofInt?`, `isNamed`, `tagName`, `Enc`, `Packed`), translated and
# elaborated under Lean's default limits: the helpers are one balanced tag tree (`Zig.TagTree`),
# logarithmic in the number of names. BigEnum.lean checks them against the fresh translations:
# every value's tag decodes back to it, an unnamed tag panics, fsym derives each exhaustive enum's
# LawfulEnc (a store) and LawfulPacked, and the non-exhaustive isNamed and tagName.
for kn in dense3:Dense3 dense120:Dense120 dense128:Dense128 dense256:Dense256 sparse:Sparse \
    signed:Signed open200:Open200 openwide:Openwide; do
  k=${kn%%:*} ns=BigEnum${kn#*:}
  d=$work/big-$k
  mkdir -p "$d/air" "$gen/$ns"
  python3 -B "$here/big_enum.py" "$k" "$d/big_enum.zig"
  (cd "$d" && ZIG_AIR_JSON_DIR="$d/air" ZIG_AIR_JSON_FILTER="big_enum." \
    "$AIR2LEAN_ZIG_AIR" build-obj -fno-emit-bin -OReleaseSafe -fno-error-tracing \
    -target x86_64-linux -mcpu=baseline big_enum.zig)
  "$translator" "$d/air" -o "$gen/$ns/Gen.lean" --namespace "$ns" --prefix big_enum.
done

# Every module above that must elaborate, over this run's translations (the build fails unless each
# is up to date with the sources just written), and the theorem files, compiled and audited
# (axioms, sorry, kernel replay; the gates of this run share the replay of the ZigLean modules)
# against those modules.
workspaces=$repo_root/tests/roadmap/.lake/workspaces lib=.lake/build/lib/lean
build_and_gate() {  # build_and_gate WORKSPACE SRC THEOREM-FILE...
  local name=$1 file
  python3 -B scripts/fixtures.py workspace "$name" --src "$2"
  for file in "${@:3}"; do
    python3 -B scripts/theorem_universe.py gate "$here/$file.lean" --root "$here" \
      --lean-path "$workspaces/$name/$lib" --output-dir "$work/universe-$file-$name" \
      --replay-cache "$work/replay-cache.json"
  done
}
build_and_gate emit-large "$gen" Agree BigEnum
for variant in whole split; do
  build_and_gate "emit-large-tally-$variant" "$work/$variant" TallySpec
done

# The designated mutants, elaborated on every run. Those of tally.zig and of the enums import their
# own changed module and, for the other enums, this run's modules of the workspace.
export LEAN_PATH="$workspaces/emit-large/$lib:$repo_root/$lib${LEAN_PATH:+:$LEAN_PATH}"
# Without the bounds clique.zig's rings are emitted whole and time out
# (recursive-group-bound-ignored).
bash "$here/mutants.sh" "$translator" "$work/clique-air" "$work" "${lean_cmd[@]}"
# A prefix part returns its live values out of order.
bash "$here/mutants.sh" --prefix-order "$work/split" "$work" "${lean_cmd[@]}"
# The tag tree: a node out of order, an item dropped.
bash "$here/enum_mutants.sh" "$gen" "${lean_cmd[@]}"
echo "emit-large: ok"
