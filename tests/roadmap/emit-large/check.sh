#!/usr/bin/env bash
# Split bodies (docs/generated-code.md §Split bodies). Needs a built translator and the patched
# Zig 0.17.1 (AIR2LEAN_ZIG_AIR); exports fresh AIR, nothing is retained.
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
#   - clique.zig: two rings of straight-line recursive functions, each one `mutual` block; the
#     default translation fits each block to one command's heartbeats, elaborates and agrees
#     natively (Agree.lean); without the group bound it times out (mutants.sh), and a group
#     bound that no split meets is rejected with RECURSIVE_GROUP_LIMIT.
#   --native   zig test emit_large.zig and clique.zig with a stock Zig 0.17.1 (AIR2LEAN_ZIG_NATIVE)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/emit-large
case "${1:-}" in
  --native)
    : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig 0.17.1}"
    "$AIR2LEAN_ZIG_NATIVE" test "$here/emit_large.zig" -OReleaseSafe
    "$AIR2LEAN_ZIG_NATIVE" test "$here/clique.zig" -OReleaseSafe
    exit 0 ;;
  '') ;;
  *) echo 'usage: check.sh [--native]' >&2; exit 2 ;;
esac
: "${AIR2LEAN_ZIG_AIR:?set the patched Zig 0.17.1}"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
python3 -B scripts/lean-deps.py --build "$here" tests/roadmap/global-init
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-emit-large.XXXXXX")
trap 'rm -rf "$work"' EXIT
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"

mkdir "$work/air"
ZIG_AIR_JSON_DIR="$work/air" ZIG_AIR_JSON_FILTER="emit_large." "$AIR2LEAN_ZIG_AIR" build-obj \
  -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/emit_large.zig"
mkdir "$work/EmitLarge" "$work/EmitLargeSplit"
"$translator" "$work/air" -o "$work/EmitLarge/Gen.lean" --namespace EmitLarge --prefix emit_large.
"$translator" "$work/air" -o "$work/EmitLargeSplit/Gen.lean" --namespace EmitLargeSplit \
  --prefix emit_large. --split-weight 4 \
  --air-certificate "$work/EmitLargeSplit/Cert.lean" --air-certificate-import EmitLargeSplit.Gen
# A split function is outside the AIR certificate fragment (Certificate.fragment), with its reason;
# the rest of the program is still certified (the report; the certificate itself is not elaborated).
python3 -B - "$work/EmitLargeSplit/Cert.lean" "$work/EmitLargeSplit/Gen.lean" <<'EOF'
import re, sys
cert, gen = (open(p).read() for p in sys.argv[1:])
excluded = set(re.findall(r"^\* `emit_large\.(\w+)`: a split body ", cert, re.M))
split = set(re.findall(r"^def (\w+)\.part\w* ", gen, re.M))
assert excluded == split and 'wide' in split, (excluded, split)
assert re.search(r"^theorem arm_run ", cert, re.M), 'arm is certified'
EOF
python3 -B "$here/shape.py" --whole "$work/EmitLarge/Gen.lean" @small
python3 -B "$here/shape.py" --split "$work/EmitLarge/Gen.lean" wide
python3 -B "$here/shape.py" --split "$work/EmitLargeSplit/Gen.lean" @small
python3 -B "$here/shape.py" --scaling "$work/EmitLarge/Gen.lean"

# Recursive groups (clique.zig): rings of 4 and 8 straight-line functions, each ring one
# `mutual` block. The default translation splits each ring until its block fits Lean's budget for
# one command, and it elaborates under the default limits.
mkdir "$work/clique-air" "$work/Clique"
ZIG_AIR_JSON_DIR="$work/clique-air" ZIG_AIR_JSON_FILTER="clique." "$AIR2LEAN_ZIG_AIR" build-obj \
  -fno-emit-bin -OReleaseSafe -fno-error-tracing -target x86_64-linux -mcpu=baseline "$here/clique.zig"
"$translator" "$work/clique-air" -o "$work/Clique/Gen.lean" --namespace Clique --prefix clique.
python3 -B - "$work/Clique/Gen.lean" <<'EOF'
import re, sys
gen = open(sys.argv[1]).read()
blocks = re.findall(r"^mutual$(.*?)^end$", gen, re.M | re.S)
parts = [len(re.findall(r"^def \S+\.part", b, re.M)) for b in blocks]
assert len(blocks) == 2 and all(parts), ('two rings, each split into parts', parts)
EOF
for ns in EmitLarge EmitLargeSplit Clique; do
  "${lean_cmd[@]}" -R "$work" -o "$work/$ns/Gen.olean" "$work/$ns/Gen.lean"
done
# Compiled and audited (axioms, sorry, kernel replay) against the fresh translations.
python3 -B scripts/theorem_universe.py gate "$here/Agree.lean" --root "$here" --lean-path "$work" \
  --output-dir "$work/universe"

# An existing fsym proof over a split body: global-init's own proofs, unchanged.
mkdir "$work/GlobalInit"
"$translator" tests/roadmap/global-init/air/0.16.0 --profile legacy-abi64-le -o "$work/GlobalInit/Gen.lean" \
  --namespace GlobalInit --prefix global_init. --split-weight 2
python3 -B "$here/shape.py" --split "$work/GlobalInit/Gen.lean" bump
"${lean_cmd[@]}" -R "$work" -o "$work/GlobalInit/Gen.olean" "$work/GlobalInit/Gen.lean"
"${lean_cmd[@]}" -R tests/roadmap/global-init tests/roadmap/global-init/GlobalInit/Proofs.lean

# The fuzz reproducers, from their committed AIR (exports.json: the closure of each `fuzz_e*`).
for seed in 108 140 127; do
  ns=Fuzze$seed
  mkdir "$work/$ns"
  "$translator" "$here/air/fuzz_e$seed" -o "$work/$ns/Gen.lean" --namespace "$ns" \
    --prefix "fuzz_e$seed." --allocator-model translated
  python3 -B "$here/shape.py" --split "$work/$ns/Gen.lean" work
  "${lean_cmd[@]}" -R "$work" -o "$work/$ns/Gen.olean" "$work/$ns/Gen.lean"
done

# Without the group bound clique.zig's rings time out (the designated mutant, mutants.sh) ...
bash "$here/mutants.sh" "$translator" "$work/clique-air" "$work" "${lean_cmd[@]}"
# ... and a group bound that no split meets is rejected before anything is written.
status=0
"$translator" "$work/clique-air" -o "$work/CliqueLimit.lean" --namespace CliqueLimit --prefix clique. \
  --split-group-weight 2 >"$work/limit.log" 2>&1 || status=$?
[ "$status" -eq 1 ] && grep -q '^RECURSIVE_GROUP_LIMIT: the recursive functions ' "$work/limit.log" \
  && [ ! -e "$work/CliqueLimit.lean" ] \
  || { cat "$work/limit.log" >&2; echo 'emit-large: no RECURSIVE_GROUP_LIMIT rejection' >&2; exit 1; }
echo "emit-large: ok"
