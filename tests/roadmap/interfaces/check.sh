#!/usr/bin/env bash
# Open interfaces (docs/interfaces.md): calls through a `std.mem.Allocator`, a `std.Random` or
# E02's `Visitor` callback that the caller passes in. Needs a built translator and `lake build ZigLean ZigLean.Sep.Full.Wrappers
# ZigLean.Sep.Full.Dispatch ZigLean.Sep.Full.Auto ZigLean.Sep.Full.Block ZigLean.Sep.Full.AutoPrim
# ZigLean.Sep.Full.Typed ZigLean.Sep.Full.Try ZigLean.Sep.Full.Region ZigLean.Sep.Full.SentinelBuf`;
# runs no compiler. Every Zig version's exports translate under the registries and elaborate; the
# 0.17.1 translations are the retained ones byte for byte, and the proofs over them
# (Interfaces/*Spec.lean) check; the list proofs (Proofs/Lists, with M03's Policy and P04's
# Container and its clients) build over the 0.17.1, 0.16.0 and 0.15.2 lists translations, and those
# that take no allocator over the 0.14.1 one; test_cli.py covers the rejections and the closed
# default. `grow` (growth of a sentinel slice itself) has no 0.16.0 export and is proved over
# 0.17.1 only.
#
#   check.sh --native VERSION   build native/padded.zig (the sentinel buffers of integers with
#                               padding bits) with a stock Zig VERSION (AIR2LEAN_ZIG_NATIVE) for
#                               x86_64-linux-musl, ReleaseSafe, run it (Docker linux/amd64, unless
#                               AIR2LEAN_X86_64_RUN is set; empty: the host) and compare its
#                               output with expected/VERSION-x86_64-linux.txt; the default run
#                               compares those outputs with the model's bytes
#                               (Interfaces/KindsPadBytes.lean)
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/interfaces
if [ "${1:-}" = --native ]; then
  [ "$#" -eq 2 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
  : "${AIR2LEAN_ZIG_NATIVE:?set a stock Zig of that version}"
  # shellcheck source=../../../scripts/rosetta.sh
  source scripts/rosetta.sh
  work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-interfaces-native.XXXXXX")
  trap 'rm -rf "$work"' EXIT
  # shellcheck disable=SC2086
  "$AIR2LEAN_ZIG_NATIVE" build-exe -OReleaseSafe -target x86_64-linux-musl ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} \
    -femit-bin="$work/padded" "$here/native/padded.zig"
  if [ -n "${AIR2LEAN_X86_64_RUN+set}" ]; then
    # shellcheck disable=SC2086
    ${AIR2LEAN_X86_64_RUN} "$work/padded" 2> "$work/padded.txt"
  else
    docker run --rm --platform linux/amd64 -v "$work:/w:ro" alpine:3 sh -c '/w/padded 2>&1' > "$work/padded.txt"
  fi
  cmp "$here/expected/$2-x86_64-linux.txt" "$work/padded.txt" ||
    { echo "native padded.zig ($2) differs from expected/$2-x86_64-linux.txt" >&2; exit 1; }
  echo "native padded.zig ($2) matches expected/$2-x86_64-linux.txt"
  exit
fi
[ "$#" -eq 0 ] || { echo 'usage: check.sh [--native VERSION]' >&2; exit 2; }
python3 -B scripts/lean-deps.py --build tests/roadmap/interfaces
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-interfaces.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir -p "$work/Interfaces"
python3 -B scripts/fixture-exports.py check interfaces
export LEAN_PATH="$work:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
# E02's callbacks (tests/roadmap/callbacks) with their `Visitor` type open: that fixture's
# exports and per-version registries (the foreign `ext_visit` model) with the `interfaces` entry
# of registry-callbacks-0.17.1.json, whose models are the callbacks fixture's 0.17.1 ones.
cp tests/roadmap/callbacks/CallbackModel.lean "$work/CallbackModel.lean"
"${lean_cmd[@]}" -R "$work" -o "$work/CallbackModel.olean" "$work/CallbackModel.lean"
python3 - "$here/registry-callbacks-0.17.1.json" "$work" <<'PY'
import json, sys
committed, work = json.load(open(sys.argv[1])), sys.argv[2]
for version in ('0.17.1', '0.16.0', '0.15.2', '0.14.1'):
    registry = json.load(open(f'tests/roadmap/callbacks/registry-{version}.json'))
    if version == '0.17.1':
        assert {k: v for k, v in committed.items() if k != 'interfaces'} == registry, \
            'registry-callbacks-0.17.1.json: models differ from tests/roadmap/callbacks'
    registry['interfaces'] = committed['interfaces']
    json.dump(registry, open(f'{work}/registry-callbacks-{version}.json', 'w'))
PY
# program | module | namespace | retained 0.17.1 translation | prefix | exports ({v}: version) |
# registry ({v}) | extra translator options. The lists translation is the program of the
# full-state list proofs (Proofs/Lists), so it is kept there.
programs=(
  "lists|Lists|Lists.Open|Proofs/Lists/Open.lean|lists.|$here/air/{v}/lists|$here/registry-alloc.json|--allocator-model translated"
  "mix|Mix|Interfaces.Mix|$here/Interfaces/Mix.lean|mix.|$here/air/{v}/mix|$here/registry-alloc.json|--allocator-model translated"
  "rnd|Rnd|Interfaces.Rnd|$here/Interfaces/Rnd.lean|rnd.|$here/air/{v}/rnd|$here/registry-random.json|"
  "callbacks|Callbacks|Interfaces.Callbacks|$here/Interfaces/Callbacks.lean|callbacks.|tests/roadmap/callbacks/air/{v}|$work/registry-callbacks-{v}.json|"
  "sentinel|Sentinel|Interfaces.Sentinel|$here/Interfaces/Sentinel.lean|source.|$here/air/{v}/sentinel|$here/registry-alloc.json|--allocator-model translated"
  "wide|Wide|Interfaces.Wide|$here/Interfaces/Wide.lean|wide.|$here/air/{v}/wide|$here/registry-alloc.json|--allocator-model translated"
  "kinds|Kinds|Interfaces.Kinds|$here/Interfaces/Kinds.lean|kinds.|$here/air/{v}/kinds|$here/registry-alloc.json|--allocator-model translated"
  "grow|Grow|Interfaces.Grow|$here/Interfaces/Grow.lean|grow.|$here/air/{v}/grow|$here/registry-alloc.json|--allocator-model translated"
  "raw|Raw|Interfaces.Raw|$here/Interfaces/Raw.lean|raw.|$here/air/{v}/raw|$here/registry-alloc.json|--allocator-model translated"
)
translate() {  # translate VERSION ENTRY OUT
  local namespace prefix air registry extra
  IFS='|' read -r _ _ namespace _ prefix air registry extra <<< "$2"
  # shellcheck disable=SC2086
  "$translator" "${air//\{v\}/$1}" -o "$3" --namespace "$namespace" --prefix "$prefix" \
    --profile abi64-le-v1 --model-registry "${registry//\{v\}/$1}" $extra
}
# Each round writes distinct modules. Finish every reader before replacing the
# version's sources and oleans. par.py respects the job and memory budgets.
# Five simultaneous proof elaborations exceeded 11 GiB. Allow for the
# larger specs and the shared driver when sizing these pools.
parallel_lean=(python3 -B scripts/par.py --mem-mib 3584 --)
logged_lean() {
  local log=$1
  shift
  "${parallel_lean[@]}" bash -c '
    log=$1
    shift
    "$@" >"$log" 2>&1 || { cat "$log" >&2; exit 1; }
  ' bash "$log" "${lean_cmd[@]}" -R "$work" "$@"
}
for version in 0.16.0 0.15.2 0.14.1 0.17.1; do
  modules=()
  for entry in "${programs[@]}"; do
    module=$(cut -d'|' -f2 <<< "$entry")
    # Zig 0.16.0 rejects `realloc`, `remap` and `resize` of a sentinel slice at compile time:
    # grow.zig has no 0.16.0 export (exports.json).
    if [ "$version:$module" = 0.16.0:Grow ]; then continue; fi
    translate "$version" "$entry" "$work/Interfaces/$module.lean"
    modules+=("$module")
    if [ "$module" = Lists ]; then cp "$work/Interfaces/Lists.lean" "$work/lists-$version.lean"; fi
  done
  "${parallel_lean[@]}" "${lean_cmd[@]}" -R "$work" -o "$work/Interfaces/{}.olean" \
    "$work/Interfaces/{}.lean" ::: "${modules[@]}"
  # The sentinel proofs (`u8`, the wider item types, the other item kinds and the integer-like
  # items) and the proofs of the raw entry points hold for this version's translation too
  # (0.17.1: the axioms loop below).
  if [ "$version" != 0.17.1 ]; then
    logged_lean "$work/{}-$version.txt" "$here/Interfaces/{}.lean" ::: \
      SentinelSpec WideSpec KindsSpec KindsIntSpec KindsPadLooseSpec RawSpec
  fi
  # Integers with padding bits: one statement per encoding (Dialect.intPadding). Zig 0.17.1
  # stores the padding extended (KindsPadExtSpec), the older versions leave it unspecified
  # (KindsPadLooseSpec). The other encoding's statement must fail on this version's translation,
  # exactly at the theorems whose postcondition holds a stored sentinel or item.
  other=KindsPadExtSpec; [ "$version" = 0.17.1 ] && other=KindsPadLooseSpec
  status=0
  "${lean_cmd[@]}" -R "$work" "$here/Interfaces/$other.lean" > "$work/$other-$version.txt" 2>&1 || status=$?
  python3 - "$here/Interfaces/$other.lean" "$work/$other-$version.txt" "$status" "$version" <<'PY'
import re, sys
source, text, status, version = open(sys.argv[1]).read().splitlines(), open(sys.argv[2]).read(), sys.argv[3], sys.argv[4]
name = sys.argv[1].rsplit("/", 1)[-1]
def theorem_at(n):
    return next(m.group(1) for line in reversed(source[:n]) if (m := re.match(r"theorem (\S+)", line)))
failed = {theorem_at(int(m.group(1))) for m in re.finditer(rf"{re.escape(name)}:(\d+):\d+: error", text)}
want = {f"{op}{kind}_{suffix}" for kind in ("U7", "U24", "I48")
        for op, suffix in (("make", "spec"), ("append", "grant"), ("resize", "grant"))}
assert status != "0" and failed == want, \
    f"{name} over the {version} translation: failing {sorted(failed)}, want {sorted(want)}\n{text[-3000:]}"
print(f"{name}: fails over the {version} translation at the {len(want)} sentinel theorems (other padding encoding)")
PY
  # Growth of the sentinel slice itself is proved over 0.17.1 (the axioms loop below). The std of
  # Zig 0.15.2 and 0.14.1 hands the vtable `len * sz` bytes of the `(len + 1) * sz`-byte grant
  # (`mem.sliceAsBytes`), which is outside `CAllocSpec`: the proofs must stop there, at the
  # contract's length precondition (GrowSpec.lean, "Versions"). A regression pin, so a change of
  # either translation is noticed.
  if [ "$version" = 0.15.2 ] || [ "$version" = 0.14.1 ]; then
    if "${lean_cmd[@]}" -R "$work" "$here/Interfaces/GrowSpec.lean" > "$work/GrowSpec-$version.txt" 2>&1; then
      echo "interfaces: GrowSpec holds over the $version translation: review GrowSpec.lean's versions" >&2
      exit 1
    fi
    # The six theorems that reach `remap` or `resize` (`realloc*_spec`, `move*_grant`,
    # `fit*_grant`) fail, each with that goal; nothing else does.
    [ "$(grep -c 'GrowSpec\.lean:[0-9]*:[0-9]*: error' "$work/GrowSpec-$version.txt")" = 6 ] &&
      [ "$(grep -c '\.len\.toNat = bs\.size$' "$work/GrowSpec-$version.txt")" = 6 ] || {
      cat "$work/GrowSpec-$version.txt" >&2; exit 1; }
  fi
done
# Integers with padding bits, model against native: the bytes that KindsPadExtSpec (0.17.1) and
# KindsPadLooseSpec (older) state for each sentinel and appended item, by the translator's own
# rule (ZigVersion.intPaddingExtended), against the recorded native run of native/padded.zig
# (`check.sh --native VERSION`); a bit the model leaves undefined (`?`) matches either value.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  "${lean_cmd[@]}" --run "$here/Interfaces/KindsPadBytes.lean" "$version" > "$work/padbytes-$version.txt"
  python3 - "$work/padbytes-$version.txt" "$here/expected/$version-x86_64-linux.txt" <<'PY'
import sys
model, native = (open(p).read().splitlines() for p in sys.argv[1:3])
def agrees(m, n):
    (mn, _, mb), (nn, _, nb) = m.partition(":"), n.partition(":")
    return mn == nn and len(mb) == len(nb) and all(a == "?" or a == b for a, b in zip(mb, nb))
assert len(model) == len(native) and all(map(agrees, model, native)), \
    f"{sys.argv[1]} (model) does not match {sys.argv[2]} (native):\n" + "\n".join(model)
PY
  echo "interfaces: padded sentinel bytes, model = native ($version, $(wc -l < "$work/padbytes-$version.txt" | tr -d ' ') items)"
done
# The retained translations are the fresh 0.17.1 ones (the last loop round).
for entry in "${programs[@]}"; do
  module=$(cut -d'|' -f2 <<< "$entry")
  cmp "$work/Interfaces/$module.lean" "$(cut -d'|' -f4 <<< "$entry")"
done
# The full-state list proofs hold for every version's lists translation: over the retained 0.17.1
# one in the checkout, over the 0.16.0 and 0.15.2 ones in a check tree (scripts/check-tree.py)
# with that translation in place of Proofs/Lists/Open.lean (the trees clone the checkout's
# build, so only Open and the proofs rebuild there). Lake's own search path only: not this
# check's LEAN_PATH, whose checkout build holds the 0.17.1 Proofs.Lists.Open.
# Proofs.Lists.Policy is M03's `appendEach_spec`: the append loop for every allocator and every
# failure decision. Proofs.Lists.Container is P04's sequence contract `SeqImpl` with its two
# instances (the linked list's `push`, the array list's `append`), and
# tests/roadmap/container-contracts/Clients.lean its two clients proved once from the contract and
# instantiated to both: the same text over every version whose `Append` builds.
lists_proofs_no_allocator=(Proofs.Lists.Linked Proofs.Lists.Bounded)
lists_proofs=("${lists_proofs_no_allocator[@]}" Proofs.Lists.Alloc Proofs.Lists.Append Proofs.Lists.Policy
  Proofs.Lists.Container)
container_clients=tests/roadmap/container-contracts/Clients.lean
# (The clients over 0.17.1: CI's "Build proofs" step.) The case theorems of Linked and Bounded
# over each Open case's own translation (Proofs/Lists/LinkedCases.lean, BoundedCases.lean; every
# case present: scripts/gen-integrity.py instances), and those of AllocNode, Alloc and Client
# over the translations of the cases that claim the allocator proofs, 0.15.2 to 0.17.1
# (AllocNodeCases.lean, AllocCases.lean, ClientCases.lean).
env -u LEAN_PATH lake build "${lists_proofs[@]}" Proofs.Lists.GrowthCases Proofs.Lists.LinkedCases \
  Proofs.Lists.BoundedCases Proofs.Lists.AllocNodeCases Proofs.Lists.AllocCases Proofs.Lists.ClientCases
env -u LEAN_PATH lake env lean "$here/ListHeader.lean"
lists_tree() {  # lists_tree VERSION [--clients] MODULE...: the modules over VERSION's lists translation
  local version=$1 tree=$repo_root/.lake/check-tree/interfaces-lists-$1 clients=0
  shift
  if [ "${1:-}" = --clients ]; then clients=1; shift; fi
  python3 scripts/check-tree.py create "$tree" --replace "Proofs/Lists/Open.lean=$work/lists-$version.lean"
  (cd "$tree" && env -u LEAN_PATH lake build "$@")
  if [ "$clients" = 1 ]; then
    (cd "$tree" && env -u LEAN_PATH lake env lean "$here/ListHeader.lean" &&
      env -u LEAN_PATH lake env lean "$container_clients")
  fi
}
for version in 0.16.0 0.15.2; do lists_tree "$version" --clients "${lists_proofs[@]}"; done
# Zig 0.14.1: only the proofs that take no allocator; the others are not claimed for it, and why
# their text does not hold there is in docs/interfaces.md#the-list-proofs-over-older-zig-versions.
# One of the two reasons is pinned here, so a translation that changes it is noticed: 0.14.1's std
# names the list type `ArrayListAlignedUnmanaged`, not `Aligned` as Append and Policy do.
if ! grep -q '^def array_list_ArrayListAlignedUnmanaged_u32_null_append ' "$work/lists-0.14.1.lean" ||
    grep -q '^def array_list_Aligned_u32_null_append ' "$work/lists-0.14.1.lean"; then
  echo 'interfaces: the 0.14.1 lists translation no longer names the list ArrayListAlignedUnmanaged:' \
    'review the versions above and docs/interfaces.md' >&2
  exit 1
fi
lists_tree 0.14.1 "${lists_proofs_no_allocator[@]}"
# P06: the capacity `append` retains (append_cap_spec, append_bounded) is not provable for the
# designated mutants of its statement and bound.
bash "$here/append-mutants.sh"
# The proofs over the 0.17.1 translations (docs/interfaces.md, proof side), kernel-checked with
# only the standard axioms; ClosureCX (after MixSpec, which it imports) is the counterexample to
# using the environment's contract for a vtable of the program.
specs=(MixSpec RndSpec CallbacksSpec SentinelSpec WideSpec KindsSpec KindsIntSpec
       KindsPadExtSpec GrowSpec RawSpec)
for spec in "${specs[@]}" ClosureCX; do
  { cat "$here/Interfaces/$spec.lean"; echo
    grep -o '^theorem [^ :({\[]*' "$here/Interfaces/$spec.lean" | while read -r _ t; do
      echo "#print axioms Interfaces.$spec.$t"; done; } > "$work/Interfaces/$spec.lean"
done
compile_specs() {
  logged_lean "$work/{}.txt" -o "$work/Interfaces/{}.olean" "$work/Interfaces/{}.lean" ::: "$@"
}
compile_specs "${specs[@]}"
compile_specs ClosureCX
for spec in "${specs[@]}" ClosureCX; do
  python3 - "$work/$spec.txt" "$(grep -c '^theorem ' "$here/Interfaces/$spec.lean")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
done
# M04: a raw call outside the contract's preconditions has no proof. Interfaces/RawNeg.lean
# states RawSpec's theorems without one precondition each, with RawSpec's proofs: every theorem
# must fail, and where the missing precondition is asked for: the goal the walk leaves (a length
# that may be 0, a length that is not the grant's) or the vtable call it has no rule for (a grant
# at another alignment). Each theorem's `#guard_msgs` pins the command's whole output (one
# unsolved-goals error, after `fsym`'s stop message for a call), so the file runs clean exactly
# when every statement fails at its obstruction; here: a clean run, every theorem guarded, and
# each guard's text naming its obstruction as the only open goal.
status=0
"${lean_cmd[@]}" -R "$work" "$here/Interfaces/RawNeg.lean" > "$work/RawNeg.txt" 2>&1 || status=$?
python3 - "$here/Interfaces/RawNeg.lean" "$work/RawNeg.txt" "$status" <<'PY'
import re, sys
source, text, status = open(sys.argv[1]).read(), open(sys.argv[2]).read(), sys.argv[3]
stop = "info: fsym: no rule for the command\n  extCall "
want = {  # the open goal, or fsym's stop at the vtable call
    "take_zero": "⊢ 0 < n.toNat\n", "fit_zero": "⊢ 0 < n.toNat\n", "move_zero": "⊢ 0 < n.toNat\n",
    "give_other_length": "⊢ m.len.toNat = bs.size\n",
    "give_other_alignment": stop + "(Ext.call3 fns.free ctx m mem_Alignment.«4» i2)\n",
    "fit_other_alignment": stop + "(Ext.call1 fns.resize ctx m mem_Alignment.«4» n i3)\n",
}
assert status == "0" and not text.strip(), f"RawNeg.lean: Lean exit {status}, want a clean run\n{text}"
assert set(want) == set(re.findall(r"^theorem (\S+)", source, re.M)), "RawNeg.lean: theorems"
# a guard's text never crosses the end of a doc comment, so it is the one right above its theorem
guards = {n: g for g, n in re.findall(r"^/--\n((?:(?!\n-/\n).)*?)\n-/\n#guard_msgs in\ntheorem (\S+)", source, re.M | re.S)}
for name, expected in want.items():
    guard = guards.get(name)
    assert guard is not None, f"RawNeg.{name}: no `#guard_msgs` pins its output"
    # the length cases: one message, the error whose only goal is the precondition; the alignment
    # cases: fsym's stop at the call, then the error whose only goal is that call
    call = stop in expected
    messages = guard.split("\n---\n")
    error = messages[-1] + "\n"
    site = "extCall " + expected[len(stop):].rstrip("\n")
    at = messages[0].startswith(expected.rstrip("\n")) and site in error if call else error.endswith(expected)
    assert len(messages) == 1 + call and error.startswith("error: unsolved goals\n") and error.count("⊢") == 1 and at, \
        f"RawNeg.{name}: the pinned output is not its precondition's obstruction:\n{guard}"
print(f"RawNeg: {len(want)} statements without a precondition fail at their obstruction")
PY
# M04: semantic mutants of the translated std allocator sentinel path (the retained 0.17.1
# Interfaces/Sentinel.lean, for item types wider than a byte Interfaces/Wide.lean, for growth of
# the sentinel slice itself Interfaces/Grow.lean, for the raw entry points Interfaces/Raw.lean and
# for the other item kinds Interfaces/Kinds.lean): the unchanged SentinelSpec, WideSpec, GrowSpec,
# RawSpec and KindsSpec proofs must reject each one.
python3 -B tests/roadmap/callbacks/mutants.py generate sentinel "$work/mutants" > "$work/mutations"
mutations=()
while IFS= read -r row; do mutations+=("$row"); done < "$work/mutations"
# One private import root per mutation. Keep the two dependent Lean invocations
# together, and retain the failing diagnostics before the temporary tree goes away.
"${parallel_lean[@]}" bash -ec '
  IFS=: read -r name module proofs <<< "$1"
  mroot="$2/$name"
  cp "$3/$proofs" "$mroot/$proofs"
  shift 3
  "$@" -R "$mroot" -o "$mroot/${module%.lean}.olean" "$mroot/$module"
  status=0
  # A failed walk explores more branches than the successful proof. Give it
  # room to report the actual obstruction. The classifier rejects timeouts.
  LEAN_PATH="$mroot:$LEAN_PATH" "$@" -DmaxHeartbeats=800000 -R "$mroot" "$mroot/$proofs" > "$mroot/log" 2>&1 || status=$?
  python3 -B tests/roadmap/callbacks/mutants.py classify "$name" "$status" "$mroot/log" "$mroot/$proofs" ||
    { tail -60 "$mroot/log" >&2; exit 1; }
' bash {} "$work/mutants" "$here" "${lean_cmd[@]}" ::: "${mutations[@]}"
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "interfaces: ok"
