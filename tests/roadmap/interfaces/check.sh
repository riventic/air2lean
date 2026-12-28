#!/usr/bin/env bash
# Open interfaces (docs/interfaces.md): calls through a `std.mem.Allocator`, a `std.Random` or
# E02's `Visitor` callback that the caller passes in. Needs a built translator and `lake build ZigLean ZigLean.Sep.Alloc.Wrappers
# ZigLean.Sep.Iface.Dispatch ZigLean.Sep.Fsym.Auto ZigLean.Sep.Mem.Block ZigLean.Sep.Fsym.AutoPrim
# ZigLean.Sep.Mem.Typed ZigLean.Sep.Mem.Try ZigLean.Sep.Alloc.Region ZigLean.Sep.Alloc.SentinelBuf`;
# runs no compiler. Every Zig version's exports translate under the registries and elaborate; the
# 0.17.1 translations are the retained ones byte for byte, and the proofs over each version's
# translations (Interfaces/*Spec.lean) check, with the standard axioms only, as do the refutations
# of the calls outside the allocator contract (RawNeg.lean, GrowNeg.lean); the list proofs
# (Proofs/Lists, with M03's Policy and P04's Container and its clients) build over the 0.17.1 lists translation and as case theorems over
# the 0.17.1, 0.16.0, 0.15.2 and 0.14.1 ones (Proofs/Lists/*Cases.lean); test_cli.py covers the rejections and the closed
# default. `grow` (growth of a sentinel slice itself) has no 0.16.0 export, is proved over 0.17.1
# and refuted over 0.15.2 and 0.14.1.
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
# Lake runs up to LEAN_NUM_THREADS Lean processes at once (scripts/build-guard.py sets it; unset, it
# is the core count): as many as the memory budget holds, at up to 3.5 GiB for the larger specs.
LEAN_NUM_THREADS=${LEAN_NUM_THREADS:-$(python3 -B scripts/par.py --print-jobs --mem-mib 3584)}
export LEAN_NUM_THREADS
python3 -B scripts/lean-deps.py --build tests/roadmap/interfaces tests/roadmap/callbacks/CallbackModel.lean
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-interfaces.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check interfaces
# E02's callbacks (tests/roadmap/callbacks) with their `Visitor` type open: that fixture's
# exports and per-version registries (the foreign `ext_visit` model) with the `interfaces` entry
# of registry-callbacks-0.17.1.json, whose models are the callbacks fixture's 0.17.1 ones.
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
  "lists|Lists|Lists.Open|Proofs/Lists/Open.lean|lists.|$here/air/{v}/lists|$here/registry-alloc.json|"
  "mix|Mix|Interfaces.Mix|$here/Interfaces/Mix.lean|mix.|$here/air/{v}/mix|$here/registry-alloc.json|"
  "pair|Pair|Interfaces.Pair|$here/Interfaces/Pair.lean|pair.|$here/air/{v}/pair|$here/registry-alloc.json|"
  "rnd|Rnd|Interfaces.Rnd|$here/Interfaces/Rnd.lean|rnd.|$here/air/{v}/rnd|$here/registry-random.json|"
  "callbacks|Callbacks|Interfaces.Callbacks|$here/Interfaces/Callbacks.lean|callbacks.|tests/roadmap/callbacks/air/{v}|$work/registry-callbacks-{v}.json|"
  "sentinel|Sentinel|Interfaces.Sentinel|$here/Interfaces/Sentinel.lean|source.|$here/air/{v}/sentinel|$here/registry-alloc.json|"
  "wide|Wide|Interfaces.Wide|$here/Interfaces/Wide.lean|wide.|$here/air/{v}/wide|$here/registry-alloc.json|"
  "kinds|Kinds|Interfaces.Kinds|$here/Interfaces/Kinds.lean|kinds.|$here/air/{v}/kinds|$here/registry-alloc.json|--name-bool-enc"
  "scalars|Scalars|Interfaces.Scalars|$here/Interfaces/Scalars.lean|scalars.|$here/air/{v}/scalars|$here/registry-alloc.json|"
  "grow|Grow|Interfaces.Grow|$here/Interfaces/Grow.lean|grow.|$here/air/{v}/grow|$here/registry-alloc.json|"
  "raw|Raw|Interfaces.Raw|$here/Interfaces/Raw.lean|raw.|$here/air/{v}/raw|$here/registry-alloc.json|"
)
translate() {  # translate VERSION ENTRY OUT
  local namespace prefix air registry extra
  IFS='|' read -r _ _ namespace _ prefix air registry extra <<< "$2"
  # shellcheck disable=SC2086
  "$translator" "${air//\{v\}/$1}" -o "$3" --namespace "$namespace" --prefix "$prefix" \
    --profile abi64-le-v1 --model-registry "${registry//\{v\}/$1}" $extra
}
# One workspace per mutant (scripts/fixtures.py mutant), several at once within the job and memory
# budgets (par.py), each with one Lean process.
parallel_mutants=(python3 -B scripts/par.py --mem-mib 3584 -- env LEAN_NUM_THREADS=1)
# other_encoding_fails VERSION SOURCE KIND...: the spec file SOURCE states the items KIND over the
# encoding of the other Zig versions, so it must fail over VERSION's translation ($work/VERSION),
# exactly at the theorems whose postcondition holds a stored sentinel or item.
other_encoding_fails() {
  local version=$1 source=$2 spec
  shift 2
  spec=$(basename "$source" .lean)
  local log="$work/$spec-$version.txt" src="$work/other/$spec-$version"
  mkdir -p "$src/Interfaces"
  cp "$work/$version/Interfaces/Kinds.lean" "$source" "$src/Interfaces/"
  echo 'import Interfaces.Kinds' > "$src/Interfaces/KindsOld.lean"
  python3 -B scripts/fixtures.py mutant "interfaces-$spec-${version//./_}" --src "$src" \
    --fails "Interfaces.$spec" --messages "$log" --reuse
  python3 - "$source" "$log" "$version" "$@" <<'PY'
import re, sys
source, text, version = open(sys.argv[1]).read().splitlines(), open(sys.argv[2]).read(), sys.argv[3]
name = sys.argv[1].rsplit("/", 1)[-1]
def theorem_at(n):
    return next(m.group(1) for line in reversed(source[:n]) if (m := re.match(r"theorem (\S+)", line)))
failed = {theorem_at(int(m.group(1))) for m in re.finditer(rf"{re.escape(name)}:(\d+):\d+: error", text)}
want = {f"{op}{kind}_{suffix}" for kind in sys.argv[4:]
        for op, suffix in (("make", "spec"), ("append", "grant"), ("resize", "grant"))}
assert failed == want, \
    f"{name} over the {version} translation: failing {sorted(failed)}, want {sorted(want)}\n{text[-3000:]}"
print(f"{name}: fails over the {version} translation at the {len(want)} sentinel theorems (other encoding)")
PY
}
# The proofs, and the axioms of their theorems. The sentinel proofs (`u8`, the wider item
# types and the other item kinds) and those of the raw entry points hold for every version's
# translation; those of 0.17.1 are modules of the fixture library Interfaces, over the retained
# translations (tests/roadmap/lakefile.toml), those of an older version a workspace over its fresh
# ones (scripts/fixtures.py workspace). With them the files that import one: ClosureCX (MixSpec) is
# the counterexample to using the environment's contract for a vtable of the program, and RawNeg
# (RawSpec) refutes, on every version, RawSpec's statements without one precondition of the
# contract (M04). GrowNeg refutes GrowSpec's statements over Zig 0.15.2 and 0.14.1, whose std hands
# the vtable `len * sz` bytes of the `(len + 1) * sz`-byte grant (`mem.sliceAsBytes`). GrowNeg and
# KindsPadLooseSpec hold over no 0.17.1 translation: they import KindsOld and GrowOld, which only an older
# version's workspace has, and scripts/theorem_universe.py audits them there.
common_specs=(SentinelSpec WideSpec KindsSpec KindsIntSpec ScalarsSpec RawSpec PairSpec)
specs_0171=(MixSpec RndSpec CallbacksSpec KindsPadExtSpec GrowSpec)
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  src=$work/$version
  mkdir -p "$src/Interfaces"
  for entry in "${programs[@]}"; do
    module=$(cut -d'|' -f2 <<< "$entry")
    # Zig 0.16.0 rejects `realloc`, `remap` and `resize` of a sentinel slice at compile time:
    # grow.zig has no 0.16.0 export (exports.json).
    if [ "$version:$module" = 0.16.0:Grow ]; then continue; fi
    translate "$version" "$entry" "$src/Interfaces/$module.lean"
    # The retained translations are the fresh 0.17.1 ones.
    [ "$version" != 0.17.1 ] || cmp "$src/Interfaces/$module.lean" "$(cut -d'|' -f4 <<< "$entry")"
  done
done
python3 -B scripts/fixtures.py build Interfaces
specs=("${common_specs[@]}" "${specs_0171[@]}" ClosureCX RawNeg)
python3 -B scripts/fixtures.py axioms "${specs[@]/#/Interfaces.}"
for version in 0.16.0 0.15.2 0.14.1; do
  src=$work/$version
  specs=("${common_specs[@]}" KindsPadLooseSpec RawNeg)
  [ "$version" = 0.16.0 ] || specs+=(GrowNeg)
  for spec in "${specs[@]}"; do cp "$here/Interfaces/$spec.lean" "$src/Interfaces/"; done
  echo 'import Interfaces.Kinds' > "$src/Interfaces/KindsOld.lean"
  [ "$version" = 0.16.0 ] || echo 'import Interfaces.Grow' > "$src/Interfaces/GrowOld.lean"
  cp tests/roadmap/callbacks/CallbackModel.lean "$src/"
  name=interfaces-${version//./_}
  python3 -B scripts/fixtures.py workspace "$name" --src "$src"
  python3 -B scripts/fixtures.py axioms --workspace "$name" "${specs[@]/#/Interfaces.}"
  for spec in KindsPadLooseSpec GrowNeg; do
    [ -f "$src/Interfaces/$spec.lean" ] || continue
    python3 -B scripts/theorem_universe.py gate "$here/Interfaces/$spec.lean" --root "$here/Interfaces" \
      --lean-path "tests/roadmap/.lake/workspaces/$name/.lake/build/lib/lean" --sources "$src" \
      --output-dir "$work/universe/$version/$spec" --replay-cache "$work/replay.json"
  done
done
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  # Integers with padding bits: one statement per encoding (Dialect.intPadding). Zig 0.17.1 stores
  # the padding extended (KindsPadExtSpec), the older versions leave it unspecified
  # (KindsPadLooseSpec). `bool`: one statement over the encoding the translation names (`boolEnc`,
  # KindsIntSpec); its section alone, with the other versions' encoding in that place.
  other=KindsPadExtSpec wrong=inferInstance
  if [ "$version" = 0.17.1 ]; then other=KindsPadLooseSpec wrong=Zig.boolEncLoose; fi
  other_encoding_fails "$version" "$here/Interfaces/$other.lean" U7 U24 I48
  python3 - "$here/Interfaces/KindsIntSpec.lean" "$wrong" "$work/KindsBoolWrong.lean" <<'PY'
import sys
text, wrong, out = open(sys.argv[1]).read(), sys.argv[2], sys.argv[3]
head, section = text.split("/-! ## `", 1)[0], "/-! ## `Bool`"
stated = "@Enc.encode Bool boolEnc b"
assert text.count(section) == text.count(stated) == 1, (text.count(section), text.count(stated))
open(out, "w").write(head + text[text.index(section):].replace(stated, f"@Enc.encode Bool {wrong} b"))
PY
  other_encoding_fails "$version" "$work/KindsBoolWrong.lean" Bool
done
# Integers with padding bits, model against native: the bytes that KindsPadExtSpec (0.17.1) and
# KindsPadLooseSpec (older) state for each sentinel and appended item, by the translator's own
# rule (ZigVersion.intPaddingExtended), against the recorded native run of native/padded.zig
# (`check.sh --native VERSION`); a bit the model leaves undefined (`?`) matches either value.
for version in 0.17.1 0.16.0 0.15.2 0.14.1; do
  lake env lean --run "$here/Interfaces/KindsPadBytes.lean" "$version" > "$work/padbytes-$version.txt"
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
# The full-state list proofs hold for every version's lists translation: the public modules over
# the retained 0.17.1 one in the checkout (Proofs/Lists/Open.lean), and the case theorems over
# each Open case's own translation (Proofs/Lists/Open/V…/H_6c696e7578/Gen.lean):
# Proofs/Lists/{Linked,Bounded,AllocNode,Alloc,Client,Append,Policy,Container}Cases.lean, every
# case present (scripts/gen-integrity.py instances).
# Proofs.Lists.Policy is M03's `appendEach_spec`: the append loop for every allocator and every
# failure decision. Proofs.Lists.Container is P04's sequence contract `SeqImpl` with its two
# instances (the linked list's `push`, the array list's `append`), and
# tests/roadmap/container-contracts/Clients.lean its two clients proved once from the contract and
# instantiated to the instances of the public translation and of every case.
lake build Proofs.Lists.Linked Proofs.Lists.Bounded Proofs.Lists.Alloc Proofs.Lists.Append \
  Proofs.Lists.Policy Proofs.Lists.Container Proofs.Lists.GrowthCases Proofs.Lists.LinkedCases \
  Proofs.Lists.BoundedCases Proofs.Lists.AllocNodeCases Proofs.Lists.AllocCases Proofs.Lists.ClientCases \
  Proofs.Lists.AppendCases Proofs.Lists.PolicyCases Proofs.Lists.ContainerCases
lake env lean "$here/ListHeader.lean"
lake env lean tests/roadmap/container-contracts/Clients.lean
# P06: the capacity `append` retains (append_cap_spec, append_bounded) is not provable for the
# designated mutants of its statement and bound.
bash "$here/append-mutants.sh"
# M04: semantic mutants of the translated std allocator sentinel path (the retained 0.17.1
# Interfaces/Sentinel.lean, for item types wider than a byte Interfaces/Wide.lean, for growth of
# the sentinel slice itself Interfaces/Grow.lean, for the raw entry points Interfaces/Raw.lean and
# for the other item kinds Interfaces/Kinds.lean): the unchanged SentinelSpec, WideSpec, GrowSpec,
# RawSpec and KindsSpec proofs must reject each one.
python3 -B tests/roadmap/callbacks/mutants.py generate sentinel "$work/mutants" > "$work/mutations"
mutations=()
while IFS= read -r row; do mutations+=("$row"); done < "$work/mutations"
# One workspace per mutation; the failing diagnostics are kept before the temporary tree goes away.
"${parallel_mutants[@]}" bash -ec '
  IFS=: read -r name module proofs <<< "$1"
  mroot="$2/$name"
  # A failed walk explores more branches than the successful proof. Give it room to report the
  # actual obstruction, on the blank line after the imports (every line keeps its number). The
  # classifier rejects timeouts.
  python3 - "$3/$proofs" "$mroot/$proofs" <<PY
import sys
lines = open(sys.argv[1]).read().split("\n")
at = max(i for i, line in enumerate(lines) if line.startswith("import ")) + 1
assert lines[at] == "", lines[at]
lines[at] = "set_option maxHeartbeats 1600000"
open(sys.argv[2], "w").write("\n".join(lines))
PY
  spec=${proofs%.lean}
  python3 -B scripts/fixtures.py mutant "interfaces-$name" --src "$mroot" --fails "${spec//\//.}" \
    --messages "$mroot.log" --reuse
  python3 -B tests/roadmap/callbacks/mutants.py classify "$name" 1 "$mroot.log" "$mroot/$proofs" ||
    { tail -60 "$mroot.log" >&2; exit 1; }
' bash {} "$work/mutants" "$here" ::: "${mutations[@]}"
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "interfaces: ok"
