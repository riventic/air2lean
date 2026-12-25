#!/usr/bin/env bash
# `std.Io` as an open interface (docs/interfaces.md, "std.Io"; --io-model translated): clients
# of every `Io` that call through the vtable's `random`, `now`, file and futex slots, proved from the slots'
# library contracts, implementations that meet them, and the negatives (a call through a slot
# without a contract is rejected; a client outside its slot's contract, and an `Io` that breaks
# the contract, have no proof).
# Needs a built translator and the library modules that the fixture imports (`scripts/lean-deps.py
# --build` builds them); runs no compiler. Each Zig version's exports translate under their
# registry and elaborate, the proofs hold over them, and the 0.17.1 translations are the retained
# ones byte for byte.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-open
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
python3 -B scripts/lean-deps.py --build tests/roadmap/io-open
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-open.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-open
export LEAN_PATH="$work/IoOpenRoot:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$work/IoOpenRoot/IoOpen"
# translate VERSION AIR MODULE PREFIX REGISTRY: the export's translation, elaborated.
translate() {
  "$translator" "$here/$2/$1" -o "$work/IoOpenRoot/IoOpen/$3.lean" --namespace "IoOpen.$3" \
    --prefix "$4" --profile abi64-le-v1 --model-registry "$here/$5" --io-model translated
  "${lean_cmd[@]}" -R "$work/IoOpenRoot" -o "$work/IoOpenRoot/IoOpen/$3.olean" \
    "$work/IoOpenRoot/IoOpen/$3.lean"
}
# proofs VERSION MODULE: the proofs over the last translations, with only the standard axioms in
# every theorem and definition (an instance of a contract is a definition). VX_Y_Z/MODULE.lean
# replaces MODULE.lean for a version whose code differs, and a file that was generated again from
# the version's translation the retained one.
proofs() {
  local out="$work/$2-$1.txt" source="$here/IoOpen/V${1//./_}/$2.lean" names
  [ -f "$source" ] || source="$work/retranslated-$1/IoOpen/$2.lean"
  [ -f "$source" ] || source="$here/IoOpen/$2.lean"
  names=$(sed -nE 's/^(theorem|def) ([^ :({[]+).*/\2/p' "$source")
  { cat "$source"; echo
    for name in $names; do echo "#print axioms IoOpen.$2.$name"; done
  } > "$work/IoOpenRoot/IoOpen/$2.lean"
  "${lean_cmd[@]}" -R "$work/IoOpenRoot" -o "$work/IoOpenRoot/IoOpen/$2.olean" \
    "$work/IoOpenRoot/IoOpen/$2.lean" > "$out" 2>&1 || { cat "$out" >&2; exit 1; }
  python3 - "$out" "$(wc -w <<< "$names")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "io-open: $2 holds over the $1 translation"
}
# The invariant of `writeStreamingAll`'s loop, generated again from the 0.16.0 translation.
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$here/IoOpen/IoFileInv.lean" \
  "$here/air-file/0.16.0" "$work/retranslated-0.16.0"
# The 0.17.1 round last: its sources stay for the retained comparison and the negatives.
for version in 0.16.0 0.17.1; do
  translate "$version" air IoSlot ioslot. registry.json
  translate "$version" air-file IoFile iofile. registry.json
  translate "$version" air-futex IoFutex sync. registry-futex.json
  translate "$version" air-park IoPark iopark. registry-futex.json
  for module in IoSlotSpec IoFileSpec IoFileInv IoFileAll IoFutexSpec IoEventSpec IoCondSpec IoSemSpec IoRwLockSpec IoFutexCx \
      IoMutexCounter IoPrimRuns IoParkSpec; do
    proofs "$version" "$module"
  done
done
for module in IoSlot IoFile IoFutex IoPark; do
  cmp "$work/IoOpenRoot/IoOpen/$module.lean" "$here/IoOpen/$module.lean"
done
# The retained invariant is the generator's for the 0.17.1 translation, byte for byte, without a
# network (scripts/invgen.py).
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/IoOpen/IoFileInv.lean"
# The four primitives with a broken waking operation, and std's stream wrappers with a wrong read-back.
python3 -B "$here/mutations.py" run "$work/IoOpenRoot"
# A client outside its slot's contract: every theorem of IoSlotNeg.lean and IoFileNeg.lean fails,
# at its obstruction (the files' docs).
for module in IoSlotNeg IoFileNeg; do
status=0
"${lean_cmd[@]}" -R "$work/IoOpenRoot" "$here/IoOpen/$module.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$here/IoOpen/$module.lean" "$work/neg.txt" "$status" "$module" <<'PY'
import re, sys
source, text, status = open(sys.argv[1]).read().splitlines(), open(sys.argv[2]).read(), sys.argv[3]
module = sys.argv[4]
def theorem_at(n):
    return next(m.group(1) for line in reversed(source[:n]) if (m := re.match(r"theorem (\S+)", line)))
errors = {theorem_at(int(m.group(1))) for m in re.finditer(module + r"\.lean:(\d+):\d+: error", text)}
want = {m.group(1) for line in source if (m := re.match(r"theorem (\S+)", line))}
assert status != "0" and errors == want, f"{module}.lean: failing {sorted(errors)}, want {sorted(want)}\n{text}"
# where each walk stops, and the claims beyond the contracts as its open goals
obstructions = {
    "IoSlotNeg": (r"fsym: no rule for the command\n  ConcM\.liftMem \(load Ptr 8 \(io\.vtable\.add 728\)\)",
                  r"⊢ i\d+\.toNat = 1\n", r"⊢ i\d+\.nanoseconds\.toNat = 7\n"),
    "IoFileNeg": (r"⊢ l'\.wrote = l\.wrote \+\+ bytes\n",
                  r"⊢ ∀ \(n : BitVec 64\), Except\.ok \S+ = Except\.ok n →\s+"
                  r"n\.toNat = \(fileBytes hd D splat\.toNat\)\.length\n",
                  r"fsym: no rule for the command\n  extCall \(Ext\.call1 i\d+ io\.userdata")}
for obstruction in obstructions[module]:
    assert re.search(obstruction, text), (obstruction, text)
print(f"io-open: {module}: {len(want)} clients outside the slot's contract fail at their obstruction")
PY
done
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "io-open: ok"
