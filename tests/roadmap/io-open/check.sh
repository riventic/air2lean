#!/usr/bin/env bash
# `std.Io` as an open interface (docs/interfaces.md, "std.Io"; --io-model translated): a client
# of every `Io` that calls through the vtable's `random` slot, proved from the slot's library
# contract, a toy implementation of the program that meets it, and the negatives (a call through
# a slot without a contract is rejected; a client outside its slot's contract has no proof).
# Needs a built translator and `lake build ZigLean ZigLean.Sep.Alloc.Wrappers
# ZigLean.Sep.Iface.Dispatch ZigLean.Sep.Fsym.Auto ZigLean.Sep.Mem.Block ZigLean.Sep.Fsym.AutoPrim
# ZigLean.Sep.Mem.Typed ZigLean.Sep.Mem.Try ZigLean.Sep.Alloc.Region`; runs no compiler. Each Zig
# version's export translates under the registry and elaborates, the proofs hold over it, and the
# 0.17.1 translation is the retained one byte for byte.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/io-open
[ "$#" -eq 0 ] || { echo 'usage: check.sh' >&2; exit 2; }
python3 -B scripts/lean-deps.py --build "$here"
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
lean_cmd=(python3 -B scripts/lean-deps.py --lean)  # `lake env lean` with Lake's native fsym
if [ -n "${AIR2LEAN_LEAN:-}" ]; then lean_cmd=("$AIR2LEAN_LEAN"); fi
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-io-open.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check io-open
export LEAN_PATH="$work/IoOpenRoot:$repo_root/.lake/build/lib/lean${LEAN_PATH:+:$LEAN_PATH}"
mkdir -p "$work/IoOpenRoot/IoOpen"
# The 0.17.1 round last: its sources stay for the retained comparison, the axioms and the
# negatives.
for version in 0.16.0 0.17.1; do
  "$translator" "$here/air/$version" -o "$work/IoOpenRoot/IoOpen/IoSlot.lean" --namespace IoOpen.IoSlot \
    --prefix ioslot. --profile abi64-le-v1 --model-registry "$here/registry.json" --io-model translated
  "${lean_cmd[@]}" -R "$work/IoOpenRoot" -o "$work/IoOpenRoot/IoOpen/IoSlot.olean" \
    "$work/IoOpenRoot/IoOpen/IoSlot.lean"
  # The proofs, with only the standard axioms.
  { cat "$here/IoOpen/IoSlotSpec.lean"; echo
    grep -o '^theorem [^ :({\[]*' "$here/IoOpen/IoSlotSpec.lean" | while read -r _ t; do
      echo "#print axioms IoOpen.IoSlotSpec.$t"; done; } > "$work/IoOpenRoot/IoOpen/IoSlotSpec.lean"
  "${lean_cmd[@]}" -R "$work/IoOpenRoot" -o "$work/IoOpenRoot/IoOpen/IoSlotSpec.olean" \
    "$work/IoOpenRoot/IoOpen/IoSlotSpec.lean" > "$work/spec-$version.txt" 2>&1 ||
    { cat "$work/spec-$version.txt" >&2; exit 1; }
  python3 - "$work/spec-$version.txt" "$(grep -c '^theorem ' "$here/IoOpen/IoSlotSpec.lean")" <<'PY'
import re, sys
text, n = open(sys.argv[1]).read(), int(sys.argv[2])
groups = re.findall(r"depends on axioms: \[([^\]]*)\]|(does not depend on any axioms)", text)
used = {a.strip() for g, _ in groups for a in g.split(",") if a.strip()}
assert ": error" not in text and len(groups) == n, text
assert used <= {"propext", "Classical.choice", "Quot.sound"}, text
PY
  echo "io-open: IoSlotSpec holds over the $version translation"
done
cmp "$work/IoOpenRoot/IoOpen/IoSlot.lean" "$here/IoOpen/IoSlot.lean"
# A client outside its slot's contract: every theorem of IoSlotNeg.lean fails, at its
# obstruction (the file's doc).
status=0
"${lean_cmd[@]}" -R "$work/IoOpenRoot" "$here/IoOpen/IoSlotNeg.lean" > "$work/neg.txt" 2>&1 || status=$?
python3 - "$here/IoOpen/IoSlotNeg.lean" "$work/neg.txt" "$status" <<'PY'
import re, sys
source, text, status = open(sys.argv[1]).read().splitlines(), open(sys.argv[2]).read(), sys.argv[3]
def theorem_at(n):
    return next(m.group(1) for line in reversed(source[:n]) if (m := re.match(r"theorem (\S+)", line)))
errors = {theorem_at(int(m.group(1))) for m in re.finditer(r"IoSlotNeg\.lean:(\d+):\d+: error", text)}
want = {m.group(1) for line in source if (m := re.match(r"theorem (\S+)", line))}
assert status != "0" and errors == want, f"IoSlotNeg.lean: failing {sorted(errors)}, want {sorted(want)}\n{text}"
# the other slot: the walk stops at the load of the `random` slot, which no fact reaches
assert "fsym: no rule for the command\n  ConcM.liftMem (load Ptr 8 (io.vtable.add 728))" in text, text
# beyond the contract: the claim is the walk's one open goal
assert re.search(r"⊢ i\d+\.toNat = 1\n", text), text
print(f"io-open: IoSlotNeg: {len(want)} clients outside the slot's contract fail at their obstruction")
PY
PYTHONDONTWRITEBYTECODE=1 python3 "$here/test_cli.py" "$translator"
echo "io-open: ok"
