#!/usr/bin/env bash
# The translated FixedBufferAllocator against the full-state allocator specification (P4a):
# the retained translation is the fresh one; the entries satisfy FAllocSpec (Full.lean), the
# generated std.mem.Allocator wrappers meet their contracts over it (Wrappers.lean) and the client
# is proved through them (Client.lean, also from the program's start), all walked by the general
# tactic fsym; the client evaluates to the native results; a mutated alloc fails the proof
# (mutant.sh). Every Lean file is a module of the fixture's library AllocFba
# (tests/roadmap/lakefile.toml), built by Lake with what it imports (scripts/fixtures.py; run it
# under scripts/build-guard.py). Needs a built translator; runs no compiler. The AIR is
# exports.json's export, pinned by exports.lock.json (scripts/fixture-exports.py), of Zig 0.14.1,
# 0.15.2, 0.16.0 and 0.17.1. The retained translation is 0.17.1's; over each other version's, in a
# check tree, the whole library is built and audited again (README, "Every Zig version"). With
# AIR2LEAN_NATIVE_ZIG (a stock Zig of a supported version), also builds and runs native.zig and
# compares it with expected.txt.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-fba
translator=${AIR2LEAN_TRANSLATOR:-"$repo_root/.lake/build/bin/air2lean"}
[ -x "$translator" ] || { echo 'build the translator first (lake build air2lean)' >&2; exit 1; }
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-fba.XXXXXX")
trap 'rm -rf "$work"' EXIT
python3 -B scripts/fixture-exports.py check alloc-fba
translate() {  # translate VERSION OUT
  "$translator" "$here/air/$1/client-linux" -o "$2" \
    --namespace AllocFba.Gen --prefix client. --allocator-model translated
}
# The retained translation is the fresh one, byte for byte (Lake builds the retained file).
translate 0.17.1 "$work/Gen.lean"
cmp "$work/Gen.lean" "$here/AllocFba/Gen.lean"
# The wasm32-wasi exports at the 32-bit pointer width (AllocFba/Wasm32/<V>/Gen.lean); their
# Eval.lean (`#guard`s: the native results, expected.txt) is written for 0.17.1 and instantiated.
for v in 0.17.1 0.16.0; do
  V="V${v//./_}"
  "$translator" "$here/air/$v/client-wasm32" -o "$work/Gen-wasm32-$v.lean" \
    --namespace "AllocFba.Wasm32.$V.Gen" --prefix client. --allocator-model translated
  cmp "$work/Gen-wasm32-$v.lean" "$here/AllocFba/Wasm32/$V/Gen.lean"
done
python3 -B scripts/fixtures.py instance "$here/AllocFba/Wasm32/V0_17_1/Eval.lean" --subst V0_17_1=V0_16_0
# Negative: at 32 bits `@returnAddress` is a 32-bit `usize`; the same export with a 64-bit one
# (the 64-bit profile's type) is rejected.
cp -R "$here/air/0.17.1/client-wasm32" "$work/retaddr64"
python3 - "$work/retaddr64/mem.Allocator.alloc__func_0.json" <<'EOF'
import json, sys
path = sys.argv[1]
doc = json.load(open(path))
doc["types"].append({"k": "int", "signed": False, "bits": 64, "abi_size": 8, "abi_align": 8})
def walk(x):
    if isinstance(x, dict):
        if x.get("tag") == "ret_addr":
            x["ty"] = len(doc["types"]) - 1
        for v in x.values(): walk(v)
    elif isinstance(x, list):
        for v in x: walk(v)
walk(doc["body"])
json.dump(doc, open(path, "w"))
EOF
if "$translator" "$work/retaddr64" -o "$work/retaddr64.lean" --namespace X --prefix client. \
    --allocator-model translated 2> "$work/retaddr64.err"; then
  echo "alloc-fba: a 64-bit @returnAddress on wasm32 was accepted" >&2; exit 1
fi
grep -q "@returnAddress must have type usize" "$work/retaddr64.err" \
  || { cat "$work/retaddr64.err" >&2; echo "alloc-fba: wrong rejection of the 64-bit @returnAddress" >&2; exit 1; }
# Axioms of every theorem of the proof modules, from the built environment: only the standard ones.
# Named: the theorems, and `FBA.ledger`, a definition (a `ResetLedger` whose fields are proofs).
named=()
for name in Wrappers.realloc_of Wrappers.allocSentinel_of FBA.fallocSpec FBA.fthread_alloc \
    FBA.fthread_resize FBA.fthread_remap FBA.fthread_free FBA.freset_spec FBA.fown_init \
    FBA.fallocator_init FBA.fallocator_creation FBA.fallocSpec.creation FBA.ledger \
    FBA.fpad_spec FBA.fthread_alloc_at FBA.fthread_alloc_room FBA.fown_init_at \
    Client.client_spec Client.client_start; do
  named+=(--declaration "AllocFba.$name")
done
check_library() {  # the library, including creation/domain controls and AllocFba/Eval.lean (`#guard`s)
  python3 -B scripts/fixtures.py build AllocFba &&
  python3 -B scripts/fixtures.py audit AllocFba.Client AllocFba.Full \
    AllocFba.Wrappers AllocFba.Creation AllocFba.CreationDomain "${named[@]}"
}
check_library
# The same proof text over the Zig 0.16.0, 0.15.2 and 0.14.1 translations, each in a check tree
# with it in place of the retained one (scripts/check-tree.py: the tree clones the root build).
# The allocator's entries (`heap_FixedBufferAllocator_*`) translate to the same code in every
# version; the wrappers before 0.17.1 push no result slot and frame the stack token (Wrappers.lean,
# "Stack room"). 0.14.1's AIR is of client-0.14.1/client.zig (its `alignedAlloc` API).
#
# A generic instance is named by its key (`<fn>__anon_<key>`, Air2Lean/Air/Anon.lean), which
# covers its comptime arguments: 0.14.1's `alignedAlloc(u8, 4, n)` takes a `u29` where the
# later versions take a `mem.Alignment`, so the same instance has another name there. In each
# check tree the proof modules use the version's names: every instance name they use that the
# version's translation lacks becomes that translation's only instance of the same function (more
# than one, or none, fails).
version_names() {  # version_names GEN OUTDIR: OUTDIR/<Module>.lean for each renamed proof module
  python3 - "$1" "$2" "$here/AllocFba" <<'EOF'
import pathlib, re, sys
gen, out, lib = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), pathlib.Path(sys.argv[3])
defs = set(re.findall(r'^def ([A-Za-z0-9_]+)', gen.read_text(), re.M))
inst = re.compile(r'\b([A-Za-z0-9_]+?)__anon_([0-9a-f]+)\b')
for src in sorted(lib.glob('*.lean')):
    if src.name == 'Gen.lean':
        continue
    text = src.read_text()
    renames = {}
    for m in inst.finditer(text):
        name = m.group(0)
        if name in defs or name in renames:
            continue
        same = sorted(d for d in defs if d.startswith(m.group(1) + '__anon_'))
        if len(same) != 1:
            sys.exit('alloc-fba: %s uses %s; %s has %s' % (src.name, name, gen.name,
                     ', '.join(same) or 'no instance of it'))
        renames[name] = same[0]
    if renames:
        out.mkdir(parents=True, exist_ok=True)
        text = re.sub(r'\b(%s)\b' % '|'.join(map(re.escape, renames)), lambda m: renames[m.group(0)], text)
        (out / src.name).write_text(text)
        print(src.name, ' '.join('%s=%s' % kv for kv in sorted(renames.items())), file=sys.stderr)
EOF
}
for v in 0.16.0 0.15.2 0.14.1; do
  tree=$repo_root/.lake/check-tree/alloc-fba-$v
  translate "$v" "$work/Gen-$v.lean"
  version_names "$work/Gen-$v.lean" "$work/names-$v"
  replace=(--replace "$here/AllocFba/Gen.lean=$work/Gen-$v.lean")
  for f in "$work/names-$v"/*.lean; do
    [ -e "$f" ] && replace+=(--replace "$here/AllocFba/$(basename "$f")=$f")
  done
  python3 -B scripts/check-tree.py create "$tree" "${replace[@]}"
  (cd "$tree" && check_library)
done
bash "$here/mutant.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  # Zig 0.14.1 runs native.zig over the client it exports (client-0.14.1/client.zig).
  native=$here/native.zig
  case $("$AIR2LEAN_NATIVE_ZIG" version) in
    0.14.*) mkdir "$work/native-0.14.1"
            cp "$here/native.zig" "$here/client-0.14.1/client.zig" "$work/native-0.14.1/"
            native=$work/native-0.14.1/native.zig ;;
  esac
  "$AIR2LEAN_NATIVE_ZIG" build-exe ${AIR2LEAN_ROSETTA_LINK_FLAGS:-} -OReleaseSafe "$native" --cache-dir "$work/cache" \
    --global-cache-dir "$work/cache" -femit-bin="$work/native"
  "$work/native" 2> "$work/native.txt"
  diff "$here/expected.txt" "$work/native.txt"
  # The same results on wasm32-wasi (32-bit usize and slices), under Node's WASI.
  "$AIR2LEAN_NATIVE_ZIG" build-exe -OReleaseSafe -target wasm32-wasi "$native" \
    --cache-dir "$work/cache" --global-cache-dir "$work/cache" -femit-bin="$work/native.wasm"
  node --no-warnings tests/roadmap/pointer-width/run-wasi.mjs "$work/native.wasm" 2> "$work/native-wasm32.txt"
  diff "$here/expected.txt" "$work/native-wasm32.txt"
fi
echo "alloc-fba: ok"
