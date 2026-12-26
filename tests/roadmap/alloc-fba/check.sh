#!/usr/bin/env bash
# The translated FixedBufferAllocator against the full-state allocator specification (P4a):
# the retained translation is the fresh one and the invariant (Inv.lean) is what the generator
# writes for it; the entries satisfy FAllocSpec (Full.lean), the generated std.mem.Allocator wrappers meet their contracts over it (Wrappers.lean) and the client
# is proved through them (Client.lean, also from the program's start), all walked by the general
# tactic fsym; the client evaluates to the native results; a mutated alloc fails the proof
# (check-mutants.sh, a step of its own). Every Lean file is a module of the fixture's library AllocFba
# (tests/roadmap/lakefile.toml), built by Lake with what it imports (scripts/fixtures.py; run it
# under scripts/build-guard.py). Needs a built translator; runs no compiler. The AIR is
# exports.json's export, pinned by exports.lock.json (scripts/fixture-exports.py), of Zig 0.14.1,
# 0.15.2, 0.16.0 and 0.17.1, and of a FixedBufferAllocator with permuted fields. The retained
# translation is 0.17.1's; over each other one, in a check tree, the invariant is generated again and
# the whole library is built and audited (README, "Every Zig version"). With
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
# The generated invariant is the generator's, byte for byte, without a network (scripts/invgen.py).
AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py check --offline "$here/AllocFba/Inv.lean"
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
named=()
for name in FBA.fallocSpec FBA.fthread_alloc \
    FBA.fthread_resize FBA.fthread_remap FBA.fthread_free FBA.fcallocSpec FBA.freset_spec \
    FBA.fallocSpec.creation FBA.creation_start \
    FBA.fpad_spec FBA.fthread_alloc_at FBA.fthread_alloc_room \
    Wrappers.realloc_of Wrappers.allocSentinel_of Client.fallocator_init Client.client_spec; do
  named+=(--declaration "AllocFba.$name")
done
modules=(AllocFba.Client AllocFba.Wrappers AllocFba.Full AllocFba.Threads AllocFba.Admission AllocFba.CreationDomain)
# The library, including creation/domain controls and AllocFba/Eval.lean (`#guard`s).
python3 -B scripts/fixtures.py build AllocFba
python3 -B scripts/fixtures.py audit AllocFba.Start "${modules[@]}" "${named[@]}" \
  --declaration AllocFba.Client.client_start
# The same proof text over the Zig 0.16.0, 0.15.2 and 0.14.1 translations, and over the 0.17.1 one of
# an allocator with permuted fields (permuted/: `buffer` at offset 0, `end_index` at 16), each in a
# check tree with it and the invariant generated from it in place of the retained ones
# (scripts/invgen.py retranslate; scripts/check-tree.py: the tree clones the root build).
# The allocator's entries (`heap_FixedBufferAllocator_*`) translate to the same code in every
# version; the wrappers before 0.17.1 push no result slot and frame the stack token (Wrappers.lean,
# "Stack room"). 0.14.1's AIR is of client-0.14.1/client.zig (its `alignedAlloc` API).
#
# Instances are named by their key, which covers their comptime arguments: 0.14.1's
# `alignedAlloc` instance has another name, which its check tree's proof modules take
# (scripts/fixtures.py version-names: matched only where each translation has one instance).
# The start-memory example (AllocFba/Start.lean) names the six globals the client uses and frames
# the program's others (`Gen.globals0`: 0.15.2's and 0.14.1's seventh, the empty constant their
# `mem.sliceAsBytes` returns). 0.14.1's wrappers compute the vtable call's alignment at run
# time (`{ bits := 0#6 }`), which `fsym` compares with the rules' `mem_Alignment.«1»` by value.
proofs=()
for f in "$here"/AllocFba/*.lean; do
  case $(basename "$f") in Gen.lean | Inv.lean) ;; *) proofs+=("$f") ;; esac
done
for v in 0.16.0 0.15.2 0.14.1 permuted; do
  tree=$repo_root/.lake/check-tree/alloc-fba-$v
  AIR2LEAN_TRANSLATOR=$translator python3 -B scripts/invgen.py retranslate "$here/AllocFba/Inv.lean" \
    "$here/air/$v/client-linux" "$work/$v"
  python3 -B scripts/fixtures.py version-names "$here/AllocFba/Gen.lean" "$work/$v/AllocFba/Gen.lean" \
    "$work/names-$v" "${proofs[@]}"
  replace=(--replace "$here/AllocFba/Gen.lean=$work/$v/AllocFba/Gen.lean"
           --replace "$here/AllocFba/Inv.lean=$work/$v/AllocFba/Inv.lean")
  for f in "$work/names-$v"/*.lean; do
    if [ -e "$f" ]; then replace+=(--replace "$here/AllocFba/$(basename "$f")=$f"); fi
  done
  python3 -B scripts/check-tree.py create "$tree" "${replace[@]}"
  # These roots import or are all the audited modules. Literal targets let the shared
  # build select AllocFba without building unrelated fixture libraries.
  (cd "$tree" && 
    python3 -B scripts/fixtures.py build AllocFba.CreationDomain AllocFba.Eval AllocFba.Start AllocFba.Threads AllocFba.Admission &&
    python3 -B scripts/fixtures.py audit AllocFba.Start "${modules[@]}" "${named[@]}" \
      --declaration AllocFba.Client.client_start)
done
# Wrong entries get no checking invariant: the generator, run on each mutant, finds none.
AIR2LEAN_TRANSLATOR=$translator python3 -B tests/roadmap/loop-tactics/invgen_program_mutants.py \
  "$here/program-mutants.json" "$here/check.sh"
if [ -n "${AIR2LEAN_NATIVE_ZIG:-}" ]; then
  # permuted/ is this Zig's allocator with only its fields permuted.
  if [ "$("$AIR2LEAN_NATIVE_ZIG" version)" = 0.17.1 ]; then
    python3 -B "$here/permuted/same.py" "$AIR2LEAN_NATIVE_ZIG"
  fi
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
echo "alloc-fba: ok (not run here: its mutants, bash $here/check-mutants.sh)"
