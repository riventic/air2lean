#!/usr/bin/env bash
# Negative checks: mutants of the translated FixedBufferAllocator (AllocFba/Gen.lean, the retained
# Zig 0.17.1 translation) must not satisfy the full-state specification. Each mutant is well-typed
# and runs without an error of its own, so the specification is what rejects it: the proof module
# named after it, rechecked against the mutated translation, fails.
#
#   fba-alloc-end-index-kept            `alloc` does not advance `end_index` (its store is deleted):
#                                       two allocations would grant the same bytes (AllocFba.Full,
#                                       `FBA.fallocSpec`'s `alloc`). M01.
#   fba-resize-failure-moves-end-index  a `resize` that fails (the growth does not fit the buffer)
#                                       still stores the grown end index: a failed resize changes
#                                       the capacity (AllocFba.Full, `resize`'s failure case keeps
#                                       the allocator's state and the grant). M02.
#   fba-resize-grow-keeps-end-index     a `resize` that grows the last allocation in place returns
#                                       `true` without storing the new end index: the grown bytes
#                                       stay free for the next allocation (AllocFba.Full,
#                                       `resize`'s success case). M02.
#   fba-remap-failure-returns-pointer   `remap` returns the old pointer when its `resize` fails: a
#                                       "moved" grant of the old length (AllocFba.Full, `remap`'s
#                                       success case needs `n` bytes). M02.
#   fba-realloc-moved-keeps-old         `Allocator.reallocAdvanced` copies to the new grant but does
#                                       not free the old one: the old block stays live and the
#                                       second fee does not come back (AllocFba.Wrappers,
#                                       `reallocAdvanced_spec`, `realloc_spec`). M02.
#
# and wrong generated invariants (AllocFba/Inv.lean: the generator is untrusted, the proofs over its
# output decide; each fails in AllocFba.Full). P09:
#
#   fba-inv-fits-any                    every request is accepted: the padded end of a large one
#                                       overflows, which panics in a safe build
#   fba-inv-fits-none                   no request is accepted: the creation post needs one
#   fba-inv-buffer-short                the slice in the struct is one byte longer than the region:
#                                       `alloc` grants a byte that the allocator does not own
#   fba-inv-next-epoch                  the invariant at `e` holds the ledger at `e + 1`: a grant of
#                                       the epoch `e` has no token for it
#
#   fba-wasm32-alloc-end-index-kept     the first mutation in the wasm32 translation
#                                       (AllocFba/Wasm32/V0_17_1, the 4-byte `end_index` store): its
#                                       evaluation no longer gives the native results
#                                       (AllocFba.Wasm32.V0_17_1.Eval's `#guard`s). T02.
#
# The mutants are built by Lake apart from the fixture (scripts/fixtures.py mutant); run from
# anywhere, under scripts/build-guard.py.
set -euo pipefail
repo_root=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)
cd "$repo_root"
here=tests/roadmap/alloc-fba
work=$(mktemp -d "${RUNNER_TEMP:-${TMPDIR:-/tmp}}/air2lean-alloc-fba-mutant.XXXXXX")
trap 'rm -rf "$work"' EXIT
# Writes each mutant's Gen.lean and Inv.lean and one line "NAME MODULE" per mutant to $work/mutants.
python3 - "$here/AllocFba/Gen.lean" "$here/AllocFba/Inv.lean" "$work" <<'EOF'
import pathlib, re, sys
src, inv, work = sys.argv[1], sys.argv[2], pathlib.Path(sys.argv[3])
text, invariant = open(src).read(), open(inv).read()
fail = ("            if i55 then (do\n"
        "              pure (.ret false))\n")
# mutant -> (function (a generic instance's name without its hash), text in it, replacement, the
# proof module that fails for it)
edits = {
    "fba-alloc-end-index-kept":
        ("heap_FixedBufferAllocator_alloc", "          let _i42 ← Zig.store (α := BitVec 64) 8 i41 i30\n", "",
         "Full"),
    "fba-resize-failure-moves-end-index":
        ("heap_FixedBufferAllocator_resize", fail,
         fail.replace("              pure", "              Zig.store (α := BitVec 64) 8 i47 i49\n              pure"),
         "Full"),
    "fba-resize-grow-keeps-end-index":
        ("heap_FixedBufferAllocator_resize", "            let _i62 ← Zig.store (α := BitVec 64) 8 i59 i61\n", "",
         "Full"),
    "fba-remap-failure-returns-pointer":
        ("heap_FixedBufferAllocator_remap", "pure (.br8 none)", "pure (.br8 (some ((← get).local5).ptr))",
         "Full"),
    "fba-realloc-moved-keeps-old":
        ("mem_Allocator_reallocAdvanced__anon_\\w+",
         "Zig.callM (heap_FixedBufferAllocator_free i124 i34 i119 p3)", "pure ()", "Wrappers"),
}
lines = []
for name, (fn, before, after, module) in edits.items():
    defs = [m.start() for m in re.finditer(rf"^def {fn} ", text, re.M)]
    assert len(defs) == 1, f"{name}: {fn} is not defined once"
    start = defs[0]
    end = text.index("\ndef ", start + 1)
    body = text[start:end]
    assert body.count(before) == 1, f"{name}: the mutated text is not once in {fn}"
    out = work / name / "AllocFba" / "Gen.lean"
    out.parent.mkdir(parents=True)
    out.write_text(text[:start] + body.replace(before, after) + text[end:])
    (out.parent / "Inv.lean").write_text(invariant)
    lines.append(f"{name} {module}\n")
# mutant of the invariant -> (text in Inv.lean's definitions, replacement)
for name, (before, after) in {
    "fba-inv-fits-any": ("(bumpFits 64 N)", "(fun _ _ => True)"),
    "fba-inv-fits-none": ("(bumpFits 64 N)", "(fun _ _ => False)"),
    "fba-inv-buffer-short": ("BitVec.ofNat 64 N.cap", "BitVec.ofNat 64 (N.cap + 1)"),
    "fba-inv-next-epoch": ("(bumpFits 64 N) N γ e", "(bumpFits 64 N) N γ (e + 1)"),
}.items():
    assert invariant.count(before) == 1, f"{name}: the mutated text is not once in Inv.lean"
    out = work / name / "AllocFba"
    out.mkdir(parents=True)
    (out / "Gen.lean").write_text(text)
    (out / "Inv.lean").write_text(invariant.replace(before, after))
    lines.append(f"{name} Full\n")
(work / "mutants").write_text("".join(lines))
EOF
mutants=()
while read -r name module; do
  mutants+=("$name")
  # The proof fails in its own module (the mutated file and the modules it imports build).
  cp "$here/AllocFba/Impl.lean" "$here/AllocFba/Full.lean" "$here/AllocFba/$module.lean" \
    "$work/$name/AllocFba/"
  python3 -B scripts/fixtures.py mutant "$name" --src "$work/$name" --fails "AllocFba.$module"
  echo "alloc-fba mutant $name: rejected (AllocFba.$module fails for it)"
done < "$work/mutants"
# Q02: the kills of the designated mutants (assurance/mutation-map.json, M01, M02 and P09).
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" "${mutants[@]}"
# The same `alloc` mutation of the wasm32 translation (T02, the 4-byte `end_index` store): its
# evaluation no longer gives the native results (AllocFba/Wasm32/V0_17_1/Eval.lean's `#guard`s).
mkdir -p "$work/wasm32/AllocFba/Wasm32/V0_17_1"
python3 - "$here/AllocFba/Wasm32/V0_17_1/Gen.lean" "$work/wasm32/AllocFba/Wasm32/V0_17_1/Gen.lean" <<'EOF'
import sys
src, dst = sys.argv[1], sys.argv[2]
text = open(src).read()
start = text.index("def heap_FixedBufferAllocator_alloc ")
store = "          let _i42 ← Zig.store (α := BitVec 32) 4 i41 i30\n"
at = text.index(store, start)
assert at < text.index("\ndef ", start + 1), "the end_index store is not in alloc"
open(dst, "w").write(text[:at] + text[at + len(store):])
EOF
cp "$here/AllocFba/Wasm32/V0_17_1/Eval.lean" "$work/wasm32/AllocFba/Wasm32/V0_17_1/"
python3 -B scripts/fixtures.py mutant alloc-fba-wasm32 --src "$work/wasm32" --fails AllocFba.Wasm32.V0_17_1.Eval
echo "alloc-fba wasm32 mutant: rejected (the evaluation differs from the native results)"
python3 -B scripts/mutation_kill_log.py --check "$here/check.sh" "$here/mutant.sh" 'fba-wasm32-alloc-end-index-kept'
