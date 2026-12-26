# Allocators that wrap one child, with a generated state (P09)

`wrappers.zig` defines five allocators over a child `std.mem.Allocator`. `air2lean-invgen` writes the state of the
three that its wrapper family covers (`docs/invariant-synthesis.md`, "allocator states"), and the record of
`AllocWrappers/Inv.lean` says why the other two have none. The first client of the family is `tests/roadmap/alloc-budget`;
these differ from its `Budget` in the layout, the number of words, the names of the entries, the code and the policy.

| Allocator | What it does | Generated |
|---|---|---|
| `Quota` | keeps the bytes that are out within `cap`; two more words that no entry changes; its count is the first word | count, limit, other words as parameters |
| `Counter` | counts the bytes that are out, no limit; `remap` is std's `noRemap` | count, bounded by the word itself |
| `Forward` | passes every request up to `largest` on and changes none of its words; the translator renames its field `id` (`id_air2lean1`) | the child's invariant with the struct |
| `Peak` | also keeps the most bytes that were ever out, so an entry changes a second word | none, with the reason |
| `Twin` | has the renamed field `id` where another struct, `Shadow`, has one named `id_air2lean1` | none: the two cannot be told apart |

| File | Content |
|---|---|
| `air/0.17.1/wrappers-linux/`, `exports.json`, `exports.lock.json` | Zig 0.17.1 AIR, x86_64-linux, and its pin (`scripts/fixture-exports.py`) |
| `AllocWrappers/Gen.lean` | the retained translation; `check.sh` requires the fresh one to be byte-identical |
| `AllocWrappers/Inv.lean` | the generated states (`scripts/invgen.py`) |
| `AllocWrappers/Impl.lean` | the entries and the dispatch tables |
| `AllocWrappers/Spec.lean` | `quota`, `counter`, `forward`: each meets `CAllocSpec` over every child that does; `stack`: so do the three on top of each other, called through their vtables |
| `Headers.lean` | the lookup of a struct by the names of its fields: renamed fields found, two structs with one spelling rejected |
| `AllocWrappers/Eval.lean` | the translated program evaluates to `expected.txt` |
| `mutant.sh` | four mutants of the invariants and three of the program that `Spec.lean` rejects |
| `native.zig`, `expected.txt` | the native run (`check.sh` with `AIR2LEAN_NATIVE_ZIG`) |

```sh
lake build air2lean
bash tests/roadmap/alloc-wrappers/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig-0.17.1/zig bash tests/roadmap/alloc-wrappers/check.sh   # also native
```

`Counter` refuses a request that its count cannot hold. Without that check the entry panics when the sum of the
grants' lengths passes `maxInt(usize)`, which the contract of the child does not exclude, so the proof and the
generator reject it (mutant `wrapper-counter-unchecked`).
