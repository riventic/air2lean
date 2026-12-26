# Slot pools with a generated state (P09)

`pools.zig` defines six allocators that hand out slots of their own buffer and keep a free list. `air2lean-invgen` writes
the state of the two that its slot pool family covers (`docs/invariant-synthesis.md`, "allocator states"), and the record
of `AllocPools/Inv.lean` says why the other four have none. The first client of the family is
`tests/roadmap/alloc-slots`; these differ from its `Pool` in the slots, the order of the fields, what the word counts, the
names of the entries and the code. None of the six resizes a grant, and none checks the pointer that comes back.

| Allocator | What it does | Generated |
|---|---|---|
| `Cells` | slots of 24 bytes at the alignment 8; its word counts the slots that were never handed out | size and alignment of the item, the word as what is left |
| `Lines` | slots of 64 bytes at the alignment 64, which the slice has and the item has not | the slice's alignment, the word as what was cut |
| `Loose` | its word counts the grants that are out, and its slots come to the free list one by one | none: no reading of the word closes the walks |
| `Tails` | the link is at the end of the slot | none: the family's free slot starts with its link |
| `Blocks` | the free list is of another type than the slice's items | none |
| `Counted` | a second word counts the refusals | none |

| File | Content |
|---|---|
| `air/0.17.1/pools-linux/`, `exports.json`, `exports.lock.json` | Zig 0.17.1 AIR, x86_64-linux, and its pin (`scripts/fixture-exports.py`) |
| `AllocPools/Gen.lean` | the retained translation; `check.sh` requires the fresh one to be byte-identical |
| `AllocPools/Inv.lean` | the generated states (`scripts/invgen.py`) |
| `AllocPools/Impl.lean` | the entries |
| `AllocPools/Spec.lean` | `cells`, `lines`: each meets `CAllocSpec`, with no allocator assumed |
| `AllocPools/Eval.lean` | the translated program evaluates to `expected.txt` |
| `mutant.sh` | four mutants of the invariants and one of the program that `Spec.lean` rejects |
| `native.zig`, `expected.txt` | the native run (`check.sh` with `AIR2LEAN_NATIVE_ZIG`) |

```sh
lake build air2lean
bash tests/roadmap/alloc-pools/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig-0.17.1/zig bash tests/roadmap/alloc-pools/check.sh   # also native
```
