# The address of a constant (SEM-07, V02)

Zig does not say whether two constants are one object, and its builds differ
([the note](../../../docs/architecture-audit/2027-01-01-constant-addresses.md)). Each root of `constants.zig` compares the
addresses of one pair.

| File | What it holds |
| --- | --- |
| `native.txt` | the native results on x86_64-linux: Debug on the self-hosted backend, Debug on LLVM, ReleaseSafe on LLVM; `NAME@VERSION` is the row of one version that differs; `unions` is native only (`native.zig`) |
| `model.txt` | the results of the generated model, and of the AIR interpreter, under the three placements of `Placements.lean`: no overlap, each block on the longest one that ends in its bytes, one address proposed for every block |
| `keys.txt` | 1 for a pair that is one block (`Func.constKey?`) |
| `Rule.lean` | the placement rule on two globals, checked by the kernel |

`check.sh` requires each native result to be the model's under some placement, so no theorem for every placement excludes
one. A pair with one result under all three placements (`twice`, `across`, `other`, `writable`) has it in every build.
`mutants.py` changes the key and the placement rule. `check.sh --native` runs the roots with a stock Zig.

`emptyAligned` is equal under one placement and in no build, and so may a constant and its prefix be: the model claims
less than it could there.
