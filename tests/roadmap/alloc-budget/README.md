# A program's own allocator against the allocator contract (M01)

`budget.zig` defines its own `std.mem.Allocator`: `Budget`, a context struct with four vtable
functions, passes every request on to a child allocator and keeps the bytes that are out within a
limit. Everything is translated from the AIR (`--allocator-model translated`), with the allocator
interface open (`tests/roadmap/interfaces/registry-alloc.json`, EXT-05), so the entries are proved
over every child and the closed program for every environment.

| File | Content |
|---|---|
| `air/0.17.1/budget-linux/`, `exports.json`, `exports.lock.json` | Zig 0.17.1 AIR, x86_64-linux, and its pin (`scripts/fixture-exports.py`) |
| `AllocBudget/Gen.lean` | the retained translation; `check.sh` requires the fresh one to be byte-identical |
| `AllocBudget/Inv.lean` | the generated invariant of the child, `FixedBufferAllocator` (`scripts/invgen.py`); its record says why `Budget` has none (engine ledger row `invgen-counting-wrapper`) |
| `AllocBudget/Impl.lean` | the entries, the dispatch tables, and `Budget`'s memory as an instance of the library's counting-wrapper family (`ZigLean/Sep/Inv/Tally.lean`) |
| `AllocBudget/Spec.lean` | the policy: `alloc_at`, `resize_at`, `remap_at`, `free_at` give the count after each entry exactly, from every count; the contract: `cAllocSpec`, `cAllocSpec_dispatch` (through the vtable), `fallocSpec`; `cAllocSpec.creation` |
| `AllocBudget/Fba.lean` | the translated `FixedBufferAllocator` as a child (`fba`, `fba_spec`) |
| `AllocBudget/Client.lean` | `client_spec`: the client over every allocator that meets the contract |
| `AllocBudget/Start.lean` | `client_start`: the program from its start memory, with no allocator assumed |
| `AllocBudget/Admission.lean` | the creation precondition holds in a real state |
| `AllocBudget/Eval.lean` | the translated program evaluates to `expected.txt` |
| `AllocBudget/Neg.lean` | wrong clients, run in the kernel: a block given to the wrong allocator (both ways), a use after free; and a refusal that changes nothing |
| `mutant.sh` | four mutants of the entries that `Spec.lean` rejects |
| `native.zig`, `expected.txt` | the native run (`check.sh` with `AIR2LEAN_NATIVE_ZIG`) |

```sh
lake build air2lean
bash tests/roadmap/alloc-budget/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig-0.17.1/zig bash tests/roadmap/alloc-budget/check.sh   # also native
```

Only the Zig 0.17.1 translation is proved. `client_start` is partial correctness: a run that ends
returns the client's sum or `1000`, or stops with a stack overflow.
