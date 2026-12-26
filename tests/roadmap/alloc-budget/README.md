# A program's own allocator against the allocator contract (M01)

`budget.zig` defines its own `std.mem.Allocator`: `Budget`, a context struct with four vtable
functions, passes every request on to a child allocator and keeps the bytes that are out within a
limit. Everything is translated from the AIR, with the allocator
interface open (`tests/roadmap/interfaces/registry-alloc.json`, EXT-05), so the entries are proved
over every child and the closed program for every environment.

| File | Content |
|---|---|
| `air/{0.14.1,0.15.2,0.16.0,0.17.1}/budget-linux/`, `exports.json`, `exports.lock.json` | the AIR of `budget.zig` from each Zig version, x86_64-linux, and its pin (`scripts/fixture-exports.py`) |
| `AllocBudget/Gen.lean` | the retained translation (Zig 0.17.1's); `check.sh` requires the fresh one to be byte-identical, and builds and audits the library again over each other version's ("Every Zig version") |
| `AllocBudget/Inv.lean` | the generated invariants (`scripts/invgen.py`): `Budget`'s memory with the library's counting-wrapper family over it (`ZigLean/Sep/Inv/Tally.lean`), and the child's, `FixedBufferAllocator` |
| `AllocBudget/Impl.lean` | the entries and the dispatch tables |
| `AllocBudget/Spec.lean` | the policy: `alloc_at`, `resize_at`, `remap_at`, `free_at` give the count after each entry exactly, from every count; the contract: `cAllocSpec`, `cAllocSpec_dispatch` (through the vtable), `fallocSpec`; `cAllocSpec.creation` |
| `AllocBudget/Fba.lean` | the translated `FixedBufferAllocator` as a child (`fba`, `fba_spec`) |
| `AllocBudget/Client.lean` | `client_spec`: the client over every allocator that meets the contract |
| `AllocBudget/Start.lean` | `client_start`: the program from its start memory, with no allocator assumed |
| `AllocBudget/Total.lean` | the entries return: the statements of `Spec.lean` with the child's deadline (`cAllocSpec_total`, `fallocSpec_total : FAllocSpec FLogic.total`) |
| `AllocBudget/ClientTotal.lean` | the client returns, over every allocator whose entries do (`client_total`, `client_solo_total`) |
| `AllocBudget/StartTotal.lean` | `client_start_total`: the program returns from its start memory with a stack budget |
| `AllocBudget/Retry.lean` | an `alloc` that retries for ever meets the partial contract (`retry_partial`) and no total one (`retry_not_total`) |
| `AllocBudget/Admission.lean` | the creation precondition holds in a real state |
| `AllocBudget/Eval.lean` | the translated program evaluates to `expected.txt` |
| `AllocBudget/Neg.lean` | wrong clients, run in the kernel: a block given to the wrong allocator (both ways), a use after free; and a refusal that changes nothing |
| `mutants.py` (`check-mutants.sh`, not run by `check.sh`) | four mutants of the entries that `Spec.lean` rejects, and one that retries for ever, which `Total.lean` rejects |
| `native.zig`, `expected.txt` | the native run (`check.sh` with `AIR2LEAN_NATIVE_ZIG`) |

```sh
lake build air2lean
bash tests/roadmap/alloc-budget/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig bash tests/roadmap/alloc-budget/check.sh   # also native, any supported version
```

## Partial and total

The calls through a vtable make every entry a concurrent function, whose triple (`CTriple`) is partial
correctness. The total statement is the same triple of the program with a deadline
(`Zig.ConcM.deadline`): a run that has not returned after `d` stops counts as a failure. The total
contract is `CAllocSpec` of the entries with a deadline, and both contracts are proved for every child
that meets the same one:

* `cAllocSpec` says nothing about termination and asks nothing of the child about it. `client_start`: from
  the start memory, a run that ends returns the client's sum or `1000`, or stops with a stack overflow.
* `cAllocSpec_total`: over a child that returns within `d` stops, `Budget` does too. The translated
  `FixedBufferAllocator` returns without a stop (`fba_spec_total`; `fba_spec` follows from it).
  `client_start_total`: from the start memory with a stack budget that covers what the program pushes
  (`need`), the run returns the sum or `1000`, at every depth of the reading. The budget is part of the
  statement because without one no assertion says that the address space has room for a stack slot
  (STK-01).

Both are proved because the partial statements do not follow from the total ones: they also hold over a
child that need not terminate, such as the environment's.

## Every Zig version

`budget.zig` is one source file for every version, and one proof text holds over every version's
translation: `check.sh` builds and audits the library over 0.17.1's (the retained one) and again over
0.16.0's, 0.15.2's and 0.14.1's, each in a check tree, with the child's invariant generated again from
it. No proof module is changed for a version.

`Budget`'s own functions translate to the same code from every version, so a mutant that `mutants.py`
rejects is a mutant of each. The versions differ in std: the wrappers' code (0.15.2's and 0.14.1's go
through `mem.sliceAsBytes` and `mem.bytesAsSlice`), some of the `FixedBufferAllocator`'s and, before
0.16.0, one more start global, the empty constant that `mem.sliceAsBytes` returns for an empty slice.
`fsym` walks each version's code, and `Start.lean` names the globals that the program uses (`gs`) and
frames the others.
