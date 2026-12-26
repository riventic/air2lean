# A program's own slot pool against the allocator contract (M01)

`slots.zig` defines its own `std.mem.Allocator` with no allocator below it: `Pool` hands out the slots
of a slice that the program owns, one per grant (16 bytes, alignment 8). Everything is translated from
the AIR (`--allocator-model translated`), with the allocator interface open
(`tests/roadmap/interfaces/registry-alloc.json`, EXT-05).

**Free list, not a bitmap.** A slot that comes back holds the link to the next free one in its own
bytes. So the proof covers what a bitmap avoids: the allocator writes its own data over bytes that a
client returns, also when the grant was shorter than the link, and gives them out again as undefined
bytes. The slots that were never handed out are a count (`cut`), so making a pool takes one step and
no loop.

| File | Content |
|---|---|
| `air/{0.14.1,0.15.2,0.16.0,0.17.1}/slots-linux/`, `exports.json`, `exports.lock.json` | the AIR of `slots.zig` from each Zig version, x86_64-linux, and its pin (`scripts/fixture-exports.py`); the client is `../alloc-budget/budget.zig` |
| `AllocSlots/Gen.lean` | the retained translation (Zig 0.17.1's); `check.sh` requires the fresh one to be byte-identical |
| `AllocSlots/Inv.lean` | the generated state (`scripts/invgen.py`): the struct's memory `Pool.mem` and the instance of the library's slot-pool family (`ZigLean/Sep/Inv/SlotPool.lean`), `Pool.invAt` and `Pool.inv` |
| `AllocSlots/Impl.lean` | the entries and the dispatch tables |
| `AllocSlots/Spec.lean` | the policy: `alloc_at`, `resize_at`, `remap_at`, `free_at` give the result and the state after each entry exactly, from every state; the total contract: `cAllocSpec_total`, `cAllocSpec_dispatch_total` (through the vtable), `fallocSpec_total`, and the partial ones from them; `cAllocSpec.creation` |
| `AllocSlots/Client.lean` | `client_spec`: alloc-budget's client over every allocator that meets the contract |
| `AllocSlots/Start.lean` | `client_start`: the program from its start memory, with no allocator assumed |
| `AllocSlots/ClientTotal.lean` | the client returns, over every allocator whose entries do (`client_total`) |
| `AllocSlots/StartTotal.lean` | `client_start_total`: the program returns from its start memory with a stack budget |
| `AllocSlots/Admission.lean` | the creation precondition holds in a real state |
| `AllocSlots/Eval.lean` | the translated program evaluates to `expected.txt` |
| `AllocSlots/Neg.lean` | wrong clients, run in the kernel: a block given back twice, a foreign block, a slot never handed out, a write after free; and the control and two refusals that change nothing |
| `mutant.sh` | six mutants of the entries that `Spec.lean` rejects |
| `native.zig`, `expected.txt` | the native run (`check.sh` with `AIR2LEAN_NATIVE_ZIG`) |

```sh
lake build air2lean
bash tests/roadmap/alloc-slots/check.sh
AIR2LEAN_NATIVE_ZIG=/path/to/zig bash tests/roadmap/alloc-slots/check.sh   # also native, any supported version
```

* The entries are total and take no stop, so the total contract holds with the deadline `0`
  ([alloc-spec.md](../../../docs/alloc-spec.md), "The total contract"). `client_start_total`: from the
  start memory with a stack budget that covers what the program pushes (`need`), the run returns the
  client's sum or `1000`. `client_start` needs no stack budget and is partial: a run that ends returns
  one of the two, or stops with a stack overflow.
* The pool does not see a block that is given back twice (`Neg.twice_run`: two later grants are one
  slot). The contract excludes it, since a grant is given back once.
* The buffer's items are an `extern union` with the link, so that they have its alignment. An `align`
  on a global is rejected by the translator, because the AIR export does not carry it.

One source file and one proof text hold for every version: `check.sh` builds and audits the library
over 0.17.1's translation and again over 0.16.0's, 0.15.2's and 0.14.1's, each in a check tree.
