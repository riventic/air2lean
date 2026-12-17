# Allocation failure policies (M03)

Two comparisons ([docs/allocation-policy.md](../../../docs/allocation-policy.md)):

1. **The `std` allocator model** (`Check.lean`, `fixture.zig`, `Oracle.lean`, `mutations.py`):
   `rawAlloc` of the hand-written `std` heap against the differential harness's `TestAllocator`.
   It is the evidence that the lists differential's harness allocator decides as the `std` model
   does, and goes when that differential moves to translated code (allocator plan step 5,
   [allocator-model.md](../../../docs/allocator-model.md#removing-the-hand-written-allocator-models-plan)).
2. **The OS-level decision over translated code** (`policy.zig`, `AllocPolicy/`, `native.zig`,
   `expected-linux.txt`, `mutant.sh`): no allocator model.

## The OS-level cases

`policy.zig`'s `policy_run` makes up to six requests of `std.heap.page_allocator`, each success
written and freed at once or held to the end. Its translation (`AllocPolicy/PolicyLinux.lean`:
Zig 0.17.1, x86_64-linux, `--allocator-model translated`; the AIR is `exports.json`'s export) runs
the real `PageAllocator` down to `Zig.Os.mmap`/`munmap` (premise OSM-01). Each nonzero request is
one `mmap` of its page-rounded length, and its failure decision is `Mem.mapDenied` under the case's
policy: the legacy index `failAt`, a failure list, a request cap, an oracle over (attempt, bytes)
and a budget on the live mapped bytes (`Mem.liveAllocBytes`). `AllocPolicy/Os.lean` prints one
line per case (outcomes, attempts, live bytes at the end); the twenty cases are those of the
`std`-model comparison, with sizes in pages: several failures in one run, the cap at its boundary,
a cap above and at the old 1 MiB, a zero-byte request, six oracles, four budgets.

**Native side.** `native.zig` runs the same `policy_run`, compiled by a stock Zig, with the same
policies written as Zig functions. A supervisor thread receives the main thread's `mmap`,
`munmap` and `mremap` calls through seccomp user notification (`SECCOMP_RET_USER_NOTIF`, no
privileges needed) and either answers `ENOMEM` or lets the kernel perform the call, deciding as
`Mem.mapDenied` does. The lines are recorded in `expected-linux.txt` (x86_64-linux, Linux 7.0,
Zig 0.17.1, `ReleaseSafe`); stock Zig 0.16.0 on x86_64-linux and Zig 0.17.1 on aarch64-linux (a
Docker `linux/arm64` container, Linux 7.0) print the same lines (2026-12-17). The model side is
the x86_64-linux translation only.

What the native run shows: the kernel returned `ENOMEM` to the unchanged std code at exactly the
calls the policy denies, several times in one run, that code took the `OutOfMemory` path the
model gives it (the outcome bits), every call the policy allows was made (the attempt count), and
every block was unmapped at the end (live 0). What it does not show: that a kernel under real
memory pressure denies these calls. The decision is our supervisor's, as in the model it is the
policy's; OSM-01 only assumes the kernel may deny any mapping, with `ENOMEM` and no other effect.
The supervisor is test machinery, not part of any claim: no theorem rests on it, and its
bookkeeping (live bytes from the call lengths, which the page allocator passes page-aligned)
only has to agree with the model on these runs, which the comparison checks.

**Checks** (`check.sh`): `AllocPolicy.Os` elaborates (its `#guard`s), its lines equal
`expected-linux.txt`, and with `AIR2LEAN_NATIVE_ZIG` on Linux the native run does too. The
designated mutant `budget-ignores-mappings` (`mutant.sh`: the budget counts heap blocks only, as
before) fails `budget-held` (`11111`, not `11010`).
