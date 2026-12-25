# Allocation failure and request-size policies (M03)

`Zig.AllocPolicy` is a model environment parameter in `Mem.allocPolicy`. A nonzero request
fails when any of these selects it:

- `Mem.failAt`, the additive legacy failure index;
- `maxBytes`, a per-request cap;
- `failures`, a finite list of zero-based attempt indices;
- `fails`, an arbitrary failure oracle over (attempt index, request bytes);
- `budget`, an optional bound on the live allocated bytes including the request
  (`Mem.liveAllocBytes`: heap blocks and OS mappings, summed only when a budget is set).

All failures leave the caller's existing heap intact. Each attempted nonzero request
increments `Mem.allocs`, including failed ones. Zero-byte requests do not allocate or consume
a policy decision. Duplicate indices have no extra effect.

The default policy has no failures and no fixed cap (`maxBytes = unboundedAllocBytes = 2^64`,
so every `usize` request passes the size check). The model therefore never rejects a valid
large request only because of a model constant. Lean represents every allocated byte, so a Lean runtime run of a very large request under
the default policy can exhaust host memory. Runners that accept untrusted sizes select an
explicit cap or budget. The differential harness keeps its legacy
1 MiB cap as an explicit choice of its allocator, `TestAllocator.max_alloc_bytes`: the model's
own policy has none there. To select a 2 MiB cap, failures at attempts 0
and 2, every odd attempt above 64 bytes and a 16 MiB live-heap budget:

```lean
let initial : Zig.Mem := { allocPolicy :=
  { maxBytes := 2097152, failures := [0, 2], fails := fun i n => i % 2 == 1 && 64 < n,
    budget := some 16777216 } }
```

The finite list is a special case of the oracle. `AllocPolicy.asOracle` moves the cap and
the list into `fails`. `allocDenied_asOracle` and `rawAlloc_asOracle`
(`ZigLean/Mem/AllocLemmas.lean`) prove that every `usize` request gets the same decision,
outcome and memory apart from the policy field. `rawAlloc_eq` characterizes every `rawAlloc`
run: it either fails after only counting the attempt, or allocates a new heap block. Policies
do not qualify native malloc, a custom allocator's policy, successful resize or address reuse.
Those remain separate M02/M05 work. Allocator identities, arenas and fixed buffers (M01) are
translated from their Zig code ([alloc-arena.md](alloc-arena.md#allocator-identity-and-arenas-m01)).

**Translated allocators.** With `--allocator-model translated` the same policy decides the OS
primitives: `mmap` and a growing `mremap` fail exactly when `rawAlloc` would
(`mapDenied_iff`), so the oracle embedding holds for them too (`mapDenied_asOracle`,
`ZigLean/Os/MmapRun.lean`). The budget counts the live mappings (`Block.heldBytes`: a mapping's
bytes from its first live offset, as the calls requested them; the page allocator requests whole
pages), so it bounds the live mapped total. Not counted: the part of a mapping lent to a running
thread as its stack (`Zig.Os.Linux.giveStack` moves the first live offset past it until the thread
ends), as stack frames are not counted either; before M03's OS-level
cases it counted heap blocks only, and under translated allocators, where every allocation is a
mapping, it bounded each request alone (three held two-page mappings under a five-page budget
were all allowed). A growing `mremap` is decided at its new length on top of the live bytes,
the old mapping's included: a conservative choice, which denies more than the net growth would.
`tests/roadmap/alloc-translated/AllocTranslated/Eval.lean` runs the translated
`std.heap.page_allocator` under finite failure lists, index and size oracles, a cap and the
oracle form of a list policy, with several failures in one run; every failure takes the
allocator's `OutOfMemory` path. In the proofs a failure is the `null` that `FAllocSpec.alloc`
always allows: every client contract over `FAllocSpec` (the generated wrappers' `alloc_spec`,
`create_spec`; the generic list client `Lists.Alloc.push_spec`) covers both outcomes for every
allocator and every failure choice ([alloc-spec.md](alloc-spec.md)). They replace the `std`
heap's `releaseAttempt_run`/`releaseAttempts_run`, retired with the legacy logic (L5c,
[alloc-spec.md](alloc-spec.md#retired-claims)).

`Lists.Append.appendEach` (`Proofs/Lists/Policy.lean`) calls the translated
`ArrayListUnmanaged(u32).append` once per value and continues after `OutOfMemory`.
`appendEach_spec` holds for every allocator that meets the allocator contract `CAllocSpec`,
so for every failure decision of the allocator, with no success premise; its one size premise
is the contract's room (`fits`) for each capacity the list can grow to, as `append_spec` asks.
A concrete allocator enters only through its proved contract. The client returns
one result per value, never a panic or `.illegal`. Each result is `ok` or `OutOfMemory`. The
final list `alist` is the original items followed by exactly the successfully appended
values, and the fee of its buffer comes back. A failure leaves the list unchanged
(`append_spec`), and any number of failures can occur in one run. It is a `CTriple`, as the
allocator contract is ([alloc-spec.md](alloc-spec.md#retired-claims) records the `std` heap
form it replaces).

### Native differential

`TestAllocator` (`tests/diff/lists/test_allocator.zig`) is the allocator of the lists
differential. It is Zig code over `std.heap.page_allocator`, and both sides run it: the native
harness compiles it, and the model's side links its translation (`tests/diff/lists/environment.zig`,
`tests/diff/ListsEnvironment.lean`, Zig 0.17.1) as the environment of the open lists translation
(`Proofs/Lists/Gen.lean`, `--allocator-model translated`). Its decisions follow the explicit
policy below, and it reports an actual allocation failure of the harness separately. No
hand-written allocator takes part: in the model its memory comes from `Zig.Os.mmap` through the
translated `PageAllocator`, under the model's default policy, which denies nothing.

`tests/diff/TestAllocator.lean` makes that translation an environment for any open translation:
the lists differential and the native observations of the sentinel programs
(`tests/roadmap/{byte-sentinel,sentinel-realloc}`) share it. A program adds one instance of its
class `Ext` of vtable calls: each entry calls the translated trampoline (`alloc`, `remap`, `free`),
whose dispatch finds the function of the vtable's pointer. The two programs are translated apart,
so each numbers its globals from block 0. That is right only while no byte of a global of the
program is read: the start memory (`TestAllocator.mem0`) takes the program's globals and a proof
that each of them is empty, and elaboration fails without it.

Existing lists inputs retain the null/index protocol. The first allocator argument can also
be a policy object:

```json
{"fail_at": null, "failures": [0, 2], "max_bytes": 2097152, "budget": 96,
 "oracle": [{"attempt_min": 2, "attempt_max": 2}, {"attempt_mod": 3, "attempt_rem": 1, "bytes_min": 64}]}
```

`oracle` and `budget` have the meaning of `AllocPolicy.fails` and `AllocPolicy.budget`. An oracle is a list of
rules, and attempt `i` of `n` bytes fails when one rule matches `(i, n)`. A rule matches when
all its bounds hold: `attempt_min ≤ i ≤ attempt_max`, `i % attempt_mod = attempt_rem`, and
`bytes_min ≤ n ≤ bytes_max`; a missing bound does not restrict, so `{}` matches every request.
A rule with `attempt_min = attempt_max` and `bytes_min = bytes_max` is one entry of a decision
table, so the rules express every oracle on the finitely many requests of a terminating run.
The budget fails a request when the bytes of the live allocations plus the request exceed it
(`TestAllocator.overBudget` over its live list). `TestAllocator.fromJson` reads the object
natively; `withAllocator` (`tests/diff/Diff.lean`) reads the same object and calls the translated
`init` with its fields.

Missing fields default to the legacy policy; `"max_bytes": null` selects no request cap
(`TestAllocator.request_cap = maxInt(usize)`, so every `usize` request passes the size check). Malformed/negative policy values, an
`attempt_mod` of 0 and a field that is not part of the policy are rejected on both sides.
The shared JSON transport uses nonnegative signed-64-bit integers on native 64-bit fixtures.
The complete input object is part of the
correspondence evidence. The cap is a per-request semantic policy, not an assurance that
the host can satisfy a request. A zero-length allocation makes no request, so it takes no decision.

**Translated clients under generated policies.** The lists differential (`scripts/diff.sh`,
`AIR2LEAN_EXAMPLES=lists`) runs each allocating function (`sumRange`, `dupe`, `dupeZLen`,
`evens`, `listSum`) natively and in the model under the same policy object. After each
function's 300 legacy lines, `tests/diff/gen_inputs.zig` writes 40 lines with a generated
policy: up to three oracle rules, a budget on half of the lines, and on some a failure list
and a request cap (`writePolicy`). They come from a generator stream of their own, so the
other inputs stay the same, and `scripts/fresh-inputs.sh` regenerates them with every seed.
`evens` (an `ArrayListUnmanaged` that grows: the old and the new buffer are live together)
and `listSum` (every node live) make the budget and the attempt rules decide later requests
too. Each case compares the result, the buffers and the live-allocation count, as every lists
case does; there are no exclusion pins for these lines. The functions return at their first
`OutOfMemory`, so runs with several failures are the OS-level policy cases' (below).
The same five functions run over the OS-level decision in
`tests/roadmap/allocation-policy`
([README](../tests/roadmap/allocation-policy/README.md#the-lists-clients-under-generated-policies)):
`lp.zig` calls them with the translated `std.heap.page_allocator`, `gen_cases.py` writes 200
generated policies in the same rule language for both sides, the model decides each `mmap` by
`Mem.mapDenied`, and natively the seccomp supervisor makes the kernel deny the same calls; the
lines (result, attempts, live bytes) are equal.

**Large requests under the default policy.** After its policy lines, `sumRange` gets six lines
under `{"max_bytes": null}` (`large_lines`, a generator stream of their own): a buffer of
1 MiB + 4 bytes (`n = 2^18 + 1`, one item past the harness cap), four of up to 4 MiB, each
written and read item by item, and `n = 2^62`, whose byte count `4 * n` overflows, so
`Allocator.alloc` returns `OutOfMemory` before any request. Natively and in the model the large
buffers are allocated and the sums agree: a valid large input does not fail because of a
model constant. The lines are only requests the host can hold, because the model represents
every allocated byte. They are practical because a store costs its own bytes, not its
block's ([kernel-eval-bytes.md](kernel-eval-bytes.md#compiled-execution-stores-in-place-m03));
before, a loop of stores into one block was quadratic in its size. Run of 2026-11-25 on native
x86_64-linux (ReleaseSafe), Zig 0.16.0, 0.17.1 and 0.15.2 each: 1,710 lists cases, 1,709 exact
matches (the six large lines among them), 0 mismatches, the pinned `allocatorWord` exclusion;
each whole run, the build of the Lean side included, took under two minutes.

**Large requests through the page allocator alone.** `tests/roadmap/alloc-translated`
([README](../tests/roadmap/alloc-translated/README.md#requests-above-1-mib-against-the-native-run-m03))
sends requests of 1 MiB + 1 byte and 4 MiB through the translated `PageAllocator`
(`page_sum`, down to `Zig.Os.mmap`; the failure decision there is `Mem.mapDenied`, the same policy)
under the default policy and compares the results with the native run, for the Zig 0.17.1 and
0.16.0 translations on x86_64-linux and aarch64-macos. The model's side is a compiled executable:
Lean's interpreter keeps a frame per iteration of a loop in the concurrent monad and does not run
loops of that length. Under the harness policy (the old cap) the same run is denied, which the
check requires. The designated mutant of this clause is the model itself with the old cap as the
default of `AllocPolicy.maxBytes` (`tests/roadmap/alloc-translated/mutant-cap.sh`, in a check
tree): the runner built over it prints `page_large ok 0 0`, not the native line, so the fixture's
check kills it (recorded in `assurance/mutation-kills.json`).

**OS-level policy cases, natively denied by the kernel.** `tests/roadmap/allocation-policy`
([README](../tests/roadmap/allocation-policy/README.md#the-os-level-cases)) runs the twenty policy
cases below over the translated `std.heap.page_allocator` (`policy.zig`, Zig 0.17.1 and 0.16.0,
x86_64-linux), with no allocator model: each nonzero request is one `mmap`, decided by
`Mem.mapDenied` under the case's policy. Natively the same code runs under a seccomp
user-notification supervisor that makes the kernel answer `ENOMEM` at exactly the calls the same
policy denies (`native.zig`). Model and native lines are equal (`expected-linux.txt`: outcomes,
attempt count, live mapped bytes 0 at the end), with several failures in one run. The supervisor
decides, not real memory pressure: the native run shows that the std code takes the model's path
under the kernel's `ENOMEM`, not that a kernel would deny these calls. The designated mutant
`budget-ignores-mappings` (`mutant.sh`) is the budget before this change.

**Standalone fixture.** `tests/roadmap/allocation-policy` has twenty exact cases. Ten cover the failure index, the list and the cap: legacy
success/failure, several failures, combined legacy/trace failure, duplicate indices, all
failures, cap equality/overflow, raised-cap success above 1 MiB, harness-cap rejection (case
`default-cap`, the legacy 1 MiB cap), and zero-size allocation. Ten cover the oracle and the
budget: every even attempt (three failures in one run), by size, by attempt and size, two
rules, every request, an oracle with a list and a cap; a budget with every block held (its
boundary and the held bytes are compared), a budget whose blocks are released, a budget of 0,
and a budget with an oracle. They run over the translated page allocator as the OS-level cases
above (`AllocPolicy/Os.lean` states each oracle as a Lean function, `native.zig` as a Zig
function; `static.py` requires every oracle and budget case on each side, and `check.sh` all
twenty lines). `fixture.zig` asserts the same outcomes, the attempt count and the absence of
live blocks of the lists differential's `TestAllocator`, with the oracles in its rule language.
The former checks of the `std` allocator model's `rawAlloc` are retired. The cases run without an
allocator model. The embedding of a list policy in an oracle is a theorem for every run
(`mapDenied_asOracle`), the uncapped request above 1 MiB is a line of the differential and of
`alloc-translated`, and several failures in one `append` loop are `appendEach_spec`, for every
allocator.

Qualification commands (the coordinator runs compiler commands sequentially under its
sampled memory/time guard):

```sh
python3 tests/roadmap/allocation-policy/static.py
bash tests/roadmap/allocation-policy/check.sh
python3 tests/roadmap/allocation-policy/mutations.py
AIR2LEAN_EXAMPLES=lists scripts/diff.sh
```

For a Zig version other than the one whose translation `Proofs/Lists/Gen.lean` holds, the
lists differential runs in a check tree (`scripts/check-tree.py create DEST --host-goldens
VERSION`, then `scripts/diff.sh` there), as `scripts/check.sh` does.

Run of 2026-11-24 on native x86_64-linux (ReleaseSafe, baseline CPU), Zig 0.17.1, 0.16.0 and
0.15.2 each: the lists differential compared 1,704 cases, of them 200 under generated
oracle/budget policies, with 1,703 exact matches, 0 mismatches and the one pinned
`allocatorWord` exclusion; the fixture gave 20 exact policy comparisons; all seven mutants
were detected. This is a local run, not a qualification record.

Run of 2026-12-25 on aarch64-macos, the first with the translated `TestAllocator` on the model
side (ReleaseSafe, baseline CPU), Zig 0.17.1, 0.16.0 and 0.15.2 each: 1,710 cases, 1,710 exact
matches, 0 mismatches and no exclusion (`allocatorWord` is compared too). On Zig 0.16.0, all seven
mutants were detected, and mutations (h) and (s) gave 414 and 218 mismatches. This is a local
run as well.

The seven semantic mutants ignore the failure trace, ignore the cap, omit live-allocation
removal, ignore the failure oracle, ignore the budget, count only the request against the
budget, or drop a rule's upper bound on the request, all in `TestAllocator`. Each must compile, then fail an explicit fixture outcome/ownership assertion.
Compiler errors, unexpected panics, missing tools and killed processes do not count as
mutation detection. Temporary copies preserve the original source. Mutation (h) of
`scripts/mutate.sh` drops only `fail_at`, in the translated allocator (`init` of
`tests/diff/ListsEnvironment.lean`), and the lists differential rejects it; mutation (s) drops the
sentinel's byte from the slice that `free` gets (`mem.absorbSentinel` of `Proofs/Lists/Gen.lean`).

[The qualification record](allocation-policy-report.json) preserves the earlier historical
results and appends the coordinator's complete post-cleanup recheck at revision
`6cf2011b33ee242be653b9fb2137661328307bd0`. The full committed proof package passed
(104 jobs); selected native policy fixtures passed ten exact comparisons under both
Zig 0.16.0 and 0.15.2 on aarch64-macos with baseline CPU/ReleaseSafe; all three semantic
mutants were detected. The lists-client gate passed 1,503 exact comparisons with zero
fail matches, unspecified outcomes, caps or mismatches, and its libm self-check matched
320/320 samples. The appended record binds each command, code hash and distinct log path
to that checked revision, including separate native-version logs even where their contents
have the same hash. The default-cap cleanup and guard-order optimization have now been
rechecked. After the fixture-only cleanup, revision `989983de97216a7d09632a3bcc91088f716714c5`
also passed ten exact native policy comparisons under each version. The coordinator
completed eight independent review angles and candidate verification per disjoint scope,
fixed the confirmed cleanups, and found no remaining findings in the final cleanup delta.
These selected model-policy checks do not establish general allocator or cross-target
correspondence; what M03 claims beyond them is in its register entry (`scripts/register.py show M03`).

The gate builds the fixtures' imports first (`scripts/lean-deps.py --build`); the fixtures
import the memory model only, not the legacy separation logic. CI runs the
policy gate and semantic mutants in the 0.16.0/0.15.2 full jobs, on the native 64-bit
reference host. `AIR2LEAN_ALLOCATION_REPORT_DIR` retains raw Lean/native JSON comparisons;
CI sets it under `RUNNER_TEMP` and retains run logs there, outside the cached `.lake`
directories. It does not introduce an artifact upload or publish a qualified claim from
an incomplete gate.

## Sentinel bytes and raw allocator preconditions (M04)

Sentinel bytes count in every request. `allocSentinel(u8, n, s)` asks for `n + 1` bytes;
a sentinel reallocation (the client's `len + 1`-byte absorbed-buffer pattern over the
recognized 0.16.0 byte `realloc`, `tests/roadmap/sentinel-realloc/source.zig`) asks for `n + 1`
bytes and stores the sentinel at `n`; `freeSentinel` releases all `len + 1` bytes. The cap
therefore applies to the request including the sentinel, and every attempt consumes one policy
decision. `tests/roadmap/sentinel-realloc/Check.lean` runs these rules of the `std` model (a growth,
a failing allocation, a payload-only `realloc`); the native observations of `sentinel-realloc` and
`byte-sentinel` run over the translated `TestAllocator`. The sentinel invariant itself is proved
over the translated `std.mem.Allocator` wrappers for every allocator that meets `CAllocSpec`, not
over this model:
`Interfaces.SentinelSpec` (`tests/roadmap/interfaces`; [alloc-spec.md](alloc-spec.md#retired-claims)).

The model has no raw interface: its hand-written `vtableAlloc`, `vtableResize`, `vtableRemap`
and `vtableFree` (premise ALC-06) are deleted. The raw calls are `inline` vtable dispatch, which
only `--allocator-model translated` translates: they are calls through the vtable whose contract
is `FAllocSpec` (`Interfaces.RawSpec`; without a precondition the statement is false for some
allocator that meets the contract, `Interfaces/RawNeg.lean`).
