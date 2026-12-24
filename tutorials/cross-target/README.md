# Tutorial: cross-target verification

Check that one proof about `Thread.Mutex.lock` holds for the translation of both targets, and see
what does not transfer.

## What a proof is about

Every generated module states the target it models. A schema-12 translation starts with a
`-- air2lean-profile:` line that records the target triple, CPU and features, build mode, Zig
version, backend and error-set width of the analyzed AIR ([profiles](../../docs/profiles.md)).
For example the first line of [`Proofs/Sync/Gen.lean`](../../Proofs/Sync/Gen.lean) records
`x86_64-linux-musl`, Zig 0.16.0, ReleaseSafe. A theorem over that module carries premise
[PRF-02](../../docs/premises.md#prf-02): it is about exactly that profile. A module without the
line, such as the committed `Threadsync/Gen.lean` used below, uses the legacy reference model,
[PRF-01](../../docs/premises.md#prf-01) (64-bit, little-endian). See which premise a theorem has with
`python3 scripts/premises.py explain <theorem>`.

## The two targets

In Zig 0.15.2 `Thread.Mutex` is `FutexImpl` on Linux and `os_unfair_lock` on macOS, so the
translated `Thread_Mutex_lock` is a different function. The Linux translation is the committed
[`Proofs/Threadsync/Gen.lean`](../../Proofs/Threadsync/Gen.lean); the macOS translation is the
golden case [`Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean`](../../Proofs/Threadsync/Gen/V0_15_2/H_64617277696e/Gen.lean)
(namespace `Threadsync.Gen.V0_15_2.H_64617277696e`, `aarch64-macos` in its profile line). Both
are in the same build, side by side.

Each meets the mutex contract `MutexImpl`
([`ZigLean/Sep/Sync/Mutex.lean`](../../ZigLean/Sep/Sync/Mutex.lean)): rules `lock_wp` and
`unlock_wp`, for every protocol that has the lock (`FLock.Fits`). The contract is proved once per
code shape in [`ZigLean/Sep/Std/ThreadMutex.lean`](../../ZigLean/Sep/Std/ThreadMutex.lean)
(`ThreadMutexCode` for Linux `FutexImpl`, `DarwinMutexCode` for macOS `os_unfair_lock`), and each
translation gives its code as an instance: `Threadsync.threadMutex`
([`Proofs/Threadsync/ThreadMutex.lean`](../../Proofs/Threadsync/ThreadMutex.lean)) and
`Threadsync.CaseContracts.V0_15_2.H_64617277696e.mutex`
([`Proofs/Threadsync/MutexCases.lean`](../../Proofs/Threadsync/MutexCases.lean)). The contract's
only target-specific input is its contended value `M.c`, the value of the mutex word while a
thread can wait: 3 on Linux (`FutexImpl`, `Threadsync.mutexC`), 1 on macOS (there the state
of a lock in use, whose bytes are opaque: OSL-01 promises no value). A client proof that
is stated for every `M : MutexImpl Tgt` with the hypothesis `L.c = M.c` and uses only the contract
therefore holds for both targets; each target is one instance of it.

Other qualified evidence per target (not part of this checked proof):

- **Model ABI scopes:** `x86_64-linux-<abi>` and `aarch64-macos-<abi>`, 64-bit little-endian
  only; narrower or big-endian targets are rejected by the translator.
- **Native ABI observations:** `scripts/abi-probe.py` records bounded layout and integer
  observations for x86_64-linux-gnu and aarch64-linux-gnu on the matching CPU
  ([bounded Linux native ABI observations](../../docs/profiles.md#bounded-linux-native-abi-observations)).
  These are evidence for listed layouts, not a proof of correspondence.
- **CI:** three Zig versions on Linux and selected macOS paths
  ([support matrix](../../docs/support-matrix.md)).

## Steps

```sh
lake build Proofs.Threadsync.ThreadMutex Proofs.Threadsync.MutexCases
lake env lean tutorials/cross-target/Main.lean
```

[`Main.lean`](Main.lean) proves `lock_keeps_current`: after `lock` of any mutex implementation
`M` by thread `t` the running thread is still `t`. It weakens the postcondition of `M.lock_wp` and
never names a contended value, so it is one proof for every target. `lock_keeps_current_linux`
and `lock_keeps_current_macos` are its two instances, stated over each translation's own
`Thread_Mutex_lock`. Besides the lock's hypotheses it takes `hok : ok g` (`ok` marks the threads
that may run the lock's code, `FLock.Fits`), `hpl` (the thread's part holds the plain mode: the
contract's caller resource for a blocking lock, no stack token and an unmetered fragment that pays
a retry loop's ticks; the macOS lock does not need it)
and the contract's `Io` argument `io`, which `Thread.Mutex.lock` ignores.

For a new target: export AIR with the patched Zig (`-target ...`), translate it
([getting started](../../docs/getting-started.md)), check that the profile line names the target,
add it as a golden case of the example (`scripts/gen-integrity.py write`), give its code as an
instance of the matching code structure and check that every theorem you rely on lists the
expected profile premise.

## Exercise

Prove the same for `unlock` by the holder, for every implementation, and instantiate it for both
targets:

```lean
theorem unlock_keeps_current (M : MutexImpl Tgt) {P : Proto Tgt γ} (hP : L.Fits K P U ok)
    (hc : L.c = M.c) {p : Ptr} (hp : p = L.ptr) (t : ThreadId) (g : γ) (hg : L.ph g = .holds)
    (hok : ok g) (io : Io) (G : ThreadId → γ) (m : Mem) (d : Nat) (hi : P.inv (upd G t g) m)
    (hcur : m.current = t) (hcost : P.cost = none) :
    P.WP t (M.unlock p io) (fun _ _ m' _ => m'.current = t) G m d
```

The unlock starts with an owner check (`Thread.mutexOwnerCheck`): it holds for the thread that
runs it, so the statement says that `t` is the current thread (`hcur`). The protocol counts no
turns (`hcost`, [termination](../../docs/sep-threads.md)): the lock's futex wait has no turn charge.

A solution is in [`Solution.lean`](Solution.lean).

## Negative control

[`Negative.lean`](Negative.lean) states the hypothesis with the macOS value (`L.c = 1`) against
the Linux translation, whose `mutexC` is 3. Lean must reject it with an application type
mismatch: a lock proof does not move between targets by editing the constant.
[`NegativeMacos.lean`](NegativeMacos.lean) is the mirror image for the macOS golden case (the
Linux constant 3 must fail there). `scripts/tutorials.py check` runs both.

```sh
lake env lean tutorials/cross-target/Negative.lean        # must fail
lake env lean tutorials/cross-target/NegativeMacos.lean   # must fail
```

## Assumptions and remaining obligations

[`docs/premise-index.md`](https://github.com/riventic/air2lean/blob/generated/docs/premise-index.md) derives these premises for `Main.lean`
(definitions in [`docs/premises.md`](../../docs/premises.md)):

- [PRF-01](../../docs/premises.md#prf-01): the committed `Threadsync/Gen.lean` has no profile
  header, so the Linux instance is about the legacy 64-bit little-endian reference model.
- [PRF-02](../../docs/premises.md#prf-02): the macOS golden case names its recorded profile
  (`aarch64-macos`, Zig 0.15.2, ReleaseSafe) in its header, so the macOS instance is about exactly
  that profile.
- [THR-01](../../docs/premises.md#thr-01), [THR-05](../../docs/premises.md#thr-05),
  [THR-08](../../docs/premises.md#thr-08): the interleaving scheduler, the futex model and the
  protocol rules `lock_wp` is built on.
- [OSL-01](../../docs/premises.md#osl-01): the macOS lock stops at the `os_unfair_lock_*`
  contract (a free word is 0, a word in use is opaque).
- [ORD-01](../../docs/premises.md#ord-01), [ORD-02](../../docs/premises.md#ord-02),
  [ORD-04](../../docs/premises.md#ord-04): the RC11 approximation, no load buffering and weak
  CAS failure for the atomics of the lock.
- [ORD-06](../../docs/premises.md#ord-06): the compiled lock's behaviours on each target are among the model's outcomes
  (memory-model adequacy).
- [SEM-01](../../docs/premises.md#sem-01), [SEM-02](../../docs/premises.md#sem-02),
  [SEM-03](../../docs/premises.md#sem-03): value/safety semantics, block memory, partial
  correctness.
- [SEM-07](../../docs/premises.md#sem-07): block addresses are the environment's placement
  (`docs/address-placement.md`); the result holds for every placement.
- [STD-05](../../docs/premises.md#std-05): the hand model of the std futex interface
  (transitional; `docs/std-models.md` §Retiring the hand models).
- [STK-01](../../docs/premises.md#stk-01): the lock's loops are `partial_fixpoint`s that a
  stack-overflow outcome can end; a partial-correctness result reads it as non-termination.
- [TRU-01](../../docs/premises.md#tru-01), [TRU-02](../../docs/premises.md#tru-02),
  [TRU-03](../../docs/premises.md#tru-03): Lean kernel, translation and native lowering for the
  target.

The source runtime fallback additionally reports these conservative attributions from
reachable runtime declarations and their imports: ALC-01, ALC-02, ALC-03, ALC-04, ALC-05,
ALC-08, ALC-10, DEV-01, EXT-01, EXT-04, EXT-05, EXT-06, MTH-01, MTH-02, ORD-05, ORD-07, ORD-08,
OSF-01, OSF-02, OSG-01, OSK-01, OSK-02, OSM-01, OSM-02, OST-01, OST-02, OST-03, OSY-01, PRF-04,
SEM-04, SEM-05, STD-01, STD-02, STD-03, STD-06, STD-08, STK-02, THR-02, THR-03, THR-04,
THR-07, THR-10, TRU-04 and TRU-07. PRF-04 comes from the source scan's instance rule: the program's
`ThreadMutexCode` instance names `Enc` and `Ptr`, so the scan counts every visible `Enc Ptr`
instance, among them `ZigLean/Mem/Width.lean`'s wasm32 one, which this translation never uses. The full-state mutex contract (`ZigLean/Sep/Sync/Mutex.lean`) and the thread mutex
proof (`Proofs/Threadsync/ThreadMutex.lean`, which imports `fsym`'s WP rules) import the whole
full-state library, so the import-based fallback is wider than the lock proof needs. Their definitions are in the
[premise catalog](../../docs/premises.md); declaration-level precision requires separate
review of the underlying semantic families.

Remaining obligations: the macOS instance is checked against the macOS translation in the
model, not natively in a macOS clean container. Its contract (OSL-01) gives the word of a lock
in use no program value (native macOS stores the owner's port name), so a program read of it is
`.unspecified`; the client results do not read it (finding
[2026-12-08-os-unfair-lock-word](../../docs/architecture-audit/2026-12-08-os-unfair-lock-word.md),
closed). Each proof is about one recorded profile, and nothing
transfers a proof between profiles. WASM, 32-bit and big-endian targets are not modelled.
