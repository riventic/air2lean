# The futex slots of `Io.Threaded`

`iothreaded.zig` reaches std's own implementations of `futexWaitUncancelable`, `futexWait` and
`futexWake`, the functions that `Io.Threaded`'s vtable holds. They translate under
`--io-model translated` for 0.16.0 and 0.17.1 on x86_64-linux and aarch64-macos, down to the OS
futex (OSF-01, OSF-02). The exports stop at `Io.Threaded.random` and `randomSecure`, which other
slots reach and no futex path does.

The contract of these slots is `IoFutexImpl`
([interfaces.md](../../../docs/interfaces.md#stdio)). They are not an instance yet. What the
translated functions prove of its rules, and which facts each proof needs beyond the rule:

| rule | Linux | macOS |
|---|---|---|
| `waitLock_wp` | `Linux.waitLock_wp` | `Macos.waitLock_wp` |
| `wakeLock_wp` | `Linux.wakeLock_wp` | `Macos.wakeLock_wp`: the caller's part pays the loop's ticks |
| `waitWord_wp` | `Linux.waitWord_wp`: the client's facts at every part of the thread | `Macos.waitWord_wp`: as the contract states it |
| `wakeWord_wp` | `Linux.wakeWord_wp`: `1 ≤ c`, and the count is clamped to `maxInt(i32)` | `Macos.wakeWord_wp`: also the ticks, and a thread at `gone` exists and is not joined |
| `waitSched_wp` | refuted for the `Admin`s below (`Sched.no_impl`, `Linux.no_impl`) | refuted for the `Admin`s below (`Sched.no_impl`); `Macos.waitSched_wp`: with the client's facts of the kernel's compare (`FutexCompare`) |
| `waitCancelableSched_wp` | refuted (`Cancel.no_impl`) | refuted (`Cancel.no_impl`) |

The refutations:

* `Cancel.no_impl`: the cancelable wait reads the `threadlocal` `Thread.current`, which the
  contract does not require to be defined.
* `Sched.no_impl`: the kernel's compare is an atomic load. Where another thread concurrently
  accessed a larger atomic location over the word, it is a racing mixed-size access
  (`.unspecified`), and the contract asks the client only for the word's bytes. The theorem
  excludes every `Admin` that keeps those bytes.
* `Linux.no_impl`: the Linux wait frees its `timespec` block after the sleep. The contract gives a
  client without a lock no way to tell that block from its own. The theorem excludes every `Admin`
  that keeps the word's bytes and a memory without dead blocks.
* `Sched.slot_ne`: a slot function first checks its `userdata`, so it is not equal to the wait in
  every memory, as `IoFutexImpl.Slots` asks.

`Cancel.deaf` is an instance of the contract whose cancelable wait ignores every cancelation
request: the contract does not promise that a request is delivered.

The walks are the library's (`ZigLean/Sep/Std/ThreadFutexLock.lean`, `ThreadFutexSched.lean`), which `Thread.Mutex` of the
older versions uses too. The files here show that the translation is that code, with one text for
both versions.

`check.sh` translates the committed exports, elaborates them and audits the proofs over each
(`scripts/theorem_universe.py gate`: standard axioms only, kernel replay). The translations are not retained.
