# The futex slots of `Io.Threaded`

`iothreaded.zig` reaches std's own implementations of `futexWaitUncancelable`, `futexWait` and
`futexWake`, the functions that `Io.Threaded`'s vtable holds. They translate under
`--io-model translated` for 0.16.0 and 0.17.1 on x86_64-linux and aarch64-macos, down to the OS
futex (OSF-01, OSF-02). The exports stop at `Io.Threaded.random` and `randomSecure`, which other
slots reach and no futex path does.

The contract of these slots is `IoFutexImpl`
([interfaces.md](../../../docs/interfaces.md#stdio)). What the translated functions prove of it:

| rule | Linux | macOS |
|---|---|---|
| `waitLock_wp` | `Linux.waitLock_wp` | `Macos.waitLock_wp` |
| `wakeLock_wp` | `Linux.wakeLock_wp` | `Macos.wakeLock_wp`, if the caller's part pays the loop's ticks |
| `waitWord_wp` | open: the code holds a `timespec` block during the wait | `Macos.waitWord_wp` |
| `wakeWord_wp` | open: std clamps the count to `maxInt(i32)`, below the bound of the rule (`Linux.wake_clamps`) | needs the ticks |
| `waitSched_wp` | open | open |
| `waitCancelableSched_wp` | refuted (`Cancel.no_impl`) | refuted (`Cancel.no_impl`) |

`Cancel.no_impl`: no `IoFutexImpl` has the translated `futexWait` as its cancelable wait. The
function reads the `threadlocal` `Thread.current`, which the contract does not require to be
defined.

The walks are the library's (`ZigLean/Sep/Std/ThreadFutexLock.lean`), which `Thread.Mutex` of the
older versions uses too. The files here show that the translation is that code, with one text for
both versions.

`check.sh` translates the committed exports, elaborates them and audits the proofs over each
(`scripts/theorem_universe.py gate`: standard axioms only, kernel replay). The translations are not retained.
