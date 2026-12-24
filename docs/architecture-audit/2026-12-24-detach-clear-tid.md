# A detached thread's exit writes into freed memory (Zig 0.14.1 and 0.15.2, Linux without libc)

Class: upstream std bug, fixed upstream in 0.16.0. It bounds premise STD-03: the translator rejects
`Thread.detach` for this target. No supported program was affected, because `Thread.detach` was
qualified for 0.16.0 only. Found by the C07 lane while it compared `lib/std/Thread.zig` of the four
versions.

## Finding (read from source)

`LinuxThreadImpl.spawn` starts the thread with `CLONE.CHILD_CLEARTID` and the address of
`ThreadCompletion.child_tid`, which lies in the thread's own mapped block. When the thread exits,
the kernel writes 0 to that address and wakes a futex there; `join` waits for that.

A detached thread frees its block itself: `ThreadCompletion.freeAndExit` calls `munmap` and then
`exit`. In 0.14.1 and 0.15.2 the address stays registered, so the kernel writes 4 zero bytes to it
after the `munmap`. If another thread mapped memory there in between, the write lands in that
memory. 0.16.0 and 0.17.1 call `set_tid_address(null)` first, and their comment names the same
corruption. `PosixThreadImpl` (macOS, or libc linked) calls `pthread_detach` and is not affected.

The model gives a detached thread's exit no effect on memory (`Zig.detachC`, THR-10). For this
target that would hide the write.

## Native witness

`tests/roadmap/detached-threads/clear_tid.zig` detaches 20000 threads. After each detach it maps a
file filled with `0xAA` at the thread's address as soon as the address is free, and watches the word
where `child_tid` was. Nothing in the program writes there. Rounds in which the word became 0
(stock compilers, `-OReleaseSafe`, 2026-12-24, Docker on Apple silicon, Linux 7.0.14-linuxkit;
x86_64 under Rosetta):

| Zig | aarch64-linux-musl | x86_64-linux-musl |
|---|---|---|
| 0.14.1 | 134 | 980 |
| 0.15.2 | 135 | 922 |
| 0.16.0 | 0 | 0 |
| 0.17.1 | 0 | 0 |

The counts depend on timing (other runs gave 44 to 1594). The zeros for 0.16.0 and 0.17.1 are what the source predicts, not a
proof.

## Consequence

- `Air2Lean/StdModels.lean`: the `Thread.detach` review of 0.14.1 and 0.15.2 covers only targets
  that use pthreads (`StdReview.targets`, `Dialect.usesPthreads`). The checker rejects the others
  with this reason (`Check.lean`, `StdModel.targetGap?`), and an export that does not record
  `link_libc` too.
- `Thread.spawn` and `join` are not affected: a joined thread does not unmap its block.
- `tests/roadmap/detached-threads/targets.py` checks the admission and the rejection on real
  exports; `gate_mutants.py` breaks the gate.
- Nothing is filed upstream: current Zig has the fix.
