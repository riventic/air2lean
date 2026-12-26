# Draft upstream bug: `RwLock.tryLock` takes the write lock next to a reader (Zig 0.14.1, 0.15.2, 0.16.0)

Status: draft, not filed. Fixed upstream in 0.17 (`Io.RwLock.tryLock` uses `@cmpxchgStrong`), so it
needs a report only if an older line gets another patch release. Target: ziglang/zig
(`lib/std/Thread/RwLock.zig`, `DefaultRwLock.tryLock`; 0.16.0: `lib/std/Io/RwLock.zig`, `tryLock`).

```zig
pub fn tryLock(rwl: *DefaultRwLock) bool {
    if (rwl.mutex.tryLock()) {
        const state = @atomicLoad(usize, &rwl.state, .seq_cst);
        if (state & READER_MASK == 0) {
            _ = @atomicRmw(usize, &rwl.state, .Or, IS_WRITING, .seq_cst);
            return true;
        }
        rwl.mutex.unlock();
    }
    return false;
}
```

`lock` adds `WRITER` to the state before it takes the mutex, so a reader that comes later does not take
its fast path. `tryLock` announces nothing. A reader needs no mutex on the fast path:

| Step | readers | writing |
|---|---|---|
| A in `tryLock`: takes the mutex, loads the state | 0 | no |
| B in `lockShared`: loads the state, its compare-exchange adds a reader | 1 | no |
| A: `Or IS_WRITING`, `tryLock` returns `true` | 1 | yes |

Now the writer A and the reader B both hold the lock.

## Reproducer

```zig
const std = @import("std");

var lock: std.Thread.RwLock = .{};
var writing: std.atomic.Value(bool) = .init(false);
var stop: std.atomic.Value(bool) = .init(false);
var shared: std.atomic.Value(u32) = .init(0);

fn write() void {
    while (!stop.load(.monotonic)) {
        if (!lock.tryLock()) continue;
        writing.store(true, .seq_cst);
        for (0..64) |_| std.atomic.spinLoopHint();
        writing.store(false, .seq_cst);
        lock.unlock();
    }
}

fn read() void {
    while (!stop.load(.monotonic)) {
        lock.lockShared();
        if (writing.load(.seq_cst)) _ = shared.fetchAdd(1, .monotonic);
        lock.unlockShared();
    }
}

pub fn main() !void {
    const w = try std.Thread.spawn(.{}, write, .{});
    const r = try std.Thread.spawn(.{}, read, .{});
    std.Thread.sleep(2 * std.time.ns_per_s);
    stop.store(true, .monotonic);
    w.join();
    r.join();
    std.debug.print("reads inside a write lock: {d}\n", .{shared.load(.monotonic)});
}
```

Observed on aarch64-linux (`zig build-exe -OReleaseSafe`, no libc; a container with 4 CPUs): stock 0.15.2
prints `reads inside a write lock: 13`, stock 0.14.1 prints 15. Expected: 0. With libc
`std.Thread.RwLock` is `PthreadRwLock`, which does not have this code.

## In air2lean

The kernel computes such a run of the translated std code of 0.15.2 and 0.14.1:
`ThreadRwLock.Runs.tryLock_race` (`tests/roadmap/thread-rwlock`), a data race between the writer's store
and the reader's load. So no contract gives the caller of this `tryLock` the lock's resource:
`RwLockImpl` has no rule for it, and a client that calls it has no proof.
