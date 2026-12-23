# Draft upstream bug: a canceled `Io.Condition.wait` loses a wake-up (Zig 0.16.0)

Status: draft, not filed. Fixed upstream in 0.17.0 (`Io.Condition.deregister`), so it needs a
report only if 0.16 gets another patch release. Target: ziglang/zig (`lib/std/Io.zig`,
`Condition.waitInner`).

`waitInner` handles a futex wait that returned `error.Canceled` in two steps: it loads the state
and takes a pending signal if there is one, else it removes its registration.

```zig
result catch |err| {
    const prev_state = cond.state.fetchSub(.{ .waiters = 1, .signals = 0 }, .monotonic);
    assert(prev_state.waiters > 0); // underflow caused by illegal state
    return err;
};
```

## Lost wake-up

A signal between the load and the `fetchSub` stays in the state with no waiter:

| Step | `(waiters, signals)` |
|---|---|
| A waits, is canceled, loads the state | `(1, 0)` |
| S signals | `(1, 1)` |
| A does the `fetchSub` and returns `error.Canceled` | `(0, 1)` |
| B waits | `(1, 1)` |
| S signals: `waiters > signals` is false, so it does nothing | `(1, 1)` |

B sleeps although a signal came after its registration. While B is the only waiter, every later
signal or broadcast does nothing too; only a spurious wake-up ends its sleep. `Io.Semaphore.wait` waits on such a shared condition, so
a canceled waiter can leave a later one asleep with a permit available.

## Lost cancelation

If the load finds a signal, the waiter takes it and returns without an error. The futex wait has
already consumed the cancelation request, so the caller never sees it. A caller that waits in a
loop waits again, and `Future.cancel` or `Group.cancel` waits for it for good.

## Reproducer

One waiter is canceled while a thread signals; a signal left with no waiter then blocks the next one.

```zig
const std = @import("std");
const Io = std.Io;

const Shared = struct {
    io: Io,
    m: Io.Mutex = .init,
    c: Io.Condition = .init,
    ready: bool = false,
    go: std.atomic.Value(u32) = .init(0),
};

fn waitOnce(s: *Shared) void {
    s.m.lockUncancelable(s.io);
    s.c.wait(s.io, &s.m) catch {};
    s.m.unlock(s.io);
}

fn nudge(s: *Shared, spin: u32) void {
    while (s.go.load(.acquire) == 0) std.atomic.spinLoopHint();
    for (0..spin) |_| std.atomic.spinLoopHint();
    s.c.signal(s.io);
}

fn waitReady(s: *Shared) void {
    s.m.lockUncancelable(s.io);
    while (!s.ready) s.c.waitUncancelable(s.io, &s.m);
    s.m.unlock(s.io);
}

pub fn main() !void {
    var threaded: Io.Threaded = .init(std.heap.smp_allocator, .{});
    defer threaded.deinit();
    const io = threaded.io();
    for (0..200_000) |k| {
        var s: Shared = .{ .io = io };
        var g: Io.Group = .init;
        try g.concurrent(io, waitOnce, .{&s});
        const n = try std.Thread.spawn(.{}, nudge, .{ &s, @as(u32, @intCast(k % 512)) });
        s.go.store(1, .release);
        g.cancel(io);
        n.join();
        const state = s.c.state.load(.monotonic);
        if (state.waiters != 0 or state.signals == 0) continue;
        std.debug.print("round {d}: waiters 0, signals {d}\n", .{ k, state.signals });
        const w = try std.Thread.spawn(.{}, waitReady, .{&s});
        while (s.c.state.load(.monotonic).waiters == 0) std.atomic.spinLoopHint();
        s.m.lockUncancelable(io);
        s.ready = true;
        s.m.unlock(io);
        s.c.signal(io);
        std.debug.print("ready set and signaled; joining the waiter\n", .{});
        w.join();
        std.debug.print("joined\n", .{});
    }
    std.debug.print("done\n", .{});
}
```

Observed on aarch64-macos (`zig build-exe -OReleaseSafe -lc`): stock 0.16.0 prints `round 322:
waiters 0, signals 1` and `ready set and signaled; joining the waiter`, and then hangs (stopped
after 90 s). Stock 0.17.1 finishes 200,000 rounds with no signal left behind.

Expected: the waiter that leaves keeps `signals <= waiters` in one atomic step and passes on a
signal that it does not take, as 0.17's `deregister` does.

## In air2lean

`tests/roadmap/cond-cancel` has both runs over the translated 0.16.0 std code, computed by the
kernel (`CondCancel.Runs.cancelThenWait_lost`, `cancelWhileSignaled_lost`). `CondImpl` has no
contract for the cancelable wait (register C14), so a client of it has no proof. The
uncancelable wait is not affected as long as no thread waits cancelably on the same condition.
