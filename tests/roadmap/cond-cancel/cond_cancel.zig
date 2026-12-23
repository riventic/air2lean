//! C14: a waiter of std's cancelable `Io.Condition.wait` is canceled while another thread signals
//! (README.md). Both programs end under every schedule of a condition that keeps its wake-ups and
//! its cancelations. With 0.16.0's `Io.Condition.waitInner` each has a schedule that deadlocks.

const std = @import("std");
const Io = std.Io;

const Shared = struct {
    io: Io,
    m: Io.Mutex = .init,
    c: Io.Condition = .init,
    ready: bool = false,
};

/// Waits once, until a wake-up or a cancelation.
fn waitOnce(s: *Shared) void {
    s.m.lockUncancelable(s.io);
    s.c.wait(s.io, &s.m) catch {};
    s.m.unlock(s.io);
}

/// Waits until `ready`, or gives up when it is canceled.
fn waitOrQuit(s: *Shared) void {
    s.m.lockUncancelable(s.io);
    defer s.m.unlock(s.io);
    while (!s.ready) s.c.wait(s.io, &s.m) catch return;
}

/// Waits until `ready`.
fn waitReady(s: *Shared) void {
    s.m.lockUncancelable(s.io);
    while (!s.ready) s.c.waitUncancelable(s.io, &s.m);
    s.m.unlock(s.io);
}

/// A signal with no change of `ready`: always allowed, a waiter rechecks.
fn nudge(s: *Shared) void {
    s.c.signal(s.io);
}

/// A waiter is canceled while another thread signals. After both ended, a second thread waits
/// for `ready`, which the main thread sets under the mutex and signals.
///
/// 0.16.0 loses the wake-up: the canceled waiter reads `signals = 0`, the signal gives the state
/// `(waiters, signals) = (1, 1)`, and the waiter's `waiters -= 1` leaves `(0, 1)`. The second
/// waiter registers `(1, 1)`, so the main thread's `signal` finds `waiters > signals` false and
/// does nothing.
pub fn cancelThenWait(io: Io) !u32 {
    var s: Shared = .{ .io = io };
    var g: Io.Group = .init;
    try g.concurrent(io, waitOnce, .{&s});
    const n = std.Thread.spawn(.{}, nudge, .{&s}) catch |e| {
        g.cancel(io);
        return e;
    };
    g.cancel(io);
    n.join();
    const w = try std.Thread.spawn(.{}, waitReady, .{&s});
    s.m.lockUncancelable(io);
    s.ready = true;
    s.m.unlock(io);
    s.c.signal(io);
    w.join();
    return 1;
}

/// The same waiter, canceled and signaled, waits in a loop that only a cancelation ends.
///
/// 0.16.0 loses the cancelation: the waiter's futex wait returns `error.Canceled` (which consumes
/// the request), the waiter then finds the signal, takes it and returns without the error. It
/// waits again, with no request and no signal left.
pub fn cancelWhileSignaled(io: Io) !u32 {
    var s: Shared = .{ .io = io };
    var g: Io.Group = .init;
    try g.concurrent(io, waitOrQuit, .{&s});
    nudge(&s);
    g.cancel(io);
    return 1;
}

comptime {
    _ = &cancelThenWait;
    _ = &cancelWhileSignaled;
}
