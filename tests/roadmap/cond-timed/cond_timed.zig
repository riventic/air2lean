//! C14: a client of the older std's `Thread.Condition.timedWait` that is right for every timeout
//! (README.md). `handoff` gives 7 whether or not the wait of its receiver times out.

const std = @import("std");

const Box = struct {
    m: std.Thread.Mutex = .{},
    c: std.Thread.Condition = .{},
    done: std.Thread.ResetEvent = .{},
    v: u32 = 0,
    ready: bool = false,
};

/// Stores the value and wakes the receiver, with `broadcast` when `all`, else with `signal`.
fn producer(b: *Box, all: bool) void {
    b.m.lock();
    b.v = 7;
    b.ready = true;
    b.m.unlock();
    if (all) b.c.broadcast() else b.c.signal();
    b.done.set();
}

/// The producer's value, or `error.Timeout` when a wait for it timed out.
fn receive(b: *Box, ns: u64) error{Timeout}!u32 {
    b.m.lock();
    defer b.m.unlock();
    while (!b.ready) try b.c.timedWait(&b.m, ns);
    return b.v;
}

/// The producer's value.
fn receiveUntimed(b: *Box) u32 {
    b.m.lock();
    defer b.m.unlock();
    while (!b.ready) b.c.wait(&b.m);
    return b.v;
}

/// A receiver whose wait timed out waits again, without a timeout.
pub fn handoff(all: bool, ns: u64) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, producer, .{ &b, all });
    const v = receive(&b, ns) catch receiveUntimed(&b);
    b.done.wait();
    t.join();
    return v;
}

comptime {
    _ = &handoff;
}
