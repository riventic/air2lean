//! C14: a client of std's `Io.Condition.waitTimeout` that is right for every `Io` and every timeout
//! (README.md). `handoff` gives 7 whether or not a wait of its receiver times out or is canceled.

const std = @import("std");
const Io = std.Io;

const Box = struct {
    m: Io.Mutex = .init,
    c: Io.Condition = .init,
    done: Io.Event = .unset,
    v: u32 = 0,
    ready: bool = false,
};

/// Stores the value and wakes the receiver, with `broadcast` when `all`, else with `signal`.
fn producer(b: *Box, io: Io, all: bool) void {
    b.m.lockUncancelable(io);
    b.v = 7;
    b.ready = true;
    b.m.unlock(io);
    if (all) b.c.broadcast(io) else b.c.signal(io);
    b.done.set(io);
}

/// The producer's value, or the error of a wait for it that timed out or was canceled.
fn receive(b: *Box, io: Io, timeout: Io.Timeout) Io.Condition.WaitTimeoutError!u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) try b.c.waitTimeout(io, &b.m, timeout);
    return b.v;
}

/// The producer's value.
fn receiveUncancelable(b: *Box, io: Io) u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) b.c.waitUncancelable(io, &b.m);
    return b.v;
}

/// A receiver whose wait ended with an error waits again, without a timeout.
pub fn handoff(io: Io, all: bool, timeout: Io.Timeout) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, producer, .{ &b, io, all });
    const v = receive(&b, io, timeout) catch receiveUncancelable(&b, io);
    b.done.waitUncancelable(io);
    t.join();
    return v;
}

comptime {
    _ = &handoff;
}
