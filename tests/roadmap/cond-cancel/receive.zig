//! C14: a client of std's cancelable `Io.Condition.wait` that is right for every `Io` (README.md).
//! `handoff` gives 7 whether or not a wait of its receiver is canceled.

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

/// The producer's value, or `error.Canceled` when a wait for it was canceled.
fn receive(b: *Box, io: Io) Io.Cancelable!u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) try b.c.wait(io, &b.m);
    return b.v;
}

/// The producer's value.
fn receiveUncancelable(b: *Box, io: Io) u32 {
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    while (!b.ready) b.c.waitUncancelable(io, &b.m);
    return b.v;
}

/// A canceled receiver waits again, without cancelation.
pub fn handoff(io: Io, all: bool) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, producer, .{ &b, io, all });
    const v = receive(&b, io) catch receiveUncancelable(&b, io);
    b.done.waitUncancelable(io);
    t.join();
    return v;
}

comptime {
    _ = &handoff;
}
