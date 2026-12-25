//! C14: a mutex and a condition that start after the program's first threads (README.md). `late` gives 7
//! under every schedule: a helper ran and was joined before the `Box` exists, and a bystander, which may
//! sleep at an unrelated event, runs from before the condition's first use to the end.

const std = @import("std");
const Io = std.Io;

const Box = struct {
    m: Io.Mutex = .init,
    c: Io.Condition = .init,
    stop: Io.Event = .unset,
    v: u32,
    ready: bool = false,
};

/// The helper: it gives the `Box`'s first value.
fn helper(seed: *u32) void {
    seed.* = 3;
}

/// The bystander: it uses neither the mutex nor the condition.
fn bystander(b: *Box, io: Io) void {
    b.stop.waitUncancelable(io);
}

fn producer(b: *Box, io: Io) void {
    b.m.lockUncancelable(io);
    b.v += 4;
    b.ready = true;
    b.m.unlock(io);
    b.c.signal(io);
}

pub fn late(io: Io) !u32 {
    var seed: u32 = 0;
    const h = try std.Thread.spawn(.{}, helper, .{&seed});
    h.join();
    var b: Box = .{ .v = seed };
    const s = try std.Thread.spawn(.{}, bystander, .{ &b, io });
    const p = std.Thread.spawn(.{}, producer, .{ &b, io }) catch |e| {
        b.stop.set(io);
        s.join();
        return e;
    };
    b.m.lockUncancelable(io);
    while (!b.ready) b.c.waitUncancelable(io, &b.m);
    const v = b.v;
    b.m.unlock(io);
    b.stop.set(io);
    s.join();
    p.join();
    return v;
}

// `broadcast` is no part of `late`: the condition's contract (`CondImpl`) has it.
comptime {
    _ = &late;
    _ = &Io.Condition.broadcast;
}
