//! C14: an `Io.Event` used twice, for every `Io` (README.md). `twice` gives 36.

const std = @import("std");
const Io = std.Io;

const Box = struct {
    m: Io.Mutex = .init,
    ev: Io.Event = .unset,
    v: u32 = 0,
};

/// Adds 3 to the value, then sets the event.
fn add(b: *Box, io: Io) void {
    b.m.lockUncancelable(io);
    b.v += 3;
    b.m.unlock(io);
    b.ev.set(io);
}

/// The value after the event of the current round.
fn next(b: *Box, io: Io) u32 {
    b.ev.waitUncancelable(io);
    std.debug.assert(b.ev.isSet());
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    return b.v;
}

/// Two rounds of one event: the second round starts before the first setter has ended.
pub fn twice(io: Io) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, add, .{ &b, io });
    const x = next(&b, io);
    b.ev.reset();
    std.debug.assert(!b.ev.isSet());
    const u = std.Thread.spawn(.{}, add, .{ &b, io }) catch |e| {
        t.join();
        return e;
    };
    const y = next(&b, io);
    t.join();
    u.join();
    return 10 * x + y;
}

comptime {
    _ = &twice;
}
