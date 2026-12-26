//! C14: an `Io.Event` used twice, for every `Io` (README.md). `twice` gives 36, and so does
//! `twiceTimed` for every timeout.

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

/// `next`, whose first wait of the round can time out or be canceled; it then waits again.
fn nextTimed(b: *Box, io: Io, timeout: Io.Timeout) u32 {
    b.ev.waitTimeout(io, timeout) catch b.ev.waitUncancelable(io);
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

/// `twice` with waits that have a timeout.
pub fn twiceTimed(io: Io, timeout: Io.Timeout) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, add, .{ &b, io });
    const x = nextTimed(&b, io, timeout);
    b.ev.reset();
    std.debug.assert(!b.ev.isSet());
    const u = std.Thread.spawn(.{}, add, .{ &b, io }) catch |e| {
        t.join();
        return e;
    };
    const y = nextTimed(&b, io, timeout);
    t.join();
    u.join();
    return 10 * x + y;
}

/// A solver with its state behind `ctx`: `step` does one step and says whether it has the answer.
pub const Solver = struct {
    ctx: ?*anyopaque,
    step: *const fn (?*anyopaque) bool,
};

pub const Verdict = enum(u8) {
    solved,
    expired,
    /// The cap on the steps ran out first: neither an answer nor a timeout.
    capped,
};

/// At most `cap` steps, each after a read of the clock below `deadline`. After a step without an answer
/// it waits until the event is set or the deadline has passed.
fn solvePaused(io: Io, solver: Solver, ev: *Io.Event, deadline: Io.Timestamp, cap: u32) Io.Cancelable!Verdict {
    var i: u32 = 0;
    while (i < cap) : (i += 1) {
        const now = Io.Clock.awake.now(io);
        if (now.nanoseconds >= deadline.nanoseconds) return .expired;
        if (solver.step(solver.ctx)) return .solved;
        ev.waitTimeout(io, .{ .deadline = deadline.withClock(.awake) }) catch |e| switch (e) {
            error.Timeout => {},
            error.Canceled => |c| return c,
        };
    }
    return .capped;
}

/// The same with a budget from now.
fn solvePausedWithin(io: Io, solver: Solver, ev: *Io.Event, budget: Io.Duration, cap: u32) Io.Cancelable!Verdict {
    const start = Io.Clock.awake.now(io);
    return solvePaused(io, solver, ev, start.addDuration(budget), cap);
}

/// `next`, whose wait for the round's event goes on in a solver's pauses first.
fn nextPaused(b: *Box, io: Io, solver: Solver, budget: Io.Duration, cap: u32) u32 {
    if (solvePausedWithin(io, solver, &b.ev, budget, cap)) |_| {} else |_| {}
    b.ev.waitUncancelable(io);
    std.debug.assert(b.ev.isSet());
    b.m.lockUncancelable(io);
    defer b.m.unlock(io);
    return b.v;
}

/// `twice` with a solver that works in the pauses of `main`.
pub fn twicePaused(io: Io, solver: Solver, budget: Io.Duration, cap: u32) !u32 {
    var b: Box = .{};
    const t = try std.Thread.spawn(.{}, add, .{ &b, io });
    const x = nextPaused(&b, io, solver, budget, cap);
    b.ev.reset();
    std.debug.assert(!b.ev.isSet());
    const u = std.Thread.spawn(.{}, add, .{ &b, io }) catch |e| {
        t.join();
        return e;
    };
    const y = nextPaused(&b, io, solver, budget, cap);
    t.join();
    u.join();
    return 10 * x + y;
}

comptime {
    _ = &twice;
    _ = &twiceTimed;
    _ = &twicePaused;
}
