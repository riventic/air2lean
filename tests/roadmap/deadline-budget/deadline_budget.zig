//! C04: a solver under a time budget on a monotone clock, for every `std.Io` and every solver, and an
//! implementation of each. The clock is read before every step, so an answer is one that the solver
//! gave after a read below the deadline.
const std = @import("std");
const Io = std.Io;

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

/// At most `cap` steps, each after a read of the clock below `deadline`.
pub fn solveUntil(io: Io, solver: Solver, deadline: Io.Timestamp, cap: u32) Verdict {
    var i: u32 = 0;
    while (i < cap) : (i += 1) {
        const now = Io.Clock.awake.now(io);
        if (now.nanoseconds >= deadline.nanoseconds) return .expired;
        if (solver.step(solver.ctx)) return .solved;
    }
    return .capped;
}

/// The same with a budget from now.
pub fn solveWithin(io: Io, solver: Solver, budget: Io.Duration, cap: u32) Verdict {
    const start = Io.Clock.awake.now(io);
    return solveUntil(io, solver, start.addDuration(budget), cap);
}

/// A clock that steps by one nanosecond at each read.
fn tickNow(userdata: ?*anyopaque, clock: Io.Clock) Io.Timestamp {
    _ = clock;
    const t: *u32 = @ptrCast(@alignCast(userdata.?));
    t.* +|= 1;
    return .{ .nanoseconds = t.* };
}

const tick_vtable: Io.VTable = v: {
    var vt = Io.failing.vtable.*;
    vt.now = tickNow;
    break :v vt;
};

/// A solver that has the answer after `left` steps.
fn countStep(ctx: ?*anyopaque) bool {
    const left: *u32 = @ptrCast(@alignCast(ctx.?));
    if (left.* == 0) return true;
    left.* -= 1;
    return false;
}

/// The client over that clock and that solver.
pub fn countWithin(ticks: *u32, left: *u32, budget: u32, cap: u32) Verdict {
    const io: Io = .{ .userdata = ticks, .vtable = &tick_vtable };
    return solveWithin(io, .{ .ctx = left, .step = countStep }, .{ .nanoseconds = budget }, cap);
}

comptime {
    _ = &countWithin;
}
