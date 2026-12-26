//! std's clock over `Io.Threaded` (0.16.0, 0.17.1): the vtable of `Io.Threaded.io` and its slot `now`
//! (`Io.Threaded.now`, which is private), std's functions that read a clock through an `Io`, two threads
//! that read one clock at once, and an implementation of the slot that is wrong.
const std = @import("std");
const Io = std.Io;

/// Client of any `Io`: the time between two reads of `clock`.
pub fn elapsed(io: Io, clock: Io.Clock) Io.Clock.Duration {
    const start = Io.Clock.Timestamp.now(io, clock);
    return start.untilNow(io);
}

/// The same with `Io.Clock.now` and `Io.Timestamp.untilNow`.
pub fn elapsedRaw(io: Io, clock: Io.Clock) Io.Duration {
    const start = clock.now(io);
    return start.untilNow(io, clock);
}

/// The client over the real vtable.
pub fn elapsedThreaded(t: *Io.Threaded, clock: Io.Clock) Io.Clock.Duration {
    return elapsed(t.io(), clock);
}

/// The body of a thread of `laps`: the time since `start`.
fn lap(io: Io, start: Io.Clock.Timestamp, out: *Io.Duration) void {
    out.* = start.untilNow(io).raw;
}

pub const Laps = struct { a: Io.Duration, b: Io.Duration, total: Io.Duration };

/// Client of any `Io` whose clock several threads may read at once: two threads read `clock` with no lock,
/// and the caller reads it again when both have ended.
pub fn laps(io: Io, clock: Io.Clock) !Laps {
    const start = Io.Clock.Timestamp.now(io, clock);
    var a: Io.Duration = undefined;
    var b: Io.Duration = undefined;
    const t1 = try std.Thread.spawn(.{}, lap, .{ io, start, &a });
    const t2 = std.Thread.spawn(.{}, lap, .{ io, start, &b }) catch |e| {
        t1.join();
        return e;
    };
    t1.join();
    t2.join();
    return .{ .a = a, .b = b, .total = start.untilNow(io).raw };
}

/// The client over the real vtable.
pub fn lapsThreaded(t: *Io.Threaded, clock: Io.Clock) !Laps {
    return laps(t.io(), clock);
}

/// The function in the vtable of `Io.Threaded.io`.
const threadedNow = blk: {
    var t: Io.Threaded = undefined;
    break :blk t.io().vtable.now;
};

/// A slot `now` that answers with the wall clock whatever clock is asked for.
fn wallNow(userdata: ?*anyopaque, clock: Io.Clock) Io.Timestamp {
    _ = clock;
    return threadedNow.*(userdata, .real);
}

const wall_vtable: Io.VTable = v: {
    var vt = Io.failing.vtable.*;
    vt.now = wallNow;
    break :v vt;
};

pub fn elapsedWall(t: *Io.Threaded, clock: Io.Clock) Io.Clock.Duration {
    return elapsed(.{ .userdata = t, .vtable = &wall_vtable }, clock);
}

comptime {
    _ = &elapsedRaw;
    _ = &elapsedThreaded;
    _ = &lapsThreaded;
    _ = &elapsedWall;
}
