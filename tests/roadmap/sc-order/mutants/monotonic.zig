//! C10: store buffering with `seq_cst` (docs/research/C10.md, "The SC order"). Each of two threads
//! stores 1 to its own flag, then loads the other's. Some thread's load sees the other's store: the
//! two loads never both give 0. With a weaker order they can (mutants/).

const std = @import("std");

const Flag = std.atomic.Value(u32);

const Shared = struct {
    x: Flag = .init(0),
    y: Flag = .init(0),
    r1: u32 = 0,
    r2: u32 = 0,
};

fn left(s: *Shared) void {
    s.x.store(1, .monotonic);
    s.r1 = s.y.load(.monotonic);
}

fn right(s: *Shared) void {
    s.y.store(1, .monotonic);
    s.r2 = s.x.load(.monotonic);
}

/// How many of the two loads gave 1: 1 or 2, never 0.
pub fn storeBuffer() !u32 {
    var s: Shared = .{};
    const t = try std.Thread.spawn(.{}, left, .{&s});
    right(&s);
    t.join();
    return s.r1 + s.r2;
}

comptime {
    _ = &storeBuffer;
}
