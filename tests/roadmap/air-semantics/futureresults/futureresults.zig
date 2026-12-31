//! Futures whose result has no certificate rule (`Certificate.awaitable`, `Certificate.sameResult`): a tagged union, and
//! an error of a declared set inside a struct or an optional, a volatile pointer. future_certificates.py checks the reasons.
const Io = @import("std").Io;

const Shape = union(enum) { none, size: u32 };

fn shapeOf(x: u32) Shape {
    return if (x == 0) .none else .{ .size = x };
}

fn sizeOf(s: Shape) u32 {
    return switch (s) {
        .none => 0,
        .size => |n| n,
    };
}

const Fail = error{Zero};
const Row = struct { got: Fail!u32, n: u32 };

fn rowOf(x: u32) Row {
    return .{ .got = if (x == 0) error.Zero else x, .n = x };
}

fn maybeOf(x: u32) ?(Fail!u32) {
    if (x == 0) return null;
    return if (x == 1) error.Zero else x;
}

pub fn awaitUnion(io: Io, x: u32) u32 {
    var f = io.async(shapeOf, .{x});
    return sizeOf(f.await(io));
}

pub fn cancelUnion(io: Io, x: u32) u32 {
    var f = io.async(shapeOf, .{x});
    return sizeOf(f.cancel(io));
}

fn portOf(p: *volatile u32) *volatile u32 {
    return p;
}

/// Nothing reads the result: the spawn alone is refused.
pub fn dropPort(io: Io, p: *volatile u32) void {
    _ = io.async(portOf, .{p});
}

pub fn awaitRow(io: Io, x: u32) u32 {
    var f = io.async(rowOf, .{x});
    return f.await(io).n;
}

pub fn cancelMaybe(io: Io, x: u32) bool {
    var f = io.async(maybeOf, .{x});
    return f.cancel(io) == null;
}

comptime {
    _ = &awaitUnion;
    _ = &cancelUnion;
    _ = &dropPort;
    _ = &awaitRow;
    _ = &cancelMaybe;
}
