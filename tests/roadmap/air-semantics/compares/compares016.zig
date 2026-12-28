//! A `switch` on a packed struct (Zig 0.16 on): each item is compared as `==` does. See `compares.zig`.

const Kind = enum(u3) { low, mid, high };

const P = packed struct(u8) { kind: Kind, rest: u5 };
/// With bits that a NaN leaves undetermined.
const R = packed struct(u24) { low: u8, ratio: f16 };

pub fn pick(v: P) u8 {
    return switch (v) {
        .{ .kind = .low, .rest = 1 }, .{ .kind = .high, .rest = 2 } => 10,
        .{ .kind = .mid, .rest = 3 } => 20,
        else => 30,
    };
}
pub fn pickRatio(v: R) u8 {
    return switch (v) {
        .{ .low = 1, .ratio = 0.5 } => 10,
        .{ .low = 2, .ratio = 1.5 } => 20,
        else => 30,
    };
}
/// Through memory, with two items in a case.
pub fn storeRatio(v: *const R, out: *u8) void {
    switch (v.*) {
        .{ .low = 1, .ratio = 0.5 }, .{ .low = 3, .ratio = 2.5 } => out.* = 10,
        else => out.* = 30,
    }
}

comptime {
    _ = &pick;
    _ = &pickRatio;
    _ = &storeRatio;
}
