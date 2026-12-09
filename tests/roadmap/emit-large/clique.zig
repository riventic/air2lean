// Recursive groups (docs/generated-code.md §Split bodies): `clique4` and `clique8` enter a ring of
// 4 and 8 straight-line functions, each of which calls the next one last, so the members of a
// ring form one recursive group, one `mutual` block. A block's definitions share one heartbeat
// budget: as first lowered each ring is above the group bounds, so the head of each member's body
// (its steps, the `if`, the call's arguments) is split off into a `prefix` part outside the block
// (check.sh, CliqueAgree.lean).
const std = @import("std");

var g: u32 = 0;
var h: u64 = 0;

// Member k of each ring; the rings have their own names, so that one can be exported alone. The
// steps are written in each body (an `inline fn` would make them a block of their own, which the
// emitter splits off outside the ring's `mutual` block).
fn member4(comptime k: u32, d: u32, x: u32) u64 {
    inline for (0..40) |i| {
        g = g *% 3 +% x +% @as(u32, i);
        h +%= g;
    }
    if (d == 0) return h;
    return member4((k + 1) % 4, d - 1, x +% (k + 1));
}

fn member8(comptime k: u32, d: u32, x: u32) u64 {
    inline for (0..40) |i| {
        g = g *% 3 +% x +% @as(u32, i);
        h +%= g;
    }
    if (d == 0) return h;
    return member8((k + 1) % 8, d - 1, x +% (k + 1));
}

pub fn clique4(d: u32, x: u32) u64 {
    g = x;
    h = 0;
    return member4(0, d, x);
}

pub fn clique8(d: u32, x: u32) u64 {
    g = x;
    h = 0;
    return member8(0, d, x);
}

comptime {
    _ = &clique4;
    _ = &clique8;
}

// The native results (check.sh --native), for a translation that fits the rings.
test "native results" {
    const cases = [_][4]u64{
        // d, x, clique4(d, x), clique8(d, x)
        .{ 0, 0, 55019566440, 55019566440 },
        .{ 3, 7, 303609567992, 303609567992 },
        .{ 9, 0xdeadbeef, 793127592668, 804157268924 },
        .{ 17, 0xffffffff, 1568602607628, 1564972733388 },
    };
    for (cases) |c| {
        try std.testing.expectEqual(c[2], clique4(@intCast(c[0]), @intCast(c[1])));
        try std.testing.expectEqual(c[3], clique8(@intCast(c[0]), @intCast(c[1])));
    }
}
