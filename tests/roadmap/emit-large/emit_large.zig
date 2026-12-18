// Split bodies (docs/generated-code.md §Split bodies): straight-line state updates whose
// translation is one long definition unless the emitter splits it. `chain(n, x)` unrolls n
// steps at compile time, each a load and store of two globals and a branch; `scale1`, `scale2`,
// `scale4` run the same body at 1, 2 and 4 times the size, `small` a short one, `wide` a switch
// whose if/else chain has more arms than Lean's elaborator nests by default.
const std = @import("std");

var g: u32 = 0;
var h: u64 = 0;

fn chain(comptime n: u32, x: u32) u64 {
    g = x;
    h = 0;
    inline for (0..n) |i| {
        g = g *% 3 +% x +% @as(u32, i);
        if (g & 1 == 0) {
            h +%= g;
        } else {
            h ^= @as(u64, x) << @as(u6, i % 64);
        }
    }
    return h +% g;
}

pub fn small(x: u32) u64 {
    return chain(6, x);
}

pub fn scale1(x: u32) u64 {
    return chain(48, x);
}

pub fn scale2(x: u32) u64 {
    return chain(96, x);
}

pub fn scale4(x: u32) u64 {
    return chain(192, x);
}

noinline fn arm(k: u32, x: u32) u32 {
    return k *% 7 +% x;
}

pub fn wide(s: u32, x: u32) u32 {
    return switch (s) {
        inline 0...95 => |k| arm(k, x),
        else => x,
    };
}

comptime {
    _ = &small;
    _ = &scale1;
    _ = &scale2;
    _ = &scale4;
    _ = &wide;
}

fn reference(n: u32, x: u32) u64 {
    var a: u32 = x;
    var b: u64 = 0;
    var i: u32 = 0;
    while (i < n) : (i += 1) {
        a = a *% 3 +% x +% i;
        if (a & 1 == 0) b +%= a else b ^= @as(u64, x) << @as(u6, @intCast(i % 64));
    }
    return b +% a;
}

// The values the Lean checks of check.sh expect from the translations (Agree.lean).
test "native results" {
    const inputs = [_]u32{ 0, 1, 7, 0xdeadbeef, 0xffffffff };
    const expected = [_][4]u64{
        .{ 255, 45481384520, 94912272208, 210620266912 },
        .{ 2996, 225201278514869, 14757395330379556881, 14757395419582945133 },
        .{ 18358, 675538421822747, 7378697688914900071, 7378697743304121899 },
        .{ 31624954734, 4937071227921953987, 6714661047258018383, 183705750963 },
        .{ 38654703518, 4919056805802096083, 4919131879275848287, 262229580547 },
    };
    for (inputs, expected) |x, e| {
        for ([_]u32{ 6, 48, 96, 192 }, e) |n, v| try std.testing.expectEqual(reference(n, x), v);
        try std.testing.expectEqual(e[0], small(x));
        try std.testing.expectEqual(e[1], scale1(x));
        try std.testing.expectEqual(e[2], scale2(x));
        try std.testing.expectEqual(e[3], scale4(x));
    }
    try std.testing.expectEqual(@as(u32, 5 * 7 + 3), wide(5, 3));
    try std.testing.expectEqual(@as(u32, 95 * 7 + 3), wide(95, 3));
    try std.testing.expectEqual(@as(u32, 3), wide(96, 3));
}
