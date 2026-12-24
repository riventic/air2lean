//! The native side of `native.sh`: runs the functions of `limbs.zig` (a separate object, so exactly
//! the exported code) and prints a row `name inputs outputs` for each call, in hex.
const std = @import("std");

extern fn add256(out: *[4]u64, a: *const [4]u64, b: *const [4]u64) u64;
extern fn rem32(n: u32, d: u32) u32;
extern fn mul128(out: *[2]u64, a: u64, b: u64) void;
extern fn rgb565(r: u8, g: u8, b: u8) u32;
extern fn between(x: i64, lo: i64, hi: i64) u64;

var state: u64 = 0xA02;

/// A random word, half of the time one of the ends: a carry then runs through whole limbs.
fn word() u64 {
    state = state *% 6364136223846793005 +% 1442695040888963407;
    const x = state ^ (state >> 29);
    return switch (x % 8) {
        0, 1 => 0,
        2 => 1,
        3, 4 => 0xffffffffffffffff,
        else => x *% 0x9e3779b97f4a7c15,
    };
}

pub fn main() void {
    for (0..1000) |_| {
        var a: [4]u64 = undefined;
        var b: [4]u64 = undefined;
        for (&a) |*x| x.* = word();
        for (&b) |*x| x.* = word();
        var r: [4]u64 = undefined;
        const carry = add256(&r, &a, &b);
        std.debug.print("add", .{});
        for (a ++ b ++ r ++ [1]u64{carry}) |x| std.debug.print(" {x}", .{x});
        std.debug.print("\n", .{});
        const n: u32 = @truncate(word());
        const d: u32 = @truncate(word() >> @intCast(word() % 32));
        std.debug.print("rem {x} {x} {x}\n", .{ n, d, rem32(n, d) });
        var p: [2]u64 = undefined;
        mul128(&p, a[0], b[0]);
        std.debug.print("mul {x} {x} {x} {x}\n", .{ a[0], b[0], p[0], p[1] });
        const c: [4]u8 = @bitCast(n);
        std.debug.print("rgb {x} {x} {x} {x}\n", .{ c[0], c[1], c[2], rgb565(c[0], c[1], c[2]) });
        const in = between(@bitCast(a[1]), @bitCast(a[2]), @bitCast(a[3]));
        std.debug.print("btw {x} {x} {x} {x}\n", .{ a[1], a[2], a[3], in });
    }
}
