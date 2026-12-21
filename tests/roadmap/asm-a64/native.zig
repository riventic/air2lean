//! The native side of `native.sh`: runs the functions of `limbs.zig` (a separate object, so exactly
//! the exported code) and prints `add a0..a3 b0..b3 r0..r3 carry` and `rem n d r`, in hex.
const std = @import("std");

extern fn add256(out: *[4]u64, a: *const [4]u64, b: *const [4]u64) u64;
extern fn rem32(n: u32, d: u32) u32;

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
    for (0..5000) |_| {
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
    }
}
