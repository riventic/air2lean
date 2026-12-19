//! Native probe of `bool_casts.zig` (stock Zig 0.14.1-0.17.1, the LLVM backend).
//! `ModelBoolCasts.lean` prints the same lines from the translation.
const std = @import("std");
const bc = @import("bool_casts.zig");

fn rt(x: u64) u64 {
    var s = x;
    const p: *volatile u64 = &s;
    return p.*;
}

pub fn main() void {
    const inputs = [_][2]u64{ .{ 0, 0 }, .{ 0xffff_ffff_ffff_ffff, 0 }, .{ 0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210 } };
    for (inputs) |t| {
        const a = rt(t[0]);
        const b = rt(t[1]);
        std.debug.print("toInt65 {x} {x} {d}\n", .{ t[0], t[1], bc.toInt65(a, b) });
        std.debug.print("toInt129 {x} {x} {d}\n", .{ t[0], t[1], bc.toInt129(a, b) });
        std.debug.print("toInt257 {x} {x} {d}\n", .{ t[0], t[1], bc.toInt257(a, b) });
        std.debug.print("fromInt65 {x} {x} {d}\n", .{ t[0], t[1], bc.fromInt65(a, b) });
        std.debug.print("fromInt129 {x} {x} {d}\n", .{ t[0], t[1], bc.fromInt129(a, b) });
        std.debug.print("fromInt257 {x} {x} {d}\n", .{ t[0], t[1], bc.fromInt257(a, b) });
    }
}
