//! Prints each case of `vectors.zig` as `name: value` (decimal) on stderr, in the order of
//! `PointerWidth/Vectors/*/*/Lines.lean`. Run natively (x86_64-linux) and under Node's WASI
//! (wasm32-wasi).
const std = @import("std");
const v = @import("vectors.zig");

pub fn main() void {
    const p = std.debug.print;
    const max = std.math.maxInt(usize);
    p("usizeLanes: {d}\n", .{v.usizeLanes(0x1122_3344, 0x5566_7788)});
    p("usizeLanesTop: {d}\n", .{v.usizeLanes(max, 7)});
    p("isizeNeg: {d}\n", .{v.isizeNeg(5, std.math.minInt(isize))});
    p("isizeNegOne: {d}\n", .{v.isizeNeg(0, -1)});
    p("u9Image: {d}\n", .{v.u9Image(0x1ff, 0x100, 0xab)});
    p("u24Load: {d}\n", .{v.u24Load(0x1234_5678_9abc)});
    p("boolFlip: {d}\n", .{v.boolFlip(0x8001)});
    p("boolFlipSet: {d}\n", .{v.boolFlip(0xffff)});
    p("u9Put: {d}\n", .{v.u9Put(0x155, 0x0aa)});
    p("afterUsize: {d}\n", .{v.afterUsize(max, 0xfffe)});
    p("u8x3Pair: {d}\n", .{v.u8x3Pair(0x11, 0xee)});
    p("f32Lane: {d}\n", .{v.f32Lane(1.5)});
}
