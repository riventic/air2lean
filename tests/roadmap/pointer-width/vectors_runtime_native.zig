//! Prints each case of `vectors_runtime.zig` as `name: value` (decimal) on stderr, in the order of
//! `PointerWidth/VectorsRuntime/*/*/Lines.lean`. Run natively (x86_64-linux) and under Node's
//! WASI (wasm32-wasi).
const std = @import("std");
const v = @import("vectors_runtime.zig");

pub fn main() void {
    const p = std.debug.print;
    p("u9At0: {d}\n", .{v.u9At(0, 0x1aa)});
    p("u9At2: {d}\n", .{v.u9At(2, 0x0ff)});
    p("boolAt0: {d}\n", .{v.boolAt(0)});
    p("boolAt7: {d}\n", .{v.boolAt(7)});
}
