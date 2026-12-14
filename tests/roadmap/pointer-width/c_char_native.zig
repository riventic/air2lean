//! Prints each case of `c_char.zig` as `name: value` (decimal) on stderr, in the order of
//! `PointerWidth/CChar/*/*/Lines.lean`. Run on aarch64-linux and x86_64-linux (Docker) and under
//! Node's WASI (wasm32-wasi).
const std = @import("std");
const c = @import("c_char.zig");

pub fn main() void {
    const p = std.debug.print;
    p("fromByteLow: {d}\n", .{c.fromByte(0x41)});
    p("fromByteHigh: {d}\n", .{c.fromByte(0xff)});
    p("range: {d}\n", .{c.range()});
    p("shr: {d}\n", .{c.shr(0x80)});
    p("lessHigh: {d}\n", .{@intFromBool(c.less(0x7f, 0x80))});
    p("lessLow: {d}\n", .{@intFromBool(c.less(0x01, 0x02))});
    p("wrapSucc: {d}\n", .{c.wrapSucc(0xff)});
    p("succ: {d}\n", .{c.succ(0x7e)});
    p("cmpFirst: {d}\n", .{c.cmpFirst(0xe9, 0x61)});
}
